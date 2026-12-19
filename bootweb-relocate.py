#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""把 ZWRT / ImmortalWrt 为 F7615UV3b 编出的 sysupgrade.bin 改成 BootWeb 可启动版本。

用法：
    python bootweb-relocate.py <输入 sysupgrade.bin> [输出文件]
    python bootweb-relocate.py                      # 交互式，按提示拖入文件

只动内核 FIT 里的设备树（DTB），rootfs 一个字节不改。三处改动：
  1) partitions 里 label="ubi" 的分区：0x02700000/216MiB -> 0x04700000/185MiB
     （BootWeb 合成的 UBI 固定落在 0x04700000，长度 185MiB = 0x0b900000）
  2) 删掉 bbt_reserved 分区（它落在新 UBI 区间内，会挡住 UBI）
  3) /chosen 写入 bootargs（含 ubi.mtd=7 和 ubi.block=0,1；后者是主线内核给
     BootWeb 合成的“动态卷”建 ubiblock 的唯一可靠方式）
然后重算 fdt 镜像的 crc32/sha1/sha256，按 USTAR 重新打包（自动丢掉
append-metadata 追加的尾部元数据，BootWeb 的 tar 解析只认纯 tar）。
"""

import hashlib
import io
import os
import struct
import sys
import tarfile
import zlib

# ---- BootWeb(ZX279133) 常量 ----
UBI_START = 0x04700000          # 71 MiB
UBI_END = 0x10000000            # 256 MiB（整片 flash 末尾）
UBI_SIZE = UBI_END - UBI_START  # 0x0b900000 = 185 MiB
MTIME = 1765036500              # 固定 mtime，保证输出可复现

BOOTARGS = (
    "console=ttyAMA0,115200n8 earlycon=pl011,0x10d0d000 patch=9ff70000 mem=512M "
    "ubi.mtd=7 ubi.block=0,1 root=/dev/ubiblock0_1 rootfstype=squashfs ro rootwait"
)

FDT_MAGIC = 0xD00DFEED
BEGIN_NODE, END_NODE, PROP, NOP, END = 1, 2, 3, 4, 9


def be32(b, o):
    return struct.unpack_from(">I", b, o)[0]


class Node:
    __slots__ = ("name", "props", "children")

    def __init__(self, name):
        self.name = name
        self.props = []      # [name, value(bytes)]
        self.children = []

    def get(self, name, default=None):
        for n, v in self.props:
            if n == name:
                return v
        return default

    def set(self, name, value):
        for i, (n, _) in enumerate(self.props):
            if n == name:
                self.props[i] = [name, value]
                return
        self.props.append([name, value])

    def child(self, name):
        for c in self.children:
            if c.name == name:
                return c
        return None

    def find(self, path):
        node = self
        for part in [p for p in path.split("/") if p]:
            node = node.child(part)
            if node is None:
                return None
        return node

    def walk(self, depth=0):
        yield self, depth
        for c in self.children:
            yield from c.walk(depth + 1)


class Fdt:
    def __init__(self, root, rsvmap=b"", boot_cpuid=0):
        self.root = root
        self.rsvmap = rsvmap
        self.boot_cpuid = boot_cpuid

    @staticmethod
    def parse(blob, base=0):
        if be32(blob, base) != FDT_MAGIC:
            raise ValueError("不是合法的 FDT/DTB（magic 不对）")
        totalsize = be32(blob, base + 4)
        off_struct = be32(blob, base + 8)
        off_strings = be32(blob, base + 12)
        off_rsv = be32(blob, base + 16)
        boot_cpuid = be32(blob, base + 28)
        size_strings = be32(blob, base + 32)
        size_struct = be32(blob, base + 36)
        data = blob[base:base + totalsize]

        rsvmap = b""
        if off_rsv:
            p = off_rsv
            chunks = []
            while True:
                addr, size = struct.unpack_from(">QQ", data, p)
                p += 16
                if addr == 0 and size == 0:
                    chunks.append(b"\0" * 16)
                    break
                chunks.append(struct.pack(">QQ", addr, size))
            rsvmap = b"".join(chunks)

        def s(off):
            e = data.index(b"\0", off_strings + off)
            return data[off_strings + off:e].decode("latin1")

        stack = [Node("")]
        pos = off_struct
        end = off_struct + size_struct
        while pos < end:
            tok = be32(data, pos)
            pos += 4
            if tok == BEGIN_NODE:
                e = data.index(b"\0", pos)
                name = data[pos:e].decode("latin1")
                pos = (e + 4) & ~3
                node = Node(name)
                stack[-1].children.append(node)
                stack.append(node)
            elif tok == PROP:
                plen = be32(data, pos)
                noff = be32(data, pos + 4)
                pos += 8
                val = data[pos:pos + plen]
                pos = (pos + plen + 3) & ~3
                stack[-1].props.append([s(noff), val])
            elif tok == END_NODE:
                if len(stack) > 1:
                    stack.pop()
            elif tok == NOP:
                pass
            elif tok == END:
                break
            else:
                raise ValueError("FDT 结构块里有未知 token %d（偏移 %d）" % (tok, pos - 4))
        root = stack[0].children[0]
        root.name = ""
        return Fdt(root, rsvmap, boot_cpuid)

    def build(self):
        strings = []
        strings_idx = {}
        str_off = 0

        def sidx(name):
            nonlocal str_off
            if name not in strings_idx:
                strings_idx[name] = str_off
                strings.append(name)
                str_off += len(name) + 1
            return strings_idx[name]

        parts = []

        def emit(node):
            parts.append(struct.pack(">I", BEGIN_NODE))
            nb = node.name.encode("latin1") + b"\0"
            nb += b"\0" * ((4 - len(nb) % 4) % 4)
            parts.append(nb)
            for name, val in node.props:
                parts.append(struct.pack(">III", PROP, len(val), sidx(name)))
                parts.append(bytes(val) + b"\0" * ((4 - len(val) % 4) % 4))
            for c in node.children:
                emit(c)
            parts.append(struct.pack(">I", END_NODE))

        emit(self.root)
        parts.append(struct.pack(">I", END))
        struct_block = b"".join(parts)

        strtab = bytearray()
        for name in strings:
            strtab += name.encode("latin1") + b"\0"
        while len(strtab) % 4:
            strtab += b"\0"

        rsv = self.rsvmap if self.rsvmap else b"\0" * 16
        off_rsv = 40
        off_struct = off_rsv + len(rsv)
        off_strings = off_struct + len(struct_block)
        totalsize = off_strings + len(strtab)
        hdr = struct.pack(">10I", FDT_MAGIC, totalsize, off_struct, off_strings,
                          off_rsv, 17, 16, self.boot_cpuid,
                          len(strtab), len(struct_block))
        return hdr + rsv + struct_block + bytes(strtab)


def encode_reg(addr, size, ac, sc):
    def cells(v, n):
        return struct.pack(">%dI" % n,
                           *[(v >> (32 * (n - 1 - i))) & 0xFFFFFFFF for i in range(n)])
    return cells(addr, ac) + cells(size, sc)


def cells_of(node, prop, default):
    v = node.get(prop)
    if v and len(v) >= 4:
        return be32(v, 0)
    return default


def patch_dtb(dtb_old):
    inner = Fdt.parse(dtb_old)

    parts = None
    for node, _ in inner.root.walk():
        if node.name == "partitions":
            parts = node
            break
    if parts is None:
        raise SystemExit("错误：DTB 里找不到 partitions 节点")

    ac = cells_of(parts, "#address-cells", 1)
    sc = cells_of(parts, "#size-cells", 1)

    ubi = None
    for c in parts.children:
        if c.get("label") in (b"ubi\x00", b"ubi"):
            ubi = c
            break
    if ubi is None:
        for c in parts.children:
            if c.get("compatible") == b"linux,ubi\x00":
                ubi = c
                break
    if ubi is None:
        labels = [c.get("label", b"?").rstrip(b"\0").decode("latin1") for c in parts.children]
        raise SystemExit("错误：partitions 里没有 label=ubi 的分区，现有分区：%s" % ", ".join(labels))

    old_reg = ubi.get("reg")
    old_name = ubi.name
    ubi.name = "partition@%x" % UBI_START
    ubi.set("reg", encode_reg(UBI_START, UBI_SIZE, ac, sc))

    removed = []
    for c in list(parts.children):
        lab = c.get("label", b"").rstrip(b"\0").decode("latin1")
        if lab == "bbt_reserved":
            parts.children.remove(c)
            removed.append(lab)

    chosen = inner.root.child("chosen")
    if chosen is None:
        chosen = Node("chosen")
        inner.root.children.insert(0, chosen)
    chosen.set("bootargs", BOOTARGS.encode() + b"\0")

    return inner.build(), old_name, old_reg, removed, ac, sc


def hash_value(algo, data):
    algo = algo.rstrip(b"\0").decode("latin1").lower()
    if algo == "crc32":
        return struct.pack(">I", zlib.crc32(data) & 0xFFFFFFFF)
    try:
        return hashlib.new(algo, data).digest()
    except ValueError:
        raise SystemExit("错误：不认识的 FDT 哈希算法 %r" % algo)


def find_fdt_image(fit):
    images = fit.root.child("images")
    if images is None:
        raise SystemExit("错误：FIT 里没有 images 节点")
    cands = []
    for c in images.children:
        data = c.get("data")
        if not data or len(data) < 40:
            continue
        if be32(data, 0) != FDT_MAGIC:
            continue
        cands.append(c)
    for c in cands:
        inner = Fdt.parse(c.get("data"))
        for node, _ in inner.root.walk():
            if node.name == "partitions":
                return c
    if cands:
        return cands[0]
    raise SystemExit("错误：FIT 里找不到内嵌 DTB 镜像（data 为 FDT 的节点）")


def repack_tar(raw, kernel_name, new_kernel):
    tf = tarfile.open(fileobj=io.BytesIO(raw), mode="r:")
    members = tf.getmembers()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as out:
        for m in members:
            blob = new_kernel if m.name == kernel_name else (
                tf.extractfile(m).read() if m.isfile() else b"")
            ti = tarfile.TarInfo(m.name)
            ti.size = len(blob)
            ti.mode = m.mode
            ti.uid = m.uid
            ti.gid = m.gid
            ti.uname = m.uname
            ti.gname = m.gname
            ti.mtime = MTIME
            ti.type = m.type
            ti.linkname = m.linkname
            out.addfile(ti, io.BytesIO(blob) if blob else None)
    return buf.getvalue(), [m.name for m in members]


def main():
    args = [a for a in sys.argv[1:] if a.strip()]
    if args:
        src = args[0].strip().strip('"').strip("'")
    else:
        try:
            src = input("把 sysupgrade.bin 拖到这里再回车：").strip().strip('"').strip("'")
        except EOFError:
            src = ""
    if not src or not os.path.isfile(src):
        raise SystemExit("错误：文件不存在 -> %r" % src)

    dst = args[1] if len(args) > 1 else None
    if not dst:
        base, ext = os.path.splitext(src)
        dst = base + "-bootweb" + (ext or ".bin")

    raw = open(src, "rb").read()
    print("输入：%s（%d 字节）" % (src, len(raw)))
    print("       sha256 %s" % hashlib.sha256(raw).hexdigest())

    tf = tarfile.open(fileobj=io.BytesIO(raw), mode="r:")
    names = tf.getnames()
    km = [n for n in names if n.endswith("/kernel") or n == "kernel"]
    rm = [n for n in names if n.endswith("/root") or n == "root"]
    if not km or not rm:
        raise SystemExit("错误：这不是 OpenWrt sysupgrade tar（找不到 kernel/root 成员），成员：%s" % names)
    kname = km[0]
    kern = tf.extractfile(kname).read()
    if len(kern) < 40 or be32(kern, 0) != FDT_MAGIC:
        raise SystemExit("错误：kernel 成员不是 FIT 镜像（magic 不是 d00dfeed），可能是 uImage/gzip 包装，需另行处理")

    fit = Fdt.parse(kern)
    fdt_node = find_fdt_image(fit)
    dtb_old = fdt_node.get("data")
    print("FIT：%d 字节，DTB 镜像节点 %r，DTB %d 字节" % (len(kern), fdt_node.name, len(dtb_old)))

    dtb_new, old_name, old_reg, removed, ac, sc = patch_dtb(dtb_old)
    print("DTB：%d -> %d 字节" % (len(dtb_old), len(dtb_new)))
    print("      ubi 分区 %s -> partition@%x（reg 用 %d/%d 格编码）" % (
        old_name, UBI_START, ac, sc))
    print("      ubi 新位置 0x%08x / 0x%08x（%.0f MiB）" % (UBI_START, UBI_SIZE, UBI_SIZE / 1048576.0))
    if removed:
        print("      已删除分区：%s" % ", ".join(removed))
    else:
        print("      提示：没找到 bbt_reserved 分区（可能已经是改过的镜像）")
    print("      /chosen bootargs 已写入")

    fdt_node.set("data", dtb_new)
    for h in fdt_node.children:
        algo = h.get("algo")
        if algo:
            h.set("value", hash_value(algo, dtb_new))
            print("      重算 %s = %s" % (algo.rstrip(b"\0").decode("latin1"),
                                       h.get("value").hex()))

    kern_new = fit.build()
    print("FIT：%d -> %d 字节" % (len(kern), len(kern_new)))

    out_raw, members = repack_tar(raw, kname, kern_new)
    open(dst, "wb").write(out_raw)
    print("输出：%s（%d 字节）" % (dst, len(out_raw)))
    print("       sha256 %s" % hashlib.sha256(out_raw).hexdigest())

    # ---- 自检：重新解析输出的 kernel，确认三处改动都在 ----
    tf2 = tarfile.open(fileobj=io.BytesIO(out_raw), mode="r:")
    fit2 = Fdt.parse(tf2.extractfile(kname).read())
    dtb2 = find_fdt_image(fit2).get("data")
    inner2 = Fdt.parse(dtb2)
    parts2 = None
    for node, _ in inner2.root.walk():
        if node.name == "partitions":
            parts2 = node
            break
    ubi2 = [c for c in parts2.children if c.get("label", b"").startswith(b"ubi")][0]
    reg2 = ubi2.get("reg")
    addr2 = be32(reg2, 0)
    size2 = be32(reg2, 4 * ac)
    ba = inner2.root.child("chosen").get("bootargs", b"").rstrip(b"\0").decode()
    ok = (addr2 == UBI_START and size2 == UBI_SIZE and "ubi.block=0,1" in ba
          and b"bbt_reserved" not in dtb2)
    print("自检：ubi=0x%08x/0x%08x，bootargs=%r" % (addr2, size2, ba))
    print("自检结果：%s" % ("通过" if ok else "失败"))
    if not ok:
        raise SystemExit(1)

    print()
    print("完成。这个文件可以直接在 BootWeb 恢复台「刷入 OpenWrt」里上传（首次先点「重建 UBI」）。")


if __name__ == "__main__":
    main()
