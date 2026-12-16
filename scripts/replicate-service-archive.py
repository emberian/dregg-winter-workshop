#!/usr/bin/env python3
"""Replicate a sealed DRGAUD01 archive into a trusted, private POSIX directory.

Supply SHA-256 from the authenticated controller separately. A checksum from
the archive provider alone cannot establish provenance. Copies contain private
proof bytes in the original format. Use encrypted storage where necessary.
Run the auditor with its independent pins to verify computation and payment.

    replicate-service-archive.py responses /private/replicas --sha256 -
    replicate-service-archive.py --verify-only /private/replicas --sha256 -

For '-', pipe exactly one hex digest with an optional final LF, then EOF.
Repeat the first command to resume. Exit 3 means a copy budget was reached.
Only completed <digest>.drgaud files may be consumed. Use one directory per
trust domain. The caller protects ancestors and excludes external writers.
"""
import argparse
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys


# Match meter/audit.rs and the service_network per-pass bound.
MAGIC = b"DRGAUD01"
REPLAY = b"DRGRPLY2"
HEADER = 68
MAX_RECORDS = 256
MAX_RESPONSE = 64 << 20
MAX_BYTES = len(MAGIC) + MAX_RECORDS * (HEADER + MAX_RESPONSE)
BLOCK = 1 << 20
SAFE = os.O_NOFOLLOW | os.O_NONBLOCK


def pin(value):
    if not re.fullmatch("[0-9a-fA-F]{64}", value):
        raise ValueError("expected one authenticated SHA-256 hex digest")
    return value.lower()


def private(fd, directory=False):
    info = os.fstat(fd)
    kind = stat.S_ISDIR if directory else stat.S_ISREG
    if not kind(info.st_mode) or info.st_uid != os.geteuid() or info.st_mode & 0o077:
        raise ValueError("expected owner-only directory and regular files")
    return info


@contextlib.contextmanager
def opened(name, flags, root=None):
    fd = os.open(name, SAFE | flags, 0o600, dir_fd=root)
    try:
        yield fd
    finally:
        os.close(fd)


def inspect_archive(fd, size):
    # Content authentication and framing only. Read no response payload
    # into memory based on an untrusted length.
    if os.pread(fd, len(MAGIC), 0) != MAGIC:
        raise ValueError("wrong archive magic")
    offset, count = len(MAGIC), 0
    while offset < size:
        head = os.pread(fd, HEADER + len(REPLAY), offset)
        length = int.from_bytes(head[64:HEADER], "little")
        if (count >= MAX_RECORDS or head[HEADER:] != REPLAY or
                not len(REPLAY) <= length <= MAX_RESPONSE):
            raise ValueError("invalid proof record")
        offset += HEADER + length
        count += 1
    if offset != size:
        raise ValueError("truncated archive")
    return count


def verify(fd, size, digest):
    records = inspect_archive(fd, size)
    h = hashlib.sha256()
    for offset in range(0, size, BLOCK):
        length = min(BLOCK, size - offset)
        data = os.pread(fd, length, offset)
        if len(data) != length:
            raise ValueError("short archive read")
        h.update(data)
    if os.fstat(fd).st_size != size or h.hexdigest() != digest:
        raise ValueError("archive does not match authenticated SHA-256")
    return records


def copy_range(src, dst, start, end):
    # Keep interrupted writes, including a partial last block. Recheck the
    # entire destination before publication, even when no bytes remain.
    while start < end:
        chunk = os.pread(src, min(BLOCK, end - start), start)
        if not chunk:
            raise ValueError("source truncated during copy")
        view = memoryview(chunk)
        while view:
            n = os.pwrite(dst, view, start)
            if n == 0:
                raise OSError("short archive write")
            start += n
            view = view[n:]


def replicate(source, directory, digest, limit, budget):
    digest = pin(digest)
    if not 0 < limit <= MAX_BYTES or budget <= 0:
        raise ValueError("invalid archive or copy limit")
    name, part = digest + ".drgaud", "." + digest + ".partial"
    with opened(directory, os.O_RDONLY | os.O_DIRECTORY) as root:
        private(root, directory=True)
        # Cooperating writers serialize publication and partial cleanup.
        lock = fcntl.LOCK_SH if source is None else fcntl.LOCK_EX
        fcntl.flock(root, lock | fcntl.LOCK_NB)
        try:
            with opened(name, os.O_RDONLY, root) as fd:
                info = private(fd)
                if info.st_size > limit:
                    raise ValueError("archive exceeds size limit")
                count = verify(fd, info.st_size, digest)
        except FileNotFoundError:
            if source is None:
                raise ValueError("no completed replica") from None
        else:
            # A prior process may have stopped between link and unlink.
            if source is not None and info.st_nlink > 1:
                try:
                    leftover = os.stat(part, dir_fd=root, follow_symlinks=False)
                except FileNotFoundError:
                    pass
                else:
                    if os.path.samestat(info, leftover):
                        os.unlink(part, dir_fd=root)
                        os.fsync(root)
            return dict(status="verified" if source is None else "deduplicated",
                        bytes=info.st_size, copied=0, records=count)

        with opened(source, os.O_RDONLY) as src:
            size = private(src).st_size
            if not len(MAGIC) <= size <= limit:
                raise ValueError("source outside size limit")
            with opened(part, os.O_RDWR | os.O_CREAT, root) as dst:
                info = private(dst)
                if info.st_nlink != 1 or os.path.samestat(info, os.fstat(src)):
                    raise ValueError("partial replica must be independent")
                start = info.st_size
                if start > size:
                    # A wrong, longer source may have been interrupted.
                    # Only an authenticated replacement can displace it.
                    verify(src, size, digest)
                    os.ftruncate(dst, 0)
                    start = 0
                end = min(size, start + budget)
                copy_range(src, dst, start, end)
                os.fsync(dst)
                os.fsync(root)
                if end < size:
                    return dict(status="partial", bytes=end, copied=end-start, total=size)
                try:
                    count = verify(dst, size, digest)
                except ValueError:
                    # Never let a damaged prefix poison every future retry.
                    os.unlink(part, dir_fd=root)
                    os.fsync(root)
                    raise
                os.link(part, name, src_dir_fd=root, dst_dir_fd=root, follow_symlinks=False)
                os.fsync(root)
                os.unlink(part, dir_fd=root)
                os.fsync(root)
                return dict(status="replicated", bytes=size, copied=end-start, records=count)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", nargs="?", type=Path)
    parser.add_argument("directory", type=Path, help="pre-existing private replica directory")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--sha256", required=True, help="authenticated digest, or - for stdin")
    parser.add_argument("--max-bytes", type=int, default=MAX_BYTES, help="total archive cap")
    parser.add_argument("--max-copy-bytes", type=int, help="stop after this many new bytes")
    args = parser.parse_args()
    if args.verify_only != (args.source is None):
        parser.error("supply a source for replication or omit it with --verify-only")
    if not 0 < args.max_bytes <= MAX_BYTES:
        parser.error("invalid total size limit")
    if args.max_copy_bytes is not None and (args.max_copy_bytes <= 0 or args.verify_only):
        parser.error("copy budget must be positive and is for replication only")
    try:
        digest = args.sha256
        if digest == "-":
            digest = sys.stdin.buffer.read(66).removesuffix(b"\n").decode("ascii")
        result = replicate(args.source, args.directory, digest,
                           args.max_bytes, args.max_copy_bytes or MAX_BYTES)
    except (OSError, ValueError) as exc:
        # OSError often embeds a private path or the digest itself.
        reason = exc.strerror if isinstance(exc, OSError) else str(exc)
        print(f"replication failed: {reason}", file=sys.stderr)
        return 1
    print(json.dumps(result))
    return 3 if result["status"] == "partial" else 0


if __name__ == "__main__":
    sys.exit(main())
