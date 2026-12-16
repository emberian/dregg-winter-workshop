#!/usr/bin/env python3
"""Stand by for an existing Devnet relay without starting a second writer.

Linux only. The original process remains in its own session until it
exits. Never stop it on a failed HTTP request. A changed install requires
a new explicit operator pin. No init-devnet or key generation here.
"""
from pathlib import Path
import argparse
import fcntl
import hashlib
import os
import select
import socket
import sys
import tempfile
import time

STATE = Path("/tank/dreggfi/devnet")
NAME = "dreggfi-devnetd"
BIND = "0.0.0.0:47920"


def matching_pids(binary):
    here = binary.stat()
    matches = []
    for entry in Path("/proc").iterdir():
        if not entry.name.isdecimal():
            continue
        try:
            if entry.stat().st_uid != os.getuid():
                continue
            exe = entry / "exe"
            if os.path.samestat(here, exe.stat()):
                matches.append(int(entry.name))
        except (FileNotFoundError, PermissionError, ProcessLookupError):
            continue
    return matches


def require_install(state, expected):
    binary = state / NAME
    if not binary.is_file() or not os.access(binary, os.X_OK):
        raise ValueError("missing relay executable")
    if hashlib.sha256(binary.read_bytes()).hexdigest() != expected:
        raise ValueError("deployed executable changed, review the binary before restarting")
    # Existence checks only. The existing daemon owns its config, keys and ledger.
    for name in ("ledger.json", "config.json", "relayer.json"):
        if not (state / name).is_file():
            raise ValueError("incomplete deployment directory")
    return binary


def wait_for_exit(pid, binary):
    try:
        fd = os.pidfd_open(pid)
    except ProcessLookupError:
        return
    try:
        if pid not in matching_pids(binary):
            return
        poll = select.poll()
        poll.register(fd, select.POLLIN)
        print("Watching existing relay PID", pid, flush=True)
        poll.poll()
    finally:
        os.close(fd)


def claim(pid_file):
    with tempfile.NamedTemporaryFile(mode="w", dir=pid_file.parent, delete=False) as f:
        print(os.getpid(), file=f)
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, pid_file)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("sha256", help="operator-approved hash of the already installed daemon")
    cli.add_argument("--check", action="store_true", help="inspect existing owner and exit without starting")
    args = cli.parse_args()
    binary = require_install(STATE, args.sha256)
    if args.check:
        print("Matching relay PIDs", matching_pids(binary))
        return
    if os.geteuid() == 0:
        raise ValueError("use the deployment user")
    lock = os.open(STATE / ".fi-relay.lock", os.O_CREAT | os.O_RDWR, 0o600)
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    os.set_inheritable(lock, True)
    while True:
        pids = matching_pids(binary)
        if not pids:
            break
        if len(pids) != 1:
            raise ValueError("multiple relay processes, inspect manually")
        wait_for_exit(pids[0], binary)
        # Allow a manually installed replacement to announce itself first.
        time.sleep(10)
    binary = require_install(STATE, args.sha256)
    # An alternate binary or another user can still own the listener.
    # Refuse a new writer before it opens any application state.
    with socket.socket() as sock:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        sock.bind(("0.0.0.0", 47920))
    # Pin the open executable through the handoff, even if a new install
    # replaces the file by name. Linux supports fd-based execve.
    with binary.open("rb") as exe:
        if hashlib.file_digest(exe, "sha256").hexdigest() != args.sha256:
            raise ValueError("executable changed at takeover")
        claim(STATE / (NAME + ".pid"))
        os.execve(exe.fileno(), [str(binary), "serve", "--bind", BIND,
                                 "--state-dir", str(STATE), "--relayer-keypair", str(STATE / "relayer.json")],
                  os.environ)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        print(f"Relay guard stopped: {exc}", file=sys.stderr)
        # A new pin is a manual decision. Transient OS errors such as a
        # listener still releasing its socket may be retried by systemd.
        sys.exit(78 if isinstance(exc, ValueError) else 1)
