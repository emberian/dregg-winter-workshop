#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""One serialized rust-analyzer session per box. Only trusted base code runs here."""
import fcntl
import importlib
import json
import os
from pathlib import Path
import queue
import shutil
import socket
import subprocess
import sys
import threading
import time

POOL = Path('/srv/ws/dww')
RUN = Path('/run/dww-look')
SOCKET = str(RUN / 'query')
MAX_BYTES = 12 << 20
OPTIONS = {
    'checkOnSave': False,
    # Priming the entire workspace retains >6 GB before the first question.
    # Two generations must fit the slice together while the new one loads.
    'cachePriming': {'enable': False},
    'numThreads': 5, 'lru': {'capacity': 32},
    'cargo': {'buildScripts': {'enable': True}, 'targetDir': True, 'allTargets': True},
    'procMacro': {'enable': True},
    'diagnostics': {'experimental': {'enable': True}},
    'files': {'watcher': 'client'},
}


def anonymous_bytes():
    for line in Path('/sys/fs/cgroup/lblook.slice/memory.stat').read_text().splitlines():
        if line.startswith('anon '):
            return int(line.split()[1])
    raise ValueError('missing slice memory accounting')


def document(path):
    return {'textDocument': {'uri': (Path('/w/dww') / path).as_uri()}}


class Analyzer:
    def __init__(self, base):
        self.base = base
        self.root = POOL / 'rust-look' / base.name
        self.messages = queue.Queue()
        self.serial = 0
        self.process = None
        self.status = {}
        self.ready = False
        self.failed = False
        self.diagnostics = {}

    def start(self):
        start = time.monotonic()
        try:
            if shutil.disk_usage(POOL).free < 50 * 10**9:
                raise RuntimeError('low disk on /srv/ws')
            # lbd prunes older bases. Keep this generation and all Cargo writes private.
            subprocess.run(['btrfs', 'subvolume', 'snapshot', self.base, self.root], check=True)
            self.rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=self.root, text=True).strip()
            binary = subprocess.check_output(['rustup', 'which', 'rust-analyzer'], cwd=self.root, text=True).strip()
            self.process = subprocess.Popen(
                ['unshare', '-m', '--propagation', 'private', 'bash', '-ec',
                 'mount --bind "$1" /w/dww && cd /w/dww && exec "$2"', 'look', self.root, binary],
                env=dict(os.environ, CARGO_INCREMENTAL='0', CARGO_PROFILE_DEV_DEBUG='0', CARGO_BUILD_JOBS='3', MALLOC_ARENA_MAX='2'),
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            threading.Thread(target=self.reader, daemon=True).start()
            self.deadline = start + 900
            self.call('initialize', {
                'processId': os.getpid(), 'rootUri': 'file:///w/dww',
                'capabilities': {'textDocument': {'diagnostic': {}, 'documentSymbol': {
                    'hierarchicalDocumentSymbolSupport': True}},
                    'experimental': {'serverStatusNotification': True},
                    'workspace': {'workspaceEdit': {'documentChanges': True}}},
                'initializationOptions': OPTIONS})
            self.notify('initialized', {})
            while not self.status.get('quiescent'):
                self.receive()
            if self.status.get('health') == 'error':
                raise RuntimeError('rust-analyzer failed to load the workspace')
            self.call('textDocument/documentSymbol', {'textDocument': {
                'uri': 'file:///w/dww/panzk/crates/panzk-zkvm/src/lib.rs'}})
            # A quiescent project can still take tens of seconds on its
            # first semantic query. Prime the two busiest crates only.
            if anonymous_bytes() < 4_000_000_000:
                for path in self.hot_files():
                    self.call('textDocument/diagnostic', document(path))
            print('ready', self.rev, round(time.monotonic() - start, 2), self.status.get('health'), flush=True)
            self.ready = True
        except Exception as e:
            print('startup failed', self.base.name, type(e).__name__, str(e)[:180], flush=True)
            self.failed = True

    def hot_files(self):
        crates = self.root / 'panzk/crates'
        for path in [*crates.glob('*/src/solana_squared/flow_keeper.rs'),
                     crates / 'solana-squared-node/src/till.rs']:
            if path.is_file():
                yield str(path.relative_to(self.root))

    def prime(self):
        # The old generation is gone. Allow the large reference index to
        # warm concurrently with incoming calls. Negative IDs are never
        # consumed as an answer to a caller's request.
        for i, path in enumerate(self.hot_files(), 1):
            self.send({'id': -i, 'method': 'textDocument/diagnostic', 'params': document(path)})
            if path.endswith('/flow_keeper.rs'):
                for row, line in enumerate((self.root / path).read_text().splitlines()):
                    if line.startswith('pub struct FlowLadder'):
                        self.send({'id': -100, 'method': 'textDocument/references',
                                   'params': dict(document(path), position={'line': row, 'character': 11},
                                                  context={'includeDeclaration': False})})
                        break

    def reader(self):
        stream = self.process.stdout
        try:
            while True:
                length = None
                while (line := stream.readline()) != b'\r\n':
                    if not line:
                        return
                    if line.lower().startswith(b'content-length:'):
                        length = int(line.split(b':')[1])
                if length is None:
                    return
                self.messages.put(json.loads(stream.read(length)))
        finally:
            self.messages.put(None)

    def send(self, obj):
        data = json.dumps({'jsonrpc': '2.0', **obj}, ensure_ascii=False).encode()
        self.process.stdin.write(b'Content-Length: %d\r\n\r\n' % len(data) + data)
        self.process.stdin.flush()

    def notify(self, method, params):
        self.send({'method': method, 'params': params})

    def receive(self):
        try:
            msg = self.messages.get(timeout=max(0, self.deadline - time.monotonic()))
        except queue.Empty:
            raise TimeoutError('rust-analyzer time limit') from None
        if msg is None:
            raise BrokenPipeError('rust-analyzer exited')
        method = msg.get('method')
        if method == 'experimental/serverStatus':
            self.status = msg['params']
        elif method and 'id' in msg:
            result = None
            if method == 'workspace/configuration':
                result = [{} for _ in msg['params']['items']]
            self.send({'id': msg['id'], 'result': result})
        elif not method:
            return msg

    def call(self, method, params):
        for _ in range(5):
            self.serial += 1
            self.send({'method': method, 'params': params, 'id': self.serial})
            while True:
                msg = self.receive()
                if msg and msg.get('id') == self.serial:
                    break
            if 'result' in msg:
                return msg['result']
            if msg['error']['code'] not in (-32800, -32801, -32802):
                raise ValueError(method + ': ' + msg['error']['message'][:200])
            time.sleep(.08)
        raise ValueError(method + ' cancelled repeatedly')

    def close(self):
        if self.process:
            if self.process.poll() is None:
                try:
                    self.deadline = time.monotonic() + 3
                    self.call('shutdown', None)
                    self.notify('exit', None)
                except (BrokenPipeError, ValueError, TimeoutError):
                    pass
                self.process.stdin.close()
                try:
                    self.process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    # This is the still-unreaped foreground child, never a PID search.
                    self.process.terminate()
                    self.process.wait(timeout=5)
        remove(self.root)


def remove(root):
    if root.is_dir():
        subprocess.run(['btrfs', 'subvolume', 'delete', root], check=True)


def read_request(stream):
    data = stream.readline(MAX_BYTES + 1)
    if len(data) > MAX_BYTES or not data.endswith(b'\n'):
        raise ValueError('missing or oversized question')
    return json.loads(data)


def serve():
    import rust_look
    engine = Path(rust_look.__file__)
    loaded = engine.stat().st_mtime_ns
    if os.getpgrp() != os.getpid():
        raise RuntimeError('need a dedicated process group')
    (RUN / 'leader.pid').write_text(str(os.getpid()) + '\n')
    snapshots = POOL / 'rust-look'
    snapshots.mkdir(exist_ok=True)
    # systemd permits only one service instance and drains the old cgroup before restart.
    for path in snapshots.iterdir():
        if len(path.name) >= 9 and all(c in '0123456789abcdef' for c in path.name):
            remove(path)
    active = pending = None
    retry = 0
    listener = socket.socket(socket.AF_UNIX)
    Path(SOCKET).unlink(missing_ok=True)
    listener.bind(SOCKET)
    listener.listen(8)
    listener.settimeout(2)
    while True:
        if active and active.process.poll() is not None:
            active.close()
            active = None
        if pending and pending.ready:
            old, active, pending = active, pending, None
            if old:
                old.close()
            active.prime()
        if pending and pending.failed:
            pending.close()
            pending = None
            retry = time.monotonic() + 60
        base = (POOL / 'current').resolve()
        if (not pending and time.monotonic() >= retry and base.is_dir()
                and (not active or active.base != base)):
            pending = Analyzer(base)
            threading.Thread(target=pending.start, daemon=True).start()
        try:
            sock, _ = listener.accept()
        except TimeoutError:
            continue
        with sock:
            sock.settimeout(3)
            try:
                req = read_request(sock.makefile('rb'))
                start = time.monotonic()
                if not active:
                    raise ValueError('warming up')
                if req.get('op') == 'status':
                    reply = {'warming': pending.base.name if pending else None, 'health': active.status['health']}
                else:
                    if engine.stat().st_mtime_ns != loaded:
                        importlib.reload(rust_look)
                        loaded = engine.stat().st_mtime_ns
                    active.deadline = start + 18
                    reply = rust_look.query(active, req)
                reply.update(base=active.rev, seconds=round(time.monotonic() - start, 3))
            except Exception as e:
                reply = {'skipped': str(e)[:300] or type(e).__name__}
            try:
                sock.sendall(json.dumps(reply).encode() + b'\n')
            except OSError:
                pass


def ask():
    payload = sys.stdin.buffer.readline(MAX_BYTES + 1)
    with (RUN / 'client.lock').open('a') as lock, socket.socket(socket.AF_UNIX) as sock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print(json.dumps({'skipped': 'busy'}))
            return
        sock.settimeout(24)
        sock.connect(SOCKET)
        sock.sendall(payload)
        sock.shutdown(socket.SHUT_WR)
        sys.stdout.buffer.write(sock.makefile('rb').readline())


if __name__ == '__main__':
    if sys.argv[1:] == ['serve']:
        serve()
    elif sys.argv[1:] == ['ask']:
        ask()
    else:
        sys.exit(2)
