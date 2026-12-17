"""Private pilot role provisioning and lifecycle. Public cards never carry private keys."""
import asyncio as aio
import base64
import contextlib
import fcntl
import json
import hashlib
import os
from pathlib import Path
import signal
import stat
import sys
import tempfile
import time

from . import directory, link, observer
from .vault import Vault

ROOT = Path(__file__).resolve().parents[1]
THREADS = {"DSIG_THREADS": "2", "RAYON_NUM_THREADS": "2"}


def event(name, **facts):
    print(json.dumps(dict(event=name, **facts)), file=sys.stderr, flush=True)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def owned(path):
    m = path.lstat()
    require(stat.S_ISDIR(m.st_mode) and m.st_uid == os.geteuid() and not m.st_mode & 0o077,
            "expected owner-only directory")


def store(path, data):
    if path.exists():
        require(path.read_bytes() == data, "conflicting durable record")
        return
    with tempfile.NamedTemporaryFile(dir=path.parent) as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
        os.link(f.name, path)
    fd = os.open(path.parent, os.O_DIRECTORY | os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def card(path):
    return json.loads(path.read_bytes())


def peer(c):
    return link.Peer(c["host"], c["port"], c["pem"], c["tls"])


def operator_entry(c):
    return dict(worker=int(c["role"]), host=c["host"], port=c["port"], pem=c["pem"],
                tls=c["tls"], pin=base64.b64decode(c["pin"], validate=True),
                wallet=base64.b64decode(c["wallet"], validate=True))


def vault(root, head, create=False):
    return Vault(root/"vault", head/"anchor", 0, create=create)


async def stop(proc):
    if proc is not None and proc.returncode is None:
        with contextlib.suppress(ProcessLookupError):
            proc.terminate()
        try:
            await aio.wait_for(proc.wait(), 3)
        except TimeoutError:
            with contextlib.suppress(ProcessLookupError):
                proc.kill()
            await proc.wait()


async def start(*args, env, stderr=None):
    return await aio.create_subprocess_exec(*args, env=env, stdin=aio.subprocess.DEVNULL,
                                            stdout=aio.subprocess.PIPE, stderr=stderr,
                                            start_new_session=False)


async def run(*args, env, limit=4096, timeout=180):
    proc = await start(*args, env=env)
    try:
        async with aio.timeout(timeout):
            result = bytearray()
            while chunk := await proc.stdout.read(4096):
                result.extend(chunk)
                require(len(result) <= limit, "oversized helper reply")
            return await proc.wait(), bytes(result)
    finally:
        await stop(proc)


async def signer(work, number, socket_path, roster=None):
    socket_path.unlink(missing_ok=True)
    settings = dict(THREADS, DREGG_COMPACT_ORDER="1")
    if roster:
        settings["DREGG_WALLET_ROSTER"] = str(roster)
    proc = await start(os.environ["PRIVATE_PURCHASE"], "signer", number, work/"private",
                       socket_path, "3" if number == "43" else "1", env=settings)
    try:
        pin = await aio.wait_for(proc.stdout.readexactly(89), 8)
        return proc, pin
    except BaseException:
        await stop(proc)
        raise


async def initialize(args):
    root = args.root
    root.mkdir(mode=0o700)
    role = args.role
    info = dict(role=role, host=link.private_host(args.host), port=args.port)
    with contextlib.ExitStack() as stack:
        work = root
        if role in ("43", "45"):
            v = stack.enter_context(vault(root, args.head, True))
            work = v.path
            (root/"admissions").mkdir()
            status, wallet = await run(os.environ["PRIVATE_PURCHASE"], "wallet-init", role,
                                       work/"wallet", env=THREADS)
            require(status == 0 and len(wallet) == 1705, "wallet initialization failed")
            proc, pin = await signer(work, role, work/"init.sock")
            await stop(proc)
            info.update(wallet=base64.b64encode(wallet).decode(), pin=base64.b64encode(pin).decode())
        elif role == "host":
            info["authority"] = directory.generate(root/"authority").decode()
            observer.generate(root/"attest.key", root/"attest.pub")
            info["witness"] = (root/"attest.pub").read_text()
            (root/"history").mkdir()
        else:
            (root/"orders").mkdir()
            (root/"state").mkdir()
        ident = link.new_identity(work/"tls")
        info.update(tls=ident.pin, pem=ident.pem)
        peer(info)
        if work != root:
            v.checkpoint()
    store(root/"public.json", json.dumps(info, sort_keys=True).encode())
    print(json.dumps(info))


def enroll(args):
    root = args.root
    owned(root)
    local = card(root/"public.json")
    peers = [card(path) for path in args.cards]
    trust = {c["role"]: c for c in peers}
    expected = {"host": {"buyer","43","45"}, "buyer": {"host"},
                "43":{"host","buyer"}, "45":{"host","buyer"}}[local["role"]]
    require(len(peers) == len(expected) and set(trust) == expected, "wrong enrollment roles")
    require(len({peer(c).pin for c in [local]+peers}) == len(peers)+1, "duplicate identity")
    store(root/"trusted.json", json.dumps(trust,sort_keys=True).encode())
    if local["role"] == "host":
        publish(root, trust, args.epoch, args.ttl)


def publish(root, trust, epoch, ttl):
    directory.issue(root/"authority", [operator_entry(trust[i]) for i in ("43","45")],
                    epoch, ttl)
    event("published",epoch=epoch, ttl=ttl)


async def wait_stop():
    done = aio.Event()
    for sig in (signal.SIGTERM, signal.SIGINT):
        aio.get_running_loop().add_signal_handler(sig, done.set)
    await done.wait()


@contextlib.contextmanager
def lock(path):
    with path.open("a+b") as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("order busy") from None
        yield


class FundingHost:
    """One private writer per order. Advertise only to enrolled operators."""
    def __init__(self, root, orders, public, trust):
        self.root, self.orders, self.public = root, orders, public
        self.operators = {trust[n]["tls"] for n in ("43","45")}
        self.endpoints = {}
        self.last_used = {}
        self.guard = aio.Lock()
        self.logs = set()

    async def roster(self, caller, body):
        require(not body, "unexpected directory parameters")
        return directory.latest(self.root/"authority")

    def locate(self, query):
        target = bytes.fromhex(observer.funding(query))
        found = []
        for order in self.orders.iterdir():
            if not order.is_dir() or order.is_symlink():
                continue
            market = order/"market"
            path = market/"market-head"
            if not path.exists():
                continue
            owned(market)
            with path.open("rb") as f:
                head = f.read(262209)
            if len(head) < 64 or len(head)%32 or len(head)>262208:
                continue
            # Last word is a checksum. The witness re-reads under lock,
            # validates the checksum and authenticates the ordered prefix.
            if target in (head[i:i+32] for i in range(0,len(head)-32,32)):
                key=hashlib.sha256(os.fsencode(order.name)).hexdigest()
                found.append((market, self.root/"history"/key))
        require(len(found)==1, "missing or ambiguous funding history")
        return found[0]

    async def endpoint(self, market, state):
        async with self.guard:
            for k, child in list(self.endpoints.items()):
                if child.returncode is not None or time.monotonic()-self.last_used[k]>240:
                    await stop(child)
                    del self.endpoints[k]
                    del self.last_used[k]
            path = state/"host"
            if market not in self.endpoints:
                require(len(self.endpoints)<16, "payout service at capacity")
                child = await start(os.environ["MARKET_NODE"], "compact-payout-host",
                                    self.public["host"]+":0", path,
                                    env=dict(THREADS,DREGG_MARKET_ROOT=str(market)),
                                    stderr=aio.subprocess.PIPE)
                try:
                    async with aio.timeout(12):
                        while True:
                            line = await child.stderr.readline()
                            require(line, "payout peer stopped")
                            if b"Payout peer ready" in line:
                                break
                except BaseException:
                    await stop(child)
                    raise
                # Keep a noisy native peer from blocking on its stderr pipe.
                async def drain():
                    while await child.stderr.read(4096):
                        pass
                task=aio.create_task(drain())
                self.logs.add(task)
                task.add_done_callback(self.logs.discard)
                self.endpoints[market] = child
                event("payout-online")
            self.last_used[market]=time.monotonic()
            return (path/"provider").read_bytes()

    async def inspect(self, caller, query):
        require(caller in self.operators, "operator required")
        market, state = await aio.to_thread(self.locate,query)
        try:
            return market, state, await aio.to_thread(observer.respond,market,state,self.root/"attest.key",query)
        except (FileNotFoundError,BlockingIOError):
            return market, state, b""

    async def observe(self, caller, query):
        _, _, reply = await self.inspect(caller,query)
        return reply

    async def collect(self, caller, query):
        require(caller in self.operators, "operator required")
        market, state, reply = await self.inspect(caller,query)
        if not reply:
            return b""
        descriptor = await self.endpoint(market, state)
        return len(reply).to_bytes(2,"big")+reply+descriptor

    async def close(self):
        await aio.gather(*(stop(child) for child in self.endpoints.values()))
        await aio.gather(*self.logs,return_exceptions=True)


async def host(args):
    root = args.root
    public, trust = card(root/"public.json"), card(root/"trusted.json")
    require(public["role"]=="host","wrong role")
    owned(args.orders)
    service = FundingHost(root,args.orders,public,trust)
    server = await link.serve(link.load_identity(root/"tls"),public["host"], public["port"],
                              {c["tls"]:c["pem"] for c in trust.values()},
                              rpc={"directory":service.roster,"observe":service.observe,"collect":service.collect})
    try:
        async with server:
            event("ready",role="host")
            await wait_stop()
    finally:
        await service.close()


async def buy(args):
    from . import buyer
    root = args.root
    require(card(root/"public.json")["role"]=="buyer","wrong role")
    require(args.name and args.name not in (".","..") and "/" not in args.name, "invalid order name")
    host = card(root/"trusted.json")["host"]
    async def pending(order, roster, attempt):
        if attempt==1:
            event("pending",roles=sorted(roster))
    result = await buyer.buy(root/"orders"/args.name,identity=link.load_identity(root/"tls"),
                             service=peer(host), authority=host["authority"].encode(),
                             state=root/"state",prompt=args.ids or args.prompt,ids=args.ids is not None,
                             timeout=args.timeout,pending=pending)
    print(json.dumps(result))
