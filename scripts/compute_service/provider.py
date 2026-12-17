"""A long-running operator. One compute seat, one serialized signer/wallet."""
import asyncio as aio
import contextlib
import select
import os
import time
import signal
import traceback

from . import directory, link, observer
from .vault import Vault
from .runtime import (ROOT, THREADS, card, event, peer, require, run, signer, stop,
                      store, wait_stop)


class Operator:
    def __init__(self, root, custody):
        self.root = root
        self.vault = custody
        self.work = custody.path
        self.signer_dir = self.work / "private"
        self.identity = link.load_identity(self.work/"tls")
        self.public = card(root/"public.json")
        self.number = self.public["role"]
        require(self.number in ("43","45") and self.public["tls"] == self.identity.pin,
                "operator identity changed")
        trust = card(root/"trusted.json")
        self.host = peer(trust["host"])
        self.authority = trust["host"]["authority"].encode()
        self.observer = trust["host"]["witness"].encode()
        self.buyer = peer(trust["buyer"])
        self.socket = self.work / "signer.sock"
        self.roster = self.work / "roster"
        self.lock = aio.Lock()
        self.wake = aio.Event()
        self.signer = self.worker = None
        self.expiry = 0
        self.sealed = True
        self.failures = {}
        self.worker_deadline = 0

    async def discover(self):
        wire = await link.call(self.identity, self.host, "directory", b"")
        offers = directory.accept(self.work/"epochs", self.authority, wire)
        entry = offers[int(self.number)]
        require(entry["tls"] == self.identity.pin, "not enrolled in current directory")
        directory.materialize(self.roster, offers)
        await self.seal()
        self.expiry = entry["expires"]
        self.wall = time.time()

    async def admit(self):
        require(self.sealed,"unsealed provider state")
        # A fresh response for each hold/open prevents a revoked operator
        # from relying on yesterday's cached directory. Protect against
        # local clock rollback even inside an unexpired epoch.
        await self.discover()
        require(self.wall<self.expiry,"admission expired")

    async def sign(self):
        self.signer, pin = await signer(self.work, self.number, self.socket, self.roster)
        require((self.roster/(self.number+".pin")).read_bytes()==pin,
                "directory differs from signing identity")
        await self.seal()

    async def seal(self):
        # No ACK escapes between a mutation and the corresponding sealed head.
        require(self.sealed,"previous vault failure")
        self.sealed = False
        # No cancellation can expose a partial checkpoint to another RPC.
        saving = aio.create_task(aio.to_thread(self.vault.checkpoint))
        try:
            await aio.shield(saving)
        except aio.CancelledError:
            await saving
            raise
        self.sealed = True

    async def checkpoint(self):
        await self.seal()
        self.wake.set()

    async def attest(self, job, phase):
        query = observer.request(job,phase)
        raw = await link.call(self.identity,self.host,
                              "observe" if phase=="activate" else "collect",query)
        if not raw:
            raise BlockingIOError("waiting for a signed decision")
        if phase=="payout":
            size=int.from_bytes(raw[:2],"big")
            reply, provider=raw[2:2+size],raw[2+size:]
            require(0<len(provider)<=512, "missing payout route")
        else:
            reply, provider=raw,None
        observation=observer.verify(self.observer,query,reply,job)
        if provider:
            store(job/"endpoint",provider)
        return observation

    async def activate(self,pin,hello):
        async with self.lock:
            require(pin == self.buyer.pin and hello[:8]==b"DRGACT02", "unexpected activation")
            await self.admit()
            require(self.worker is None or self.worker.returncode is not None, "seat occupied")
            job = self.signer_dir / hello[8:40].hex()
            observation = await self.attest(job,"activate")
            require(not observation["spent"], "spent grant")
            event("observed-funding",height=observation["height"],worker=self.number)
            address=self.work/"compute.sock"
            address.unlink(missing_ok=True)
            env = {k: v for k,v in os.environ.items()
                   if k.startswith(("DPW_","VK_","RAYON_")) or k in ("PATH","LD_LIBRARY_PATH","DREGG_BONSAI_2B_GGUF")}
            env.update(DREGG_COMPACT_ORDER="1", DPW_REAL_WORKER=os.environ["DPW_LIVE_WORKER_BIN"])
            self.worker_deadline=time.monotonic()+600
            self.worker = await aio.create_subprocess_exec(
                ROOT/"compute-private-link","serve",address,self.signer_dir,self.root/"admissions",
                env=env,stdin=aio.subprocess.DEVNULL,stdout=aio.subprocess.DEVNULL,
                start_new_session=False)
            try:
                async with aio.timeout(5):
                    while not address.is_socket():
                        require(self.worker.returncode is None, "worker launch failed")
                        await aio.sleep(.01)
                    return await aio.open_unix_connection(address)
            except BaseException:
                await stop(self.worker)
                raise

    async def payout(self, job):
        # Never let a signer race its own offline payout process.
        observation = await self.attest(job,"payout")
        tick = observation["tick"]
        await stop(self.signer)
        try:
            cmd = [os.environ["MARKET_NODE"], "encrypted-payout", self.signer_dir,
                   job.name, str(tick), job/"endpoint"]
            for phase in ("prepare","submit"):
                env = dict(THREADS, DREGG_LOCAL_WORKER=self.number,
                           DREGG_OPERATOR_WALLET=str(self.work/"wallet/prf"),
                           DREGG_PAYOUT_PHASE=phase)
                rc, terminal = await run(*cmd,env=env,limit=32)
                require(rc==0,"operator claim unresolved")
                if terminal:
                    require(len(terminal)==32, "invalid wallet reply")
                    break
                require(phase=="prepare", "no terminal")
                await self.checkpoint()
                event("sealed-intent",worker=self.number,tick=tick)
            confirmed=await self.attest(job,"payout")
            require(confirmed["terminal"]==terminal.hex(),"observer and wallet disagree")
            store(job/"paid",terminal)
            await self.checkpoint()
            event("settled",worker=self.number,tick=tick)
        finally:
            if self.sealed:
                await self.sign()

    async def monitor(self):
        while True:
            try:
                await aio.wait_for(self.wake.wait(),1)
            except TimeoutError:
                pass
            self.wake.clear()
            async with self.lock:
                require(self.sealed,"operator state not durably sealed")
                # Heartbeats require progress through the actual monitor
                # lock, not just a responsive event loop or a live PID.
                self.pulse()
                if self.signer.returncode is not None:
                    await self.sign()
                if self.expiry and time.time()+5>=self.expiry:
                    try:
                        await self.discover()
                    except Exception as exc:
                        if not self.sealed:
                            raise
                        event("directory-unavailable",reason=type(exc).__name__)
                if self.worker and self.worker.returncode is None:
                    if time.monotonic() < self.worker_deadline:
                        continue
                    await stop(self.worker)
                    event("worker-deadline",worker=self.number)
                for job in sorted(self.signer_dir.glob("*/earned")):
                    if (job.parent/"paid").exists():
                        continue
                    previous, retry_at=self.failures.get(job,(0,0))
                    if time.monotonic()<retry_at:
                        continue
                    self.pulse()
                    try:
                        await self.payout(job.parent)
                        self.failures.pop(job,None)
                    except BlockingIOError:
                        self.failures[job]=(previous,time.monotonic()+1)
                        continue
                    except Exception as exc:
                        if not self.sealed:
                            raise
                        retry=min(60,2**min(previous,6))
                        self.failures[job]=(previous+1,time.monotonic()+retry)
                        event("collection-pending",worker=self.number,reason=type(exc).__name__,retry=retry)

    async def serve(self):
        try:
            await self.discover()
        except Exception:
            if not self.sealed or not self.roster.is_dir():
                raise
            event("recovery-only")
        await self.sign()
        monitor = None
        try:
            gate = link.Signer(self.socket,self.checkpoint,self.lock,admit=self.admit,healthy=lambda: self.sealed)
            server = await link.serve(self.identity,self.public["host"],self.public["port"],
                                      {self.buyer.pin:self.buyer.pem},
                                      streams={"signer":gate,"dpw":(73,self.activate)})
            async with server:
                event("ready",role=self.number,generation=self.vault.generation)
                monitor = aio.create_task(self.monitor())
                shutdown = aio.create_task(wait_stop())
                done,_=await aio.wait((monitor,shutdown),return_when=aio.FIRST_COMPLETED)
                for task in done:
                    task.result()
        finally:
            if monitor:
                shutdown.cancel()
                monitor.cancel()
                with contextlib.suppress(aio.CancelledError):
                    await monitor
            await stop(self.worker)
            await stop(self.signer)


def watch(pid, read_fd, timeout=90, grace=5):
    """Wait for a child session without reaping its leader before cleanup."""
    stopping=False
    deadline=time.monotonic()+timeout
    sent=False

    def shutdown(*_):
        nonlocal stopping,deadline
        stopping=True
        deadline=time.monotonic()+grace
        with contextlib.suppress(ProcessLookupError):
            os.kill(pid,signal.SIGTERM)

    old=signal.signal(signal.SIGTERM,shutdown)
    old_int=signal.signal(signal.SIGINT,shutdown)
    try:
        while os.waitid(os.P_PID,pid,os.WEXITED|os.WNOWAIT|os.WNOHANG) is None:
            if time.monotonic()>=deadline:
                if stopping or sent:
                    os.kill(pid,signal.SIGKILL)
                    break
                sent=True
                event("monitor-timeout")
                os.kill(pid,signal.SIGTERM)
                deadline=time.monotonic()+grace
            if select.select([read_fd],[],[],.2)[0]:
                if not os.read(read_fd,4096):
                    time.sleep(.02)
                elif not stopping and not sent:
                    deadline=time.monotonic()+timeout
        # The session leader is still unreaped, preventing PID reuse.
        with contextlib.suppress(ProcessLookupError):
            os.killpg(pid,signal.SIGKILL)
        _,status=os.waitpid(pid,0)
        return stopping,status
    finally:
        os.close(read_fd)
        signal.signal(signal.SIGTERM,old)
        signal.signal(signal.SIGINT,old_int)


def supervise(args):
    """Restore only the last sealed generation after an unexpected role exit.

    The parent owns vault cleanup. It does not have to trust a crashed
    child to remove decrypted files, or release the signing lock.
    """
    master = os.memfd_create("compute-unlock", os.MFD_CLOEXEC)
    try:
        while os.lseek(master, 0, os.SEEK_CUR) < 32:
            block = os.read(0, 32-os.lseek(master,0,os.SEEK_CUR))
            require(block,"short unlock input")
            os.write(master,block)
            del block
        os.close(0)
        os.open(os.devnull,os.O_RDONLY)
        for attempt in range(4):
            os.lseek(master,0,os.SEEK_SET)
            with Vault(args.root/"vault",args.head/"anchor",master) as custody:
                reader,writer=os.pipe2(os.O_CLOEXEC)
                pid=os.fork()
                if pid==0:
                    os.close(reader)
                    os.setsid()
                    os.close(master)
                    operator=None
                    try:
                        operator=Operator(args.root,custody)
                        operator.pulse=lambda:os.write(writer,b".")
                        aio.run(operator.serve())
                    except BaseException as exc:
                        event("operator-stopped",reason=type(exc).__name__)
                        if os.environ.get("DREGG_PILOT_DEBUG")=="1":
                            traceback.print_exc()
                        # A damaged identity or failed durability barrier
                        # requires reconciliation, never automatic rollback.
                        os._exit(78 if operator is None or not operator.sealed else 1)
                    os._exit(0)
                os.close(writer)
                stopping,status=watch(pid,reader)
                if stopping:
                    return
                if os.waitstatus_to_exitcode(status)==78:
                    raise RuntimeError("operator state requires reconciliation")
                event("restoring",attempt=attempt+1)
            time.sleep(.25*(attempt+1))
        raise RuntimeError("operator restart budget exhausted")
    finally:
        os.close(master)
