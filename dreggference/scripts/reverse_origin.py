"""Strict EVM origin for reverse_order.py, on an ephemeral loopback Osaka chain.

The independent local publisher models a trusted Solana bank reader. The
relay can carry or withhold its witness but has no checkpoint authority.

Reuse a route with origin.sibling(). Before paying SOL, a solver must check
the funded vault and adapter identity and derive the PDA independently. A
maker supplies the PDA at funding. The adapter pin is keccak256 of the
program, genesis and PDA while the order is live. A vault refund status of
3 with a live pin still needs collect(terms). Only a cleared pin confirms
payment to the maker. See reverse_origin_batch.py for the concurrent case.
"""
from contextlib import contextmanager
from copy import copy
from functools import lru_cache
from secrets import token_bytes

from row_effects import HERE, VAULT, compile_control, local_osaka, transaction_sender, word

TERMS = "(bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32)"
CLAIM = "(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint128,bytes32,uint64,bytes32,bytes16)"


@lru_cache(maxsize=1)
def adapter():
    types = (HERE.parent / "evm/src/DreggFiTypes.sol").read_text()
    source = (HERE / "ReverseOrigin.sol.in").read_text().split("\n", 2)[2]
    return compile_control(types + "\n" + source, "ReverseOrigin")


def raw(s):
    return bytes.fromhex(s[2:])


def addr(address):
    return "0x" + address.hex()


def padded(address):
    return bytes(12) + address


@contextmanager
def reverse_origin():
    code = adapter()
    with local_osaka() as rpc:
        yield Origin(rpc, code)


class Origin:
    chain_id = 31337
    principal = 10**15
    grace = 10
    pool_id = word(123)

    def __init__(self, rpc, code):
        self.rpc, self.code = rpc, code
        accounts = list(map(raw, rpc("eth_accounts")))
        self.maker, self.payout, self.authority = accounts[1:4]
        self.deploy, self.funder, self.signer, self.courier, self.backup = (
            transaction_sender(rpc, n) for n in (0, 1, 3, 4, 5))
        self.active = {}
        self.costs = {}
        self.rejections = []
        self.vault = self.deploy_lean(VAULT)
        self.bridge = self.deploy_lean(VAULT.with_name("DreggFiSpineBridge.init.bin"))
        self.scope = self.digest(b"DRGPOOL5/EVM/SCOPE/v1" + self.chain_id.to_bytes(8, "big")
                                 + self.vault + self.pool_id)

    def sibling(self, maker=6, solver=7):
        """A fresh order on the same initialized vault, adapter and Spine."""
        if not hasattr(self, "wrapper"):
            raise ValueError("prepare the route first")
        other = copy(self)
        accounts = self.rpc("eth_accounts")
        other.maker, other.payout = raw(accounts[maker]), raw(accounts[solver])
        other.funder = transaction_sender(self.rpc, maker)
        other.costs, other.rejections = {}, []
        return other

    def pin(self):
        return self.view(self.wrapper, "pin(bytes32)", self.id)

    def digest(self, data):
        return raw(self.rpc("web3_sha3", addr(data)))

    def sig(self, name):
        return self.digest(name.encode())[:4]

    def view(self, contract, name, data=b"", *, block="latest"):
        call = dict(to=addr(contract), data=addr(self.sig(name) + data))
        return raw(self.rpc("eth_call", call, block))

    def observation(self, intent, block="latest"):
        """One keyed ReverseObservation. Each participant makes its own read."""
        header = self.rpc("eth_getBlockByNumber", block, False)
        height = header["number"]

        def read(contract, name):
            return self.view(contract, name + "(bytes32)", intent, block=height)

        escrow = read(self.vault, "crossChainEscrows")
        deadline = read(self.vault, "refundDeadlines")
        pin = read(self.wrapper, "pin")
        assert len(escrow) == 320 and len(deadline) == len(pin) == 32
        assert self.rpc("eth_getBlockByNumber", height, False)["hash"] == header["hash"]
        return header, escrow, int.from_bytes(deadline, "big"), pin

    def balance(self, address, block="latest"):
        return int(self.rpc("eth_getBalance", addr(address), block), 16)

    def send(self, name, sender, data, contract=None, value=0, **options):
        receipt = sender(data, addr(contract) if contract else None, value=value, **options)
        gas = int(receipt["gasUsed"], 16)
        self.costs[name] = dict(gas=gas, fee_wei=gas * int(receipt["effectiveGasPrice"], 16),
                                calldata=len(data),
                                tx=receipt["transactionHash"])
        return receipt

    def reject(self, name, sender, data, contract, value=0):
        sender(data, addr(contract), False, value=value)
        self.rejections.append(name)

    def deploy_lean(self, path):
        r = self.send(path.name, self.deploy, path.read_bytes())
        assert raw(self.rpc("eth_getCode", r["contractAddress"], "latest")) == (
            path.with_suffix("").with_suffix(".bin").read_bytes())
        return raw(r["contractAddress"])

    def order_entropy(self):
        return token_bytes(32), token_bytes(32)

    def prepare(self, target_scope, invoice_pin, commitment, lamports, expiry, program, genesis, pda_fn):
        assert all(len(x) == 32 for x in (target_scope, invoice_pin, commitment, program, genesis))
        assert 0 < lamports < 2**64 and expiry > 100
        self.expiry = expiry
        start = max(1, expiry - 3600)
        if not hasattr(self, "wrapper") or start > self.timestamp():
            self.rpc("anvil_setTime", start * 1000)
        bus = self.digest(program + genesis + target_scope) + invoice_pin[:16]
        nf, nonce = self.order_entropy()
        sell = self.principal.to_bytes(16, "big")
        buy = lamports.to_bytes(16, "big")
        prefix = self.scope + target_scope + nf + bytes(32)
        owners = invoice_pin + padded(self.maker) + commitment
        self.terms = (prefix + sell + bytes(32) + buy + owners + expiry.to_bytes(8, "big") + bus + nonce)
        self.abi = (prefix + word(self.principal) + bytes(32) + word(lamports) + owners + word(expiry)
                    + bus + bytes(16) + nonce)
        self.id = self.digest(b"DRGXC/TERMS/v1" + self.terms)
        self.account = program + genesis + pda_fn(self.id)
        assert len(self.account) == 96
        if not hasattr(self, "wrapper"):
            args = b"".join(map(padded, (self.vault, self.bridge, self.authority)))
            args += target_scope + program + genesis + self.pool_id
            receipt = self.send("adapter", self.deploy, self.code + args)
            self.wrapper = raw(receipt["contractAddress"])
            self.wrapper_code = raw(self.rpc("eth_getCode", addr(self.wrapper), "latest"))
        self.verify_route(target_scope, program, genesis)
        self.spine = self.view(self.bridge, "spineScope()")
        self.key = self.digest(b"DRGXC/FILLKEY/v1" + self.id + target_scope)
        self.expected = (padded(self.wrapper) + bytes(32) + word(self.principal) + word(expiry)
                         + target_scope + self.key + padded(self.maker) + bus + bytes(16))
        return self.terms

    def verify_route(self, target_scope, program, genesis, *, block="latest"):
        """The local deployer pins the exact initialized adapter, including its immutables."""
        def getter(contract, name):
            return self.view(contract, name, block=block)

        assert int(self.rpc("eth_chainId"), 16) == self.chain_id
        assert self.wrapper_code and raw(self.rpc("eth_getCode", addr(self.wrapper), block)) == self.wrapper_code
        for name, expected in (("vault", padded(self.vault)), ("spine", padded(self.bridge)),
                               ("target", target_scope), ("authority", padded(self.authority)),
                               ("program", program), ("genesis", genesis)):
            assert getter(self.wrapper, name + "()") == expected
        assert getter(self.vault, "poolScope()") == self.scope
        assert getter(self.vault, "finalityGracePeriod()") == word(self.grace)
        assert getter(self.vault, "spineBridge()") == padded(self.wrapper)
        assert getter(self.vault, "proofVerifier()") == padded(self.wrapper)
        assert getter(self.bridge, "proofVerifier()") == padded(self.wrapper)

    def escrow(self):
        return self.view(self.vault, "crossChainEscrows(bytes32)", self.id)

    def check(self, status):
        assert self.escrow() == self.expected + word(status)
        assert self.pin() == (self.digest(self.account) if status in (1, 4) else bytes(32))
        liability = sum(self.active.values())
        assert self.view(self.vault, "vaultLiability(bytes32)", bytes(32)) == word(liability)
        assert self.balance(self.vault) == liability and self.balance(self.wrapper) == 0

    def fund(self, terms, *, funding_limit=None):
        if self.terms != terms:
            raise ValueError("approval does not match the prepared terms")
        call = self.sig(f"fund({TERMS},bytes32)") + self.abi + self.account[-32:]
        # Fault controls run in a disposable branch. An intentionally
        # rejected transaction must not spend the real order's fee budget.
        def control(name, actor, value):
            snapshot = self.rpc("evm_snapshot")
            try:
                self.reject(name, actor, call, self.wrapper, value)
            finally:
                if not self.rpc("evm_revert", snapshot):
                    raise RuntimeError("could not restore control branch")
        control("wrong maker", self.courier, self.principal)
        control("underfunded", self.funder, self.principal - 1)
        before = self.balance(self.maker)
        receipt = self.send("fund", self.funder, call, self.wrapper, self.principal,
                            funding_limit=funding_limit)
        if funding_limit:
            gas, price = funding_limit
            tx = self.rpc("eth_getTransactionByHash", receipt["transactionHash"])
            assert (int(tx["gas"], 16), int(tx["maxFeePerGas"], 16)) == (gas, price)
            assert int(tx["maxPriorityFeePerGas"], 16) == 0
        debit = before - self.balance(self.maker)
        assert debit == self.principal + self.costs["fund"]["fee_wei"]
        self.costs["fund"]["debit_wei"] = debit
        self.active[self.id] = self.principal
        control("duplicate funding", self.funder, self.principal)
        self.check(1)

    def bank_proof(self, checkpoint, others):
        records = [*others, checkpoint]
        if any(len(r) < 96 or r[:64] != self.account[:64] for r in records):
            raise ValueError("foreign program or genesis in bank")
        if len({r[64:96] for r in records}) != len(records):
            raise ValueError("duplicate account in bank")
        level = [self.digest(b"JSP2REV1/ACCOUNT/v1" + r) for r in records]
        path = []
        position = index = len(level) - 1
        while len(level) > 1:
            if len(level) % 2:
                level.append(bytes(32))
            path.append(level[position ^ 1])
            position >>= 1
            level = [self.digest(b"DRGSPV02/EVM/NODE/v1" + left + right)
                     for left, right in zip(level[::2], level[1::2])]
        return level[0], index, path

    def timestamp(self):
        return int(self.rpc("eth_getBlockByNumber", "latest", False)["timestamp"], 16)

    def relay(self, checkpoint, index, path):
        data = self.sig(f"relay({TERMS},bytes,uint256,bytes32[])") + self.abi
        data += word(544) + word(index) + word(800)
        return data + word(197) + checkpoint + bytes(27) + word(len(path)) + b"".join(path)

    def collect(self):
        return self.sig(f"collect({TERMS})") + self.abi

    def publish_checkpoint(self, checkpoint, publish):
        """Direct RPC control. The proof-gated runner installs a contract as authority."""
        self.send("publish", self.signer, publish, self.wrapper)
        self.reject("duplicate checkpoint", self.signer, publish, self.wrapper)

    def finish(self, checkpoint, others=(), *, split_refund=False, before_collect=None):
        """Publish only the trusted bank read. Anyone can relay its opening."""
        if len(checkpoint) != 197 or checkpoint[:136] != self.account + b"JSP2REV1" + self.id:
            raise ValueError("foreign target outcome")
        filled = checkpoint[136] == 1
        when = int.from_bytes(checkpoint[137:145], "big")
        # The route is a quote. An open solver may win instead. Only the
        # actual winner in the canonical bank record may receive the ETH.
        payee = checkpoint[-20:]
        if (checkpoint[136] not in (1, 2) or (when <= self.expiry) != filled
                or (payee != bytes(20)) != filled
                or checkpoint[145:177] == bytes(32)):
            raise ValueError("unexpected target outcome or recipient")
        root, index, path = self.bank_proof(checkpoint, others)
        publish = self.sig("publish(bytes32)") + root
        relay = self.relay(checkpoint, index, path)
        height = int.from_bytes(self.view(self.bridge, "finalizedHeight()"), "big")
        finalize = self.sig(f"finalizeOriginRefund({TERMS})") + self.abi
        request = self.sig(f"requestOriginRefund({TERMS},bytes)") + self.abi + word(480) + word(0)
        challenge = {}

        self.reject("untrusted publisher", self.courier, publish, self.wrapper)
        self.reject("missing checkpoint", self.courier, relay, self.wrapper)
        # The trusted bank has advanced through expiry (fill) or the
        # following second (explicit expiry). Publish only after that.
        if self.timestamp() <= max(when, self.expiry):
            self.rpc("evm_setNextBlockTimestamp", max(when, self.expiry) + 1)
        self.publish_checkpoint(checkpoint, publish)
        assert self.view(self.wrapper, "bank(bytes32)", root) == word(1)
        if not filled and self.timestamp() < self.expiry + self.grace:
            self.rpc("evm_setNextBlockTimestamp", self.expiry + self.grace)
            self.reject("request exactly at grace", self.courier, relay, self.wrapper)

        # No delivery for a day. Neither the original funder nor a stranger
        # can open a timer or take principal directly from the Lean vault.
        if self.timestamp() < self.expiry + 86400:
            self.rpc("evm_setNextBlockTimestamp", self.expiry + 86400)
        self.reject("maker timer without outcome", self.funder, request, self.vault)
        self.reject("unrequested refund", self.courier, finalize, self.vault)
        claim = (root + self.spine + self.terms[32:64] + self.id + self.key + bytes(32)
                 + padded(self.maker) + bytes(32) + self.key + word(self.expiry) + self.abi[352:416])
        direct = self.sig(f"settleOriginEscrowViaSpine({TERMS},{CLAIM},uint256,bytes32[])")
        direct += self.abi + claim + word(0) + word(896) + word(0)
        self.reject("direct claim without authenticated outbox", self.courier, direct, self.vault)
        changes = {"program": 0, "genesis": 32, "PDA": 64, "intent": 104,
                   "kind": 136, "timestamp": 144, "payer": 145, "payee": 196}
        for name, offset in changes.items():
            altered = bytearray(relay)
            altered[4 + 544 + 32 + offset] ^= 1
            self.reject("changed " + name, self.courier, altered, self.wrapper)
        if path:
            self.reject("changed sibling", self.courier, relay[:-1] + bytes([relay[-1] ^ 1]), self.wrapper)
        self.check(1)
        winner = payee if filled else self.payout
        maker = self.balance(self.maker)
        solver = self.balance(winner)
        self.send("payout" if filled else "request", self.backup, relay, self.wrapper)
        if not filled:
            self.check(4)
            assert self.balance(self.maker) == maker
            deadline = int.from_bytes(self.view(self.vault, "refundDeadlines(bytes32)", self.id), "big")
            challenge = dict(requested=self.escrow().hex(), requested_pin=self.pin().hex(), deadline=deadline)
            self.rpc("evm_setNextBlockTimestamp", deadline)
            self.reject("finalize exactly at deadline", self.courier, finalize, self.vault)
            self.check(4)
            self.rpc("evm_setNextBlockTimestamp", deadline + 1)
            if split_refund:
                self.send("finalize", self.courier, finalize, self.vault)
                assert self.escrow() == self.expected + word(3)
                assert self.pin() == self.digest(self.account)
                assert self.balance(self.wrapper) == self.principal
                assert self.balance(self.maker) == maker
                challenge.update(uncollected=self.escrow().hex(), uncollected_pin=self.pin().hex())
            collection = before_collect() if before_collect else self.collect()
            self.send("refund", self.backup, collection, self.wrapper)
        del self.active[self.id]
        maker_delta = self.balance(self.maker) - maker
        solver_delta = self.balance(winner) - solver
        assert maker_delta == (self.principal if not filled or payee == self.maker else 0)
        assert solver_delta == (self.principal if filled else 0)
        assert self.view(self.bridge, "finalizedHeight()") == word(height + int(filled))
        self.reject("replayed outcome", self.courier, relay, self.wrapper)
        self.reject("duplicate collection", self.courier, self.collect(), self.wrapper)
        self.reject("refund after terminal", self.courier, finalize, self.vault)
        self.check(2 if filled else 3)
        return dict(outcome="paid" if filled else "refunded", escrow=self.escrow().hex(),
                    terminal_pin=self.pin().hex(),
                    maker_delta=maker_delta, solver_delta=solver_delta, wei=self.principal, payee=payee.hex(),
                    terms=self.terms.hex(), intent=self.id.hex(), checkpoint=checkpoint.hex(),
                    chain_id=self.chain_id, pool_id=self.pool_id.hex(), spine=self.spine.hex(),
                    vault=self.vault.hex(), bridge=self.bridge.hex(), wrapper=self.wrapper.hex(),
                    publisher=self.authority.hex(), root=root.hex(), index=index,
                    siblings=[p.hex() for p in path], costs=self.costs, rejected=self.rejections, **challenge)
