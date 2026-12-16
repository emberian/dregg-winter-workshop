"""Private Osaka replay of funded orders against archived Agave captures.
No remote RPC. The former signer is deliberately denied publication.
"""

import argparse
import os
import subprocess
from tempfile import TemporaryDirectory
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[2] / "consensus/agave"
sys.path.append(str(HERE.parent))
from reverse_origin import Origin, adapter, addr, padded, raw
from row_effects import compile_control, local_osaka, word
import bank_footer
import fast_cert
import image_book

unhex = bytes.fromhex


def encode(*parts):
    fixed = bytearray()
    tail = bytearray()
    for part in parts:
        if isinstance(part, int):
            fixed.extend(word(part))
        elif isinstance(part, tuple):
            (data,) = part
            fixed.extend(word(len(parts) * 32 + len(tail)))
            tail.extend(word(len(data)) + data + bytes(-len(data) % 32))
        else:
            assert len(part) == 32
            fixed.extend(part)
    return bytes(fixed + tail)


def flip(data, i):
    return data[:i] + bytes([data[i] ^ 1]) + data[i + 1 :]


def serialize(key, img):
    return (
        img["lamports"].to_bytes(8, "little")
        + unhex(img["data"])
        + bytes([img["executable"]])
        + unhex(img["owner"])
        + key
    )


class GatedOrigin(Origin):
    def order_entropy(self):
        t = self.captured
        return t[64:96], t[344:]

    def request(self, policy, record):
        t = self.captured = unhex(policy["terms"])
        fields = (
            t[32:64],
            t[192:224],
            t[256:288],
            int.from_bytes(t[176:192], "big"),
            int.from_bytes(t[288:296], "big"),
            record[:32],
            record[32:64],
        )
        marker = lambda intent: self.view(self.authority, "outcome(bytes32)", intent)
        assert self.prepare(*fields, marker) == t
        assert self.account == record[:96]
        assert self.digest(self.account) == unhex(policy["pin"])
        self.fund(t)

    def publish_checkpoint(self, checkpoint, publish):
        self.reject("previous signer", self.signer, publish, self.wrapper)
        sig = self.sig("publish(address,bytes32,bytes,uint64,uint64,bool)")

        def call(bank, record, prior, current, mode):
            return sig + encode(
                padded(self.wrapper), bank, (record,), prior, current, int(mode)
            )

        args = (self.old, self.new, self.credit)
        for label, data in [
            ("different bank", call(flip(self.bank, 0), checkpoint, *args)),
            ("different marker time", call(self.bank, flip(checkpoint, 144), *args)),
            ("different outcome address", call(self.bank, flip(checkpoint, 65), *args)),
            ("different postimage", call(self.bank, flip(checkpoint, 196), *args)),
            (
                "different balance",
                call(self.bank, checkpoint, self.old, self.new + 1, self.credit),
            ),
            (
                "different credit mode",
                call(self.bank, checkpoint, self.old, self.new, not self.credit),
            ),
            (
                "different prior balance",
                call(self.bank, checkpoint, self.old + 2, self.new, self.credit),
            ),
        ]:
            self.reject(label, self.courier, data, self.authority)
        self.check(1)
        admit = call(self.bank, checkpoint, *args)
        self.reject("other receiver", self.courier, flip(admit, 35), self.authority)
        self.send("publish", self.courier, admit, self.authority)
        self.reject("duplicate checkpoint", self.backup, admit, self.authority)


class Run:
    def __init__(self, origin, anchor, target, codes, body, path):
        self.path = path
        self.o = origin
        self.bills = []
        self.images = {}
        self.vector_checks = []
        self.phase = "setup"

        def deploy(name, args=b""):
            r = self.tx(name, codes[name] + args, None)
            return raw(r["contractAddress"])

        cert = deploy("FastCert", encode((fast_cert.key(anchor),)))
        footer = deploy("BankFooter")
        xof = deploy("AccountXof")
        self.book = deploy("ImageBook", padded(xof))
        # The immutable wrapper is the third CREATE by the vault deployer.
        deployer = raw(origin.rpc("eth_accounts")[0])
        self.receiver = origin.digest(bytes.fromhex("d694") + deployer + bytes([2]))[
            -20:
        ]
        self.enroll = encode(
            *map(padded, [cert, footer, xof, self.book]),
            unhex(anchor["genesis"]),
            unhex(anchor["program"]),
            target,
            body,
            padded(self.receiver),
            int(path is not None),
        )
        self.gate = deploy("BankGate", self.enroll)
        self.wrong_gate = None
        if any(body):
            # Disposable control: the same authority and bank but a different
            # independently selected deployment body.
            self.wrong_gate = raw(
                origin.backup(
                    codes["BankGate"] + flip(self.enroll, len(self.enroll) - 65)
                )["contractAddress"]
            )
        origin.authority = self.gate
        self.program_data = origin.view(self.gate, "programData()")

    def tx(self, name, data, contract):
        receipt = self.o.courier(data, addr(contract) if contract else None)
        self.bills.append(
            dict(
                phase=self.phase,
                operation=name,
                gas=int(receipt["gasUsed"], 16),
                size=len(data),
            )
        )
        return receipt

    def vector(self, key, image):
        if not image:
            return bytes(2048)
        body = serialize(key, image)
        if body not in self.images:

            def send(sig, args):
                return self.tx(sig, self.o.sig(sig) + args, self.book)

            if self.path is not None and key == self.program_data:

                def reprice(head, siblings):
                    return self.o.sig("reprice(bytes,bytes)") + encode(
                        (head,), (siblings,)
                    )

                head = body[:1024]
                for label, bad in [
                    ("other code", reprice(flip(head, 99), self.path)),
                    ("other code path", reprice(head, flip(self.path, 33))),
                    ("truncated path", reprice(head, self.path[:-32])),
                    ("zero lamports", reprice(bytes(8) + head[8:], self.path)),
                ]:
                    self.o.reject(label, self.o.backup, bad, self.gate)
                self.o.reject(
                    "other path enrollment",
                    self.o.backup,
                    reprice(head, self.path),
                    self.wrong_gate,
                )
                tx = self.tx("reprice", reprice(head, self.path), self.gate)
                (log,) = tx["logs"]
                event = raw(log["data"])
                assert event[:64] == word(32) + word(2048)
                v = event[64:]
            else:
                v = image_book.prepare(
                    body, send, lambda sig, args: self.o.view(self.book, sig, args)
                )
            assert len(v) == 2048
            self.images[body] = v
            self.vector_checks.append(sha256(v).hexdigest())
        return self.images[body]

    def bank(self, w, name):
        self.phase = name
        edge = bytearray(
            unhex(w["parent_inner"] + w["parent_raw"])
            + w["signatures"].to_bytes(8, "little")
        )
        for row in w["changes"]:
            key = unhex(row["key"])
            edge.extend(
                key + self.vector(key, row["old"]) + self.vector(key, row["new"])
            )
        clock = next(
            row
            for row in w["changes"]
            if row["key"]
            == "06a7d51718c774c928566398691d5eb68b5eb8a39b4b6d5c73555b2100000000"
        )
        clocks = b"".join(
            serialize(unhex(clock["key"]), clock[k])[:48] for k in ("old", "new")
        )
        edge = bytes(edge)
        block = unhex(w["block"])
        vote = fast_cert.pack(w)
        opening = bank_footer.pack(w)
        sig = self.o.sig("admit(bytes32,uint64,bytes,bytes,bytes,bytes)")

        def call(b=block, s=vote, f=opening, e=edge, c=clocks):
            return sig + encode(b, w["slot"], (s,), (f,), (e,), (c,))

        bank = unhex(w["bank"])
        time = lambda: self.o.view(self.gate, "executionTime(bytes32)", bank)
        assert time() == word(0)
        for label, data in [
            ("changed block", call(b=flip(block, 0))),
            ("changed signature", call(s=flip(vote, 20))),
            ("changed shred", call(f=flip(opening, len(opening) - 1))),
            ("changed signature count", call(e=flip(edge, 2080))),
            ("changed parent vector", call(e=flip(edge, 67))),
            (
                "swapped keys",
                call(e=edge[:2088] + edge[6216:10344] + edge[2088:6216] + edge[10344:]),
            ),
            ("zero change", call(e=edge[:4168] + edge[2120:4168] + edge[6216:])),
            ("omitted row", call(e=edge[:-4128])),
            ("repeated key", call(e=edge + edge[-4128:])),
            ("changed XOF", call(e=flip(edge, len(edge) - 1))),
            ("changed clock", call(c=flip(clocks, 40))),
        ]:
            self.o.reject(label, self.o.backup, data, self.gate)
            assert time() == word(0)
        if self.wrong_gate:
            self.o.reject(
                "different genesis program", self.o.backup, call(), self.wrong_gate
            )
            assert self.o.view(self.wrong_gate, "executionTime(bytes32)", bank) == word(
                0
            )
        # Direct calls cannot manufacture checked substate.
        self.o.reject(
            "no direct change installation",
            self.o.backup,
            self.o.sig("verifyState(bytes32,bytes32,bytes)")
            + encode(bank, unhex(w["last"]), (edge,)),
            self.gate,
        )
        receipt = self.tx("admit", call(), self.gate)
        assert self.o.view(self.gate, "checkedBlock(uint64)", word(w["slot"])) == block
        assert time() == word(int.from_bytes(clocks[40:48], "little"))
        self.o.reject("repeated admission", self.o.backup, call(), self.gate)
        print(name, len(edge), len(self.bills), int(receipt["gasUsed"], 16), flush=True)


def rust_helper(source, data=b""):
    lib = Path(os.environ["BLAKE3_RLIB"]).resolve()
    with TemporaryDirectory() as work:
        exe = Path(work) / "path"
        subprocess.run(
            [
                "rustc",
                "--edition=2021",
                "--extern",
                f"blake3={lib}",
                "-L",
                f"dependency={lib.parent}",
                str(HERE / source),
                "-o",
                str(exe),
            ],
            cwd=HERE.parents[2],
            check=True,
        )
        return subprocess.check_output([exe], input=data)


def program_path(image):
    """Compute the receiver digest and untrusted path from approved bytes."""
    data = rust_helper("code_path.rs", image)
    assert len(data) == 32 + 384
    return data[:32], data[32:]


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    codes = {
        name: compile_control((HERE / (name + ".sol")).read_text(), name)
        for name in ("BankGate", "BankFooter", "FastCert", "ImageBook", "AccountXof")
    }
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--path",
        action="store_true",
        help="Authenticate code by a path under the approved zero-balance image",
    )
    mode.add_argument(
        "--assume-code-history",
        action="store_true",
        help="Run7 control with an external deployment assumption",
    )
    parser.add_argument(
        "--zero-book",
        action="store_true",
        help="Precompute fixed zero subtree constants with --path",
    )
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.zero_book:
        if not args.path:
            parser.error("--zero-book requires --path")
        source = (
            (HERE / "ImageBook.sol").read_text()
            + "\n"
            + rust_helper("zero_book.rs").decode()
        )
        codes["ImageBook"] = compile_control(source, "ZeroBook")
    path = None
    if not args.assume_code_history:
        pins = json.loads((DATA.parent / "research/deployment/pins.json").read_text())
        with gzip.open(DATA / "code-opening.json.gz") as f:
            source = json.load(f)
        rows = {}
        for name in ("credit", "expire", "second"):
            w = source[name]
            for row in w["changes"]:
                for side in ("old", "new"):
                    img = row[side]
                    if img is not None:
                        ref = img.pop("data_ref")
                        img["data"] = source["blobs"][ref]
                        assert sha256(unhex(img["data"])).hexdigest() == ref
            rows[name + ".json"] = w
        results = source["results"]
        code = next(
            unhex(s)
            for s in source["blobs"].values()
            if sha256(unhex(s)[45:]).hexdigest() == pins["anchor"]["elf"]
        )
        program_data = unhex(
            "53b68b9de82455606ec81bb6cde9d6eaa0e251051835ae023a2f3be387febee2"
        )
        loader = unhex(
            "02a8f6914e88a1b0e210153ef763ae2b00c2b93d16c124d2c0537a1004800000"
        )
        metadata = bytes.fromhex("03000000") + bytes(8) + b"\x01" + bytes(32)
        image = bytes(8) + metadata + code[45:] + bytes(1) + loader + program_data
        assert len(image) == 2382462
        if args.path:
            body, path = program_path(image)
        else:
            body = image_book.commitment(image)
    else:
        pins = json.loads((DATA / "pins.json").read_text())
        with gzip.open(DATA / "changes.json.gz") as f:
            rows = json.load(f)
        results = json.loads((DATA / "results.json").read_text())
        body = bytes(32)
    policy = pins["policy"]
    code = adapter()
    with local_osaka() as rpc:
        primary = GatedOrigin(rpc, code)
        run = Run(
            primary,
            pins["anchor"],
            unhex(policy["credit"]["terms"])[32:64],
            codes,
            body,
            path,
        )
        if args.zero_book:

            def cached(data):
                return primary.view(
                    run.book,
                    "cached(uint32,uint8,bytes32)",
                    word(1) + word(1) + sha256(data).digest(),
                )

            assert cached(bytes(1024)) == word(1)
            changed = flip(bytes(1024), 709)
            assert cached(changed) == word(0)
            snap = rpc("evm_snapshot")
            primary.courier(
                primary.sig("cache(uint32,bytes)") + encode(1, (changed,)),
                addr(run.book),
            )
            assert cached(changed) == word(1)
            assert rpc("evm_revert", snap) and cached(changed) == word(0)
        orders = {}
        for i, name in enumerate(("credit", "expire", "second")):
            o = primary if i == 0 else primary.sibling(4 + 2 * i, 5 + 2 * i)
            w = rows[name + ".json"]
            record = unhex(w["record"])
            assert policy[name]["genesis"] == pins["anchor"]["genesis"]
            assert w["slot"] == policy[name]["slot"]
            assert record[:64] == unhex(
                pins["anchor"]["program"] + pins["anchor"]["genesis"]
            )
            o.request(policy[name], record)
            assert o.wrapper == run.receiver and o.authority == run.gate
            assert o.view(o.wrapper, "authority()") == padded(run.gate)
            assert o.view(run.gate, "approvedBody()") == body
            assert o.view(run.gate, "genesis()") == record[32:64]
            assert o.view(run.gate, "program()") == record[:32]
            o.bank = unhex(w["bank"])
            change = next(x for x in w["changes"] if unhex(x["key"]) == o.account[-32:])
            o.old = change["old"]["lamports"] if change["old"] else 0
            o.new = change["new"]["lamports"]
            o.credit = i == 0 or bool(policy[name].get("reobserved"))
            orders[name] = o
        print("three funded escrows", flush=True)
        for name in ("credit", "expire"):
            run.bank(rows[name + ".json"], name)
        replay = {}
        for name, o in orders.items():
            result = o.finish(unhex(rows[name + ".json"]["record"]), split_refund=True)
            expect = results["fill" if name == "credit" else name]
            for field in ["root", "terms", "outcome", "solver_delta", "maker_delta"]:
                assert result[field] == expect[field], field
            replay[name] = {
                k: result[k]
                for k in (
                    "outcome",
                    "root",
                    "intent",
                    "solver_delta",
                    "maker_delta",
                    "rejected",
                )
            }
            replay[name]["costs"] = {k: v["gas"] for k, v in o.costs.items()}
            print(
                name,
                result["outcome"],
                result["solver_delta"],
                result["maker_delta"],
                len(result["rejected"]),
                flush=True,
            )
        phases = {}
        for phase in ("setup", "credit", "expire"):
            bills = [b for b in run.bills if b["phase"] == phase]
            phases[phase] = dict(
                txs=len(bills),
                gas=sum(b["gas"] for b in bills),
                peak=max(b["gas"] for b in bills),
                calldata=sum(b["size"] for b in bills),
                by_action={
                    op: sum(b["gas"] for b in bills if b["operation"] == op)
                    for op in sorted(set(b["operation"] for b in bills))
                },
            )
            print(
                phase,
                len(bills),
                sum(b["gas"] for b in bills),
                max(b["gas"] for b in bills),
                sum(b["size"] for b in bills),
            )
        for name, o in orders.items():
            print(name, {k: v["gas"] for k, v in o.costs.items()})

        stats = dict(
            profile="Run7"
            if args.assume_code_history
            else "Run10 path + zero book"
            if args.zero_book
            else "Run10 path"
            if args.path
            else "Run10",
            authority=run.gate.hex(),
            genesis=pins["anchor"]["genesis"],
            body=body.hex(),
            phases=phases,
            orders=replay,
        )
        stats["total_gas"] = sum(v["gas"] for v in phases.values()) + sum(
            sum(v["costs"].values()) for v in replay.values()
        )
        stats["successful_transactions"] = sum(v["txs"] for v in phases.values()) + sum(
            len(v["costs"]) for v in replay.values()
        )
        stats["account_vectors"] = run.vector_checks
        print(
            "Successful path including setup",
            stats["successful_transactions"],
            stats["total_gas"],
        )
        if args.report:
            with args.report.open("x") as out:
                json.dump(stats, out, indent=2)
                out.write("\n")


if __name__ == "__main__":
    main()
