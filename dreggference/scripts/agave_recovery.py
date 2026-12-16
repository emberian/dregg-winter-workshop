"""Run short-lived service signers against the private Agave wallet harness."""

import base64
import os
import subprocess
import time

from reverse_order import message, send


class Recovery:
    def __init__(self, mode, rpc, balance, account):
        self.partial = mode in ("partial", "last")
        self.last = mode == "last"
        self.handoff = mode == "handoff"
        self.rpc, self.balance, self.account = rpc, balance, account
        self.actor = None
        self.floor = rpc("getMinimumBalanceForRentExemption", 0)
        self.probes = []
        self.initial = {}

    def stop(self):
        if self.actor is not None:
            if self.actor.poll() is None:
                self.actor.kill()
            self.actor.wait(timeout=5)
            self.actor.stdin.close()
            self.actor.stdout.close()
            self.actor = None

    def start(self):
        assert self.actor is None
        self.actor = subprocess.Popen(
            [
                os.environ["ROW_STAGE_TEST_BINARY"],
                "--ignored",
                "--exact",
                "agave_wallet::recovery::actor",
                "--nocapture",
            ],
            text=True,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        key = message(self.actor, "key")
        assert self.balance(key) == 0
        return key

    def probe(self, bank, wire, role, handle):
        # A real signed transaction with one lamport missing. Simulation
        # leaves the fee and account images intact before the exact retry.
        key = self.writer if role == "writer" else self.successor
        before = self.balance(key)
        result = self.rpc(
            "simulateTransaction",
            base64.b64encode(bytes.fromhex(wire)).decode(),
            {"encoding": "base64", "sigVerify": True, "commitment": "confirmed"},
        )["value"]
        err = result["err"]
        print("one below", role, before, err, (result["logs"] or [])[-2:], flush=True)
        assert self.balance(key) == before
        if role == "closer":
            marker = self.rpc("getMinimumBalanceForRentExemption", 8)
            assert before == marker * 2 + 5000 - 1
            assert err == {"InstructionError": [2, {"Custom": 1}]}
            assert any(
                "insufficient lamports" in line.lower() for line in result["logs"]
            ), result["logs"]
        else:
            assert before == self.floor + 5000 - 1
            assert err == {"InsufficientFundsForRent": {"account_index": 0}}
        send(bank, "topup")
        handle(bank, "resume")
        assert self.balance(key) == before + 1
        self.probes.append([role, before, err])

    def dispatch(self, bank, op, arg, stage, handle, post):
        if op == "floor":
            send(bank, self.floor)
        elif op == "limits":
            size, writer, closer, keeper = map(int, arg.split())
            line = self.rpc("getMinimumBalanceForRentExemption", size)
            assert line <= 2_500_000_000
            self.limits = {
                "writer": writer,
                "closer": closer,
                "keeper": keeper,
                "line": line,
            }
            send(bank, line)
        elif op == "required":
            self.limits["combined"] = int(arg)
            print("before funding", self.limits, flush=True)
            cap = int(os.environ.get("AGAVE_SERVICE_CAP", "2500000000"))
            if self.limits["combined"] > cap:
                raise ValueError("insufficient service capital before funding")
            send(bank, "ok")
        elif op == "writer":
            self.writer = self.start()
            send(bank, self.writer)
        elif op == "plan":
            self.addr, self.reserve, writer, cash, writes, deadline = arg.split()
            self.writes = int(writes)
            self.deadline = int(deadline)
            self.cut = (
                (self.writes if self.last else 3) if self.partial else self.writes + 1
            )
            assert not self.partial or 1 < self.cut <= self.writes
            self.initial["writer"] = int(cash) - int(self.partial)
            assert self.writer == writer and int(cash) <= self.limits["writer"]
            assert stage["line"] <= self.limits["line"]
            send(bank, "ok")
        elif op == "successor":
            assert self.actor is None
            self.successor = self.start()
            role, capital = arg.split()
            assert role not in self.initial
            self.role = role
            self.initial[role] = int(capital)
            assert (
                int(capital) <= self.limits["closer" if role == "departing" else role]
            )
            send(bank, self.successor)
        elif op in ("upload", "rescue"):
            uploading = op == "upload"
            key = self.writer if uploading else self.successor
            role = "writer" if uploading else self.role
            short = (uploading and not self.partial) or role in ("keeper", "closer")
            assert self.balance(key) == self.initial[role] - int(short)
            send(self.actor, op, *arg.split())
            count = 0
            probe = None
            for line in self.actor.stdout:
                if not line.startswith("@"):
                    continue
                tag, _, data = line[1:].strip().partition(" ")
                if tag == "hash":
                    send(
                        self.actor,
                        self.rpc("getLatestBlockhash", {"commitment": "confirmed"})[
                            "value"
                        ]["blockhash"],
                    )
                elif tag == "account":
                    send(self.actor, self.account(data))
                elif tag == "slot":
                    send(self.actor, self.rpc("getSlot", {"commitment": "confirmed"}))
                elif tag == "wait":
                    assert int(data) == self.deadline
                    limit = time.monotonic() + max(
                        35,
                        self.deadline
                        - self.rpc("getSlot", {"commitment": "confirmed"}),
                    )
                    while (
                        slot := self.rpc("getSlot", {"commitment": "confirmed"})
                    ) < self.deadline:
                        if time.monotonic() >= limit:
                            raise TimeoutError("sweep deadline")
                        time.sleep(0.15)
                    stage["sweep_delay_slots"] = slot - self.deadline
                    send(self.actor, slot)
                elif tag == "probe":
                    assert data == role
                    probe = data
                    send(self.actor, "ok")
                elif tag == "post":
                    if probe:
                        self.probe(bank, data, probe, handle)
                        probe = None
                    post(data)
                    count += 1
                    if role == "departing" and count == 15:
                        self.stop()
                        assert self.balance(key) == self.floor
                        assert self.balance(self.addr) == stage["line"] + 25000
                        print("first closer gone", count, "confirmed", flush=True)
                        send(bank, "gone")
                        return
                    if uploading and count == 1:
                        assert self.balance(self.addr) == stage["line"] + 25000
                        assert (
                            self.balance(self.writer)
                            == self.initial["writer"] - int(short) - 5000 - 25000
                        )
                    if uploading and count == self.cut:
                        # The writer loses its process before the last ACK.
                        self.stop()
                        assert self.balance(self.addr) == stage["line"] + 25_000
                        assert self.balance(self.reserve) == 0
                        print("writer gone", count, "confirmed", flush=True)
                        send(bank, "gone")
                        return
                    send(self.actor, "ok")
                elif tag == "finished":
                    assert int(data) == count
                    assert self.actor.wait(timeout=5) == 0
                    self.stop()
                    assert self.balance(self.addr) == 0
                    assert self.balance(self.reserve) == (
                        0 if self.partial else stage["line"]
                    )
                    assert (
                        self.balance(key)
                        == self.initial[role]
                        + (
                            15000
                            if self.partial
                            else 2106000
                            - 2 * self.rpc("getMinimumBalanceForRentExemption", 8)
                        )
                        - count * 5000
                    )
                    writer_spent = (
                        25000 + self.cut * 5000
                        if self.partial
                        else (1 + self.writes) * 5000 - 540000
                    )
                    assert (
                        self.balance(self.writer)
                        == self.initial["writer"] - writer_spent
                    )
                    send(bank, count)
                    return
                else:
                    raise ValueError(tag)
            raise RuntimeError("actor stopped early")
        else:
            raise ValueError(op)
