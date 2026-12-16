"""Compare executable Lean decisions with the previous Python oracle."""

import itertools
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "recovery"))
from exit import quote

binary = Path(sys.argv[1]).resolve()
count = 0
for mode, c, now, deadline, turns, latency in itertools.product(
    ["pay", "sweep", "reserve", "guarantee"],
    [0, 1],
    [0, 10, 11, 85],
    [12, 85],
    [1, 36],
    [1, 2],
):
    try:
        expected = (
            quote(
                "test",
                complete=None
                if mode in ("reserve", "guarantee")
                else bool(c)
                if mode == "pay"
                else False,
                now=now,
                deadline=deadline,
                floor=890880,
                fee=5000,
                rent=946560,
                turns=turns,
                latency=latency,
                payment=mode in ("pay", "guarantee"),
            )
            + 5000
        )
    except ValueError:
        expected = None
    received = subprocess.run(
        [
            binary,
            mode,
            str(c),
            str(now),
            str(deadline),
            str(turns),
            str(latency),
            str(5_000_000),
        ],
        text=True,
        stdout=subprocess.PIPE,
        check=False,
    )
    assert received.returncode == int(expected is None)
    received = received.stdout.strip()
    if expected is None:
        assert received.startswith("blocked "), received
    else:
        assert received == f"accepted {expected}", received
        short = subprocess.run(
            [
                binary,
                mode,
                str(c),
                str(now),
                str(deadline),
                str(turns),
                str(latency),
                str(expected - 1),
            ],
            text=True,
            stdout=subprocess.PIPE,
            check=False,
        )
        assert short.returncode == 1
        short = short.stdout
        assert short.startswith(f"short {expected} "), short
    count += 1
print(count, "Lean/Python decisions and every accepted one-lamport boundary passed")
for args, code, fragment in [
    (["pay", "1", "10", "85", "36", "2", "4999"], 1, "short funding fee"),
    (["pay", "1", "10", "85", "0", "2", "5000000"], 2, "unsupported profile"),
    (
        ["pay", "1", str(2**64 - 1), str(2**64 - 1), "36", "2", "5000000"],
        2,
        "clock bound overflow",
    ),
    (["best", "0", "10", "85", "36", "2", "900880"], 0, "accepted 900880"),
    (["ideas"], 0, "Three histories, one bit"),
]:
    r = subprocess.run([binary, *args], text=True, capture_output=True, check=False)
    assert r.returncode == code and fragment in r.stdout + r.stderr, (args, r)
print("CLI refusal statuses, fee boundary, overflow and demos passed")
scope="a"*64
head="b"*64
for request,current,accepted in [(scope,head,True),("c"*64,head,False),(scope,"d"*64,False)]:
    r=subprocess.run([binary,"personal",scope,head,request,current],check=False,text=True,capture_output=True)
    assert r.returncode==int(not accepted),(r.stdout,r.stderr)
print("personal identity handoff passed; this command does not evaluate real recovery resources")

# Exercise the compiled parser and all observations, not just Lean reduction.
binding = [c * 64 for c in "abcd"]
for grant, evidence, available, valid in itertools.product("01", repeat=4):
    args = binding * 2 + [grant, evidence, available] + binding + [valid]
    r = subprocess.run([binary, "finish", *args], text=True, capture_output=True)
    permitted = grant == evidence == "1" and (available == "0" or valid == "1")
    assert r.returncode == int(not permitted), (args, r)
    if permitted:
        expected = "request-reply" if available == "0" else "propose-finish"
        assert r.stdout.startswith(expected), r
canonical = binding * 2 + ["1", "1", "1"] + binding + ["1"]
for index in range(4, 8):
    args = canonical.copy()
    args[index] = "e" * 64
    r = subprocess.run([binary, "finish", *args], text=True, capture_output=True)
    assert r.returncode == 1, (index, r)
for index in range(11, 15):
    args = canonical.copy()
    args[index] = "e" * 64
    r = subprocess.run([binary, "finish", *args], text=True, capture_output=True)
    assert r.returncode == 1 and "replyBinding" in r.stdout, (index, r)
for index, replacement in [(0, "a"*63), (0, "A"*64), (8, "true"), (15, "2")]:
    args = canonical.copy()
    args[index] = replacement
    r = subprocess.run([binary, "finish", *args], text=True, capture_output=True)
    assert r.returncode == 2, (index, replacement, r)
print("finish executable: 16 flag combinations, 8 binding substitutions, 4 malformed inputs passed")
