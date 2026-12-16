#!/usr/bin/env python3
"""Review and run the local service_network demo, preserving its result and bill."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")) / "debug/examples/service_network"
MAX_AMOUNT = (1 << 53) - 1
GUARANTEE = "Local model replay and Pool5 settlement checked. No live transfer or portable proof."


class Refused(Exception):
    pass


def quote(text):
    if not re.fullmatch(r"[0-9]{1,16}", text) or not 1 <= int(text) <= MAX_AMOUNT:
        raise argparse.ArgumentTypeError("choose a positive, exactly representable quote budget")
    return int(text)


def parse():
    parser = argparse.ArgumentParser(
        allow_abbrev=False,
        description="Run the local Bonsai service demo on a Pool5 fixture. Review only unless --approve is present.",
        epilog="No wallet or RPC. Workers see the fixed test prompt. Keep the private bill outside the checkout.",
    )
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--synthetic", action="store_true", help="four-layer test model")
    modes.add_argument("--registered-local", type=Path, metavar="GGUF", help="pinned Bonsai 2B on this machine")
    parser.add_argument("--budget", required=True, type=quote, metavar="QUOTE",
                        help="maximum approved reservation plus fees")
    parser.add_argument("--tier", choices=("Everyday80", "Standard128"), default="Everyday80",
                        help="Pool5 proof tier (default Everyday80)")
    parser.add_argument("--bill", "--receipt", type=Path, metavar="FILE", help="new private JSON file, required on approval")
    parser.add_argument("--result", type=Path, metavar="FILE", help="new private token file (default BILL.result.json)")
    parser.add_argument("--order-pin", type=Path, metavar="FILE", help="also retain the private controller reference in a separate new file")
    parser.add_argument("--approve", action="store_true", help="execute the reviewed local purchase")
    parser.add_argument("--executable", type=Path, default=DEFAULT, help="trusted local service_network binary")
    return parser.parse_args()


def run_environment(args):
    env = dict(DSIG_THREADS="2", RAYON_NUM_THREADS="2", DREGG_AUCTION_TIER=args.tier,
               DREGG_SERVICE_BUDGET=str(args.budget))
    if args.registered_local:
        if not args.registered_local.is_file():
            raise Refused("Missing registered model file. Nothing started.")
        env["DREGG_BONSAI_2B_GGUF"] = str(args.registered_local.resolve())
    return env


def describe(args):
    exe = args.executable.resolve()
    if not exe.is_file() or not os.access(exe, os.X_OK):
        raise Refused("Missing service_network binary. Build the SDK example or specify --executable.")
    proc = subprocess.run([str(exe), "--describe"], env=run_environment(args),
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=10)
    if proc.returncode or len(proc.stdout) > 8192:
        raise Refused("Cannot obtain the selected demo order. Nothing started.")
    order = document(proc.stdout)
    model = "synthetic" if args.synthetic else "registered"
    required = {"schema","mode","unit","fees","recovered","seller","workers","requested_steps","tier","model"}
    if (not isinstance(order,dict) or set(order) != required
            or order["schema"] != "dregg.service.order.v1" or order["mode"] != "local_fixture"
            or order["unit"] != "quote" or order["tier"] != args.tier or order["model"] != model):
        raise Refused("Unexpected demo order. Nothing started.")
    def amount(value):
        return type(value) is int and 0 <= value <= MAX_AMOUNT
    if (not all(amount(order[k]) for k in ["fees","recovered","seller","requested_steps"])
            or not isinstance(order["workers"],list) or not 0 <= len(order["workers"]) <= 256):
        raise Refused("Invalid demo order quantities. Nothing started.")
    for i,w in enumerate(order["workers"],1):
        if (not isinstance(w,dict) or set(w) != {"lease","unit_price","reserved","max_ticks"}
                or not all(amount(v) for v in w.values()) or w["lease"] != i
                or w["unit_price"] == 0 or w["reserved"] != w["unit_price"] * w["max_ticks"]):
            raise Refused("Invalid approved lease. Nothing started.")
    total = sum(w["reserved"] for w in order["workers"]) + order["fees"]
    if total > MAX_AMOUNT or total > order["recovered"] or order["requested_steps"] > sum(w["max_ticks"] for w in order["workers"]):
        raise Refused("Demo order exceeds its available resources.")
    return order


def review(args):
    if args.approve and (os.name != "posix" or not all(hasattr(os, k) for k in ("fchmod", "O_DIRECTORY", "killpg", "link"))):
        raise Refused("Approval requires Unix private file publication and process groups. Nothing started.")
    if args.approve and args.bill is None:
        raise Refused("Approval requires --bill FILE. Nothing started.")
    order = describe(args)
    args.order = order
    reserved = sum(w["reserved"] for w in order["workers"])
    print(f"Local demo · {order['model']} Bonsai · Pool5 {args.tier}")
    print("Local fixture wallets and fixed prompt. No live transfer or portable proof.")
    print(f"Recovered {order['recovered']} quote · your limit {args.budget} · reserve {reserved} across {len(order['workers'])} leases · fees {order['fees']}")
    for w in order["workers"]:
        print(f"Lease {w['lease']} · up to {w['max_ticks']} steps · {w['unit_price']} quote per verified step")
    print(f"Requested {order['requested_steps']} verified steps. The final bill reports actual work and refunds.", flush=True)
    if args.budget < reserved + order["fees"]:
        raise Refused("Budget below the approved reservation and fees. Nothing started.")


def document(data):
    # Use strict JSON scalar types. For example, true must not count as lease 1.
    def unique(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("duplicate keys")
        return obj

    try:
        return json.loads(data.decode("utf-8"), object_pairs_hook=unique)
    except (ValueError, RecursionError):
        raise Refused("Invalid service document. No file published.") from None


def checked_result(data, bill):
    # service_network compares fresh audit tokens against the controller's
    # independently retained digest. Recompute the same wire hash here.
    result = document(data)
    tokens = result.get("tokens") if isinstance(result, dict) else None
    if (not isinstance(tokens, list) or len(tokens) != bill["verified_steps"]
            or any(type(t) is not int or not 0 <= t < 2**32 for t in tokens)):
        raise Refused("Invalid token sequence. No file published.")
    body = len(tokens).to_bytes(8, "little") + b"".join(t.to_bytes(4, "little") for t in tokens)
    digest = hashlib.sha256(b"dregg.service.result.v1/tokens" + body).hexdigest()
    expected = dict(schema="dregg.service.result.v1", mode="local_fixture",
                    purchase_id=bill["purchase_id"], token_digest=digest, tokens=tokens)
    if result != expected:
        raise Refused("Result differs from the reviewed order or token digest. No file published.")
    return expected


def reconcile(data, tier, model, pin, budget, approved):
    bill = document(data)
    if not isinstance(bill, dict) or bill.get("purchase_id") != pin:
        raise Refused("Bill does not match the controller order. No file published.")
    # Share the presentation checks with browser and terminal consumers.
    command = ["node", str(ROOT / "scripts/service-receipt.mjs"), "-",
               "--budget", str(budget), "--tier", tier, "--model", model,
               "--purchase-id", pin]
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf8") as order_file:
        json.dump(dict(fees=approved["fees"], workers=[
            {k:w[k] for k in ("lease","unit_price","reserved")} for w in approved["workers"]
        ]), order_file)
        order_file.flush()
        result = subprocess.run(command + ["--order", order_file.name], input=data,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=10)
    if result.returncode:
        raise Refused("Bill differs from approved budget or accounting. No file published.")
    return bill


def break_even(sent):
    # 1 fixed + 1 per started MiB per worker, each over two paid steps.
    return (2 + (sent + 1_048_575) // 1_048_576) // 2


PHASES = ("funding", "service", "handoff", "settlement", "audit")


def progress(stream):
    # This optional, unsigned traffic estimate must never alter the bill.
    # Keep draining stdout even if the diagnostic is inconsistent.
    found = None
    seen = False
    phase = -1
    for row in stream:
        if row.startswith(b"DREGG_PHASE_V1 "):
            for index, name in enumerate(PHASES):
                if index > phase and row == f"DREGG_PHASE_V1 {name}\n".encode():
                    phase = index
                    print(f"Local purchase · {name}", flush=True)
                    break
            continue
        if not row.startswith(b"DREGG_COST_V2 "):
            continue
        if seen:
            found = None
            continue
        seen = True
        if not re.fullmatch(rb"DREGG_COST_V2(?: [0-9]{1,20}){6}\n", row):
            continue
        a, b, sent_a, sent_b, x, y = map(int, row.split()[1:])
        if (0 < a < sent_a < 2**64 and 0 < b < sent_b < min(2*b, 2**64)
                and (break_even(sent_a), break_even(sent_b)) == (x, y)):
            found = (a, b, sent_a, sent_b, x, y)
    return found, (PHASES[phase] if phase >= 0 else "startup")


def publish(target, content):
    # One synced file per destination, even across filesystems. Never replace.
    with tempfile.NamedTemporaryFile(dir=target.parent) as out:
        os.fchmod(out.fileno(), 0o600)
        out.write(content)
        out.flush()
        os.fsync(out.fileno())
        os.link(out.name, target)
    parent = os.open(target.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(parent)
    finally:
        os.close(parent)


def execute(args):
    target = args.bill.absolute()
    order = args.order_pin.absolute() if args.order_pin else None
    result = args.result.absolute() if args.result else target.with_name(target.name + ".result.json")
    outputs = set()
    for output in (target, order, result):
        if output is None:
            continue
        if os.path.lexists(output) or not output.parent.is_dir():
            raise Refused("Choose fresh output files in existing directories. Nothing started.")
        identity = (output.parent.stat().st_dev, output.parent.stat().st_ino, output.name)
        if identity in outputs:
            raise Refused("Bill, result and order pin need separate files. Nothing started.")
        outputs.add(identity)
    exe = args.executable.resolve()
    if not exe.is_file() or not os.access(exe, os.X_OK):
        raise Refused("Missing service_network binary. Build the SDK example or specify --executable.")
    model = "synthetic" if args.synthetic else "registered"
    option = "--synthetic" if args.synthetic else "--registered-local"
    # Restrict the runner and all children to the selected local configuration.
    env = run_environment(args)
    with tempfile.TemporaryDirectory(dir=target.parent, prefix=".service-") as folder:
        raw = Path(folder) / "audit.json"
        sidecar = Path(folder) / "controller.pin"
        delivery = Path(folder) / "tokens.json"
        env.update(TMPDIR=folder, DREGG_BILL=str(raw), DREGG_ORDER_PIN=str(sidecar), DREGG_RESULT=str(delivery))
        print("Running local workers, settlement and independent replay…", flush=True)
        proc = subprocess.Popen([exe, option], cwd=folder, env=env, start_new_session=True,
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        try:
            with proc.stdout:
                costs, phase = progress(proc.stdout)
            code = proc.wait()
        except (KeyboardInterrupt, OSError):
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
            raise
        if code:
            raise Refused(f"Local purchase failed during {phase} (exit {code}). No bill published.")
        if raw.is_symlink() or not raw.is_file() or raw.stat().st_size > 16_384:
            raise Refused("Expected a bounded aggregate bill from service_network. No bill published.")
        if sidecar.is_symlink() or not sidecar.is_file() or sidecar.stat().st_size != 65:
            raise Refused("Missing controller order pin. No file published.")
        pin_bytes = sidecar.read_bytes()
        if not re.fullmatch(rb"[0-9a-f]{64}\n", pin_bytes):
            raise Refused("Malformed controller order pin. No file published.")
        bill = reconcile(raw.read_bytes(), args.tier, model, pin_bytes[:64].decode("ascii"), args.budget, args.order)
        if delivery.is_symlink() or not delivery.is_file() or delivery.stat().st_size > 4096:
            raise Refused("Missing or oversized token result. No file published.")
        verified = checked_result(delivery.read_bytes(), bill)
        # Publish the bill last. A crash may leave just the private pin or
        # result, never an acknowledged bill without the purchased tokens.
        if order:
            publish(order, pin_bytes)
        publish(result, (json.dumps(verified, sort_keys=True) + "\n").encode())
        publish(target, (json.dumps(bill, sort_keys=True, indent=2) + "\n").encode())
    return bill, costs


def main():
    args = parse()
    try:
        review(args)
        if not args.approve:
            print("Review only. Add --approve --bill FILE --order-pin PIN_FILE to run and retain the independent reference.")
            return 0
        bill, costs = execute(args)
    except Refused as exc:
        print(exc, file=sys.stderr)
        return 2
    except subprocess.TimeoutExpired:
        print("Local order description or bill validation timed out. No bill published.", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("Interrupted. Check the output destinations before running again.", file=sys.stderr)
        return 130
    except OSError:
        print("Local file or process error. Check the output destinations before running again.", file=sys.stderr)
        return 1
    buyer = bill["buyer"]
    print(f'{bill["verified_steps"]} verified steps · paid {buyer["paid"]} quote · '
          f'refund {buyer["refunded"]} · buyer balance {buyer["remaining"]}')
    print("Worker payments · " + " · ".join(f"lease {w['lease']}: {w['paid']} quote" for w in bill["workers"]))
    print("Private tokens and summary saved. Controller reference matched. " + GUARANTEE)
    if costs:
        a, b, sent_a, sent_b, x, y = costs
        print(f"Proof bodies · accepted {a+b:,} B · sent {sent_a+sent_b:,} B · "
              f"late reply {sent_a-a:,} B · retransmission {sent_b-b:,} B")
        print(f"Illustrative break-even by worker {x} / {y} quote per step using all sent proof bodies.")
        print("Assumes 1 quote per worker plus 1 per started MiB. Excludes compute, framing and settlement.")
    print("Open only the bill in dreggference/web/market.html or substitute its path for BILL below.")
    command = f'node scripts/service-receipt.mjs BILL --budget {args.budget} --tier {args.tier} --model {bill["model"]}'
    if args.order_pin:
        print("Use the separately saved --order-pin file as PIN_FILE below; do not copy the ID from the bill.")
        print('( IFS= read -r order_id < PIN_FILE && ' + command + ' --purchase-id "$order_id" )')
        print("The ID appears in process arguments. Use the local viewer for a private comparison on shared hosts.")
    else:
        print(command)
        print("No separate order pin was retained. This command compares accounting only; purchase identity stays unchecked.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
