"""Compare gas budgets for immediate proving and local acceptance followed by a checkpoint.

This models ordinary Osaka calls with no access lists or refunds. Neither path
has a complete on-chain verifier. All checkpoint costs must include every call.
"""
import argparse
from pathlib import Path

FIXTURES = Path(__file__).resolve().parents[1] / "evm/test/fixtures"
SPANS = (1, 2, 4, 8, 16)
# Two h=0 guards from qsag-core/src/jorts_keccak.rs. All-nonzero size
# illustration, before framing or encrypted delivery. No signature is implied.
ORDER = b"\xff" * (352 + 2 * (64 + 2084))


def immediate_call():
    statement = (FIXTURES / "jsp2-statement.bin").read_bytes()
    proof = (FIXTURES / "jsp2-proof.bin").read_bytes()
    if len(statement) != 509 or not proof.startswith(b"JSPQ"):
        raise ValueError("Expected a JSP2 statement and Quarter proof")
    public = statement[89:441]
    # spendPrivate(SpendParams,bytes) omits poolScope from the tuple.
    # The proposed proof envelope repeats all eleven public fields.
    envelope = public + proof
    head = bytes.fromhex("5db45e00") + public[32:] + (352).to_bytes(32, "big")
    payload = head + len(envelope).to_bytes(32, "big") + envelope + bytes(-len(envelope) % 32)
    return payload, proof


def costs(data, execution=0):
    """Return ordinary intrinsic gas, EIP-7623 floor and modeled transaction gas."""
    tokens = 4 * len(data) - 3 * data.count(0)
    intrinsic, floor = 21_000 + 4 * tokens, 21_000 + 10 * tokens
    return intrinsic, floor, max(intrinsic + execution, floor)


def budget(span, per_order, target):
    return span * (target - per_order)


def report(target, execution, checkpoint):
    immediate, proof = immediate_call()
    floor = costs(immediate)[1]
    print("Design model only. No spend receipt. Gas for one call")
    print(f"{'Payload':<26} {'Bytes':>9} {'Intrinsic':>12} {'Floor':>12}")
    for label, data in (("Immediate JSPQ", immediate), ("Order", ORDER),
                        ("Order + JSPQ calldata", ORDER + proof)):
        intrinsic, minimum, _ = costs(data)
        print(f"{label:<26} {len(data):9,} {intrinsic:12,} {minimum:12,}")
    print(f"Local path assumes {execution:,} execution gas per order. Each row adds one checkpoint.")
    print("Budget covers all checkpoint calls combined. Negative means orders alone exceed target.")
    print(f"{'Proof delivery':<16} {'Orders':>6} {'Order gas':>12} {'Budget vs JSPQ floor':>22}"
          f" {'Budget vs ' + format(target, ','):>21}" + ("   Gas/transfer" if checkpoint is not None else ""))
    for mode, data in (("Off-chain", ORDER), ("In calldata", ORDER + proof)):
        per_order = costs(data, execution)[2]
        for n in SPANS:
            price = f" {per_order + checkpoint / n:14,.1f}" if checkpoint is not None else ""
            print(f"{mode:<16} {n:6} {n*per_order:12,} {budget(n, per_order, floor):22,}"
                  f" {budget(n, per_order, target):21,}{price}")
    print("Immediate path requires one full verification per transfer. Only its calldata floor is priced.")
    print("Supply or separately measure authorization, storage, publication,")
    print("encrypted delivery, proof availability, checkpoint verification and unilateral exit.")


def gas(value):
    n = int(value)
    if n < 0:
        raise argparse.ArgumentTypeError("Gas must be nonnegative")
    return n


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", type=gas, default=1_000_000, help="gas per transfer, default 1000000")
    parser.add_argument("--order-exec", type=gas, default=0, help="execution per order excluding intrinsic")
    parser.add_argument("--checkpoint-gas", type=gas, help="hypothetical all-in gas per checkpoint across all calls")
    args = parser.parse_args()
    report(args.target, args.order_exec, args.checkpoint_gas)
