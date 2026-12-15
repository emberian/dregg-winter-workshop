"""Measure the public hash boundary for a future batch certificate.
No arithmetic certificate or vault authorization is supplied here.
"""

import argparse
import json
from pathlib import Path

from p3_fold import mul, pack
from p3_native_air import hash256, key
from p3_native_hiding import data
from p3_native_jaune import compile_programs
from p3_native_trace import Plan
from p3_profile import PROFILES
from row_effects import local_osaka, transaction_sender


def run(root, project=False):
    output = []
    plan = Plan().encode()
    with local_osaka() as rpc:
        send = transaction_sender(rpc)

        def deploy(code):
            return send(code)["contractAddress"]

        ring = deploy(
            compile_programs(
                ["P3Wide", "P3NativeRing"], {"ring": "P3NativeRing.prog true"}
            )["ring"][0]
        )
        projector = None
        if project:
            projector = deploy(
                compile_programs(
                    ["P3Wide", "P3BatchProjection"],
                    {"project": "P3BatchProjection.prog"},
                )["project"][0]
            )
        for rate in (5, 8):
            profile = PROFILES[rate]
            vk = key(profile, True)
            params = " ".join(map(str, (profile.depths[0], *profile.counts)))
            code = compile_programs(
                ["P3Merkle", "P3NativeTranscript"],
                {
                    "merkle": f"P3Merkle.scheduled {params}",
                    "transcript": f"P3NativeTranscript.prog {rate} {int(ring, 16)}",
                },
            )
            merkle = deploy(code["merkle"][0])
            transcript = deploy(code["transcript"][0])
            front = compile_programs(
                ["P3BatchPacket"],
                {
                    "packet": f"P3BatchPacket.prog {int.from_bytes(vk, 'big')} {rate} {int(transcript, 16)} {int(merkle, 16)}"
                },
            )["packet"]
            target = deploy(front[0])

            def view(raw, target=target):
                return bytes.fromhex(
                    rpc("eth_call", {"to": target, "data": "0x" + raw.hex()}, "latest")[
                        2:
                    ]
                )

            for leg in ("transfer", "withdraw"):
                folder = root / f"export{rate}" / leg
                stmt = (folder / "public.bin").read_bytes()
                proof = (folder / "proof.bin").read_bytes()
                assert (folder / "program.bin").read_bytes() == vk
                raw = stmt + proof
                tape = data(folder, plan, rate, True)
                # Host replay stores u,gamma,eta,v then little-endian rate.
                result = view(raw)
                assert result[:64] == vk + hash256(vk + raw)
                assert result[64 + 528 : 64 + 1104] == tape[:576]
                point = b"".join(
                    reversed([tape[576 + i * 24 : 600 + i * 24] for i in range(23)])
                )
                assert result[1168:1720] == point
                assert result[1720:] == tape[1132:]
                receipt = send(raw, target)
                gas = int(receipt["gasUsed"], 16)
                floor = 21000 + 40 * len(raw) - 30 * raw.count(0)
                intrinsic = 21000 + 16 * len(raw) - 12 * raw.count(0)
                assert gas >= floor
                # Invalid equations are deliberately still obligations.
                bad = bytearray(raw)
                bad[3168] ^= 1
                accepted = view(bad)
                assert accepted[:64] != result[:64]
                for at in [352, 3192 + 1752, 3192 + 2000, len(raw) - 1]:
                    bad = bytearray(raw)
                    bad[at] ^= 1
                    send(bad, target, False)
                send(raw[:-1], target, False)
                send(raw + b"\0", target, False)
                row = {
                    "rate": rate,
                    "leg": leg,
                    "bytes": len(raw),
                    "zeros": raw.count(0),
                    "gas": gas,
                    "floor": floor,
                    "intrinsic": intrinsic,
                    "obligationBytes": len(result),
                    "runtime": len(front[1]),
                    "arithmeticAccepted": False,
                    "paymentAccepted": False,
                }
                if project:
                    # Include all supplied arithmetic words and derived draws.
                    # Hash siblings have already been authenticated by the front.
                    boundary = (
                        stmt
                        + proof[: 2840 + 3256 + 3624 + sum(profile.rows)]
                        + result[64:]
                    )
                    boundary += bytes((-len(boundary)) % 24)
                    alpha = hash256(b"DWW/batch/projection-test" + vk + result[:64])[
                        :24
                    ]
                    payload = alpha + boundary
                    expected = 0
                    for at in range(0, len(boundary), 24):
                        expected = mul(
                            expected, int.from_bytes(alpha, "little")
                        ) ^ int.from_bytes(boundary[at : at + 24], "little")
                    got = rpc(
                        "eth_call",
                        {"to": projector, "data": "0x" + payload.hex()},
                        "latest",
                    )
                    assert int(got, 16) == pack(expected)
                    changed = bytearray(payload)
                    changed[-24] ^= 1
                    other = rpc(
                        "eth_call",
                        {"to": projector, "data": "0x" + changed.hex()},
                        "latest",
                    )
                    assert other != got
                    send(payload[:-1], projector, False)
                    pg = int(send(payload, projector)["gasUsed"], 16)
                    pi = 21000 + 16 * len(payload) - 12 * payload.count(0)
                    row.update(
                        projectionGas=pg,
                        projectionIntrinsic=pi,
                        inputFieldElements=len(boundary) // 24,
                        projectionExecution=pg - pi,
                        projectionRequiresCommittedInput=True,
                    )
                output.append(row)
                print(json.dumps(row), flush=True)
    return output


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("--project", action="store_true")
    a = p.parse_args()
    run(a.root, a.project)
