"""Compile one bonded legacy exit after the initial writer is gone.

The backup's signing key is separate from the transaction payer's. A
confirmed payment to a fresh key is never reusable by the backup.
"""

if __package__:
    from .plan import Turn, compile_plan, every, seq
else:
    from plan import Turn, compile_plan, every, seq


def exit_path(label, *, complete, deadline, floor, fee, rent, turns, latency):
    if turns < 1 or latency < 1:
        raise ValueError("positive inclusion and turn bounds required")
    signer = "sign:" + label
    stage = "stage:" + label
    live = "complete:" + label
    rent_back = "returned:" + label
    paid = "paid:" + label
    recall = Turn(
        "permissionless recall",
        "operator",
        fee=fee,
        floor=floor,
        needs=(signer, rent_back),
        earliest=deadline,
        slots=latency,
        grants=("recalled:" + label,),
        loses=(rent_back,),
    )
    if not complete:
        return seq(
            Turn(
                "expired sweep",
                "operator",
                fee=fee,
                floor=floor,
                credit=15_000,
                earliest=deadline,
                slots=latency,
                needs=(signer, stage),
                loses=(stage,),
                grants=(rent_back,),
            ),
            recall,
        )
    crank = Turn(
        "verify",
        "operator",
        fee=fee,
        floor=floor,
        slots=latency,
        needs=(signer, stage, live),
        deadline=deadline,
    )
    settle = Turn(
        "spend",
        "operator",
        fee=fee,
        floor=floor,
        debit=2 * rent,
        credit=2_106_000,
        slots=latency,
        deadline=deadline,
        needs=(signer, stage, live),
        loses=(stage,),
        grants=(paid, rent_back),
    )
    return seq(*([crank] * (turns - 1)), settle, recall)


def quote(
    label,
    *,
    complete,
    now,
    deadline,
    floor,
    fee,
    rent,
    turns=36,
    latency=2,
    payment=False,
):
    """None for complete means reserve before seeing the upload result.

    Require the same operator budget to cover either observable outcome.
    Recovery estimates are conditional on valid stage evidence, an operator
    key, sufficient inclusion time and a responsive funding service.
    """

    def branch(ready):
        return seq(
            Turn("observe", "operator", grants=("complete:" + label,) if ready else ()),
            exit_path(
                label,
                complete=ready,
                deadline=deadline,
                floor=floor,
                fee=fee,
                rent=rent,
                turns=turns,
                latency=latency,
            ),
        )

    path = (
        every(complete=branch(True), partial=branch(False))
        if complete is None
        else branch(complete)
    )
    goals = ["recalled:" + label]
    if payment:
        goals.append("paid:" + label)
    (plan,) = compile_plan(
        path, held=("sign:" + label, "stage:" + label), now=now + latency, goals=goals
    )
    if plan.missing:
        raise ValueError(sorted(plan.missing))
    return plan.required["operator"]
