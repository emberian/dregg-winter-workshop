"""Standby solver's independent reads on the private Osaka deployment.

Local trust assumption: the deployer pins the initialized contracts and
bank authority. A block number suffices on this single-writer, no-reorg
Anvil fixture. No maker approval file or browser secrets go to the solver.
"""
from reverse_origin import raw


def solve(bank, origin, send, message):
    intent, scope, program, genesis = map(bytes.fromhex, message(bank, "query").split())
    head, escrow, deadline, pin = origin.observation(intent)
    block = head["number"]
    origin.verify_route(scope, program, genesis, block=block)

    liability = origin.view(origin.vault, "vaultLiability(bytes32)", bytes(32), block=block)
    assert len(liability) == 32
    assert origin.balance(origin.vault, block) >= int.from_bytes(liability, "big") >= origin.principal
    payout = raw(origin.rpc("eth_accounts")[9])
    assert payout not in (origin.payout, origin.maker)
    send(bank, origin.price.rate, origin.price.service, origin.price.gross,
         origin.chain_id, origin.vault, origin.pool_id, origin.wrapper, payout,
         intent, escrow, deadline, pin, int(head["timestamp"], 16))
    payer, payee, solver, signature, *costs = message(bank, "debit").split()
    deposit, rent, fee, debit, principal, quote = map(int, costs)
    assert deposit + rent + fee == debit
    assert principal + quote == origin.principal
    assert principal == origin.price.gross * origin.price.rate and quote == origin.price.service
    if deposit:
        assert debit * origin.price.rate <= origin.principal
    assert (payer == solver) == (deposit > 0)
    assert payee == (payout if deposit else bytes(20)).hex()
    return dict(intent=intent.hex(), block=head["hash"], endorsed=origin.payout.hex(),
                standby=payout.hex(), endorsed_before=origin.balance(origin.payout, block),
                standby_before=origin.balance(payout, block), payer=payer, payee=payee,
                signature=signature, deposit_lamports=deposit, rent_lamports=rent,
                fee_lamports=fee, debit_lamports=debit, principal_wei=principal,
                quoted_fee_wei=quote, wei_per_lamport=origin.price.rate,
                gross_spread_wei=(origin.principal - debit*origin.price.rate) if deposit else None)


def check_payment(origin, result, solver):
    """Compare the signed bank debit with actual ETH credited after relay."""
    assert solver["intent"] == result["intent"]
    record = bytes.fromhex(result["checkpoint"])
    assert record[145:177].hex() == solver["payer"]
    assert record[177:].hex() == solver["payee"] == result["payee"]
    filled = result["outcome"] == "paid"
    assert filled == (solver["deposit_lamports"] > 0)
    for actor in ("endorsed", "standby"):
        delta = origin.balance(bytes.fromhex(solver[actor])) - solver.pop(actor + "_before")
        solver[actor + "_delta_wei"] = delta
    assert solver["endorsed_delta_wei"] == 0
    total = solver["principal_wei"] + solver["quoted_fee_wei"]
    assert solver["standby_delta_wei"] == result["solver_delta"] == (total if filled else 0)

    # Hypothetical consolidation of three roles. The checkpoint signer
    # and the relay actually paid these fees separately in this run.
    costs = result["costs"]
    relay_ops = ("payout",) if filled else ("request", "finalize", "refund")
    relay = sum(costs[op]["fee_wei"] for op in relay_ops if op in costs)
    checkpoint = costs["publish"]["fee_wei"]
    deposit_cost = solver["debit_lamports"] * solver["wei_per_lamport"]
    solver.update(
        checkpoint_fee_wei=checkpoint,
        relay_fee_wei=relay,
        combined_operator_margin_wei=result["solver_delta"] - deposit_cost - checkpoint - relay,
    )
