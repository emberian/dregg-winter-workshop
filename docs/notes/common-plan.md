# When can everyone authorize the same settlement in advance?

16 December 2026. An observation about selective program disclosure and [ordered stacks of transfers](market-arithmetic.md#change-the-problem-itself).

The SOA [policy type](https://github.com/emberian/soa-lean/blob/3dd0dac5878c0277788fbfef7556a99f0b9f837a/SOA/Agency/Translucency/ZKProgramEquilibrium.lean#L3186-L3219) branches on a clause and its validity. [Contract and execution](https://github.com/emberian/soa-lean/blob/3dd0dac5878c0277788fbfef7556a99f0b9f837a/SOA/Agency/Translucency/ZKProgramEquilibrium.lean#L3525-L3543) use the same commitment handle. A hidden policy can therefore be constrained before the encounter, with a separate check on the actual move. This inspired a question about permission to settle. The market result below does not depend on the SOA proof system or its games.

## Eliminating dependence on private choices

Take a finite book. A plan x says how far to execute each fixed stack of authorized actions. [PrefixNet](PrefixNet.lean) assumes nondecreasing spending in one's own prefix, nondecreasing resources in the joint plan, and a feasible empty plan. Add one permission test per action. For each included action the chosen policy must accept the whole plan. Require two properties.

1. If a policy accepts a plan, it continues to permit that action on any larger plan. The other actions still need their own permission and funding.
2. Each action's hidden policy type can vary independently in the set of possible profiles. This is a condition on the support of possibilities. It makes no probabilistic assumption.

Let G be any upward-closed goal, for example that a particular payment is included. Then

    Every profile admits some permitted feasible plan meeting G
        iff
    One feasible plan meeting G is permitted under every profile.

The same plan works for all such guaranteed goals at once. [CommonPlan.worst and uniform](CommonPlan.lean) show something stronger. There exists one fixed profile under which every permissible feasible plan lies below a particular universally permitted feasible plan. Thus the greatest common plan is itself the greatest plan in one possible world.

**Why it works.** Start with all actions. If some position cannot afford its prefix even with all remaining receipts, cut it back. If any possible policy would refuse an included action, delete that action and its successors in the stack. Record the refusing type against that action. No smaller plan can restore its permission under that type. Each deletion is permanent. Since each action can have its own type, all the recorded refusals can coexist in a single profile. At termination, every policy permits what remains and the recorded profile rules out every larger or incomparable feasible alternative.

This is related to the role of [rectangular uncertainty in robust decision processes](https://arxiv.org/abs/1811.00215). Here the argument concerns simultaneous permission and order on plans. It gives no incentive, probability or throughput result. The proof uses classical existence. Computing whether *some* policy refuses could itself be expensive. A practical instance would need a checkable description of the set of possible policies, fixed funding, authorization to execute any compliant plan, and atomic settlement. A duty to execute the maximum for the actual private profile would change the goal.

## One hidden bit shared by two permissions

Alice has two ordered, prefunded payments. Bob has one. Bob joins only if both of Alice's payments are included. The objective is to execute at least her first payment.

| Alice's private rule | Successful prefix lengths (Alice, Bob) |
|---|---|
| Approve the first only | (1, 0) |
| Approve each payment if Bob participates | (2, 1) |

All individual permission tests are monotone. Every profile meets the objective. No common plan works. **Bob's own participation reveals Alice's rule**, even if all other settlement information is hidden. An observer of only the first payment can see an identical receipt in both worlds. Who is entitled to see what matters.

Allowing independent variation would admit a third profile in which Alice's first payment requires Bob while her second is forbidden. That profile cannot succeed. This is exactly the profile the theorem needs. [Shared.covered, reveals, no_uniform and mixed_stalls](CommonPlan.lean) check these claims against the same permission and solvency definitions.

For n independent copies, all first payments can be guaranteed. Yet the vector of Bob participations identifies all n hidden bits. A family of fully specified plans covering all profiles needs at least 2ⁿ members. This counts concrete plans. A short conditional program can select among them.

The open question for dark markets is which operations can rely on the unconditional receipt while letting a smaller, protected computation choose the rest. If Bob must observe his own action, concealing Alice's rule from Bob requires changing the possible outcomes or his observation.

## Check

From the workshop root, with Lean's standard library alone, run

    d=$(mktemp -d)
    cd docs/notes
    lean +v4.37.0-rc2 -j2 -o "$d/PrefixNet.olean" PrefixNet.lean
    LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 CommonPlan.lean
