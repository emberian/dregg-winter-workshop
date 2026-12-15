# Can we infer a minimum receipt size from complexity theory?

None of these three results gives a byte floor for a public, noninteractive,
zero-knowledge proof of a private spend. Each measures a different quantity.

## Instance compression and statistical communication

[Fortnow–Santhanam, Theorem 1.2](https://people.csail.mit.edu/rrw/presentations/fortnow-santhanam.pdf)
consider a list of arbitrarily many formulas, each at most n bits. A
deterministic polynomial-time map encoding whether *any* is satisfiable
as membership in a fixed set, using only poly(n) output bits independent
of list length, would imply NP ⊆ coNP/poly. Their SAT consequence
(Definition 4.1 and Corollary 4.4) concerns the **entire PCP oracle**,
polynomial in the number of variables even for much longer formulas,
with constant queries, perfect completeness and soundness error 1/2.

For a counterexample to a universal linear communication bound,
[Goldwasser–Kalai–Rothblum, Theorem 1 and Corollary 1](https://www.microsoft.com/en-us/research/wp-content/uploads/2008/01/GoldwasserKR08a.pdf)
give public-coin interactive proofs for log-space uniform NC with only
polylog(n) bits exchanged on n-bit inputs. The verifier has the input
and spends n · polylog(n) time. Fresh verifier challenges matter. A
third party replaying a prover-supplied transcript loses that guarantee.

## A restriction on security reductions

[Gentry–Wichs, Definition 2.1 and Theorem 5.1](https://opencryptology.org/2010/610/text)
assume an NP language with a subexponentially hard subset-membership
problem. For that language, a **black-box reduction** cannot establish
adaptive soundness of a succinct noninteractive argument from a true
falsifiable assumption. The adversary can choose its statement after
seeing the reference string. For proof length `poly(λ) · N^o(1)`, where
N counts statement plus witness bits, Corollary 5.2 transfers the barrier
to NP-complete languages. The theorem's weaker succinctness variant
requires exponential hardness for the language in question.

The theorem leaves room for other reduction techniques and other
languages. [Choudhuri–Jain–Jin, Theorem 1](https://opencryptology.org/2021/808/text)
give publicly verifiable, adaptively sound noninteractive arguments for
deterministic polynomial-time computations from LWE in the common random
string model. Proof length is poly(λ, log T) for T steps. This requires
neither a random oracle nor a knowledge assumption. Giving the verifier
the inputs to a deterministic computation changes the problem when a
spend requires proving that a hidden witness exists.

## Security bits and proof bits

[Shor](https://arxiv.org/abs/quant-ph/9508027) gives efficient quantum
algorithms for factoring and discrete logarithms. This undermines
assumptions used by many compact arguments. It gives no lower bound on
the size of alternatives.

For example, repeat the GKR protocol above λ times sequentially with
fresh coins and require every run to pass. Even conditioned on earlier
successes, a false statement passes each run with probability at most
1/2 against any prover sending classical messages, including a quantum
prover. Error is at most 2⁻λ with O(λ · polylog(n)) communication,
which is o(λ²) for n polynomial in λ. This example retains interaction.

For a hash-based receipt, Θ(λ) distinct transmitted digests of Θ(λ)
bits each would cost Θ(λ²) bits. Both factors need protocol-specific
justification. See [Quarter's opening budget](seal-budgets.md) for the
effects of query error, digest width and shared paths, and
[proof limits](proof-limits.md) for the bounds on a fixed encoding.
