# What a Tellegen check can certify at a Catgrad join

The open-hypergraph construction in [the Catgrad experiment](cox-catgrad.md) identifies shared vertices before evaluating the scalar DAG. Its proof cuts each product into an independent witness `z`, checks `u · v = z` by sumcheck, and uses a transposed **linear** circuit for one opening. The transpose identity is useful accounting, but it does not check the product law. [The implementation](../../scripts/epoch27/catgrad_cut.py) keeps those two obligations separate. The [decision interface theorem](DecisionInterface.lean) likewise characterizes answers to specified boost queries; a conservation equation alone does not supply those observations.

## The algebraic boundary

Over a field `F`, orient a graph and let `B : F^E → F^V` be its incidence map. For any vertex potentials `φ` and edge flows `j`, set `v = Bᵀφ`. Then

```
              ⟨v,j⟩ = ⟨φ,Bj⟩.                  (1)
```

If `Bj` vanishes at interior vertices, (1) is a sum over boundary vertices. It is an exact adjoint identity for **every** `φ,j`; it has no premise saying an edge obeys `z = u v`, an expert was selected by the declared router, or a cached state belongs to this request. With no independently authenticated boundary data it is even possible to choose both sides after the fact. If all boundary flows vanish, both sides are zero for every potential assignment.

The same distinction holds for an oriented incidence representation of a hypergraph, provided the port signs and multiplicities really represent the proposed wiring. Catgrad's cospan quotient identifies ports; it does not by itself impose the arithmetic relation decorating each hyperedge. Changing the graph and then verifying (1) against the changed incidence proves an identity about the changed graph.

Here is a minimal wrong nonlinear law. Take a two-edge path `0 → 1 → 2`, `φ=(x,a,y)`, and `j=(1,1)`. The interior flow is conserved. Equation (1) reads `(a−x)+(y−a)=y−x`. Suppose the declared gates are `a=x²`, `y=a+1`. At `x=2`, both the correct assignment `(a,y)=(4,5)` and the wrong assignment `(9,10)` satisfy Tellegen exactly. The latter violates the product law while coherently recomputing the suffix. Even independently fixing `y=5` leaves a wrong intermediate assignment `(a,y)=(9,5)` that satisfies (1): boundary conservation still does not establish the local law.

The following control uses integer arithmetic, so the same equalities hold modulo any field characteristic (although the chosen distinct values should be read in a field large enough to distinguish them):

```sh
python3 - <<'PY'
def tellegen(x, a, y):
    edge_pairing = (a - x) + (y - a)
    boundary_pairing = -x + y
    assert edge_pairing == boundary_pairing
    return edge_pairing

assert tellegen(2, 4, 5) == 3       # declared a=x*x; y=a+1
assert tellegen(2, 9, 10) == 8     # wrong nonlinear computation
assert tellegen(2, 9, 5) == 3      # even the same public output
assert 9 != 2*2
print('all three assignments pass boundary conservation')
PY
```

The second assignment could be a coherently recomputed suffix after a bad product, a wrong expert's output, or a stale cached activation. Conservation sees only the incidence constraints, not why that value was chosen. In particular, a router that picks expert 1 when the pinned scores favor expert 0 can carry perfectly conserved port flows. To certify the choice, the proof must bind the scores, tie rule, and selected index to the same request. To certify a cache hit, it must bind the cached value to the authenticated state and request context; a splice with a complete but wrong suffix is still a valid assignment to the wiring.

## Where a boundary pairing helps

Suppose two separately checked components are joined at a `k`-port interface. The left presents potential vector `a`, the right presents `b`, and the same oriented interface flow `q` is used on both sides. Their sum of local boundary accounts has the residual `⟨q,a−b⟩` (up to the chosen orientation). Thus an independently fixed nonzero `q` detects exactly those join mismatches `d=a−b` with `⟨q,d⟩≠0`. A fixed flow has a `(k−1)`-dimensional blind space when `k>1`; zero flow detects none. A one-port nonzero flow detects an unequal port value, assuming both sides were already bound and the flow cannot be chosen to hide the mismatch.

If `d≠0` is committed before an independent uniform `q∈F^k` is sampled, `Pr[⟨q,d⟩=0]=1/|F|`. This is a *probabilistic equality test for an already bound join*, not a test of the components' laws. For adversarial transcripts, the commitments, challenge order, and binding/extraction argument are separate obligations. If the field pairing is degenerate, or if `q` must obey extra conservation constraints, use the rank of the resulting probe space instead of the uniform-vector bound. Probes restricted to a subspace `Q` cannot distinguish mismatches in `Q⊥`.

This makes a Tellegen-style check useful as a compact **wiring and continuity diagnostic**: transpose a linearized graph, account for fanout and boundary signs, and challenge glued port equality. The Catgrad code already tests the transpose on arbitrary independent product writes and has a negative control for dropping fanout accumulation. The nonlinear product checks and graph pin are what reject its coherent bad suffix and equal-value rewire controls. A useful integration would reuse the boundary pairing to reduce many *bound* join equalities, while retaining local gate, routing, state provenance, and output obligations.
