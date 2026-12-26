-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.NotesOut
import PanZk.Zkvm.SolanaSquaredBook.Queries
import Dsig.Compiler.SlabCircuitKat

/-! # From an accepted Pool5 trace to a frozen vault payment

The proof system supplies a satisfying trace bound to the payment and
the vault supplies anchor membership and freshness. All three messages
per input are computed from that trace. The amount is checked at its
actual width before it is turned into a public word. -/

namespace PanZk.Zkvm.SolanaSquared.Book
open PanZk.Pool.Pool5Spend
open PanZk.Pool.NoteLedger (Notes Input Note)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub)
open PanZk.Zkvm.ShieldedFrozenExit (lamports exitWords ExitOpen)
set_option autoImplicit false

variable {d : Nat} {scope : List Word} {P : PanZk.Pool.NoteLedger.Asked}

/-- The three hash queries of a spend slot used in the ledger proof. -/
def slotQueries (d i : Nat) (w : Nat → Word) : List (List UInt8 × List Word) :=
  let b := inB d i
  let sk := w4 w (b + 1)
  let guard := w4 w (b + 5)
  [(pk5Tag, sk), (own5Tag, pkPrf5 sk ++ guard),
   (note5Tag, note5Words (w4 w (b + 9)) (w (b + 13)) (ownerRoot5 (pkPrf5 sk) guard)
     (w4 w (b + 14)) (w3 w (b + 18)))]

theorem slot_hashed {i : Nat} {w : Nat → Word} (x : Input d scope)
    (fields : x.opened.AtWords w i)
    (asked : ∀ q ∈ slotQueries d i w, P q.1 q.2) : x.Hashed P := by
  simp only [slotQueries, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at asked
  constructor
  · rw [fields.sk]; exact asked.1
  · rw [fields.sk, fields.guard]; exact asked.2.1
  · simp only [Input.note, Note.block, fields.sk, fields.guard, fields.token, fields.value,
      fields.tag, fields.salt]
    exact asked.2.2

/-- The circuit half of a payment. Recording the six concrete queries
is enough to use the collision alternative of the notes ledger. -/
theorem payment_of_trace {L : Notes} {nf₀ nf₁ : Dg} {n : Nat}
    (hd : 2 * d < 64) (hs : scope.length = 4) (pos : 0 < n) (fits : n < 2^64)
    {binding : List Word} (hb : binding.length = 4) {x : SpendPub} (hx : x.Shaped)
    (e₀ : x.nf₀ = nf₀.words) (e₁ : x.nf₁ = nf₁.words)
    (known : x.anchor ∈ L.anchors) (fresh : nf₀.words ∉ L.spent ∧ nf₁.words ∉ L.spent)
    {w : Nat → Word}
    (sat : (pool5SpendCircuit d).Sat (exitWords scope binding x (w64 n)) w)
    (asked : ∀ q ∈ slotQueries d 0 w ++ slotQueries d 1 w, P q.1 q.2) :
    PaymentOpening P d scope L nf₀ nf₁ n := by
  have nz : w64 n ≠ 0#64 := by
    intro e
    have zero := w64_toNat fits
    rw [e] at zero
    exact Nat.ne_of_gt pos zero.symm
  obtain ⟨asset, a, b, y, z, r, _, ⟨u, _, _, hu⟩, ⟨v, _, _, hv⟩, _, _, _, bal, pub, ne, _⟩ :=
    pool5SpendCircuit_sat_implies_traced d hd x.anchor scope x.nf₀ x.nf₁ x.intent x.keep₀ x.keep₁
      lamports binding (w64 n) hx.anchor hs hx.nf₀ hx.nf₁ hx.intent hx.keep₀ hx.keep₁ rfl hb w sat
  obtain rfl := pub nz
  let i : Input d scope := ⟨x.anchor, x.nf₀, lamports, a, u⟩
  let j : Input d scope := ⟨x.anchor, x.nf₁, lamports, b, v⟩
  have hi := slot_hashed (P := P) i hu (fun q h => asked q (List.mem_append_left _ h))
  have hj := slot_hashed (P := P) j hv (fun q h => asked q (List.mem_append_right _ h))
  refine ⟨x, w64 n, ⟨i, j, y.toNat + z.toNat + r.toNat⟩,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ne, ⟨rfl, rfl⟩, ?_⟩,
    w64_toNat fits, hi, hj, e₀, e₁, known, e₀.symm ▸ fresh.1, e₁.symm ▸ fresh.2⟩
  change a.toNat + b.toNat = _
  exact bal.trans (Nat.add_comm _ _)

#assert_std_axioms slot_hashed payment_of_trace
/-! ## The check at the vault

Use four-word fields throughout. The binding on the Pool5 public tape is
the digest the vault asks about. A zero payment is refused since the
circuit binds its asset to lamports only for a nonzero payment. -/

structure NoteRequest where
  to : Dg
  nf₀ : Dg
  nf₁ : Dg
  amount : Word

def NoteRequest.blocks (r : NoteRequest) (vault k cm : Dg) : List Dg :=
  [vault, k, r.to, cm, r.nf₀, r.nf₁, ⟨13#64, r.amount, 0#64, 0#64⟩]

structure SpendTrace where
  anchor : Dg
  intent : Dg
  keep₀ : Dg
  keep₁ : Dg
  words : Nat → Word

def SpendTrace.pub (t : SpendTrace) (r : NoteRequest) : SpendPub :=
  ⟨t.anchor.words, r.nf₀.words, r.nf₁.words, t.intent.words, t.keep₀.words, t.keep₁.words, 0⟩

abbrev SpendLog := List (List UInt8 × List Word)

def SpendTrace.check (t : SpendTrace) (d : Nat) (scope : List Word) (L : Notes) (log : SpendLog)
    (r : NoteRequest) (binding : Dg) : Bool :=
  decide (0 < r.amount.toNat ∧ t.anchor.words ∈ L.anchors ∧
    (r.nf₀.words ∉ L.spent ∧ r.nf₁.words ∉ L.spent) ∧
    (∀ q ∈ slotQueries d 0 t.words ++ slotQueries d 1 t.words, q ∈ log) ∧
    (pool5SpendCircuit d).Sat (exitWords scope binding.words (t.pub r) r.amount) t.words)

variable {H : Comp} {vault k cm : Dg} {L : Notes} {log : SpendLog}

/-- What the checker establishes for the request it actually read. -/
theorem SpendTrace.payment (hd : 2 * d < 64) (hs : scope.length = 4)
    {t : SpendTrace} {r : NoteRequest} {binding : Dg} (ok : t.check d scope L log r binding = true) :
    PaymentOpening (fun tag a => (tag, a) ∈ log) d scope L r.nf₀ r.nf₁ r.amount.toNat := by
  unfold check at ok
  obtain ⟨pos, known, fresh, queries, sat⟩ := of_decide_eq_true ok
  refine payment_of_trace hd hs pos r.amount.isLt (binding := binding.words) rfl
    (x := t.pub r) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl known fresh (w := t.words) ?_ queries
  simpa only [w64, BitVec.ofNat_toNat, BitVec.setWidth_eq] using sat

/-- Equality of digests suffices at a *particular* exit, or there is a
hash event within these two seven-block computations. No injectivity
over the space of possible exits is assumed. -/
theorem payment_of_finished_trace (hd : 2 * d < 64) (hs : scope.length = 4)
    {t : SpendTrace} {r : NoteRequest} {to nf₀ nf₁ : Dg} {n : Nat} (fits : n < 2^64)
    (digest : chain H (r.blocks vault k cm) = noteOut H vault k to cm nf₀ nf₁ n)
    (ok : t.check d scope L log r (chain H (r.blocks vault k cm)) = true) :
    PaymentOpening (fun tag a => (tag, a) ∈ log) d scope L nf₀ nf₁ n ∨
      Broken H (fun a b => (a,b) ∈ chainInputs H Dg.zero (r.blocks vault k cm) ++
        chainInputs H Dg.zero (NoteRequest.blocks ⟨to, nf₀, nf₁, w64 n⟩ vault k cm)) := by
  by_cases nb : Broken H (fun a b => (a,b) ∈ chainInputs H Dg.zero (r.blocks vault k cm) ++
        chainInputs H Dg.zero (NoteRequest.blocks ⟨to, nf₀, nf₁, w64 n⟩ vault k cm))
  · exact .inr nb
  left
  have eq := chain_eq nb
    (Covers.chain (ys := r.blocks vault k cm) (fun _ _ m => List.mem_append_left _ m))
    (Covers.chain (ys := NoteRequest.blocks ⟨to, nf₀, nf₁, w64 n⟩ vault k cm)
      (fun _ _ m => List.mem_append_right _ m)) digest
  simp only [NoteRequest.blocks, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at eq
  have pay := SpendTrace.payment hd hs ok
  rw [eq.2.1, eq.2.2.1, eq.2.2.2, w64_toNat fits] at pay
  exact pay

/-- For the digest-only interface the remaining obligation is extraction
on the requested public tape, with the account's own anchor and spent
lists. The checker reconstructs the opening, including both hash logs. -/
theorem spendSeen_of_checked_traces {M : Type} {N : Native M} {x : Dg}
    (hd : 2 * d < 64) (hs : scope.length = 4)
    (extract : ∀ r : NoteRequest, N.proves x (chain H (r.blocks vault k cm)) = true →
      ∃ t : SpendTrace, t.check d scope L log r (chain H (r.blocks vault k cm)) = true) :
    SpendSeen N H (fun tag a => (tag, a) ∈ log) d scope vault k x cm L := by
  intro to nf₀ nf₁ n fits ok
  obtain ⟨t, checked⟩ := extract ⟨to, nf₀, nf₁, w64 n⟩ ok
  have pay := SpendTrace.payment hd hs checked
  change PaymentOpening _ d scope L nf₀ nf₁ (w64 n).toNat at pay
  rwa [w64_toNat fits] at pay

#assert_std_axioms SpendTrace.payment payment_of_finished_trace spendSeen_of_checked_traces
end PanZk.Zkvm.SolanaSquared.Book
