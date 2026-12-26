-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabSupercompile
import Dsig.Digest50
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `PanZk.ZkLean.SkewRatchetBounty` — a bounty for a cheaper kernel that whoever holds the account can still run

A `Kernel` is a circuit over 64-bit words (`SLBC`) with the order in which its words are computed (`SLRN`) and the count of its public words that are
given from outside; the rest of the public words are what it computes. A bounty pays whoever replaces the kernel in force by one that takes the same
public words (`SlabSupercompile.Same`) for a smaller weighted count of rows (`SlabSupercompile.costOf`).

`Same` and a smaller cost do not make an improvement safe. A circuit that takes the same public words and also asks for two factors of a number is
`Same` as one that does not, when the number has factors, and only whoever knows them has a witness. So an improvement must be `Kernel.direct`: every
word of the circuit is determined, in order, by words before it, starting from the given public words and from nothing else (`Circuit.runOkFast`, which
is one pass over the circuit). Then:

* `owner_runs`: whoever has the given public words of a statement that the kernel takes computes its witness by running the order, and gets the one
  there is;
* `outputs_determined`: two statements with the same given words have the same witness, so the kernel's other public words are a function of them;
* `lockedPay_never_direct`: the circuit that asks for two factors is direct under no inputs and no order, because it has two witnesses.

`SkewParetoRatchet` is what an improvement is. `ReifiedSkewRatchetCert` is one that was admitted: its constructor is private, and
`admitReifiedSkewRatchet?` builds it when `checkSyntax` accepts, which also bounds the steps of the run and the size of the circuit
(`Budgets`). The two kernels may lay their words out differently and have different counts of them (`gf192_same`: the sum of two elements of
`GF(2^192)` in three limbs, computed twice and compared, against the sum computed once).

`Leg` and `Run` are an account with such a kernel: anybody funds it, its owner takes principal out, anybody improves the kernel for a prize out of the
bounty, and the sponsor takes back what of the bounty no prize can reach.

* `books`, `principal_conservation_under_any_ratchet_sequence`: prizes and refunds come out of the bounty and never out of the principal;
* `prizes_bounded`: all prizes together are at most `reward` for each unit of cost by which the kernel is cheaper at the end;
* `refund_leaves_prizes`, `refund_takes_nothing_from_finders`: a refund changes no prize that is ever paid afterwards, and stops no move that would have been paid;
* `same_statement`, `keeps_direct`, `owner_exit_after`: after any improvements by anybody, whoever has the given words of a statement that the first
  kernel took runs the kernel in force on it;
* `no_locked`: the circuit that asks for factors is never put in force.

A prize goes to the finder named by the admitted candidate. `checks` compares that finder, both kernel keys and the drop with the public
claim. `taken_is_leg_or_collision` yields a paying leg or a key collision involving the current or proposed kernel. `certificate_names_one_finder` binds
every successful presentation of one certificate to the same finder. Anyone who can read an improvement can make another certificate of it that names themselves
(`claimed_of_checkSyntax`). `PanZk.ZkLean.SealedBounty` says who is paid then, and what a finder gets by sealing the offer until its batch is locked.
-/

namespace PanZk.ZkLean.SkewRatchetBounty

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabSupercompile (Same Cost costOf Weights)

set_option autoImplicit false

abbrev Digest := Dsig.Digest50

/-! ## A kernel -/

/-- A circuit, how many of its public words are given, the words that the run starts from, and the order of its definitions. -/
structure Kernel where
  circuit : Circuit
  /-- The first so many public words are given from outside; the kernel computes the others. -/
  given : Nat
  inputs : List Nat
  order : List Def

/-- Whether `i` is one of the first `n` of `l`. -/
private def placeIn : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | _ :: _, 0, _ => false
  | x :: l, n + 1, i => x == i || placeIn l n i

private theorem placeIn_spec : ∀ (l : List Nat) (n i : Nat), placeIn l n i = true → ∃ j, j < n ∧ l[j]? = some i
  | [], _, _, h => by simp [placeIn] at h
  | _ :: _, 0, _, h => by simp [placeIn] at h
  | x :: l, n + 1, i, h => by
    simp only [placeIn, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.succ_pos n, by simp [h]⟩
    · obtain ⟨j, hj, e⟩ := placeIn_spec l n i h
      exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa using e⟩

private theorem at_of_getElem? {α : Type} {l : List α} {j : Nat} {a : α} (e : l[j]? = some a) : ∃ h : j < l.length, l[j] = a := by
  by_cases h : j < l.length
  · rw [List.getElem?_eq_getElem h] at e
    exact ⟨h, Option.some.inj e⟩
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at e
    cases e

/-- **Every word follows from the given public words.** The definitions are in an order in which each reads inputs and words before it, they reach
every word of the circuit, each public index lies in bounds, and each input is one of the given public words. An input that is a public word the kernel is to compute, or a private word,
is refused: a factor could be handed in as one. -/
def Kernel.direct (fns : Fns) (k : Kernel) : Bool :=
  (k.circuit.runOkFast fns k.inputs k.order &&
    k.inputs.all fun i => placeIn k.circuit.base.pubIoWords k.given i) &&
    k.circuit.base.pubIoWords.all fun i => decide (i < k.circuit.base.numWords)

/-- `w0` has the given public words of the statement `pubIo`. -/
def Kernel.Given (k : Kernel) (pubIo : List (BitVec 64)) (w0 : Nat → BitVec 64) : Prop :=
  ∀ (j : Nat) (hp : j < pubIo.length) (hw : j < k.circuit.base.pubIoWords.length), j < k.given →
    w0 (k.circuit.base.pubIoWords[j]'hw) = pubIo[j]'hp

/-- **Whoever has the given words runs the kernel.** For a statement that it takes, with any witness `w`, the run from an assignment that has the
given public words is `w` on every word of the circuit. -/
theorem owner_runs {k : Kernel} {fns : Fns} (hfn : FnOk k.circuit fns) (hd : k.direct fns = true) {pubIo : List (BitVec 64)}
    {w w0 : Nat → BitVec 64} (hs : k.circuit.Sat pubIo w) (h0 : k.Given pubIo w0) :
    ∀ i, i < k.circuit.base.numWords → k.circuit.run fns k.order w0 i = w i := by
  unfold Kernel.direct at hd
  rw [Bool.and_eq_true] at hd
  replace hd := hd.1
  rw [Bool.and_eq_true, List.all_eq_true] at hd
  refine k.circuit.run_eq fns hfn k.inputs k.order (Circuit.runOk_of_fast hd.1) pubIo w w0 hs fun i hi => ?_
  obtain ⟨j, hj, e⟩ := placeIn_spec _ _ _ (hd.2 i hi)
  obtain ⟨hw, rfl⟩ := at_of_getElem? e
  have hp : j < pubIo.length := by rw [hs.1.1]; exact hw
  rw [h0 j hp hw hj, hs.1.2.1 j hp hw]

/-- Two accepted statements with the same given words agree on every circuit word and hence on every public output. -/
theorem outputs_determined {k : Kernel} {fns : Fns} (hfn : FnOk k.circuit fns) (hd : k.direct fns = true) {p p' : List (BitVec 64)}
    {w w' : Nat → BitVec 64} (hs : k.circuit.Sat p w) (hs' : k.circuit.Sat p' w') (same : ∀ j, j < k.given → p[j]? = p'[j]?) :
    p = p' ∧ ∀ i, i < k.circuit.base.numWords → w i = w' i := by
  have g : k.Given p' w := by
    intro j hp' hw hj
    have hp : j < p.length := by rw [hs.1.1]; exact hw
    have e := same j hj
    rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hp'] at e
    rw [hs.1.2.1 j hp hw]
    exact Option.some.inj e
  have eq : ∀ i, i < k.circuit.base.numWords → w i = w' i := fun i hi =>
    (owner_runs hfn hd hs (fun j hp hw _ => hs.1.2.1 j hp hw) i hi).symm.trans
      (owner_runs hfn hd hs' g i hi)
  refine ⟨List.ext_getElem (hs.1.1.trans hs'.1.1.symm) ?_, eq⟩
  intro j hp hp'
  have hw : j < k.circuit.base.pubIoWords.length := hs.1.1 ▸ hp
  unfold Kernel.direct at hd
  rw [Bool.and_eq_true] at hd
  have bound := List.all_eq_true.mp hd.2 _ (List.getElem_mem hw)
  rw [← hs.1.2.1 j hp hw, ← hs'.1.2.1 j hp' hw]
  exact eq _ (of_decide_eq_true bound)

/-! ## What a kernel costs, and how large it is -/

/-- The weighted count of what the circuit constrains. -/
def Kernel.cost (W : Weights) (k : Kernel) : Nat := (costOf k.circuit).weigh W

/-- The steps of a run: one for each definition. -/
def Kernel.steps (k : Kernel) : Nat := k.order.length

def linNodes (l : SlabLin) : Nat := 1 + l.terms.length

/-- What there is to read of a kernel: a node for each linear form and each of its terms, each read, each input and each definition. -/
def Kernel.nodes (k : Kernel) : Nat :=
  (k.circuit.base.allAndRows.map fun r => linNodes r.a + linNodes r.b + linNodes r.c).sum +
    (k.circuit.base.mulRows.map fun r => linNodes r.lhs + linNodes r.rhs + linNodes r.lo + linNodes r.hi).sum +
    (k.circuit.base.allShoutReads.map fun r => 1 + linNodes r.addr + (r.vals.map linNodes).sum).sum + k.inputs.length + k.order.length

/-- The most steps and nodes of a kernel that is put in force. -/
structure Budgets where
  maxSteps : Nat
  maxNodes : Nat
  deriving DecidableEq, Repr

/-! ## The ratchet -/

/-- **An improvement**: the new kernel takes the same public words with as many of them given, costs less by `drop`, runs in no more steps, and
every word of it follows from the given public words. The two circuits may have other words, in another layout. -/
structure SkewParetoRatchet (W : Weights) (fns : Fns) (old new : Kernel) (drop : Nat) : Prop where
  drop_pos : 0 < drop
  cost_strict : new.cost W + drop ≤ old.cost W
  steps_noninc : new.steps ≤ old.steps
  given_eq : new.given = old.given
  same : Same old.circuit new.circuit
  direct : new.direct fns = true

/-- What is decided by looking at the two kernels. -/
def checkSyntax (W : Weights) (fns : Fns) (budgets : Budgets) (old new : Kernel) (drop : Nat) : Bool :=
  decide (0 < drop) && decide (new.cost W + drop ≤ old.cost W) && decide (new.steps ≤ old.steps) && decide (new.given = old.given) &&
    decide (new.steps ≤ budgets.maxSteps) && decide (new.nodes ≤ budgets.maxNodes) && new.direct fns

theorem checkSyntax_iff {W : Weights} {fns : Fns} {budgets : Budgets} {old new : Kernel} {drop : Nat} :
    checkSyntax W fns budgets old new drop = true ↔
      0 < drop ∧ new.cost W + drop ≤ old.cost W ∧ new.steps ≤ old.steps ∧ new.given = old.given ∧ new.steps ≤ budgets.maxSteps ∧
        new.nodes ≤ budgets.maxNodes ∧ new.direct fns = true := by
  simp only [checkSyntax, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The offer names the finder and the drop, and proves both circuits take the same public words.
Replaying a list of passes from the old circuit to the new supplies this proof (`SlabSupercompile.replay_same`). -/
structure ReifiedSkewCandidate (old new : Kernel) where
  drop : Nat
  same : Same old.circuit new.circuit
  finder : Digest

/-- **An admitted improvement.** Nobody builds one but `admitReifiedSkewRatchet?`. -/
structure ReifiedSkewRatchetCert (W : Weights) (fns : Fns) (budgets : Budgets) (old new : Kernel) where
  private mk ::
  cand : ReifiedSkewCandidate old new
  syntax_ok : checkSyntax W fns budgets old new cand.drop = true

/-- The one way to a `ReifiedSkewRatchetCert`. -/
def admitReifiedSkewRatchet? (W : Weights) (fns : Fns) (budgets : Budgets) {old new : Kernel} (cand : ReifiedSkewCandidate old new) :
    Option (ReifiedSkewRatchetCert W fns budgets old new) :=
  if h : checkSyntax W fns budgets old new cand.drop = true then some ⟨cand, h⟩ else none

theorem admitReifiedSkewRatchet?_isSome_iff {W : Weights} {fns : Fns} {budgets : Budgets} {old new : Kernel} (cand : ReifiedSkewCandidate old new) :
    (admitReifiedSkewRatchet? W fns budgets cand).isSome = true ↔ checkSyntax W fns budgets old new cand.drop = true := by
  unfold admitReifiedSkewRatchet?
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun hs => (by cases hs), fun ok => absurd ok h⟩

variable {W : Weights} {fns : Fns} {budgets : Budgets}

/-- An admitted improvement is an improvement, within the budgets. -/
theorem ReifiedSkewRatchetCert.ratchets {old new : Kernel} (cert : ReifiedSkewRatchetCert W fns budgets old new) :
    SkewParetoRatchet W fns old new cert.cand.drop ∧ new.steps ≤ budgets.maxSteps ∧ new.nodes ≤ budgets.maxNodes := by
  obtain ⟨a, b, c, d, e, f, g⟩ := checkSyntax_iff.1 cert.syntax_ok
  exact ⟨⟨a, b, c, d, cert.cand.same, g⟩, e, f⟩

/-- **The way out after an improvement.** Whoever has the given public words of a statement that the old kernel took computes the witness of the new
one, in no more definitions than the budget has, and asks nobody. -/
theorem ransom_free_exit {old new : Kernel} (cert : ReifiedSkewRatchetCert W fns budgets old new) (hfn : FnOk new.circuit fns)
    {pubIo : List (BitVec 64)} (took : ∃ w, old.circuit.Sat pubIo w) {w0 : Nat → BitVec 64} (h0 : new.Given pubIo w0) :
    ∃ w, new.circuit.Sat pubIo w ∧ (∀ i, i < new.circuit.base.numWords → new.circuit.run fns new.order w0 i = w i) ∧
      new.steps ≤ budgets.maxSteps := by
  obtain ⟨r, steps, _⟩ := cert.ratchets
  obtain ⟨w, hw⟩ := (r.same pubIo).1 took
  exact ⟨w, hw, owner_runs hfn r.direct hw h0, steps⟩

/-- A kernel that is not direct is admitted for no drop and under no budgets. -/
theorem not_admitted_of_not_direct {old new : Kernel} (h : new.direct fns = false) (cand : ReifiedSkewCandidate old new) :
    admitReifiedSkewRatchet? W fns budgets cand = none := by
  cases e : admitReifiedSkewRatchet? W fns budgets cand with
  | none => rfl
  | some cert =>
    have := cert.ratchets.1.direct
    rw [h] at this
    cases this

/-! ## Circuits of rows alone -/

/-- A circuit without blocks, reads and calls is satisfied when its public words and its rows are. -/
theorem sat_rows (c : Circuit) (hb : c.base.blocks = []) (hr : c.base.shoutReads = []) (hc : c.calls = []) {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (len : pubIo.length = c.base.pubIoWords.length)
    (pub : ∀ (k : Nat) (hk : k < pubIo.length) (hkw : k < c.base.pubIoWords.length), w (c.base.pubIoWords[k]'hkw) = pubIo[k]'hk)
    (ands : ∀ r ∈ c.base.andRows, r.Sat w) (muls : ∀ r ∈ c.base.mulRows, r.Sat w) : c.Sat pubIo w := by
  refine ⟨⟨len, pub, fun r h => ands r ?_, muls, fun rd h => absurd h ?_⟩, fun b h => absurd h ?_⟩
  · simpa [SlabCircuit.allAndRows, hb] using h
  · simp [SlabCircuit.allShoutReads, hb, hr]
  · simp [hc]

/-- The same, with the public words in a form that is decided for a circuit and an assignment that are written out. -/
theorem sat_rows_of (c : Circuit) (hb : c.base.blocks = []) (hr : c.base.shoutReads = []) (hc : c.calls = []) {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (len : pubIo.length = c.base.pubIoWords.length)
    (pub : ∀ k, k < c.base.pubIoWords.length → (c.base.pubIoWords[k]?).map w = pubIo[k]?)
    (ands : ∀ r ∈ c.base.andRows, r.Sat w) (muls : ∀ r ∈ c.base.mulRows, r.Sat w) : c.Sat pubIo w := by
  refine sat_rows c hb hr hc len (fun k hk hkw => ?_) ands muls
  have e := pub k hkw
  rw [List.getElem?_eq_getElem hkw, List.getElem?_eq_getElem hk] at e
  exact Option.some.inj e

private instance decAnd (r : SlabAndRow) (w : Nat → BitVec 64) : Decidable (r.Sat w) :=
  inferInstanceAs (Decidable ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64))

private instance decMul (r : SlabMul64Row) (w : Nat → BitVec 64) : Decidable (r.Sat w) :=
  inferInstanceAs (Decidable ((r.lhs.eval w).toNat * (r.rhs.eval w).toNat = (r.lo.eval w).toNat + 2 ^ 64 * (r.hi.eval w).toNat))

/-! ## The circuit that asks for two factors -/

/-- Words `p`, `q`, `n`, `h` with `p * q = n + 2^64 h`, and `n` public. -/
def lockedCircuit : Circuit :=
  { base := { numWords := 4, pubIoWords := [2], andRows := [], mulRows := [⟨.word 0, .word 1, .word 2, .word 3⟩] } }

/-- `lockedPay`: that circuit, with whatever is given, read and ordered. -/
def lockedPay (g : Nat) (inputs : List Nat) (order : List Def) : Kernel := ⟨lockedCircuit, g, inputs, order⟩

private def threeFive : Nat → BitVec 64 := fun i => if i = 0 then 3#64 else if i = 1 then 5#64 else if i = 2 then 15#64 else 0#64
private def fiveThree : Nat → BitVec 64 := fun i => if i = 0 then 5#64 else if i = 1 then 3#64 else if i = 2 then 15#64 else 0#64

private theorem locked_threeFive : lockedCircuit.Sat [15#64] threeFive :=
  sat_rows_of lockedCircuit rfl rfl rfl rfl (by decide) (by decide) (by decide)

private theorem locked_fiveThree : lockedCircuit.Sat [15#64] fiveThree :=
  sat_rows_of lockedCircuit rfl rfl rfl rfl (by decide) (by decide) (by decide)

/-- **A circuit that asks for factors is direct under no inputs and no order**, whatever is given: `15` has the witnesses `3 * 5` and `5 * 3`, and a
direct kernel has one. -/
theorem lockedPay_never_direct (fns : Fns) (g : Nat) (inputs : List Nat) (order : List Def) :
    (lockedPay g inputs order).direct fns = false := by
  cases h : (lockedPay g inputs order).direct fns with
  | false => rfl
  | true =>
    have hfn : FnOk (lockedPay g inputs order).circuit fns := by
      intro k b run hb
      simp [lockedPay, lockedCircuit] at hb
    have e : threeFive 0 = fiveThree 0 :=
      (outputs_determined hfn h locked_threeFive locked_fiveThree (fun _ _ => rfl)).2 0 (by show 0 < 4; decide)
    exact absurd e (by decide)

/-- It is admitted in place of no kernel. -/
theorem lockedPay_refused {old : Kernel} (g : Nat) (inputs : List Nat) (order : List Def)
    (cand : ReifiedSkewCandidate old (lockedPay g inputs order)) : admitReifiedSkewRatchet? W fns budgets cand = none :=
  not_admitted_of_not_direct (lockedPay_never_direct fns g inputs order) cand

/-! ## A shift that wraps -/

/-- `y = (x <<< 1) >>> 1`, with `x` and `y` public. -/
def shlShr : Kernel :=
  ⟨{ base := { numWords := 3, pubIoWords := [0, 1]
               andRows := [.eqLin (.word 2) (.shift 0 (.sll 1)), .eqLin (.word 1) (.shift 2 (.srl 1))] } }, 1, [0], [.row 2 0, .row 1 1]⟩

/-- `y = x`: the same without the shifts, which it is not for an `x` with the top bit. -/
def asIs : Kernel := ⟨{ base := { numWords := 2, pubIoWords := [0, 1], andRows := [.eqLin (.word 1) (.word 0)] } }, 1, [0], [.row 1 0]⟩

private def topBit : Nat → BitVec 64 := fun i => if i = 0 then 0x8000000000000000#64 else 0#64

private theorem shlShr_takes : shlShr.circuit.Sat [0x8000000000000000#64, 0#64] topBit :=
  sat_rows_of shlShr.circuit rfl rfl rfl rfl (by decide) (by decide) (by decide)

/-- **Dropping a shift that wraps is no improvement**: the two do not take the same public words, so nothing is offered for it, whatever it costs. -/
theorem wrapping_shift_refuted : ReifiedSkewCandidate shlShr asIs → False := by
  intro cand
  obtain ⟨w, hw⟩ := (cand.same [0x8000000000000000#64, 0#64]).1 ⟨topBit, shlShr_takes⟩
  have h0 : w 0 = 0x8000000000000000#64 := hw.1.2.1 0 (by decide) (by decide)
  have h1 : w 1 = 0#64 := hw.1.2.1 1 (by decide) (by decide)
  have row := hw.1.2.2.1 (SlabAndRow.eqLin (SlabLin.word 1) (SlabLin.word 0)) (by decide)
  rw [eqLin_sat_iff, eval_word, eval_word, h0, h1] at row
  exact absurd row (by decide)

/-! ## The sum of two elements of `GF(2^192)`, laid out twice -/

/-- Three limbs `a`, `b` and `c` in words `0..8`. The sum of each pair of limbs is computed into a word of its own and then copied to its place. -/
def aosRows : List SlabAndRow :=
  [.eqLin (.word 9) ((SlabLin.word 0).xor (.word 3)), .eqLin (.word 6) (.word 9), .eqLin (.word 10) ((SlabLin.word 1).xor (.word 4)),
    .eqLin (.word 7) (.word 10), .eqLin (.word 11) ((SlabLin.word 2).xor (.word 5)), .eqLin (.word 8) (.word 11)]

/-- The sum of each pair of limbs, in its place. -/
def soaRows : List SlabAndRow :=
  [.eqLin (.word 6) ((SlabLin.word 0).xor (.word 3)), .eqLin (.word 7) ((SlabLin.word 1).xor (.word 4)),
    .eqLin (.word 8) ((SlabLin.word 2).xor (.word 5))]

def gf192Aos : Kernel :=
  ⟨{ base := { numWords := 12, pubIoWords := [0, 1, 2, 3, 4, 5, 6, 7, 8], andRows := aosRows } }, 6, [0, 1, 2, 3, 4, 5],
    [.row 9 0, .row 6 1, .row 10 2, .row 7 3, .row 11 4, .row 8 5]⟩

def gf192Soa : Kernel :=
  ⟨{ base := { numWords := 9, pubIoWords := [0, 1, 2, 3, 4, 5, 6, 7, 8], andRows := soaRows } }, 6, [0, 1, 2, 3, 4, 5],
    [.row 6 0, .row 7 1, .row 8 2]⟩

private theorem aos_iff (w : Nat → BitVec 64) : (∀ r ∈ aosRows, r.Sat w) ↔
    (w 9 = w 0 ^^^ w 3 ∧ w 6 = w 9) ∧ (w 10 = w 1 ^^^ w 4 ∧ w 7 = w 10) ∧ (w 11 = w 2 ^^^ w 5 ∧ w 8 = w 11) := by
  simp [aosRows, eqLin_sat_iff, eval_xor, eval_word, and_assoc]

private theorem soa_iff (w : Nat → BitVec 64) : (∀ r ∈ soaRows, r.Sat w) ↔ w 6 = w 0 ^^^ w 3 ∧ w 7 = w 1 ^^^ w 4 ∧ w 8 = w 2 ^^^ w 5 := by
  simp [soaRows, eqLin_sat_iff, eval_xor, eval_word]

/-- The words of the first layout from those of the second. -/
private def unhoist (w : Nat → BitVec 64) : Nat → BitVec 64 := fun i =>
  if i < 9 then w i else if i = 9 then w 0 ^^^ w 3 else if i = 10 then w 1 ^^^ w 4 else w 2 ^^^ w 5

private theorem pub_low : ∀ (k : Nat) (h : k < gf192Aos.circuit.base.pubIoWords.length), gf192Aos.circuit.base.pubIoWords[k] < 9 := by decide

/-- **The two layouts take the same public words**: `c` is `a + b` in `GF(2^192)`, limb by limb. -/
theorem gf192_same : Same gf192Aos.circuit gf192Soa.circuit := by
  intro pub
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := (aos_iff w).1 fun r hr => hw.1.2.2.1 r (List.mem_append.2 (.inr hr))
    exact ⟨w, sat_rows _ rfl rfl rfl hw.1.1 hw.1.2.1 ((soa_iff w).2 ⟨b.trans a, d.trans c, f.trans e⟩) (by intro r h; simp [gf192Soa] at h)⟩
  · rintro ⟨w, hw⟩
    have rows := (soa_iff w).1 fun r hr => hw.1.2.2.1 r (List.mem_append.2 (.inr hr))
    refine ⟨unhoist w, sat_rows _ rfl rfl rfl hw.1.1 (fun k hk hkw => ?_) ((aos_iff (unhoist w)).2 ?_) (by intro r h; simp [gf192Aos] at h)⟩
    · have e : unhoist w (gf192Aos.circuit.base.pubIoWords[k]) = w (gf192Aos.circuit.base.pubIoWords[k]) := by
        simp [unhoist, pub_low k hkw]
      exact e.trans (hw.1.2.1 k hk hkw)
    · simpa [unhoist] using rows

/-- Eight for a product, four for a read, one for an AND row and for a shifted term. -/
def flagshipWeights : Weights := ⟨8, 1, 1, 4⟩
def flagshipBudgets : Budgets := ⟨16, 64⟩
/-- No call blocks, so no functions for them. -/
def noFns : Fns := fun _ => none

/-- The first layout improved to the second, for the three rows that it saves. -/
def flagship : ReifiedSkewCandidate gf192Aos gf192Soa := ⟨3, gf192_same, 1#400⟩

-- It is admitted: six rows against three, three definitions for six, and every word from the six given limbs.
#guard (gf192Aos.cost flagshipWeights, gf192Soa.cost flagshipWeights, gf192Aos.steps, gf192Soa.steps) == (6, 3, 6, 3)
#guard (admitReifiedSkewRatchet? flagshipWeights noFns flagshipBudgets flagship).isSome
-- Not for a drop that is not there, in fewer steps than it takes, or in fewer nodes than it has.
#guard (admitReifiedSkewRatchet? flagshipWeights noFns flagshipBudgets (⟨4, gf192_same, 1#400⟩ : ReifiedSkewCandidate gf192Aos gf192Soa)).isNone
#guard (admitReifiedSkewRatchet? flagshipWeights noFns ⟨2, 64⟩ flagship).isNone
#guard (admitReifiedSkewRatchet? flagshipWeights noFns ⟨16, 10⟩ flagship).isNone
-- Nor with a limb of the sum handed in as an input, which is a public word and not a given one; nor with an order that leaves a word out.
#guard !(({ gf192Soa with inputs := [0, 1, 2, 3, 4, 5, 8], order := [.row 6 0, .row 7 1] } : Kernel).direct noFns)
#guard !(({ gf192Soa with order := [.row 6 0, .row 7 1] } : Kernel).direct noFns)
-- A public output beyond the run is refused even when the schedule covers every allocated word.
#guard !(({ gf192Soa with circuit := { gf192Soa.circuit with
  base := { gf192Soa.circuit.base with pubIoWords := gf192Soa.circuit.base.pubIoWords ++ [9] } } } : Kernel).direct noFns)
-- The circuit that asks for factors, with the product given and the product row as its one definition.
#guard !((lockedPay 1 [2] [.mul 0]).direct noFns)

/-! ## The account -/

/-- The kernel in force, a principal and a bounty. -/
structure Contract where
  kernel : Kernel
  principal : Nat
  bounty : Nat

inductive Move where
  | fund (principal bounty : Nat)
  | pay (amount : Nat)
  /-- Put `next` in force and pay `finder` for the drop. -/
  | improve (next : Kernel) (finder : Digest) (drop : Nat)
  /-- The sponsor takes back what no prize can reach. -/
  | refund (amount : Nat)

/-- What an improvement by `drop` earns: `reward` for each unit, or what is left of the bounty. -/
def prize (reward : Nat) (s : Contract) (drop : Nat) : Nat := min s.bounty (reward * drop)

def Move.won (reward : Nat) (s : Contract) : Move → Nat
  | .improve _ _ drop => prize reward s drop
  | _ => 0

/-- Whom a move pays out of the bounty, and how much. -/
def Move.credit (reward : Nat) (sponsor : Digest) (s : Contract) : Move → Option (Digest × Nat)
  | .improve _ finder drop => some (finder, prize reward s drop)
  | .refund n => some (sponsor, n)
  | _ => none

def Move.toPrincipal : Move → Nat
  | .fund p _ => p
  | _ => 0
def Move.toBounty : Move → Nat
  | .fund _ b => b
  | _ => 0
def Move.paid : Move → Nat
  | .pay w => w
  | _ => 0
def Move.back : Move → Nat
  | .refund n => n
  | _ => 0

def sumOf (f : Move → Nat) : List Move → Nat
  | [] => 0
  | m :: l => f m + sumOf f l

/-- **One move.** That the owner signed a payment, and what the kernel in force says of it, is not said here. A refund leaves `reward` for each unit
of the cost of the kernel in force, which is all that improvements of it can ever earn (`prizes_bounded`). -/
inductive Leg (W : Weights) (fns : Fns) (budgets : Budgets) (reward : Nat) (s : Contract) : Move → Contract → Prop where
  | fund (p b : Nat) : Leg W fns budgets reward s (.fund p b) { s with principal := s.principal + p, bounty := s.bounty + b }
  | pay (w : Nat) (has : w ≤ s.principal) : Leg W fns budgets reward s (.pay w) { s with principal := s.principal - w }
  | improve (next : Kernel) (cert : ReifiedSkewRatchetCert W fns budgets s.kernel next) :
      Leg W fns budgets reward s (.improve next cert.cand.finder cert.cand.drop)
        { s with kernel := next, bounty := s.bounty - prize reward s cert.cand.drop }
  | refund (n : Nat) (spare : reward * s.kernel.cost W + n ≤ s.bounty) : Leg W fns budgets reward s (.refund n) { s with bounty := s.bounty - n }

/-- Moves one after another, and what they paid in prizes. -/
inductive Run (W : Weights) (fns : Fns) (budgets : Budgets) (reward : Nat) : Contract → List Move → Nat → Contract → Prop where
  | nil (s : Contract) : Run W fns budgets reward s [] 0 s
  | cons {s s' s'' : Contract} {m : Move} {ms : List Move} {n : Nat} (one : Leg W fns budgets reward s m s')
      (rest : Run W fns budgets reward s' ms n s'') : Run W fns budgets reward s (m :: ms) (m.won reward s + n) s''

variable {reward : Nat} {s s' : Contract} {ms : List Move} {n : Nat}

theorem prize_le_bounty (drop : Nat) : prize reward s drop ≤ s.bounty := Nat.min_le_left _ _

/-- **The books.** The principal changes by what is funded and what its owner takes; prizes and refunds come out of the bounty and out of nothing
else. -/
theorem books (h : Run W fns budgets reward s ms n s') :
    s'.principal + sumOf Move.paid ms = s.principal + sumOf Move.toPrincipal ms ∧
      s'.bounty + n + sumOf Move.back ms = s.bounty + sumOf Move.toBounty ms := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons s _ _ _ _ _ one _ ih =>
    obtain ⟨i1, i2⟩ := ih
    cases one with
    | fund p b => simp only [sumOf, Move.paid, Move.toPrincipal, Move.toBounty, Move.back, Move.won] at *; omega
    | pay w has => simp only [sumOf, Move.paid, Move.toPrincipal, Move.toBounty, Move.back, Move.won] at *; omega
    | improve next cert =>
      have := prize_le_bounty (reward := reward) (s := s) cert.cand.drop
      simp only [sumOf, Move.paid, Move.toPrincipal, Move.toBounty, Move.back, Move.won] at *; omega
    | refund k spare => simp only [sumOf, Move.paid, Move.toPrincipal, Move.toBounty, Move.back, Move.won] at *; omega

/-- **Improvements and refunds never touch the principal**, however many there are and whoever sends them. -/
theorem principal_conservation_under_any_ratchet_sequence (h : Run W fns budgets reward s ms n s')
    (only : ∀ m ∈ ms, (∃ next finder drop, m = .improve next finder drop) ∨ ∃ k, m = .refund k) : s'.principal = s.principal := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    have rest := ih fun m hm => only m (List.mem_cons_of_mem _ hm)
    have first := only _ List.mem_cons_self
    cases one with
    | fund p b => rcases first with ⟨_, _, _, e⟩ | ⟨_, e⟩ <;> cases e
    | pay w has => rcases first with ⟨_, _, _, e⟩ | ⟨_, e⟩ <;> cases e
    | improve next cert => exact rest
    | refund k spare => exact rest

/-- **At most `reward` for each unit of cost saved in all.** -/
private theorem nominal_bound (h : Run W fns budgets reward s ms n s') : n + reward * s'.kernel.cost W ≤ reward * s.kernel.cost W := by
  induction h with
  | nil => simp
  | @cons s _ _ _ _ _ one _ ih =>
    cases one with
    | fund p b => simpa [Move.won] using ih
    | pay w has => simpa [Move.won] using ih
    | refund k spare => simpa [Move.won] using ih
    | improve next cert =>
      have less := Nat.mul_le_mul_left reward cert.ratchets.1.cost_strict
      rw [Nat.mul_add] at less
      have : prize reward s cert.cand.drop ≤ reward * cert.cand.drop := Nat.min_le_right _ _
      simp only [Move.won] at *
      omega

/-- Two executions of the very same moves, with the same payment at each step. -/
inductive SamePayments (W : Weights) (fns : Fns) (budgets : Budgets) (reward : Nat) :
    Contract → Contract → List Move → Prop where
  | nil (a b) : SamePayments W fns budgets reward a b []
  | cons {a b a' b' m ms} (left : Leg W fns budgets reward a m a')
      (right : Leg W fns budgets reward b m b')
      (paid : m.won reward a = m.won reward b)
      (rest : SamePayments W fns budgets reward a' b' ms) :
      SamePayments W fns budgets reward a b (m :: ms)

private def restore (s : Contract) (k : Nat) : Contract := { s with bounty := s.bounty + k }

private theorem restore_leg {m : Move} (leg : Leg W fns budgets reward s m s')
    (reserve : reward * s.kernel.cost W ≤ s.bounty) (k : Nat) :
    Leg W fns budgets reward (restore s k) m (restore s' k) ∧
    m.won reward s = m.won reward (restore s k) ∧ reward * s'.kernel.cost W ≤ s'.bounty := by
  cases leg with
  | fund p b =>
    refine ⟨?_, rfl, by dsimp; omega⟩
    simp only [restore, Nat.add_right_comm s.bounty b k]
    exact .fund p b
  | pay w has => exact ⟨.pay w has, rfl, reserve⟩
  | refund n spare =>
    have ok : reward * (restore s k).kernel.cost W + n ≤ (restore s k).bounty := by
      dsimp [restore]; omega
    refine ⟨?_, rfl, by dsimp; omega⟩
    simpa only [restore, show s.bounty + k - n = s.bounty - n + k by omega] using
      (Leg.refund (fns := fns) (budgets := budgets) n ok)
  | improve next cert =>
    have less := Nat.mul_le_mul_left reward cert.ratchets.1.cost_strict
    rw [Nat.mul_add] at less
    have full : prize reward s cert.cand.drop = reward * cert.cand.drop := Nat.min_eq_right (by omega)
    have same : prize reward (restore s k) cert.cand.drop = prize reward s cert.cand.drop := by
      rw [full]; exact Nat.min_eq_right (by dsimp [restore]; omega)
    refine ⟨?_, same.symm, by dsimp; omega⟩
    have step := Leg.improve (s := restore s k) (reward := reward) next cert
    rw [same] at step
    simpa only [restore, show s.bounty + k - prize reward s cert.cand.drop =
      s.bounty - prize reward s cert.cand.drop + k by omega] using step

private theorem restore_run (run : Run W fns budgets reward s ms n s')
    (reserve : reward * s.kernel.cost W ≤ s.bounty) (k : Nat) :
    Run W fns budgets reward (restore s k) ms n (restore s' k) ∧
    SamePayments W fns budgets reward s (restore s k) ms ∧
    reward * s'.kernel.cost W ≤ s'.bounty := by
  induction run with
  | nil => exact ⟨.nil _, .nil _ _, reserve⟩
  | cons one _ ih =>
    obtain ⟨step, same, next⟩ := restore_leg one reserve k
    obtain ⟨tail, paired, last⟩ := ih next
    exact ⟨by rw [same]; exact .cons step tail, .cons one step same paired, last⟩

/-- **A refund changes no prize.** Every suffix executed after the refund can also
run without it, with identical payments at each step and the reserve still covered. -/
theorem refund_leaves_prizes {k : Nat} (spare : reward * s.kernel.cost W + k ≤ s.bounty)
    (run : Run W fns budgets reward { s with bounty := s.bounty - k } ms n s') :
    Run W fns budgets reward s ms n { s' with bounty := s'.bounty + k } ∧
    SamePayments W fns budgets reward { s with bounty := s.bounty - k } s ms ∧
    reward * s'.kernel.cost W ≤ s'.bounty := by
  simpa only [restore, Nat.sub_add_cancel (show k ≤ s.bounty by omega)] using
    restore_run run (by dsimp; omega) k

private theorem drop_leg {t u : Contract} {k : Nat} {m : Move} (leg : Leg W fns budgets reward (restore t k) m u)
    (reserve : reward * t.kernel.cost W ≤ t.bounty) (no : ∀ j, m ≠ .refund j) :
    ∃ u', u = restore u' k ∧ Leg W fns budgets reward t m u' := by
  cases leg with
  | fund p b => exact ⟨{ t with principal := t.principal + p, bounty := t.bounty + b }, by simp only [restore, Nat.add_right_comm], .fund p b⟩
  | pay w has => exact ⟨_, rfl, .pay w has⟩
  | refund j _ => exact absurd rfl (no j)
  | improve next cert =>
    have step := Leg.improve (s := t) (reward := reward) next cert
    have same : prize reward t cert.cand.drop = prize reward (restore t k) cert.cand.drop := (restore_leg step reserve k).2.1
    have le := prize_le_bounty (reward := reward) (s := t) cert.cand.drop
    refine ⟨_, ?_, step⟩
    rw [← same]
    simp only [restore, show t.bounty + k - prize reward t cert.cand.drop = t.bounty - prize reward t cert.cand.drop + k by omega]

private theorem drop_run {a : Contract} {k : Nat} (run : Run W fns budgets reward a ms n s') : ∀ t : Contract, a = restore t k →
    reward * t.kernel.cost W ≤ t.bounty → (∀ m ∈ ms, ∀ j, m ≠ .refund j) →
    ∃ t', s' = restore t' k ∧ Run W fns budgets reward t ms n t' ∧ SamePayments W fns budgets reward t (restore t k) ms := by
  induction run with
  | nil => rintro t rfl _ _; exact ⟨t, rfl, .nil _, .nil _ _⟩
  | cons one _ ih =>
    rintro t rfl reserve no
    obtain ⟨u, rfl, step⟩ := drop_leg one reserve (no _ List.mem_cons_self)
    obtain ⟨whole, same, next⟩ := restore_leg step reserve k
    obtain ⟨t', e, tail, paired⟩ := ih u rfl next fun m hm => no m (List.mem_cons_of_mem _ hm)
    exact ⟨t', e, by rw [← same]; exact .cons step tail, .cons step whole same paired⟩

/-- **A refund takes nothing from whoever is still to be paid.** Whatever moves could have been made without it, but for other refunds, can be made after it, with the same
payment at each step. -/
theorem refund_takes_nothing_from_finders {k : Nat} (spare : reward * s.kernel.cost W + k ≤ s.bounty) (run : Run W fns budgets reward s ms n s')
    (no : ∀ m ∈ ms, ∀ j, m ≠ .refund j) :
    ∃ t, s' = { t with bounty := t.bounty + k } ∧ Run W fns budgets reward { s with bounty := s.bounty - k } ms n t ∧
      SamePayments W fns budgets reward { s with bounty := s.bounty - k } s ms := by
  have e : s = restore { s with bounty := s.bounty - k } k := by simp only [restore, Nat.sub_add_cancel (show k ≤ s.bounty by omega)]
  obtain ⟨t, end_, short, paired⟩ := drop_run run _ e (by dsimp only; omega) no
  rw [← e] at paired
  exact ⟨t, end_, short, paired⟩

/-- The drop of an admitted improvement is one that the kernel in force has. -/
theorem drop_le_cost {old new : Kernel} (cert : ReifiedSkewRatchetCert W fns budgets old new) : cert.cand.drop ≤ old.cost W := by
  have := cert.ratchets.1.cost_strict
  omega

/-- The kernel at the end takes the public words that the first one took, with as many of them given. -/
theorem same_statement (h : Run W fns budgets reward s ms n s') :
    Same s.kernel.circuit s'.kernel.circuit ∧ s'.kernel.given = s.kernel.given := by
  induction h with
  | nil s => exact ⟨Dsig.Compiler.SlabSupercompile.Same.refl _, rfl⟩
  | cons one _ ih =>
    cases one with
    | fund p b => exact ih
    | pay w has => exact ih
    | refund k spare => exact ih
    | improve next cert => exact ⟨cert.ratchets.1.same.trans ih.1, ih.2.trans cert.ratchets.1.given_eq⟩

/-- Each run either keeps the original kernel or reaches a cheaper, runnable kernel within the budgets. -/
theorem Run.kernel_bounds (h : Run W fns budgets reward s ms n s') :
    s'.kernel = s.kernel ∨
      (s'.kernel.cost W < s.kernel.cost W ∧ s'.kernel.steps ≤ s.kernel.steps ∧
       s'.kernel.steps ≤ budgets.maxSteps ∧ s'.kernel.nodes ≤ budgets.maxNodes ∧ s'.kernel.direct fns = true) := by
  induction h with
  | nil => exact .inl rfl
  | @cons s _ t _ _ _ one _ ih =>
    cases one with
    | fund | pay | refund => exact ih
    | improve next cert =>
      obtain ⟨r, steps, nodes⟩ := cert.ratchets
      have lt : next.cost W < s.kernel.cost W := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right r.drop_pos) r.cost_strict
      right
      rcases ih with same | ⟨less, le, capped⟩
      · change t.kernel = next at same
        rw [same]
        exact ⟨lt, r.steps_noninc, steps, nodes, r.direct⟩
      · exact ⟨Nat.lt_trans less lt, Nat.le_trans le r.steps_noninc, capped⟩

/-- **Splitting an improvement cannot earn more.** For every changed kernel there is an admitted direct
leg crediting the entire cost difference. Give it exactly the bounty made available to the run (including
later deposits), so the comparison holds even when its payment hits the cap. -/
theorem prizes_bounded (h : Run W fns budgets reward s ms n s') :
    n + reward * s'.kernel.cost W ≤ reward * s.kernel.cost W ∧
    (∀ finder : Digest,
      let upfront := { s with bounty := s.bounty + sumOf Move.toBounty ms }
      let direct := Move.improve s'.kernel finder (s.kernel.cost W - s'.kernel.cost W)
      n ≤ direct.won reward upfront ∧ (s'.kernel ≠ s.kernel → ∃ t, Leg W fns budgets reward upfront direct t)) := by
  have nominal := nominal_bound h
  refine ⟨nominal, fun finder => ⟨?_, ?_⟩⟩
  · change n ≤ min (s.bounty + sumOf Move.toBounty ms) (reward * (s.kernel.cost W - s'.kernel.cost W))
    have funds := (books h).2
    rw [Nat.mul_sub]
    omega
  intro changed
  obtain ⟨lt, steps, stepCap, nodeCap, runnable⟩ := h.kernel_bounds.resolve_left changed
  obtain ⟨same, given⟩ := same_statement h
  let cand : ReifiedSkewCandidate s.kernel s'.kernel := ⟨s.kernel.cost W - s'.kernel.cost W, same, finder⟩
  have ok : checkSyntax W fns budgets s.kernel s'.kernel cand.drop = true := by
    apply checkSyntax_iff.2
    exact ⟨Nat.sub_pos_of_lt lt, by dsimp [cand]; omega, steps, given, stepCap, nodeCap, runnable⟩
  let cert : ReifiedSkewRatchetCert W fns budgets s.kernel s'.kernel := ⟨cand, ok⟩
  let upfront := { s with bounty := s.bounty + sumOf Move.toBounty ms }
  exact ⟨_, Leg.improve (s := upfront) _ cert⟩

/-- Every kernel that is ever in force is direct, if the first one is. -/
theorem keeps_direct (h : Run W fns budgets reward s ms n s') (d : s.kernel.direct fns = true) : s'.kernel.direct fns = true := by
  induction h with
  | nil => exact d
  | cons one _ ih =>
    cases one with
    | fund p b => exact ih d
    | pay w has => exact ih d
    | refund k spare => exact ih d
    | improve next cert => exact ih cert.ratchets.1.direct

/-- **Nobody's improvements take the kernel from whoever runs it.** After any moves by anybody, for a statement that the first kernel took, whoever
has its given public words computes the witness of the kernel in force. -/
theorem owner_exit_after (h : Run W fns budgets reward s ms n s') (d : s.kernel.direct fns = true) (hfn : FnOk s'.kernel.circuit fns)
    {pubIo : List (BitVec 64)} (took : ∃ w, s.kernel.circuit.Sat pubIo w) {w0 : Nat → BitVec 64} (h0 : s'.kernel.Given pubIo w0) :
    ∃ w, s'.kernel.circuit.Sat pubIo w ∧ ∀ i, i < s'.kernel.circuit.base.numWords → s'.kernel.circuit.run fns s'.kernel.order w0 i = w i := by
  obtain ⟨w, hw⟩ := ((same_statement h).1 pubIo).1 took
  exact ⟨w, hw, owner_runs hfn (keeps_direct h d) hw h0⟩

/-- **The circuit that asks for factors is put in force by nobody.** -/
theorem no_locked {g drop : Nat} {inputs : List Nat} {order : List Def} {finder : Digest} :
    ¬ Leg W fns budgets reward s (.improve (lockedPay g inputs order) finder drop) s' := by
  intro leg
  cases leg with
  | improve _ cert =>
    have := cert.ratchets.1.direct
    rw [lockedPay_never_direct] at this
    cases this

/-! ## What a receiver checks -/

/-- What a certificate is of: who found the kernel, the keys of the kernel in force and of the new one, and the drop. -/
structure Claim where
  finder : Digest
  oldVk : Digest
  newVk : Digest
  costDrop : Nat
  deriving DecidableEq, Repr

/-- The statement of a claim, for kernels with keys by `vk`. The payee comes from the admitted candidate, independently of the circuits’ semantics. -/
def ClaimedSkewRatchets {old new : Kernel} (vk : Kernel → Digest)
    (cert : ReifiedSkewRatchetCert W fns budgets old new) (c : Claim) : Prop :=
  cert.cand.finder = c.finder ∧ vk old = c.oldVk ∧ vk new = c.newVk ∧ cert.cand.drop = c.costDrop

/-- Compare the entire public goal with the admitted certificate. -/
def checks {old new : Kernel} (vk : Kernel → Digest)
    (cert : ReifiedSkewRatchetCert W fns budgets old new) (c : Claim) : Bool :=
  decide (c = ⟨cert.cand.finder, vk old, vk new, cert.cand.drop⟩)

theorem checks_iff {old new : Kernel} (vk : Kernel → Digest)
    (cert : ReifiedSkewRatchetCert W fns budgets old new) (c : Claim) :
    checks vk cert c = true ↔ ClaimedSkewRatchets vk cert c := by
  cases c
  simp only [checks, decide_eq_true_eq, Claim.mk.injEq, ClaimedSkewRatchets]
  simp only [eq_comm]

/-- What a receiver takes for an improvement to `next` that pays `finder`: a checked certificate whose claim names that finder, the kernel in force
and `next`. -/
def Taken (Checked : Claim → Prop) (vk : Kernel → Digest) (s : Contract) (next : Kernel) (finder : Digest) (drop : Nat) : Prop :=
  Checked ⟨finder, vk s.kernel, vk next, drop⟩

/-- **What a receiver takes is a move of the account that pays the finder, or a key collision involving the current or proposed kernel.** -/
theorem taken_is_leg_or_collision {old new : Kernel} {vk : Kernel → Digest} {next : Kernel} {finder : Digest} {drop : Nat}
    {cert : ReifiedSkewRatchetCert W fns budgets old new}
    (t : Taken (fun c => checks vk cert c = true) vk s next finder drop) :
    (∃ s', Leg W fns budgets reward s (.improve next finder drop) s') ∨
      ∃ a b : Kernel, a ≠ b ∧ vk a = vk b ∧ (a = s.kernel ∨ a = next) := by
  obtain ⟨hf, ho, hn, hd⟩ := (checks_iff vk cert ⟨finder, vk s.kernel, vk next, drop⟩).mp t
  dsimp only at hf ho hn hd
  by_cases e1 : s.kernel = old
  · by_cases e2 : next = new
    · subst old new finder drop
      exact .inl ⟨_, .improve next cert⟩
    · exact .inr ⟨next, new, e2, hn.symm, .inr rfl⟩
  · exact .inr ⟨s.kernel, old, e1, ho.symm, .inl rfl⟩

/-- Two successful checks of one admitted certificate agree on the payee and the entire claim. -/
theorem certificate_names_one_finder {old new : Kernel} {vk : Kernel → Digest}
    {cert : ReifiedSkewRatchetCert W fns budgets old new} {a b : Claim}
    (first : checks vk cert a = true) (second : checks vk cert b = true) :
    a.finder = b.finder ∧ a = b := by
  have same := (of_decide_eq_true first).trans (of_decide_eq_true second).symm
  exact ⟨congrArg Claim.finder same, same⟩

/-- A receiver presented with the same certificate, even at another
account and before the original presentation, rejects every redirection.
Any accepted copy credits exactly the certified finder and drop, and is
an executable improvement unless two different kernels share a key. -/
theorem front_run_refused {old new : Kernel} {vk : Kernel → Digest}
    {cert : ReifiedSkewRatchetCert W fns budgets old new} {c : Claim}
    (checked : checks vk cert c = true) (reward : Nat) :
    (∀ other : Claim, other.finder ≠ c.finder → checks vk cert other = false) ∧
    ∀ (a : Contract) next finder drop,
      Taken (fun claim => checks vk cert claim = true) vk a next finder drop →
      finder = c.finder ∧ drop = c.costDrop ∧
      (∀ sponsor, (Move.improve next finder drop).credit reward sponsor a =
        some (c.finder, prize reward a c.costDrop)) ∧
      ((∃ b, Leg W fns budgets reward a (.improve next c.finder c.costDrop) b) ∨
        ∃ x y : Kernel, x ≠ y ∧ vk x = vk y ∧ (x = a.kernel ∨ x = next)) := by
  constructor
  · intro other ne
    cases h : checks vk cert other with
    | false => rfl
    | true => exact absurd (certificate_names_one_finder h checked).1 ne
  intro a next finder drop taken
  have eq : (Claim.mk finder (vk a.kernel) (vk next) drop) = c :=
    (certificate_names_one_finder taken checked).2
  subst c
  exact ⟨rfl, rfl, fun _ => rfl, taken_is_leg_or_collision taken⟩

#assert_std_axioms front_run_refused

/-- The admitted candidate proves a claim for its named finder. -/
theorem claimed_of_checkSyntax {old new : Kernel} (cand : ReifiedSkewCandidate old new)
    (ok : checkSyntax W fns budgets old new cand.drop = true) (vk : Kernel → Digest) :
    ∃ cert, admitReifiedSkewRatchet? W fns budgets cand = some cert ∧
      ClaimedSkewRatchets vk cert ⟨cand.finder, vk old, vk new, cand.drop⟩ := by
  exact ⟨⟨cand, ok⟩, by simp [admitReifiedSkewRatchet?, ok], rfl, rfl, rfl, rfl⟩

/-! `Kernel.direct` keeps the known words in a hash set, whose places are of a word size that the kernel does not know. `checkL` keeps them in a list. -/

/-- `Ix.check` with the known words in a list. -/
def checkL (x : Circuit.Ix) (fns : Fns) : List Nat → List Def → Option (List Nat)
  | known, [] => some known
  | known, d :: ds => match x.step fns d with
    | some s => if s.wf && s.reads.all known.contains then checkL x fns (s.dsts ++ known) ds else none
    | none => none

private theorem insAll_contains : ∀ (l : List Nat) (m : Std.HashSet Nat) (a : Nat), a ∈ l ∨ m.contains a = true → (insAll m l).contains a = true
  | [], _, _, h => h.resolve_left List.not_mem_nil
  | i :: l, m, a, h => insAll_contains l (m.insert i) a (by
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (by simp)
        · exact .inl h
      · exact .inr (by simp only [Std.HashSet.contains_insert, h, Bool.or_true]))

theorem check_of_checkL (x : Circuit.Ix) (fns : Fns) : ∀ (ds : List Def) (l l' : List Nat) (known : Std.HashSet Nat),
    (∀ a ∈ l, known.contains a = true) → checkL x fns l ds = some l' → ∃ after, x.check fns known ds = some after ∧ ∀ a ∈ l', after.contains a = true
  | [], l, l', known, sub, h => by cases h; exact ⟨known, rfl, sub⟩
  | d :: ds, l, l', known, sub, h => by
    unfold checkL at h
    unfold Circuit.Ix.check
    split at h
    · rename_i s hs
      split at h
      · rename_i ok
        rw [Bool.and_eq_true, List.all_eq_true] at ok
        have reads : (s.wf && s.reads.all known.contains) = true := by
          rw [Bool.and_eq_true, List.all_eq_true]
          exact ⟨ok.1, fun a ha => sub a (by simpa using ok.2 a ha)⟩
        rw [hs]
        simp only [reads, ite_true]
        exact check_of_checkL x fns ds _ l' _ (fun a ha => insAll_contains _ _ _ ((List.mem_append.1 ha).imp_right (sub a))) h
      · cases h
    · cases h

/-- A kernel whose order `checkL` takes is direct. -/
theorem direct_of_checkL {k : Kernel} {l : List Nat} (h : checkL k.circuit.ix fns k.inputs k.order = some l)
    (all : (List.range k.circuit.base.numWords).all l.contains = true) (given : (k.inputs.all fun i => placeIn k.circuit.base.pubIoWords k.given i) = true)
    (bounded : (k.circuit.base.pubIoWords.all fun i => decide (i < k.circuit.base.numWords)) = true) :
    k.direct fns = true := by
  obtain ⟨after, hc, sub⟩ := check_of_checkL k.circuit.ix fns k.order k.inputs l (insAll {} k.inputs) (fun a ha => insAll_contains _ _ _ (.inl ha)) h
  unfold Kernel.direct Circuit.runOkFast
  rw [hc, bounded, Bool.and_true, given, Bool.and_true, List.all_eq_true]
  exact fun a ha => sub a (by simpa using List.all_eq_true.1 all a ha)

theorem gf192Soa_direct : gf192Soa.direct noFns = true :=
  direct_of_checkL (l := [8, 7, 6, 0, 1, 2, 3, 4, 5]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

/-- The old schedule and input tests pass even when an out-of-range public index admits
two different outputs for the same given word. The public-index check rejects this kernel. -/
#tooth tooth_unbounded_output :
    ∃ k : Kernel, k.circuit.runOkFast noFns k.inputs k.order = true ∧
      (k.inputs.all fun i => placeIn k.circuit.base.pubIoWords k.given i) = true ∧
      FnOk k.circuit noFns ∧ k.direct noFns = false ∧
      ∃ p q : List (BitVec 64), p ≠ q ∧ (∀ j, j < k.given → p[j]? = q[j]?) ∧
        k.circuit.Sat p (fun _ => 0#64) ∧ k.circuit.Sat q (fun i => if i = 0 then 0#64 else 1#64) := by
  let k : Kernel := ⟨{ base := { numWords := 1, pubIoWords := [0, 1], andRows := [] } }, 1, [0], []⟩
  have run : k.circuit.runOkFast noFns k.inputs k.order = true := by
    change (List.range 1).all (insAll {} [0]).contains = true
    rw [List.all_eq_true]
    intro i hi
    exact insAll_contains _ _ _ (.inl (show i ∈ [0] from hi))
  refine ⟨k, run, rfl, (by intro _ _ _ h; simp [k] at h), ?_, [0#64, 0#64], [0#64, 1#64],
    by decide, ?_, ?_, ?_⟩
  · unfold Kernel.direct
    rw [run]
    rfl
  · intro j hj
    change j < 1 at hj
    have : j = 0 := by omega
    subst j
    rfl
  · exact sat_rows_of k.circuit rfl rfl rfl rfl (by decide) (by decide) (by decide)
  · exact sat_rows_of k.circuit rfl rfl rfl rfl (by decide) (by decide) (by decide)

/-- The improvement of one layout of the sum in `GF(2^192)` to the other is claimed, for the three rows that it saves. -/
theorem flagship_claimed (vk : Kernel → Digest) (finder : Digest) :
    ∃ cert, admitReifiedSkewRatchet? flagshipWeights noFns flagshipBudgets
      { flagship with finder := finder } = some cert ∧
      ClaimedSkewRatchets vk cert ⟨finder, vk gf192Aos, vk gf192Soa, 3⟩ :=
  claimed_of_checkSyntax { flagship with finder := finder }
    (checkSyntax_iff.2 ⟨by change 0 < 3; decide,
      by change gf192Soa.cost flagshipWeights + 3 ≤ gf192Aos.cost flagshipWeights; decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, gf192Soa_direct⟩) vk

/-- The admitted layout change keeps the principal and credits the finder with the full three-row prize. -/
theorem flagship_taken (vk : Kernel → Digest) (finder : Digest) (principal bounty reward : Nat)
    (funded : reward * 3 ≤ bounty) :
    let s : Contract := ⟨gf192Aos, principal, bounty⟩
    ∃ cert, admitReifiedSkewRatchet? flagshipWeights noFns flagshipBudgets
        { flagship with finder := finder } = some cert ∧
      Taken (fun c => checks vk cert c = true) vk s gf192Soa finder 3 ∧
      Leg flagshipWeights noFns flagshipBudgets reward s (.improve gf192Soa finder 3)
        ⟨gf192Soa, principal, bounty - reward * 3⟩ ∧
      ∀ sponsor, (Move.improve gf192Soa finder 3).credit reward sponsor s = some (finder, reward * 3) := by
  intro s
  obtain ⟨cert, admitted, claim⟩ := flagship_claimed vk finder
  refine ⟨cert, admitted, (checks_iff _ _ _).mpr claim, ?_, fun sponsor => ?_⟩
  · have step := Leg.improve (s := s) (reward := reward) gf192Soa cert
    have hf : cert.cand.finder = finder := claim.1
    have hd : cert.cand.drop = 3 := claim.2.2.2
    rw [hf, hd] at step
    simpa only [s, prize, Nat.min_eq_right funded] using step
  · simp only [Move.credit, s, prize, Nat.min_eq_right funded]

/-- The checked proof pays three units. Copying it with a different payee fails even
if the account, kernel keys and requested drop remain identical. -/
#tooth taken_for_its_finder_only : ∀ (vk : Kernel → Digest) (finder thief : Digest), thief ≠ finder →
    let s : Contract := ⟨gf192Aos, 5, 3⟩
    ∃ cert, admitReifiedSkewRatchet? flagshipWeights noFns flagshipBudgets
        { flagship with finder := finder } = some cert ∧
      Taken (fun c => checks vk cert c = true) vk s gf192Soa finder 3 ∧
      (¬ Taken (fun c => checks vk cert c = true) vk s gf192Soa thief 3) ∧
      Leg flagshipWeights noFns flagshipBudgets 1 s (.improve gf192Soa finder 3) ⟨gf192Soa, 5, 0⟩ ∧
      ∀ sponsor, (Move.improve gf192Soa finder 3).credit 1 sponsor s = some (finder, 3) := by
  intro vk finder thief ne s
  obtain ⟨cert, admitted, accepted, step, credit⟩ := flagship_taken vk finder 5 3 1 (by decide)
  refine ⟨cert, admitted, accepted, ?_, step, credit⟩
  intro copied
  unfold Taken at copied accepted
  exact ne (certificate_names_one_finder copied accepted).1

/-- A real refund leaves the three-unit prize intact. Returning six units instead of
two would cut the prize to two, so the reserve guard must reject it. -/
#tooth tooth_refund_reserve : ∀ (finder : Digest),
    let s : Contract := ⟨gf192Aos, 5, 8⟩
    let m := Move.improve gf192Soa finder 3
    Leg flagshipWeights noFns flagshipBudgets 1 s (.refund 2) { s with bounty := 6 } ∧
    Run flagshipWeights noFns flagshipBudgets 1 { s with bounty := 6 } [m] 3 ⟨gf192Soa, 5, 3⟩ ∧
    Run flagshipWeights noFns flagshipBudgets 1 s [m] 3 ⟨gf192Soa, 5, 5⟩ ∧
    m.won 1 { s with bounty := 2 } = 2 ∧
    (∀ t, ¬ Leg flagshipWeights noFns flagshipBudgets 1 s (.refund 6) t) := by
  intro finder s m
  have cost : s.kernel.cost flagshipWeights = 6 := by change gf192Aos.cost flagshipWeights = 6; decide +kernel
  have spare : 1 * s.kernel.cost flagshipWeights + 2 ≤ s.bounty := by rw [cost]; change 1 * 6 + 2 ≤ 8; decide
  obtain ⟨_, _, _, step, _⟩ := flagship_taken (fun k => BitVec.ofNat 400 (k.cost flagshipWeights)) finder 5 6 1 (by decide)
  have suffix : Run flagshipWeights noFns flagshipBudgets 1 { s with bounty := 6 } [m] 3 ⟨gf192Soa, 5, 3⟩ :=
    Run.cons step (.nil _)
  refine ⟨.refund 2 spare, suffix, (refund_leaves_prizes spare suffix).1, rfl, ?_⟩
  intro t over
  cases over with
  | refund _ bad =>
    rw [cost] at bad
    change 1 * 6 + 6 ≤ 8 at bad
    omega

#assert_std_axioms tooth_refund_reserve placeIn_spec at_of_getElem? locked_threeFive locked_fiveThree shlShr_takes aos_iff soa_iff pub_low
  prize_le_bounty nominal_bound Run.kernel_bounds tooth_unbounded_output restore_leg restore_run drop_leg drop_run refund_takes_nothing_from_finders checks_iff insAll_contains check_of_checkL direct_of_checkL gf192Soa_direct
#assert_std_axioms owner_runs outputs_determined checkSyntax_iff admitReifiedSkewRatchet?_isSome_iff ReifiedSkewRatchetCert.ratchets ransom_free_exit
  not_admitted_of_not_direct sat_rows sat_rows_of lockedPay_never_direct lockedPay_refused wrapping_shift_refuted gf192_same books
  principal_conservation_under_any_ratchet_sequence prizes_bounded refund_leaves_prizes drop_le_cost same_statement keeps_direct owner_exit_after
  no_locked taken_is_leg_or_collision certificate_names_one_finder claimed_of_checkSyntax flagship_claimed flagship_taken taken_for_its_finder_only

end PanZk.ZkLean.SkewRatchetBounty
