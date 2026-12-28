-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformShippedInstances

/-!
# Coprocessor claims from honest clear runs

A wallet builder asks for two equations about an arbitrary pair of witnesses
and an arbitrary mask bank. Here they follow from correctness of each clear
coprocessor run separately and the shapes of the verifier's linear forms.
The forms can be read once by replaying the verifier with zero messages.
Only their constants depend on the hidden messages.

Programs carry claims already expanded into weights on the committed table.
Connecting a particular Rust program to its clear trace and those weights
is a separate task. Nothing here assumes that the circuit has two witnesses.
-/

namespace Dsig.Crypto.UniformShippedClaims
set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing Dsig.BinField
open Dsig.Crypto.HiddenRun
open Dsig.Crypto.UniformShippedInstances
open Dsig.Crypto.UniformShippedBridge (BatchInputs Table)
open Dsig.Crypto.UniformZkWholeProofHvzk (PublicStatement)
open Dsig.Crypto.UniformZkWholeProofHvzk.Batch (stateAt tableBits tableBits_add weight)
open Dsig.Spine (lsbBits bitsNat bitsNat_lsbBits rlc)
open Dsig.Spine.ClaimBatch (Weight termsVal batchSum batchSum_eq_sumTo batchSum_eq_rlc)
open Dsig.Spine.BinPcsVerify (E)
open Dsig.Spine.UniformZkByteCodec (ReservedPlacement SparseQuery)
open Dsig.Spine.UniformZkByteVerify (UniformPlanConfig bankDot)

abbrev Terms := List (E × Weight E)
abbrev Output := Out E Terms
abbrev Bank := Nat → E
abbrev Programs := Nat → VProg E Terms
abbrev Messages (W : Type) := W → Nat → Nat → List E → E

/-- The public part of each query and claim, in verifier order. -/
def forms (o : Output) :=
  (o.queries.map Lin.terms, o.claims.map fun c => (c.1, c.2.terms))

private theorem subst_terms (x : Lin E) (a b : List (Lin E))
    (h : a.map Lin.terms = b.map Lin.terms) :
    (x.subst (wire (Lin.const zero) a)).terms =
    (x.subst (wire (Lin.const zero) b)).terms := by
  have hw (i : Nat) : (wire (Lin.const zero) a i).terms = (wire (Lin.const zero) b i).terms := by
    have he := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_map] at he
    unfold wire
    simp only [List.getD_eq_getElem?_getD]
    cases ha : a[i]? <;> cases hb : b[i]? <;> simp [ha, hb] at he ⊢ <;> exact he
  unfold Lin.subst
  induction x.terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldr_cons, Lin.plus, Lin.smul, hw] at ih ⊢
    rw [ih]

private theorem hidden_forms (b : Block) (s t : Nat → List E → E) (x y : Bank)
    (p : VProg E Terms) (i j : Nat) (dr : List E) (a a' : List (Lin E)) (us : List E)
    (h : a.map Lin.terms = a'.map Lin.terms) :
    forms (hidden b s x p i j dr a us) = forms (hidden b t y p i j dr a' us) := by
  induction p generalizing i j dr a a' us with
  | done => rfl
  | recv k ih =>
    simp only [hidden]
    apply ih
    simp [h, Lin.padded]
  | coin k ih =>
    simp only [hidden]
    apply ih
    exact h
  | mul u v k ih =>
    simp only [hidden, forms]
    exact ih _ _ _ _ _ _ (by simp [h, Lin.padded])
  | check q k ih =>
    have hh := ih i j dr a a' us h
    simp only [hidden, forms, List.map_cons, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [subst_terms q a a' h, hh.1], hh.2⟩
  | claim ts q k ih =>
    have hh := ih i j dr a a' us h
    simp only [hidden, forms, List.map_cons, Prod.mk.injEq] at hh ⊢
    exact ⟨hh.1, by rw [subst_terms q a a' h, hh.2]⟩

theorem verifier_forms (b : Block) (p : VProg E Terms) (us : List E) (v v' : View E) :
    forms (verifierOut b p us v) = forms (verifierOut b p us v') :=
  hidden_forms b _ _ _ _ p 0 0 [] [] [] us rfl

/-- The verifier runs once per block with the block's fixed public coins. -/
def outputs (blocks : List Block) (prog : Programs) (us : Nat → List E)
    (v : Block → Nat → View E) : List Output :=
  blocks.zipIdx.map fun (b, i) => verifierOut b (prog i) (us i) (v b i)

def replay (blocks : List Block) (prog : Programs) (us : Nat → List E) :=
  outputs blocks prog us (fun _ _ => ⟨[], [], [], []⟩)

theorem replay_forms (blocks : List Block) (prog : Programs) (us : Nat → List E)
    (v : Block → Nat → View E) :
    (outputs blocks prog us v).map forms = (replay blocks prog us).map forms := by
  unfold replay outputs
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro bi _
  exact verifier_forms _ _ _ _ _

/-- Evaluate a list of hidden values as coefficients in increasing order.
The constant and every bank term use the same batch challenge. -/
def combined (g : E) : List (Terms × Lin E) → Lin E
  | [] => Lin.const zero
  | c :: cs => c.2.plus ((combined g cs).smul g)

private theorem eval_combined (bank : Bank) (g : E) (cs : List (Terms × Lin E)) :
    (combined g cs).eval bank = rlc g (cs.map fun c => c.2.eval bank) := by
  induction cs with
  | nil => exact Lin.eval_const _ _
  | cons c cs ih =>
    rw [combined, Lin.eval_plus, Lin.eval_smul, ih]
    rfl

private theorem eval_terms (bank : Bank) (ts : List (Nat × E)) :
    evalTerms bank ts = bankDot bank ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [evalTerms, bankDot, ih]

private theorem diff_eval (a b : Bank) (x : Lin E) :
    bankDot (fun i => add (a i) (b i)) x.terms = add (x.eval a) (x.eval b) := by
  have h (ts : List (Nat × E)) :
      bankDot (fun i => add (a i) (b i)) ts = add (bankDot a ts) (bankDot b ts) := by
    induction ts with
    | nil => exact (add_zero _).symm
    | cons t ts ih =>
      simp only [bankDot, ih, left_distrib]
      rw [add_add_add_comm]
  rw [h, Lin.eval, Lin.eval, eval_terms, eval_terms, add_add_add_comm, bin320.add_self, zero_add]

/-- The table used by the clear verifier, in the bit order used by claim batching. -/
def bits (B : BatchInputs) (d : Table) (bs : List Bool) := tableBits B.plan d (bitsNat bs)

def claimOk (B : BatchInputs) (d : Table) (ts : Terms) (v : E) : Bool :=
  decide (termsVal (bits B d) ts = v)

theorem initial_sum (B : BatchInputs) (d : Table)
    (hlen : ∀ c ∈ B.claims, ∀ t ∈ c.1, t.2.length = B.plan.bitVars) :
    stateAt B d 0 = rlc B.gamma (B.claims.map fun c => termsVal (bits B d) c.1) := by
  rw [← batchSum_eq_rlc B.plan.bitVars _ _ _ hlen, batchSum_eq_sumTo]
  unfold stateAt
  rw [List.take_zero, Dsig.Spine.HonestRounds.honestSum_nil]
  apply Twist.sumTo_congr
  intro i hi
  unfold bits
  rw [bitsNat_lsbBits _ _ hi]
  rfl

private theorem initial_add (B : BatchInputs) (d e : Table) :
    stateAt B (OpeningMask.add d e) 0 = add (stateAt B d 0) (stateAt B e 0) := by
  unfold stateAt
  simp only [List.take_zero, Dsig.Spine.HonestRounds.honestSum_nil, tableBits_add,
    left_distrib, Twist.sumTo_add]

/-- Accepted verifier outputs supply the claim and query equations for one witness and bank.
The zero-message replay is used only to compare coefficients. -/
theorem replay_equations (B : BatchInputs) (d : Table) (bank : Bank) (os : List Output)
    (hlen : ∀ c ∈ B.claims, ∀ t ∈ c.1, t.2.length = B.plan.bitVars)
    (hclaims : (os.flatMap Out.claims).map Prod.fst = B.claims.map Prod.fst)
    (h : ∀ o ∈ os, holds (claimOk B d) bank o = true) :
    (combined B.gamma (os.flatMap Out.claims)).eval bank = stateAt B d 0 ∧
    ∀ q ∈ os.flatMap Out.queries, q.eval bank = zero := by
  simp only [holds, Bool.and_eq_true, List.all_eq_true, claimOk, decide_eq_true_eq] at h
  constructor
  · rw [eval_combined, initial_sum B d hlen]
    apply congrArg (rlc B.gamma)
    have he := congrArg (List.map (termsVal (bits B d))) hclaims
    simp only [List.map_map, Function.comp_def] at he
    refine Eq.trans ?_ he
    apply List.map_congr_left
    intro c hc
    obtain ⟨o, ho, hm⟩ := List.mem_flatMap.mp hc
    exact ((h o ho).2 c hm).symm
  · intro q hq
    obtain ⟨o, ho, hm⟩ := List.mem_flatMap.mp hq
    exact (h o ho).1 q hm

private theorem flatten_forms (xs ys : List Output) (h : xs.map forms = ys.map forms) :
    (xs.flatMap Out.queries).map Lin.terms = (ys.flatMap Out.queries).map Lin.terms ∧
    (xs.flatMap Out.claims).map (fun c => (c.1, c.2.terms)) =
      (ys.flatMap Out.claims).map (fun c => (c.1, c.2.terms)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hf, hr⟩ := List.cons.inj h
      obtain ⟨hq, hc⟩ := Prod.mk.inj hf
      obtain ⟨ha, hb⟩ := ih ys hr
      simp only [List.flatMap_cons, List.map_append, hq, hc, ha, hb, and_self]

private theorem combined_forms (g : E) (xs ys : List (Terms × Lin E))
    (h : xs.map (fun c => (c.1, c.2.terms)) = ys.map (fun c => (c.1, c.2.terms))) :
    xs.map Prod.fst = ys.map Prod.fst ∧ (combined g xs).terms = (combined g ys).terms := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hf, hr⟩ := List.cons.inj h
      obtain ⟨hp, ht⟩ := Prod.mk.inj hf
      obtain ⟨ha, hb⟩ := ih ys hr
      simp only [combined, List.map_cons, Lin.plus, Lin.smul, hp, ht, ha, hb, and_self]

/-- Read the visible coprocessor messages using only the transparent traces. -/
def clearOf {W : Type} (prog : Programs) (us : Nat → List E) (msg : Messages W)
    (w : W) (i : Nat) : Clear E :=
  Clear.of (trace (msg w i) (prog i) 0 [] [] (us i))

def observed {W : Type} (blocks : List Block) (prog : Programs) (us : Nat → List E)
    (prod : Nat → E) (msg : Messages W) (w : W) (bank : Bank) : List Output :=
  outputs blocks prog us (fun b i => view b (prod i) (clearOf prog us msg w i) bank)

theorem observed_holds {W : Type} (blocks : List Block) (prog : Programs) (us : Nat → List E)
    (prod : Nat → E) (msg : Messages W) (w : W) (bank : Bank) (B : BatchInputs) (d : Table)
    (hshape : ∀ bi ∈ blocks.zipIdx, Shaped (prog bi.2) bi.1.sends bi.1.products)
    (hok : ∀ bi ∈ blocks.zipIdx,
      clear (claimOk B d) (msg w bi.2) (prog bi.2) 0 [] [] (us bi.2) = true) :
    ∀ o ∈ observed blocks prog us prod msg w bank, holds (claimOk B d) bank o = true := by
  intro o ho
  obtain ⟨⟨b, i⟩, hm, rfl⟩ := List.mem_map.mp ho
  exact (honest_holds (bin320.add_self one) (claimOk B d) b bank (prod i) (prog i)
    (hshape (b, i) hm) (msg w i) (us i)).1.trans (hok (b, i) hm)

theorem observed_rebank {W : Type} (blocks : List Block) (prog : Programs) (us : Nat → List E)
    (prod : Nat → E) (msg : Messages W) (w w' : W) (bank : Bank)
    (slots : Nat) (hblocks : BlocksConsecutiveInside slots blocks = true) :
    let rs := copRunsOf blocks prod (clearOf prog us msg) w w'
    observed blocks prog us prod msg w bank =
      observed blocks prog us prod msg w' (rebankAll rs bank) := by
  intro rs
  unfold observed outputs
  apply List.map_congr_left
  rintro ⟨b, i⟩ hi
  let r : Run E := ⟨b, prod i, clearOf prog us msg w i, clearOf prog us msg w' i⟩
  have hr : r ∈ rs := List.mem_map.mpr ⟨(b, i), hi, rfl⟩
  have hap := copRunsOf_apart hblocks prod (clearOf prog us msg) w w'
  apply congrArg (verifierOut b (prog i) (us i))
  exact (view_rebank b (prod i) r.w r.w' bank (bin320.add_self one)).trans
    (view_congr b (prod i) r.w' _ _ (fun s h₁ h₂ => (rebankAll_in rs hap bank r hr s h₁ h₂).symm))

private def Fits (slots : Nat) (x : Lin E) := ∀ t ∈ x.terms, t.1 < slots

private theorem fits_plus {slots : Nat} {x y : Lin E} (hx : Fits slots x) (hy : Fits slots y) :
    Fits slots (x.plus y) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hx t) (hy t)

private theorem fits_scale {slots : Nat} {x : Lin E} (g : E) (hx : Fits slots x) :
    Fits slots (x.smul g) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hx s hs

private theorem fits_subst {slots : Nat} (x : Lin E) (env : List (Lin E))
    (he : ∀ y ∈ env, Fits slots y) :
    Fits slots (x.subst (wire (Lin.const zero) env)) := by
  have hw (i : Nat) : Fits slots (wire (Lin.const zero) env i) := by
    unfold wire
    rw [List.getD_eq_getElem?_getD]
    cases h : env[i]? with
    | none => exact fun t ht => nomatch ht
    | some y => exact he y (List.mem_of_getElem? h)
  unfold Lin.subst
  induction x.terms with
  | nil => exact fun t ht => nomatch ht
  | cons t _ ih => exact fits_plus (fits_scale t.2 (hw t.1)) ih

private def OutputFits (slots : Nat) (o : Output) :=
  (∀ q ∈ o.queries, Fits slots q) ∧ (∀ c ∈ o.claims, Fits slots c.2)

private theorem fits_push {slots i : Nat} (v : E) (env : List (Lin E))
    (he : ∀ y ∈ env, Fits slots y) (hi : i < slots) :
    ∀ y ∈ env ++ [Lin.padded v i], Fits slots y := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact he y h
  · obtain rfl := List.mem_singleton.mp h
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact hi

private theorem fits_hidden (b : Block) (sent : Nat → List E → E) (w : Bank)
    (slots : Nat) (hb : b.base + b.slots ≤ slots)
    (p : VProg E Terms) (i j s n : Nat) (dr : List E) (env : List (Lin E)) (us : List E)
    (hs : i + s = b.sends) (hn : j + n = b.products)
    (hp : Shaped p s n) (he : ∀ y ∈ env, Fits slots y) :
    OutputFits slots (hidden b sent w p i j dr env us) := by
  unfold Block.slots at hb
  induction p generalizing i j s n dr env us with
  | done => simp [hidden, OutputFits]
  | recv k ih =>
    obtain ⟨s', rfl, hk⟩ := hp
    rw [hidden]
    exact ih _ _ s' n _ _ _ (by omega) hn hk (fits_push _ _ he (by unfold Block.msg; omega))
  | coin k ih =>
    rw [hidden]
    apply ih _ _ _ s n _ _ _ hs hn _ he
    exact hp _
  | mul a c k ih =>
    obtain ⟨n', rfl, hk⟩ := hp
    rw [hidden]
    exact ih i (j + 1) s n' dr (env ++ [Lin.padded (w j) (b.prod j)]) us hs (by omega)
      hk (fits_push _ _ he (by unfold Block.prod; omega))
  | check x k ih =>
    have h := ih i j s n dr env us hs hn hp he
    rw [hidden]
    refine ⟨fun q hq => ?_, h.2⟩
    rcases List.mem_cons.mp hq with rfl | hm
    · exact fits_subst _ _ he
    · exact h.1 q hm
  | claim t x k ih =>
    have h := ih i j s n dr env us hs hn hp he
    rw [hidden]
    refine ⟨h.1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hm
    · exact fits_subst _ _ he
    · exact h.2 c hm

/-- Substitution only selects existing wires. A well-shaped sequence of runs
cannot emit a query or claim coefficient outside the allocated bank. -/
theorem replay_bounds (blocks : List Block) (prog : Programs) (us : Nat → List E)
    (slots : Nat) (g : E) (hblocks : BlocksConsecutiveInside slots blocks = true)
    (hshape : ∀ bi ∈ blocks.zipIdx, Shaped (prog bi.2) bi.1.sends bi.1.products) :
    let os := replay blocks prog us
    (∀ t ∈ (combined g (os.flatMap Out.claims)).terms, t.1 < slots) ∧
    ∀ ts ∈ (os.flatMap Out.queries).map Lin.terms, ∀ t ∈ ts, t.1 < slots := by
  intro os
  have h : ∀ o ∈ os, OutputFits slots o := by
    intro o ho
    obtain ⟨⟨b, i⟩, hm, rfl⟩ := List.mem_map.mp ho
    have hi := copRunsOf_inside hblocks (fun _ => (zero : E)) (fun (_ : Unit) _ => Clear.zero) () ()
    have hb : b.base + b.slots ≤ slots :=
      hi ⟨b, zero, Clear.zero, Clear.zero⟩ (List.mem_map.mpr ⟨(b, i), hm, rfl⟩)
    unfold verifierOut
    apply fits_hidden _ _ _ _ hb _ _ _ b.sends b.products _ _ _ (Nat.zero_add _) (Nat.zero_add _)
      (hshape (b, i) hm)
    simp
  constructor
  · have combine : ∀ cs : List (Terms × Lin E), (∀ c ∈ cs, Fits slots c.2) → Fits slots (combined g cs) := by
      intro cs
      induction cs with
      | nil => exact fun _ _ ht => nomatch ht
      | cons c cs ih =>
        intro hc
        exact fits_plus (hc c List.mem_cons_self)
          (fits_scale g (ih fun a ha => hc a (List.mem_cons_of_mem _ ha)))
    apply combine
    intro c hc
    obtain ⟨o, ho, hm⟩ := List.mem_flatMap.mp hc
    exact (h o ho).2 c hm
  · intro ts ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    obtain ⟨o, ho, hm⟩ := List.mem_flatMap.mp hq
    exact (h o ho).1 q hm

/-- The wallet's two-witness premise, obtained without a pairwise hypothesis.
For each valid witness the clear verifier checks ordinary linear claims on
its own placed data. All coefficient comparisons and slot bounds concern
only the public program, coins and zero-message replay. -/
theorem claimsMatchData_of_clear {Shape PubIo W : Type}
    (u : UniformPlanConfig) (rp : ReservedPlacement) (B : BatchInputs)
    (slots : Nat) (blocks : List Block) (cop : List (Nat × E)) (qs : List SparseQuery)
    (valid : PublicStatement Shape PubIo → W → Prop)
    (words : W → Nat → GF2_64) (prod : Nat → E)
    (prog : Programs) (us : Nat → List E) (msg : Messages W)
    (hblocks : BlocksConsecutiveInside slots blocks = true)
    (hshape : ∀ bi ∈ blocks.zipIdx, Shaped (prog bi.2) bi.1.sends bi.1.products)
    (hlen : ∀ c ∈ B.claims, ∀ t ∈ c.1, t.2.length = B.plan.bitVars)
    (hclaims : ((replay blocks prog us).flatMap Out.claims).map Prod.fst = B.claims.map Prod.fst)
    (hterms : (combined B.gamma ((replay blocks prog us).flatMap Out.claims)).terms = cop)
    (hqueries : ∀ q ∈ qs, q.terms ∈ ((replay blocks prog us).flatMap Out.queries).map Lin.terms)
    (hclear : ∀ stmt w, valid stmt w → ∀ bi ∈ blocks.zipIdx,
      clear (claimOk B (placeWitnessData u.rowBits rp.pieces (words w)))
        (msg w bi.2) (prog bi.2) 0 [] [] (us bi.2) = true) :
    RustCoprocessorClaimsMatchData u rp B slots blocks cop qs valid words prod (clearOf prog us msg) := by
  have hbounds := replay_bounds blocks prog us slots B.gamma hblocks hshape
  refine ⟨by rw [← hterms]; exact hbounds.1, fun q hq => hbounds.2 _ (hqueries q hq), ?_⟩
  intro stmt w w' bank hw hw' bank' delta
  let os := observed blocks prog us prod msg w bank
  let data := fun v => placeWitnessData u.rowBits rp.pieces (words v)
  have he : os = observed blocks prog us prod msg w' bank' :=
    observed_rebank blocks prog us prod msg w w' bank slots hblocks
  have hf : os.map forms = (replay blocks prog us).map forms := replay_forms _ _ _ _
  obtain ⟨hq, hc⟩ := flatten_forms _ _ hf
  obtain ⟨hlabels, hcoeff⟩ := combined_forms B.gamma _ _ hc
  obtain ⟨ha, ha'⟩ := replay_equations B (data w) bank os hlen (hlabels.trans hclaims)
    (observed_holds blocks prog us prod msg w bank B _ hshape (hclear stmt w hw))
  have hh : ∀ o ∈ os, holds (claimOk B (data w')) bank' o = true := by
    rw [he]
    exact observed_holds blocks prog us prod msg w' bank' B _ hshape (hclear stmt w' hw')
  obtain ⟨hb, hb'⟩ := replay_equations B (data w') bank' os hlen (hlabels.trans hclaims) hh
  constructor
  · change bankDot (fun s => add (bank s) (bank' s)) cop =
      stateAt B (OpeningMask.add (data w) (data w')) 0
    rw [← hterms, ← hcoeff, diff_eval, ha, hb, initial_add]
  · intro q hq'
    have hm := hqueries q hq'
    rw [← hq] at hm
    obtain ⟨x, hx, xt⟩ := List.mem_map.mp hm
    change bankDot (fun s => add (bank s) (bank' s)) q.terms = zero
    rw [← xt, diff_eval, ha' x hx, hb' x hx, add_zero]


/-- Every product weight constructed from a legal piece has one pair per bit
of the committed table. This also accounts for short input points, which
the verifier pads before appending the high selector. -/
theorem placed_lengths {u : UniformPlanConfig} {rp : ReservedPlacement} {rows slots : Nat}
    (hok : BankPlacementOk u rp rows slots = true) (pts : List (List E × E)) :
    ∀ c ∈ pieceLinClaims rp pts, ∀ t ∈ c.1, t.2.length = u.row.bitVars := by
  unfold BankPlacementOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcom, hsplit⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hp⟩ := hok
  intro c hc t ht
  obtain ⟨⟨z, _⟩, _, rfl⟩ := List.mem_map.mp hc
  obtain ⟨p, hm, rfl⟩ := List.mem_map.mp ht
  have hf := List.all_eq_true.mp hp p hm
  simp only [decide_eq_true_eq] at hf
  have hfree := hf.1
  simp only [pieceWeight, Dsig.Spine.ClaimBatch.eqPairs, selectorPairs, List.length_map,
    List.length_range, List.length_append, List.length_replicate, List.length_take, List.length_drop]
  omega

/-- Public coefficients of the hidden claim batch, in the same order as its
clear evaluations. Constants of the dummy replay are discarded. -/
def replayTerms (blocks : List Block) (prog : Programs) (us : Nat → List E) (gamma : E) :=
  (combined gamma ((replay blocks prog us).flatMap Out.claims)).terms

/-- Instantiate the wallet builders' claim hypothesis directly from the
placed claims. Here the ordered list of sparse forms must agree in full,
including repeated queries. Only the clear-run obligation mentions witnesses. -/
theorem claimsMatchData_for_placement {Shape PubIo W : Type}
    (u : UniformPlanConfig) (rp : ReservedPlacement) (rows slots : Nat) (blocks : List Block)
    (pub : ShippedPublicCoins u.row.bitVars u.f0) (qs : List SparseQuery)
    (valid : PublicStatement Shape PubIo → W → Prop)
    (words : W → Nat → GF2_64) (prod : Nat → E)
    (prog : Programs) (us : Nat → List E) (msg : Messages W)
    (hok : BankPlacementOk u rp rows slots = true)
    (hblocks : BlocksConsecutiveInside slots blocks = true)
    (hshape : ∀ bi ∈ blocks.zipIdx, Shaped (prog bi.2) bi.1.sends bi.1.products)
    (hclaims : ((replay blocks prog us).flatMap Out.claims).map Prod.fst =
      (pieceLinClaims rp pub.claimPts).map Prod.fst)
    (hqueries : qs.map SparseQuery.terms = ((replay blocks prog us).flatMap Out.queries).map Lin.terms)
    (hclear : ∀ stmt w, valid stmt w → ∀ bi ∈ blocks.zipIdx,
      clear (claimOk ⟨u.row, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
        (placeWitnessData u.rowBits rp.pieces (words w)))
        (msg w bi.2) (prog bi.2) 0 [] [] (us bi.2) = true) :
    RustCoprocessorClaimsMatchData u rp ⟨u.row, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      slots blocks (replayTerms blocks prog us pub.gammaB) qs valid words prod (clearOf prog us msg) := by
  apply claimsMatchData_of_clear _ _ _ _ _ _ _ _ _ _ _ _ _ hblocks hshape
    (placed_lengths hok pub.claimPts) hclaims rfl _ hclear
  intro q hq
  rw [← hqueries]
  exact List.mem_map.mpr ⟨q, hq, rfl⟩

/-! ## A changing claim with a nonempty query

This small verifier receives the same data bit twice, checks their sum,
and claims the first copy. It uses the spend row with a single data word
in row one, after the pads. Both messages and the initial claim change
between the witnesses. This is an interface example, not the spend circuit.
-/
section Example

private def selectBit (bs : List Bool) : Weight E :=
  bs.map fun b => if b then (zero, one) else (one, zero)

private theorem selectBit_eval (bs : List Bool) (m : List Bool → E) :
    Dsig.Spine.ClaimBatch.wval (selectBit bs) m = m bs := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [selectBit, List.map_cons, Bool.false_eq_true, ↓reduceIte,
      Dsig.Spine.ClaimBatch.wval, one_mul, zero_mul, zero_add, add_zero] <;> apply ih

private def rp : ReservedPlacement := ⟨6, 6, 21, [⟨0, 0, 640⟩], [(128, 220)], 220⟩
private def ts : Terms := [(one, selectBit (lsbBits 21 (640 * 64)))]
private def B : BatchInputs := ⟨pool5SpendPlan.row, [(ts, zero)], one, Vector.replicate 21 zero⟩
private def words (w : Bool) (_ : Nat) : GF2_64 := if w then 1 else 0
private def data (w : Bool) := placeWitnessData pool5SpendPlan.rowBits rp.pieces (words w)
private def message (w : Bool) : E := if w then one else zero

private theorem true_bit (w : Bool) : termsVal (bits B (data w)) ts = message w := by
  unfold ts
  rw [termsVal, termsVal, one_mul, add_zero, selectBit_eval]
  unfold bits
  rw [bitsNat_lsbBits 21 (640 * 64) (by decide)]
  cases w <;> rfl

private def prog : Programs := fun _ => .recv (.recv
  (.check ((Lin.at' 0).plus (Lin.at' 1)) (.claim ts (Lin.at' 0) .done)))

private def msgs : Messages Bool := fun w _ _ _ => message w

private theorem accepts_bit (w : Bool) :
    clear (claimOk B (data w)) (msgs w 0) (prog 0) 0 [] [] [] = true := by
  simp only [clear, prog, msgs, Lin.eval_plus, Lin.eval_at, wire, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.nil_append,
    List.cons_append, bin320.add_self, claimOk, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨trivial, true_bit w, trivial⟩

example : BankPlacementOk pool5SpendPlan rp 1 2 = true := by decide

example : stateAt B (data false) 0 ≠ stateAt B (data true) 0 := by
  have hlen : ∀ c ∈ B.claims, ∀ t ∈ c.1, t.2.length = B.plan.bitVars := by
    simp [B, ts, selectBit, Dsig.Spine.lsbBits_length, pool5SpendPlan, UniformShippedBridge.row_pool5_spend_everyday80]
  rw [initial_sum _ _ hlen, initial_sum _ _ hlen]
  change rlc B.gamma [termsVal (bits B (data false)) ts] ≠ rlc B.gamma [termsVal (bits B (data true)) ts]
  rw [true_bit, true_bit]
  simp only [rlc, UniPoly.evalCoeffs, mul_zero, add_zero]
  exact LawfulIntegralDomain.zero_ne_one

example :
    RustCoprocessorClaimsMatchData pool5SpendPlan rp B 2 [⟨0, 2, 0⟩] [(0, one)]
      [⟨[(0, one), (1, one)], zero⟩] (fun (_ : PublicStatement Unit Unit) _ => True)
      words (fun _ => one) (clearOf prog (fun _ => []) msgs) := by
  apply claimsMatchData_of_clear
  · decide
  · intro bi h
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at h
    subst bi
    exact ⟨1, rfl, 0, rfl, rfl, rfl⟩
  · simp [B, ts, selectBit, Dsig.Spine.lsbBits_length, pool5SpendPlan, UniformShippedBridge.row_pool5_spend_everyday80]
  · rfl
  · simp [replay, outputs, prog, verifierOut, hidden, Lin.at', Lin.subst, Lin.padded, Lin.plus,
      Block.msg, Lin.const, Lin.smul, combined, wire, List.getD_eq_getElem?_getD, one_mul]
  · simp [replay, outputs, prog, verifierOut, hidden, Lin.at', Lin.subst, Lin.padded, Lin.plus,
      Block.msg, Lin.const, Lin.smul, wire, List.getD_eq_getElem?_getD, one_mul]
  · intro _ w _ bi h
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at h
    subst bi
    exact accepts_bit w

end Example

end Dsig.Crypto.UniformShippedClaims

#assert_std_axioms
  Dsig.Crypto.UniformShippedClaims.verifier_forms
  Dsig.Crypto.UniformShippedClaims.replay_forms
  Dsig.Crypto.UniformShippedClaims.initial_sum
  Dsig.Crypto.UniformShippedClaims.replay_equations
  Dsig.Crypto.UniformShippedClaims.replay_bounds
  Dsig.Crypto.UniformShippedClaims.observed_holds
  Dsig.Crypto.UniformShippedClaims.observed_rebank
  Dsig.Crypto.UniformShippedClaims.claimsMatchData_of_clear
  Dsig.Crypto.UniformShippedClaims.placed_lengths
  Dsig.Crypto.UniformShippedClaims.claimsMatchData_for_placement
