import PanZk.Zkvm.TransparentClosing
import PanZk.Zkvm.TransparentVmSumcheck
import Dsig.Spine.ClaimBatch

/-! # What the closing step of a transparent child checks

`TransparentClosing.closing C` is the claim batch after the last run
(`dsig_slab::claim_batch::verify_claim_batch_bound_in`). This file states
its checks over the streams' values:

* `closing_spec`: run from a position with `a` absorbed words and `b`
  drawn-from calls, the program checks
  - the count word: `S 0 a` is the number of claims `K`;
  - each absorbed claim value `v_k` (the field value at absorbed word
    `a + 1 + 5 k`) is the value claim `k`'s run exported;
  - each coordinate of claim `k`'s exported point that the shape says is a
    constant is that constant (`ConstOk`);
  - with `γ` the field value at drawn word `17 b` and `ρ` the challenges of
    the degree-two rounds, the rounds' reduced claim from `Σ_k γ^k v_k`
    (`quadClaim`, which is `Sumcheck.verifyQuad`'s by `quadRounds_model`) is
    `e · Σ_k γ^k t_k`, `e` the field value absorbed after the rounds and
    `t_k` the tiling weight of claim `k` at `ρ`;
  - the exports stream from the step's exports position holds `ρ` and `e`.

  The tiling weight `W z ρ` enters through `TilingSpec` (what
  `pieceSelectors` and `tilingWeight` compute);
  `TransparentClosingTiling.closingTiling` gives it for the layout the
  parameters spell, and `TransparentClosingBatch.closing_accepts_iff` states
  the step with that weight. -/

namespace PanZk.Zkvm.TransparentClosingSpec

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentVmSumcheck PanZk.Zkvm.TransparentClosing
open Dsig.BinField Dsig.Spine

set_option autoImplicit false

variable {S : Streams}

/-! ## Constants and coordinates -/

/-- The constant zero or one. -/
def bitc (b : Bool) : BinExt320 := if b then 1 else 0

/-- What a `Co` stands for: its constant, or the value its register holds. -/
def CoHolds (S : Streams) (s : St) : Co → BinExt320 → Prop
  | .bit b, x => x = bitc b
  | .val v, x => Holds S s v x

theorem CoHolds.mono {s s' : St} {c : Prop} (h : Ext S s s' c) :
    ∀ {a : Co} {x : BinExt320}, CoHolds S s a x → CoHolds S s' a x
  | .bit _, _, hx => hx
  | .val _, _, hx => Holds.mono h hx

theorem CoL.mono {s s' : St} {c : Prop} (h : Ext S s s' c) {zs : List Co} {xs : List BinExt320}
    (hz : All₂ (CoHolds S s) zs xs) : All₂ (CoHolds S s') zs xs :=
  hz.imp fun _ _ hx => hx.mono h

theorem toV_spec {s : St} (h : Inv S s) {a : Co} {x : BinExt320} (ha : CoHolds S s a x) :
    Spec S s a.toV True (Val S s x) := by
  cases a with
  | bit b =>
    have hx : x = bitc b := ha
    rw [hx]
    exact const_spec h _
  | val v => exact Spec.pure h v ⟨ha, rfl, rfl⟩

/-- Field `i` of claim `k`'s record in the exports stream: its point's
coordinates `i < claimVars`, then its value at `i = claimVars`. -/
def expVal (S : Streams) (C : Closing) (k i : Nat) : BinExt320 :=
  extAt S 2 (exportWords * ((C.claimVars + 1) * k + i))

/-- Claim `k`'s exported point. -/
def claimPt (S : Streams) (C : Closing) (k : Nat) : List BinExt320 :=
  (List.range C.claimVars).map (expVal S C k)

/-- Claim `k`'s point with the coordinates `mask` names replaced by the
constants `bits` gives them. -/
def coPt (S : Streams) (C : Closing) (k mask bits : Nat) : List BinExt320 :=
  (List.range C.claimVars).map fun i => if mask.testBit i then bitc (bits.testBit i) else expVal S C k i

/-- The coordinates `mask` names hold the constants of `bits`. -/
def ConstOk (S : Streams) (C : Closing) (k mask bits : Nat) : Prop :=
  ∀ i, i < C.claimVars → mask.testBit i = true → expVal S C k i = bitc (bits.testBit i)

theorem coPt_eq {C : Closing} {k mask bits : Nat} (h : ConstOk S C k mask bits) :
    coPt S C k mask bits = claimPt S C k := by
  unfold coPt claimPt
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  cases hm : mask.testBit i
  · rfl
  · exact (h i hi' hm).symm

theorem exported_spec {s : St} (h : Inv S s) (j : Nat) :
    Spec S s (exported j) True (Val S s (extAt S 2 (exportWords * j))) := value_spec h rfl

/-- `c + x = 0` is `x = c` in characteristic two. -/
theorem add_eq_zero_iff (c x : BinExt320) : c + 1 * x = 0 ↔ x = c := by
  constructor
  · intro h; grind
  · intro h; subst h; grind

/-- **A claim's point**: `claimPoint C k mask bits` checks `ConstOk` and returns
`coPt`, coordinate by coordinate. -/
theorem claimPoint_spec {s : St} (h : Inv S s) (C : Closing) (k mask bits : Nat) :
    Spec S s (claimPoint C k mask bits) (ConstOk S C k mask bits)
      (fun zs s' => All₂ (CoHolds S s') zs (coPt S C k mask bits) ∧ Same s s') := by
  unfold claimPoint
  refine (Spec.mapM _ (List.range C.claimVars)
    (fun i g s' => CoHolds S s' g (if mask.testBit i then bitc (bits.testBit i) else expVal S C k i))
    (fun _ s' => Same s s') (fun i => mask.testBit i = true → expVal S C k i = bitc (bits.testBit i))
    (fun _ _ _ _ _ hE hg => hg.mono hE) ?_ s h ⟨rfl, rfl⟩).conseq ?_ ?_
  · rintro i hi s1 h1 ⟨hc1, he1⟩
    rw [List.getElem_range]
    refine Spec.bindT (exported_spec h1 _) ?_
    rintro x s2 hE2 ⟨hx, hc2, he2⟩
    cases hm : mask.testBit i
    · rw [ite_eq_right (by simp)]
      exact (Spec.pure hE2.inv (Co.val x) ⟨by simp only [CoHolds, Bool.false_eq_true, ↓reduceIte]; exact hx,
        hc2.trans hc1, he2.trans he1⟩).conseq (by simp) fun _ _ _ hq => hq
    · rw [ite_eq_left rfl]
      refine Spec.bindT (lin_spec' hE2.inv _ (.cons hx .nil)) ?_
      rintro l s3 hE3 ⟨hl, hc3, he3⟩
      refine Spec.bind_T ((assertZero_spec hE3.inv hl).conseq ?_ fun _ _ _ hq => hq) ?_
      · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, forall_const]
        exact (add_eq_zero_iff _ _).trans Iff.rfl
      rintro _ s4 hE4 ⟨hc4, he4⟩
      refine (Spec.pure hE4.inv (Co.bit (bits.testBit i)) ?_).conseq Iff.rfl fun _ _ _ hq => hq
      exact ⟨rfl, hc4.trans (hc3.trans (hc2.trans hc1)), he4.trans (he3.trans (he2.trans he1))⟩
  · rw [List.length_range]; rfl
  · rintro gs s' _ ⟨hl, hP, hI⟩
    rw [List.length_range] at hl
    refine ⟨?_, hI⟩
    have := All₂.of_index gs _ hP
    rw [hl] at this
    exact this

/-! ## Sums -/

/-- `Σ_k a_k x_k`, to the shorter list's length. -/
def wsum (as xs : List BinExt320) : BinExt320 := (List.zipWith (· * ·) as xs).foldr (· + ·) 0

theorem wsum_cons (a x : BinExt320) (as xs : List BinExt320) : wsum (a :: as) (x :: xs) = a * x + wsum as xs := rfl

theorem wsum_scale (γ : BinExt320) : ∀ (as xs : List BinExt320), wsum (as.map (· * γ)) xs = γ * wsum as xs
  | [], _ => by show (0 : BinExt320) = γ * 0; grind
  | _ :: _, [] => by show (0 : BinExt320) = γ * 0; grind
  | a :: as, x :: xs => by
    rw [List.map_cons, wsum_cons, wsum_cons, wsum_scale γ as xs]; grind

/-- `γ^k`, as the program multiplies it. -/
def gpow (γ : BinExt320) : Nat → BinExt320
  | 0 => 1
  | k + 1 => gpow γ k * γ

/-- **`Σ_k γ^k v_k` is `rlc γ v`**, the combination `Dsig.Spine.ClaimBatch` batches with. -/
theorem wsum_gpow (γ : BinExt320) : ∀ (vs : List BinExt320),
    wsum ((List.range vs.length).map (gpow γ)) vs = Dsig.Spine.rlc γ vs
  | [] => rfl
  | v :: vs => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, wsum_cons,
      show List.map (gpow γ ∘ Nat.succ) (List.range vs.length) = ((List.range vs.length).map (gpow γ)).map (· * γ)
        from by rw [List.map_map]; rfl, wsum_scale, wsum_gpow γ vs]
    show 1 * v + γ * Dsig.Spine.rlc γ vs = v + γ * Dsig.Spine.rlc γ vs
    grind

theorem All₂.length {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All₂ R as bs) :
    as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The products `mul p x` of two lists of registers. -/
theorem mulZip_spec : ∀ {s : St} (ps xs : List V) (as bs : List BinExt320), Inv S s → HoldsL S s ps as →
    HoldsL S s xs bs →
    Spec S s ((ps.zip xs).mapM fun (p, x) => TransparentVm.mul p x) True
      (fun ts s' => HoldsL S s' ts (List.zipWith (· * ·) as bs) ∧ Same s s')
  | s, [], _, _, _, h, hp, _ => by
    cases hp
    rw [List.zip_nil_left, List.mapM_nil]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | s, _ :: _, [], _, _, h, hp, hx => by
    cases hx
    rw [List.zip_nil_right, List.mapM_nil, List.zipWith_nil_right]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | s, p :: ps, x :: xs, _, _, h, hp, hx => by
    cases hp with
    | cons hp1 hps =>
    cases hx with
    | cons hx1 hxs =>
    rw [List.zip_cons_cons, List.mapM_cons]
    refine Spec.bindT (mul_spec h hp1 hx1) ?_
    rintro t s1 hE ⟨ht, hc, he⟩
    refine Spec.bindT (mulZip_spec ps xs _ _ hE.inv (HoldsL.mono hE hps) (HoldsL.mono hE hxs)) ?_
    rintro ts s2 hE2 ⟨hts, hc2, he2⟩
    exact Spec.pure hE2.inv (t :: ts) ⟨.cons (ht.mono hE2) hts, hc2.trans hc, he2.trans he⟩

theorem sum_val : ∀ {ts : List V} {ys : List BinExt320} {R : V → BinExt320 → Prop}, All₂ R ts ys →
    ∀ c : BinExt320, ((ts.map fun x => (x, (1 : BinExt320))).zip ys).foldl (fun acc p => acc + p.1.2 * p.2) c =
      c + ys.foldr (· + ·) 0
  | _, _, _, .nil, c => by show c = c + 0; grind
  | _, _, _, .cons (a := t) (b := y) _ ht, c => by
    rw [List.map_cons, List.zip_cons_cons, List.foldl_cons, sum_val ht, List.foldr_cons]
    show c + 1 * y + _ = _
    grind

theorem pairs_holds {s : St} : ∀ {ts : List V} {ys : List BinExt320}, HoldsL S s ts ys →
    All₂ (fun t x => Holds S s t.1 x) (ts.map fun x => (x, (1 : BinExt320))) ys
  | _, _, .nil => .nil
  | _, _, .cons h1 ht => .cons h1 (pairs_holds ht)

/-- **`dot ps xs`** holds `Σ_k a_k x_k` over the values its registers hold. -/
theorem dot_spec {s : St} (h : Inv S s) {ps xs : List V} {as bs : List BinExt320} (hp : HoldsL S s ps as)
    (hx : HoldsL S s xs bs) : Spec S s (TransparentClosing.dot ps xs) True (Val S s (wsum as bs)) := by
  unfold TransparentClosing.dot
  refine Spec.bindT (mulZip_spec ps xs as bs h hp hx) ?_
  rintro ts s1 hE ⟨hts, hc, he⟩
  refine (lin_spec' hE.inv 0 (ts := ts.map fun x => (x, 1)) (xs := List.zipWith (· * ·) as bs) ?_).conseq Iff.rfl ?_
  · exact pairs_holds hts
  · rintro v s2 _ ⟨hv, hc2, he2⟩
    refine ⟨?_, hc2.trans hc, he2.trans he⟩
    rw [sum_val hts, show ∀ y : BinExt320, (0 : BinExt320) + y = y from fun y => by grind] at hv
    exact hv

theorem All₂.getLast {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All₂ R as bs) (a0 : α)
    (b0 : β) (i : Nat) (hl : as.length = i + 1) : R (as.getLastD a0) (bs.getD i b0) := by
  have hb : bs.length = i + 1 := (All₂.length h).symm.trans hl
  have := All₂.getD h a0 b0 i (by omega)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hl]
  simpa [List.getD_eq_getElem?_getD] using this

/-! ## The step -/

/-- The claim values the step absorbs, from absorbed word `a + 1`. -/
def vals (S : Streams) (C : Closing) (a : Nat) : List BinExt320 :=
  (List.range C.claims.length).map fun k => extAt S 0 (a + 1 + 5 * k)

/-- `γ`: the field value at drawn word `17 b`. -/
def gam (S : Streams) (b : Nat) : BinExt320 := extAt S 1 (17 * b)

/-- `ρ`: the challenges of the degree-two rounds. -/
def pt (S : Streams) (C : Closing) (b : Nat) : List BinExt320 :=
  (List.range C.committedVars).map (roundCh S (b + 1))

/-- `e`: the value absorbed after the rounds. -/
def ePt (S : Streams) (C : Closing) (a : Nat) : BinExt320 :=
  extAt S 0 (a + 1 + 5 * C.claims.length + 10 * C.committedVars)

def maskOf (C : Closing) (k : Nat) : Nat := (C.claims.getD k (0, 0)).1
def bitsOf (C : Closing) (k : Nat) : Nat := (C.claims.getD k (0, 0)).2

/-- The tiling weights `t_k = W(z_k, ρ)` at the claims' points with their
constant coordinates folded. -/
def tws (S : Streams) (C : Closing) (W : List BinExt320 → List BinExt320 → BinExt320) (b : Nat) :
    List BinExt320 :=
  (List.range C.claims.length).map fun k => W (coPt S C k (maskOf C k) (bitsOf C k)) (pt S C b)

/-- **What `pieceSelectors` and `tilingWeight` compute**, for a tiling weight
`W z ρ`: the selectors' registers satisfy `Sel ρ` (which survives extensions),
and from them `tilingWeight` returns a `Co` standing for `W z ρ` on a claim
point whose coordinates stand for `z`. Neither checks anything or moves a
position. -/
structure TilingSpec (S : Streams) (C : Closing) (W : List BinExt320 → List BinExt320 → BinExt320) where
  Sel : List BinExt320 → List (List V) → St → Prop
  mono : ∀ ρ sels s s' c, Ext S s s' c → Sel ρ sels s → Sel ρ sels s'
  sel : ∀ s pt ρ, Inv S s → HoldsL S s pt ρ → ρ.length = C.committedVars →
    Spec S s (pieceSelectors (C.tiling.getD []) pt) True (fun sels s' => Sel ρ sels s' ∧ Same s s')
  weight : ∀ s sels pt ρ z zv, Inv S s → Sel ρ sels s → HoldsL S s pt ρ → ρ.length = C.committedVars →
    All₂ (CoHolds S s) z zv → zv.length = C.claimVars →
    Spec S s (tilingWeight C.tiling sels z pt) True (fun w s' => CoHolds S s' w (W zv ρ) ∧ Same s s')

/-- The closing step's checks, from a position with `a` absorbed words and
`b` drawn-from calls and the exports position `epos`. -/
def Checks (S : Streams) (C : Closing) (W : List BinExt320 → List BinExt320 → BinExt320) (a b epos : Nat) :
    Prop :=
  S 0 a = BitVec.ofNat 64 C.claims.length ∧
  (∀ k, k < C.claims.length → extAt S 0 (a + 1 + 5 * k) = expVal S C k C.claimVars) ∧
  (∀ k, k < C.claims.length → ConstOk S C k (maskOf C k) (bitsOf C k)) ∧
  quadClaim S (a + 1 + 5 * C.claims.length) (b + 1) (Dsig.Spine.rlc (gam S b) (vals S C a)) C.committedVars =
    ePt S C a * Dsig.Spine.rlc (gam S b) (tws S C W b) ∧
  (∀ i, i < C.committedVars + 1 → extAt S 2 (epos + 6 * i) = (pt S C b ++ [ePt S C a]).getD i 0)

/-- **The closing step's checks.** Run from `s`, `closing C` checks exactly
`Checks S C W a b epos` for the position's absorbed words `a`, drawn-from calls
`b` and exports position `epos`, and leaves the exports position after the
`committedVars + 1` values it exports. Hypotheses: `hn` (a claim at least;
`Closing.ok`, which `TransparentClosing.parse` requires before the emitter
builds the step, gives two) and `T` (the tiling weight `W` that
`pieceSelectors` and `tilingWeight` compute; `TransparentClosingTiling.closingTiling`
gives it for `Closing.ok` parameters). -/
theorem closing_spec {s : St} (h : Inv S s) (C : Closing) (hn : 0 < C.claims.length)
    {W : List BinExt320 → List BinExt320 → BinExt320} (T : TilingSpec S C W) :
    Spec S s (closing C) (Checks S C W s.cur.apos s.cur.sblocks s.epos)
      (fun _ s' => s'.epos = s.epos + 6 * (C.committedVars + 1)) := by
  unfold closing
  dsimp only
  refine Spec.bind (absorbConst_spec h _) ?rest
  case rest =>
    rintro _ s1 hE1 ⟨hc1, he1⟩
    have ha1 : s1.cur.apos = s.cur.apos + 1 := by rw [hc1, absorb_apos]
    have hb1 : s1.cur.sblocks = s.cur.sblocks := by rw [hc1, absorb_sblocks]
    refine Spec.bindT (recv_at hE1.inv _ hn) ?_
    rintro vs s2 hE2 ⟨hvs, hvl, ha2, hb2, hq2, he2⟩
    rw [ha1] at hvs
    refine Spec.bind ((Spec.forIn _ vs.zipIdx (fun _ _ s' => Same s2 s' ∧ HoldsL S s' vs (vals S C s.cur.apos))
      (fun i => (vals S C s.cur.apos).getD i 0 = expVal S C i C.claimVars) ?loop1 PUnit.unit s2 hE2.inv
      ⟨⟨rfl, rfl⟩, hvs⟩).conseq ?iff1 fun _ _ _ hq => hq) ?after1
    case iff1 =>
      rw [List.length_zipIdx, hvl]
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      simp [vals, hk]
    case loop1 =>
      rintro i hi _ s3 h3 ⟨⟨hc3, he3⟩, hv3⟩
      have hi' : i < vs.length := by simpa using hi
      rw [List.getElem_zipIdx, Nat.zero_add]
      refine Spec.bindT (exported_spec h3 _) ?_
      rintro x s4 hE4 ⟨hx, hc4, he4⟩
      have hvi : Holds S s4 vs[i] ((vals S C s.cur.apos).getD i 0) := by
        have := All₂.getD (HoldsL.mono hE4 hv3) 0 0 i hi'
        have e : vs.getD i 0 = vs[i] := by simp [hi']
        rw [e] at this
        exact this
      refine Spec.bind_T ((assertEq_spec hE4.inv hvi hx).conseq Iff.rfl fun _ _ _ hq => hq) ?_
      rintro _ s5 hE5 ⟨hc5, he5⟩
      exact Spec.pure hE5.inv _ ⟨PUnit.unit, rfl, ⟨hc5.trans (hc4.trans hc3), he5.trans (he4.trans he3)⟩,
        HoldsL.mono hE5 (HoldsL.mono hE4 hv3)⟩
    case after1 =>
      rintro _ s5 hE5 ⟨⟨hc5, he5⟩, hv5⟩
      refine Spec.bindT (challenge_at hE5.inv (by rw [hc5]; exact hq2)) ?_
      rintro gamma s6 hE6 ⟨hg, ha6, hb6, -, he6⟩
      have hγ : Holds S s6 gamma (gam S s.cur.sblocks) := by
        rw [hc5, hb2, hb1] at hg; exact hg
      refine Spec.bindT (const_spec hE6.inv 1) ?_
      rintro c1 s7 hE7 ⟨hc1v, hcur7, he7⟩
      refine Spec.bindT ((Spec.forIn _ (List.range (C.claims.length - 1))
        (fun i gs s' => HoldsL S s' gs ((List.range (i + 1)).map (gpow (gam S s.cur.sblocks))) ∧
          Holds S s' gamma (gam S s.cur.sblocks) ∧ Same s7 s')
        (fun _ => True) ?gloop [c1] s7 hE7.inv ⟨.cons hc1v .nil, hγ.mono hE7, rfl, rfl⟩).conseq (by simp)
        fun _ _ _ hq => hq) ?after2
      case gloop =>
        rintro i hi gs s8 h8 ⟨hgs, hgm, hc8, he8⟩
        have hlast : Holds S s8 (gs.getLastD 0) (gpow (gam S s.cur.sblocks) i) := by
          have := All₂.getLast hgs 0 0 i ((All₂.length hgs).trans (by simp))
          simpa using this
        refine Spec.bindT (mul_spec h8 hlast hgm) ?_
        rintro x s9 hE9 ⟨hx, hc9, he9⟩
        refine Spec.pure hE9.inv _ ⟨gs ++ [x], rfl, ?_, hgm.mono hE9, hc9.trans hc8, he9.trans he8⟩
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact (HoldsL.mono hE9 hgs).snoc hx
      case after2 =>
        rintro gs s10 hE10 ⟨hgs10, -, hc10, he10⟩
        rw [List.length_range, Nat.sub_add_cancel hn] at hgs10
        have hvs10 := HoldsL.mono hE10 (HoldsL.mono hE7 (HoldsL.mono hE6 hv5))
        refine Spec.bindT (dot_spec hE10.inv hgs10 hvs10) ?_
        rintro X s11 hE11 ⟨hX, hc11, he11⟩
        have hX' : Holds S s11 X (Dsig.Spine.rlc (gam S s.cur.sblocks) (vals S C s.cur.apos)) := by
          rw [← wsum_gpow, show (vals S C s.cur.apos).length = C.claims.length by simp [vals]]; exact hX
        have hcur11 : s11.cur = s6.cur := by rw [hc11, hc10, hcur7]
        have ha11 : s11.cur.apos = s.cur.apos + 1 + 5 * C.claims.length := by rw [hcur11, ha6, hc5, ha2, ha1]
        have hb11 : s11.cur.sblocks = s.cur.sblocks + 1 := by rw [hcur11, hb6, hc5, hb2, hb1]
        refine Spec.bindT (verifyQuadRounds_spec hE11.inv hX' C.committedVars) ?_
        rintro ⟨point, claim⟩ s12 hE12 ⟨hpt, hcl, ha12, -, -, -, he12⟩
        rw [hb11] at hpt
        rw [ha11, hb11] at hcl
        refine Spec.bindT (recv1_at hE12.inv) ?_
        rintro value s13 hE13 ⟨hval, -, -, -, he13⟩
        have hval' : Holds S s13 value (ePt S C s.cur.apos) := by
          rw [ha12, ha11] at hval; exact hval
        have hpt13 := HoldsL.mono hE13 hpt
        have hptl : (pt S C s.cur.sblocks).length = C.committedVars := by simp [pt]
        refine Spec.bindT (T.sel s13 point _ hE13.inv hpt13 hptl) ?_
        rintro sels s14 hE14 ⟨hsel, hc14, he14⟩
        refine Spec.bind ((Spec.mapM _ C.claims.zipIdx
          (fun i g s' => Holds S s' g (W (coPt S C i (maskOf C i) (bitsOf C i)) (pt S C s.cur.sblocks)))
          (fun _ s' => Same s14 s' ∧ T.Sel (pt S C s.cur.sblocks) sels s' ∧
            HoldsL S s' point (pt S C s.cur.sblocks))
          (fun i => ConstOk S C i (maskOf C i) (bitsOf C i))
          (fun _ _ _ _ _ hE hg => hg.mono hE) ?tstep s14 hE14.inv ⟨⟨rfl, rfl⟩, hsel, HoldsL.mono hE14 hpt13⟩).conseq
          (by rw [List.length_zipIdx]) fun _ _ _ hq => hq) ?after3
        case tstep =>
          rintro i hi s15 h15 ⟨⟨hc15, he15⟩, hsel15, hpt15⟩
          have hi' : i < C.claims.length := by simpa using hi
          rw [List.getElem_zipIdx, Nat.zero_add]
          rcases hci : C.claims[i] with ⟨mask, bits⟩
          have hm : maskOf C i = mask := by
            simp [maskOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', hci]
          have hb : bitsOf C i = bits := by
            simp [bitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', hci]
          rw [hm, hb]
          refine (Spec.bind (c₂ := True) (claimPoint_spec h15 C i mask bits) ?_).conseq (by simp)
            fun _ _ _ hq => hq
          rintro z s16 hE16 ⟨hz, hc16, he16⟩
          refine Spec.bindT (T.weight s16 sels point _ z _ hE16.inv (T.mono _ _ _ _ _ hE16 hsel15)
            (HoldsL.mono hE16 hpt15) hptl hz (by simp [coPt])) ?_
          rintro w s17 hE17 ⟨hw, hc17, he17⟩
          refine (toV_spec hE17.inv hw).conseq Iff.rfl ?_
          rintro g s18 hE18 ⟨hg, hc18, he18⟩
          exact ⟨hg, ⟨hc18.trans (hc17.trans (hc16.trans hc15)), he18.trans (he17.trans (he16.trans he15))⟩,
            T.mono _ _ _ _ _ hE18 (T.mono _ _ _ _ _ hE17 (T.mono _ _ _ _ _ hE16 hsel15)),
            HoldsL.mono hE18 (HoldsL.mono hE17 (HoldsL.mono hE16 hpt15))⟩
        case after3 =>
          rintro ts s19 hE19 ⟨hlen, hP, ⟨hc19, he19⟩, -, -⟩
          have hts : HoldsL S s19 ts (tws S C W s.cur.sblocks) := by
            have := All₂.of_index ts _ hP
            rwa [hlen, List.length_zipIdx] at this
          have hgs19 := HoldsL.mono hE19 (HoldsL.mono hE14 (HoldsL.mono hE13 (HoldsL.mono hE12
            (HoldsL.mono hE11 hgs10))))
          refine Spec.bindT (dot_spec hE19.inv hgs19 hts) ?_
          rintro d s20 hE20 ⟨hd, hc20, he20⟩
          have hd' : Holds S s20 d (Dsig.Spine.rlc (gam S s.cur.sblocks) (tws S C W s.cur.sblocks)) := by
            rw [← wsum_gpow, show (tws S C W s.cur.sblocks).length = C.claims.length by simp [tws]]; exact hd
          refine Spec.bindT (mul_spec hE20.inv ((hval'.mono hE14 |>.mono hE19).mono hE20) hd') ?_
          rintro m s21 hE21 ⟨hm21, hc21, he21⟩
          have hcl21 := ((((hcl.mono hE13).mono hE14).mono hE19).mono hE20).mono hE21
          refine Spec.bind (assertEq_spec hE21.inv hcl21 hm21) ?_
          rintro _ s22 hE22 ⟨hc22, he22⟩
          have hpv : HoldsL S s22 (point ++ [value]) (pt S C s.cur.sblocks ++ [ePt S C s.cur.apos]) :=
            (HoldsL.mono hE22 (HoldsL.mono hE21 (HoldsL.mono hE20 (HoldsL.mono hE19 (HoldsL.mono hE14 hpt13))))).snoc
              ((((hval'.mono hE14).mono hE19).mono hE20 |>.mono hE21).mono hE22)
          have hlpv : (point ++ [value]).length = C.committedVars + 1 := by
            rw [All₂.length hpv]; simp [pt]
          have hep : s22.epos = s.epos := by
            rw [he22, he21, he20, he19, he14, he13, he12, he11, he10, he7, he6, he5, he2, he1]
          refine Spec.bind_T ((export_spec hE22.inv (point ++ [value])
            (fun i => (pt S C s.cur.sblocks ++ [ePt S C s.cur.apos]).getD i 0) ?hexp).conseq
            (by rw [hlpv, hep]) fun _ _ _ hq => hq) ?_
          case hexp =>
            intro i hi
            have := All₂.getD hpv 0 0 i hi
            have e : (point ++ [value]).getD i 0 = (point ++ [value])[i] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            rw [e] at this
            exact this
          rintro _ s23 hE23 ⟨-, he23⟩
          obtain ⟨hEa, -, -, hea⟩ := align_ext hE23.inv
          refine ⟨hEa, ?_⟩
          show (StateT.run align s23).snd.epos = s.epos + 6 * (C.committedVars + 1)
          rw [hea, he23, hep, hlpv]

#assert_std_axioms claimPoint_spec dot_spec wsum_gpow closing_spec

end PanZk.Zkvm.TransparentClosingSpec
