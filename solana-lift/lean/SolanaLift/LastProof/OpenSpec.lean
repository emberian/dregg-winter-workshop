-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CellsSpec
import SolanaLift.LastProof.Opening

/-!
# `SolanaLift.LastProof.OpenSpec` — the claim the opening is of, and the steps of the opening and of its end

`mainG` combines the values the proof sends into one claim (`combineTo claim γ […]`), opens it (`openingG`) and, after the weight of
the claim, checks the opening's end (`closingG`). Here are the steps those make and what the combination is over the values.

* `claim_vals`: where the rooms hold what the proof sends (`SentH`) and the public rows' value, `combineTo` leaves at the claim's room
  `combine γ (valuesH …)`, the values in `valuesH`'s order (`claimAddrs` lists their rooms as `mainG` names them).
* `openingG_makes`: from the room `N`, the opening takes the rooms of `layOf p N` (the point `x`, the table `eq(α, ·)`, the rows'
  values, places and nodes) and then each round's own (`roomOf`: its points, its out-of-domain point, `g` and the combination), and makes
  the steps of each round (`roundL`) and of the last table (`finL`). What its loop carries is `openSt`: the commitment of each round, the
  batches the closing weighs, and where the last table is.
* `closingG_makes`: the closing's products of three variables (`cubeL`), each batch's weights (`batchL`) and the last check (`closeL`).

Rounds whose rows cut the check are left out (`hcut`): the programs whose checks are in one call have none.
-/

namespace SolanaLift.LastProof
open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

namespace OpenSpec

/-! ## Pieces of the generator -/

theorem makes_result {α : Type} {m : Bool} {g : Gen α} {N : Nat} {a a' : α} {L : List Step} {k : Nat} (h : Makes m g N a L k)
    (e : a = a') : Makes m g N a' L k := e ▸ h

theorem makes_mark0 (N : Nat) : Makes false mark N () [] 0 := makes_mark false N

theorem makes_cutAt (m : Bool) (N : Nat) (p : Plan) (c : Cut) (h : p.cuts.contains c = false) : Makes m (cutAt p c) N () [] 0 := by
  unfold cutAt
  rw [h]
  exact makes_pure m N ()

/-- A piece that reads the build: what it makes, it makes from every build at `N`. -/
theorem makes_get {α : Type} {m : Bool} {f : Build → Gen α} {N : Nat} {a : α} {L : List Step} {k : Nat}
    (h : ∀ b : Build, b.next = N → Makes m (f b) N a L k) : Makes m (get >>= f) N a L k := by
  intro b hN hm ht
  exact h b hN b hN hm ht

/-- A loop over a list whose body takes no room. -/
theorem makes_forIn_list0 {β : Type} (m : Bool) (f : β → Unit → Gen (ForInStep Unit)) (N : Nat) (S : β → List Step) :
    ∀ l : List β, (∀ x ∈ l, Makes m (f x ()) N (.yield ()) (S x) 0) → Makes m (forIn l () f) N () (l.flatMap S) 0
  | [], _ => by
    simp only [List.forIn_nil, List.flatMap_nil]
    exact makes_pure m N ()
  | x :: xs, h => by
    rw [List.forIn_cons]
    have ih := makes_forIn_list0 m f N S xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact makes_congr (makes_bind0 (h x List.mem_cons_self) ih) (by simp) rfl

/-- A loop over `[0:c]` with a state: the `j`-th time from the state `s j`, the body makes `S j` from `N j`, takes `k j` rooms and
yields `s (j + 1)`. -/
theorem makes_forIn_state {γ : Type} (m : Bool) (f : Nat → γ → Gen (ForInStep γ)) (s : Nat → γ) (N k : Nat → Nat)
    (S : Nat → List Step) (hN : ∀ j, N (j + 1) = N j + 24 * k j) :
    ∀ (c a : Nat), (∀ j, a ≤ j → j < a + c → Makes m (f j (s j)) (N j) (.yield (s (j + 1))) (S j) (k j)) →
      Makes m (forIn (List.range' a c) (s a) f) (N a) (s (a + c)) ((List.range' a c).flatMap S) ((List.range' a c).map k).sum
  | 0, a, _ => by
    simp only [List.range'_zero, List.forIn_nil, List.flatMap_nil, List.map_nil, List.sum_nil, Nat.add_zero]
    exact makes_pure m _ _
  | c + 1, a, h => by
    rw [List.range'_succ, List.forIn_cons]
    have h0 := h a (Nat.le_refl a) (by omega)
    have ih := makes_forIn_state m f s N k S hN c (a + 1) (fun j h1 h2 => h j (by omega) (by omega))
    rw [show a + 1 + c = a + (c + 1) by omega] at ih
    refine makes_congr (makes_bind (N (a + 1)) h0 (hN a) ih) ?_ ?_
    · simp
    · simp

theorem makes_forIn_range_state {γ : Type} (m : Bool) (f : Nat → γ → Gen (ForInStep γ)) (s : Nat → γ) (N k : Nat → Nat)
    (S : Nat → List Step) (hN : ∀ j, N (j + 1) = N j + 24 * k j) (c : Nat)
    (h : ∀ j, j < c → Makes m (f j (s j)) (N j) (.yield (s (j + 1))) (S j) (k j)) :
    Makes m (forIn [:c] (s 0) f) (N 0) (s c) ((List.range c).flatMap S) ((List.range c).map k).sum := by
  rw [forIn_range_eq, Nat.sub_zero, ← List.range_eq_range']
  have := makes_forIn_state m f s N k S hN c 0 (fun j _ h2 => h j (by omega))
  rw [← List.range_eq_range', Nat.zero_add] at this
  exact this

theorem makes_forIn_range_state' {γ : Type} (m : Bool) (f : Nat → γ → Gen (ForInStep γ)) (s : Nat → γ) (N k : Nat → Nat)
    (S : Nat → List Step) (hN : ∀ j, N (j + 1) = N j + 24 * k j) (c : Nat) (init : γ) (h0 : s 0 = init) (N0 : Nat) (hN0 : N 0 = N0)
    (h : ∀ j, j < c → Makes m (f j (s j)) (N j) (.yield (s (j + 1))) (S j) (k j)) :
    Makes m (forIn [:c] init f) N0 (s c) ((List.range c).flatMap S) ((List.range c).map k).sum := by
  subst h0 hN0
  exact makes_forIn_range_state m f s N k S hN c h

/-! ## The claim: `Σ γ^i v_i` -/

/-- The steps of `combineTo d γ values`. -/
def combineL (d gamma : Nat) (values : List Nat) : List Step :=
  match values.reverse with
  | last :: rest => .copy d last :: rest.flatMap fun v => [.op .mul d d gamma, .op .add d d v]
  | [] => []

theorem combineTo_makes (m : Bool) (N d gamma : Nat) (values : List Nat) (hg : d ≠ gamma) :
    Makes m (combineTo d gamma values) N () (combineL d gamma values) 0 := by
  unfold combineTo combineL
  cases h : values.reverse with
  | nil => exact makes_pure m N ()
  | cons last rest =>
    dsimp only
    refine makes_congr (makes_bind0 (makes_put m N _) (makes_bind0 (makes_forIn_list0 m _ N
      (fun v => [.op .mul d d gamma, .op .add d d v]) rest (fun v _ => ?_)) (makes_pure m N ()))) (by simp) rfl
    exact makes_bind0 (makes_mulTo m N d d gamma hg) (makes_bind0 (makes_put m N _) (makes_pure m N _))

/-- Horner's rule from `acc`, the values in order. -/
def hornerV (g acc : Ext) (vs : List Ext) : Ext := vs.foldl (fun a v => CommRingOps.add (CommRingOps.mul a g) v) acc

theorem evalCoeffs_horner (g : Ext) : ∀ (l : List Ext) (c : Ext), UniPoly.evalCoeffs (l ++ [c]) g = hornerV g c l.reverse
  | [], c => by
    show CommRingOps.add c (CommRingOps.mul g CommRingOps.zero) = c
    rw [mul_zero, add_zero]
  | a :: l, c => by
    show CommRingOps.add a (CommRingOps.mul g (UniPoly.evalCoeffs (l ++ [c]) g)) = _
    rw [evalCoeffs_horner g l c, List.reverse_cons]
    simp only [hornerV, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [add_comm, mul_comm]

/-- `combineTo`'s loop over the values: Horner's rule at `d`. -/
theorem horner_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (d gamma : Nat) (g : Ext) (val : Nat → Ext)
    (hd : Room d 24) (hgd : SepN gamma d) :
    ∀ (rest : List Nat) (σ σ' : VSt) (acc : Ext), runS sv (rest.flatMap fun v => [.op .mul d d gamma, .op .add d d v]) σ = σ' →
      σ.elts d = some acc → σ.elts gamma = some g → (∀ a ∈ rest, σ.elts a = some (val a) ∧ SepN a d) →
      σ'.elts d = some (hornerV g acc (rest.map val)) ∧ (∀ x, x + 24 ≤ d ∨ d + 24 ≤ x → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool
  | [], σ, σ', acc, hσ, ha, _, _ => by
    subst hσ
    exact ⟨ha, fun _ _ => rfl, id, rfl, rfl, rfl⟩
  | v :: rest, σ, σ', acc, hσ, ha, hg, hv => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hσ
    repeat rw [runS_flat hsv _ _ _ rfl] at hσ
    obtain ⟨vv, sv⟩ := hv v List.mem_cons_self
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := op_put E I .mul d d gamma σ
    generalize Step.val1 E I (.op .mul d d gamma) σ = σ1 at hσ e1 x1 o1 f1 d1 p1
    simp only [FOp.val, VSt.val_of _ ha, VSt.val_of _ hg] at e1
    have v1 : σ1.elts v = some (val v) := by rw [x1 v sv]; exact vv
    obtain ⟨e2, x2, o2, f2, d2, p2⟩ := op_put E I .add d d v σ1
    generalize Step.val1 E I (.op .add d d v) σ1 = σ2 at hσ e2 x2 o2 f2 d2 p2
    simp only [FOp.val, VSt.val_of _ e1, VSt.val_of _ v1] at e2
    have g2 : σ2.elts gamma = some g := by rw [x2 gamma hgd, x1 gamma hgd]; exact hg
    obtain ⟨eR, xR, oR, fR, dR, pR⟩ := horner_val hsv d gamma g val hd hgd rest σ2 σ' _ hσ e2 g2 (fun a ha' => by
      obtain ⟨va, sa⟩ := hv a (List.mem_cons_of_mem _ ha')
      exact ⟨by rw [x2 a sa, x1 a sa]; exact va, sa⟩)
    refine ⟨by rw [eR]; rfl, fun x hx => by rw [xR x hx, x2 x hx, x1 x hx], fun h => oR ?_, by rw [fR, f2, f1], by rw [dR, d2, d1],
      by rw [pR, p2, p1]⟩
    have s1 := o1.mpr ⟨h, hd, VSt.has_of _ ha, VSt.has_of _ hg, (by intro e; cases e), Or.inl rfl, Or.inr hgd⟩
    exact o2.mpr ⟨s1, hd, VSt.has_of _ e1, VSt.has_of _ v1, (by intro e; cases e), Or.inl rfl, Or.inr sv⟩

/-- **`combineTo` over the values**: `Σ γ^i v_i` of the values at the rooms `values`, at `d`. -/
theorem combine_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (d gamma : Nat) (g : Ext) (val : Nat → Ext)
    (values : List Nat) (σ σ' : VSt) (hσ : runS sv (combineL d gamma values) σ = σ') (hne : values ≠ []) (hd : Room d 24)
    (hgd : SepN gamma d) (hg : σ.elts gamma = some g) (hv : ∀ a ∈ values, σ.elts a = some (val a) ∧ SepN a d) :
    σ'.elts d = some (Dsig.LastProof.combine g (values.map val)) ∧ (∀ x, x + 24 ≤ d ∨ d + 24 ≤ x → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool := by
  unfold combineL at hσ
  cases h : values.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hne
  | cons last rest =>
    rw [h] at hσ
    dsimp only at hσ
    have hvals : values = rest.reverse ++ [last] := by
      rw [← List.reverse_reverse values, h, List.reverse_cons]
    have hmem : ∀ a, a ∈ rest → a ∈ values := fun a ha => by rw [hvals]; simp [ha]
    obtain ⟨vl, sl⟩ := hv last (by rw [hvals]; simp)
    rw [runS_flat hsv _ _ _ rfl] at hσ
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := copy_put E I d last σ
    generalize Step.val1 E I (.copy d last) σ = σ1 at hσ e1 x1 o1 f1 d1 p1
    rw [VSt.val_of _ vl] at e1
    obtain ⟨eR, xR, oR, fR, dR, pR⟩ := horner_val hsv d gamma g val hd hgd rest σ1 σ' _ hσ e1 (by rw [x1 _ hgd]; exact hg)
      (fun a ha => by
        obtain ⟨va, sa⟩ := hv a (hmem a ha)
        exact ⟨by rw [x1 a sa]; exact va, sa⟩)
    refine ⟨?_, fun x hx => by rw [xR x hx, x1 x hx], fun h => oR (o1.mpr ⟨h, hd, VSt.has_of _ vl, Or.inr sl⟩), by rw [fR, f1],
      by rw [dR, d1], by rw [pR, p1]⟩
    rw [eR, hvals, List.map_append, List.map_reverse, List.map_singleton]
    unfold Dsig.LastProof.combine
    rw [evalCoeffs_horner, List.reverse_reverse]


/-- The rooms of the values `mainG` combines into one claim, as it names them: the table's value at `ζ` (`ood`), `t`, the values of
the rows' check from `ends` on, the three words from an address (`m`), the factors of the wires' check (`e`), the public rows' value
(`pubAt`), the hashing's reads (`hv`) and the columns' value (`col`). -/
def claimAddrs (p : Plan) (ood t1 ends m e pubAt hv col : Nat) : List Nat :=
  [ood, t1, ends + 24 * 12, ends + 24 * 13, ends + 24 * 14, ends + 24 * 15, ends + 24 * 16, ends + 24 * 17, ends + 24 * 18, m, m + 24,
    m + 48] ++ ((List.range (4 * p.nch)).map fun i => e + 24 * i) ++ [pubAt, ends + 24 * 19] ++
    ((List.range Plan.hashReads).map fun j => hv + 24 * j) ++ (if p.cols.isSome then [col, col] else [])

theorem claim_makes (m : Bool) (N : Nat) (p : Plan) (claim gamma ood t1 ends mm e pubAt hv col : Nat) (hg : claim ≠ gamma) :
    Makes m (combineTo claim gamma (claimAddrs p ood t1 ends mm e pubAt hv col)) N ()
      (combineL claim gamma (claimAddrs p ood t1 ends mm e pubAt hv col)) 0 :=
  combineTo_makes m N claim gamma _ hg

theorem sep_input {a d : Nat} (hd : Room d 24) (ha : input ≤ a) : SepN a d := by
  unfold Room at hd; unfold SepN; omega

/-- **The claim the opening is of.** Where the rooms hold what the proof sends (`SentH`) and the public rows' value, `combineTo` leaves
`combine γ (valuesH …)` at the claim's room. -/
theorem claim_vals {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (pub : Nat → Dsig.LastProof.Limbs)
    (c : Dsig.LastProof.CoinsH Ext) (sent : Dsig.LastProof.SentH Ext) (claim gamma ood t1 ends m e pubAt hv col : Nat) (σ σ' : VSt)
    (hσ : runS sv (combineL claim gamma (claimAddrs p ood t1 ends m e pubAt hv col)) σ = σ')
    (hC : Room claim 24) (hgC : SepN gamma claim) (hpC : SepN pubAt claim)
    (hin : input ≤ ood ∧ input ≤ t1 ∧ input ≤ ends ∧ input ≤ m ∧ input ≤ e ∧ input ≤ hv ∧ input ≤ col)
    (hg : σ.elts gamma = some c.gamma) (hood : σ.elts ood = some sent.ood) (ht : σ.elts t1 = some sent.t)
    (hv12 : σ.elts (ends + 24 * 12) = some sent.v) (hq : σ.elts (ends + 24 * 13) = some sent.q)
    (hh : σ.elts (ends + 24 * 14) = some sent.h) (hkap : σ.elts (ends + 24 * 15) = some sent.kap)
    (hsv' : σ.elts (ends + 24 * 16) = some sent.sv) (hcp : σ.elts (ends + 24 * 17) = some sent.cp)
    (hcm : σ.elts (ends + 24 * 18) = some sent.cm) (hraw : σ.elts (ends + 24 * 19) = some sent.raw)
    (hm0 : σ.elts m = some (sent.m 0)) (hm1 : σ.elts (m + 24) = some (sent.m 1)) (hm2 : σ.elts (m + 48) = some (sent.m 2))
    (he : ∀ i, i < 4 * p.nch → σ.elts (e + 24 * i) = some (sent.e (i / p.nch) (i % p.nch)))
    (hpub : σ.elts pubAt = some (Dsig.LastProof.pubE c.beta c.xi pub))
    (hhv : ∀ j, j < Plan.hashReads → σ.elts (hv + 24 * j) = some (sent.hv j))
    (hcol : p.cols.isSome = true → σ.elts col = some sent.col) :
    σ'.elts claim = some (Dsig.LastProof.combine c.gamma (Dsig.LastProof.valuesH p.nch pub p.cols c sent)) ∧
      (∀ x, x + 24 ≤ claim ∨ claim + 24 ≤ x → σ'.elts x = σ.elts x) ∧ (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧
      σ'.pool = σ.pool := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hin
  have known : ∀ a ∈ claimAddrs p ood t1 ends m e pubAt hv col, σ.elts a = some (σ.val a) ∧ SepN a claim := by
    intro a ha
    have hk : ∀ v, σ.elts a = some v → σ.elts a = some (σ.val a) := fun v h => by rw [VSt.val_of _ h]; exact h
    simp only [claimAddrs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.mem_nil_iff, or_false] at ha
    rcases ha with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | (rfl | rfl)) |
      ⟨j, hj, rfl⟩) | hc
    · exact ⟨hk _ hood, sep_input hC i1⟩
    · exact ⟨hk _ ht, sep_input hC i2⟩
    · exact ⟨hk _ hv12, sep_input hC (by omega)⟩
    · exact ⟨hk _ hq, sep_input hC (by omega)⟩
    · exact ⟨hk _ hh, sep_input hC (by omega)⟩
    · exact ⟨hk _ hkap, sep_input hC (by omega)⟩
    · exact ⟨hk _ hsv', sep_input hC (by omega)⟩
    · exact ⟨hk _ hcp, sep_input hC (by omega)⟩
    · exact ⟨hk _ hcm, sep_input hC (by omega)⟩
    · exact ⟨hk _ hm0, sep_input hC i4⟩
    · exact ⟨hk _ hm1, sep_input hC (by omega)⟩
    · exact ⟨hk _ hm2, sep_input hC (by omega)⟩
    · exact ⟨hk _ (he i hi), sep_input hC (by omega)⟩
    · exact ⟨hk _ hpub, hpC⟩
    · exact ⟨hk _ hraw, sep_input hC (by omega)⟩
    · exact ⟨hk _ (hhv j hj), sep_input hC (by omega)⟩
    · cases hcs : p.cols.isSome with
      | false => rw [hcs] at hc; simp at hc
      | true =>
        rw [hcs] at hc
        simp only [if_true, List.mem_cons, List.mem_nil_iff, or_false, or_self] at hc
        subst hc
        exact ⟨hk _ (hcol hcs), sep_input hC i7⟩
  obtain ⟨e1, x1, o1, f1, d1, p1⟩ := combine_val hsv claim gamma c.gamma σ.val _ σ σ' hσ (by simp [claimAddrs]) hC hgC hg known
  refine ⟨?_, x1, o1, f1, d1, p1⟩
  rw [e1]
  congr 2
  have hB : ((List.range (4 * p.nch)).map fun i => σ.val (e + 24 * i)) =
      (List.range (4 * p.nch)).map fun i => sent.e (i / p.nch) (i % p.nch) :=
    List.map_congr_left fun i hi => VSt.val_of _ (he i (List.mem_range.mp hi))
  have hH : ((List.range Plan.hashReads).map fun j => σ.val (hv + 24 * j)) = (List.range Dsig.LastProof.nReads).map sent.hv :=
    List.map_congr_left fun j hj => VSt.val_of _ (hhv j (List.mem_range.mp hj))
  have hCl : (if p.cols.isSome = true then [σ.val col, σ.val col] else []) =
      (match p.cols with | none => [] | some _ => [sent.col, sent.col]) := by
    cases hcs : p.cols with
    | none => simp
    | some x => simp [VSt.val_of _ (hcol (by rw [hcs]; rfl))]
  simp only [claimAddrs, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, apply_ite (List.map σ.val)]
  rw [hB, hH, hCl, VSt.val_of _ hood, VSt.val_of _ ht, VSt.val_of _ hv12, VSt.val_of _ hq, VSt.val_of _ hh, VSt.val_of _ hkap,
    VSt.val_of _ hsv', VSt.val_of _ hcp, VSt.val_of _ hcm, VSt.val_of _ hm0, VSt.val_of _ hm1, VSt.val_of _ hm2, VSt.val_of _ hpub,
    VSt.val_of _ hraw]
  simp only [Dsig.LastProof.valuesH, Dsig.LastProof.valuesW, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-! ## The opening's rooms and the proof's places -/

/-- Where `openingG` puts things: the point, the table `eq(α, ·)`, the rows' values, drawn places and nodes, the second tree's
nodes, and where the rounds' own rooms start. -/
structure Lay where
  x : Nat
  table : Nat
  values : Nat
  drawn : Nat
  nodes : Nat
  second : Nat
  rooms : Nat

def tableRooms (p : Plan) : Nat := 2 ^ (p.rounds.map (·.k)).foldl max p.fin
def mostT (p : Plan) : Nat := (p.rounds.map (·.t)).foldl max 0

/-- The rooms from `N` on. -/
def layOf (p : Plan) (N : Nat) : Lay :=
  ⟨N, N + 24 * p.n, N + 24 * p.n + 24 * tableRooms p, N + 24 * p.n + 24 * tableRooms p + 24 * mostT p,
    N + 24 * p.n + 24 * tableRooms p + 24 * mostT p + 24 * ((mostT p + 2) / 3),
    N + 24 * p.n + 24 * tableRooms p + 24 * mostT p + 24 * ((mostT p + 2) / 3) + 24 * ((5 * (mostT p + 1) + 2) / 3),
    N + 24 * p.n + 24 * tableRooms p + 24 * mostT p + 24 * ((mostT p + 2) / 3) + 24 * ((5 * (mostT p + 1) + 2) / 3) +
      24 * ((5 * ((p.rounds[0]!).t + 1) + 2) / 3)⟩

/-- Round `i`'s own rooms: its points, its out-of-domain point, and where a table follows, `g` and the combination. -/
def roundRooms (p : Plan) (i : Nat) : Nat :=
  ((p.rounds[i]!).t + 2) / 3 + 1 + (match p.rounds[i + 1]? with | some _ => 2 | none => 0)

def roomOf (p : Plan) (L : Lay) (i : Nat) : Nat := L.rooms + 24 * ((List.range i).map (roundRooms p)).sum
def oodAt (p : Plan) (L : Lay) (i : Nat) : Nat := roomOf p L i + 24 * (((p.rounds[i]!).t + 2) / 3)
def gAt (p : Plan) (L : Lay) (i : Nat) : Nat := oodAt p L i + 24
def accAt (p : Plan) (L : Lay) (i : Nat) : Nat := gAt p L i + 24
/-- Where the opening's last value is. -/
def sentAt (p : Plan) (L : Lay) : Nat := roomOf p L p.rounds.length

def placesOf (p : Plan) (L : Lay) (i : Nat) : Places := ⟨L.table, L.values, roomOf p L i, L.drawn, L.nodes⟩
def secOf (capAt : Nat) (L : Lay) (i : Nat) : Option Second := if i = 0 then some ⟨capAt, L.second⟩ else none

/-- Where round `i`'s commitment or last table is, after its round polynomials. -/
def rNext (p : Plan) (pr i : Nat) : Nat := pr + p.roundAt i + 48 * (p.rounds[i]!).k
/-- The next table's value at its out-of-domain point. -/
def rValue (p : Plan) (pr i : Nat) : Nat := match p.rounds[i + 1]? with | some s => rNext p pr i + (32 <<< s.cap) | none => 0
/-- The word ground before the queries. -/
def rNonce (p : Plan) (pr i : Nat) : Nat :=
  match p.rounds[i + 1]? with | some s => rNext p pr i + (32 <<< s.cap) + 24 | none => rNext p pr i + (24 <<< p.fin)

/-- What `openingG`'s loop carries after `i` rounds: the queries' functions, the commitment, the batches, and the last table. -/
def openSt (p : Plan) (pr cap0 capAt : Nat) (L : Lay) : Nat → List Asm.Code × Nat × List Batch × Nat
  | 0 => ([], cap0, [], 0)
  | i + 1 =>
    let s := openSt p pr cap0 capAt L i
    let fin' := match p.rounds[i + 1]? with | some _ => s.2.2.2 | none => rNext p pr i
    (s.1 ++ [queriesF p i s.2.1 (rNonce p pr i + 8) fin' (placesOf p L i) (secOf capAt L i)],
      (match p.rounds[i + 1]? with | some _ => rNext p pr i | none => s.2.1),
      s.2.2.1 ++ (match p.rounds[i + 1]? with
        | some _ => [⟨gAt p L i, oodAt p L i, roomOf p L i, (p.rounds[i]!).t, p.bound (i + 1)⟩]
        | none => []),
      fin')

/-- Round `i`'s steps. -/
def roundL (p : Plan) (pr cap0 capAt claim : Nat) (L : Lay) (i : Nat) : List Step :=
  .canon (pr + p.roundAt i) (2 * (p.rounds[i]!).k) ::
    ((List.range (p.rounds[i]!).k).flatMap fun j => [.take (pr + p.roundAt i + 48 * j) 48, .challenge (L.x + 24 * (p.bound i + j)),
      .round fRound2 2 claim (pr + p.roundAt i + 48 * j) (L.x + 24 * (p.bound i + j))]) ++
    .eqTable L.table (L.x + 24 * p.bound i) (p.rounds[i]!).k ::
    ((match p.rounds[i + 1]? with
      | some s => [.take (rNext p pr i) (32 <<< s.cap), .challenge (oodAt p L i), .canon (rNext p pr i + (32 <<< s.cap)) 1,
          .take (rNext p pr i + (32 <<< s.cap)) 24]
      | none => [.canon (rNext p pr i) (2 ^ p.fin), .take (rNext p pr i) (24 <<< p.fin)]) ++
    [.take (rNonce p pr i) 8, .grind p.grind, .queries (fQueries + i) i (openSt p pr cap0 capAt L i).2.1 (rNonce p pr i + 8)
      (openSt p pr cap0 capAt L (i + 1)).2.2.2 (placesOf p L i) (secOf capAt L i)] ++
    (match p.rounds[i + 1]? with
      | some _ => [.next, .challenge (gAt p L i), .copy (accAt p L i) (L.values + 24 * ((p.rounds[i]!).t - 1))] ++
          ((List.range ((p.rounds[i]!).t - 1)).reverse.flatMap fun q =>
            [.op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add (accAt p L i) (accAt p L i) (L.values + 24 * q)]) ++
          [.op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add (accAt p L i) (accAt p L i) (rValue p pr i),
            .op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add claim claim (accAt p L i)]
      | none => []))

/-- The last table's rounds, bound at the last point, and its value there. -/
def finL (p : Plan) (pr cap0 capAt claim : Nat) (L : Lay) : List Step :=
  .canon (pr + p.roundAt p.rounds.length) (2 * p.fin) ::
    ((List.range p.fin).flatMap fun j => (if j = 0 then [.next] else []) ++
      [.take (pr + p.roundAt p.rounds.length + 48 * j) 48, .challenge (L.x + 24 * (p.bound p.rounds.length + j)),
        .round fRound2 2 claim (pr + p.roundAt p.rounds.length + 48 * j) (L.x + 24 * (p.bound p.rounds.length + j))]) ++
    [.monomials L.table (L.x + 24 * p.bound p.rounds.length) p.fin,
      .dot (sentAt p L) (openSt p pr cap0 capAt L p.rounds.length).2.2.2 L.table (2 ^ p.fin)]

def openL (p : Plan) (pr cap0 capAt claim : Nat) (L : Lay) : List Step :=
  (List.range p.rounds.length).flatMap (roundL p pr cap0 capAt claim L) ++ finL p pr cap0 capAt claim L

def openRooms (p : Plan) : Nat :=
  p.n + tableRooms p + mostT p + (mostT p + 2) / 3 + (5 * (mostT p + 1) + 2) / 3 + (5 * ((p.rounds[0]!).t + 1) + 2) / 3 +
    ((List.range p.rounds.length).map (roundRooms p)).sum + 1

theorem sum_zero (l : List Nat) : (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]

theorem makes_at {α : Type} {m : Bool} {g : Gen α} {N N' : Nat} {a : α} {L : List Step} {k : Nat} (h : Makes m g N a L k)
    (e : N = N') : Makes m g N' a L k := e ▸ h

theorem roomOf_succ (p : Plan) (L : Lay) (i : Nat) : roomOf p L (i + 1) = roomOf p L i + 24 * roundRooms p i := by
  simp only [roomOf, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  omega

set_option maxHeartbeats 4000000 in
/-- **What `openingG` makes**, where no round's rows cut the check. -/
theorem openingG_makes (p : Plan) (pr cap0 capAt claim N : Nat) (hcut : ∀ i, p.cuts.contains (.rows i) = false) :
    Makes false (openingG p pr cap0 capAt claim) N
      ⟨N, sentAt p (layOf p N), (openSt p pr cap0 capAt (layOf p N) p.rounds.length).2.2.1,
        (openSt p pr cap0 capAt (layOf p N) p.rounds.length).1, ((layOf p N).table, ((layOf p N).rooms - (layOf p N).table) / 24)⟩
      (openL p pr cap0 capAt claim (layOf p N)) (openRooms p) := by
  unfold openingG
  dsimp only
  refine makes_congr (
    makes_bind (layOf p N).table (makes_room false N p.n) rfl <|
    makes_bind (layOf p N).values (makes_room false _ _) rfl <|
    makes_bind (layOf p N).drawn (makes_room false _ _) rfl <|
    makes_bind (layOf p N).nodes (makes_room false _ _) rfl <|
    makes_bind (layOf p N).second (makes_room false _ _) rfl <|
    makes_bind (layOf p N).rooms (makes_room false _ _) rfl <|
    makes_get (L := (List.range p.rounds.length).flatMap (roundL p pr cap0 capAt claim (layOf p N)) ++ finL p pr cap0 capAt claim (layOf p N))
      (k := ((List.range p.rounds.length).map (roundRooms p)).sum + 1) fun b hb => ?main) ?l0 ?k0
  case l0 => simp only [openL, List.nil_append]
  case k0 =>
    simp only [openRooms, tableRooms, mostT]
    omega
  case main =>
  simp only [hb]
  refine makes_congr (makes_bind (roomOf p (layOf p N) p.rounds.length)
    (makes_forIn_range_state' false _ (openSt p pr cap0 capAt (layOf p N)) (roomOf p (layOf p N)) (roundRooms p)
      (roundL p pr cap0 capAt claim (layOf p N)) (roomOf_succ p (layOf p N)) p.rounds.length _ rfl _ (by simp [roomOf])
      (fun j hj => ?round))
    rfl <|
    makes_bind0 (makes_put false _ _) <|
    makes_bind0 (makes_forIn_range0 false 0 p.fin _ _ (fun j => (if j = 0 then [Step.next] else []) ++
      [.take (pr + p.roundAt p.rounds.length + 48 * j) 48, .challenge (N + 24 * (p.bound p.rounds.length + j)),
        .round fRound2 2 claim (pr + p.roundAt p.rounds.length + 48 * j) (N + 24 * (p.bound p.rounds.length + j))])
      (fun j _ => ?fin)) <|
    makes_bind0 (makes_put false _ _) <|
    makes_bind (roomOf p (layOf p N) p.rounds.length + 24) (makes_room false _ 1) rfl <|
    makes_bind0 (makes_put false _ _) <|
    makes_pure false _ _) ?lst ?rms
  case lst =>
    simp only [finL, sentAt, layOf, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, Nat.sub_zero,
      List.append_nil]
  case rms => rfl
  case fin =>
    try simp only [Nat.zero_add]
    by_cases h0 : j = 0
    · refine makes_congr (makes_ite_pos h0 (makes_bind0 (makes_put false _ _) (makes_bind0 (makes_put false _ _)
        (makes_bind0 (makes_put false _ _) (makes_bind0 (makes_put false _ _) (makes_pure false _ _)))))) (by simp [h0]) rfl
    · refine makes_congr (makes_ite_neg h0 (makes_bind0 (makes_put false _ _)
        (makes_bind0 (makes_put false _ _) (makes_bind0 (makes_put false _ _) (makes_pure false _ _))))) (by simp [h0]) rfl
  case round =>
  try dsimp only
  cases hs : p.rounds[j + 1]? with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine makes_congr (makes_result (
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_congr (makes_forIn_range_state' false _ (fun j' => pr + p.roundAt j + 48 * j') (fun _ => roomOf p (layOf p N) j)
        (fun _ => 0) (fun j' => [.take (pr + p.roundAt j + 48 * j') 48, .challenge (N + 24 * (p.bound j + j')),
          .round fRound2 2 claim (pr + p.roundAt j + 48 * j') (N + 24 * (p.bound j + j'))]) (fun _ => rfl) (p.rounds[j]!).k
        (pr + p.roundAt j) (by simp) _ rfl (fun j' _ => makes_result (makes_bind0 (makes_put false _ _) <|
          makes_bind0 (makes_put false _ _) <| makes_bind0 (makes_put false _ _) (makes_pure false _ _)) (by congr 1 <;> omega)))
        rfl (sum_zero _)) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind (oodAt p (layOf p N) j) (makes_room false _ _) rfl <|
      makes_bind (gAt p (layOf p N) j) (makes_room false _ 1) rfl <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_mark0 _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_mark0 _) <|
      makes_bind0 (makes_cutAt false _ p _ (hcut j)) <|
      makes_pure false _ _) ?r1) ?r2 ?r3
    case r1 => simp only [openSt, hs, rNonce, rNext, placesOf, secOf, List.append_nil] <;> rfl
    case r2 =>
      simp only [roundL, openSt, hs, rNonce, List.cons_append, List.nil_append, List.append_nil] <;> rfl
    case r3 => simp only [roundRooms, hs] <;> omega
  | some s =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hag : accAt p (layOf p N) j ≠ gAt p (layOf p N) j := by unfold accAt; omega
    refine makes_congr (makes_result (
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_congr (makes_forIn_range_state' false _ (fun j' => pr + p.roundAt j + 48 * j') (fun _ => roomOf p (layOf p N) j)
        (fun _ => 0) (fun j' => [.take (pr + p.roundAt j + 48 * j') 48, .challenge (N + 24 * (p.bound j + j')),
          .round fRound2 2 claim (pr + p.roundAt j + 48 * j') (N + 24 * (p.bound j + j'))]) (fun _ => rfl) (p.rounds[j]!).k
        (pr + p.roundAt j) (by simp) _ rfl (fun j' _ => makes_result (makes_bind0 (makes_put false _ _) <|
          makes_bind0 (makes_put false _ _) <| makes_bind0 (makes_put false _ _) (makes_pure false _ _)) (by congr 1 <;> omega)))
        rfl (sum_zero _)) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind (oodAt p (layOf p N) j) (makes_room false _ _) rfl <|
      makes_bind (gAt p (layOf p N) j) (makes_room false _ 1) rfl <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_mark0 _) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_mark0 _) <|
      makes_bind (accAt p (layOf p N) j) (makes_room false _ 1) rfl <|
      makes_bind0 (makes_drawTo false _ _) <|
      makes_bind (accAt p (layOf p N) j + 24) (makes_room false _ 1) rfl <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_forIn_list0 false _ _ (fun q => [.op .mul (accAt p (layOf p N) j) (accAt p (layOf p N) j) (gAt p (layOf p N) j),
          .op .add (accAt p (layOf p N) j) (accAt p (layOf p N) j) ((layOf p N).values + 24 * q)]) _
        (fun q _ => makes_bind0 (makes_mulTo false _ _ _ _ hag) (makes_bind0 (makes_put false _ _) (makes_pure false _ _)))) <|
      makes_bind0 (makes_mulTo false _ _ _ _ hag) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_mulTo false _ _ _ _ hag) <|
      makes_bind0 (makes_put false _ _) <|
      makes_bind0 (makes_cutAt false _ p _ (hcut j)) <|
      makes_pure false _ _) ?r1) ?r2 ?r3
    case r1 => simp only [openSt, hs, rNonce, rNext, placesOf, secOf] <;> rfl
    case r2 =>
      simp only [roundL, openSt, hs, rNonce, rValue, List.cons_append, List.nil_append, List.append_nil] <;> rfl
    case r3 => simp only [roundRooms, hs] <;> omega

/-! ## The closing's steps -/

/-- The steps of `eqPowersExt one z xb count` from a build at `D`: the product at `D`, the power at `D + 24`, a factor at `D + 48`,
the power's copy at `D + 72`. -/
def eqPowersExtL (one z xb count D : Nat) : List Step :=
  [.copy D one, .copy (D + 24) z] ++ (List.range count).flatMap fun i =>
    [.op .mul (D + 48) (D + 24) (xb + 48 * i + 24), .op .add (D + 48) (D + 48) (xb + 48 * i), .op .mul D D (D + 48),
      .copy (D + 72) (D + 24), .op .mul (D + 24) (D + 24) (D + 72)]

theorem makes_eqPowersExt (m : Bool) (D one z xb count : Nat) (hb : ∀ i, i < count → D + 48 ≠ xb + 48 * i + 24) :
    Makes m (eqPowersExt one z xb count) D D (eqPowersExtL one z xb count D) 4 := by
  unfold eqPowersExt
  refine makes_congr (makes_bind (D + 24) (makes_room m D 1) rfl <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (D + 48) (makes_room m _ 1) rfl <|
    makes_bind (D + 72) (makes_room m _ 1) rfl <|
    makes_bind (D + 96) (makes_room m _ 1) rfl <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_forIn_range0 m 0 count _ _ (fun i => [.op .mul (D + 48) (D + 24) (xb + 48 * i + 24),
      .op .add (D + 48) (D + 48) (xb + 48 * i), .op .mul D D (D + 48), .copy (D + 72) (D + 24), .op .mul (D + 24) (D + 24) (D + 72)])
      (fun i hi => ?_)) <|
    makes_pure m _ _) ?_ ?_
  · try simp only [Nat.zero_add]
    exact makes_bind0 (makes_mulTo m _ _ _ _ (hb i (by omega))) <| makes_bind0 (makes_put m _ _) <|
      makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) <| makes_bind0 (makes_put m _ _) <|
      makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) (makes_pure m _ _)
  · simp only [eqPowersExtL, Nat.sub_zero, List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
  · rfl

theorem makes_fMulNew (m : Bool) (N a b : Nat) (h : N ≠ b) : Makes m (fMulNew a b) N N [.op .mul N a b] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) rfl (makes_bind0 (makes_mulTo m _ N a b h) (makes_pure m _ N))) (by simp) rfl

/-- Where the closing's products of three variables of the last point are: `8` of them for each of the `threes` last threes. -/
def threesOf (p : Plan) : Nat := (p.n - p.bound 1) / 3

/-- The products of one of each pair of three variables, for block `j` (`closingG`'s first loop), its four products of two at `P`. -/
def cubeL (p : Plan) (xb cubes P j : Nat) : List Step :=
  let at_ := xb + 48 * (p.n - 3 * (threesOf p - j))
  [.op .mul P (at_ + 24 * 0) (at_ + 48 + 24 * 0), .op .mul (P + 24) (at_ + 24 * 1) (at_ + 48 + 24 * 0),
    .op .mul (P + 48) (at_ + 24 * 0) (at_ + 48 + 24 * 1), .op .mul (P + 72) (at_ + 24 * 1) (at_ + 48 + 24 * 1)] ++
  ([(P, 0), (P + 24, 1), (P + 48, 2), (P + 72, 3)].flatMap fun x =>
    [.op .mul (cubes + 192 * j + 24 * x.2) x.1 (at_ + 96), .op .mul (cubes + 192 * j + 24 * (x.2 + 4)) x.1 (at_ + 120)])

/-- A batch's weights, its rooms from `M`: the sum at `M`, a weight at `M + 24`, the out-of-domain weight from `M + 48`. -/
def batchL (p : Plan) (naught one xb weight cubes : Nat) (bt : Batch) (M : Nat) : List Step :=
  .copy M naught :: ((List.range bt.count).reverse.flatMap fun q =>
    [.eqPowers (M + 24) (bt.points + 8 * q) ((p.n - bt.start) % 3) (xb + 48 * bt.start)
      (cubes + 192 * (threesOf p - (p.n - bt.start) / 3)), .op .add M M (M + 24), .op .mul M M bt.g]) ++
    eqPowersExtL one bt.ood (xb + 48 * bt.start) (p.n - bt.start) (M + 48) ++
    [.op .add M M (M + 48), .op .mul M M bt.g, .op .add weight weight M]

def noBatch : Batch := ⟨0, 0, 0, 0, 0⟩

def closeL (p : Plan) (s : Begun) (o : Opened) (xb weight claim N : Nat) : List Step :=
  (List.range (threesOf p)).flatMap (fun j => cubeL p xb N (N + 24 * (8 * threesOf p) + 24 * 4 * j) j) ++
    (List.range o.batches.length).flatMap (fun j => batchL p s.naught s.one xb weight N (o.batches.getD j noBatch)
      (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j)) ++
    [.op .mul o.sent o.sent weight, .same o.sent claim, .poolEnd]

def closeRooms (p : Plan) (o : Opened) : Nat := 8 * threesOf p + 4 * threesOf p + 6 * o.batches.length

set_option maxHeartbeats 4000000 in
/-- **What `closingG` makes**, where the pairs `xb` and the batches' rooms are below `N`. -/
theorem closingG_makes (m : Bool) (p : Plan) (s : Begun) (o : Opened) (xb weight claim N : Nat) (hxb : xb + 48 * p.n ≤ N)
    (hg : ∀ bt ∈ o.batches, bt.g + 24 ≤ N) (hsw : o.sent ≠ weight) :
    Makes m (closingG p s o xb weight claim) N (N + 192 * threesOf p)
      (closeL p s o xb weight claim N) (closeRooms p o) := by
  unfold closingG
  dsimp only
  have ht : 3 * threesOf p ≤ p.n := by unfold threesOf; omega
  refine makes_congr (
    makes_bind (N + 24 * (8 * threesOf p)) (makes_room m N _) rfl <|
    makes_bind (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p)) (makes_forIn_range m 0 (threesOf p) _ _ 4
      (fun j => cubeL p xb N (N + 24 * (8 * threesOf p) + 24 * 4 * j) j) (fun j hj => ?cube)) (by simp <;> omega) <|
    makes_bind (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * (6 * o.batches.length))
      (makes_forIn_list m _ 6 (fun j => batchL p s.naught s.one xb weight N (o.batches.getD j noBatch)
        (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j)) o.batches _ (fun j hj => ?batch)) (by simp <;> omega) <|
    makes_bind0 (makes_mulTo m _ _ _ _ hsw) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_pure m _ _) ?lst ?rms
  case lst =>
    simp only [closeL, Nat.sub_zero, List.nil_append, List.append_assoc, List.singleton_append, List.cons_append, List.append_nil]
  case rms =>
    simp only [closeRooms, threesOf, Nat.sub_zero]
    omega
  case cube =>
    try simp only [Nat.zero_add]
    have hj' : j < threesOf p := by simpa using hj
    unfold threesOf at hj' ht
    refine makes_congr (
      makes_bind _ (makes_fMulNew m _ _ _ (by omega)) rfl <|
      makes_bind _ (makes_fMulNew m _ _ _ (by omega)) rfl <|
      makes_bind _ (makes_fMulNew m _ _ _ (by omega)) rfl <|
      makes_bind _ (makes_fMulNew m _ _ _ (by omega)) rfl <|
      makes_bind0 (makes_forIn_list0 m _ _ (fun x => [.op .mul (N + 192 * j + 24 * x.2) x.1 (xb + 48 * (p.n - 3 * (threesOf p - j)) + 96),
        .op .mul (N + 192 * j + 24 * (x.2 + 4)) x.1 (xb + 48 * (p.n - 3 * (threesOf p - j)) + 120)]) _ (fun x _ => by
          obtain ⟨q, i⟩ := x
          unfold threesOf
          exact makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) (makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) (makes_pure m _ _)))) <|
      makes_pure m _ _) ?cl ?ck
    case cl => simp [cubeL, threesOf, List.zipIdx]
    case ck => rfl
  case batch =>
    have hmem := List.getElem_mem hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    generalize o.batches[j] = bt at hmem ⊢
    obtain ⟨g, ood, points, count, start⟩ := bt
    have hgN : g + 24 ≤ N := hg _ hmem
    dsimp only
    refine makes_congr (
      makes_bind _ (makes_room m _ 1) rfl <|
      makes_bind0 (makes_put m _ _) <|
      makes_bind _ (makes_room m _ 1) rfl <|
      makes_bind0 (makes_forIn_list0 m _ _ (fun q => [.eqPowers (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j + 24)
          (points + 8 * q) ((p.n - start) % 3) (xb + 48 * start) (N + 192 * (threesOf p - (p.n - start) / 3)),
        .op .add (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j) (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j)
          (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j + 24),
        .op .mul (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j) (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j) g])
        _ (fun q _ => makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_mulTo m _ _ _ _ (by omega))
          (makes_pure m _ _))))) <|
      makes_bind _ (makes_eqPowersExt m _ _ _ _ _ (fun i hi => by omega)) rfl <|
      makes_bind0 (makes_put m _ _) <|
      makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) <|
      makes_bind0 (makes_put m _ _) <|
      makes_pure m _ _) ?bl ?bk
    case bl => simp [batchL, threesOf]
    case bk => rfl

end OpenSpec

#assert_std_axioms SolanaLift.LastProof.OpenSpec.combine_val SolanaLift.LastProof.OpenSpec.claim_vals
  SolanaLift.LastProof.OpenSpec.openingG_makes SolanaLift.LastProof.OpenSpec.closingG_makes

end SolanaLift.LastProof
