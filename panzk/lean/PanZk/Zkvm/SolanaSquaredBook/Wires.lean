-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Commit
import PanZk.Zkvm.SemVmState

/-!
# Digests as wires

The step book works on digests of four words (`DW`). Each fragment here is proved once to compute what its name says,
over any heap, sponge and call contracts (`*_bwp`); the regions' proofs use these rules instead of the words.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP

set_option autoImplicit false

/-- The sponge of a run is the function `H`, and `Q` holds of its blocks. -/
def IsComp (H : Comp) (Q : Asked) (sponge : SpongeRel) : Prop :=
  ∀ a b r : Dg, sponge (a.words ++ b.words ++ r.words) → r = H a b ∧ Q a b

/-- The record of four words at `p`. -/
def recAt (mem : Heap) (p : Word) : Dg := ⟨(mem p).1, (mem p).2, (mem (p ^^^ 1#64)).1, (mem (p ^^^ 1#64)).2⟩

/-- Four wires. -/
structure DW where
  a : W .u64
  b : W .u64
  c : W .u64
  d : W .u64

def DW.v (V : Nat → Word) (x : DW) : Dg := ⟨V x.a.id, V x.b.id, V x.c.id, V x.d.id⟩
def DW.wires (x : DW) : List (W .u64) := [x.a, x.b, x.c, x.d]

/-- The wires are defined before index `n`. -/
structure DW.Lt (x : DW) (n : Nat) : Prop where
  a : x.a.id < n
  b : x.b.id < n
  c : x.c.id < n
  d : x.d.id < n

theorem DW.Lt.mono {x : DW} {n m : Nat} (h : x.Lt n) (l : n ≤ m) : x.Lt m :=
  ⟨Nat.lt_of_lt_of_le h.a l, Nat.lt_of_lt_of_le h.b l, Nat.lt_of_lt_of_le h.c l, Nat.lt_of_lt_of_le h.d l⟩

def hashD (x y : DW) : SemM DW := do
  let h ← hash8W x.a x.b x.c x.d y.a y.b y.c y.d
  pure ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

def readD (p : W .u64) : SemM DW := do
  let h ← hashReadW p.toHashPtr
  pure ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

def allocD (x : DW) : SemM (W .hashPtr) := hashAllocW x.a x.b x.c x.d

/-- One test of the four words together: a test and its trap are five words of a lane, an `or` is one. -/
def sameD (x y : DW) : SemM Unit := do
  let a ← xorW x.a y.a
  let b ← xorW x.b y.b
  let c ← xorW x.c y.c
  let d ← xorW x.d y.d
  let e ← a ||w b
  let f ← c ||w d
  let o ← e ||w f
  let z ← constW 0#64
  requireEqW o z

def muxD (c : W .mask) (x y : DW) : SemM DW := do
  let a ← muxW c x.a y.a
  let b ← muxW c x.b y.b
  let d ← muxW c x.c y.c
  let e ← muxW c x.d y.d
  pure ⟨a, b, d, e⟩

def chainM (x : DW) : List DW → SemM DW
  | [] => pure x
  | y :: l => do
    let h ← hashD x y
    chainM h l

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem hashD_bwp (hs : IsComp H Q sponge) {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (hashD x y) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = H (x.v V) (y.v V) ∧ Q (x.v V) (y.v V))) := by
  unfold hashD
  refine (bwp_hash8W hx.a hx.b hx.c hx.d hy.a hy.b hy.c hy.d).step ?_
  intro o n₁ _ _ ⟨l, h1, h2, h3, h4, hv⟩
  exact .pure fun _ _ _ => ⟨Nat.le_of_lt l, ⟨h1, h2, h3, h4⟩, fun t => hs (x.v V) (y.v V) (DW.v V ⟨_, _, _, _⟩) (hv t)⟩

theorem readD_bwp {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readD p) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = recAt mem (V p.id))) := by
  unfold readD
  refine (bwp_hashReadW (p := p.toHashPtr) hp).step ?_
  intro o n₁ _ _ ⟨l, h1, h2, h3, h4, hv, _⟩
  refine .pure fun _ _ _ => ⟨Nat.le_of_lt l, ⟨h1, h2, h3, h4⟩, fun t => ?_⟩
  obtain ⟨a, b, c, d⟩ := hv t
  exact Dg.ext a b c d

theorem allocD_bwp {x : DW} (hx : x.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (allocD x) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (gVal = true → recAt mem (V o.id) = x.v V)) := by
  refine (bwp_hashAllocW hx.a hx.b hx.c hx.d).weaken ?_
  intro o n₁ _ _ ⟨l, h, hv, _⟩
  refine ⟨Nat.le_of_lt l, h, fun t => ?_⟩
  obtain ⟨a, b⟩ := hv t
  simp only [recAt, a, b]; rfl

theorem sameD_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (sameD x y) (fun _ n' _ => n ≤ n' ∧ (gVal = true → x.v V = y.v V)) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold sameD
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro a _ _ _ ⟨_, _, _, ha⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro b _ _ _ ⟨_, _, _, hb⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro c _ _ _ ⟨_, _, _, hc⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro d _ _ _ ⟨_, _, _, hd⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro e _ _ _ ⟨_, _, _, he⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro f _ _ _ ⟨_, _, _, hf⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o _ _ _ ⟨_, _, _, ho⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z _ _ _ ⟨_, _, _, hz⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, h⟩
  refine ⟨by omega, fun t => ?_⟩
  have h := h t
  rw [ho, he, hf, hz, ha, hb, hc, hd, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  exact Dg.ext (BitVec.xor_eq_zero_iff.1 h₁) (BitVec.xor_eq_zero_iff.1 h₂) (BitVec.xor_eq_zero_iff.1 h₃) (BitVec.xor_eq_zero_iff.1 h₄)

theorem muxD_bwp {c : W .mask} {x y : DW} (hc : c.id < n) (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (muxD c x y) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      o.v V = if (V c.id).getLsbD 0 then x.v V else y.v V) := by
  unfold muxD
  refine (SemBWP.of_semWP (wp_muxW hc hx.a hy.a)).step ?_
  intro _ n₁ _ l₁ ⟨_, b₁, _, h₁⟩
  refine (SemBWP.of_semWP (wp_muxW (Nat.lt_of_lt_of_le hc l₁) (hx.mono l₁).b (hy.mono l₁).b)).step ?_
  intro _ n₂ _ l₂ ⟨_, b₂, _, h₂⟩
  have m₂ := Nat.le_trans l₁ l₂
  refine (SemBWP.of_semWP (wp_muxW (Nat.lt_of_lt_of_le hc m₂) (hx.mono m₂).c (hy.mono m₂).c)).step ?_
  intro _ n₃ _ l₃ ⟨_, b₃, _, h₃⟩
  have m₃ := Nat.le_trans m₂ l₃
  refine (SemBWP.of_semWP (wp_muxW (Nat.lt_of_lt_of_le hc m₃) (hx.mono m₃).d (hy.mono m₃).d)).step ?_
  intro _ n₄ _ l₄ ⟨_, b₄, _, h₄⟩
  refine .pure fun _ _ _ => ⟨Nat.le_trans m₃ l₄, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, b₄⟩, ?_⟩
  simp only [DW.v, h₁, h₂, h₃, h₄]
  split <;> rfl

theorem chainM_bwp (hs : IsComp H Q sponge) : ∀ (l : List DW) {x : DW} {n : Nat} {es : ESt}, x.Lt n → (∀ y ∈ l, y.Lt n) →
    SemBWP mem sponge CallOk V g gVal n es (chainM x l) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = chainFrom H (x.v V) (l.map (DW.v V)) ∧ ChainIn H Q (x.v V) (l.map (DW.v V))))
  | [], x, n, es, hx, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, hx, fun _ => ⟨rfl, trivial⟩⟩
  | y :: l, x, n, es, hx, hl => by
    unfold chainM
    refine (hashD_bwp hs hx (hl y List.mem_cons_self)).step ?_
    intro o n₁ _ _ ⟨l₁, ho, hv⟩
    refine (chainM_bwp hs l ho fun z hz => (hl z (List.mem_cons_of_mem _ hz)).mono l₁).weaken ?_
    intro r n₂ _ _ ⟨l₂, hr, hw⟩
    refine ⟨Nat.le_trans l₁ l₂, hr, fun t => ?_⟩
    obtain ⟨e, q⟩ := hv t
    obtain ⟨e', q'⟩ := hw t
    rw [e] at e' q'
    exact ⟨e', q, q'⟩

/-! ## Amounts -/

/-- The word is a signed amount of less than `lim`. -/
def Small (x : Word) : Prop := (x + 0x4000000000000000#64).toNat < 2 ^ 63

/-- Require it. -/
def smallM (x : W .u64) : SemM Unit := do
  let k ← constW 0x4000000000000000#64
  let s ← x +w k
  let b ← constW 0x8000000000000000#64
  requireLtW s b

theorem smallM_bwp {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (smallM x) (fun _ n' _ => n ≤ n' ∧ (gVal = true → Small (V x.id))) := by
  unfold smallM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k n₁ _ l₁ ⟨_, bk, _, hk⟩
  refine (SemBWP.of_semWP (wp_addW (Nat.lt_of_lt_of_le hx l₁) bk)).step ?_
  intro s n₂ _ l₂ ⟨_, bs, _, hv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro b n₃ _ l₃ ⟨_, bb, _, hb⟩
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le bs l₃) bb)).weaken ?_
  intro _ n₄ _ l₄ ⟨_, _, h⟩
  refine ⟨by omega, fun t => ?_⟩
  have h := h t
  rw [hv, hk, hb] at h
  exact h

/-- Require an unsigned amount below `lim`. -/
def amountM (x : W .u64) : SemM Unit := do
  let b ← constW 0x4000000000000000#64
  requireLtW x b

theorem amountM_bwp {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (amountM x) (fun _ n' _ => n ≤ n' ∧ (gVal = true → (V x.id).toNat < lim)) := by
  unfold amountM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro b n₁ _ l₁ ⟨_, bb, _, hb⟩
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le hx l₁) bb)).weaken ?_
  intro _ n₂ _ l₂ ⟨_, _, h⟩
  refine ⟨by omega, fun t => ?_⟩
  have h := h t
  rw [hb] at h
  exact h

end

theorem small_iff {x : Word} : Small x ↔ (x.toNat + 4611686018427387904) % 18446744073709551616 < 9223372036854775808 := by
  unfold Small
  rw [BitVec.toNat_add]
  exact Iff.rfl

/-- Signed amounts add without wrapping. -/
theorem small_add {x y : Word} (hx : Small x) (hy : Small y) : (x + y).toInt = x.toInt + y.toInt := by
  rw [small_iff] at hx hy
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add]
  have := x.isLt; have := y.isLt
  split <;> split <;> split <;> omega

theorem lt_lim {x : Word} (h : x.toNat < lim) : x.toNat < 4611686018427387904 := h

theorem small_of_lt {x : Word} (h : x.toNat < lim) : Small x := by
  have := lt_lim h
  rw [small_iff]; omega

theorem toInt_of_lt {x : Word} (h : x.toNat < lim) : x.toInt = (x.toNat : Int) := by
  have := lt_lim h
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]

/-- An amount and a signed change whose sum is an amount: nothing went below zero. -/
theorem amount_add {x y : Word} (hx : x.toNat < lim) (hy : Small y) (h : (x + y).toNat < lim) :
    ((x + y).toNat : Int) = x.toNat + y.toInt := by
  rw [← toInt_of_lt h, small_add (small_of_lt hx) hy, toInt_of_lt hx]

theorem ofInt_toNat {x : Word} : BitVec.ofInt 64 (x.toNat : Int) = x := by simp

theorem ofInt_nat (n : Nat) : BitVec.ofInt 64 (n : Int) = w64 n := by simp [w64]

theorem w64_toNat {n : Nat} (h : n < 2 ^ 64) : (w64 n).toNat = n := by simp [w64]; omega

#assert_std_axioms hashD_bwp readD_bwp allocD_bwp sameD_bwp muxD_bwp chainM_bwp smallM_bwp amountM_bwp small_add

end PanZk.Zkvm.SolanaSquared.Book
