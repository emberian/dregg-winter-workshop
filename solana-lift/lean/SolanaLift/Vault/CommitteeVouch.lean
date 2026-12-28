-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.HeaderBranch
import SolanaLift.Vault.StakersCertify
import SolanaLift.Vault.SettledHistory

/-!
# Roster and quorum checks of the full vault

Extract the roster hash, the Ed25519 instruction and a list of distinct
roster indices whose key and message occur in that instruction. This
describes bytes in the instructions sysvar. Signature validity and
the signing policy of an honest seat are separate obligations.
-/

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Life SealedQueue
open SolanaLift.Vault.Stakers (Ed25519At entryWord b1_small b2_small key_held in_load in_dg in_word
  Low later later_low to_later sum_ld bytes_same dg_same live_ok val2 toNat_sub called_keeps)
open PanZk.Zkvm.SolanaSquared.Book (Asked Dg)

set_option autoImplicit false

section Helpers

variable {S : Runtime} {fs : List Stm} {n d : Nat} {g m m' : GuestMem}

/-- The heap after the walk, excluding `xVault` (`own + 32`). -/
def laterNoVault : List (Nat × Nat) := [(slices, xVault - slices), (xVault + 8, input - (xVault + 8))]

theorem to_laterNoVault {W : List (Nat × Nat)} (K : Keeps W m m')
    (h : ∀ x ∈ W, slices ≤ x.1 ∧ x.1 + x.2 ≤ input ∧ (x.1 + x.2 ≤ xVault ∨ xVault + 8 ≤ x.1)) :
    Keeps laterNoVault m m' :=
  K.widen fun x hx => by
    obtain ⟨h1, h2, h3 | h3⟩ := h x hx
    · exact ⟨(slices, xVault - slices), by simp [laterNoVault], h1, by
        rw [show slices + (xVault - slices) = xVault from by decide]; exact h3⟩
    · exact ⟨(xVault + 8, input - (xVault + 8)), by simp [laterNoVault], h3, by
        rw [show xVault + 8 + (input - (xVault + 8)) = input from by decide]; exact h2⟩

theorem laterNoVault_to_later (K : Keeps laterNoVault m m') : Keeps later m m' :=
  to_later K (by decide)

theorem laterNoVault_xVault (F : Flat m) (K : Keeps laterNoVault m m') : wd m' xVault = wd m xVault :=
  K.wd F (by decide) (by decide)

/-- A statement whose static footprint lies entirely in `laterNoVault` (`[slices, input) \ xVault`). -/
def inLaterNoVault (s : Stm) : Bool :=
  match s.foot with
  | some W => W.all fun w => decide (slices ≤ w.1 ∧ w.1 + w.2 ≤ input ∧ (w.1 + w.2 ≤ xVault ∨ xVault + 8 ≤ w.1))
  | none => false

theorem inLaterNoVault_keeps (T : Tidy S) {s : Stm} (h : inLaterNoVault s = true) (F : Flat m)
    (e : s.eval S fs (n + 1) d m = .ok m') : Keeps laterNoVault m m' := by
  unfold inLaterNoVault at h
  cases hf : s.foot with
  | none => rw [hf] at h; cases h
  | some W =>
    rw [hf] at h
    exact to_laterNoVault (foot_keeps T (n + 1) d s W hf m m' F e) fun w hw =>
      of_decide_eq_true (List.all_eq_true.mp h w hw)

/-- A statement whose static footprint lies entirely in `later` (`[slices, input)`). -/
def inLater (s : Stm) : Bool :=
  match s.foot with
  | some W => W.all fun w => decide (slices ≤ w.1 ∧ w.1 + w.2 ≤ input)
  | none => false

theorem inLater_keeps (T : Tidy S) {s : Stm} (h : inLater s = true) (F : Flat m)
    (e : s.eval S fs (n + 1) d m = .ok m') : Keeps later m m' := by
  unfold inLater at h
  cases hf : s.foot with
  | none => rw [hf] at h; cases h
  | some W =>
    rw [hf] at h
    exact to_later (foot_keeps T (n + 1) d s W hf m m' F e) fun w hw =>
      of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem b4_small (F : Flat g) {a x : UInt64} (h : g.load .b4 a = some x) : x.toNat < 2 ^ 32 := by
  rw [(load_some F h).2]
  show (UInt32.toUInt64 _).toNat < _
  rw [UInt32.toNat_toUInt64]
  exact UInt32.toNat_lt _

/-- Words from the account walk (`heap .. slices`) survive every `Keeps later` write. -/
theorem later_wk {u : GuestMem} (F : Flat g) (K : Keeps later g u) {q : Nat} {x : UInt64}
    (hq : q + 8 ≤ slices) (e : wd g q = some x) : wd u q = some x :=
  have sl : slices = 12884902192 := rfl
  (K.wd F (by omega) fun w hw => by cases List.mem_singleton.1 hw; exact .inl hq).trans e

theorem later_input_load {u : GuestMem} (F : Flat g) (K : Keeps later g u) {q : Nat}
    (hq : input ≤ q ∧ q < 2 ^ 42) (w : MemWidth) : u.load w (.ofNat q) = g.load w (.ofNat q) :=
  in_load K F later_low hq w

theorem later_input_dg {u : GuestMem} (K : Keeps later g u) {q : Nat}
    (hq : input ≤ q ∧ q < 2 ^ 42) : dgOf u (.ofNat q) = dgOf g (.ofNat q) :=
  in_dg K later_low hq

theorem later_input_bytes {u : GuestMem} (K : Keeps later g u) {q len : Nat}
    (hq : input ≤ q ∧ q + len < 2 ^ 42) : bytesAt u (.ofNat q) len = bytesAt g (.ofNat q) len :=
  K.bytes (by rw [lit_toNat (by omega)]; exact later_low.off hq.1) (by rw [lit_toNat (by omega)]; omega)

/-- Copy 32 bytes between disjoint addresses `< 2^41`. -/
theorem copy32_heap {out src : Nat} (F : Flat m)
    (hout : out + 32 < 2 ^ 41) (hsrc : src + 32 < 2 ^ 41)
    (hdisj : src + 32 ≤ out ∨ out + 32 ≤ src)
    (h : (copy 32 (lit out) (lit src)).eval S fs (n + 1) d m = .ok m') :
    dgOf m' (.ofNat out) = dgOf m (.ofNat src) ∧ Keeps [(out, 32)] m m' := by
  rw [copy32] at h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have one : ∀ {x y : GuestMem} (i : Nat), i < 4 → Keeps [(out, 32)] m x →
      (Stm.st .b8 (lit out) (0 + 8 * i) (.ld .b8 (lit src) (0 + 8 * i))).eval S fs (n + 1) d x = .ok y →
      wAt y (.ofNat out + .ofNat (8 * i)) = wAt m (.ofNat src + .ofNat (8 * i)) ∧ Keeps [(out + 8 * i, 8)] x y :=
    fun {x y} i hi kx e' => by
      obtain ⟨v, hv, l, k⟩ := put_ok kx.flat e'
      rw [off_nat (by omega), ofNat_add, Nat.zero_add] at l k
      rw [lit_toNat (by omega)] at k
      refine ⟨?_, k⟩
      have hv : x.load .b8 (.ofNat (src + 8 * i)) = some v := by
        change x.load .b8 (.ofNat src + off (.ofNat (0 + 8 * i))) = some v at hv
        rwa [ofNat_off _ (by omega), Nat.zero_add] at hv
      rw [kx.load F fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; simp only [size]; omega] at hv
      rw [ofNat_add, ofNat_add, wAt_load k.flat l, wAt_load F hv]
  have wide : ∀ {x y : GuestMem} {i : Nat}, i < 4 → Keeps [(out + 8 * i, 8)] x y → Keeps [(out, 32)] x y :=
    fun hi k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
  obtain ⟨a0, k0⟩ := one 0 (by decide) (.refl F) h1
  have K0 := wide (by decide) k0
  obtain ⟨a1, k1⟩ := one 1 (by decide) K0 h2
  have K1 := K0.trans (wide (by decide) k1)
  obtain ⟨a2, k2⟩ := one 2 (by decide) K1 h3
  have K2 := K1.trans (wide (by decide) k2)
  obtain ⟨a3, k3⟩ := one 3 (by decide) K2 h4
  refine ⟨?_, K2.trans (wide (by decide) k3)⟩
  have still : ∀ {x y : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Keeps [(out + 8 * j, 8)] x y →
      wAt y (.ofNat out + .ofNat (8 * i)) = wAt x (.ofNat out + .ofNat (8 * i)) := fun {x y i j} hi hj ne k => by
    have := k.bytes (a := .ofNat out + .ofNat (8 * i)) (n := 8)
      (fun w hw => by cases List.mem_singleton.1 hw; rw [ofNat_add, lit_toNat (by omega)]; dsimp only; omega)
      (by rw [ofNat_add, lit_toNat (by omega)]; omega)
    rw [bytes_word, bytes_word] at this; exact leB_inj this
  refine Life.dg4_congr fun i hi => ?_
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [still (by decide) (by decide) (by decide) k3, still (by decide) (by decide) (by decide) k2,
      still (by decide) (by decide) (by decide) k1]; exact a0
  · rw [still (by decide) (by decide) (by decide) k3, still (by decide) (by decide) (by decide) k2]; exact a1
  · rw [still (by decide) (by decide) (by decide) k3]; exact a2
  · exact a3

/-- Evaluating `same r 32 a b oa ob` when `a` and `b` point to `pa`, `pb`. -/
theorem same32_dg {r oa ob pa pb : Nat} {a b : E} (F : Flat m)
    (ha : a.val m = some (.ofNat pa)) (hb : b.val m = some (.ofNat pb))
    (_hpa : pa + oa + 32 < 2 ^ 42) (_hpb : pb + ob + 32 < 2 ^ 42)
    (hoa : oa + 32 < 32768) (hob : ob + 32 < 32768)
    (h : (same r 32 a b oa ob).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ dgOf m (.ofNat (pa + oa)) = dgOf m (.ofNat (pb + ob)) := by
  obtain ⟨eu, ws⟩ := same_words h
  refine ⟨eu, Stakers.dg_same fun j hj => ?_⟩
  obtain ⟨x, a1, a2⟩ := ws j hj
  have ld1 : (w8 a (oa + 8 * j)).val m = m.load .b8 (.ofNat (pa + oa + 8 * j)) := by
    show (a.val m).bind (fun y => m.load .b8 (y + off (.ofNat (oa + 8 * j)))) = _
    rw [ha, Option.bind_some, ofNat_off _ (by omega), Nat.add_assoc]
  have ld2 : (w8 b (ob + 8 * j)).val m = m.load .b8 (.ofNat (pb + ob + 8 * j)) := by
    show (b.val m).bind (fun y => m.load .b8 (y + off (.ofNat (ob + 8 * j)))) = _
    rw [hb, Option.bind_some, ofNat_off _ (by omega), Nat.add_assoc]
  rw [ld1] at a1; rw [ld2] at a2
  rw [wAt_load F a1, wAt_load F a2]

/-- Evaluating `owned r a` extracts `(Acc.mk g pa).own (progOf g D l)`. -/
theorem owned_acc {r pa D l : Nat} {a : E} (F : Flat g) (K : Keeps later g m)
    (hpa : input ≤ pa ∧ pa < 2 ^ 41) (hD : input ≤ D ∧ D + l < 2 ^ 41)
    (hp : wd m idAt = some (.ofNat (D + l))) (ha : a.val m = some (.ofNat pa))
    (h : (owned r a).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ (Acc.mk g pa).own (progOf g D l) := by
  obtain ⟨eu, ws⟩ := same_words h
  refine ⟨eu, ?_⟩
  have each : ∀ j, j < 4 → ∃ x, wd g (pa + (aOwner + 8 * j)) = some x ∧ wd g (D + l + 8 * j) = some x := fun j hj => by
    obtain ⟨x, a1, a2⟩ := ws j hj
    have ld1 : (w8 a (aOwner + 8 * j)).val m = m.load .b8 (.ofNat (pa + (aOwner + 8 * j))) := by
      show (a.val m).bind (fun y => m.load .b8 (y + off (.ofNat (aOwner + 8 * j)))) = _
      rw [ha, Option.bind_some, ofNat_off _ (by have : aOwner = 40 := rfl; omega)]
    have ld2 : (w8 pid (0 + 8 * j)).val m = m.load .b8 (.ofNat (D + l + 8 * j)) := by
      show (pid.val m).bind (fun y => m.load .b8 (y + off (.ofNat (0 + 8 * j)))) = _
      rw [show pid = at_ idAt from rfl, at_val, hp, Option.bind_some, ofNat_off _ (by omega), Nat.zero_add]
    rw [ld1, later_input_load F K (by have : aOwner = 40 := rfl; omega)] at a1
    rw [ld2, later_input_load F K (by omega)] at a2
    exact ⟨x, a1, a2⟩
  have ch : ∀ j, ∃ x, j < 4 → wd g (pa + (aOwner + 8 * j)) = some x ∧ wd g (D + l + 8 * j) = some x := fun j => by
    by_cases q : j < 4
    · obtain ⟨x, hx⟩ := each j q; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun z => absurd z q⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice ch
  refine ⟨f, fun j hj => (hf j hj).1, (dgOf_load F fun j hj => ?_).symm⟩
  rw [← UInt64.ofNat_add]
  exact (hf j hj).2

/-- `allZero` writes nothing and leaves `m' = m`. -/
theorem allZero_same {r k o : Nat} {a : E}
    (h : (allZero r k a o).eval S fs (n + 1) d m = .ok m') : m' = m := by
  have go : ∀ (l : List (MemWidth × Nat)) {u u' : GuestMem},
      (Stm.all (l.map fun (w, i) => must r (Kit.eq (.ld w a (o + i)) 0))).eval S fs (n + 1) d u = .ok u' →
      u' = u := fun l => by
    induction l with
    | nil => intro _ _ h; cases h; rfl
    | cons x l ih =>
      intro u u' h
      cases l with
      | nil => exact (must_ok h).2
      | cons y l =>
        obtain ⟨u1, h1, h2⟩ := Res.bind_ok h
        rw [(must_ok h1).2] at h2
        exact ih h2
  exact go (pieces k) h

/-- `noBody` reads only from the account in input, so `Keeps later` preserves its value. -/
theorem noBody_later {a o : Nat} (F : Flat g) (K : Keeps later g m)
    (ha : input ≤ a ∧ a < 2 ^ 41) (ho : o + bodyLen < 32768)
    (hv : wd m xVault = some (.ofNat a)) :
    (noBody vault o).val m = (noBody (lit a) o).val g := by
  have step : ∀ (ps : List (MemWidth × Nat)) (acc1 acc2 : E),
      acc1.val m = acc2.val g →
      (∀ p ∈ ps, p.2 + size p.1 ≤ bodyLen) →
      ((ps.map fun (w, i) => E.ld w vault (o + i)).foldl (.bin .or) acc1).val m =
      ((ps.map fun (w, i) => E.ld w (lit a) (o + i)).foldl (.bin .or) acc2).val g := by
    intro ps
    induction ps with
    | nil => intro _ _ h _; exact h
    | cons p ps ih =>
      intro acc1 acc2 h hp
      simp only [List.map_cons, List.foldl_cons]
      apply ih _ _ _ fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have hfit := hp p List.mem_cons_self
      have hld : (E.ld p.1 vault (o + p.2)).val m = (E.ld p.1 (lit a) (o + p.2)).val g := by
        show ((at_ xVault).val m).bind (fun y => m.load p.1 (y + off (.ofNat (o + p.2)))) =
          g.load p.1 (.ofNat a + off (.ofNat (o + p.2)))
        rw [at_val, hv, Option.bind_some, ofNat_off _ (by omega)]
        exact later_input_load F K (by omega) p.1
      rw [E.bin_val (by decide), E.bin_val (by decide), h, hld]
  exact step (pieces bodyLen) 0 0 rfl (by decide)

end Helpers

/-! ## Popcount and bitmask lemmas for `SealedQueue.vouchedBy` -/

section Popcount

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => x % 2 + popcountAux k (x / 2)

theorem popcountAux_eq_filter : ∀ (k x : Nat),
    popcountAux k x = ((List.range k).filter fun j => decide (x / 2 ^ j % 2 = 1)).length
  | 0, _ => rfl
  | k + 1, x => by
    rw [popcountAux, popcountAux_eq_filter k (x / 2)]
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
      List.range_succ_eq_map
    rw [hrange, List.filter_cons, List.filter_map]
    have hfn : ((fun j => decide (x / 2 ^ j % 2 = 1)) ∘ (· + 1)) =
        fun j => decide (x / 2 / 2 ^ j % 2 = 1) := by
      funext j
      simp only [Function.comp_apply, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.div_div_eq_div_mul]
    rw [hfn]
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h0 | h1
    · simp [h0, List.length_map]
    · simp [h1, List.length_map]; omega

theorem popcountAux_zero : ∀ k, popcountAux k 0 = 0
  | 0 => rfl
  | k + 1 => by simp [popcountAux, popcountAux_zero k]

theorem popcountAux_le : ∀ k x, popcountAux k x ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, x => by
    have := popcountAux_le k (x / 2)
    unfold popcountAux; omega

theorem popcountAux_step {k x : Nat} (hx : x < 2 ^ k) :
    popcountAux k x = x % 2 + popcountAux k (x / 2) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst this; rfl
  | succ k ih =>
    simp only [popcountAux]
    have hx' : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
    have h1 := ih hx'
    omega

theorem bit_lor_pow2 {a : UInt64} {j k : Nat} (hj : j < 64) (_hk : k < 64)
    (h : (a ||| UInt64.ofNat (2 ^ j)).toNat / 2 ^ k % 2 = 1) :
    k = j ∨ a.toNat / 2 ^ k % 2 = 1 := by
  have h2j : (UInt64.ofNat (2 ^ j)).toNat = 2 ^ j :=
    lit_toNat (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hj) (by decide))
  have htb : (a.toNat ||| 2 ^ j).testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rw [UInt64.toNat_or, h2j] at h
    exact decide_eq_true h
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at htb
  rcases htb with ha | heq
  · right
    rw [Nat.testBit_eq_decide_div_mod_eq] at ha
    exact of_decide_eq_true ha
  · left
    exact (beq_iff_eq.mp heq).symm

/-- Pigeonhole over a `Nodup` list of committee indices `< n`: if `q ≤ signed.length`,
at most `f` seats in `0..n-1` are faulty, and `f < q`, then at least one honest seat signed. -/
theorem committee_quorum_has_honest {n f q : Nat} {signed : List Nat} {off : Nat → Bool}
    (nd : signed.Nodup) (enough : q ≤ signed.length) (inRange : ∀ j ∈ signed, j < n)
    (faults : (List.range n).countP off ≤ f) (hlt : f < q) :
    ∃ j ∈ signed, j < n ∧ off j = false :=
  Classical.byContradiction fun hall => by
    have hsub : ∀ j ∈ signed, j ∈ (List.range n).filter off := fun j hj => by
      have hltj := inRange j hj
      have htrue : off j = true := by
        cases ho : off j with
        | true => rfl
        | false => exact absurd ⟨j, hj, hltj, ho⟩ hall
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hltj, htrue⟩
    have hle : signed.length ≤ ((List.range n).filter off).length := by
      have hlen : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁
        induction l₁ with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a l₁ ih =>
          intro l₂ hnd hsub'
          rw [List.nodup_cons] at hnd
          have ha : a ∈ l₂ := hsub' a List.mem_cons_self
          have hsub2 : ∀ x ∈ l₁, x ∈ l₂.erase a := fun x hx =>
            List.mem_erase_of_ne (fun e => by subst e; exact hnd.1 hx) |>.mpr (hsub' x (List.mem_cons_of_mem _ hx))
          have h1 := ih (l₂.erase a) hnd.2 hsub2
          have h2 : (l₂.erase a).length + 1 = l₂.length := by
            rw [List.length_erase_of_mem ha]
            exact Nat.sub_add_cancel (List.length_pos_of_mem ha)
          simp only [List.length_cons]; omega
      exact hlen signed ((List.range n).filter off) nd hsub
    rw [← List.countP_eq_length_filter] at hle
    omega

end Popcount

/-! ## `Life.soundNumbers` -/

/-- A vault's committee counts `(n, f, q)` satisfy `q ≤ n`, `n ≤ 64`, and `n + f < 2 * q`. -/
structure SoundCommittee (g : GuestMem) (v : Nat) (n f q : UInt64) : Prop where
  readN : g.load .b4 (.ofNat (v + (aData + vCommittee + 104))) = some n
  readF : g.load .b4 (.ofNat (v + (aData + vCommittee + 108))) = some f
  readQ : g.load .b4 (.ofNat (v + (aData + vCommittee + 112))) = some q
  le64 : n.toNat ≤ 64
  qLeN : q.toNat ≤ n.toNat
  quorum : n.toNat + f.toNat < 2 * q.toNat

theorem SoundCommittee.f_lt_q {g : GuestMem} {v : Nat} {n f q : UInt64} (c : SoundCommittee g v n f q) :
    f.toNat < q.toNat := by
  have := c.qLeN; have := c.quorum; omega

theorem SoundCommittee.q_pos {g : GuestMem} {v : Nat} {n f q : UInt64} (c : SoundCommittee g v n f q) :
    0 < q.toNat := by
  have := c.f_lt_q; omega

theorem soundNumbers_ok {S : Runtime} {fs : List Stm} {n d r pa o : Nat} {a : E} {none_ : List Test}
    {m m' : GuestMem} (F : Flat m) (ha : a.val m = some (.ofNat pa)) (ho : o + 116 < 32768)
    (hnone : ∀ t ∈ none_, t.val m ≠ some true)
    (h : (soundNumbers r a o none_).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ ∃ vn vf vq : UInt64,
      m.load .b4 (.ofNat (pa + (o + 104))) = some vn ∧
      m.load .b4 (.ofNat (pa + (o + 108))) = some vf ∧
      m.load .b4 (.ofNat (pa + (o + 112))) = some vq ∧
      vn.toNat ≤ 64 ∧ vq.toNat ≤ vn.toNat ∧ vn.toNat + vf.toNat < 2 * vq.toNat := by
  obtain ⟨u1, h1, h⟩ := Res.bind_ok h
  have e1 := Stakers.foot_keeps_nothing h1; rw [e1] at h
  obtain ⟨t1, ht1, tv1⟩ := need_held h1
  rcases List.mem_cons.mp ht1 with rfl | ht1'
  · obtain ⟨u2, h2, h3⟩ := Res.bind_ok h
    have e2 := Stakers.foot_keeps_nothing h2; rw [e2] at h3
    obtain ⟨t2, ht2, tv2⟩ := need_held h2
    rcases List.mem_cons.mp ht2 with rfl | ht2'
    · obtain ⟨t3, e3⟩ := must_ok h3
      have ld4 : ∀ k, k ≤ 112 → (w4 a (o + k)).val m = m.load .b4 (.ofNat (pa + (o + k))) := fun k hk => by
        show (a.val m).bind (fun y => m.load .b4 (y + off (.ofNat (o + k)))) = _
        rw [ha, Option.bind_some, ofNat_off _ (by omega)]
      obtain ⟨vq, vn, hq, hn, hle1⟩ := le_held tv1
      rw [ld4 112 (by decide)] at hq; rw [ld4 104 (by decide)] at hn
      obtain ⟨vn2, v64, hn2, h64, hle3⟩ := le_held t3
      rw [ld4 104 (by decide)] at hn2
      cases hn.symm.trans hn2; cases h64
      have h64n : vn.toNat ≤ 64 := hle3
      obtain ⟨xnf, xqq, hnf, hqq, hlt2⟩ := lt_held tv2
      obtain ⟨vn3, vf, hn3, hf, rfl⟩ := E.bin_some hnf
      rw [ld4 104 (by decide)] at hn3; rw [ld4 108 (by decide)] at hf
      cases hn.symm.trans hn3
      obtain ⟨vq2, vq3, hq2, hq3, rfl⟩ := E.bin_some hqq
      rw [ld4 112 (by decide)] at hq2 hq3
      cases hq.symm.trans hq2; cases hq.symm.trans hq3
      have hfb := b4_small F hf
      have hqb := b4_small F hq
      have hnb := b4_small F hn
      have hlt2' : (vn + vf).toNat < (vq + vq).toNat := hlt2
      rw [UInt64.toNat_add, UInt64.toNat_add,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt2'
      exact ⟨e3, vn, vf, vq, hn, hf, hq, h64n, hle1, by omega⟩
    · exact absurd tv2 (hnone t2 ht2')
  · exact absurd tv1 (hnone t1 ht1')

/-! ## `SealedQueue.vouchedBy` soundness -/

/-- One signature entry at `e` in an `Ed25519SigVerify` instruction (data at `w`, length `len`)
names the exact message `msg` under the 32-byte public key at `keyAddr`. -/
structure CommitteeSigned (g : GuestMem) (w len e keyAddr : Nat) (msg : List UInt8) : Prop where
  here : entryWord g e 1 = 0xffff ∧ entryWord g e 3 = 0xffff ∧ entryWord g e 6 = 0xffff
  bounds : entryWord g e 2 + 32 ≤ len ∧ entryWord g e 4 + entryWord g e 5 ≤ len
  key : dgOf g (.ofNat (w + entryWord g e 2)) = dgOf g (.ofNat keyAddr)
  long : entryWord g e 5 = msg.length
  said : bytesAt g (.ofNat (w + entryWord g e 4)) msg.length = msg

/-- **What `SealedQueue.vouchedBy` establishes**: the `n` keys at `holders` hash under `tag` to
`vault[root]`, and an `Ed25519SigVerify` instruction in `sys` contains records matching `msg` for at
least `t` distinct roster indices `k < n`. -/
structure Vouched (K : List UInt8 → Nat → UInt64) (g : GuestMem)
    (vault sys holders D : Nat) (tag : String) (sigIxOff n t root : Nat) (msg : List UInt8) : Prop where
  rosterHash : K4 K (tagB tag ++ bytesAt g (.ofNat holders) (32 * n)) = dgOf g (.ofNat (vault + root))
  ed : ∃ sigIx w wLen N,
    g.load .b1 (.ofNat (D + sigIxOff)) = some (.ofNat sigIx) ∧
    Ed25519At g sys sigIx w wLen N ∧
    ∃ signed : List Nat, signed.Nodup ∧ t ≤ signed.length ∧
      ∀ k ∈ signed, k < n ∧ ∃ e, e < N ∧ CommitteeSigned g w wLen (w + 2 + 14 * e) (holders + 32 * k) msg

section VouchedByProof

variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {n d : Nat} {g m m' : GuestMem}

private def rosterBody : Stm :=
  let o2 : E := w2 (at_ wEntry) (2 * 2)
  let d (j : Nat) : E := .bin .xor (w8 (at_ wData + o2) (8 * j)) (w8 (at_ wKey) (8 * j))
  .all [
    .unless (Kit.ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <|
      .unless (Kit.ne (at_ wFound) 0) <| put wFound (.bin .lsh 1 (at_ wK)),
    put wK (at_ wK + 1), put wKey (at_ wKey + 32)]

private def rosterW : List (Nat × Nat) := [(wKey, 24)]
private theorem rosterW_low : Low rosterW := by decide

private structure RosterScan (g m : GuestMem) (w o2 holders N k : Nat) : Prop where
  keeps : Keeps rosterW g m
  idx : wd m wK = some (.ofNat k)
  keyPtr : wd m wKey = some (.ofNat (holders + 32 * k))
  found : ∃ f, wd m wFound = some f ∧
    (f = 0 ∨ ∃ j, j < k ∧ j < 64 ∧ f = .ofNat (2 ^ j) ∧
      dgOf g (.ofNat (w + o2)) = dgOf g (.ofNat (holders + 32 * j)))

private theorem roster_step {w o2 holders N k : Nat} (F : Flat g)
    (hw : wd g wData = some (.ofNat w))
    (ho2 : ∀ u, Keeps rosterW g u → (w2 (at_ wEntry) (2 * 2)).val u = some (.ofNat o2))
    (rw_ : input ≤ w ∧ w + o2 + 32 < 2 ^ 42) (rh : input ≤ holders ∧ holders + 32 * N < 2 ^ 42)
    (hN : N ≤ 64) (hk : k < N)
    (I : RosterScan g m w o2 holders N k)
    (h : rosterBody.eval S statements (n + 1) d m = .ok m') :
    RosterScan g m' w o2 holders N (k + 1) := by
  have Fm := I.keeps.flat
  obtain ⟨f, hf, hfinv⟩ := I.found
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨m2, h2, h3⟩ := Res.bind_ok h
  have mw : wd m wData = some (.ofNat w) := (I.keeps.wd F (by decide) (by decide)).trans hw
  have inR : ∀ {p : Nat}, wKey ≤ p ∧ p + 8 ≤ wKey + 24 → ∀ x ∈ [(p, 8)],
      ∃ v ∈ rosterW, v.1 ≤ x.1 ∧ x.1 + x.2 ≤ v.1 + v.2 := fun a x hx => by
    cases List.mem_singleton.1 hx; exact ⟨(wKey, 24), by simp [rosterW], a⟩
  have hstep1 : Keeps [(wFound, 8)] m m1 ∧ ∃ f1, wd m1 wFound = some f1 ∧
      (f1 = 0 ∨ ∃ j, j < k + 1 ∧ j < 64 ∧ f1 = .ofNat (2 ^ j) ∧
        dgOf g (.ofNat (w + o2)) = dgOf g (.ofNat (holders + 32 * j))) := by
    rcases unless_ok h1 with ⟨_, rfl⟩ | ⟨tne, h1'⟩
    · exact ⟨.refl Fm, f, hf, hfinv.imp id fun ⟨j, hj, h64, ef, edg⟩ => ⟨j, by omega, h64, ef, edg⟩⟩
    · have hmatch : dgOf g (.ofNat (w + o2)) = dgOf g (.ofNat (holders + 32 * k)) := by
        obtain ⟨x, hxor, h0⟩ := ne_false tne
        cases h0
        obtain ⟨x01, x23, hx01, hx23, heq0⟩ := E.bin_some hxor
        obtain ⟨x0, x1, hx0, hx1, rfl⟩ := E.bin_some hx01
        obtain ⟨x2, x3, hx2, hx3, rfl⟩ := E.bin_some hx23
        obtain ⟨z0, z1, z2, z3⟩ := or_none heq0.symm
        have wordEq : ∀ j, j < 4 →
            ((E.bin .xor (w8 (at_ wData + w2 (at_ wEntry) (2 * 2)) (8 * j)) (w8 (at_ wKey) (8 * j))).val m = some 0) →
            wAt g (.ofNat (w + o2 + 8 * j)) = wAt g (.ofNat (holders + 32 * k + 8 * j)) := fun j hj hxj => by
          obtain ⟨u, v, hu, hv, huv⟩ := E.bin_some hxj
          have hu' : g.load .b8 (.ofNat (w + o2 + 8 * j)) = some u := by
            have hld := sum_ld ((at_val m wData).trans mw) (ho2 m I.keeps) (o := 8 * j) (by omega) .b8
            rw [lit_toNat (by omega)] at hld
            rw [show w8 (at_ wData + w2 (at_ wEntry) (2 * 2)) (8 * j) =
                .ld .b8 (at_ wData + w2 (at_ wEntry) (2 * 2)) (8 * j) from rfl,
              hld, in_load I.keeps F rosterW_low (by omega)] at hu
            exact hu
          have hv' : g.load .b8 (.ofNat (holders + 32 * k + 8 * j)) = some v := by
            rw [show w8 (at_ wKey) (8 * j) = .ld .b8 (at_ wKey) (8 * j) from rfl,
              ld_at I.keyPtr, ofNat_off _ (by omega), in_load I.keeps F rosterW_low (by omega)] at hv
            exact hv
          have heq : u = v := by
            have hxv : u ^^^ v = 0 := huv.symm
            have h2 := congrArg (· ^^^ v) hxv
            simp only [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, UInt64.zero_xor] at h2
            exact h2
          rw [wAt_load F hu', wAt_load F hv', heq]
        refine Stakers.dg_same fun j hj => ?_
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · exact wordEq 0 (by decide) (by rw [hx0, z0])
        · exact wordEq 1 (by decide) (by rw [hx1, z1])
        · exact wordEq 2 (by decide) (by rw [hx2, z2])
        · exact wordEq 3 (by decide) (by rw [hx3, z3])
      rcases unless_ok h1' with ⟨_, rfl⟩ | ⟨_, hput⟩
      · exact ⟨.refl Fm, f, hf, hfinv.imp id fun ⟨j, hj, h64, ef, edg⟩ => ⟨j, by omega, h64, ef, edg⟩⟩
      · obtain ⟨vf, evf, wf, Kf⟩ := put_word (by decide) Fm hput
        have hvf : vf = .ofNat (2 ^ k) := by
          have := (val2 (op := .lsh) (a := 1) rfl ((at_val m wK).trans I.idx)).symm.trans evf
          rw [← Option.some.inj this]
          apply UInt64.toNat_inj.mp
          have hk64 : k < 64 := by omega
          have e63 : (UInt64.ofNat k &&& 63).toNat = k := by
            rw [UInt64.toNat_and, lit_toNat (by omega), show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]; omega
          show ((1 : UInt64) <<< (UInt64.ofNat k &&& 63)).toNat = _
          rw [UInt64.toNat_shiftLeft, e63, Nat.mod_eq_of_lt hk64, show (1 : UInt64).toNat = 1 from rfl,
            Nat.shiftLeft_eq, Nat.one_mul, lit_toNat (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hk64) (by decide)),
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hk64) (by decide))]
        subst hvf
        exact ⟨Kf, .ofNat (2 ^ k), wf, .inr ⟨k, Nat.lt_succ_self k, by omega, rfl, hmatch⟩⟩
  obtain ⟨K1, f1, hf1, hf1inv⟩ := hstep1
  have hk1 : wd m1 wK = some (.ofNat k) := (K1.wd Fm (by decide) (by decide)).trans I.idx
  have hkey1 : wd m1 wKey = some (.ofNat (holders + 32 * k)) := (K1.wd Fm (by decide) (by decide)).trans I.keyPtr
  obtain ⟨vk, evk, wk2, K2⟩ := put_word (by decide) K1.flat h2
  obtain rfl : vk = .ofNat (k + 1) := by
    have := (val2 (op := .add) (b := 1) ((at_val m1 wK).trans hk1) rfl).symm.trans evk
    rw [← Option.some.inj this]; exact ofNat_add k 1
  have hkey2 : wd m2 wKey = some (.ofNat (holders + 32 * k)) := (K2.wd K1.flat (by decide) (by decide)).trans hkey1
  have hf2 : wd m2 wFound = some f1 := (K2.wd K1.flat (by decide) (by decide)).trans hf1
  obtain ⟨vkey, evkey, wkey3, K3⟩ := put_word (by decide) K2.flat h3
  obtain rfl : vkey = .ofNat (holders + 32 * (k + 1)) := by
    have := (val2 (op := .add) (b := 32) ((at_val m2 wKey).trans hkey2) rfl).symm.trans evkey
    rw [← Option.some.inj this]
    show UInt64.ofNat (holders + 32 * k) + UInt64.ofNat 32 = _
    rw [ofNat_add, Nat.mul_succ, ← Nat.add_assoc]
  exact ⟨((I.keeps.trans (K1.widen (inR (by decide)))).trans (K2.widen (inR (by decide)))).trans
      (K3.widen (inR (by decide))),
    (K3.wd K2.flat (by decide) (by decide)).trans wk2, wkey3,
    f1, (K3.wd K2.flat (by decide) (by decide)).trans hf2, hf1inv⟩

private theorem roster_loop {w o2 holders N : Nat} (F : Flat g)
    (hw : wd g wData = some (.ofNat w)) (hwN : wd g wN = some (.ofNat N))
    (ho2 : ∀ u, Keeps rosterW g u → (w2 (at_ wEntry) (2 * 2)).val u = some (.ofNat o2))
    (rw_ : input ≤ w ∧ w + o2 + 32 < 2 ^ 42) (rh : input ≤ holders ∧ holders + 32 * N < 2 ^ 42)
    (hN : N ≤ 64) : ∀ (n d k : Nat) {m m' : GuestMem}, k < N →
    RosterScan g m w o2 holders N k →
    (Stm.loop rosterBody (Kit.lt (at_ wK) (at_ wN))).eval S statements n d m = .ok m' →
    RosterScan g m' w o2 holders N N
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, d, k, m, m', hk, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have I' := roster_step F hw ho2 rw_ rh hN hk I h1
    have hwn : wd u wN = some (.ofNat N) := (I'.keeps.wd F (by decide) (by decide)).trans hwN
    split at h2
    · cases h2
    · rename_i t
      obtain ⟨x, y, a1, a2, lt⟩ := lt_held t
      rw [at_val, I'.idx] at a1; rw [at_val, hwn] at a2; cases a1; cases a2
      rw [lit_toNat (by omega), lit_toNat (by omega)] at lt
      exact roster_loop F hw hwN ho2 rw_ rh hN n d (k + 1) lt I' h2
    · rename_i t
      cases h2
      obtain ⟨x, y, a1, a2, le⟩ := lt_false t
      rw [at_val, I'.idx] at a1; rw [at_val, hwn] at a2; cases a1; cases a2
      rw [lit_toNat (by omega), lit_toNat (by omega)] at le
      obtain rfl : k + 1 = N := by omega
      exact I'

/-- Outer signature loop body of `SealedQueue.vouchedBy` for `len = 40`. -/
private def vouchSigBody : Stm :=
  let o (k : Nat) : E := w2 (at_ wEntry) (2 * k)
  .all [
    must 127 (Kit.eq (o 1) 0xffff), must 127 (Kit.eq (o 3) 0xffff), must 127 (Kit.eq (o 6) 0xffff),
    must 128 (Kit.le (o 2 + 32) (at_ wLen)), must 128 (Kit.le (o 4 + o 5) (at_ wLen)),
    must 129 (Kit.eq (o 5) (lit 40)), same 129 40 (at_ wData + o 4) (lit wWord),
    put wK 0, put wFound 0, put wKey (at_ wHolders),
    .unless (Kit.eq (at_ wN) 0) <| .loop rosterBody (Kit.lt (at_ wK) (at_ wN)),
    must 130 (Kit.ne (at_ wFound) 0),
    put wSeen (.bin .or (at_ wSeen) (at_ wFound)),
    put wEntry (at_ wEntry + 14), put wI (at_ wI + 1)]

private def vouchSigW : List (Nat × Nat) := [(wI, 48)]
private theorem vouchSigW_low : Low vouchSigW := by decide

private structure VouchSigInv (g m : GuestMem) (w wLen holders N nSigs i : Nat) (msg : List UInt8) : Prop where
  keeps : Keeps vouchSigW g m
  idx : wd m wI = some (.ofNat i)
  entry : wd m wEntry = some (.ofNat (w + 2 + 14 * i))
  seen : ∃ s, wd m wSeen = some s ∧
    ∀ k, k < 64 → s.toNat / 2 ^ k % 2 = 1 →
      k < N ∧ ∃ e, e < i ∧ CommitteeSigned g w wLen (w + 2 + 14 * e) (holders + 32 * k) msg

set_option maxHeartbeats 800000 in
private theorem vouch_sig_step {w sigLen holders N nSigs i : Nat} {msg : List UInt8} (F : Flat g)
    (hw : wd g wData = some (.ofNat w)) (hl : wd g wLen = some (.ofNat sigLen))
    (hhol : wd g wHolders = some (.ofNat holders)) (hwN : wd g wN = some (.ofNat N))
    (hmsg : bytesAt g (.ofNat wWord) 40 = msg) (hmlen : msg.length = 40)
    (rw_ : input ≤ w ∧ w < 2 ^ 41) (hlenb : sigLen < 65536) (hN : N ≤ 64)
    (rh : input ≤ holders ∧ holders + 32 * N < 2 ^ 42)
    (hnSigs : nSigs < 256) (hi : i < nSigs)
    (I : VouchSigInv g m w sigLen holders N nSigs i msg)
    (h : vouchSigBody.eval S statements (n + 1) d m = .ok m') :
    VouchSigInv g m' w sigLen holders N nSigs (i + 1) msg := by
  have Fm := I.keeps.flat
  have mw : wd m wData = some (.ofNat w) := (I.keeps.wd F (by decide) (by decide)).trans hw
  have ml : wd m wLen = some (.ofNat sigLen) := (I.keeps.wd F (by decide) (by decide)).trans hl
  have mhol : wd m wHolders = some (.ofNat holders) := (I.keeps.wd F (by decide) (by decide)).trans hhol
  have mwN : wd m wN = some (.ofNat N) := (I.keeps.wd F (by decide) (by decide)).trans hwN
  have mword : ∀ j, j < 5 → wAt m (.ofNat (wWord + 8 * j)) = wAt g (.ofNat (wWord + 8 * j)) := fun j hj => by
    have hwW : wWord = 12884905216 := by decide
    have := I.keeps.bytes (a := .ofNat (wWord + 8 * j)) (n := 8)
      (fun x hx => by
        cases List.mem_singleton.1 hx
        rw [lit_toNat (by omega)]
        have h1 : wI + 48 ≤ wWord := by decide
        exact .inr (by omega))
      (by rw [lit_toNat (by omega)]; omega)
    rw [bytes_word, bytes_word] at this; exact leB_inj this
  have sig : ∀ {k : Nat} {x : UInt64}, k < 7 → (w2 (at_ wEntry) (2 * k)).val m = some x →
      x.toNat = entryWord g (w + 2 + 14 * i) k ∧ x.toNat < 65536 := fun {k x} hk hx => by
    have hx : (E.ld .b2 (at_ wEntry) (2 * k)).val m = some x := hx
    rw [ld_at I.entry, ofNat_off _ (by omega), in_load I.keeps F vouchSigW_low (by omega)] at hx
    exact ⟨by unfold entryWord; rw [hx]; rfl, b2_small F hx⟩
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t1, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t3, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t6, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨tb2, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨tb4, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t5, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  obtain ⟨eu, text⟩ := same_held (pieces 40) h1; rw [eu] at h; clear h1 eu
  have word_is : ∀ {k : Nat} {q : UInt64}, k < 7 → (Kit.eq (w2 (at_ wEntry) (2 * k)) (.lit q)).val m = some true →
      entryWord g (w + 2 + 14 * i) k = q.toNat := fun hk t => by
    obtain ⟨x, a1, a2⟩ := eq_held t; cases a2; exact (sig hk a1).1.symm
  have e1 := word_is (k := 1) (by decide) t1
  have e3 := word_is (k := 3) (by decide) t3
  have e6 := word_is (k := 6) (by decide) t6
  have e5 := word_is (k := 5) (by decide) t5
  have bnd2 : entryWord g (w + 2 + 14 * i) 2 + 32 ≤ sigLen ∧
      (w2 (at_ wEntry) (2 * 2)).val m = some (.ofNat (entryWord g (w + 2 + 14 * i) 2)) := by
    obtain ⟨x, y, a1, a2, le⟩ := le_held tb2
    rw [at_val, ml] at a2; cases a2
    obtain ⟨y2, z2, hy2, hz2, rfl⟩ := E.bin_some a1; cases hz2
    obtain ⟨n2, l2⟩ := sig (k := 2) (by decide) hy2
    have le : (y2 + (32 : UInt64)).toNat ≤ (UInt64.ofNat sigLen).toNat := le
    rw [UInt64.toNat_add, n2, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega),
      lit_toNat (by omega)] at le
    exact ⟨le, by rwa [← n2, UInt64.ofNat_toNat]⟩
  have bnd4 : entryWord g (w + 2 + 14 * i) 4 + entryWord g (w + 2 + 14 * i) 5 ≤ sigLen := by
    obtain ⟨x, y, a1, a2, le⟩ := le_held tb4
    rw [at_val, ml] at a2; cases a2
    obtain ⟨y4, y5, hy4, hy5, rfl⟩ := E.bin_some a1
    obtain ⟨n4, l4⟩ := sig (k := 4) (by decide) hy4
    obtain ⟨n5, l5⟩ := sig (k := 5) (by decide) hy5
    have le : (y4 + y5).toNat ≤ (UInt64.ofNat sigLen).toNat := le
    rw [UInt64.toNat_add, n4, n5, Nat.mod_eq_of_lt (by omega), lit_toNat (by omega)] at le
    exact le
  have said : bytesAt g (.ofNat (w + entryWord g (w + 2 + 14 * i) 4)) 40 = msg := by
    rw [← hmsg]
    refine bytes_same 5 fun j hj => ?_
    obtain ⟨x, a1, a2⟩ := text .b8 (8 * j) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
    have a1' := a1
    simp only [E.val, Option.bind_eq_some_iff] at a1'
    obtain ⟨y, hy, -⟩ := a1'
    obtain ⟨y1, -, hy⟩ := hy
    obtain ⟨y2, hy2, -⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨n4, l4⟩ := sig (k := 4) (by decide) hy2
    rw [sum_ld ((at_val m wData).trans mw) hy2 (by omega), n4, in_load I.keeps F vouchSigW_low (by omega),
      Nat.zero_add] at a1
    have a2' : m.load .b8 (.ofNat (wWord + 8 * j)) = some x := by
      change m.load .b8 (.ofNat wWord + off (.ofNat (0 + 8 * j))) = some x at a2
      rwa [ofNat_off _ (by omega), Nat.zero_add] at a2
    rw [wAt_load F a1, ← mword j hj, wAt_load Fm a2']
  -- Initialize `wK := 0`, `wFound := 0`, `wKey := wHolders`.
  have inV : ∀ {p : Nat}, wI ≤ p ∧ p + 8 ≤ wI + 48 → ∀ x ∈ [(p, 8)],
      ∃ v ∈ vouchSigW, v.1 ≤ x.1 ∧ x.1 + x.2 ≤ v.1 + v.2 := fun a x hx => by
    cases List.mem_singleton.1 hx; exact ⟨(wI, 48), by simp [vouchSigW], a⟩
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨v1, ev1, w1, K1⟩ := put_word (by decide) Fm h1; cases ev1
  obtain ⟨m2, h2, h⟩ := Res.bind_ok h
  obtain ⟨v2, ev2, w2_, K2⟩ := put_word (by decide) K1.flat h2; cases ev2
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨v3, ev3, w3, K3⟩ := put_word (by decide) K2.flat h3
  have mhol2 : wd m2 wHolders = some (.ofNat holders) :=
    (K2.wd K1.flat (by decide) (by decide)).trans ((K1.wd Fm (by decide) (by decide)).trans mhol)
  rw [at_val, mhol2] at ev3; cases ev3
  have K13 : Keeps rosterW m m3 :=
    ((K1.widen (fun x hx => by cases List.mem_singleton.1 hx; exact ⟨(wKey, 24), by simp [rosterW], by decide⟩)).trans
     (K2.widen (fun x hx => by cases List.mem_singleton.1 hx; exact ⟨(wKey, 24), by simp [rosterW], by decide⟩))).trans
     (K3.widen (fun x hx => by cases List.mem_singleton.1 hx; exact ⟨(wKey, 24), by simp [rosterW], by decide⟩))
  have K13v : Keeps vouchSigW m m3 :=
    ((K1.widen (inV (by decide))).trans (K2.widen (inV (by decide)))).trans (K3.widen (inV (by decide)))
  have Km3 : Keeps vouchSigW g m3 := I.keeps.trans K13v
  have m3w : wd m3 wData = some (.ofNat w) := (Km3.wd F (by decide) (by decide)).trans hw
  have m3wN : wd m3 wN = some (.ofNat N) := (Km3.wd F (by decide) (by decide)).trans hwN
  have m3en : wd m3 wEntry = some (.ofNat (w + 2 + 14 * i)) :=
    (K13.wd Fm (by decide) (by decide)).trans I.entry
  have ho2m3 : ∀ u, Keeps rosterW m3 u →
      (w2 (at_ wEntry) (2 * 2)).val u = some (.ofNat (entryWord g (w + 2 + 14 * i) 2)) := fun u ku => by
    have h1 : wd u wEntry = some (.ofNat (w + 2 + 14 * i)) := (ku.wd K3.flat (by decide) (by decide)).trans m3en
    have h2 : (w2 (at_ wEntry) (2 * 2)).val m = some (.ofNat (entryWord g (w + 2 + 14 * i) 2)) := bnd2.2
    rw [show w2 (at_ wEntry) (2 * 2) = .ld .b2 (at_ wEntry) (2 * 2) from rfl, ld_at I.entry, ofNat_off _ (by decide),
      in_load I.keeps F vouchSigW_low (by omega)] at h2
    rw [show w2 (at_ wEntry) (2 * 2) = .ld .b2 (at_ wEntry) (2 * 2) from rfl, ld_at h1, ofNat_off _ (by decide),
      in_load ku K3.flat rosterW_low (by omega), in_load Km3 F vouchSigW_low (by omega)]
    exact h2
  have hScan0 : RosterScan m3 m3 w (entryWord g (w + 2 + 14 * i) 2) holders N 0 :=
    ⟨.refl K3.flat,
      (K3.wd K2.flat (by decide) (by decide)).trans ((K2.wd K1.flat (by decide) (by decide)).trans w1),
      by simpa using w3,
      0, (K3.wd K2.flat (by decide) (by decide)).trans w2_, .inl rfl⟩
  -- Run the roster search loop.
  obtain ⟨m4, h4, h⟩ := Res.bind_ok h
  have hScan : RosterScan m3 m4 w (entryWord g (w + 2 + 14 * i) 2) holders N N := by
    rcases unless_ok h4 with ⟨t0, rfl⟩ | ⟨t0, h4⟩
    · obtain ⟨x, a1, a2⟩ := eq_held t0
      rw [at_val, m3wN] at a1; cases a1
      have hN0 : N = 0 := by
        have hx := congrArg UInt64.toNat (Option.some.inj a2).symm
        rw [lit_toNat (by omega)] at hx; exact hx
      subst hN0; exact hScan0
    · obtain ⟨x, y, a1, a2, hne⟩ := eq_false t0
      rw [at_val, m3wN] at a1; cases a1; cases a2
      have hpos : 0 < N := Nat.pos_of_ne_zero fun z => hne (by subst z; rfl)
      exact roster_loop K3.flat m3w m3wN ho2m3 (by omega) rh hN _ _ 0 hpos hScan0 h4
  -- `must 130 (ne (at_ wFound) 0)` eliminates `f = 0`.
  obtain ⟨u, h5, h⟩ := Res.bind_ok h; obtain ⟨t130, eu⟩ := must_ok h5; rw [eu] at h; clear h5 eu
  obtain ⟨f, hf, hfinv⟩ := hScan.found
  have hf_ne : f ≠ 0 := by
    obtain ⟨x, y, a1, a2, hne⟩ := ne_held t130
    rw [at_val, hf] at a1; cases a1; cases a2; exact hne
  obtain ⟨kSeat, hkSeat, hk64, rfl, hkey_m3⟩ := hfinv.resolve_left hf_ne
  have hkey_g : dgOf g (.ofNat (w + entryWord g (w + 2 + 14 * i) 2)) = dgOf g (.ofNat (holders + 32 * kSeat)) := by
    rwa [in_dg Km3 vouchSigW_low (by omega), in_dg Km3 vouchSigW_low (by omega)] at hkey_m3
  have hSigned_i : CommitteeSigned g w sigLen (w + 2 + 14 * i) (holders + 32 * kSeat) msg :=
    ⟨⟨e1, e3, e6⟩, ⟨bnd2.1, bnd4⟩, hkey_g, by rw [e5, hmlen]; rfl, by rw [hmlen]; exact said⟩
  -- Update `wSeen := wSeen ||| wFound`, `wEntry := wEntry + 14`, `wI := wI + 1`.
  have K14 : Keeps rosterW m m4 := K13.trans hScan.keeps
  have K14v : Keeps vouchSigW m m4 := K13v.trans (hScan.keeps.widen fun x hx => by
    cases List.mem_singleton.1 hx; exact ⟨(wI, 48), by simp [vouchSigW], by decide⟩)
  obtain ⟨s0, hs0, hs0_inv⟩ := I.seen
  have hs4 : wd m4 wSeen = some s0 := (K14.wd Fm (by decide) (by decide)).trans hs0
  have hen4 : wd m4 wEntry = some (.ofNat (w + 2 + 14 * i)) := (K14.wd Fm (by decide) (by decide)).trans I.entry
  have hi4 : wd m4 wI = some (.ofNat i) := (K14.wd Fm (by decide) (by decide)).trans I.idx
  obtain ⟨m5, h5, h⟩ := Res.bind_ok h
  obtain ⟨vs, evs, ws5, K5⟩ := put_word (by decide) hScan.keeps.flat h5
  obtain rfl : vs = s0 ||| .ofNat (2 ^ kSeat) := by
    have := (val2 (op := .or) ((at_val m4 wSeen).trans hs4) ((at_val m4 wFound).trans hf)).symm.trans evs
    exact (Option.some.inj this).symm
  have hen5 : wd m5 wEntry = some (.ofNat (w + 2 + 14 * i)) := (K5.wd hScan.keeps.flat (by decide) (by decide)).trans hen4
  have hi5 : wd m5 wI = some (.ofNat i) := (K5.wd hScan.keeps.flat (by decide) (by decide)).trans hi4
  obtain ⟨m6, h6, h7⟩ := Res.bind_ok h
  obtain ⟨ve, eve, we6, K6⟩ := put_word (by decide) K5.flat h6
  obtain rfl : ve = .ofNat (w + 2 + 14 * (i + 1)) := by
    have := (val2 (op := .add) (b := 14) ((at_val m5 wEntry).trans hen5) rfl).symm.trans eve
    rw [← Option.some.inj this]
    show UInt64.ofNat (w + 2 + 14 * i) + UInt64.ofNat 14 = _
    rw [ofNat_add, Nat.mul_succ, ← Nat.add_assoc]
  have hi6 : wd m6 wI = some (.ofNat i) := (K6.wd K5.flat (by decide) (by decide)).trans hi5
  have ws6 : wd m6 wSeen = some (s0 ||| .ofNat (2 ^ kSeat)) := (K6.wd K5.flat (by decide) (by decide)).trans ws5
  obtain ⟨vi, evi, wi7, K7⟩ := put_word (by decide) K6.flat h7
  obtain rfl : vi = .ofNat (i + 1) := by
    have := (val2 (op := .add) (b := 1) ((at_val m6 wI).trans hi6) rfl).symm.trans evi
    rw [← Option.some.inj this]; exact ofNat_add i 1
  refine ⟨(((I.keeps.trans K14v).trans (K5.widen (inV (by decide)))).trans (K6.widen (inV (by decide)))).trans
      (K7.widen (inV (by decide))),
    wi7, (K7.wd K6.flat (by decide) (by decide)).trans we6,
    s0 ||| .ofNat (2 ^ kSeat), (K7.wd K6.flat (by decide) (by decide)).trans ws6, fun k hk hbit => ?_⟩
  rcases bit_lor_pow2 hk64 hk hbit with rfl | hold
  · exact ⟨hkSeat, i, Nat.lt_succ_self i, hSigned_i⟩
  · obtain ⟨hkn, e, hei, hs⟩ := hs0_inv k hk hold
    exact ⟨hkn, e, Nat.lt_succ_of_lt hei, hs⟩

private theorem vouch_sig_loop {w wLen holders N nSigs : Nat} {msg : List UInt8} (F : Flat g)
    (hw : wd g wData = some (.ofNat w)) (hl : wd g SealedQueue.wLen = some (.ofNat wLen))
    (hhol : wd g wHolders = some (.ofNat holders)) (hwN : wd g wN = some (.ofNat N))
    (hcnt : wd g wCount = some (.ofNat nSigs))
    (hmsg : bytesAt g (.ofNat wWord) 40 = msg) (hmlen : msg.length = 40)
    (rw_ : input ≤ w ∧ w < 2 ^ 41) (hlenb : wLen < 65536) (hN : N ≤ 64)
    (rh : input ≤ holders ∧ holders + 32 * N < 2 ^ 42)
    (hnSigs : nSigs < 256) : ∀ (n d i : Nat) {m m' : GuestMem}, i < nSigs →
    VouchSigInv g m w wLen holders N nSigs i msg →
    (Stm.loop vouchSigBody (Kit.lt (at_ wI) (at_ wCount))).eval S statements n d m = .ok m' →
    VouchSigInv g m' w wLen holders N nSigs nSigs msg
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, d, i, m, m', hi, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have I' := vouch_sig_step F hw hl hhol hwN hmsg hmlen rw_ hlenb hN rh hnSigs hi I h1
    have hmc : wd u wCount = some (.ofNat nSigs) := (I'.keeps.wd F (by decide) (by decide)).trans hcnt
    split at h2
    · cases h2
    · rename_i t
      obtain ⟨x, y, a1, a2, lt⟩ := lt_held t
      rw [at_val, I'.idx] at a1; rw [at_val, hmc] at a2; cases a1; cases a2
      rw [lit_toNat (by omega), lit_toNat (by omega)] at lt
      exact vouch_sig_loop F hw hl hhol hwN hcnt hmsg hmlen rw_ hlenb hN rh hnSigs n d (i + 1) lt I' h2
    · rename_i t
      cases h2
      obtain ⟨x, y, a1, a2, le⟩ := lt_false t
      rw [at_val, I'.idx] at a1; rw [at_val, hmc] at a2; cases a1; cases a2
      rw [lit_toNat (by omega), lit_toNat (by omega)] at le
      obtain rfl : i + 1 = nSigs := by omega
      exact I'

/-- Popcount loop of `SealedQueue.vouchedBy`. -/
private def popBody : Stm :=
  put wK (at_ wK + .bin .and (at_ wSeen) 1) ++ put wSeen (.bin .rsh (at_ wSeen) 1)

private theorem pop_loop {seen0 : UInt64} : ∀ (n d : Nat) {m m' : GuestMem} {acc : Nat} {cur : UInt64},
    Flat m → wd m wK = some (.ofNat acc) → wd m wSeen = some cur →
    acc + popcountAux 64 cur.toNat = popcountAux 64 seen0.toNat →
    (Stm.loop popBody (Kit.ne (at_ wSeen) 0)).eval S statements n d m = .ok m' →
    Keeps [(wK, 8), (wSeen, 8)] m m' ∧ wd m' wK = some (.ofNat (popcountAux 64 seen0.toNat))
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, m, m', acc, cur, F, hk, hs, hinv, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    obtain ⟨u1, e1, e2⟩ := Res.bind_ok h1
    obtain ⟨vk, evk, wk1, K1⟩ := put_word (by decide) F e1
    have hbit : (E.bin .and (at_ wSeen) 1).val m = some (.ofNat (cur.toNat % 2)) := by
      show ((at_ wSeen).val m).bind (fun a => some (a &&& 1)) = _
      rw [at_val, hs]
      refine congrArg some (UInt64.toNat_inj.mp ?_)
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod,
        lit_toNat (by omega)]
    have hacc_lt : acc + cur.toNat % 2 ≤ 64 := by
      have := popcountAux_le 64 seen0.toNat
      have hst := popcountAux_step (k := 64) cur.toNat_lt
      omega
    obtain rfl : vk = .ofNat (acc + cur.toNat % 2) := by
      have := (val2 (op := .add) ((at_val m wK).trans hk) hbit).symm.trans evk
      rw [← Option.some.inj this]
      show UInt64.ofNat acc + UInt64.ofNat (cur.toNat % 2) = _
      exact ofNat_add acc (cur.toNat % 2)
    have hs1 : wd u1 wSeen = some cur := (K1.wd F (by decide) (by decide)).trans hs
    obtain ⟨vs, evs, ws2, K2⟩ := put_word (by decide) K1.flat e2
    have hvs : vs.toNat = cur.toNat / 2 := by
      have := (val2 (op := .rsh) (b := 1) ((at_val u1 wSeen).trans hs1) rfl).symm.trans evs
      rw [← Option.some.inj this]
      show (cur >>> ((1 : UInt64) &&& 63)).toNat = _
      rw [UInt64.toNat_shiftRight, show ((1 : UInt64) &&& 63).toNat % 64 = 1 from by decide,
        Nat.shiftRight_eq_div_pow]
    have wk2 : wd u wK = some (.ofNat (acc + cur.toNat % 2)) := (K2.wd K1.flat (by decide) (by decide)).trans wk1
    have hinv' : (acc + cur.toNat % 2) + popcountAux 64 vs.toNat = popcountAux 64 seen0.toNat := by
      rw [hvs]; have hst := popcountAux_step (k := 64) cur.toNat_lt; omega
    have K12 : Keeps [(wK, 8), (wSeen, 8)] m u :=
      (K1.mono (by simp)).trans (K2.mono (by simp))
    split at h2
    · cases h2
    · obtain ⟨Krest, wfin⟩ := pop_loop n d K2.flat wk2 ws2 hinv' h2
      exact ⟨K12.trans Krest, wfin⟩
    · rename_i t
      cases h2
      obtain ⟨x, a1, a2⟩ := ne_false t
      rw [at_val, ws2] at a1; cases a1; cases a2
      rw [show (UInt64.ofNat 0).toNat = 0 from rfl, popcountAux_zero, Nat.add_zero] at hinv'
      rw [hinv'] at wk2
      exact ⟨K12, wk2⟩

private def packTagByte (x : UInt64) (p : UInt8 × Nat) : UInt64 :=
  x ||| p.1.toUInt64 <<< UInt64.ofNat (8 * p.2)

private theorem packTagBit (xs : List UInt8) (i : Nat) (v : UInt64) (fits : i + xs.length ≤ 8)
    (j k : Nat) (hj : j < 8) (hk : k < 8) :
    ((xs.zipIdx i).foldl packTagByte v).toNat.testBit (8*j+k) =
    (v.toNat.testBit (8*j+k) || (decide (i ≤ j) && (xs.getD (j-i) 0).toNat.testBit k)) := by
  induction xs generalizing i v with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons] at fits
    rw [List.zipIdx_cons, List.foldl_cons, ih _ _ (by omega)]
    simp only [packTagByte, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      lit_toNat (by omega : 8 * i < 2^64), Nat.mod_eq_of_lt (by omega : 8 * i < 64),
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have small : 8*j+k < 64 := by omega
    by_cases eq : i = j
    · subst i
      simp [small, Nat.not_succ_le_self]
    by_cases lt : i < j
    · have high : x.toNat.testBit (8*j+k - 8*i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 8*j+k - 8*i)))
      rw [show j-i = j-(i+1)+1 by omega, List.getD_cons_succ]
      simp [high, Nat.le_of_lt lt, Nat.succ_le_of_lt lt]
    · simp [show ¬ i ≤ j by omega, show ¬ i+1 ≤ j by omega, show ¬ 8*j+k ≥ 8*i by omega]

/-- The eight bytes in the domain field are the untruncated UTF-8 bytes
followed by zeros. The bound prevents the machine shift count wrapping. -/
theorem roster_tag_bytes {tag : String} (h : tag.toUTF8.size ≤ 8) :
    tagB tag = (List.range 8).map (fun j => tag.toUTF8.data.toList.getD j 0) := by
  apply List.map_congr_left
  intro j hj
  have j8 := List.mem_range.mp hj
  have fit : 0 + tag.toUTF8.data.toList.length ≤ 8 := by rw [Nat.zero_add, Array.length_toList]; exact h
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, lit_toNat (by omega : 8*j < 2^64),
    Nat.mod_eq_of_lt (by omega : 8*j < 64), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases low : k < 8
  · have bits := packTagBit tag.toUTF8.data.toList 0 0 fit j k j8 low
    simp only [Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero,
      show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit, Bool.false_or] at bits
    rw [decide_eq_true low, Bool.true_and]
    exact bits
  · have high := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (tag.toUTF8.data.toList.getD j 0).toNat_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)))
    simp only [decide_eq_false low, Bool.false_and, high]

set_option maxHeartbeats 1200000 in
/-- **Soundness of `SealedQueue.vouchedBy` for 40-byte signed messages (`len = 40`)**:
extracts the exact `Vouched` witness (roster hash + `Ed25519At` + `≥ t` distinct roster indices
matching `bytesAt m wWord 40`), preserves `Keeps laterNoVault` and identifies the raw domain bytes. -/
theorem vouchedBy_ok (T : Tidy S) (H : Hashes S K) {tag : String} {sigIxOff root vault sys holders D nv tv : Nat}
    {en et : E} {msg : List UInt8}
    (F : Flat m) (htag : tag.toUTF8.size ≤ 8) (hroot : root + 32 < 32768) (hsig : sigIxOff < 600)
    (hv : wd m wVault = some (.ofNat vault)) (rv : input ≤ vault ∧ vault < 2 ^ 40)
    (hsys : wd m wSys = some (.ofNat sys)) (rsys : input ≤ sys ∧ sys < 2 ^ 40)
    (hhol : wd m wHolders = some (.ofNat holders)) (rhol : input ≤ holders ∧ holders + 32 * nv < 2 ^ 41)
    (hnv : nv ≤ 64)
    (hD : wd m dataAt = some (.ofNat D)) (rD : input ≤ D ∧ D + sigIxOff < 2 ^ 40)
    (hen : en.val m = some (.ofNat nv))
    (het : ∀ u, Keeps laterNoVault m u → et.val u = some (.ofNat tv)) (htv : tv < 2 ^ 32)
    (hmsg : bytesAt m (.ofNat wWord) 40 = msg) (hmlen : msg.length = 40)
    (h : (vouchedBy tag sigIxOff en et root 40).eval S statements (n + 1) d m = .ok m') :
    Keeps laterNoVault m m' ∧ Vouched K m vault sys holders D tag sigIxOff nv tv root msg ∧
      K4 K ((List.range 8).map (fun j => tag.toUTF8.data.toList.getD j 0) ++
        bytesAt m (.ofNat holders) (32 * nv)) = dgOf m (.ofNat (vault + root)) := by
  have i0 : input = 17179869184 := rfl
  have haD : aData = 88 := rfl
  -- Step 1: `must 120 (eq (at_ wN) en)`
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  obtain ⟨sameN, eu⟩ := must_ok h1
  rw [eu] at h
  obtain ⟨_,loadN,readN⟩ := eq_held sameN
  have hwN : wd m wN = some (.ofNat nv) :=
    (at_val m wN).symm.trans (loadN.trans (readN.symm.trans hen))
  -- Step 2: `putName 0 tag`
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨_, hv1, wn1, K1⟩ := put_word (by decide) F h1; cases hv1
  have L1nv : Keeps laterNoVault m m1 := to_laterNoVault K1 (by decide)
  have L1 : Keeps later m m1 := laterNoVault_to_later L1nv
  -- Step 3: `hash (lit (own + 160)) [(lit (nameAt 0), 8), (at_ wHolders, .bin .lsh (at_ wN) 5)]`
  obtain ⟨m2, h2, h⟩ := Res.bind_ok h
  have hhol1 : wd m1 wHolders = some (.ofNat holders) := (K1.wd F (by decide) (by decide)).trans hhol
  have hwN1 : wd m1 wN = some (.ofNat nv) := (K1.wd F (by decide) (by decide)).trans hwN
  obtain ⟨u2, hu2a, hu2b⟩ := Res.bind_ok h2
  have hshl : ∀ q, Keeps [(slices, 192)] m1 q → (E.bin .lsh (at_ wN) 5).val q = some (.ofNat (32 * nv)) := fun q kq => by
    refine (val2 (op := .lsh) (b := 5) ((at_val q wN).trans ((kq.wd K1.flat (by decide) (by decide)).trans hwN1)) rfl).trans
      (congrArg some (UInt64.toNat_inj.mp ?_))
    show (UInt64.ofNat nv <<< ((5 : UInt64) &&& 63)).toNat = _
    rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide,
      lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
  obtain ⟨ks2, ws2, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 0), 8), (.ofNat holders, .ofNat (32 * nv))] rfl (by simp)
    (fun j x y hx hy q kq => by
      match j, hx, hy with
      | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
      | 1, hx, hy => cases hx; cases hy; exact ⟨(at_val q wHolders).trans ((kq.wd K1.flat (by decide) (by decide)).trans hhol1), hshl q kq⟩
      | j + 2, hx, hy => simp at hx) m1 u2 (.refl K1.flat) hu2a
  obtain ⟨eh2, kh2⟩ := keccak_ok T H ks2.flat (out := own + 160) (by decide) (fun i x hx => by simpa using ws2 i x hx) (k := 2) rfl hu2b
  have K2 : Keeps [(slices, 192), (own + 160, 32)] m1 m2 := (ks2.mono (by simp)).trans (kh2.mono (by simp))
  have L2nv : Keeps laterNoVault m m2 := L1nv.trans (to_laterNoVault K2 (by decide))
  have L2 : Keeps later m m2 := laterNoVault_to_later L2nv
  have hhash : dgOf m2 (.ofNat (own + 160)) = K4 K (tagB tag ++ bytesAt m (.ofNat holders) (32 * nv)) := by
    rw [eh2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have b8 : (8 : UInt64).toNat = 8 := rfl
    have b32n : (UInt64.ofNat (32 * nv)).toNat = 32 * nv := lit_toNat (by omega)
    rw [b8, b32n, bytes_word,
      wAt_load ks2.flat ((ks2.wd K1.flat (by decide) (by decide)).trans wn1),
      later_input_bytes (L1.trans (to_later ks2 (by decide))) (by omega)]
    rfl
  -- Step 4: `same 121 32 (lit (own + 160)) (at_ wVault) 0 root`
  obtain ⟨u, h3, h⟩ := Res.bind_ok h
  have hv2 : wd m2 wVault = some (.ofNat vault) :=
    (K2.wd K1.flat (by decide) (by decide)).trans ((K1.wd F (by decide) (by decide)).trans hv)
  obtain ⟨eu, hsame⟩ := same32_dg K2.flat (pa := own + 160) (pb := vault) rfl ((at_val m2 wVault).trans hv2)
    (by decide) (by omega) (by decide) hroot h3
  rw [eu] at h; clear h3 eu
  rw [Nat.add_zero, hhash, later_input_dg L2 (by omega)] at hsame
  -- Step 5: Ed25519 sysvar parsing (identical to `StakersCertify.signatures_ok`, plus `wSeen := 0`).
  have hsys2 : wd m2 wSys = some (.ofNat sys) :=
    (K2.wd K1.flat (by decide) (by decide)).trans ((K1.wd F (by decide) (by decide)).trans hsys)
  have hD2 : wd m2 dataAt = some (.ofNat D) := later_wk F L2 (by decide) hD
  have hhol2 : wd m2 wHolders = some (.ofNat holders) :=
    (K2.wd K1.flat (by decide) (by decide)).trans hhol1
  have hwN2 : wd m2 wN = some (.ofNat nv) :=
    (K2.wd K1.flat (by decide) (by decide)).trans hwN1
  have hmsg2 : bytesAt m2 (.ofNat wWord) 40 = msg := by
    rw [← hmsg]
    have hK12 : Keeps [(nameAt 0, 8), (slices, 192), (own + 160, 32)] m m2 :=
      (K1.mono (by simp)).trans (K2.mono (by simp))
    exact hK12.bytes (by rw [lit_toNat (by decide)]; decide) (by rw [lit_toNat (by decide)]; decide)
  -- Parse the 10 statements matching `signatures.take 10` directly!
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨eu, sv⟩ := key_held (by decide) g1; rw [eu] at h; clear g1 eu
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t123, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  obtain ⟨sigIx, num, hsig_ld, hnum, hlt123⟩ := lt_held t123
  rw [show w1 ixd sigIxOff = .ld .b1 (at_ dataAt) sigIxOff from rfl, ld_at hD2, ofNat_off _ (by omega)] at hsig_ld
  have hsig_m : m.load .b1 (.ofNat (D + sigIxOff)) = some sigIx := by
    rwa [later_input_load F L2 (by omega)] at hsig_ld
  have kb := b1_small F hsig_m
  have sysd : (at_ wSys + lit aData).val m2 = some (.ofNat (sys + aData)) := by
    rw [← ofNat_add]; exact val2 (op := .add) ((at_val m2 wSys).trans hsys2) rfl
  have hnum_ld : m2.load .b2 (.ofNat (sys + aData)) = some num := by
    change ((at_ wSys + lit aData).val m2).bind (fun y => m2.load .b2 (y + off (.ofNat 0))) = some num at hnum
    rwa [sysd, Option.bind_some, ofNat_off _ (by decide), Nat.add_zero] at hnum
  have one : (w1 ixd sigIxOff).val m2 = some sigIx := by
    rw [show w1 ixd sigIxOff = .ld .b1 (at_ dataAt) sigIxOff from rfl, ld_at hD2, ofNat_off _ (by omega)]; exact hsig_ld
  have twice : (E.bin .lsh (w1 ixd sigIxOff) 1).val m2 = some (.ofNat (2 * sigIx.toNat)) := by
    refine (val2 (op := .lsh) (b := 1) one rfl).trans (congrArg some (UInt64.toNat_inj.mp ?_))
    show (sigIx <<< ((1 : UInt64) &&& 63)).toNat = _
    rw [UInt64.toNat_shiftLeft, show ((1 : UInt64) &&& 63).toNat % 64 = 1 from by decide, Nat.shiftLeft_eq,
      lit_toNat (by omega)]; omega
  have inSig : ∀ {p : Nat}, (wData ≤ p ∧ p + 8 ≤ wData + 64 ∨ p = wCount) → ∀ x ∈ [(p, 8)],
      ∃ v ∈ [(wData, 64), (wCount, 8)], v.1 ≤ x.1 ∧ x.1 + x.2 ≤ v.1 + v.2 := fun a x hx => by
    cases List.mem_singleton.1 hx
    rcases a with a | a
    · exact ⟨(wData, 64), by simp, a⟩
    · exact ⟨(wCount, 8), by simp, by simp only; omega⟩
  have sigLow : Low [(wData, 64), (wCount, 8)] := by decide
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨p1, v1, w1_, K3⟩ := put_word (by decide) K2.flat h3
  obtain ⟨a1, x, b1, hx, rfl⟩ := E.bin_some v1
  rw [sysd] at b1; cases b1
  have hx : m2.load .b2 (.ofNat (sys + aData + 2 * sigIx.toNat + 2)) = some x := by
    have := (sum_ld sysd twice (o := 2) (by decide) .b2).symm.trans hx
    rwa [lit_toNat (by omega)] at this
  have xb := b2_small K2.flat hx
  have w1_ : wd m3 wData = some (.ofNat (sys + aData + x.toNat)) := by
    refine w1_.trans (congrArg some (UInt64.toNat_inj.mp ?_))
    show (UInt64.ofNat (sys + aData) + x).toNat = _
    rw [UInt64.toNat_add, lit_toNat (by omega), lit_toNat (by omega)]; omega
  have K3w := K3.widen (inSig (by decide))
  obtain ⟨m4, h4, h⟩ := Res.bind_ok h
  obtain ⟨p2, v2, w2_, K4_⟩ := put_word (by decide) K3.flat h4
  obtain ⟨a2, b2, c1, c2, rfl⟩ := E.bin_some v2
  obtain ⟨a3, b3, c3, c4, rfl⟩ := E.bin_some c1
  obtain ⟨y, b4, hy, c5, rfl⟩ := E.bin_some c2
  rw [at_val, w1_] at c3; cases c3; cases c4; cases c5
  have hy : m2.load .b2 (.ofNat (sys + aData + x.toNat)) = some y := by
    rw [show w2 (at_ wData) = .ld .b2 (at_ wData) 0 from rfl, ld_at w1_, ofNat_off _ (by decide), Nat.add_zero,
      in_load K3w K2.flat sigLow (by omega)] at hy; exact hy
  have yb := b2_small K2.flat hy
  have w2_ : wd m4 wData = some (.ofNat (sys + aData + x.toNat + 2 + 33 * y.toNat)) := by
    refine w2_.trans (congrArg some (UInt64.toNat_inj.mp ?_))
    show (UInt64.ofNat (sys + aData + x.toNat) + 2 + y * 33).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, lit_toNat (by omega), lit_toNat (by omega),
      show (2 : UInt64).toNat = 2 from rfl, show (33 : UInt64).toNat = 33 from rfl]; omega
  have K4w := K3w.trans (K4_.widen (inSig (by decide)))
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨eu, pk⟩ := key_held (by decide) g1; rw [eu] at h; clear g1 eu
  obtain ⟨m5, h5, h⟩ := Res.bind_ok h
  obtain ⟨sigLen, v3, w3l, K5⟩ := put_word (by decide) K4_.flat h5
  have hlen_ld : m2.load .b2 (.ofNat (sys + aData + x.toNat + 2 + 33 * y.toNat + 32)) = some sigLen := by
    rw [show w2 (at_ wData) 32 = .ld .b2 (at_ wData) 32 from rfl, ld_at w2_, ofNat_off _ (by decide),
      in_load K4w K2.flat sigLow (by omega)] at v3; exact v3
  have lenb := b2_small K2.flat hlen_ld
  have w3_ := (K5.wd K4_.flat (p := wData) (by decide) (by decide)).trans w2_
  have K5w := K4w.trans (K5.widen (inSig (by decide)))
  obtain ⟨m6, h6, h⟩ := Res.bind_ok h
  obtain ⟨p4, v4, w4_, K6⟩ := put_word (by decide) K5.flat h6
  let wBase := sys + aData + x.toNat + 2 + 33 * y.toNat + 34
  obtain rfl : p4 = .ofNat wBase := by
    have := (val2 (op := .add) (b := 34) ((at_val m5 wData).trans w3_) rfl).symm.trans v4
    rw [← Option.some.inj this]; exact ofNat_add _ 34
  have w4l := (K6.wd K5.flat (p := wLen) (by decide) (by decide)).trans w3l
  have K6w := K5w.trans (K6.widen (inSig (by decide)))
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t125, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  have len_pos : 0 < sigLen.toNat := by
    obtain ⟨xl, zl, cl1, cl2, hne⟩ := ne_held t125
    rw [at_val, w4l] at cl1; cases cl1; cases cl2
    exact Nat.pos_of_ne_zero fun z => hne (UInt64.toNat_inj.mp z)
  obtain ⟨m7, h7, h⟩ := Res.bind_ok h
  obtain ⟨nSigs, v5, w5, K7⟩ := put_word (by decide) K6.flat h7
  have hN_ld : m2.load .b1 (.ofNat wBase) = some nSigs := by
    rw [show w1 (at_ wData) = .ld .b1 (at_ wData) 0 from rfl, ld_at w4_, ofNat_off _ (by decide), Nat.add_zero,
      in_load K6w K2.flat sigLow (by omega)] at v5; exact v5
  have Nb := b1_small K2.flat hN_ld
  have w5d := (K7.wd K6.flat (p := wData) (by decide) (by decide)).trans w4_
  have w5l := (K7.wd K6.flat (p := wLen) (by decide) (by decide)).trans w4l
  have K7w := K6w.trans (K7.widen (inSig (by decide)))
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t126, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  have count_fit : 2 + 14 * nSigs.toNat ≤ sigLen.toNat := by
    obtain ⟨x126, y126, c126a, c126b, le126⟩ := le_held t126
    rw [at_val, w5l] at c126b; cases c126b
    obtain ⟨a126, b126, ca126, cb126, rfl⟩ := E.bin_some c126a; cases ca126
    obtain ⟨n126, d126, cn126, cd126, rfl⟩ := E.bin_some cb126; cases cd126
    rw [at_val, w5] at cn126; cases cn126
    have le126 : ((2 : UInt64) + nSigs * (14 : UInt64)).toNat ≤ sigLen.toNat := le126
    rw [UInt64.toNat_add, UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl, show (14 : UInt64).toNat = 14 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at le126
    omega
  -- `put wI 0`, `put wSeen 0`, `put wEntry (at_ wData + 2)`.
  obtain ⟨m8, h8, h⟩ := Res.bind_ok h
  obtain ⟨_, v6, w6, K8⟩ := put_word (by decide) K7.flat h8; cases v6
  obtain ⟨m9, h9, h⟩ := Res.bind_ok h
  obtain ⟨_, v7, w7, K9⟩ := put_word (by decide) K8.flat h9; cases v7
  obtain ⟨m10, h10, h⟩ := Res.bind_ok h
  have w7d : wd m9 wData = some (.ofNat wBase) :=
    (K9.wd K8.flat (by decide) (by decide)).trans ((K8.wd K7.flat (by decide) (by decide)).trans w5d)
  obtain ⟨p10, v10, w10, K10⟩ := put_word (by decide) K9.flat h10
  obtain rfl : p10 = .ofNat (wBase + 2) := by
    have := (val2 (op := .add) (b := 2) ((at_val m9 wData).trans w7d) rfl).symm.trans v10
    rw [← Option.some.inj this]; exact ofNat_add _ 2
  have K10w : Keeps [(wData, 64), (wCount, 8)] m2 m10 :=
    ((K7w.trans (K8.widen (inSig (by decide)))).trans (K9.widen (inSig (by decide)))).trans (K10.widen (inSig (by decide)))
  have L10nv : Keeps laterNoVault m m10 := L2nv.trans (to_laterNoVault K10w (by decide))
  have L10 : Keeps later m m10 := laterNoVault_to_later L10nv
  have m10w : wd m10 wData = some (.ofNat wBase) := (K10.wd K9.flat (by decide) (by decide)).trans w7d
  have m10l : wd m10 wLen = some (.ofNat sigLen.toNat) := by
    rw [UInt64.ofNat_toNat]
    exact (K10.wd K9.flat (by decide) (by decide)).trans ((K9.wd K8.flat (by decide) (by decide)).trans
      ((K8.wd K7.flat (by decide) (by decide)).trans w5l))
  have m10c : wd m10 wCount = some (.ofNat nSigs.toNat) := by
    rw [UInt64.ofNat_toNat]
    exact (K10.wd K9.flat (by decide) (by decide)).trans ((K9.wd K8.flat (by decide) (by decide)).trans
      ((K8.wd K7.flat (by decide) (by decide)).trans w5))
  have m10hol : wd m10 wHolders = some (.ofNat holders) := (K10w.wd K2.flat (by decide) (by decide)).trans hhol2
  have m10N : wd m10 wN = some (.ofNat nv) := (K10w.wd K2.flat (by decide) (by decide)).trans hwN2
  have m10I : wd m10 wI = some (.ofNat 0) :=
    (K10.wd K9.flat (by decide) (by decide)).trans ((K9.wd K8.flat (by decide) (by decide)).trans w6)
  have m10S : wd m10 wSeen = some 0 := (K10.wd K9.flat (by decide) (by decide)).trans w7
  have m10msg : bytesAt m10 (.ofNat wWord) 40 = msg := by
    rw [← hmsg2]
    exact K10w.bytes (by rw [lit_toNat (by decide)]; decide) (by rw [lit_toNat (by decide)]; decide)
  -- Build `Ed25519At m sys sigIx.toNat wBase sigLen.toNat nSigs.toNat`.
  have hEd : Ed25519At m sys sigIx.toNat wBase sigLen.toNat nSigs.toNat := by
    have hEd2 : Ed25519At m2 sys sigIx.toNat wBase sigLen.toNat nSigs.toNat :=
      ⟨fun i hi => by
        obtain ⟨z, a, b⟩ := sv i hi
        rw [show w8 (at_ wSys) (aKey + 8 * i) = .ld .b8 (at_ wSys) (aKey + 8 * i) from rfl,
          ld_at hsys2, ofNat_off _ (by have : aKey = 8 := rfl; omega), ← Nat.add_assoc] at a
        rw [b]; exact a,
       ⟨num, hnum_ld, hlt123⟩,
       ⟨x, y, hx, hy, by rwa [UInt64.ofNat_toNat], lenb, rfl, fun i hi => by
        obtain ⟨z, a, b⟩ := pk i hi
        rw [show w8 (at_ wData) (0 + 8 * i) = .ld .b8 (at_ wData) (0 + 8 * i) from rfl,
          ld_at w2_, ofNat_off _ (by omega), in_load K4w K2.flat sigLow (by omega), Nat.zero_add] at a
        rw [b]; exact a⟩,
       ⟨by rwa [UInt64.ofNat_toNat], Nb, len_pos, count_fit⟩⟩
    exact Stakers.in_ed L2 F later_low rsys kb hEd2
  -- Step 6: Run the signature loop over `0 .. nSigs.toNat`.
  obtain ⟨m11, h11, h⟩ := Res.bind_ok h
  have hInv0 : VouchSigInv m10 m10 wBase sigLen.toNat holders nv nSigs.toNat 0 msg :=
    ⟨.refl K10.flat, m10I, w10, 0, m10S, fun _ _ hbit => by simp at hbit⟩
  have hInv : VouchSigInv m10 m11 wBase sigLen.toNat holders nv nSigs.toNat nSigs.toNat msg := by
    rcases unless_ok h11 with ⟨t0, rfl⟩ | ⟨t0, h11⟩
    · obtain ⟨a, ha, hb⟩ := eq_held t0
      rw [at_val, m10c] at ha; cases ha
      have h0 : nSigs.toNat = 0 := by
        have hx := congrArg UInt64.toNat (Option.some.inj hb).symm
        rw [lit_toNat (by omega)] at hx; exact hx
      rw [h0] at hInv0 ⊢; exact hInv0
    · obtain ⟨a, b, ha, hb, hne⟩ := eq_false t0
      rw [at_val, m10c] at ha; cases ha; cases hb
      have hpos : 0 < nSigs.toNat := Nat.pos_of_ne_zero fun z => hne (by rw [z])
      exact vouch_sig_loop K10.flat m10w m10l m10hol m10N m10c m10msg hmlen
        (by unfold wBase; omega) lenb hnv ⟨rhol.1, by omega⟩ Nb _ _ 0 hpos hInv0 h11
  have L11nv : Keeps laterNoVault m m11 := L10nv.trans (to_laterNoVault hInv.keeps (by decide))
  -- Step 7: Popcount loop + `must 131 (le et (at_ wK))`.
  obtain ⟨sFin, hsFin, hsFin_inv⟩ := hInv.seen
  obtain ⟨m12, h12, h⟩ := Res.bind_ok h
  obtain ⟨_, v12, wk12, K12⟩ := put_word (by decide) hInv.keeps.flat h12; cases v12
  have hs12 : wd m12 wSeen = some sFin := (K12.wd hInv.keeps.flat (by decide) (by decide)).trans hsFin
  obtain ⟨m13, h13, h14⟩ := Res.bind_ok h
  have hPop : Keeps [(wK, 8), (wSeen, 8)] m12 m13 ∧ wd m13 wK = some (.ofNat (popcountAux 64 sFin.toNat)) := by
    rcases unless_ok h13 with ⟨t0, rfl⟩ | ⟨t0, h13⟩
    · obtain ⟨a, ha, hb⟩ := eq_held t0
      rw [at_val, hs12] at ha; cases ha; cases hb
      rw [show (UInt64.ofNat 0).toNat = 0 from rfl, popcountAux_zero]; exact ⟨.refl K12.flat, wk12⟩
    · exact pop_loop (seen0 := sFin) _ _ K12.flat wk12 hs12 (by simp) h13
  obtain ⟨K13, wk13⟩ := hPop
  have L13nv : Keeps laterNoVault m m13 := (L11nv.trans (to_laterNoVault K12 (by decide))).trans (to_laterNoVault K13 (by decide))
  obtain ⟨t131, eu14⟩ := must_ok h14
  rw [eu14]
  have ht_le : tv ≤ popcountAux 64 sFin.toNat := by
    obtain ⟨a, b, ha, hb, hle⟩ := le_held t131
    rw [het m13 L13nv] at ha; cases ha
    rw [at_val, wk13] at hb
    rw [← Option.some.inj hb] at hle
    have hpc := popcountAux_le 64 sFin.toNat
    have hle' : (UInt64.ofNat tv).toNat ≤ (UInt64.ofNat (popcountAux 64 sFin.toNat)).toNat := hle
    rwa [lit_toNat (by omega), lit_toNat (by omega)] at hle'
  refine ⟨L13nv, ?_, by rw [← roster_tag_bytes htag]; exact hsame⟩
  refine ⟨hsame, sigIx.toNat, wBase, sigLen.toNat, nSigs.toNat, by rwa [UInt64.ofNat_toNat], hEd,
    (List.range 64).filter fun j => decide (sFin.toNat / 2 ^ j % 2 = 1),
    List.nodup_range.filter _, by rw [← popcountAux_eq_filter]; exact ht_le, fun k hk => ?_⟩
  obtain ⟨hkr, hbit⟩ := List.mem_filter.mp hk
  obtain ⟨hkn, e, he, hcs⟩ := hsFin_inv k (List.mem_range.mp hkr) (of_decide_eq_true hbit)
  refine ⟨hkn, e, he, ?_⟩
  -- Transport `CommitteeSigned` from `m10` back to `m` via `L10 : Keeps later m m10`.
  have hew : ∀ j, j < 7 → entryWord m10 (wBase + 2 + 14 * e) j = entryWord m (wBase + 2 + 14 * e) j := fun j hj => by
    unfold entryWord; rw [later_input_load F L10 (by unfold wBase; omega)]
  have wBound : input ≤ wBase ∧ wBase < 2 ^ 41 := by unfold wBase; omega
  have h2lt : entryWord m (wBase + 2 + 14 * e) 2 + 32 ≤ sigLen.toNat := by rw [← hew 2 (by decide)]; exact hcs.bounds.1
  have h4lt : entryWord m (wBase + 2 + 14 * e) 4 + entryWord m (wBase + 2 + 14 * e) 5 ≤ sigLen.toNat := by
    rw [← hew 4 (by decide), ← hew 5 (by decide)]; exact hcs.bounds.2
  have h5eq : entryWord m (wBase + 2 + 14 * e) 5 = msg.length := by rw [← hew 5 (by decide)]; exact hcs.long
  refine ⟨⟨by rw [← hew 1 (by decide)]; exact hcs.here.1,
           by rw [← hew 3 (by decide)]; exact hcs.here.2.1,
           by rw [← hew 6 (by decide)]; exact hcs.here.2.2⟩,
          ⟨h2lt, h4lt⟩, ?_, h5eq, ?_⟩
  · have := hcs.key
    rw [hew 2 (by decide), later_input_dg L10 (by omega),
      later_input_dg L10 (by omega)] at this
    exact this
  · have := hcs.said
    rw [hew 4 (by decide), later_input_bytes L10 (by omega)] at this
    exact this

/-- Changing the count passed to the handler without changing the roster count
fails the first guard, before any hash or instruction lookup. -/
#tooth tooth_wrong_roster_size : ∀ {tag : String} {sigIxOff root : Nat} {en et : E},
    wd m wN ≠ en.val m →
    (vouchedBy tag sigIxOff en et root 40).eval S statements (n + 1) d m ≠ .ok m' := by
  intro tag sigIxOff root en et bad run
  obtain ⟨_,guard,_⟩ := Res.bind_ok run
  obtain ⟨_,left,right⟩ := eq_held (must_ok guard).1
  exact bad ((at_val m wN).symm.trans (left.trans right.symm))

/-- The ninth byte can alias a short tag because machine shifts wrap. -/
#tooth tooth_long_domain_alias :
    "SSQMEMB1S".toUTF8.size > 8 ∧ word "SSQMEMB1S" = word "SSQMEMB1" := by
  decide +kernel

end VouchedByProof

/-- A committee with fewer than `q` distinct signed seats can never satisfy `Vouched`. -/
#tooth tooth_vouched_insufficient_quorum :
    ∀ {K : List UInt8 → Nat → UInt64} {g : GuestMem} {vault sys holders D : Nat}
      {tag : String} {sigIxOff n t root : Nat} {msg : List UInt8},
      n < t → ¬ Vouched K g vault sys holders D tag sigIxOff n t root msg := by
  intro K g vault sys holders D tag sigIxOff n t root msg hlt ⟨_, _, _, _, _, _, _, signed, hnd, hle, hall⟩
  have hsub : ∀ j ∈ signed, j ∈ List.range n := fun j hj => List.mem_range.mpr (hall j hj).1
  have hcard : signed.length ≤ (List.range n).length := by
    have hlen : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a l₁ ih =>
        intro l₂ hnd' hsub'
        rw [List.nodup_cons] at hnd'
        have ha : a ∈ l₂ := hsub' a List.mem_cons_self
        have hsub2 : ∀ x ∈ l₁, x ∈ l₂.erase a := fun x hx =>
          List.mem_erase_of_ne (fun e => by subst e; exact hnd'.1 hx) |>.mpr (hsub' x (List.mem_cons_of_mem _ hx))
        have h1 := ih (l₂.erase a) hnd'.2 hsub2
        have h2 : (l₂.erase a).length + 1 = l₂.length := by
          rw [List.length_erase_of_mem ha]; exact Nat.sub_add_cancel (List.length_pos_of_mem ha)
        simp only [List.length_cons]; omega
    exact hlen signed (List.range n) hnd hsub
  rw [List.length_range] at hcard
  omega

/-- When `f ≥ q` (here `n = 4, f = 3, q = 3`), a 3-seat quorum can be formed entirely by faulty
seats (`off = fun j => decide (j < 3)`), defeating honest-seat extraction. -/
#tooth tooth_committee_over_f_faulty :
    let off : Nat → Bool := fun j => decide (j < 3)
    let signed : List Nat := [0, 1, 2]
    signed.Nodup ∧ 3 ≤ signed.length ∧ (∀ j ∈ signed, j < 4) ∧
    (List.range 4).countP off ≤ 3 ∧ ∀ j ∈ signed, off j = true := by
  decide

#assert_std_axioms popcountAux_eq_filter committee_quorum_has_honest SoundCommittee.f_lt_q
  soundNumbers_ok roster_tag_bytes vouchedBy_ok tooth_wrong_roster_size tooth_long_domain_alias
  tooth_vouched_insufficient_quorum tooth_committee_over_f_faulty

end SolanaLift.Vault.Settle
