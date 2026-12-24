-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Leaves
import SolanaLift.Vault.Settles

/-!
# What an account's way home reads

The escape of an account that crossed (`Crossing.escape`) reads openings at places that it is told. A run of the handler (`Sweep`) says of each such piece only from which memory it ran, and what it wrote.
Here is what each does with that memory:

* `brought_ok`: the bytes that it is told of are in the input;
* `sees_ok`: the account's record is opened in the state that is open, it is of a Solana account, and its lamports are added to what comes home;
* `inst_ok`: an instance's record is opened there, it is of an account of a key, and the state that is open next is the one that it stands at.

An opening is `Rooted`: the state is the root over it, by the ledger's hash.
-/

namespace SolanaLift.Vault.Crossing
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

section
variable {S : Runtime} {n d : Nat} {g m : GuestMem}

/-- The digest at `p` is the root of a state over the opening at `o`, which took in `ib` entries. -/
def Rooted (g : GuestMem) (root : Dg) (o ib : Nat) : Prop :=
  root = chain turbo [chain turbo [openAcc g o (slotOf (dgAt4 g (.ofNat (o + 96)))), dgAt4 g (.ofNat o), openIn g o ib], dgAt4 g (.ofNat (o + 32)), openEnd g o]

theorem far_opened {p k : Nat} (h : input ≤ p) : Off openedW p k := fun w hw => by
  have : ∀ w ∈ openedW, w.1 + w.2 ≤ input := by decide
  exact .inr (Nat.le_trans (this w hw) h)

theorem heap_far {p k : Nat} (h : input ≤ p) : Off [(heap, 32768)] p k := off_heap h

/-- The words of a digest that is read. -/
theorem slot_of_low (F : Flat g) {o : Nat} {pl : UInt64} (h : g.load .b4 (.ofNat (o + 96)) = some pl) (h8 : ∃ x, wd g (o + 96) = some x) : pl.toNat = slotOf (dgAt4 g (.ofNat (o + 96))) := by
  obtain ⟨x, hx⟩ := h8
  rw [slot_low F hx h]
  show _ = (dgAt4 g (.ofNat (o + 96))).a.toNat % 2 ^ depth
  unfold dgAt4; rw [show g.load .b8 (.ofNat (o + 96)) = some x from hx]; rfl

/-- An account's opening, with where the record is read from then on. -/
theorem opened_ok {o ib : Nat} (F : Flat g) (ho : input ≤ o ∧ o < 2 ^ 41) (ha : wd g xAt = some (.ofNat o)) (hb : ∃ x, wd g zInbox = some x ∧ x.toNat = ib)
    (h : (Stm.call fAccount).eval S statements (n + 1) d g = .ok m) :
    Keeps openedW g m ∧ wd m xAt = some (.ofNat (o + 1312)) ∧ wd m zOpening = some (.ofNat o) ∧
      (∃ pl, g.load .b4 (.ofNat (o + 96)) = some pl ∧ ((∃ x, wd g (o + 96) = some x) → pl.toNat = slotOf (dgAt4 g (.ofNat (o + 96))) ∧ Rooted g (dgAt4 g (.ofNat zState)) o ib)) ∧
      ∀ {q : GuestMem} {w : MemWidth} {j : Nat}, Keeps [(heap, 32768)] g q → wd q zOpening = some (.ofNat o) → j < 1000 → (E.ld w rec_ j).val q = g.load w (.ofNat (o + 96 + j)) := by
  obtain ⟨n', d', m', e, r⟩ := Runs.called (fs := statements) (b := accountF) (k := []) rfl (Runs.one h)
  cases r
  cases n' with
  | zero => cases e
  | succ n' =>
  obtain ⟨K, z, a, pl, hp, root⟩ := account_ok F ho ha hb e
  refine ⟨K, a, z, ⟨pl, hp, fun h8 => ?_⟩, fun {q w j} Kq hz hj => ?_⟩
  · have sl := slot_of_low F hp h8
    exact ⟨sl, by unfold Rooted; rw [← sl]; exact root⟩
  show (((at_ zOpening).val q).bind fun x => some (x + 96)).bind (fun a => q.load w (a + off (.ofNat j))) = _
  rw [at_val, hz]
  show q.load w (UInt64.ofNat o + .ofNat 96 + off (.ofNat j)) = _
  rw [off_nat (by omega), ofNat_add, ofNat_add]
  exact Kq.load F (by rw [lit_toNat (by omega)]; exact heap_far (by omega))

theorem opened_heap (K : Keeps openedW g m) : Keeps [(heap, 32768)] g m := K.widen fun w hw => ⟨_, List.mem_singleton_self _, by
  have : ∀ w ∈ openedW, heap ≤ w.1 ∧ w.1 + w.2 ≤ heap + 32768 := by decide
  exact this w hw⟩

/-- A word that is put somewhere, and what it leaves. -/
theorem put_heap {p : Nat} {e : E} (hp : heap ≤ p ∧ p + 8 ≤ heap + 32768) (F : Flat g) (h : (put p e).eval S statements (n + 1) d g = .ok m) :
    ∃ v, e.val g = some v ∧ wd m p = some v ∧ Keeps [(p, 8)] g m ∧ Keeps [(heap, 32768)] g m := by
  have h0 : heap = 12884901888 := rfl
  obtain ⟨v, a, b, k⟩ := put_word (by omega) F h
  exact ⟨v, a, b, k, k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; exact hp⟩⟩

/-- **The bytes that are told are in the input**, and not in the heap. -/
theorem brought_ok {o f : Nat} (F : Flat g) (ha : wd g xAt = some (.ofNat o)) (hf : wd g xFrom = some (.ofNat f)) (ho : input ≤ o ∧ o ≤ 2 ^ 40) (hf' : input ≤ f ∧ f < 2 ^ 40)
    (h : brought.eval S statements (n + 1) d g = .ok m) : ∃ b, wd m xBytes = some (.ofNat b) ∧ input ≤ b ∧ b < 2 ^ 40 + 2 ^ 33 := by
  obtain ⟨m1, h1, h⟩ := all_ok h
  rw [(must_ok h1).2] at h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨-, -, -, k2, -⟩ := put_heap (p := xNeed) (by decide) F h2
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨v, hv, w3, k3, -⟩ := put_heap (p := xAt) (by decide) k2.flat h3
  obtain ⟨x, y, hx, hy, rfl⟩ := Life.bin_some hv
  rw [at_val, k2.wd F (by decide) (by decide), ha] at hx
  cases hx; cases hy
  have w3 : wd m3 xAt = some (.ofNat (o + 1)) := w3.trans (congrArg some (ofNat_add o 1))
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨-, -, -, k4, -⟩ := put_heap (p := xLeft) (by decide) k3.flat h4
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨le1, e5⟩ := must_ok h5
  rw [e5] at h
  have a4 : wd m4 xAt = some (.ofNat (o + 1)) := by rw [k4.wd k3.flat (by decide) (by decide)]; exact w3
  have f4 : wd m4 xFrom = some (.ofNat f) := by rw [k4.wd k3.flat (by decide) (by decide), k3.wd k2.flat (by decide) (by decide), k2.wd F (by decide) (by decide)]; exact hf
  obtain ⟨m6, h6, h⟩ := all_ok h
  obtain ⟨m7, h7, h⟩ := all_ok h
  rw [(must_ok h).2]
  -- Whichever way.
  have back : ∀ {q : GuestMem}, (.unless (Kit.ne (at_ xNeed) 1) <| .all [
      must 262 (Kit.eq (at_ xLeft) 8), must 263 (Kit.le (w4 (at_ xAt) + w4 (at_ xAt) 4) (w8 (at_ xFrom) aLen)),
      put xBytes (at_ xFrom + lit aData + w4 (at_ xAt)), put xLen (w4 (at_ xAt) 4)] : Stm).eval S statements (n + 1) d q = .ok m7 → Flat q → wd q xFrom = some (.ofNat f) →
      (∃ b, wd q xBytes = some (.ofNat b) ∧ input ≤ b ∧ b < 2 ^ 40 + 2 ^ 33) ∨ (Kit.ne (at_ xNeed) 1).val q = some false → ∃ b, wd m7 xBytes = some (.ofNat b) ∧ input ≤ b ∧ b < 2 ^ 40 + 2 ^ 33 := by
    intro q h7 Fq fq was
    rcases unless_ok h7 with ⟨t, rfl⟩ | ⟨-, h7⟩
    · rcases was with was | was
      · exact was
      · rw [t] at was; cases was
    · obtain ⟨u1, q1, h7⟩ := all_ok h7
      rw [(must_ok q1).2] at h7
      obtain ⟨u2, q2, h7⟩ := all_ok h7
      rw [(must_ok q2).2] at h7
      obtain ⟨u3, q3, h7⟩ := all_ok h7
      obtain ⟨v, hv, w, k, -⟩ := put_heap (p := xBytes) (by decide) Fq q3
      obtain ⟨x, y, hx, hy, rfl⟩ := Life.bin_some hv
      obtain ⟨x', z, hx', hz, rfl⟩ := Life.bin_some hx
      rw [at_val, fq] at hx'
      cases hx'; cases hz
      have y32 : y.toNat < 2 ^ 32 := by
        simp only [w4, E.val, Option.bind_eq_some_iff] at hy
        obtain ⟨a, -, hy⟩ := hy
        rw [(load_some Fq hy).2]; exact UInt32.toNat_toUInt64 _ ▸ UInt32.toNat_lt _
      obtain ⟨-, -, -, k', -⟩ := put_heap (p := xLen) (by decide) k.flat h7
      refine ⟨f + aData + y.toNat, ?_, by omega, by have : aData = 88 := rfl; omega⟩
      rw [k'.wd k.flat (by decide) (by decide), w]
      show some (UInt64.ofNat f + UInt64.ofNat aData + y) = _
      rw [ofNat_add, ← ofNat_add (f + aData) y.toNat, UInt64.ofNat_toNat]
  rcases unless_ok h6 with ⟨t, e6⟩ | ⟨t, h6⟩
  · rw [e6] at h7
    refine back h7 k4.flat f4 (.inr ?_)
    obtain ⟨x, y, hx, hy, ne⟩ := ne_held t
    obtain ⟨x', y', hx', hy', le⟩ := Test.held le1
    have hx' : (at_ xNeed).val m4 = some x' := hx'
    rw [hx] at hx'; cases hx'
    cases hy; cases hy'
    have le : x ≤ 1 := of_decide_eq_true le
    have : x = 1 := by
      rw [UInt64.le_iff_toNat_le] at le
      have : x.toNat ≠ 0 := fun e => ne (UInt64.toNat_inj.mp e)
      exact UInt64.toNat_inj.mp (by show x.toNat = 1; have : (1 : UInt64).toNat = 1 := rfl; omega)
    subst this
    show ((at_ xNeed).val m4).bind (fun x => ((lit 1).val m4).map fun y => evalJcc64 .ne x y) = some false
    rw [hx]; rfl
  · obtain ⟨u1, q1, h6⟩ := Res.bind_ok h6
    obtain ⟨v, hv, w, k, -⟩ := put_heap (p := xBytes) (by decide) k4.flat q1
    rw [at_val, a4] at hv; cases hv
    obtain ⟨-, -, -, k', -⟩ := put_heap (p := xLen) (by decide) k.flat h6
    refine back h7 k'.flat (by rw [k'.wd k.flat (by decide) (by decide), k.wd k4.flat (by decide) (by decide)]; exact f4) (.inl ⟨o + 1, ?_, by omega, by omega⟩)
    rw [k'.wd k.flat (by decide) (by decide)]; exact w

theorem dgAt4_words {p : Nat} (F : Flat g) (h : ∀ i, i < 4 → ∃ x, wd g (p + 8 * i) = some x) : dgAt4 g (.ofNat p) = dgOf g (.ofNat p) := by
  obtain ⟨a, h0⟩ := h 0 (by decide); obtain ⟨b, h1⟩ := h 1 (by decide); obtain ⟨c, h2⟩ := h 2 (by decide); obtain ⟨e, h3⟩ := h 3 (by decide)
  rw [dgAt4_of (p := p) h0 h1 h2 h3]
  exact (dgOf_load F (x := fun j => [a, b, c, e].getD j 0) fun j hj => by
    rw [ofNat_add]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3).symm

theorem dgAt4_same {p q : Nat} (h : ∀ i, i < 4 → ∃ x, wd m (p + 8 * i) = some x ∧ wd g (q + 8 * i) = some x) : dgAt4 m (.ofNat p) = dgAt4 g (.ofNat q) := by
  obtain ⟨a, a0, b0⟩ := h 0 (by decide); obtain ⟨b, a1, b1⟩ := h 1 (by decide); obtain ⟨c, a2, b2⟩ := h 2 (by decide); obtain ⟨e, a3, b3⟩ := h 3 (by decide)
  rw [dgAt4_of (p := p) a0 a1 a2 a3, dgAt4_of (p := q) b0 b1 b2 b3]

/-- Four words from the input to the heap, one by one. -/
theorem copied_words {out : Nat} {e : E} {b oe : Nat} (F : Flat g) (hp : heap ≤ out ∧ out + 32 ≤ input) (he : ∀ q, Keeps [(out, 32)] g q → e.val q = some (.ofNat b)) (hb : input ≤ b ∧ b < 2 ^ 41) (ho : oe + 32 < 32768)
    (h : (copy 32 (lit out) e 0 oe).eval S statements (n + 1) d g = .ok m) : Keeps [(out, 32)] g m ∧ ∀ i, i < 4 → ∃ x, wd m (out + 8 * i) = some x ∧ wd g (b + oe + 8 * i) = some x := by
  have i0 : input = 17179869184 := rfl
  rw [copy32] at h
  have one : ∀ {i : Nat} {q r : GuestMem} {n d : Nat}, i < 4 → Keeps [(out, 32)] g q → (Stm.st .b8 (lit out) (0 + 8 * i) (.ld .b8 e (oe + 8 * i))).eval S statements (n + 1) d q = .ok r →
      Keeps [(out + 8 * i, 8)] q r ∧ Keeps [(out, 32)] g r ∧ ∃ x, wd r (out + 8 * i) = some x ∧ wd g (b + oe + 8 * i) = some x := fun {i q r n d} hi k h => by
    have h := Res.of_ok h
    simp only [E.val, he q k, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp', x, hx, h⟩ := h
    cases hp'
    rw [ofNat_off _ (by omega), Nat.zero_add] at h
    rw [ofNat_off _ (by omega), ← Nat.add_assoc, k.load F (by rw [lit_toNat (by omega)]; intro w hw; cases List.mem_singleton.1 hw; exact .inr (by simp only; omega))] at hx
    have ks := store_keeps k.flat h
    rw [lit_toNat (by omega)] at ks
    exact ⟨ks, k.trans (ks.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; simp only [size]; omega⟩), x, store_load k.flat h, hx⟩
  obtain ⟨m0, h0, h⟩ := all_ok h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h3⟩ := all_ok h
  obtain ⟨-, K0, x0, a0, b0⟩ := one (i := 0) (by decide) (.refl F) h0
  obtain ⟨k1, K1, x1, a1, b1⟩ := one (i := 1) (by decide) K0 h1
  obtain ⟨k2, K2, x2, a2, b2⟩ := one (i := 2) (by decide) K1 h2
  obtain ⟨k3, K3, x3, a3, b3⟩ := one (i := 3) (by decide) K2 h3
  have st : ∀ {i j : Nat} {q r : GuestMem}, i < 4 → j < 4 → i ≠ j → Flat q → Keeps [(out + 8 * j, 8)] q r → wd r (out + 8 * i) = wd q (out + 8 * i) := fun hi hj ne Fq k =>
    k.wd Fq (by omega) fun w hw => by cases List.mem_singleton.1 hw; simp only; omega
  refine ⟨K3, fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact ⟨x0, by rw [st (by decide) (by decide) (by decide) K2.flat k3, st (by decide) (by decide) (by decide) K1.flat k2, st (by decide) (by decide) (by decide) K0.flat k1]; exact a0, b0⟩
  · exact ⟨x1, by rw [st (by decide) (by decide) (by decide) K2.flat k3, st (by decide) (by decide) (by decide) K1.flat k2]; exact a1, b1⟩
  · exact ⟨x2, by rw [st (by decide) (by decide) (by decide) K2.flat k3]; exact a2, b2⟩
  · exact ⟨x3, a3, b3⟩

/-- The record at `o` in the opening there: its block `i`. -/
abbrev blockAt (g : GuestMem) (o i : Nat) : Dg := dgAt4 g (.ofNat (o + 96 + 32 * i))

/-- **The account is in the state that is open**, a Solana account at its own address, and all its lamports are more of what comes home. -/
theorem sees_ok {o ib a : Nat} (F : Flat g) (ho : input ≤ o ∧ o + 1312 < 2 ^ 41) (ha : wd g xAt = some (.ofNat o)) (hb : ∃ x, wd g zInbox = some x ∧ x.toNat = ib) (hk : wd g xKey = some (.ofNat a)) (hA : input ≤ a ∧ a < 2 ^ 41)
    (h : sees.eval S statements (n + 1) d g = .ok m) : ∃ x l : UInt64, wd g zLamports = some l ∧ Rooted g (dgAt4 g (.ofNat zState)) o ib ∧ blockAt g o 0 = dgOf g (.ofNat (a + aKey)) ∧ (blockAt g o 2).a = 1#64 ∧
      (blockAt g o 2).b = x.toBitVec ∧ wd m zLamports = some (l + x) ∧ l.toNat + x.toNat < 2 ^ 64 ∧ wd m xAt = some (.ofNat (o + 1312)) := by
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨K1, a1, z1, ⟨pl, hp, sl⟩, rd⟩ := opened_ok F ⟨ho.1, by omega⟩ ha hb h1
  have H1 := opened_heap K1
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨e2, sm⟩ := same_words h2
  rw [e2] at h
  have key : ∀ i, i < 4 → ∃ x, wd g (o + 96 + 8 * i) = some x ∧ wd g (a + aKey + 8 * i) = some x := fun i hi => by
    obtain ⟨x, p, q⟩ := sm i hi
    refine ⟨x, ?_, ?_⟩
    · have p := (rd (w := .b8) (j := 0 + 8 * i) H1 z1 (by omega)).symm.trans p
      rwa [Nat.zero_add] at p
    · have q : (E.ld .b8 (at_ xKey) (aKey + 8 * i)).val m1 = some x := q
      rw [ld_at (by rw [K1.wd F (by decide) (by decide)]; exact hk), ofNat_off _ (by simp only [aKey]; omega)] at q
      rw [← q, Nat.add_assoc]
      exact (H1.load F (by rw [lit_toNat (by simp only [aKey]; omega)]; exact heap_far (by omega))).symm
  obtain ⟨-, root⟩ := sl (by obtain ⟨x, p, -⟩ := key 0 (by decide); exact ⟨x, p⟩)
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨t3, e3⟩ := must_ok h3
  rw [e3] at h
  obtain ⟨m4, h4, h⟩ := all_ok h
  rw [(must_ok h4).2] at h
  obtain ⟨m5, h5, h⟩ := all_ok h
  have wd8 : ∀ {q : GuestMem}, Keeps [(heap, 32768)] g q → wd q zOpening = some (.ofNat o) → ∀ j, j < 1000 → (w8 rec_ j).val q = wd g (o + 96 + j) := fun Kq z j hj => rd (w := .b8) Kq z hj
  obtain ⟨-, k5⟩ := copied_ok (out := zX) (e := rec_) (b := o + 96) (oe := 32) K1.flat (by decide) (fun q k => by
    show ((at_ zOpening).val q).bind (fun x => some (x + 96)) = _
    rw [at_val, k.wd K1.flat (by decide) (by decide), z1]; show some (UInt64.ofNat o + .ofNat 96) = _; rw [ofNat_add]) (by omega) (by decide) h5
  have H5 : Keeps [(heap, 32768)] g m5 := H1.trans (k5.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; decide⟩)
  have z5 : wd m5 zOpening = some (.ofNat o) := by rw [k5.wd K1.flat (by decide) (by decide)]; exact z1
  obtain ⟨m6, h6, h⟩ := all_ok h
  obtain ⟨t6, e6⟩ := must_ok h6
  rw [e6] at h
  obtain ⟨v, hv, w7, k7, -⟩ := put_heap (p := zLamports) (by decide) k5.flat h
  obtain ⟨l, x, hl, hx, rfl⟩ := Life.bin_some hv
  rw [wd8 H5 z5 _ (by decide)] at hx
  have ll : wd g zLamports = some l := by
    rw [at_val, k5.wd K1.flat (by decide) (by decide), K1.wd F (by decide) (by decide)] at hl; exact hl
  obtain ⟨u, u1, u2⟩ := eq_held t3
  rw [wd8 H1 z1 _ (by decide)] at u1
  cases u2
  refine ⟨x, l, ll, root, ?_, ?_, ?_, w7, ?_, ?_⟩
  · rw [show blockAt g o 0 = dgAt4 g (.ofNat (o + 96)) from rfl, dgAt4_words F fun i hi => by obtain ⟨x, p, -⟩ := key i hi; exact ⟨x, p⟩]
    refine Life.dg4_congr fun j hj => ?_
    obtain ⟨x, p, q⟩ := key j hj
    rw [ofNat_add, ofNat_add, wAt_load F p, wAt_load F q]
  · show ((g.load .b8 (.ofNat (o + 96 + 64))).getD 0).toBitVec = _
    rw [show g.load .b8 (.ofNat (o + 96 + 64)) = _ from u1]; rfl
  · show ((g.load .b8 (.ofNat (o + 96 + 64) + 8)).getD 0).toBitVec = _
    rw [show UInt64.ofNat (o + 96 + 64) + 8 = .ofNat (o + 96 + 72) from ofNat_add _ 8, show g.load .b8 (.ofNat (o + 96 + 72)) = _ from hx]; rfl
  · obtain ⟨y, z, hy, hz, le⟩ := Test.held t6
    have hy := (wd8 H5 z5 72 (by decide)).symm.trans hy
    rw [hx] at hy; cases hy
    obtain ⟨p, q, hp', hq, rfl⟩ := Life.bin_some hz
    cases hp'
    rw [hl] at hq; cases hq
    have le : x ≤ 0xffffffffffffffff - l := of_decide_eq_true le
    have := l.toNat_lt
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl]; omega), show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl] at le
    omega
  · rw [k7.wd k5.flat (by decide) (by decide), k5.wd K1.flat (by decide) (by decide)]; exact a1

/-- This program's account, by the words of its owner, or not. -/
def OwnedAt (g : GuestMem) (a pr : Nat) : Prop := ∀ j, j < 4 → ∃ x, wd g (a + (aOwner + 8 * j)) = some x ∧ wd g (pr + 8 * j) = some x

/-- The state that is open after an instance's: the one that its record in the ledger has, or where proofs left it, as the record of what left it says (`Went`). -/
def Stood (g : GuestMem) (a pr : Nat) (was now : Dg) : Prop :=
  (now = was ∧ (OwnedAt g a pr → wd g (a + wLegs) = some 0)) ∨ (now = dgAt4 g (.ofNat (a + wStands)) ∧ OwnedAt g a pr ∧ ∃ x, wd g (a + wLegs) = some x ∧ x ≠ 0)

theorem stands_ok {a pr : Nat} (F : Flat g) (hc : wd g (table + 56) = some (.ofNat a)) (hp : wd g idAt = some (.ofNat pr)) (hA : input ≤ a ∧ a + 10328 < 2 ^ 41) (hP : input ≤ pr ∧ pr + 32 < 2 ^ 41)
    (h : (stands 0).eval S statements (n + 1) d g = .ok m) : Keeps [(zOne, 8), (zState, 32)] g m ∧ Stood g a pr (dgAt4 g (.ofNat zState)) (dgAt4 m (.ofNat zState)) := by
  have h : (ifOwned went (.unless (Kit.eq (w8 went wLegs) 0) (copy 32 (lit zState) went 0 wStands)) .skip).eval S statements (n + 1) d g = .ok m := h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨v, hv, w1, k1, H1⟩ := put_heap (p := zOne) (by decide) F h1
  cases hv
  have hw : ∀ {q : GuestMem}, Keeps [(zOne, 8)] g q → went.val q = some (.ofNat a) := fun k => by
    show (at_ (table + 8 * 7)).val _ = _
    rw [at_val, k.wd F (by decide) (by decide)]; exact hc
  have hpid : ∀ {q : GuestMem}, Keeps [(zOne, 8)] g q → pid.val q = some (.ofNat pr) := fun k => by
    show (at_ idAt).val _ = _
    rw [at_val, k.wd F (by decide) (by decide)]; exact hp
  have off1 : ∀ {p k : Nat}, input ≤ p → Off [(zOne, 8)] p k := fun h w hw => by
    cases List.mem_singleton.1 hw; exact .inr (Nat.le_trans (by decide) h)
  have rd : ∀ {q : GuestMem} {e : E} {b o : Nat} {w : MemWidth}, Keeps [(zOne, 8)] g q → e.val q = some (.ofNat b) → input ≤ b → b + o < 2 ^ 42 → o < 32768 → (E.ld w e o).val q = g.load w (.ofNat (b + o)) := fun {q e b o w} k he h1 h2 h3 => by
    show (e.val q).bind (fun a => q.load w (a + off (.ofNat o))) = _
    rw [he]; show q.load w (UInt64.ofNat b + off (.ofNat o)) = _
    rw [ofNat_off _ h3]; exact k.load F (by rw [lit_toNat (by omega)]; exact off1 (by omega))
  obtain ⟨m2, h2, h⟩ := all_ok h
  -- Whether it is this program's.
  let D' (i : Nat) : E := .bin .xor (w8 went (aOwner + 8 * i)) (w8 pid (8 * i))
  have dv : ∀ {i : Nat} {x : UInt64}, i < 4 → (D' i).val m1 = some x → ∃ u v, wd g (a + (aOwner + 8 * i)) = some u ∧ wd g (pr + 8 * i) = some v ∧ x = u ^^^ v := fun {i x} hi h => by
    obtain ⟨u, v, hu, hv, rfl⟩ := Life.bin_some h
    have hu := (rd (w := .b8) k1 (hw k1) hA.1 (by simp only [aOwner]; omega) (by simp only [aOwner]; omega)).symm.trans hu
    have hv := (rd (w := .b8) k1 (hpid k1) hP.1 (by omega) (by omega)).symm.trans hv
    exact ⟨u, v, hu, hv, rfl⟩
  have split_ : ∀ {b : Bool}, (Kit.ne (.bin .or (.bin .or (D' 0) (D' 1)) (.bin .or (D' 2) (D' 3))) 0).val m1 = some b → (b = false ↔ OwnedAt g a pr) := fun {b} h => by
    simp only [Kit.ne, Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    cases hy
    obtain ⟨p, q, hp', hq', rfl⟩ := Life.bin_some hx
    obtain ⟨p0, p1, h0, h1, rfl⟩ := Life.bin_some hp'
    obtain ⟨p2, p3, h2, h3, rfl⟩ := Life.bin_some hq'
    obtain ⟨u0, v0, a0, b0, rfl⟩ := dv (by decide) h0
    obtain ⟨u1, v1, a1, b1, rfl⟩ := dv (by decide) h1
    obtain ⟨u2, v2, a2, b2, rfl⟩ := dv (by decide) h2
    obtain ⟨u3, v3, a3, b3, rfl⟩ := dv (by decide) h3
    subst h
    constructor
    · intro z
      have z : ((u0 ^^^ v0) ||| (u1 ^^^ v1)) ||| ((u2 ^^^ v2) ||| (u3 ^^^ v3)) = 0 := by simpa [evalJcc64, Bop.val] using z
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Life.zero_or z
      intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact ⟨_, a0, b0⟩
      · exact ⟨_, a1, b1⟩
      · exact ⟨_, a2, b2⟩
      · exact ⟨_, a3, b3⟩
    · intro o
      have eq_ : ∀ {i u v : _}, i < 4 → wd g (a + (aOwner + 8 * i)) = some u → wd g (pr + 8 * i) = some v → u = v := fun hi hu hv => by
        obtain ⟨x, p, q⟩ := o _ hi; rw [hu] at p; rw [hv] at q; cases p; cases q; rfl
      rw [eq_ (by decide) a0 b0, eq_ (by decide) a1 b1, eq_ (by decide) a2 b2, eq_ (by decide) a3 b3]
      simp [evalJcc64, Bop.val]
  have same0 : ∀ {q : GuestMem}, Keeps [(zOne, 8)] g q → dgAt4 q (.ofNat zState) = dgAt4 g (.ofNat zState) := fun k => k.dg4At F (by decide) (by decide)
  have wide : ∀ {q : GuestMem}, Keeps [(zOne, 8)] g q → Keeps [(zOne, 8), (zState, 32)] g q := fun k => k.mono (by simp)
  -- What the mark is after it, and what is done for each.
  have last : ∀ {q : GuestMem} {v : UInt64}, Keeps [(zOne, 8)] g q → wd q zOne = some v → (v = 0 ∨ v = 1) → (v = 1 ↔ OwnedAt g a pr) →
      (Stm.all [.unless (Kit.ne (at_ zOne) 1) (.unless (Kit.eq (w8 went wLegs) 0) (copy 32 (lit zState) went 0 wStands)), .unless (Kit.ne (at_ zOne) 0) .skip]).eval S statements (n + 1) d q = .ok m →
      Keeps [(zOne, 8), (zState, 32)] g m ∧ Stood g a pr (dgAt4 g (.ofNat zState)) (dgAt4 m (.ofNat zState)) := fun {q v} k hv v01 own h => by
    obtain ⟨u, h1, h⟩ := all_ok h
    have eu : m = u := by
      rcases unless_ok h with ⟨-, e⟩ | ⟨-, e⟩
      · exact e
      · cases e; rfl
    subst eu
    have tv : ∀ {b : Bool}, (Kit.ne (at_ zOne) 1).val q = some b → b = decide (v ≠ 1) := fun h => by
      simp only [Kit.ne, Test.val, at_val, hv, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      cases hy; simp [evalJcc64]; rfl
    rcases unless_ok h1 with ⟨t, e⟩ | ⟨t, h1⟩
    · have t := tv t
      rw [e]
      have : v ≠ 1 := of_decide_eq_true t.symm
      exact ⟨wide k, .inl ⟨same0 k, fun o => absurd (own.2 o) this⟩⟩
    · have t := tv t
      have o := own.1 (Decidable.not_not.1 (of_decide_eq_false t.symm))
      have lg := rd (w := .b8) (o := wLegs) k (hw k) hA.1 (by have : wLegs = 104 := rfl; omega) (by decide)
      rcases unless_ok h1 with ⟨t, e⟩ | ⟨t, h1⟩
      · obtain ⟨x, hx, hy⟩ := eq_held t
        cases hy
        rw [e]
        exact ⟨wide k, .inl ⟨same0 k, fun _ => lg.symm.trans hx⟩⟩
      · obtain ⟨x, y, hx, hy, ne⟩ := eq_false t
        cases hy
        obtain ⟨-, kc⟩ := copied_ok (out := zState) (e := went) (b := a) (oe := wStands) k.flat (by decide) (fun q' k' => by
          show (at_ (table + 8 * 7)).val _ = _
          rw [at_val, k'.wd k.flat (by decide) (by decide), k.wd F (by decide) (by decide)]; exact hc) (by omega) (by decide) h1
        refine ⟨(wide k).trans (kc.mono (by simp)), .inr ⟨?_, o, x, lg.symm.trans hx, ne⟩⟩
        obtain ⟨-, wds⟩ := copied_words (out := zState) (e := went) (b := a) (oe := wStands) k.flat (by decide) (fun q' k' => by
          show (at_ (table + 8 * 7)).val _ = _
          rw [at_val, k'.wd k.flat (by decide) (by decide), k.wd F (by decide) (by decide)]; exact hc) (by omega) (by decide) h1
        refine (dgAt4_same fun i hi => ?_)
        obtain ⟨x, p, q'⟩ := wds i hi
        refine ⟨x, p, ?_⟩
        rw [← q', k.wd F (by have : wStands = 112 := rfl; omega) (off1 (by omega))]
  rcases unless_ok h2 with ⟨t, e⟩ | ⟨t, h2⟩
  · rw [e] at h
    exact last k1 w1 (.inl rfl) ⟨fun h => absurd h (by decide), fun o => by have := (split_ t).2 o; cases this⟩ h
  · obtain ⟨v, hv, w2, k2, -⟩ := put_heap (p := zOne) (by decide) k1.flat h2
    cases hv
    exact last (k1.trans k2) w2 (.inr rfl) ⟨fun _ => (split_ t).1 rfl, fun _ => rfl⟩ h

theorem Stood.back {q : GuestMem} {a pr : Nat} {x y : Dg} (F : Flat g) (K : Keeps [(heap, 32768)] g q) (hA : input ≤ a ∧ a + 10328 < 2 ^ 41) (hP : input ≤ pr ∧ pr + 32 < 2 ^ 41) (h : Stood q a pr x y) : Stood g a pr x y := by
  have w : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → wd q p = wd g p := fun h1 h2 => K.wd F (by omega) (heap_far h1)
  have a1 : wLegs = 104 := rfl
  have a2 : wStands = 112 := rfl
  have a3 : aOwner = 40 := rfl
  have own : OwnedAt q a pr ↔ OwnedAt g a pr := forall_congr' fun j => forall_congr' fun hj => by rw [w (by omega) (by omega), w (by omega) (by omega)]
  unfold Stood at *
  rwa [own, w (by omega) (by omega), K.dg4At F (by omega) (heap_far (by omega))] at h

/-- **An instance is in the state that is open**, under a key; what is held for it is noted, and its own state is open, where it stands. -/
theorem inst_ok (T : Tidy S) {i : Nat} (hi : i = 0 ∨ i = 1) {o ib a pr : Nat} (F : Flat g) (ho : input ≤ o ∧ o + 1312 < 2 ^ 41) (ha : wd g xAt = some (.ofNat o)) (hb : ∃ x, wd g zInbox = some x ∧ x.toNat = ib)
    (hc : i = 0 → wd g (table + 56) = some (.ofNat a)) (hp : wd g idAt = some (.ofNat pr)) (hA : input ≤ a ∧ a + 10328 < 2 ^ 41) (hP : input ≤ pr ∧ pr + 32 < 2 ^ 41)
    (h : (inst i).eval S statements (n + 1) d g = .ok m) : Rooted g (dgAt4 g (.ofNat zState)) o ib ∧ ((blockAt g o 2).a = 5#64 ∨ (blockAt g o 2).a = 6#64) ∧ wd m xAt = some (.ofNat (o + 1312)) ∧
      (∃ held, wd m (zBelow + 48 * i + 32) = some held ∧ held.toNat = lamportsOf (openRec g o)) ∧ (i = 0 → ∃ pl, wd m zBelow = some pl ∧ pl.toNat = slotOf (blockAt g o 0)) ∧
      (i = 0 → Stood g a pr (blockAt g o 4) (dgAt4 m (.ofNat zState))) ∧ (i = 1 → dgAt4 m (.ofNat zState) = blockAt g o 4) ∧ Keeps [(heap, 32768)] g m := by
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨K1, a1, z1, ⟨pl, hpl, sl⟩, rd⟩ := opened_ok F ⟨ho.1, by omega⟩ ha hb h1
  have H1 := opened_heap K1
  have wd8 : ∀ {q : GuestMem}, Keeps [(heap, 32768)] g q → wd q zOpening = some (.ofNat o) → ∀ j, j < 1000 → (w8 rec_ j).val q = wd g (o + 96 + j) := fun Kq z j hj => rd (w := .b8) Kq z hj
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨e2, sm⟩ := same_words h2
  rw [e2] at h
  obtain ⟨sl, root⟩ := sl (by
    obtain ⟨x, p, -⟩ := sm 0 (by decide)
    exact ⟨x, (wd8 H1 z1 0 (by decide)).symm.trans p⟩)
  obtain ⟨m3, h3, h⟩ := all_ok h
  have e3 := need_same h3
  obtain ⟨t, ht, tv⟩ := need_held h3
  rw [e3] at h
  have tag : (blockAt g o 2).a = 5#64 ∨ (blockAt g o 2).a = 6#64 := by
    have : ∀ {v : UInt64}, (Kit.eq (w8 rec_ 64) (.lit v)).val m1 = some true → (blockAt g o 2).a = v.toBitVec := fun h => by
      obtain ⟨u, u1, u2⟩ := eq_held h
      rw [wd8 H1 z1 _ (by decide)] at u1
      cases u2
      show ((g.load .b8 (.ofNat (o + 96 + 64))).getD 0).toBitVec = _
      rw [show g.load .b8 (.ofNat (o + 96 + 64)) = _ from u1]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .inl (this tv)
    · exact .inr (this tv)
  obtain ⟨m4, h4, h⟩ := all_ok h
  -- Its place, or its name.
  have c0 : zBelow = 12884904792 := rfl
  have ch : heap = 12884901888 := rfl
  obtain ⟨K4, pl4⟩ : Keeps [(zBelow + 48 * i, 32)] m1 m4 ∧ (i = 0 → wd m4 zBelow = some pl) := by
    rcases hi with rfl | rfl
    · have h4 : (put zBelow (w4 rec_)).eval S statements (n + 1) d m1 = .ok m4 := h4
      obtain ⟨v, hv, w, k, -⟩ := put_heap (p := zBelow) (by decide) K1.flat h4
      have hv := (rd (w := .b4) (j := 0) H1 z1 (by decide)).symm.trans hv
      have hv : g.load .b4 (.ofNat (o + 96)) = some v := hv
      rw [hpl] at hv; cases hv
      exact ⟨k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; simp only; omega⟩, fun _ => w⟩
    · have h4 : (copy 32 (lit (zBelow + 48)) (lit zName)).eval S statements (n + 1) d m1 = .ok m4 := h4
      exact ⟨(foot_keeps T (n + 1) d _ _ (show (copy 32 (lit (zBelow + 48)) (lit zName)).foot = some _ from rfl) m1 m4 K1.flat h4).widen fun w hw => ⟨_, List.mem_singleton_self _, by
        revert w; decide⟩, fun h => by cases h⟩
  have off4 : ∀ {p k : Nat}, p + k ≤ zBelow ∨ zBelow + 96 ≤ p → Off [(zBelow + 48 * i, 32)] p k := fun h w hw => by
    cases List.mem_singleton.1 hw; simp only; omega
  have H4 : Keeps [(heap, 32768)] g m4 := H1.trans (K4.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; simp only; omega⟩)
  have z4 : wd m4 zOpening = some (.ofNat o) := by rw [K4.wd K1.flat (by decide) (off4 (.inl (by decide)))]; exact z1
  -- The state.
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨K5, w5⟩ := copied_words (out := zState) (e := rec_) (b := o + 96) (oe := 128) K4.flat (by decide) (fun q k => by
    show ((at_ zOpening).val q).bind (fun x => some (x + 96)) = _
    rw [at_val, k.wd K4.flat (by decide) (by decide), z4]; show some (UInt64.ofNat o + .ofNat 96) = _; rw [ofNat_add]) (by omega) (by decide) h5
  have H5 : Keeps [(heap, 32768)] g m5 := H4.trans (K5.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; decide⟩)
  have z5 : wd m5 zOpening = some (.ofNat o) := by rw [K5.wd K4.flat (by decide) (by decide)]; exact z4
  have s5 : dgAt4 m5 (.ofNat zState) = blockAt g o 4 := dgAt4_same fun j hj => by
    obtain ⟨x, p, q⟩ := w5 j hj
    exact ⟨x, p, by rw [← H4.wd F (p := o + 96 + 32 * 4 + 8 * j) (by omega) (heap_far (by omega))]; exact q⟩
  obtain ⟨m6, h6, h⟩ := all_ok h
  obtain ⟨K6, st0, st1⟩ : Keeps [(zOne, 8), (zState, 32)] m5 m6 ∧ (i = 0 → Stood g a pr (blockAt g o 4) (dgAt4 m6 (.ofNat zState))) ∧ (i = 1 → dgAt4 m6 (.ofNat zState) = blockAt g o 4) := by
    have k5 : ∀ {p : Nat}, p < 2 ^ 63 → Off openedW p 8 → p + 8 ≤ zBelow ∨ zBelow + 96 ≤ p → Off [(zState, 32)] p 8 → wd m5 p = wd g p := fun h0 h1 h2 h3 => by
      rw [K5.wd K4.flat (by omega) h3, K4.wd K1.flat (by omega) (off4 h2), K1.wd F (by omega) h1]
    rcases hi with rfl | rfl
    · obtain ⟨k, st⟩ := stands_ok (a := a) (pr := pr) K5.flat (by rw [k5 (by decide) (by decide) (.inl (by decide)) (by decide)]; exact hc rfl)
        (by rw [k5 (by decide) (by decide) (.inl (by decide)) (by decide)]; exact hp) hA hP h6
      exact ⟨k, fun _ => by rw [s5] at st; exact st.back F H5 hA hP, fun h => by cases h⟩
    · cases h6; exact ⟨(Keeps.refl (W := []) K5.flat).mono (by simp), fun h => (by cases h), fun _ => s5⟩
  have H6 : Keeps [(heap, 32768)] g m6 := H5.trans (K6.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide⟩)
  have z6 : wd m6 zOpening = some (.ofNat o) := by rw [K6.wd K5.flat (by decide) (by decide)]; exact z5
  -- What is held for it.
  obtain ⟨m7, h7, h⟩ := all_ok h
  obtain ⟨v7, hv7, w7, K7, H7⟩ := put_heap (p := zPort) (by decide) K6.flat h7
  cases hv7
  have H7 := H6.trans H7
  have z7 : wd m7 zOpening = some (.ofNat o) := by rw [K7.wd K6.flat (by decide) (by decide)]; exact z6
  obtain ⟨m8, h8, h⟩ := all_ok h
  have six : openRec g o = [blockAt g o 0, blockAt g o 1, blockAt g o 2, blockAt g o 3, blockAt g o 4, blockAt g o 5] := rfl
  have b5 : ∀ {x : UInt64}, wd g (o + 96 + 160) = some x → (blockAt g o 5).a = x.toBitVec := fun h => by
    show ((g.load .b8 (.ofNat (o + 96 + 160))).getD 0).toBitVec = _
    rw [show g.load .b8 (.ofNat (o + 96 + 160)) = _ from h]; rfl
  have lams : lamportsOf (openRec g o) = if (blockAt g o 5).a = 0#64 then 0 else (blockAt g o 5).b.toNat := by
    rw [six]; unfold lamportsOf tagPlain tagFloor
    rcases tag with e | e <;> simp [e]
  obtain ⟨K8, held, w8', eh⟩ : Keeps [(zPort, 8)] m7 m8 ∧ ∃ held : UInt64, wd m8 zPort = some held ∧ held.toNat = lamportsOf (openRec g o) := by
    rcases unless_ok h8 with ⟨t, e⟩ | ⟨t, h8⟩
    · obtain ⟨x, hx, hy⟩ := eq_held t
      cases hy
      rw [wd8 H7 z7 _ (by decide)] at hx
      rw [e]
      exact ⟨(Keeps.refl (W := []) K7.flat).mono (by simp), 0, w7, by rw [lams, b5 hx]; rfl⟩
    · obtain ⟨x, y, hx, hy, ne⟩ := eq_false t
      cases hy
      rw [wd8 H7 z7 _ (by decide)] at hx
      obtain ⟨v, hv, w, k, -⟩ := put_heap (p := zPort) (by decide) K7.flat h8
      rw [wd8 H7 z7 _ (by decide)] at hv
      refine ⟨k, v, w, ?_⟩
      have nz : x.toBitVec ≠ 0#64 := fun e => ne (UInt64.toBitVec_inj.1 e)
      rw [lams, b5 hx, ite_eq_right nz]
      show _ = (((g.load .b8 (.ofNat (o + 96 + 160) + 8)).getD 0).toBitVec).toNat
      rw [show UInt64.ofNat (o + 96 + 160) + 8 = .ofNat (o + 96 + 168) from ofNat_add _ 8, show g.load .b8 (.ofNat (o + 96 + 168)) = _ from hv]; rfl
  obtain ⟨v, hv, w9, K9, -⟩ := put_heap (p := zBelow + 48 * i + 32) (by omega) K8.flat h
  rw [at_val, w8'] at hv; cases hv
  have off9 : ∀ {p k : Nat}, p + k ≤ zBelow + 48 * i + 32 ∨ zBelow + 96 ≤ p → Off [(zBelow + 48 * i + 32, 8)] p k := fun h w hw => by
    cases List.mem_singleton.1 hw; simp only; omega
  have late : ∀ {p : Nat}, p < 2 ^ 63 → p + 8 ≤ zBelow + 48 * i + 32 ∨ zBelow + 96 ≤ p → Off [(zPort, 8)] p 8 → wd m p = wd m6 p := fun h0 h1 h2 => by
    rw [K9.wd K8.flat (by omega) (off9 h1), K8.wd K7.flat (by omega) h2, K7.wd K6.flat (by omega) h2]
  have sf : dgAt4 m (.ofNat zState) = dgAt4 m6 (.ofNat zState) := by
    rw [K9.dg4At K8.flat (by decide) (off9 (.inl (by have : zState = 12884904592 := rfl; omega))), K8.dg4At K7.flat (by decide) (by decide), K7.dg4At K6.flat (by decide) (by decide)]
  refine ⟨root, tag, ?_, ⟨held, w9, eh⟩, fun e => ⟨pl, ?_, sl⟩, fun e => by rw [sf]; exact st0 e, fun e => by rw [sf]; exact st1 e, (H7.trans (K8.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; decide⟩)).trans (K9.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    cases List.mem_singleton.1 hw; simp only; omega⟩)⟩
  · have cx : xAt = 12884904304 := rfl
    rw [late (by decide) (.inl (by omega)) (by decide), K6.wd K5.flat (by decide) (by decide), K5.wd K4.flat (by decide) (by decide), K4.wd K1.flat (by decide) (off4 (.inl (by decide)))]; exact a1
  · rw [late (by decide) (.inl (by omega)) (by decide), K6.wd K5.flat (by decide) (by decide), K5.wd K4.flat (by decide) (by decide)]; exact pl4 e

theorem took_ok {o : Nat} (F : Flat g) (ho : input ≤ o ∧ o < 2 ^ 41) (ha : wd g xAt = some (.ofNat o)) (h : took.eval S statements (n + 1) d g = .ok m) :
    ∃ x, wd g o = some x ∧ wd m zInbox = some x ∧ wd m xAt = some (.ofNat (o + 8)) := by
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨u1, q1, h1⟩ := all_ok h1
  rw [(must_ok q1).2] at h1
  obtain ⟨u2, q2, h1⟩ := all_ok h1
  obtain ⟨v2, hv2, w2, k2, H2⟩ := put_heap (p := zInbox) (by decide) F q2
  rw [at_val, ha] at hv2; cases hv2
  obtain ⟨u3, q3, h1⟩ := all_ok h1
  obtain ⟨v3, hv3, w3, k3, H3⟩ := put_heap (p := xAt) (by decide) k2.flat q3
  obtain ⟨x, y, hx, hy, rfl⟩ := Life.bin_some hv3
  rw [at_val, k2.wd F (by decide) (by decide), ha] at hx
  cases hx; cases hy
  obtain ⟨-, -, -, k4, H4⟩ := put_heap (p := xLeft) (by decide) k3.flat h1
  obtain ⟨v, hv, w5, k5, -⟩ := put_heap (p := zInbox) (by decide) k4.flat h
  rw [show w8 (at_ zInbox) = E.ld .b8 (at_ zInbox) 0 from rfl, ld_at (by rw [k4.wd k3.flat (by decide) (by decide), k3.wd k2.flat (by decide) (by decide)]; exact w2), off_zero, UInt64.add_zero,
    ((H2.trans H3).trans H4).load F (by rw [lit_toNat (by omega)]; exact heap_far ho.1)] at hv
  exact ⟨v, hv, w5, by rw [k5.wd k4.flat (by decide) (by decide), k4.wd k3.flat (by decide) (by decide), w3]; exact congrArg some (ofNat_add o 8)⟩
end
end SolanaLift.Vault.Crossing
