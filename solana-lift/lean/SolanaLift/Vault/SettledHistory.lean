-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SettledKept

/-!
# The history after a settlement

A settlement may be of many batches, of which only the last one's header is certified. That header names those before it by their trail (`trailOf`), and the settlement brings their digests.
`settle_history`: afterwards the vault's history has at the place of each number the digest that was brought for it, and at the header's own number the header's digest; those that were brought are the ones that
the header names; and the vault's trail is the one before, gone on over what its history now has at those places. So a promise about any of the batches is judged by the digest that was settled for it
(`dsig_solana_wire::samasika::Preconf::broken`, `History.at_settled` of `PanZk.Zkvm.FractalSolanaSquared`), and not only one about the last. It is so of every settlement, whoever certified it.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

namespace Settle

/-- The name of all batches up to the one with the digest `batch`, of the name of those before it (`dsig_solana_wire::bridge_vault::trail`). -/
def trailOf (K : List UInt8 → Nat → UInt64) (before batch : Dg) : Dg := K4 K (tagB "SSQTRAIL" ++ dgB before ++ dgB batch)
/-- And after all of these. -/
def trailOver (K : List UInt8 → Nat → UInt64) (before : Dg) (l : List Dg) : Dg := l.foldl (trailOf K) before
/-- The digest of the header in the data at `D`. -/
def headerDigest (K : List UInt8 → Nat → UInt64) (g : GuestMem) (D : Nat) : Dg := K4 K (tagB "SSQHEAD3" ++ bytesAt g (.ofNat (D + 1)) headerLen)
/-- What the history of the vault at `a` has at the place of the number `s`. -/
def historyAt (g : GuestMem) (a s : Nat) : Dg := dgOf g (.ofNat (a + (ringAt + 32 * (s % 256))))
/-- Of `n` digests that the `l` bytes of data at `D` end with, number `i`. -/
def broughtDg (g : GuestMem) (D l n i : Nat) : Dg := dgOf g (.ofNat (D + (l - 32 * n + 32 * i)))

theorem trailOver_snoc {K : List UInt8 → Nat → UInt64} {t d : Dg} {l : List Dg} : trailOver K t (l ++ [d]) = trailOf K (trailOver K t l) d := by simp [trailOver]

/-- **What a settlement leaves of the vault's history**, of the vault at `a` whose next batch had the number `s`, by the instruction's `l` bytes at `D`: there were `n` batches before the header's. -/
structure Recorded (K : List UInt8 → Nat → UInt64) (g g' : GuestMem) (a D l s n : Nat) : Prop where
  few : n < mostAtOnce
  long : 1 + headerLen + 32 * n ≤ l
  /-- The number that the vault had, the header's, and the one that it has. -/
  was : ∃ x, dw g a vSeq = some x ∧ x.toNat = s
  own : ∃ x, wd g (D + hSeq) = some x ∧ x.toNat = s + n
  next : ∃ x, dw g' a vSeq = some x ∧ x.toNat = s + n + 1
  /-- Each digest that was brought is at the place of its number, and the header's at its own. -/
  placed : ∀ i, i < n → historyAt g' a (s + i) = broughtDg g D l n i
  last : historyAt g' a (s + n) = headerDigest K g D
  /-- What the history had of others it has still. -/
  others : ∀ i, n < i → i < 256 → historyAt g' a (s + i) = historyAt g a (s + i)
  /-- The digests that were brought are those that the header names, after all that settled before. -/
  named : trailOver K (dgOf g (.ofNat (a + (aData + vLastBatch)))) ((List.range n).map fun i => historyAt g' a (s + i)) = dgOf g (.ofNat (D + hTrail))
  /-- And the vault's trail is over all that its history has of this settlement. -/
  trail : dgOf g' (.ofNat (a + (aData + vLastBatch))) = trailOver K (dgOf g (.ofNat (a + (aData + vLastBatch)))) ((List.range (n + 1)).map fun i => historyAt g' a (s + i))

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {n d : Nat} {g m m' : GuestMem}

/-! ## The words of the heap that both pieces read -/

/-- The data at `D`, the vault at `a`, how many digests there are, and where in the data they begin. -/
structure Finds (m : GuestMem) (a D k L : Nat) : Prop where
  data : wd m dataAt = some (.ofNat D)
  vault : wd m xVault = some (.ofNat a)
  many : wd m zMany = some (.ofNat k)
  long : wd m zLong = some (.ofNat L)

theorem Finds.keeps {a D k L : Nat} {W : List (Nat × Nat)} (f : Finds g a D k L) (Km : Keeps W g m) (F : Flat g) (o : ∀ w ∈ W, ∀ p ∈ [dataAt, xVault, zMany, zLong], p + 8 ≤ w.1 ∨ w.1 + w.2 ≤ p) : Finds m a D k L := by
  have go : ∀ p ∈ [dataAt, xVault, zMany, zLong], p < 2 ^ 64 → wd m p = wd g p := fun p hp lt => Km.wd F lt fun w hw => o w hw p hp
  exact ⟨(go _ (by simp) (by decide)).trans f.data, (go _ (by simp) (by decide)).trans f.vault, (go _ (by simp) (by decide)).trans f.many, (go _ (by simp) (by decide)).trans f.long⟩

theorem shl5 {i : Nat} (hi : i < 2 ^ 32) : (UInt64.ofNat i) <<< ((5 : UInt64) &&& 63) = .ofNat (32 * i) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega

theorem brought_val {a D k L i : Nat} (f : Finds m a D k L) (hi : wd m yI = some (.ofNat i)) (lt : i < 2 ^ 32) : (broughtAt (at_ yI)).val m = some (.ofNat (D + (L + 32 * i))) := by
  show ((((at_ dataAt).val m).bind fun x => ((at_ zLong).val m).map (x + ·)).bind fun x => (((at_ yI).val m).bind fun y => some (y <<< ((5 : UInt64) &&& 63))).map (x + ·)) = _
  rw [at_val, at_val, at_val, f.data, f.long, hi]
  simp only [Option.bind_some, Option.map_some, shl5 lt, ofNat_add, Nat.add_assoc]

/-! ## The trail -/

def rolledW : List (Nat × Nat) := [(zTrail, 32), (nameAt 0, 8), (yI, 8), (slices, 192)]

/-- After `i` digests. -/
structure Rolling (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (a D L i : Nat) : Prop where
  keeps : Keeps rolledW g m
  name : wd m (nameAt 0) = some (word "SSQTRAIL")
  at_ : wd m yI = some (.ofNat i)
  trail : dgOf m (.ofNat zTrail) = trailOver K (dgOf g (.ofNat (a + (aData + vLastBatch)))) ((List.range i).map fun j => dgOf g (.ofNat (D + (L + 32 * j))))

theorem roll_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) {a D k L i : Nat} (f : Finds g a D k L) (hD : input ≤ D ∧ D + (L + 32 * i) + 32 < 2 ^ 60) (hi : i < 2 ^ 32) (I : Rolling K g m a D L i)
    (h : rollStep.eval S statements (n + 1) d m = .ok m') : Rolling K g m' a D L (i + 1) := by
  have i0 : input = 17179869184 := rfl
  have off : Off rolledW (D + (L + 32 * i)) 32 := fun w hw => by
    have : ∀ w ∈ rolledW, w.1 + w.2 ≤ input := by decide
    have := this w hw; omega
  obtain ⟨m1, h1, h2⟩ := all_ok h
  obtain ⟨u, q1, q2⟩ := Res.bind_ok (show ((slicesOf [(lit (nameAt 0), 8), (lit zTrail, 32), (broughtAt (at_ yI), 32)]).eval S statements (n + 1) d m).bind (fun g => (Stm.sys sysKeccak [lit slices, lit 3, lit zTrail]).eval S statements (n + 1) d g) = .ok m1 from h1)
  have fm := f.keeps I.keeps F (by decide)
  obtain ⟨k0, w, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 0), 8), (.ofNat zTrail, 32), (.ofNat (D + (L + 32 * i)), 32)] rfl (by simp) (fun j x y hx hy q kq => by
    match j, hx, hy with
    | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
    | 1, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
    | 2, hx, hy => cases hx; cases hy; exact ⟨brought_val (fm.keeps kq I.keeps.flat (by decide)) (by rw [kq.wd I.keeps.flat (by decide) (by decide)]; exact I.at_) hi, rfl⟩
    | j + 3, hx, hy => simp at hx) m u (.refl I.keeps.flat) q1
  obtain ⟨e, k1⟩ := keccak_ok T H k0.flat (out := zTrail) (by decide) (fun i x hx => by simpa using w i x hx) (k := 3) rfl q2
  obtain ⟨v, hv, w2, k2⟩ := put_word (by decide) k1.flat h2
  have K1 : Keeps rolledW g m1 := (I.keeps.trans (k0.mono (by decide))).trans (k1.mono (by decide))
  have hv : v = .ofNat (i + 1) := by
    have : some (UInt64.ofNat i + 1) = some v := by
      rw [← hv]; show _ = ((SolanaLift.Vault.at_ yI).val m1).bind fun a => some (a + 1)
      rw [at_val, k1.wd k0.flat (by decide) (by decide), k0.wd I.keeps.flat (by decide) (by decide), I.at_]; rfl
    rw [← Option.some.inj this, show (1 : UInt64) = .ofNat 1 from rfl, ofNat_add]
  subst hv
  refine ⟨K1.trans (k2.mono (by decide)), ?_, w2, ?_⟩
  · rw [k2.wd k1.flat (by decide) (by decide), k1.wd k0.flat (by decide) (by decide), k0.wd I.keeps.flat (by decide) (by decide)]; exact I.name
  · rw [k2.dg (by decide) (by decide), e, List.range_succ, List.map_append, List.map_singleton, trailOver_snoc, ← I.trail]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl, bytes_word, wAt_load k0.flat (show wd u (nameAt 0) = _ by rw [k0.wd I.keeps.flat (by decide) (by decide)]; exact I.name), bytes_dg, bytes_dg,
      k0.dg (by decide) (by decide), (I.keeps.trans (k0.mono (W' := rolledW) (by decide))).dg (by rw [lit_toNat (by omega)]; exact off) (by rw [lit_toNat (by omega)]; omega)]
    simp only [trailOf, List.append_assoc]; rfl

theorem rolls_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) {a D k L : Nat} (f : Finds g a D k L) (hk : k < 2 ^ 32) (hD : input ≤ D ∧ D + (L + 32 * k) + 32 < 2 ^ 60) : ∀ (n d i : Nat) {m : GuestMem}, i < k → Rolling K g m a D L i →
    (Stm.loop rollStep (Kit.lt (at_ yI) (at_ zMany))).eval S statements n d m = .ok m' → Rolling K g m' a D L k
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, d, i, m, hi, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have J := roll_ok T H F f (by omega) (by omega) I h1
    have tv : (Kit.lt (at_ yI) (at_ zMany)).val u = some (decide (i + 1 < k)) := by
      simp only [Test.val, Kit.lt, at_val, J.at_, (f.keeps J.keeps F (by decide)).many, Option.bind_some, Option.map_some]
      exact congrArg some (decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega), lit_toNat (by omega)]))
    rw [tv] at h2
    by_cases q : i + 1 < k
    · rw [decide_eq_true q] at h2; exact rolls_ok T H F f hk hD n d (i + 1) q J h2
    · rw [decide_eq_false q] at h2; cases h2
      rwa [show i + 1 = k by omega] at J

/-- The test before a loop: whether there is any. -/
theorem none_val {a D k L : Nat} (f : Finds m a D k L) (hk : k < 2 ^ 32) : (Kit.eq (at_ zMany) 0).val m = some (decide (k = 0)) := by
  show ((at_ zMany).val m).bind (fun x => (some 0).map (evalJcc64 .eq x)) = _
  rw [at_val, f.many]
  show some (UInt64.ofNat k == 0) = _
  by_cases q : k = 0
  · subst q; rfl
  · rw [decide_eq_false q, beq_eq_false_iff_ne.2 fun h => q (by have := congrArg UInt64.toNat h; rwa [lit_toNat (by omega)] at this)]

/-- **The vault's trail goes on over the digests that are brought.** -/
theorem rolled_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) {a D k L : Nat} (f : Finds g a D k L) (_ : input ≤ a ∧ a + 10328 < 2 ^ 41) (hk : k < 2 ^ 32) (hD : input ≤ D ∧ D + (L + 32 * k) + 32 < 2 ^ 60)
    (h : rolled.eval S statements (n + 1) d g = .ok m') :
    dgOf m' (.ofNat zTrail) = trailOver K (dgOf g (.ofNat (a + (aData + vLastBatch)))) ((List.range k).map fun j => dgOf g (.ofNat (D + (L + 32 * j)))) ∧ Keeps rolledW g m' := by
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  obtain ⟨e1, k1⟩ := copied_ok F (by decide) (e := vault) (b := a) (fun q kq => by
    rw [show vault = at_ xVault from rfl, at_val, kq.wd F (by decide) (by decide)]; exact f.vault) (by omega) (by decide) h1
  obtain ⟨v, hv, w2, k2⟩ := put_word (by decide) k1.flat h2
  cases hv
  obtain ⟨v, hv, w3, k3⟩ := put_word (by decide) k2.flat h3
  cases hv
  have I : Rolling K g m3 a D L 0 := ⟨((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide)), by rw [k3.wd k2.flat (by decide) (by decide)]; exact w2, w3, by
    rw [k3.dg (by decide) (by decide), k2.dg (by decide) (by decide), e1]; rfl⟩
  have tv := none_val (f.keeps I.keeps F (by decide)) hk
  rcases unless_ok h4 with ⟨t, e⟩ | ⟨t, h4⟩
  · rw [tv] at t
    obtain rfl := of_decide_eq_true (Option.some.inj t)
    rw [e]; exact ⟨I.trail, I.keeps⟩
  · rw [tv] at t
    have := of_decide_eq_false (Option.some.inj t)
    have J := rolls_ok T H F f hk hD _ _ 0 (by omega) I h4
    exact ⟨J.trail, J.keeps⟩

/-! ## The history -/

/-- Four words from one place to another. -/
theorem copied_to {ea eb : E} {A b oa : Nat} (F : Flat m) (he : ∀ q, Keeps [(A + oa, 32)] m q → ea.val q = some (.ofNat A) ∧ eb.val q = some (.ofNat b)) (hA : A + oa + 32 < 2 ^ 60) (hb : b + 32 < 2 ^ 60) (ho : oa + 32 < 32768)
    (o : b + 32 ≤ A + oa ∨ A + oa + 32 ≤ b) (h : (copy 32 ea eb oa).eval S statements (n + 1) d m = .ok m') : dgOf m' (.ofNat (A + oa)) = dgOf m (.ofNat b) ∧ Keeps [(A + oa, 32)] m m' := by
  rw [copy32] at h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have one : ∀ {x y : GuestMem} (i : Nat), i < 4 → Keeps [(A + oa, 32)] m x → (Stm.st .b8 ea (oa + 8 * i) (.ld .b8 eb (0 + 8 * i))).eval S statements (n + 1) d x = .ok y →
      wAt y (.ofNat (A + oa) + .ofNat (8 * i)) = wAt m (.ofNat b + .ofNat (8 * i)) ∧ Keeps [(A + oa + 8 * i, 8)] x y := fun {x y} i hi kx e' => by
    have e' := Res.of_ok e'
    simp only [Option.bind_eq_some_iff] at e'
    obtain ⟨p, hp, v, hv, st⟩ := e'
    rw [(he x kx).1] at hp; cases hp
    rw [off_nat (by omega), ofNat_add] at st
    have k := store_keeps kx.flat st
    have l := store_load kx.flat st
    rw [lit_toNat (by omega)] at k
    refine ⟨?_, by rwa [Nat.add_assoc]⟩
    have hv : x.load .b8 (.ofNat (b + 8 * i)) = some v := by
      rw [← hv]; show _ = ((eb.val x).bind fun a => x.load .b8 (a + off (.ofNat (0 + 8 * i))))
      rw [(he x kx).2, Nat.zero_add]; show _ = x.load .b8 (.ofNat b + off (.ofNat (8 * i))); rw [off_nat (by omega), ofNat_add]
    rw [kx.load F (fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; simp only [size]; omega)] at hv
    rw [ofNat_add, ofNat_add, Nat.add_assoc, wAt_load k.flat l, wAt_load F hv]
  have wide : ∀ {x y : GuestMem} {i : Nat}, i < 4 → Keeps [(A + oa + 8 * i, 8)] x y → Keeps [(A + oa, 32)] x y := fun hi k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
  obtain ⟨a0, k0⟩ := one 0 (by decide) (.refl F) h1
  have K0 := wide (i := 0) (by decide) k0
  obtain ⟨a1, k1⟩ := one 1 (by decide) K0 h2
  have K1 := K0.trans (wide (by decide) k1)
  obtain ⟨a2, k2⟩ := one 2 (by decide) K1 h3
  have K2 := K1.trans (wide (by decide) k2)
  obtain ⟨a3, k3⟩ := one 3 (by decide) K2 h4
  refine ⟨?_, K2.trans (wide (by decide) k3)⟩
  have still : ∀ {x y : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Keeps [(A + oa + 8 * j, 8)] x y → wAt y (.ofNat (A + oa) + .ofNat (8 * i)) = wAt x (.ofNat (A + oa) + .ofNat (8 * i)) := fun {x y i j} hi hj ne k => by
    have := k.bytes (a := .ofNat (A + oa) + .ofNat (8 * i)) (n := 8) (fun w hw => by cases List.mem_singleton.1 hw; rw [ofNat_add, lit_toNat (by omega)]; dsimp only; omega) (by rw [ofNat_add, lit_toNat (by omega)]; omega)
    rw [bytes_word, bytes_word] at this; exact leB_inj this
  refine Life.dg4_congr fun i hi => ?_
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [still (by decide) (by decide) (by decide) k3, still (by decide) (by decide) (by decide) k2, still (by decide) (by decide) (by decide) k1]; exact a0
  · rw [still (by decide) (by decide) (by decide) k3, still (by decide) (by decide) (by decide) k2]; exact a1
  · rw [still (by decide) (by decide) (by decide) k3]; exact a2
  · exact a3

/-- The address less a header of the place of the number `s`. -/
def spot (a s : Nat) : Nat := a + (vEntries + 1) + 32 * (s % 256)
theorem spot_is (a s : Nat) : spot a s + aData = a + (ringAt + 32 * (s % 256)) := by
  have : ringAt = 757 := rfl; have : vEntries = 668 := rfl; have : aData = 88 := rfl
  unfold spot; omega

theorem place_word {x : UInt64} {a s : Nat} (hx : x.toNat = s) : UInt64.ofNat a + .ofNat (vEntries + 1) + ((x &&& 255) <<< ((5 : UInt64) &&& 63)) = .ofNat (spot a s) := by
  have e : x &&& 255 = .ofNat (s % 256) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hx, lit_toNat (by omega)]
  rw [e, shl5 (by omega), ofNat_add, ofNat_add]; rfl

def historyW (a : Nat) : List (Nat × Nat) := [(zAt, 8), (yI, 8), (a + ringAt, 8192)]

/-- After `i` digests: the first `i` places have them, and the others what they had. -/
structure Writing (g m : GuestMem) (a D L s i : Nat) : Prop where
  keeps : Keeps (historyW a) g m
  at_ : wd m yI = some (.ofNat i)
  done : ∀ j, j < i → historyAt m a (s + j) = dgOf g (.ofNat (D + (L + 32 * j)))
  rest : ∀ j, i ≤ j → j < 256 → historyAt m a (s + j) = historyAt g a (s + j)

section
variable {a D k L s : Nat} (F : Flat g) (f : Finds g a D k L) (ha : input ≤ a ∧ a + 10328 ≤ D) (hk : k < 64) (hD : D + (L + 32 * k) + 32 < 2 ^ 41)
include F f ha hk hD

omit F f in
/-- One digest goes to a place of the history, from the state `m`. -/
theorem to_place {z b i : Nat} {eb : E} (I : Keeps (historyW a) g m) (hz : wd m z = some (.ofNat (spot a (s + i)))) (lz : heap ≤ z ∧ z + 8 ≤ heap + 32768) (hb : ∀ q, Keeps [(spot a (s + i) + aData, 32)] m q → eb.val q = some (.ofNat b)) (sb : b + 32 < 2 ^ 41)
    (o : b + 32 ≤ a ∨ a + 10328 ≤ b) (hi : i < 256) (h : (copy 32 (at_ z) eb aData).eval S statements (n + 1) d m = .ok m') : historyAt m' a (s + i) = dgOf m (.ofNat b) ∧ Keeps [(spot a (s + i) + aData, 32)] m m' ∧
      (∀ j, j < 256 → j ≠ i → historyAt m' a (s + j) = historyAt m a (s + j)) ∧ Keeps (historyW a) m m' := by
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have ra : ringAt = 757 := rfl
  have sp := fun j => spot_is a (s + j)
  have sp0 := sp i
  obtain ⟨e, kk⟩ := copied_to (A := spot a (s + i)) (b := b) I.flat (fun q kq => ⟨by
    rw [at_val, kq.wd I.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega]; exact hz, hb q kq⟩) (by omega) (by omega) (by decide) (by omega) h
  refine ⟨by unfold historyAt; rw [← sp i]; exact e, kk, fun j hj ne => ?_, kk.widen fun w hw => ⟨(a + ringAt, 8192), by simp [historyW], by cases List.mem_singleton.1 hw; dsimp only; omega⟩⟩
  unfold historyAt
  have := sp j
  refine kk.dg (fun w hw => ?_) (by rw [lit_toNat (by omega)]; omega)
  cases List.mem_singleton.1 hw
  rw [lit_toNat (by omega)]; dsimp only; omega

theorem write_ok {i : Nat} {x : UInt64} (hx : wd g (D + hSeq) = some x) (nx : x.toNat = s + k) (hi : i < k) (hL : hSeq + 8 ≤ L) (I : Writing g m a D L s i) (h : historyStep.eval S statements (n + 1) d m = .ok m') : Writing g m' a D L s (i + 1) := by
  have i0 : input = 17179869184 := rfl
  have ra : ringAt = 757 := rfl
  have cs : hSeq = 41 := rfl
  have xl := x.toNat_lt
  have away : ∀ {p t : Nat}, D ≤ p → Off (historyW a) p t := fun {p t} hp w hw => by
    simp only [historyW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have z1 : zAt + 8 ≤ input := by decide
    have z2 : yI + 8 ≤ input := by decide
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega
  have fits : ∀ w ∈ historyW a, ∀ p ∈ [dataAt, xVault, zMany, zLong], p + 8 ≤ w.1 ∨ w.1 + w.2 ≤ p := fun w hw p hp => by
    simp only [historyW, List.mem_cons, List.not_mem_nil, or_false] at hw hp
    have h1 : dataAt = 12884901896 := rfl
    have h2 : xVault < 12884934656 := by decide
    have h3 : zMany = 12884906160 := rfl
    have h4 : zLong = 12884906168 := rfl
    have h5 : zAt = 12884906184 := rfl
    have h6 : yI = 12884905624 := rfl
    have h7 : xVault + 8 ≤ yI ∨ zAt + 8 ≤ xVault := by decide
    rcases hw with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have fm := f.keeps I.keeps F fits
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h3⟩ := all_ok h
  obtain ⟨v, hv, w1, k1⟩ := put_word (by decide) I.keeps.flat h1
  have hv : v = .ofNat (spot a (s + i)) := by
    have hq : (w8 ixd hSeq).val m = some x := by
      rw [w8, show ixd = at_ dataAt from rfl, ld_at fm.data, off_nat (by decide), ofNat_add]
      exact (I.keeps.wd F (by omega) (away (by omega))).trans hx
    have e : (placeOf (w8 ixd hSeq - at_ zMany + at_ yI)).val m = some (UInt64.ofNat a + .ofNat (vEntries + 1) + (((x - .ofNat k + .ofNat i) &&& 255) <<< ((5 : UInt64) &&& 63))) := by
      show ((((at_ xVault).val m).bind fun y => some (y + .ofNat (vEntries + 1))).bind fun y => (((((((w8 ixd hSeq).val m).bind fun u => ((at_ zMany).val m).map (u - ·)).bind fun u => ((at_ yI).val m).map (u + ·)).bind fun u => some (u &&& 255)).bind
        fun u => some (u <<< ((5 : UInt64) &&& 63)))).map (y + ·)) = _
      rw [hq, at_val, at_val, at_val, fm.vault, fm.many, I.at_]; rfl
    rw [e] at hv
    rw [← Option.some.inj hv]
    refine place_word ?_
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [lit_toNat (by omega)]; omega)), lit_toNat (by omega), lit_toNat (by omega)]; omega
  subst hv
  have K1 : Keeps (historyW a) g m1 := I.keeps.trans (k1.mono (by simp [historyW]))
  have f1 := f.keeps K1 F fits
  have y1 : wd m1 yI = some (.ofNat i) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.at_
  have far : ∀ {p : Nat}, p + 8 ≤ input → Off [(spot a (s + i) + aData, 32)] p 8 := fun {p} hp w hw => by cases List.mem_singleton.1 hw; have := spot_is a (s + i); dsimp only; omega
  obtain ⟨e2, k2, o2, k2'⟩ := to_place ha hk hD (z := zAt) (b := D + (L + 32 * i)) (i := i) K1 w1 (by decide) (fun q kq => brought_val ⟨by rw [kq.wd K1.flat (by decide) (far (by decide))]; exact f1.data,
    by rw [kq.wd K1.flat (by decide) (far (by decide))]; exact f1.vault, by rw [kq.wd K1.flat (by decide) (far (by decide))]; exact f1.many, by rw [kq.wd K1.flat (by decide) (far (by decide))]; exact f1.long⟩
    (by rw [kq.wd K1.flat (by decide) (far (by decide))]; exact y1) (by omega)) (by omega) (by omega) (by omega) h2
  have K2 := K1.trans k2'
  obtain ⟨v, hv, w3, k3⟩ := put_word (by decide) K2.flat h3
  have hv : v = .ofNat (i + 1) := by
    have : some (UInt64.ofNat i + 1) = some v := by
      rw [← hv]; show _ = ((SolanaLift.Vault.at_ yI).val m2).bind fun a => some (a + 1)
      rw [at_val, k2.wd K1.flat (by decide) (far (by decide)), y1]; rfl
    rw [← Option.some.inj this, show (1 : UInt64) = .ofNat 1 from rfl, ofNat_add]
  subst hv
  have hist : ∀ {p z : Nat} {x y : GuestMem}, z + 8 ≤ input → Keeps [(z, 8)] x y → historyAt y a p = historyAt x a p := fun {p z x y} hz k => k.dg (fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; dsimp only; omega) (by rw [lit_toNat (by omega)]; omega)
  refine ⟨K2.trans (k3.mono (by simp [historyW])), w3, fun j hj => ?_, fun j h1 h2 => ?_⟩
  · rw [hist (by decide) k3]
    by_cases e : j = i
    · subst e; rw [e2]; exact K1.dg (by rw [lit_toNat (by omega)]; exact away (by omega)) (by rw [lit_toNat (by omega)]; omega)
    · rw [o2 j (by omega) e, hist (by decide) k1]; exact I.done j (by omega)
  · rw [hist (by decide) k3, o2 j h2 (by omega), hist (by decide) k1]; exact I.rest j (by omega) h2

theorem writes_ok {x : UInt64} (hx : wd g (D + hSeq) = some x) (nx : x.toNat = s + k) (hL : hSeq + 8 ≤ L) : ∀ (n d i : Nat) {m : GuestMem}, i < k → Writing g m a D L s i →
    (Stm.loop historyStep (Kit.lt (at_ yI) (at_ zMany))).eval S statements n d m = .ok m' → Writing g m' a D L s k
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, d, i, m, hi, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have J := write_ok F f ha hk hD hx nx hi hL I h1
    have i0 : input = 17179869184 := rfl
    have many : wd u zMany = some (.ofNat k) := by
      rw [J.keeps.wd F (by decide) fun w hw => ?_]; exact f.many
      simp only [historyW, List.mem_cons, List.not_mem_nil, or_false] at hw
      have h3 : zMany = 12884906160 := rfl
      have h5 : zAt = 12884906184 := rfl
      have h6 : yI = 12884905624 := rfl
      rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega
    have tv : (Kit.lt (at_ yI) (at_ zMany)).val u = some (decide (i + 1 < k)) := by
      simp only [Test.val, Kit.lt, at_val, J.at_, many, Option.bind_some, Option.map_some]
      exact congrArg some (decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega), lit_toNat (by omega)]))
    rw [tv] at h2
    by_cases q : i + 1 < k
    · rw [decide_eq_true q] at h2; exact writes_ok hx nx hL n d (i + 1) q J h2
    · rw [decide_eq_false q] at h2; cases h2
      rwa [show i + 1 = k by omega] at J

/-- **Every digest goes to its place**: those that were brought and the header's, which is at `zDigest`. The rest of the history stays. -/
theorem history_ok {x : UInt64} (hx : wd g (D + hSeq) = some x) (nx : x.toNat = s + k) (hL : hSeq + 8 ≤ L) (hz : wd g zBatch = some (.ofNat (spot a (s + k)))) (h : history.eval S statements (n + 1) d g = .ok m') :
    (∀ j, j < k → historyAt m' a (s + j) = dgOf g (.ofNat (D + (L + 32 * j)))) ∧ historyAt m' a (s + k) = dgOf g (.ofNat zDigest) ∧ ∀ j, k < j → j < 256 → historyAt m' a (s + j) = historyAt g a (s + j) := by
  have i0 : input = 17179869184 := rfl
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h3⟩ := all_ok h
  obtain ⟨v, hv, w1, k1⟩ := put_word (by decide) F h1
  cases hv
  have hist : ∀ {p : Nat}, historyAt m1 a p = historyAt g a p := fun {p} => k1.dg (fun w hw => by
    have ra : ringAt = 757 := rfl
    have z2 : yI + 8 ≤ input := by decide
    cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; dsimp only; omega) (by have ra : ringAt = 757 := rfl; rw [lit_toNat (by omega)]; omega)
  have I : Writing g m1 a D L s 0 := ⟨k1.mono (by simp [historyW]), w1, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => hist⟩
  have J : Writing g m2 a D L s k ∨ (k = 0 ∧ m2 = m1) := by
    have tv := none_val (f.keeps k1 F (by decide)) (by omega)
    rcases unless_ok h2 with ⟨t, e⟩ | ⟨t, h2⟩
    · rw [tv] at t; exact .inr ⟨of_decide_eq_true (Option.some.inj t), e⟩
    · rw [tv] at t
      have := of_decide_eq_false (Option.some.inj t)
      exact .inl (writes_ok F f ha hk hD hx nx hL _ _ 0 (by omega) I h2)
  have J : Writing g m2 a D L s k := J.elim id fun ⟨e, e'⟩ => by subst e; rw [e']; exact I
  have low : ∀ {p t : Nat}, zDigest ≤ p + t → p + t ≤ zDigest + 32 → zBatch ≤ p → Off (historyW a) p t := fun {p t} _ h2 h3 w hw => by
    simp only [historyW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have h3 : zDigest = 12884906016 := rfl
    have h4 : zBatch = 12884906008 := rfl
    have h5 : zAt = 12884906184 := rfl
    have h6 : yI = 12884905624 := rfl
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega
  obtain ⟨e3, -, o3, -⟩ := to_place ha hk hD (z := zBatch) (b := zDigest) (i := k) (eb := lit zDigest) J.keeps (by rw [J.keeps.wd F (by decide) (low (by decide) (by decide) (Nat.le_refl _))]; exact hz) (by decide) (fun _ _ => rfl) (by decide)
    (by have h3 : zDigest = 12884906016 := rfl; omega) (by omega) h3
  exact ⟨fun j hj => (o3 j (by omega) (by omega)).trans (J.done j hj), e3.trans (J.keeps.dg (low (by decide) (by decide) (by decide)) (by decide)), fun j h1 h2 => (o3 j h2 (by omega)).trans (J.rest j (by omega) h2)⟩
end
end

/-! ## A settlement -/

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g g' m : GuestMem} {c D l : Nat} {A L : Nat → Nat} {ε : Env} {U : List Nat} {o : Trail}

theorem finds_ok (R : Ran S g0 g g' c D l A L ε U o) {cs : List Cell} {fs : List (List Fact)} {k : Nat} (H : Holds ε U ⟨cs, fs, k⟩ m) {ws : List (Nat × V)} (h : finds cs ws = true) : ∀ x ∈ ws, wd m x.1 = some (x.2.val ε) := fun x hx => by
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact R.heapw H this.1.1 this.1.2 this.2

/-- Four words that were given, as they are in the heap. -/
theorem given4_ok (F : Flat m) {p k : Nat} (h : ∀ x ∈ given4 p k, wd m x.1 = some (x.2.val ε)) : dgOf m (.ofNat p) = dg4 fun j => ε.gave (k + j) :=
  dgOf_load F fun j hj => by rw [ofNat_add]; exact h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

/-- **A hash that the run asked for**: the words that it gave are the hash of the slices, in a memory that is the first one but for the heap. -/
theorem hashed_ok (R : Ran S g0 g g' c D l A L ε U o) (hK : Hashes S K) (T : Tidy' S) {cl : Call} (hc : cl ∈ o.at_.log) {out k : Nat} (ho : heap ≤ out ∧ out + 32 ≤ heap + 32768) {ws : List (Nat × V)} (h : hashIs cl out k ws = true) :
    ∃ u, Keeps [(heap, 32768)] g u ∧ (∀ x ∈ ws, wd u x.1 = some (x.2.val ε)) ∧ ∀ l : List (UInt64 × UInt64), l.length = k →
      (∀ i y, l[i]? = some y → u.load .b8 (.ofNat slices + .ofNat (16 * i)) = some y.1 ∧ u.load .b8 (.ofNat slices + .ofNat (16 * i + 8)) = some y.2) →
        (dg4 fun j => ε.gave (cl.given + j)) = K4 K (l.flatMap fun y => bytesAt u y.1 y.2.toNat) := by
  have c0 : heap = 12884901888 := rfl
  simp only [hashIs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨u, w, H', call, gave⟩ := R.log cl hc
  have Ku : Keeps [(heap, 32768)] g u := by have := H'.only_heap h3; rwa [R.start] at this
  refine ⟨u, Ku, finds_ok R H' h5, fun l hl hs => ?_⟩
  rw [h1, h2] at call
  have call : S sysKeccak [.ofNat slices, .ofNat l.length, .ofNat out] u = some (0, w) := by rw [hl]; exact call
  have Fw := (T.tidy sysKeccak _ [(2, 32)] u 0 w Ku.flat rfl call).flat
  refine Life.dg4_congr fun j hj => ?_
  have a := hK u w _ _ 0 l Ku.flat hs call j hj
  rw [ofNat_add] at a
  exact noted (p := out + 8 * j) (gave j 0 (out - heap + 8 * j) (by rw [h4, digestNotes, List.getElem?_map, List.getElem?_range hj]; rfl)) (by rw [H'.lay.heap]; omega) a

/-- **Writes beside the history and the data leave both.** -/
theorem beside_ok (R : Ran S g0 g g' c D l A L ε U o) (ex : ε.ext = extOf L) (hU : ∀ r ∈ U, r = 0 ∨ r = rData ∨ r = rProg ∨ ∃ i, i < c ∧ r = i + 1) (p1 : Place ε U g A D l c 1) {cs : List Cell} {k : Nat} (H : Holds ε U ⟨cs, [], k⟩ m)
    (h : cs.all (Cell.besideRing U) = true) : ∃ W, Keeps W g m ∧ (∀ p t, D ≤ p → Off W p t) ∧ ∀ p t, A 1 + ringAt ≤ p → p + t ≤ A 1 + ringAt + 8192 → Off W p t := by
  have B := R.began
  have few := B.walked.few
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have ra : ringAt = 757 := rfl
  have a5 : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have s1 := B.small p1.lt
  have b2 : ε.base 2 = A 1 := p1.base
  -- Where a region that is written ends, and that it is apart from the vault's.
  have reg : ∀ {r}, r ∈ U → r ≤ 32 → room r ≤ ε.ext r ∧ ε.base r + ε.ext r ≤ D ∧ (r ≠ 2 → ε.base r + ε.ext r ≤ A 1 ∨ A 1 + ringAt + 8192 ≤ ε.base r) := fun {r} hr le => by
    have w := H.lay.wide r hr
    have w2 := H.lay.wide 2 p1.there
    have r2 : room 2 = 10328 := rfl
    have r0 : room 0 = 32768 := rfl
    have e0 : extOf L 0 = room 0 := ite_eq_left (.inl rfl)
    refine ⟨w, ?_, fun ne => ?_⟩
    · rcases hU r hr with rfl | rfl | rfl | ⟨i, hi, rfl⟩
      · rw [H.lay.heap, ex, e0]; omega
      · exact absurd le (by decide)
      · exact absurd le (by decide)
      · have := B.small hi
        rw [R.base, base_acct (by omega), ex, show extOf L (i + 1) = span (L i) by unfold extOf rData rProg; rw [ite_eq_right (by omega)]; rfl]
        simp only [span]; omega
    · have := H.lay.apart r hr 2 p1.there ne le
      omega
  have K := H.frame
  rw [R.start] at K
  have each : ∀ w ∈ cs.map (·.range ε.base ε.ext), w.1 + w.2 ≤ D ∧ (w.1 + w.2 ≤ A 1 + ringAt ∨ A 1 + ringAt + 8192 ≤ w.1) := fun w hw => by
    obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
    have ok := List.all_eq_true.mp h cl hc
    cases cl with
    | word w r q v =>
      simp only [Cell.besideRing, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hr, le⟩, fit⟩, ring⟩ := ok
      obtain ⟨x1, x2, x3⟩ := reg (List.contains_iff_mem.1 hr) le
      simp only [Cell.range]
      by_cases e : r = 2
      · subst e; have := ring.resolve_left (fun n => n rfl); omega
      · have := x3 e; omega
    | gone r q t =>
      simp only [Cell.besideRing, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hr, le⟩, fit⟩, ring⟩ := ok
      obtain ⟨x1, x2, x3⟩ := reg (List.contains_iff_mem.1 hr) le
      simp only [Cell.range]
      by_cases e : r = 2
      · subst e; have := ring.resolve_left (fun n => n rfl); omega
      · have := x3 e; omega
    | tail r q =>
      simp only [Cell.besideRing, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hr, le⟩, fit⟩, ne⟩ := ok
      obtain ⟨x1, x2, x3⟩ := reg (List.contains_iff_mem.1 hr) le
      have := x3 ne
      simp only [Cell.range]; omega
  exact ⟨_, K, fun p t hp w hw => .inr (Nat.le_trans (each w hw).1 hp), fun p t h1 h2 w hw => by have := (each w hw).2; omega⟩

set_option maxHeartbeats 1600000 in
theorem Ran.recorded (R : Ran S g0 g g' c D l A L ε U o) (hK : Hashes S K) (T : Tidy' S) (ex : ε.ext = extOf L) (hU : ∀ r ∈ U, r = 0 ∨ r = rData ∨ r = rProg ∨ ∃ i, i < c ∧ r = i + 1) (p1 : Place ε U g A D l c 1) {tot : V} (port : portSays tot o = true)
    (h : historyIs U o = true) {e : Ev} {es : List Ev} (ee : o.evs = e :: es) (Hm : Holds ε U ⟨e.cells, [], e.given⟩ m) (rm : Runs S statements [history] m g') : ∃ s n, Recorded K g g' (A 1) D l s n := by
  have B := R.began; have W := R.whole; have F := B.flat
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have a5 : aData = 88 := rfl
  have ra : ringAt = 757 := rfl
  have cl_ : vLastBatch = 336 := rfl
  have cq : vSeq = 368 := rfl
  have hl : headerLen = 442 := rfl
  have cs : hSeq = 41 := rfl
  have ct : hTrail = 411 := rfl
  have s1 := B.small p1.lt
  have gr : growth = 10240 := rfl
  have most := B.walked.most; simp only [maxLen] at most
  simp only [historyIs, ee, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨lg, -⟩, bes⟩, fe⟩, r, hr, ri, dc, hdc, ⟨hi, fd⟩, tc, htc, ti, lw⟩ := h
  have hr : r ∈ o.evs := by rw [ee]; exact List.mem_cons_of_mem _ hr
  -- The numbers.
  simp only [portSays, Bool.and_eq_true, decide_eq_true_eq] at port
  have le := R.le port.1.2
  have fw : ((manyV).val ε).toNat < 64 := by
    have := R.holds.fact (of_decide_eq_true port.2)
    simpa [Fact.holds, evalJcc64, UInt64.lt_iff_toNat_lt, V.val, mostAtOnce] using this
  have sq := port.1.1.1.1.1.1.1.2
  have ne : (hd hSeq).val ε ≠ 0xffffffffffffffff := by
    have := R.holds.fact (of_decide_eq_true port.1.1.1.1.1.1.1.1.1.1.1.2)
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at this
    exact this
  obtain ⟨s, hs⟩ : ∃ s, ((was 2 vSeq).val ε).toNat = s := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (manyV.val ε).toNat = n := ⟨_, rfl⟩
  have e1 : ((hd hSeq).val ε).toNat = s + n := by
    have : (manyV.val ε).toNat = ((hd hSeq).val ε).toNat - ((was 2 vSeq).val ε).toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 le)
    omega
  have nv : manyV.val ε = .ofNat n := by rw [← hn, UInt64.ofNat_toNat]
  have vl : (V.old .b8 0 (lenAt - heap)).val ε = .ofNat l := by
    show (ε.g0.load .b8 (.ofNat (ε.base 0 + _))).getD 0 = _
    rw [R.holds.lay.heap, R.start, show g.load .b8 (.ofNat (heap + (lenAt - heap))) = _ from B.walked.long]; rfl
  have long : 1 + headerLen + 32 * n ≤ l := by
    have f := R.holds.fact (of_decide_eq_true lg)
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at f
    rw [vl, lit_toNat (n := l) (by omega)] at f
    have : ((V.bin .add (.lit (.ofNat headerLen)) (.bin .lsh manyV (.lit 5))).val ε).toNat = headerLen + 32 * n := by
      show (UInt64.ofNat headerLen + (manyV.val ε <<< ((5 : UInt64) &&& 63))).toNat = _
      rw [nv, shl5 (by omega), ofNat_add, lit_toNat (by omega)]
    omega
  have lv : longV.val ε = .ofNat (l - 32 * n) := by
    show (V.old .b8 0 (lenAt - heap)).val ε - (manyV.val ε <<< ((5 : UInt64) &&& 63)) = _
    rw [vl, nv, shl5 (by omega)]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [lit_toNat (by omega), lit_toNat (by omega)]; omega)), lit_toNat (by omega), lit_toNat (by omega), lit_toNat (by omega)]
  have fnd : ∀ {x : GuestMem} {ws : List (Nat × V)}, (∀ y ∈ broughtWs, y ∈ ws) → (∀ y ∈ ws, wd x y.1 = some (y.2.val ε)) → Finds x (A 1) D n (l - 32 * n) := fun {x ws} sub h => by
    refine ⟨(h _ (sub (dataAt, .ptr rData 0) (by simp [broughtWs]))).trans (congrArg some ?_), (h _ (sub (xVault, .ptr 2 0) (by simp [broughtWs]))).trans (congrArg some (p1.at_ 0)), (h _ (sub (zMany, manyV) (by simp [broughtWs]))).trans (congrArg some nv),
      (h _ (sub (zLong, longV) (by simp [broughtWs]))).trans (congrArg some lv)⟩
    show UInt64.ofNat (ε.base rData + 0) = _; rw [R.base]; rfl
  -- The trail over the digests that are brought is the header's.
  simp only [rolledIs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range] at ri
  obtain ⟨⟨⟨⟨ra_, rn⟩, rc⟩, rf⟩, rh⟩ := ri
  obtain ⟨ge, me, He, does, gave⟩ := R.evs r hr
  rw [ra_] at does
  obtain ⟨n', d', ev⟩ := does
  have Kg : Keeps [(heap, 32768)] g ge := by have := He.only_heap rc; rwa [R.start] at this
  have dkey : ∀ {x : GuestMem} {p : Nat}, Keeps [(heap, 32768)] g x → input ≤ p → p < 2 ^ 41 → dgOf x (.ofNat p) = dgOf g (.ofNat p) := fun k h1 h2 => k.dg (by rw [lit_toNat (by omega)]; exact off_heap h1) (by rw [lit_toNat (by omega)]; omega)
  obtain ⟨roll, Kr⟩ := rolled_ok T.tidy hK Kg.flat (fnd (fun _ h => h) (finds_ok R He rf)) (by omega) (by omega) (by omega) ev
  have rg : dgOf me (.ofNat zTrail) = dg4 fun j => ε.gave (r.given + j) := by
    refine dgOf_load Kr.flat fun j hj => ?_
    have cz : zTrail = 12884906192 := rfl
    obtain ⟨x, hx⟩ := ((R.roomy.keeps He.frame).keeps Kr).word Kr.flat (p := zTrail + 8 * j) (by omega) (by omega)
    rw [ofNat_add]
    exact hx.trans (congrArg some (noted (p := zTrail + 8 * j) (gave j 0 (zTrail - heap + 8 * j) (by rw [rn, digestNotes, List.getElem?_map, List.getElem?_range hj]; rfl)) (by rw [He.lay.heap]; omega) hx).symm)
  have named : trailOver K (dgOf g (.ofNat (A 1 + (aData + vLastBatch)))) ((List.range n).map fun i => broughtDg g D l n i) = dgOf g (.ofNat (D + hTrail)) := by
    have e : (dg4 fun j => ε.gave (r.given + j)) = dgOf g (.ofNat (D + hTrail)) := by
      refine ((dgOf_load F fun j hj => ?_).trans (Life.dg4_congr fun j hj => (R.eq (rh j hj)).symm)).symm
      rw [ofNat_add, Nat.add_assoc]; exact R.head (by omega)
    rw [← e, ← rg, roll, dkey Kg (by omega) (by omega)]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have := List.mem_range.1 hi
    exact (dkey Kg (by omega) (by omega)).symm
  -- The header's digest.
  obtain ⟨u, Ku, wu, hu⟩ := hashed_ok R hK T hdc (by decide) hi
  have own : (dg4 fun j => ε.gave (dc.given + j)) = headerDigest K g D := by
    have q : ∀ {x : Nat × V} (i : Nat), _ → wd u x.1 = some (x.2.val ε) := fun {x} i (h : [(nameAt 0, V.lit (word "SSQHEAD3")), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr rData 1), (slices + 24, .lit (.ofNat headerLen))][i]? = some x) => wu x (List.mem_of_getElem? h)
    have p : (V.ptr rData 1).val ε = .ofNat (D + 1) := by show UInt64.ofNat (ε.base rData + 1) = _; rw [R.base]; rfl
    rw [hu [(.ofNat (nameAt 0), 8), (.ofNat (D + 1), .ofNat headerLen)] rfl fun i y hy => ?_]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show (8 : UInt64).toNat = 8 from rfl, lit_toNat (n := headerLen) (by omega), bytes_word, wAt_load Ku.flat (q 0 rfl), Ku.bytes (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)]; rfl
    · rw [ofNat_add, ofNat_add]
      match i, hy with
      | 0, hy => cases hy; exact ⟨q 1 rfl, q 2 rfl⟩
      | 1, hy => cases hy; exact ⟨(q 3 rfl).trans (congrArg some p), q 4 rfl⟩
      | i + 2, hy => simp at hy
  -- The trail after it.
  obtain ⟨u2, Ku2, wu2, hu2⟩ := hashed_ok R hK T htc (by decide) ti
  have after : (dg4 fun j => ε.gave (tc.given + j)) = trailOf K (dg4 fun j => ε.gave (r.given + j)) (headerDigest K g D) := by
    have q := fun x hx => wu2 x (List.mem_append_left _ (List.mem_append_left _ hx))
    have q1 := given4_ok (ε := ε) Ku2.flat fun x hx => wu2 x (List.mem_append_left _ (List.mem_append_right _ hx))
    have q2 := given4_ok (ε := ε) Ku2.flat fun x hx => wu2 x (List.mem_append_right _ hx)
    rw [hu2 [(.ofNat (nameAt 0), 8), (.ofNat zTrail, 32), (.ofNat zDigest, 32)] rfl fun i y hy => ?_]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl, bytes_word, wAt_load Ku2.flat (q _ (List.mem_of_getElem? (i := 0) rfl)), bytes_dg, bytes_dg, q1, q2, own]
      simp only [trailOf, List.append_assoc]; rfl
    · rw [ofNat_add, ofNat_add]
      match i, hy with
      | 0, hy => cases hy; exact ⟨q _ (List.mem_of_getElem? (i := 1) rfl), q _ (List.mem_of_getElem? (i := 2) rfl)⟩
      | 1, hy => cases hy; exact ⟨q _ (List.mem_of_getElem? (i := 3) rfl), q _ (List.mem_of_getElem? (i := 4) rfl)⟩
      | 2, hy => cases hy; exact ⟨q _ (List.mem_of_getElem? (i := 5) rfl), q _ (List.mem_of_getElem? (i := 6) rfl)⟩
      | i + 3, hy => simp at hy
  -- The history is written.
  obtain ⟨W', Km, oD, oR⟩ := beside_ok R ex hU p1 Hm bes
  have we := finds_ok R Hm fe
  have hx : wd g (D + hSeq) = some ((hd hSeq).val ε) := R.head (by omega)
  obtain ⟨n2, d2, m2, ev2, rfl⟩ := rm
  have ev2 : ∃ n2, history.eval S statements (n2 + 1) d2 m = .ok g' := by cases n2 with
    | zero => cases ev2
    | succ n2 => exact ⟨n2, ev2⟩
  obtain ⟨n2, ev2⟩ := ev2
  obtain ⟨h1, h2, h3⟩ := history_ok (s := s) Km.flat (fnd (ws := broughtWs ++ [(zBatch, ownPlace)]) (fun _ h => List.mem_append_left _ h) we) (by omega) (by omega) (by omega) ((Km.wd F (by omega) (oD _ _ (by omega))).trans hx) e1 (by omega)
    ((we (zBatch, ownPlace) (by simp)).trans (congrArg some (by
      show UInt64.ofNat (ε.base 2 + (vEntries + 1)) + (((hd hSeq).val ε &&& 255) <<< ((5 : UInt64) &&& 63)) = _
      rw [show ε.base 2 = A 1 from p1.base, ← ofNat_add]; exact place_word e1))) ev2
  have dig : dgOf m (.ofNat zDigest) = headerDigest K g D := (given4_ok (ε := ε) Km.flat (finds_ok R Hm fd)).trans own
  have placed : ∀ i, i < n → historyAt g' (A 1) (s + i) = broughtDg g D l n i := fun i hi => (h1 i hi).trans (Km.dg (by rw [lit_toNat (by omega)]; exact oD _ _ (by omega)) (by rw [lit_toNat (by omega)]; omega))
  have named' : trailOver K (dgOf g (.ofNat (A 1 + (aData + vLastBatch)))) ((List.range n).map fun i => historyAt g' (A 1) (s + i)) = dgOf g (.ofNat (D + hTrail)) := by
    rw [← named]; exact congrArg _ (List.map_congr_left fun i hi => placed i (List.mem_range.1 hi))
  refine ⟨s, n, by rw [← hn]; exact fw, long, ⟨_, p1.old W B (o := aData + vSeq) (by omega), hs⟩, ⟨_, hx, e1⟩, ⟨_, p1.word W B R.holds (o := aData + vSeq) (by omega) sq, ?_⟩, placed, h2.trans dig, fun i h4 h5 => (h3 i h4 h5).trans ?_, named', ?_⟩
  · show ((hd hSeq).val ε + 1).toNat = _
    have : ((hd hSeq).val ε).toNat ≠ 2 ^ 64 - 1 := fun e => ne (UInt64.toNat_inj.mp e)
    have := ((hd hSeq).val ε).toNat_lt
    rw [UInt64.toNat_add, e1, show (1 : UInt64).toNat = 1 from rfl]; omega
  · unfold historyAt
    exact Km.dg (by rw [lit_toNat (by omega)]; exact oR _ _ (by omega) (by omega)) (by rw [lit_toNat (by omega)]; omega)
  · rw [List.range_succ, List.map_append, List.map_singleton, trailOver_snoc, named', h2, dig]
    have e : (dg4 fun j => ε.gave (r.given + j)) = dgOf g (.ofNat (D + hTrail)) := by
      refine ((dgOf_load F fun j hj => ?_).trans (Life.dg4_congr fun j hj => (R.eq (rh j hj)).symm)).symm
      rw [ofNat_add, Nat.add_assoc]; exact R.head (by omega)
    rw [← e, ← after]
    refine dgOf_load R.holds.flat fun j hj => ?_
    rw [ofNat_add, Nat.add_assoc, Nat.add_assoc]
    exact p1.word W B R.holds (o := aData + (vLastBatch + 8 * j)) (by omega) (of_decide_eq_true (List.all_eq_true.mp lw j (List.mem_range.2 hj)))
end

/-- **After a settlement every place `s + i` of the vault's history has the digest that was given for that number**, `s` being the number of the vault's next batch before and `n` how many batches come before the
header's; the last has the header's digest; and the trail that the vault then has is the one that it had, gone on over what the history has at those places (`Recorded`). -/
theorem settle_history {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {K : List UInt8 → Nat → UInt64} (hK : Hashes S K) {Q : Asked} {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l)
    (r : settle.eval S statements (n + 1) 1 g = .ok g') (st : Setting S Q g g' c A D l 1) : ∃ s n, Recorded K g g' (A 1) D l s n := by
  obtain ⟨Ks, who, o, ε, e, es, m, says, kt, lt, q, eb, ex, e0, H', log, evs, ee, Hm, rm⟩ := settle_ran T Y B r
  obtain ⟨tot, rt, says, h⟩ : ∃ tot rt, settledSays Ks who tot rt o = true ∧ historyIs (regionsOf Ks who) o = true := by
    rcases says with ⟨-, rfl, says⟩ | ⟨-, rfl, says⟩
    · simp only [says7, Bool.and_eq_true] at says
      exact ⟨_, _, says.1.1.1, says.2⟩
    · simp only [says8, Bool.and_eq_true, List.any_eq_true] at says
      obtain ⟨⟨-, h⟩, e, -, -, says⟩ := says
      exact ⟨_, _, says, h⟩
  have R := ran_of B st lt says eb ex e0 H' log evs
  simp only [settledSays, Bool.and_eq_true, decide_eq_true_eq] at says
  have k1 := kt 1 (by decide)
  have p1 := placeIn (who := who) B e0 eb (lt _ k1) k1 says.1.1.1.1.1.1.1.2
  refine R.recorded hK T ex (fun r hr => ?_) p1 says.1.1.1.1.2 h ee Hm rm
  rcases mem_regionsOf.1 hr with h | h | h | ⟨i, hi, -, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨i, lt i hi, h⟩))
#assert_std_axioms settle_history
end Settle
end SolanaLift.Vault
