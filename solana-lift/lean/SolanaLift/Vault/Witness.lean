-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Begun
import SolanaLift.Vault.OneRuntime
import Dsig.Tooth

/-!
# A life with a vault in it

The theorems over `Life` have premises about the runtime, the addresses and the accounts. `a_whole_life` meets them all at once: on one chain, whose runtime is `OneRuntime`'s, from accounts that are written down, a vault is opened, takes
an entry of five lamports, ends when nobody settled it (`a_vault_ends`, over any first state), and gives them back to whom the entry names. Each of the four is a run of the file that is deployed, and the premises of the next are what the
one before left. `Whole/Witness` has the world after the third for the one statement.

Of the premises one is left standing, `Enough`: that a machine has units enough for a transaction of one of these four instructions.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared (Book.dgOf)

set_option autoImplicit false

/-! ## A chain -/

/-- An address of three seeds: what the first and the last begin with, and two words that no other account here has. Where the last seed goes on with something else than zeros there is none, so that no two have one:
of the whole addresses of accounts those have records here which are below 2^64. -/
def addrOf : List (List UInt8) → Option Dg
  | [a, _, c, [b]] => if b = 255 ∧ (c.drop 8).all (· == 0) = true then some ⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩ else none
  | _ => none

/-- The chain in the slot `t`, with the hash `K`. -/
def chainAt (K : List UInt8 → Nat → UInt64) (t : UInt64) : Chain where
  hash := K
  derive _ := addrOf
  slot := t
  stamp := List.replicate 32 0
  stamped := rfl
  rate := 3480
  years := 0x4000000000000000
  known := .inr rfl
  priced := ⟨by decide, by decide⟩

theorem wordIn_low {bs : List UInt8} : leB 8 (wordIn bs .b8 0) = (List.range 8).map fun i => bs.getD i 0 := by
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have := word_byte (fun a => bs.getD a.toNat 0) (.ofNat 0) hi
  rw [ofNat_add, Nat.zero_add, lit_toNat (by omega)] at this
  exact this

theorem leB_get {k i : Nat} {v : UInt64} (h : i < k) : (leB k v).getD i 0 = (v >>> .ofNat (8 * i)).toUInt8 := by
  rw [List.getD_eq_getElem?_getD]; simp [leB, h]
theorem leB_past {k i : Nat} {v : UInt64} (h : k ≤ i) : (leB k v).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [leB_length]; exact h)]; rfl

/-- The word that `k` bytes of a small number begin with is the number. -/
theorem wordIn_leB {k : Nat} {v : UInt64} (_hk : k ≤ 8) (h : v.toNat < 2 ^ (8 * k)) : wordIn (leB k v) .b8 0 = v := by
  refine leB_inj ?_
  rw [wordIn_low]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  by_cases q : i < k
  · exact leB_get q
  · rw [leB_past (by omega)]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, lit_toNat (by omega), Nat.mod_eq_of_lt (show 8 * i < 64 by omega), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl

section
variable {K : List UInt8 → Nat → UInt64} {t t' : UInt64} {I P x : Dg} {a k c : List UInt8}

theorem addr_is (d : Derived ((chainAt K t).run I) P [a, k, c] x) : x = ⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩ ∧ (c.drop 8).all (· == 0) = true := by
  obtain ⟨b, h⟩ := derived_finds d
  have h := Chain.find_derives h
  have h : (if b = 255 ∧ (c.drop 8).all (· == 0) = true then some (⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩ : Dg) else none) = some x := h
  split at h
  · rename_i q; exact ⟨(Option.some.inj h).symm, q.2⟩
  · cases h

theorem finds_first (z : (c.drop 8).all (· == 0) = true) : (chainAt K t).find P [a, k, c] = some (⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩, 255) := by
  have one : ((chainAt K t).derive P ([a, k, c] ++ [[UInt8.ofNat (255 - 0)]])).map (·, UInt8.ofNat (255 - 0)) = some (⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩, 255) := by
    show ((if (255 : UInt8) = 255 ∧ (c.drop 8).all (· == 0) = true then some (⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩ : Dg) else none).map fun x => (x, (255 : UInt8))) = _
    rw [ite_eq_left ⟨rfl, z⟩]; rfl
  unfold Chain.find
  rw [show List.range 255 = 0 :: (List.range 254).map (· + 1) from List.range_succ_eq_map, List.findSome?_cons, one]

/-- What the chain derives does not depend on the slot. -/
theorem derived_same {seeds : List (List UInt8)} : Derived ((chainAt K t).run I) P seeds x → Derived ((chainAt K t').run I) P seeds x := fun ⟨g, g', p, l, h1, h2, h3, h4, h5⟩ => by
  refine ⟨g, g', p, l, h1, h2, h3, ?_, h5⟩
  obtain ⟨-, F, h⟩ := run_some h4
  exact run_goes F (by rw [does_find] at h ⊢; exact h)

/-- Six words put one after another. -/
theorem six_words {g g' : GuestMem} (F : Flat g) {p : Nat} {v1 v2 v3 v4 v5 v6 : UInt64} (s : p + (leB 8 v1 ++ (leB 8 v2 ++ (leB 8 v3 ++ (leB 8 v4 ++ (leB 8 v5 ++ leB 8 v6))))).length < 2 ^ 64)
    (h : fill (leB 8 v1 ++ (leB 8 v2 ++ (leB 8 v3 ++ (leB 8 v4 ++ (leB 8 v5 ++ leB 8 v6))))) p g = some g') :
    wd g' p = some v1 ∧ wd g' (p + 8) = some v2 ∧ wd g' (p + 16) = some v3 ∧ wd g' (p + 24) = some v4 ∧ wd g' (p + 32) = some v5 ∧ wd g' (p + 40) = some v6 := by
  have go : ∀ (x y : List UInt8) (v : UInt64) (o : Nat), x.length = o → leB 8 v1 ++ (leB 8 v2 ++ (leB 8 v3 ++ (leB 8 v4 ++ (leB 8 v5 ++ leB 8 v6)))) = x ++ (leB 8 v ++ y) → wd g' (p + o) = some v := fun x y v o l e => by
    rw [e] at h s; rw [← l]; exact fill_word F s h
  refine ⟨go [] (leB 8 v2 ++ (leB 8 v3 ++ (leB 8 v4 ++ (leB 8 v5 ++ leB 8 v6)))) v1 0 rfl (List.nil_append _).symm, go (leB 8 v1) (leB 8 v3 ++ (leB 8 v4 ++ (leB 8 v5 ++ leB 8 v6))) v2 8 (leB_length _ _) rfl,
    go (leB 8 v1 ++ leB 8 v2) (leB 8 v4 ++ (leB 8 v5 ++ leB 8 v6)) v3 16 ?_ ?_, go (leB 8 v1 ++ leB 8 v2 ++ leB 8 v3) (leB 8 v5 ++ leB 8 v6) v4 24 ?_ ?_, go (leB 8 v1 ++ leB 8 v2 ++ leB 8 v3 ++ leB 8 v4) (leB 8 v6) v5 32 ?_ ?_,
    go (leB 8 v1 ++ leB 8 v2 ++ leB 8 v3 ++ leB 8 v4 ++ leB 8 v5) [] v6 40 ?_ ?_⟩ <;> simp only [List.length_append, leB_length, List.append_assoc, List.append_nil]

/-- **An address that the chain has for three seeds is found**: there is a memory in which a program asks for it. -/
theorem there_is (ha : a.length < 2 ^ 20) (hk : k.length < 2 ^ 20) (hc : c.length < 2 ^ 20) (z : (c.drop 8).all (· == 0) = true) : Derived ((chainAt K t).run I) P [a, k, c] ⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩ := by
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have cs : slices = heap + 304 := rfl
  have cn : slices = 12884902192 := rfl
  -- The program's address and the seeds lie in the input, and the slices in the heap say where.
  obtain ⟨bs, ebs⟩ : ∃ bs, bs = dgB P ++ (a ++ (k ++ c)) := ⟨_, rfl⟩
  have short : bs.length < 2 ^ 31 := by rw [ebs]; simp only [List.length_append, dgB_length]; omega
  have F := mem_flat short
  have p1 := mem_part (a := []) (b := dgB P) (c := a ++ (k ++ c)) (by rw [← ebs]; exact short)
  have p2 := mem_part (a := dgB P) (b := a) (c := k ++ c) (by rw [← ebs]; exact short)
  have p3 := mem_part (a := dgB P ++ a) (b := k) (c := c) (by rw [show (dgB P ++ a) ++ (k ++ c) = bs by rw [ebs, List.append_assoc]]; exact short)
  have p4 := mem_part (a := dgB P ++ a ++ k) (b := c) (c := []) (by rw [show (dgB P ++ a ++ k) ++ (c ++ []) = bs by rw [ebs]; simp only [List.append_assoc, List.append_nil]]; exact short)
  rw [show ([] : List UInt8) ++ (dgB P ++ (a ++ (k ++ c))) = bs from ebs.symm] at p1
  rw [← ebs] at p2
  rw [show (dgB P ++ a) ++ (k ++ c) = bs by rw [ebs, List.append_assoc]] at p3
  rw [show (dgB P ++ a ++ k) ++ (c ++ []) = bs by rw [ebs]; simp only [List.append_assoc, List.append_nil]] at p4
  simp only [List.length_append, dgB_length, List.length_nil, Nat.add_zero] at p1 p2 p3 p4
  have hp : ∀ i, i < 32768 → (memOf (memWith bs)).rd (.ofNat (heap + i)) := fun i hi => by
    refine .inr (.inr (.inl ?_))
    rw [lit_toNat (by omega)]
    show _ ∧ _ < _ + (Array.replicate 32768 (0 : UInt8)).size
    rw [Array.size_replicate]; omega
  let l : List (UInt64 × UInt64) := [(.ofNat (input + 32), .ofNat a.length), (.ofNat (input + (32 + a.length)), .ofNat k.length), (.ofNat (input + (32 + a.length + k.length)), .ofNat c.length)]
  let w : List UInt8 := leB 8 (.ofNat (input + 32)) ++ (leB 8 (.ofNat a.length) ++ (leB 8 (.ofNat (input + (32 + a.length))) ++ (leB 8 (.ofNat k.length) ++ (leB 8 (.ofNat (input + (32 + a.length + k.length))) ++ leB 8 (.ofNat c.length)))))
  have wl : w.length = 48 := by simp only [w, List.length_append, leB_length]
  obtain ⟨g, hg⟩ := write_goes (l := w) F (a := .ofNat slices) (fun i hi => by rw [ofNat_add, cs, Nat.add_assoc]; exact hp _ (by omega)) (.inr (by rw [lit_toNat (by omega)]; omega))
  obtain ⟨Kg, -⟩ := write_ok F hg
  obtain ⟨hf, s⟩ := write_fill hg
  rw [lit_toNat (by omega)] at Kg hf s
  rw [wl] at Kg
  have Fg := Kg.flat
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := six_words F s hf
  have tell : Tell g (.ofNat slices) l := fun i y hy => by
    rw [ofNat_add, ofNat_add]
    match i, hy with
    | 0, hy => cases hy; exact ⟨w1, w2⟩
    | 1, hy => cases hy; exact ⟨w3, w4⟩
    | 2, hy => cases hy; exact ⟨w5, w6⟩
    | i + 3, hy => simp [l] at hy
  have far : ∀ {p n : Nat}, input ≤ p → p + n < 2 ^ 40 → bytesAt g (.ofNat p) n = bytesAt (memWith bs) (.ofNat p) n := fun h1 h2 => Kg.bytes (by rw [lit_toNat (by omega)]; intro y hy; cases List.mem_singleton.1 hy; simp only; omega) (by rw [lit_toNat (by omega)]; omega)
  have bytes : l.map (fun y => bytesAt g y.1 y.2.toNat) = [a, k, c] := by
    simp only [l, List.map_cons, List.map_nil]
    rw [lit_toNat (by omega), lit_toNat (by omega), lit_toNat (by omega), far (by omega) (by omega), far (by omega) (by omega), far (by omega) (by omega), p2.1, p3.1, p4.1]
  have prog : dgOf g (.ofNat input) = P := by
    have := (far (p := input) (n := 32) (by omega) (by omega)).trans p1.1
    rw [bytes_dg] at this; exact dgB_inj this
  have rp : Readable g (.ofNat input) 32 := by unfold Readable; rw [Kg.rd]; exact p1.2
  have found := finds_first (K := K) (t := t) (P := P) (a := a) (k := k) (c := c) z
  obtain ⟨m, h1⟩ := write_goes (l := dgB ⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩) Fg (a := .ofNat pdaAt) (fun i hi => by
    rw [dgB_length] at hi; rw [Kg.rd, ofNat_add, show pdaAt = heap + 1016 from rfl, Nat.add_assoc]; exact hp _ (by omega)) (.inr (by decide))
  have Km := (write_ok Fg h1).1
  obtain ⟨g', h2⟩ := write_goes (l := [255]) Km.flat (a := .ofNat bumpAt) (fun i hi => by
    rw [Km.rd, Kg.rd, ofNat_add, show bumpAt = heap + 1008 from rfl, Nat.add_assoc]; exact hp _ (by simp only [List.length_singleton] at hi; omega)) (.inr (by decide))
  have h3 : (write (dgB ⟨(wordIn a .b8 0).toBitVec, (wordIn c .b8 0).toBitVec, 7, 7⟩) (.ofNat pdaAt) g).bind (write [255] (.ofNat bumpAt)) = some g' := by rw [h1]; exact h2
  refine ⟨g, g', .ofNat input, l, prog, tell, bytes, run_goes Fg ?_, (found_put Fg pda_apart h3).2.1⟩
  rw [does_find, tell.read Fg, Option.bind_some, ite_eq_left rp, prog, bytes, found]
  exact h3
end

/-! ## Its accounts -/

/-- An account that is written down: its owner, its lamports and its data. -/
def accWith (o : Dg) (lam : UInt64) (d : List UInt8) : Acc := ⟨memWith (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)))), input⟩

section
variable {o : Dg} {lam : UInt64} {d : List UInt8}

theorem accWith_bytes (hd : d.length < 2 ^ 20) {a b c : List UInt8} (e : d = a ++ (b ++ c)) : bytesAt (accWith o lam d).g (.ofNat ((accWith o lam d).a + (aData + a.length))) b.length = b := by
  have short : (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)))).length < 2 ^ 31 := by simp only [List.length_append, List.length_replicate, dgB_length, leB_length]; omega
  have cut : List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) = (List.replicate 40 0 ++ dgB o ++ leB 8 lam ++ leB 8 (.ofNat d.length) ++ a) ++ (b ++ c) := by simp only [List.append_assoc]; rw [← e]
  have p := (mem_part (by rw [← cut]; exact short)).1
  rw [← cut] at p
  simp only [List.length_append, List.length_replicate, dgB_length, leB_length] at p
  exact p

theorem accWith_is (hd : d.length < 2 ^ 20) : Full (accWith o lam d) ∧ (accWith o lam d).hw aLamports = some lam ∧ (accWith o lam d).hw aLen = some (.ofNat d.length) ∧
    (∃ y : Nat → UInt64, (∀ j, j < 4 → (accWith o lam d).hw (aOwner + 8 * j) = some (y j)) ∧ dg4 y = o) ∧ ∀ i, i + 8 ≤ d.length → ∃ x, (accWith o lam d).w i = some x := by
  have short : (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)))).length < 2 ^ 31 := by simp only [List.length_append, List.length_replicate, dgB_length, leB_length]; omega
  have F := mem_flat short
  have i0 : input = 17179869184 := rfl
  have a1 : aOwner = 40 := rfl
  have a5 : aData = 88 := rfl
  have p1 := mem_part (a := List.replicate 40 0) (b := dgB o) (c := leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)) short
  have c2 : List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) = (List.replicate 40 0 ++ dgB o) ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)) := by simp only [List.append_assoc]
  have p2 := mem_part (by rw [← c2]; exact short)
  have c3 : List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) = (List.replicate 40 0 ++ dgB o ++ leB 8 lam) ++ (leB 8 (.ofNat d.length) ++ d) := by simp only [List.append_assoc]
  have p3 := mem_part (by rw [← c3]; exact short)
  have p4 := mem_part (a := List.replicate 40 0) (b := dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) (c := []) (by rw [List.append_nil]; exact short)
  rw [← c2] at p2; rw [← c3] at p3; rw [List.append_nil] at p4
  simp only [List.length_append, List.length_replicate, dgB_length, leB_length] at p1 p2 p3 p4
  have len : (accWith o lam d).hw aLen = some (.ofNat d.length) := word_of F p3.1 p3.2
  have ln : (accWith o lam d).len = d.length := by unfold Acc.len; rw [len]; exact lit_toNat (by omega)
  refine ⟨⟨F, ⟨Nat.le_refl _, by show input < _; decide⟩, by rw [ln]; exact Nat.le_trans (Nat.le_of_lt hd) (by decide), by rw [ln]; intro i hi; exact p4.2 i (by omega)⟩, word_of F p2.1 p2.2, len, ?_, fun i hi => ?_⟩
  · obtain ⟨y, y1, y2⟩ := words_of (g := (accWith o lam d).g) (p := input + 40) F fun j hj => ⟨_, load_word F (w := .b8) fun k hk => by simp only [size] at hk; rw [ofNat_add, Nat.add_assoc, ← ofNat_add]; exact p1.2 (8 * j + k) (by omega)⟩
    refine ⟨y, fun j hj => by have := y1 j hj; rwa [Nat.add_assoc] at this, y2.trans ?_⟩
    have := p1.1; rw [bytes_dg] at this; exact dgB_inj this
  · refine ⟨_, load_word F (w := .b8) fun k hk => ?_⟩
    simp only [size] at hk
    have := p4.2 (48 + i + k) (by omega)
    rw [ofNat_add] at this ⊢
    rwa [show input + 40 + (48 + i + k) = input + (aData + i) + k by omega] at this

theorem accWith_nobodys (hd : d.length < 2 ^ 20) : (accWith Dg.zero lam d).nobodys := by
  obtain ⟨-, -, -, ⟨y, y1, y2⟩, -⟩ := accWith_is (o := Dg.zero) (lam := lam) hd
  intro j hj
  rw [y1 j hj]
  simp only [dg4, Dg.zero, Dg.mk.injEq] at y2
  obtain ⟨h0, h1, h2, h3⟩ := y2
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact congrArg some (UInt64.toBitVec_inj.1 h0)
  · exact congrArg some (UInt64.toBitVec_inj.1 h1)
  · exact congrArg some (UInt64.toBitVec_inj.1 h2)
  · exact congrArg some (UInt64.toBitVec_inj.1 h3)
end

/-- The program's address, who opens the vault, who sends the entry, whom it names, and the bonds' account. -/
def progK : Dg := ⟨9, 0, 0, 0⟩
def openerK : Dg := ⟨5, 0, 0, 0⟩
def senderK : Dg := ⟨6, 0, 0, 0⟩
def backK : Dg := ⟨8, 0, 0, 0⟩
def bondK : Dg := ⟨4, 0, 0, 0⟩
def tokenK : Dg := ⟨0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a⟩

/-- The terms: a lease and an end of one slot each, a window and a gap of one, a step ledger that is named, and batches of entries alone, for a ledger whose first state is `r`. -/
def openTerms (r : Dg) : List UInt8 :=
  [.ofNat Life.opOpen] ++ (List.replicate 64 0 ++ (dgB r ++ (List.replicate 134 0 ++ (leB 8 1 ++ (leB 8 0 ++ (leB 8 1 ++ (leB 8 1 ++ (leB 8 1 ++ (List.replicate 24 0 ++ (leB 8 1 ++ (List.replicate 42 0 ++ ([1] ++ (leB 8 0 ++ (leB 8 1 ++ leB 8 1))))))))))))))

/-- `a = b` by the kernel alone: these bytes are a list whose length is known, whatever `r` is, and the elaborator would unfold them one by one. -/
local elab "kernel_same" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "kernel_same: the goal is no equation"
  g.assign (← Lean.Meta.mkEqRefl a)

theorem openTerms_length (r : Dg) : (openTerms r).length = openLen := by simp only [openTerms, List.length_append, List.length_replicate, dgB_length, leB_length]; decide
/-- The program takes them, whatever the first state is: it makes no test of that. -/
theorem openTerms_fit (r : Dg) : termsFit (openTerms r) = true := by kernel_same
theorem openTerms_lease (r : Dg) : wordIn (openTerms r) .b8 iLease = 1 := by kernel_same
theorem openTerms_wind (r : Dg) : wordIn (openTerms r) .b8 iWind = 1 := by kernel_same
theorem openTerms_name (r : Dg) : ((openTerms r).drop iNamespace).take 32 = List.replicate 32 0 := by kernel_same
theorem openTerms_mint (r : Dg) : ∀ j, j < 4 → wordIn (openTerms r) .b8 (iMint + 8 * j) = 0 := fun j hj => by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> kernel_same
theorem openTerms_state (r : Dg) : (dg4 fun j => wordIn (openTerms r) .b8 (iState + 8 * j)) = r := by
  have e : ∀ x : BitVec 64, (wordIn (leB 8 (.ofBitVec x)) .b8 0).toBitVec = x := fun x => by rw [wordIn_leB (k := 8) (by decide) (UInt64.toNat_lt _)]
  obtain ⟨a, b, c, d⟩ := r
  have h0 : wordIn (openTerms ⟨a, b, c, d⟩) .b8 (iState + 8 * 0) = wordIn (leB 8 (.ofBitVec a)) .b8 0 := by kernel_same
  have h1 : wordIn (openTerms ⟨a, b, c, d⟩) .b8 (iState + 8 * 1) = wordIn (leB 8 (.ofBitVec b)) .b8 0 := by kernel_same
  have h2 : wordIn (openTerms ⟨a, b, c, d⟩) .b8 (iState + 8 * 2) = wordIn (leB 8 (.ofBitVec c)) .b8 0 := by kernel_same
  have h3 : wordIn (openTerms ⟨a, b, c, d⟩) .b8 (iState + 8 * 3) = wordIn (leB 8 (.ofBitVec d)) .b8 0 := by kernel_same
  simp only [dg4, h0, h1, h2, h3, e]

/-- The vault's address. -/
def vaultK : Dg := ⟨(wordIn (tagB "SSQVAULT") .b8 0).toBitVec, (wordIn (List.replicate 32 0) .b8 0).toBitVec, 7, 7⟩
/-- The bonds' account holds nothing yet, of the mint of the terms, for the vault. -/
def bondData : List UInt8 := List.replicate 32 0 ++ (dgB vaultK ++ (List.replicate 44 0 ++ ([1] ++ List.replicate 56 0)))
theorem bondData_length : bondData.length = 165 := by simp only [bondData, List.length_append, List.length_replicate, dgB_length, List.length_singleton]

/-- All accounts on the first day: two people with lamports, the bonds' account, and nobody else. -/
def firstDay : World := fun k => if k = openerK ∨ k = senderK then accWith Dg.zero (2 ^ 40) [] else if k = bondK then accWith tokenK 1000 bondData else accWith Dg.zero 0 []

/-- Eight bytes of zeros are of no number but zero. -/
theorem leB_zeros {v : UInt64} (h : (leB 8 v).all (· == 0) = true) : v = 0 := by
  refine leB_inj (List.ext_getElem (by rw [leB_length, leB_length]) fun i h1 h2 => ?_)
  have a := List.all_eq_true.mp h _ (List.getElem_mem h1)
  have b := List.all_eq_true.mp (show (leB 8 0).all (· == 0) = true by decide) _ (List.getElem_mem h2)
  rw [beq_iff_eq] at a b; rw [a, b]

/-- The address of a record of the vault: its last two words are of no account here. -/
theorem at_is {K : List UInt8 → Nat → UInt64} {t : UInt64} {Q : Asked} {I V x : Dg} {k : Kind} {n : Nat} (a : At ((chainAt K t).run I) Q I V k n x) : x = ⟨(word k.tag).toBitVec, (UInt64.ofNat n).toBitVec, 7, 7⟩ ∧ n < 2 ^ 64 := by
  obtain ⟨has, d⟩ := a
  obtain ⟨h, z⟩ := addr_is d
  rw [show wordIn (tagB k.tag) .b8 0 = word k.tag from wordIn_leB (k := 8) (by decide) (word k.tag).toNat_lt] at h
  have eight : ∀ v : UInt64, wordIn (leB 8 v) .b8 0 = v := fun v => wordIn_leB (k := 8) (by decide) v.toNat_lt
  -- Of a whole address the words after the first are zero.
  have whole : n < 2 ^ 256 → ((dgB (Book.dgOf n)).drop 8).all (· == 0) = true → wordIn (dgB (Book.dgOf n)) .b8 0 = .ofNat n ∧ n < 2 ^ 64 := fun lt z => by
    obtain ⟨y, ey⟩ : ∃ y, y = Book.dgOf n := ⟨_, rfl⟩
    rw [← ey] at z ⊢
    have e : dgB y = leB 8 ⟨y.a⟩ ++ (leB 8 ⟨y.b⟩ ++ (leB 8 ⟨y.c⟩ ++ leB 8 ⟨y.d⟩)) := by simp only [dgB, List.append_assoc]
    rw [e, List.drop_left' (leB_length _ _), List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true] at z
    have b0 : y.b.toNat = 0 := congrArg UInt64.toNat (leB_zeros z.1)
    have c0 : y.c.toNat = 0 := congrArg UInt64.toNat (leB_zeros z.2.1)
    have d0 : y.d.toNat = 0 := congrArg UInt64.toNat (leB_zeros z.2.2)
    have nn : n = y.a.toNat := by
      have := nat_dgOf lt
      rw [← ey] at this
      unfold Dg.nat at this; rw [b0, c0, d0] at this; omega
    refine ⟨?_, by rw [nn]; exact y.a.isLt⟩
    have w : wordIn (dgB y) .b8 0 = ⟨y.a⟩ := by
      refine leB_inj ?_
      rw [wordIn_low, e]
      refine Eq.trans (List.map_congr_left fun i hi => ?_) ((wordIn_low (bs := leB 8 ⟨y.a⟩)).symm.trans (congrArg _ (eight _)))
      have hi := List.mem_range.1 hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [leB_length]; exact hi), ← List.getD_eq_getElem?_getD]
    rw [w]; apply UInt64.toNat_inj.mp; rw [lit_toNat (by rw [nn]; exact y.a.isLt)]; exact nn.symm
  cases k with
  | entry | batch => exact ⟨by rw [h]; show (⟨_, (wordIn (leB 8 (.ofNat n)) .b8 0).toBitVec, 7, 7⟩ : Dg) = _; rw [eight], has⟩
  | places | went =>
    obtain ⟨w, lt⟩ := whole has.1 z
    exact ⟨by rw [h]; show (⟨_, (wordIn (dgB (Book.dgOf n)) .b8 0).toBitVec, 7, 7⟩ : Dg) = _; rw [w], lt⟩

theorem vaultK_is : vaultK = ⟨(word "SSQVAULT").toBitVec, 0, 7, 7⟩ := by
  unfold vaultK
  rw [show wordIn (tagB "SSQVAULT") .b8 0 = word "SSQVAULT" from wordIn_leB (k := 8) (by decide) (word "SSQVAULT").toNat_lt, show wordIn (List.replicate 32 0) .b8 0 = 0 by decide +kernel]; rfl

theorem names_hold (K : List UInt8 → Nat → UInt64) (t : UInt64) {Q : Asked} : Names ((chainAt K t).run progK) Q progK (· = vaultK) where
  prog := by decide
  one := fun _ _ _ _ _ a b => (at_is a).1.trans (at_is b).1.symm
  two := fun {V V'} hV hV' {k k' n n' x} a b => by
    have e := (at_is a).1.symm.trans (at_is b).1
    simp only [Dg.mk.injEq, UInt64.toBitVec_inj, and_true] at e
    obtain ⟨e1, e2⟩ := e
    have := congrArg UInt64.toNat e2
    rw [lit_toNat (at_is a).2, lit_toNat (at_is b).2] at this
    exact ⟨hV.trans hV'.symm, tags_apart _ _ e1, this⟩

/-- Who has another third word than 7 is no vault and no record. -/
theorem nowhere (K : List UInt8 → Nat → UInt64) (t : UInt64) {Q : Asked} {k : Dg} (h : k.c ≠ 7) : Nowhere ((chainAt K t).run progK) Q progK (· = vaultK) k := fun U hU => by
  subst hU
  exact ⟨fun e => h (by rw [e]; rfl), fun k' n a => h (by rw [(at_is a).1])⟩

/-- Each day's runtime is a host for the first day's addresses. -/
theorem host_at (K : List UInt8 → Nat → UInt64) (cost : UInt32 → VmState → Int64) (t : UInt64) : Host ((chainAt K 1).run progK) ((chainAt K t).run progK) K progK (handlerOf ((chainAt K t).run progK) cost) t.toNat where
  tidy := run_tidy
  system := run_system
  hashes := run_hashes
  answers := answers_handlerOf _ _
  clock := fun _ h => run_tells h
  price := run_priced
  derives := fun _ _ => ⟨derived_same, derived_same⟩

/-- The bonds' account is as the program asks it. -/
theorem bonds_hold (r : Dg) : Bonds (accWith tokenK 1000 bondData) vaultK (openTerms r) := by
  have hd : bondData.length < 2 ^ 20 := by rw [bondData_length]; decide
  obtain ⟨-, -, len, ⟨y, y1, y2⟩, there⟩ := accWith_is (o := tokenK) (lam := 1000) hd
  have F := (accWith_is (o := tokenK) (lam := 1000) hd).1.flat
  have bl := bondData_length
  -- Any of its bytes, by where they are.
  have part : ∀ {a b c : List UInt8} {n : Nat}, a.length = n → bondData = a ++ (b ++ c) → bytesAt (accWith tokenK 1000 bondData).g (.ofNat ((accWith tokenK 1000 bondData).a + (aData + n))) b.length = b := fun h e => by rw [← h]; exact accWith_bytes hd e
  refine ⟨fun j w hw => ?_, by rw [len, bl]; rfl, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · have hj : j < 4 := (List.getElem?_eq_some_iff.1 hw).1
    rw [y1 j hj]
    simp only [dg4, tokenK, Dg.mk.injEq] at y2
    obtain ⟨h0, h1, h2, h3⟩ := y2
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> cases hw
    · exact congrArg some (UInt64.toBitVec_inj.1 h0)
    · exact congrArg some (UInt64.toBitVec_inj.1 h1)
    · exact congrArg some (UInt64.toBitVec_inj.1 h2)
    · exact congrArg some (UInt64.toBitVec_inj.1 h3)
  · rw [openTerms_mint r j hj]
    obtain ⟨x, hx⟩ := there (8 * j) (by omega)
    rw [hx]
    have e : bondData = List.replicate (8 * j) 0 ++ (List.replicate 8 0 ++ (List.replicate (24 - 8 * j) 0 ++ (dgB vaultK ++ (List.replicate 44 0 ++ ([1] ++ List.replicate 56 0))))) := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
    have p := part (List.length_replicate ..) e
    rw [List.length_replicate, bytes_word, wAt_load F hx] at p
    exact congrArg some (leB_inj (p.trans rfl))
  · obtain ⟨z, z1, z2⟩ := words_of (g := (accWith tokenK 1000 bondData).g) (p := (accWith tokenK 1000 bondData).a + (aData + 32)) F fun j hj => by
      obtain ⟨x, hx⟩ := there (32 + 8 * j) (by omega); exact ⟨x, by rw [Nat.add_assoc, Nat.add_assoc]; exact hx⟩
    refine ⟨z, fun j hj => by have := z1 j hj; rwa [Nat.add_assoc, Nat.add_assoc] at this, z2.trans ?_⟩
    have p := part (a := List.replicate 32 0) (b := dgB vaultK) (List.length_replicate ..) rfl
    rw [dgB_length, bytes_dg] at p; exact dgB_inj p
  · exact part (a := List.replicate 32 0 ++ (dgB vaultK ++ List.replicate 8 0)) (b := [0, 0, 0, 0]) (c := List.replicate 32 0 ++ ([1] ++ List.replicate 56 0)) (by simp only [List.length_append, List.length_replicate, dgB_length]) (by simp only [bondData, List.append_assoc]; rfl)
  · exact part (a := List.replicate 32 0 ++ (dgB vaultK ++ List.replicate 44 0)) (b := [1]) (c := List.replicate 56 0) (by simp only [List.length_append, List.length_replicate, dgB_length]) (by simp only [bondData, List.append_assoc])
  · exact part (a := List.replicate 32 0 ++ (dgB vaultK ++ (List.replicate 44 0 ++ ([1] ++ List.replicate 20 0)))) (b := [0, 0, 0, 0]) (c := List.replicate 32 0) (by simp only [List.length_append, List.length_replicate, dgB_length, List.length_singleton])
      (by simp only [bondData, List.append_assoc]; rfl)

/-! ## The four transactions -/

/-- **A machine has units enough** for a transaction of the four instructions, of no more than four accounts: there is one at its entry with this input, whose run does not end for want of them. That is so of Solana's, whose budget is
1,400,000, by the measurements of the tests, and is not proved. -/
def Enough (out : Assembled) (h : UInt64 → SyscallHandler) : Prop :=
  ∀ (t : UInt64) (W : World) (ns : List Passed) (data : List UInt8) (op : Nat), Allowed W ns → ns.length ≤ 4 → data.length ≤ openLen → op ∈ [Life.opOpen, Life.opDeposit, Life.opFreeze, Life.opReclaim] → data[0]? = some (.ofNat op) →
    ∃ vm k, Entry vm ∧ vm.mem = inputOf W progK ns data ∧ Affords out.prog (h t) k vm

theorem firstDay_is {k : Dg} (h : k ≠ bondK) : ∃ lam, firstDay k = accWith Dg.zero lam [] ∧ lam.toNat ≤ 2 ^ 40 := by
  unfold firstDay
  rw [show (if k = bondK then accWith tokenK 1000 bondData else accWith Dg.zero 0 []) = accWith Dg.zero 0 [] from ite_eq_right h]
  split
  · exact ⟨_, rfl, by decide⟩
  · exact ⟨_, rfl, by decide⟩
theorem firstDay_bond : firstDay bondK = accWith tokenK 1000 bondData := by
  unfold firstDay; rw [ite_eq_right (by decide), ite_eq_left rfl]
theorem firstDay_full (k : Dg) : Full (firstDay k) := by
  by_cases h : k = bondK
  · rw [h, firstDay_bond]; exact (accWith_is (by rw [bondData_length]; decide)).1
  · obtain ⟨lam, e, -⟩ := firstDay_is h; rw [e]; exact (accWith_is (by decide)).1
theorem firstDay_plain {k : Dg} (h : k ≠ bondK) : (firstDay k).nobodys ∧ (firstDay k).hw aLen = some 0 ∧ ∃ lam, (firstDay k).hw aLamports = some lam ∧ lam.toNat ≤ 2 ^ 40 := by
  obtain ⟨lam, e, le⟩ := firstDay_is h
  rw [e]
  exact ⟨accWith_nobodys (by decide), (accWith_is (o := Dg.zero) (lam := lam) (d := []) (by decide)).2.2.1, lam, (accWith_is (o := Dg.zero) (lam := lam) (d := []) (by decide)).2.1, le⟩
theorem firstDay_rich {k : Dg} (h : k = openerK ∨ k = senderK) : (firstDay k).hw aLamports = some ((2 : UInt64) ^ 40) := by
  unfold firstDay; rw [ite_eq_left h]; exact (accWith_is (o := Dg.zero) (lam := 2 ^ 40) (d := []) (by decide)).2.1

theorem firstDay_none (k : Dg) : ¬ (firstDay k).own progK := fun o => by
  by_cases h : k = bondK
  · rw [h, firstDay_bond] at o
    obtain ⟨-, -, -, ⟨y, y1, y2⟩, -⟩ := accWith_is (o := tokenK) (lam := 1000) (d := bondData) (by rw [bondData_length]; decide)
    obtain ⟨z, z1, z2⟩ := o
    have : dg4 y = dg4 z := dg4_congr fun j hj => Option.some.inj ((y1 j hj).symm.trans (z1 j hj))
    exact absurd (y2.symm.trans (this.trans z2)) (by decide)
  · exact (firstDay_plain h).1.not_own (by decide) o
theorem firstDay_free {K : List UInt8 → Nat → UInt64} {Q : Asked} {V : Dg} {t : Kind} {n : Nat} {k : Dg} (a : At ((chainAt K 1).run progK) Q progK V t n k) : (firstDay k).nobodys :=
  (firstDay_plain (fun e => by have := (at_is a).1; rw [e] at this; have c := congrArg Dg.c this; exact absurd (show (0 : BitVec 64) = 7 from c) (by decide))).1

/-- The first day is one. -/
theorem firstDay_life (K : List UInt8 → Nat → UInt64) (Q : Asked) (out : Assembled) : Life ((chainAt K 1).run progK) K Q progK (· = vaultK) out [] 0 firstDay :=
  .deployed 0 (fun k => ⟨(firstDay_full k).flat, (firstDay_full k).low.1, (firstDay_full k).low.2⟩) firstDay_none fun _ _ _ _ _ a => firstDay_free a

/-- Four accounts that are four, each whole. -/
theorem four_allowed {W : World} {a b c d : Dg} {s1 w1 s2 w2 s3 w3 s4 w4 : Bool} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (fa : Full (W a)) (fb : Full (W b)) (fc : Full (W c)) (fd : Full (W d)) :
    Allowed W [.new a s1 w1, .new b s2 w2, .new c s3 w3, .new d s4 w4] := by
  have only : ∀ {j : Nat} {x : Dg} {s w : Bool}, ([.new a s1 w1, .new b s2 w2, .new c s3 w3, .new d s4 w4] : List Passed)[j]? = some (Passed.new x s w) → j = 0 ∧ x = a ∨ j = 1 ∧ x = b ∨ j = 2 ∧ x = c ∨ j = 3 ∧ x = d := fun {j x s w} e => by
    match j, e with
    | 0, e => cases e; exact .inl ⟨rfl, rfl⟩
    | 1, e => cases e; exact .inr (.inl ⟨rfl, rfl⟩)
    | 2, e => cases e; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | 3, e => cases e; exact .inr (.inr (.inr ⟨rfl, rfl⟩))
    | j + 4, e => simp at e
  refine ⟨by show 4 ≤ 32; decide, fun i j x _ _ _ _ p q => ?_, fun i j e => ?_, fun i x s w e => ?_⟩
  · rcases only p with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases only q with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;>
      first | rfl | (exfalso; rw [hp] at hq; first | exact ab hq | exact ab hq.symm | exact ac hq | exact ac hq.symm | exact ad hq | exact ad hq.symm | exact bc hq | exact bc hq.symm | exact bd hq | exact bd hq.symm | exact cd hq | exact cd hq.symm)
  · match i, e with
    | 0, e | 1, e | 2, e | 3, e => cases e
    | i + 4, e => simp at e
  · rcases only e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption

/-- The address of the vault's first entry. -/
def entryK : Dg := ⟨(word "SSQDEPST").toBitVec, 0, 7, 7⟩
theorem entryK_at (K : List UInt8 → Nat → UInt64) (t : UInt64) {Q : Asked} : At ((chainAt K t).run progK) Q progK vaultK .entry 0 entryK := by
  refine ⟨show 0 < 2 ^ 64 by decide, ?_⟩
  have h := there_is (K := K) (t := t) (I := progK) (P := progK) (a := tagB "SSQDEPST") (k := dgB vaultK) (c := leB 8 (.ofNat 0)) (by decide) (by rw [dgB_length]; decide) (by decide) (by decide)
  rwa [show wordIn (tagB "SSQDEPST") .b8 0 = word "SSQDEPST" from wordIn_leB (k := 8) (by decide) (word "SSQDEPST").toNat_lt, wordIn_leB (k := 8) (by decide) (by decide)] at h

/-- The operational first day of the four-run example. OPEN has
a derived vault address and an allowed account list. On this example chain a valid record has an available address exactly when
its seed is zero above the low word. This includes every entry and batch number.
The runtime model takes its assembly as a parameter. The installed ELF
in an SVM bank is witnessed separately in `Whole.SolanaWorld`. -/
theorem first_day (K : List UInt8 → Nat → UInt64) (Q : Asked) (out : Assembled)
    (cost : UInt32 → VmState → Int64) :
    let S := (chainAt K 1).run progK
    Names S Q progK (· = vaultK) ∧ Life S K Q progK (· = vaultK) out [] 0 firstDay ∧
    Host S S K progK (handlerOf S cost) 1 ∧ Serves S ∧ Pays S progK ∧
    Rents S (chainAt K 1).rate (chainAt K 1).years ∧
    (∀ k, Full (firstDay k)) ∧ (firstDay openerK).hw aLamports = some ((2 : UInt64) ^ 40) ∧
    Allowed firstDay (openSlots openerK vaultK bondK) ∧
    Derived S progK [tagB "SSQVAULT", dgB openerK, List.replicate 32 0] vaultK ∧
    At S Q progK vaultK .entry 0 entryK ∧
    ∀ t : Kind, ∀ n, t.has Q n → ((∃ x, At S Q progK vaultK t n x ∧ (firstDay x).nobodys) ↔
      ((t.seed n).drop 8).all (· == 0) = true) := by
  have ne7 : ∀ {k : Dg}, k.c ≠ 7 → k ≠ vaultK := fun h e => h (by rw [e]; rfl)
  refine ⟨names_hold K 1, firstDay_life K Q out, host_at K cost 1, run_serves, run_pays,
    run_rents, firstDay_full, firstDay_rich (.inl rfl),
    four_allowed (ne7 (by decide)) (by decide) (by decide) (ne7 (by decide)).symm
      (ne7 (by decide)).symm (by decide) (firstDay_full _) (firstDay_full _) (firstDay_full _) (firstDay_full _),
    there_is (by decide) (by rw [dgB_length]; decide) (by decide) (by decide),
    entryK_at K 1, fun t n hn => ?_⟩
  constructor
  · rintro ⟨x, a, _⟩
    exact (addr_is a.2).2
  intro fits
  have len : (t.seed n).length < 2 ^ 20 := by
    cases t <;> simp only [Kind.seed, leB_length, dgB_length] <;> decide
  have d := there_is (K := K) (t := 1) (I := progK) (P := progK)
    (a := tagB t.tag) (k := dgB vaultK) (c := t.seed n)
    (by cases t <;> decide) (by rw [dgB_length]; decide) len fits
  exact ⟨_, ⟨hn, d⟩, firstDay_free (Q := Q) (V := vaultK) (t := t) (n := n) ⟨hn, d⟩⟩

/-- A runtime that never answers cannot witness even the first entry. -/
#tooth tooth_unavailable_entry : ∀ (Q : Asked) I V x, ¬ At (fun _ _ _ => none) Q I V .entry 0 x := by
  rintro Q I V x ⟨_, _, _, _, _, _, _, _, h, _⟩
  cases h

/-- The three inputs, newest first. Each starts from the preceding result. -/
noncomputable def endingRuns (K : List UInt8 → Nat → UInt64) (r : Dg) (W1 W2 W : World) : List Past_ :=
  [⟨W2, W, 4, (chainAt K 4).run progK, inputOf W2 progK (freezeSlots vaultK) freezeData⟩,
    ⟨W1, W2, 2, (chainAt K 2).run progK, inputOf W1 progK (depositSlots senderK vaultK entryK) (depositData 5 Dg.zero backK)⟩,
    ⟨firstDay, W1, 1, (chainAt K 1).run progK, inputOf firstDay progK (openSlots openerK vaultK bondK) (openTerms r)⟩]

/-- **What there is after three runs**, by which a vault was opened over the state `r`, took five lamports, and ended: the accounts after each, `W1`, `W2` and `W`, and the port that it is. -/
structure Ended (K : List UInt8 → Nat → UInt64) (Q : Asked) (Nt : Native Unit) (out : Assembled) (r : Dg) (W1 W2 W : World) (P : Port) (Bs : List (List Exit)) (rent more slot : Nat) : Prop where
  life : Life ((chainAt K 1).run progK) K Q progK (· = vaultK) out (endingRuns K r W1 W2 W) 4 W
  stands : Stands ((chainAt K 1).run progK) (WasTold K) K Q Nt progK (· = vaultK) 3 4 W
  opened : IsVault (W1 vaultK) progK ∧ ∃ window gap rent more, BooksOf ((chainAt K 1).run progK) K Q progK W1 vaultK (fresh_ r 1 1 1 window gap) [] rent more
  sent : IsVault (W2 vaultK) progK ∧ ∃ P Bs rent more, BooksOf ((chainAt K 1).run progK) K Q progK W2 vaultK P Bs rent more ∧ P.v.settledAt = 1
  ended : IsVault (W vaultK) progK
  books : BooksOf ((chainAt K 1).run progK) K Q progK W vaultK P Bs rent more
  frozen : P.v.frozen = true ∧ P.v.settledAt = 1
  untaken : P.v.inbox = 0 ∧ P.v.deposits[0]? = some (backK, 5) ∧ P.v.reclaimed = []
  untouched : P.v.escaped = [] ∧ P.v.went = [] ∧
    ∀ (q : Asked) k (t : Kind) n, t = .places ∨ t = .went →
      At ((chainAt K 1).run progK) q progK vaultK t n k → W k = firstDay k
  since : slot ≤ 4 ∧ Since turbo Q Nt vaultK slot (Settle.patient P more) ∧ Early 3 4 P
  record : (W entryK).own progK ∧ (W entryK).w dKind = some (.ofNat kValue) ∧ ∃ y : Nat → UInt64, (∀ j, j < 4 → (W entryK).w (dPayer + 8 * j) = some (y j)) ∧ dg4 y = senderK
  back : W backK = firstDay backK
  all : ∀ k, Full (W k) ∧ ∀ z, (W k).hw aLamports = some z → z.toNat < 2 ^ 62

/-- No escape or key withdrawal has occurred. The only records whose
meaning depends on openings are therefore absent, even if we restrict
the set of hash queries to those actually made. -/
theorem Ended.booksFor {K Q Nt out r W1 W2 W P Bs rent more slot}
    (E : Ended K Q Nt out r W1 W2 W P Bs rent more slot) (q : Asked) :
    BooksOf ((chainAt K 1).run progK) K q progK W vaultK P Bs rent more := by
  obtain ⟨esc, went, free⟩ := E.untouched
  refine ⟨E.books.held, E.books.seat, fun k => ⟨fun {t n} a o => ?_, fun {t n} a o => ?_⟩,
    E.books.mine, E.books.rich⟩
  · cases t with
    | entry => exact (E.books.recs k).says (t := .entry) (n := n) a o
    | batch => exact (E.books.recs k).says (t := .batch) (n := n) a o
    | places => rw [free q k _ n (.inl rfl) a] at o; exact absurd o (firstDay_none k)
    | went => rw [free q k _ n (.inr rfl) a] at o; exact absurd o (firstDay_none k)
  · cases t with
    | entry => exact (E.books.recs k).unsaid (t := .entry) (n := n) a o
    | batch => exact (E.books.recs k).unsaid (t := .batch) (n := n) a o
    | places =>
      rw [free q k _ n (.inl rfl) a]
      exact ⟨firstDay_free a, fun p => by simpa [placed, esc] using p.1⟩
    | went =>
      rw [free q k _ n (.inr rfl) a]
      refine ⟨firstDay_free a, fun _ => ?_⟩
      rw [esc, went]
      exact ⟨rfl, fun _ => rfl⟩

set_option maxHeartbeats 1600000 in
/-- It suffices to budget OPEN on the initial accounts and the precise
DEPOSIT and FREEZE calls on the accounts returned by their predecessors.
These entry machines need no budget for any other instruction or slot. -/
theorem ends_from_transactions {out : Assembled} (b : build = .ok out)
    (K : List UInt8 → Nat → UInt64) (Nt : Native Unit) (cost : UInt32 → VmState → Int64)
    (Q : Asked) (heard : ∀ (t : UInt64) (W : World) (ns : List Passed) (data : List UInt8),
      Heard ((chainAt K t).run progK) Q (inputOf W progK ns data)) (r : Dg)
    (openRun : ∃ vm k, Entry vm ∧ vm.mem = inputOf firstDay progK
      (openSlots openerK vaultK bondK) (openTerms r) ∧
      Affords out.prog (handlerOf ((chainAt K 1).run progK) cost) k vm)
    (depositRun : ∀ W, Life ((chainAt K 1).run progK) K Q progK (· = vaultK) out
      [⟨firstDay, W, 1, (chainAt K 1).run progK, inputOf firstDay progK
        (openSlots openerK vaultK bondK) (openTerms r)⟩] 1 W →
      Allowed W (depositSlots senderK vaultK entryK) →
      ∃ vm k, Entry vm ∧ vm.mem = inputOf W progK (depositSlots senderK vaultK entryK)
        (depositData 5 Dg.zero backK) ∧
        Affords out.prog (handlerOf ((chainAt K 2).run progK) cost) k vm)
    (freezeRun : ∀ W1 W, Life ((chainAt K 1).run progK) K Q progK (· = vaultK) out
      [⟨W1, W, 2, (chainAt K 2).run progK, inputOf W1 progK
          (depositSlots senderK vaultK entryK) (depositData 5 Dg.zero backK)⟩,
        ⟨firstDay, W1, 1, (chainAt K 1).run progK, inputOf firstDay progK
          (openSlots openerK vaultK bondK) (openTerms r)⟩] 2 W →
      Allowed W (freezeSlots vaultK) →
      ∃ vm k, Entry vm ∧ vm.mem = inputOf W progK (freezeSlots vaultK) freezeData ∧
        Affords out.prog (handlerOf ((chainAt K 4).run progK) cost) k vm) :
    ∃ W1 W2 W P Bs rent more slot, Ended K Q Nt out r W1 W2 W P Bs rent more slot := by
  obtain ⟨names, life0, host1, serves1, pays1, rents1, full0, funded, -, derived, entry, -⟩ :=
    first_day K Q out cost
  have st0 : Stands ((chainAt K 1).run progK) (WasTold K) K Q Nt progK (· = vaultK) ([] : List Past_).length 0 firstDay :=
    ⟨fun k => ⟨(firstDay_full k).flat, (firstDay_full k).low.1, (firstDay_full k).low.2⟩, fun k iv => absurd iv.own (firstDay_none k), fun V iv => absurd iv.own (firstDay_none V), fun _ _ _ _ _ _ a => firstDay_free a, fun k o => absurd o (firstDay_none k),
      fun _ _ _ _ k _ o => absurd o (firstDay_none k)⟩
  have host := fun t => host_at K cost t
  have cheap : (perByte 3480 0x4000000000000000).toNat < 2 ^ 40 := by decide
  have cv : (vaultCost (perByte 3480 0x4000000000000000)).toNat ≤ 2 ^ 30 := by decide
  have ce : (Life.entryCost (perByte 3480 0x4000000000000000)).toNat ≤ 2 ^ 30 := by decide
  have big : ((2 : UInt64) ^ 40).toNat = 2 ^ 40 := by decide
  have apart : ∀ {k : Dg}, k.c ≠ 7 → Nowhere ((chainAt K 1).run progK) Q progK (· = vaultK) k := nowhere K 1
  have v7 : vaultK.c = 7 := rfl
  have ne7 : ∀ {k : Dg}, k.c ≠ 7 → k ≠ vaultK := fun h e => h (by rw [e]; rfl)
  -- The vault opens, in slot 1.
  have nv : vaultK ≠ bondK := (ne7 (by decide)).symm
  obtain ⟨vm1, k1, en1, hm1, pay1⟩ := openRun
  obtain ⟨W1, P1, rent1, more1, life1, st1, iv1, bk1, since1, early1, ⟨window, gap, eP⟩, same1, ⟨a1, a2, a3, a4, a5⟩, fullV1, others1⟩ := anyone_opens b names (Nt := Nt) life0 st0 (Nat.zero_le _) host1 serves1 pays1 rents1 cheap
    (who := openerK) (V := vaultK) (bond := bondK) (data := openTerms r) rfl (fun U hU t n a => by
      have := (at_is a).1; rw [vaultK_is] at this
      exact names_apart t vaultTag_ (by simp [otherNames]) (UInt64.toBitVec_inj.1 (congrArg Dg.a this)).symm) (openTerms_length r) rfl (openTerms_fit r)
    (by rw [openTerms_name]; exact derived) ⟨ne7 (by decide), by decide, by decide, nv, (ne7 (by decide)).symm, by decide⟩ (apart (by decide)) (apart (by decide))
    ⟨(firstDay_plain (by decide)).1, (firstDay_plain (by decide)).2.1⟩ ⟨(firstDay_plain nv).1, (firstDay_plain nv).2.1⟩ (by rw [firstDay_bond]; exact bonds_hold r) funded (by rw [big]; exact Nat.le_trans cv (by decide))
    (fun x _ => full0 x) (fun x hx z hz => by
      obtain ⟨-, -, l, l1, l2⟩ := firstDay_plain (k := x) (hx.elim (fun e => by rw [e]; decide) fun e => by rw [e]; exact nv)
      cases l1.symm.trans hz; omega) (heard 1 _ _ _) en1 hm1 pay1
  rw [openTerms_state, openTerms_lease, openTerms_wind] at eP
  subst eP
  have e6 : entryK ≠ vaultK := fun e => by rw [vaultK_is] at e; exact absurd (congrArg Dg.a e) (by decide +kernel)
  have untouched : ∀ {k : Dg}, k ≠ openerK → k ≠ vaultK → k ≠ bondK → k ≠ Dg.zero → W1 k = firstDay k := fun h1 h2 h3 h4 => same1 _ h1 h2 h3 h4
  have wE : W1 entryK = firstDay entryK := untouched (by decide +kernel) e6 (by decide +kernel) (by decide +kernel)
  have wS : W1 senderK = firstDay senderK := untouched (by decide) (ne7 (by decide)) (by decide) (by decide)
  have fz : Full (W1 Dg.zero) := (others1 _ (.inr (.inr rfl))).2.1
  have lamV : ∀ z, (W1 vaultK).hw aLamports = some z → z.toNat ≤ 2 ^ 40 + 2 ^ 30 := fun z hz => by
    cases a4.symm.trans hz
    obtain ⟨-, -, l, l1, l2⟩ := firstDay_plain nv
    cases l1.symm.trans a3
    have a5 : a2.toNat ≤ a1.toNat + (vaultCost (perByte 3480 0x4000000000000000)).toNat := a5
    omega
  -- Five lamports go in, in slot 2.
  have ns2 : (senderK ≠ vaultK) := ne7 (by decide)
  obtain ⟨vm2, k2, en2, hm2, pay2⟩ := depositRun W1 life1 (four_allowed ns2 (by decide +kernel) (by decide) e6.symm (ne7 (by decide)).symm (by decide +kernel)
    (wS ▸ firstDay_full _) fullV1 (wE ▸ firstDay_full _) fz)
  obtain ⟨W2, P2, Bs2, rent2, life2, st2, iv2, bk2, eP2, ⟨s2, le2, since2, early2⟩, own2, kind2, paid2, same2, fullV2, fullE2, fullS2, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3⟩, fullZ2, lamZ2⟩ :=
    anyone_deposits b names (Nt := Nt) life1 st1 (by show 1 < _; decide) (by decide) (by decide) (host 2) run_serves run_pays run_rents cheap iv1 (Nat.le_refl _) since1 early1 bk1 rfl
      (who := senderK) (E := entryK) (to := Dg.zero) (back := backK) (n := 5) (by decide) (by show 0 + 5 < _; decide) entry (by rw [wE]; exact ⟨(firstDay_plain (by decide +kernel)).1, (firstDay_plain (by decide +kernel)).2.1⟩)
      (apart (by decide)) (apart (by decide)) (by decide) (by rw [wS]; exact ⟨(firstDay_plain (by decide)).1, (firstDay_plain (by decide)).2.1⟩) (by rw [wS]; exact firstDay_rich (.inr rfl))
      (by rw [big, show (5 : UInt64).toNat = 5 from rfl]; exact Nat.le_trans (Nat.add_le_add_left ce _) (by decide))
      (fun x hx => by
        rcases hx with rfl | rfl | rfl | rfl
        · rw [wS]; exact firstDay_full _
        · exact fullV1
        · rw [wE]; exact firstDay_full _
        · exact fz)
      (fun x hx z hz => by
        rcases hx with rfl | rfl | rfl
        · rw [wS, firstDay_rich (.inr rfl)] at hz; cases hz; rw [big]; decide
        · have := lamV z hz; omega
        · rw [wE] at hz
          obtain ⟨-, -, l, l1, l2⟩ := firstDay_plain (k := entryK) (by decide +kernel)
          cases l1.symm.trans hz; omega) (heard 2 _ _ _) en2 hm2 pay2
  subst eP2
  -- Nobody settles, and in slot 4 somebody ends it.
  obtain ⟨vm3, k3, en3, hm3, pay3⟩ := freezeRun W1 W2 life2 ⟨by show 1 ≤ 32; decide, fun i j x _ _ _ _ p q => by
    cases i with
    | zero => cases j with
      | zero => rfl
      | succ j => simp [freezeSlots] at q
    | succ i => simp [freezeSlots] at p, fun i j e => by cases i <;> simp [freezeSlots] at e, fun i x s w e => by
    cases i with
    | zero => cases e; exact fullV2
    | succ i => simp [freezeSlots] at e⟩
  obtain ⟨W3, P3, Bs3, rent3, life3, st3, bk3, eP3, ⟨s3, le3, since3, early3⟩, same3, fullV3, iv3, lam3⟩ := anyone_freezes b names life2 st2 (by show 2 < _; decide) (by decide) (by decide) (host 4) run_serves iv2 fullV2 le2 since2 early2 bk2 rfl
    (by show (1 : UInt64).toNat ≠ 0; decide) (by show 1 + (1 : UInt64).toNat + (1 : UInt64).toNat < 4; decide) (heard 4 _ _ _) en3 hm3 pay3
  have xE : W3 entryK = W2 entryK := same3 _ e6
  have xS : W3 senderK = W2 senderK := same3 _ ns2
  have xB : W3 backK = firstDay backK := (same3 _ (ne7 (by decide))).trans ((same2 _ (by decide) (ne7 (by decide)) (by decide +kernel) (by decide)).trans (untouched (by decide) (ne7 (by decide)) (by decide) (by decide)))
  have noExit : ∀ (q : Asked) k (t : Kind) n, t = .places ∨ t = .went →
      At ((chainAt K 1).run progK) q progK vaultK t n k → W3 k = firstDay k := by
    intro q k t n ht a
    have h := (at_is a).1
    have ne : k ≠ vaultK := by
      intro e
      rw [e, vaultK_is] at h
      exact names_apart t vaultTag_ (by simp [otherNames]) (UInt64.toBitVec_inj.1 (congrArg Dg.a h)).symm
    have neE : k ≠ entryK := by
      intro e
      rw [e] at h
      have bad : entryK.a = (word t.tag).toBitVec := congrArg Dg.a h
      rcases ht with rfl | rfl <;> exact absurd bad (by decide +kernel)
    have far : ∀ {x : Dg}, x.c ≠ 7 → k ≠ x := fun z e => z (by rw [← e, h])
    rw [same3 _ ne, same2 _ (far (by decide)) ne neE (far (by decide))]
    exact untouched (far (by decide)) ne (far (by decide)) (far (by decide))
  refine ⟨W1, W2, W3, P3, Bs3, rent3, more1, s3, life3, st3, ⟨iv1, window, gap, rent1, more1, bk1⟩, ⟨iv2, _, Bs2, rent2, more1, bk2, rfl⟩, iv3, bk3, by rw [eP3]; exact ⟨rfl, rfl⟩, by rw [eP3]; exact ⟨rfl, rfl, rfl⟩, ⟨by rw [eP3]; rfl, by rw [eP3]; rfl, noExit⟩, ⟨le3, since3, early3⟩, by rw [xE]; exact ⟨own2, kind2, paid2⟩, xB, fun k => ?_⟩
  -- Each account, by the last run that was given it.
  have day : ∀ {k : Dg}, k ≠ bondK → ∀ z, (firstDay k).hw aLamports = some z → z.toNat ≤ 2 ^ 40 := fun h z hz => by
    obtain ⟨-, -, l, l1, l2⟩ := firstDay_plain h
    cases l1.symm.trans hz; exact l2
  have still : ∀ {k : Dg}, k ≠ vaultK → k ≠ senderK → k ≠ entryK → k ≠ Dg.zero → W3 k = W1 k := fun h1 h2 h3 h4 => (same3 _ h1).trans (same2 _ h2 h1 h3 h4)
  by_cases h1 : k = vaultK
  · subst h1
    refine ⟨fullV3, fun z hz => ?_⟩
    rw [lam3] at hz; cases b4.symm.trans hz
    have := lamV b1 b3
    have : (5 : UInt64).toNat = 5 := rfl
    omega
  by_cases h2 : k = senderK
  · subst h2
    refine ⟨by rw [xS]; exact fullS2, fun z hz => ?_⟩
    rw [xS] at hz; cases d2.symm.trans hz
    rw [big] at d3; omega
  by_cases h3 : k = entryK
  · subst h3
    refine ⟨by rw [xE]; exact fullE2, fun z hz => ?_⟩
    rw [xE] at hz; cases c4.symm.trans hz
    rw [wE] at c3
    have := day (by decide +kernel) _ c3
    have c5 : c2.toNat ≤ c1.toNat + (Life.entryCost (perByte 3480 0x4000000000000000)).toNat := c5
    omega
  by_cases h4 : k = Dg.zero
  · subst h4
    obtain ⟨-, -, y, y', y1, y2, y3⟩ := others1 Dg.zero (.inr (.inr rfl))
    refine ⟨by rw [same3 _ h1]; exact fullZ2, fun z hz => ?_⟩
    rw [same3 _ h1, lamZ2] at hz; cases y2.symm.trans hz
    have := day (by decide) _ y1
    omega
  rw [still h1 h2 h3 h4]
  by_cases h5 : k = openerK
  · subst h5
    obtain ⟨-, f, y, y', y1, y2, y3⟩ := others1 openerK (.inl rfl)
    refine ⟨f, fun z hz => ?_⟩
    cases y2.symm.trans hz
    have := day (by decide) _ y1
    omega
  by_cases h6 : k = bondK
  · subst h6
    obtain ⟨-, f, y, y', y1, y2, y3⟩ := others1 bondK (.inr (.inl rfl))
    refine ⟨f, fun z hz => ?_⟩
    cases y2.symm.trans hz
    rw [firstDay_bond, (accWith_is (o := tokenK) (lam := 1000) (d := bondData) (by rw [bondData_length]; decide)).2.1] at y1
    cases y1
    have : (1000 : UInt64).toNat = 1000 := rfl
    omega
  rw [untouched h5 h1 h6 h4]
  exact ⟨firstDay_full _, fun z hz => by have := day h6 z hz; omega⟩

/-- **There is one**: a vault opens, takes five lamports and ends, by three runs of the emitted file, on one chain, for any hash and any first state. `Q` is what the ledger's hash was asked of, for which it is enough that it
has what these inputs open. -/
theorem a_vault_ends {out : Assembled} (b : build = .ok out) (K : List UInt8 → Nat → UInt64) (Nt : Native Unit) (cost : UInt32 → VmState → Int64) (enough : Enough out fun t => handlerOf ((chainAt K t).run progK) cost) (Q : Asked)
    (heard : ∀ (t : UInt64) (W : World) (ns : List Passed) (data : List UInt8), Heard ((chainAt K t).run progK) Q (inputOf W progK ns data)) (r : Dg) : ∃ W1 W2 W P Bs rent more slot, Ended K Q Nt out r W1 W2 W P Bs rent more slot := by
  obtain ⟨-, -, -, -, -, -, -, -, allowed, -⟩ := first_day K Q out cost
  exact ends_from_transactions b K Nt cost Q heard r
    (enough 1 firstDay (openSlots openerK vaultK bondK) (openTerms r) Life.opOpen allowed
      (by decide) (Nat.le_of_eq (openTerms_length r)) (by decide) rfl)
    (fun W _ a => enough 2 W (depositSlots senderK vaultK entryK) (depositData 5 Dg.zero backK)
      Life.opDeposit a (by decide) (by rw [depositData_length]; decide) (by decide) rfl)
    (fun _ W _ a => enough 4 W (freezeSlots vaultK) freezeData Life.opFreeze a
      (by show 1 ≤ 4; decide) (by decide) (by decide) rfl)

theorem reclaim_slots : reclaimSlots vaultK entryK backK senderK = [.new vaultK false true, .new entryK false true, .new backK false true, .new senderK false true] := by unfold reclaimSlots; rw [ite_eq_right (by decide)]
theorem reclaim_allowed {W : World} (full : ∀ k, Full (W k)) : Allowed W (reclaimSlots vaultK entryK backK senderK) := by
  have ne7 : ∀ {k : Dg}, k.c ≠ 7 → vaultK ≠ k := fun h e => h (by rw [← e]; rfl)
  rw [reclaim_slots]
  exact four_allowed (fun e => by rw [vaultK_is] at e; exact absurd (congrArg Dg.a e) (by decide +kernel)) (ne7 (by decide)) (ne7 (by decide)) (by decide +kernel) (by decide +kernel) (by decide) (full _) (full _) (full _) (full _)

/-- The fourth run extends precisely the history of the frozen vault,
using its world both as the pre-state and to serialize the reclaim. -/
def Refunded (K : List UInt8 → Nat → UInt64) (Q : Asked) (out : Assembled)
    (r : Dg) (W1 W2 W3 W4 : World) (more : Nat) : Prop :=
  Life ((chainAt K 1).run progK) K Q progK (· = vaultK) out
    (⟨W3, W4, 5, (chainAt K 5).run progK, inputOf W3 progK
      (reclaimSlots vaultK entryK backK senderK) reclaimData⟩ :: endingRuns K r W1 W2 W3) 5 W4 ∧
  (∃ P Bs rent, BooksOf ((chainAt K 1).run progK) K Q progK W4 vaultK P Bs rent more) ∧
  ∃ y y', (firstDay backK).hw aLamports = some y ∧ (W3 backK).hw aLamports = some y ∧
    (W4 backK).hw aLamports = some y' ∧ y.toNat + 5 ≤ y'.toNat

set_option maxHeartbeats 800000 in
/-- Only RECLAIM on the accounts actually returned by FREEZE needs a budget. -/
theorem Ended.reclaim_from_transaction {K Q Nt out r W1 W2 W3 P3 Bs3 rent3 more1 s3}
    (E : Ended K Q Nt out r W1 W2 W3 P3 Bs3 rent3 more1 s3)
    (b : build = .ok out) (cost : UInt32 → VmState → Int64)
    (reclaimRun : ∃ vm k, Entry vm ∧ vm.mem = inputOf W3 progK
      (reclaimSlots vaultK entryK backK senderK) reclaimData ∧
      Affords out.prog (handlerOf ((chainAt K 5).run progK) cost) k vm)
    (heard : Heard ((chainAt K 5).run progK) Q (inputOf W3 progK
      (reclaimSlots vaultK entryK backK senderK) reclaimData)) :
    ∃ W4, Refunded K Q out r W1 W2 W3 W4 more1 := by
  obtain ⟨u1, u2, u3⟩ := E.untaken
  obtain ⟨le3, since3, early3⟩ := E.since
  obtain ⟨own, kind, yp, yp1, yp2⟩ := E.record
  obtain ⟨vm4, k4, en4, hm4, pay4⟩ := reclaimRun
  obtain ⟨W4, P4, Bs4, rent4, y, y', life4, bk4, hy, hy', le4⟩ := anyone_reclaims b (names_hold K 1) E.life E.stands (by show 3 < _; decide) (by decide) (by decide) (host_at K cost 5) run_serves E.ended le3 since3 early3 E.books E.frozen.1 (i := 0) (n := 5)
    (to := backK) (E := entryK) (who := senderK) u2 (by rw [u1]; exact Nat.le_refl _) (by rw [u3]; exact List.not_mem_nil) (entryK_at K 1) own (by rw [kind]; decide) ⟨yp1, yp2⟩ ⟨nowhere K 1 (by decide), nowhere K 1 (by decide)⟩
    (fun x _ => (E.all x).1) (fun x _ => (E.all x).2) heard en4 hm4 pay4
  exact ⟨W4, life4, ⟨P4, Bs4, rent4, bk4⟩, y, y', by rw [← E.back]; exact hy, hy, hy', le4⟩

theorem Ended.reclaim {K Q Nt out r W1 W2 W3 P3 Bs3 rent3 more1 s3}
    (E : Ended K Q Nt out r W1 W2 W3 P3 Bs3 rent3 more1 s3)
    (b : build = .ok out) (cost : UInt32 → VmState → Int64)
    (enough : Enough out fun t => handlerOf ((chainAt K t).run progK) cost)
    (heard : Heard ((chainAt K 5).run progK) Q (inputOf W3 progK
      (reclaimSlots vaultK entryK backK senderK) reclaimData)) :
    ∃ W4, Refunded K Q out r W1 W2 W3 W4 more1 := by
  exact E.reclaim_from_transaction b cost
    (enough 5 W3 (reclaimSlots vaultK entryK backK senderK) reclaimData Life.opReclaim
      (reclaim_allowed fun k => (E.all k).1) (by rw [reclaim_slots]; decide)
      (by decide) (by decide) rfl) heard

/-- **And the five lamports go back**: a whole life of a vault, by four runs. So the premises of the theorems over `Life` are met together, and by a world that has a vault. -/
theorem a_whole_life {out : Assembled} (b : build = .ok out) (K : List UInt8 → Nat → UInt64) (Nt : Native Unit) (cost : UInt32 → VmState → Int64) (enough : Enough out fun t => handlerOf ((chainAt K t).run progK) cost) (Q : Asked)
    (heard : ∀ (t : UInt64) (W : World) (ns : List Passed) (data : List UInt8), Heard ((chainAt K t).run progK) Q (inputOf W progK ns data)) :
    ∃ W1 W2 W3 P3 Bs3 rent3 more slot W4,
      Ended K Q Nt out Dg.zero W1 W2 W3 P3 Bs3 rent3 more slot ∧
      Refunded K Q out Dg.zero W1 W2 W3 W4 more := by
  obtain ⟨W1, W2, W3, P3, Bs3, rent3, more1, s3, E⟩ := a_vault_ends b K Nt cost enough Q heard Dg.zero
  obtain ⟨W4, R⟩ := E.reclaim b cost enough (heard 5 _ _ _)
  exact ⟨W1, W2, W3, P3, Bs3, rent3, more1, s3, W4, E, R⟩

/-- Reusing the pre-reclaim balance does not witness this refund. -/
#tooth tooth_unpaid_reclaim : ∀ {K Q out r W1 W2 W3 W4 more},
    Refunded K Q out r W1 W2 W3 W4 more →
    (W4 backK).hw aLamports ≠ (W3 backK).hw aLamports := by
  rintro K Q out r W1 W2 W3 W4 more ⟨-, -, y, y', -, hy, hy', paid⟩ same
  cases Option.some.inj (hy'.symm.trans (same.trans hy))
  omega

#assert_std_axioms first_day tooth_unavailable_entry tooth_unpaid_reclaim Ended.booksFor ends_from_transactions Ended.reclaim_from_transaction Ended.reclaim a_vault_ends a_whole_life
end SolanaLift.Vault
