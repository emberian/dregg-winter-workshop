-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Others
import SolanaLift.Ran.Defs
import SolanaLift.Vault.InputOf
import SolanaLift.Vault.ProgramWorld

/-!
# All accounts of a chain, as the vault's proofs have them

The vault's proofs have an account as a header and data in some memory (`Acc`), and all accounts there are as a function of their addresses (`World`). `worldOf f` is that for the accounts `f` of the specification, each in a memory of
its own. What the rules of the specification let become of an account while the program does not run (`Between`) is what `Life.other` asks (`other_step`).
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Layout PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt

set_option autoImplicit false

/-! ## Addresses -/

/-- The 32 bytes of four words. -/
def keyB (d : Dg) : ByteArray := ⟨(dgB d).toArray⟩
theorem keyB_size (d : Dg) : (keyB d).size = 32 := by show (dgB d).toArray.size = 32; rw [List.size_toArray, dgB_length]
/-- The address with these words. -/
def keyOfDg (d : Dg) : Svm.Pubkey := ⟨keyB d, keyB_size d⟩

theorem loadLE_words (b : ByteArray) (o : Nat) (l : List UInt8) (h : ∀ i, (hi : i < l.length) → b.get! (o + i) = l[i]) (v : UInt64) (e : l = leB 8 v) : Svm.loadLE64 b o 8 = v := by
  subst e
  have g : ∀ i, i < 8 → b.get! (o + i) = (v >>> .ofNat (8 * i)).toUInt8 := fun i hi => by rw [h i (by rw [leB_length]; exact hi)]; simp [leB]
  apply UInt64.toNat_inj.mp
  rw [Svm.loadLE64_toNat _ _ _ (by decide)]
  have b0 := g 0 (by decide); have b1 := g 1 (by decide); have b2 := g 2 (by decide); have b3 := g 3 (by decide)
  have b4 := g 4 (by decide); have b5 := g 5 (by decide); have b6 := g 6 (by decide); have b7 := g 7 (by decide)
  rw [Nat.add_zero] at b0
  simp only [Svm.loadLE, Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow, Nat.div_one]
  have := v.toNat_lt
  omega

theorem dgB_get (d : Dg) (j : Nat) (hj : j < 4) (i : Nat) (hi : i < 8) : (dgB d)[8 * j + i]? = (leB 8 (match j with | 0 => ⟨d.a⟩ | 1 => ⟨d.b⟩ | 2 => ⟨d.c⟩ | _ => ⟨d.d⟩))[i]? := by
  unfold dgB
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp only [List.getElem?_append, List.length_append, leB_length]
  · ifs; simp
  · ifs; congr 1; omega
  · ifs; congr 1; omega
  · ifs; congr 1; omega

theorem word_keyB (d : Dg) (j : Nat) (hj : j < 4) : wordAt (keyB d) j = match j with | 0 => ⟨d.a⟩ | 1 => ⟨d.b⟩ | 2 => ⟨d.c⟩ | _ => ⟨d.d⟩ := by
  refine loadLE_words _ _ _ (fun i hi => ?_) _ rfl
  have hi : i < 8 := by rwa [leB_length] at hi
  have := (dgB_get d j hj i hi).trans (List.getElem?_eq_getElem (by rw [leB_length]; exact hi))
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 this
  show (dgB d).toArray[8 * j + i]! = _
  rw [getElem!_pos _ _ (by rw [List.size_toArray]; exact h1), List.getElem_toArray]; exact h2

theorem dgK_keyOf (d : Dg) : dgK (keyOfDg d) = d := by
  unfold dgK dg4 keyOfDg
  simp only [word_keyB d 0 (by decide), word_keyB d 1 (by decide), word_keyB d 2 (by decide), word_keyB d 3 (by decide)]

/-- Bytes are their words. -/
theorem bytes_of_words {a b : ByteArray} (ha : a.size = 32) (hb : b.size = 32) (h : ∀ j, j < 4 → wordAt a j = wordAt b j) : a = b := by
  apply Svm.bytes_eq_of_loadLE (by rw [ha, hb])
  intro k hk
  rw [ha] at hk
  have w := congrArg UInt64.toNat (h (k / 8) (by omega))
  unfold wordAt at w
  rw [Svm.loadLE64_toNat _ _ _ (by decide), Svm.loadLE64_toNat _ _ _ (by decide)] at w
  have byte : ∀ (c : ByteArray) (o i : Nat), i < 8 → Svm.loadLE c o 8 / 256 ^ i % 256 = (c.get! (o + i)).toNat := fun c o i hi => by
    have l0 := (c.get! o).toNat_lt; have l1 := (c.get! (o + 1)).toNat_lt; have l2 := (c.get! (o + 2)).toNat_lt; have l3 := (c.get! (o + 3)).toNat_lt
    have l4 := (c.get! (o + 4)).toNat_lt; have l5 := (c.get! (o + 5)).toNat_lt; have l6 := (c.get! (o + 6)).toNat_lt; have l7 := (c.get! (o + 7)).toNat_lt
    simp only [Svm.loadLE, Nat.add_assoc, Nat.reduceAdd]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals simp only [Nat.reducePow, Nat.add_zero]; omega
  have e := byte a (8 * (k / 8)) (k % 8) (by omega)
  have e' := byte b (8 * (k / 8)) (k % 8) (by omega)
  rw [show 8 * (k / 8) + k % 8 = k by omega] at e e'
  simp only [Svm.loadLE]
  rw [← e, ← e', w]

theorem dgK_words {k k' : Svm.Pubkey} (h : dgK k = dgK k') : ∀ j, j < 4 → wordAt k.bytes j = wordAt k'.bytes j := by
  unfold dgK at h
  generalize wordAt k.bytes = f at h ⊢
  generalize wordAt k'.bytes = f' at h ⊢
  unfold dg4 at h
  simp only [Dg.mk.injEq] at h
  intro j hj
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact UInt64.toBitVec_inj.1 h.1
  · exact UInt64.toBitVec_inj.1 h.2.1
  · exact UInt64.toBitVec_inj.1 h.2.2.1
  · exact UInt64.toBitVec_inj.1 h.2.2.2

theorem pubkey_of_words {o k : Svm.Pubkey} (h : ∀ j, j < 4 → wordAt o.bytes j = wordAt k.bytes j) : o = k := by
  obtain ⟨p, hp⟩ := o; obtain ⟨q, hq⟩ := k
  have : p = q := bytes_of_words hp hq h
  subst this; rfl

theorem dgK_inj {k k' : Svm.Pubkey} (h : dgK k = dgK k') : k = k' := pubkey_of_words (dgK_words h)

theorem keyOf_dgK (k : Svm.Pubkey) : keyOfDg (dgK k) = k := dgK_inj (dgK_keyOf _)

theorem dgK_zero : dgK Svm.Pubkey.systemProgram = Dg.zero := by decide +kernel

/-! ## Accounts -/

section
variable {x y : Acc} {a b : Svm.Account}

theorem words_of_dg4 {f g : Nat → UInt64} (h : dg4 f = dg4 g) : ∀ j, j < 4 → f j = g j := by
  unfold dg4 at h
  simp only [Dg.mk.injEq] at h
  intro j hj
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact UInt64.toBitVec_inj.1 h.1
  · exact UInt64.toBitVec_inj.1 h.2.1
  · exact UInt64.toBitVec_inj.1 h.2.2.1
  · exact UInt64.toBitVec_inj.1 h.2.2.2

/-- A program owns the account there if it does here. -/
theorem ShowsA.own_iff (h : ShowsA x a) (I : Svm.Pubkey) : x.own (dgK I) ↔ a.owner = I := by
  constructor
  · rintro ⟨w, h1, h2⟩
    refine pubkey_of_words fun j hj => ?_
    rw [← words_of_dg4 (h2 : dg4 w = dg4 (wordAt I.bytes)) j hj]
    exact Option.some.inj ((h.owner j hj).symm.trans (h1 j hj))
  · rintro rfl
    exact ⟨wordAt a.owner.bytes, h.owner, rfl⟩

theorem system_words : ∀ j, j < 4 → wordAt Svm.Pubkey.systemProgram.bytes j = 0 := by decide +kernel

theorem ShowsA.nobodys_iff (h : ShowsA x a) : x.nobodys ↔ a.owner = Svm.Pubkey.systemProgram := by
  constructor
  · exact fun n => pubkey_of_words fun j hj => (Option.some.inj ((h.owner j hj).symm.trans (n j hj))).trans (system_words j hj).symm
  · intro e j hj; rw [h.owner j hj, e, system_words j hj]

theorem ShowsA.len_eq (h : ShowsA x a) : x.len = a.data.size := by
  obtain ⟨z, h1, h2⟩ := h.len
  unfold Acc.len; rw [h1]; exact h2

theorem ShowsA.at_byte (h : ShowsA x a) {o : Nat} (ho : o < a.data.size) : (memOf x.g).byte (.ofNat (x.a + (aData + o))) = a.data.get! o := (h.data o ho).1

/-- A word of the data. -/
theorem ShowsA.word (sx : Sound x) (h : ShowsA x a) {o : Nat} (ho : o + 8 ≤ a.data.size) : x.w o = some (Svm.loadLE64 a.data o 8) := by
  have r : Readable x.g (.ofNat (x.a + (aData + o))) 8 := fun i hi => by
    rw [ofNat_add, show x.a + (aData + o) + i = x.a + (aData + (o + i)) by omega]; exact (h.data (o + i) (by omega)).2
  refine (load_word sx.flat (w := .b8) r).trans (congrArg some ?_)
  symm
  refine loadLE_words _ _ (Vault.bytesAt x.g (.ofNat (x.a + (aData + o))) 8) (fun i hi => ?_) _ (bytes_word ..)
  have hi : i < 8 := by simpa [Vault.bytesAt] using hi
  simp only [Vault.bytesAt, List.getElem_map, List.getElem_range]
  rw [ofNat_add, show x.a + (aData + o) + i = x.a + (aData + (o + i)) by omega]; exact ((h.data (o + i) (by omega)).1).symm

/-- **Two memories that show the same account**, but for more lamports. -/
theorem shows_like (sx : Sound x) (sy : Sound y) (hx : ShowsA x a) (hy : ShowsA y b) (ho : b.owner = a.owner) (hd : b.data = a.data) : x.Like y where
  owner j hj := by rw [hx.owner j hj, hy.owner j hj, ho]
  len := by
    obtain ⟨z, h1, h2⟩ := hx.len
    obtain ⟨z', h1', h2'⟩ := hy.len
    rw [h1, h1']; exact congrArg some (UInt64.toNat_inj.mp (by rw [h2, h2', hd]))
  data o h := by rw [hx.len_eq] at h; rw [hx.word sx h, hy.word sy (by rw [hd]; exact h), hd]
  byte o h := by rw [hx.len_eq] at h; rw [hx.at_byte h, hy.at_byte (by rw [hd]; exact h), hd]

theorem shows_less (hx : ShowsA x a) (hy : ShowsA y b) (h : a.lamports ≤ b.lamports) : NoLess x y := by
  obtain ⟨z, h1, h2⟩ := hx.lamports
  obtain ⟨z', h1', h2'⟩ := hy.lamports
  exact ⟨z, z', h1, h1', by omega⟩

theorem shows_zero (sx : Sound x) (h : ShowsA x a) (z : a.data.AllZero) (long : 8 ≤ x.len) : x.w 0 = some 0 := by
  rw [h.len_eq] at long
  rw [h.word sx (by omega)]
  have g : ∀ i, i < 8 → a.data.get! (0 + i) = 0 := fun i hi => z _ (by
    show a.data.data[0 + i]! ∈ _
    rw [getElem!_pos a.data.data (0 + i) (show 0 + i < a.data.data.size by have : a.data.data.size = a.data.size := rfl; omega)]
    exact Array.getElem_mem _)
  have := loadLE_words a.data 0 (leB 8 0) (fun i hi => by rw [g i (by rwa [leB_length] at hi)]; simp [leB]) 0 rfl
  rw [this]
end

/-- What is before the owner: whether the account can be executed, in the fourth byte, where a header has it. -/
def front (x : Bool) : List UInt8 := [0, 0, 0, Vault.flag x, 0, 0, 0, 0] ++ List.replicate 32 0
theorem front_length (x : Bool) : (front x).length = 40 := rfl

/-- The bytes of an account's header and data. -/
def headed (a : Svm.Account) : List UInt8 := front a.executable ++ (a.owner.bytes.data.toList ++ (leB 8 (.ofNat a.lamports) ++ (leB 8 (.ofNat a.data.size) ++ a.data.data.toList)))

/-- **An account in a memory of its own.** One that is longer than any may be is not shown. -/
def accOf (a : Svm.Account) : Acc := ⟨memWith (if a.data.size ≤ Svm.maxPermittedDataLength then headed a else []), input⟩

theorem headed_length (a : Svm.Account) : (headed a).length = 88 + a.data.size := by
  have : a.owner.bytes.data.size = 32 := a.owner.size_eq
  simp only [headed, List.length_append, front_length, leB_length, Array.length_toList, this]
  show 40 + (32 + (8 + (8 + a.data.size))) = _
  omega

theorem accOf_sound (a : Svm.Account) : Sound (accOf a) := by
  refine ⟨mem_flat ?_, Nat.le_refl _, by show input < 2 ^ 40; decide⟩
  have m : Svm.maxPermittedDataLength = 10485760 := rfl
  split
  · rw [headed_length]; omega
  · decide

/-- **It shows the account.** -/
theorem accOf_shows {a : Svm.Account} (h1 : a.lamports < 2 ^ 64) (h2 : a.data.size ≤ Svm.maxPermittedDataLength) : ShowsA (accOf a) a := by
  have m : Svm.maxPermittedDataLength = 10485760 := rfl
  have e : accOf a = ⟨memWith (headed a), input⟩ := by unfold accOf; rw [ite_eq_left h2]
  have short : (headed a).length < 2 ^ 31 := by rw [headed_length]; omega
  have F := mem_flat short
  have ow : a.owner.bytes.data.toList.length = 32 := a.owner.size_eq
  rw [e]
  -- A word at `o` of the header.
  have word : ∀ (p r : List UInt8) (v : UInt64), headed a = p ++ (leB 8 v ++ r) → Vault.wd (memWith (headed a)) (input + p.length) = some v := fun p r v eq => by
    obtain ⟨h3, h4⟩ := mem_part (a := p) (b := leB 8 v) (c := r) (by rw [← eq]; exact short)
    rw [← eq, leB_length] at h3 h4
    exact word_of F h3 h4
  refine ⟨fun j hj => ?_, ⟨.ofNat a.lamports, ?_, by rw [UInt64.toNat_ofNat']; omega⟩, ⟨.ofNat a.data.size, ?_, by rw [UInt64.toNat_ofNat']; omega⟩, fun o ho => ?_⟩
  · -- The owner's words.
    have at_ : ∀ i, i < 8 → (headed a)[40 + (8 * j + i)]? = some (a.owner.bytes.get! (8 * j + i)) := fun i hi => by
      unfold headed
      rw [List.getElem?_append_right (by rw [front_length]; omega), front_length, List.getElem?_append_left (by rw [ow]; omega), show 40 + (8 * j + i) - 40 = 8 * j + i by omega, List.getElem?_eq_getElem (by rw [ow]; omega)]
      refine congrArg some ?_
      show _ = a.owner.bytes.data[8 * j + i]!
      rw [getElem!_pos _ _ (by have : a.owner.bytes.data.size = 32 := a.owner.size_eq; omega), Array.getElem_toList]
    have by_ : ∀ i, i < 8 → (memOf (memWith (headed a))).byte (.ofNat (input + (aOwner + 8 * j)) + .ofNat i) = a.owner.bytes.get! (8 * j + i) ∧ (memOf (memWith (headed a))).rd (.ofNat (input + (aOwner + 8 * j)) + .ofNat i) := fun i hi => by
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 (at_ i hi)
      obtain ⟨h5, h6⟩ := mem_byte short h3
      rw [ofNat_add, show input + (aOwner + 8 * j) + i = input + (40 + (8 * j + i)) by have : aOwner = 40 := rfl; omega]
      exact ⟨h5.trans h4, h6⟩
    refine (load_word F (w := .b8) fun i hi => (by_ i hi).2).trans (congrArg some ?_)
    symm
    refine loadLE_words _ _ (Vault.bytesAt (memWith (headed a)) (.ofNat (input + (aOwner + 8 * j))) 8) (fun i hi => ?_) _ (bytes_word ..)
    have hi : i < 8 := by simpa [Vault.bytesAt] using hi
    simp only [Vault.bytesAt, List.getElem_map, List.getElem_range]
    exact (by_ i hi).1.symm
  · have := word (front a.executable ++ a.owner.bytes.data.toList) (leB 8 (.ofNat a.data.size) ++ a.data.data.toList) (.ofNat a.lamports) (by simp only [headed, List.append_assoc])
    rw [List.length_append, front_length, ow] at this; exact this
  · have := word (front a.executable ++ (a.owner.bytes.data.toList ++ leB 8 (.ofNat a.lamports))) a.data.data.toList (.ofNat a.data.size) (by simp only [headed, List.append_assoc])
    rw [List.length_append, List.length_append, front_length, ow, leB_length] at this; exact this
  · have h3 : 88 + o < (headed a).length := by rw [headed_length]; omega
    obtain ⟨h5, h6⟩ := mem_byte short h3
    have a5 : aData = 88 := rfl
    refine ⟨?_, by show (memOf (memWith (headed a))).rd (.ofNat (input + (aData + o))) ; rw [a5]; exact h6⟩
    show (memOf (memWith (headed a))).byte (.ofNat (input + (aData + o))) = _
    rw [a5, h5]
    have h7 : (headed a)[88 + o]? = some (a.data.get! o) := by
      unfold headed
      rw [List.getElem?_append_right (by rw [front_length]; omega), front_length, List.getElem?_append_right (by rw [ow]; omega), ow, List.getElem?_append_right (by rw [leB_length]; omega), leB_length,
        List.getElem?_append_right (by rw [leB_length]; omega), leB_length, show 88 + o - 40 - 32 - 8 - 8 = o by omega, List.getElem?_eq_getElem (by exact ho)]
      refine congrArg some ?_
      show _ = a.data.data[o]!
      rw [getElem!_pos a.data.data o ho, Array.getElem_toList]
    exact (List.getElem?_eq_some_iff.1 h7).2

/-! ## All of them -/

/-- **All accounts there are**, of a chain that has the account `f k` at each address `k`. -/
def worldOf (f : Svm.Pubkey → Svm.Account) : World := fun d => accOf (f (keyOfDg d))

/-- The world `W` has the accounts `f`. -/
structure ShowsW (W : World) (f : Svm.Pubkey → Svm.Account) : Prop where
  sound : ∀ d, Sound (W d)
  shows_ : ∀ k, ShowsA (W (dgK k)) (f k)

/-- No account has more lamports, or more bytes, than an account can have. -/
def Fit (f : Svm.Pubkey → Svm.Account) : Prop := ∀ k, (f k).lamports < 2 ^ 64 ∧ (f k).data.size ≤ Svm.maxPermittedDataLength

theorem worldOf_shows {f : Svm.Pubkey → Svm.Account} (h : Fit f) : ShowsW (worldOf f) f :=
  ⟨fun _ => accOf_sound _, fun k => by unfold worldOf; rw [keyOf_dgK]; exact accOf_shows (h k).1 (h k).2⟩

/-- What the runtime may make of the account `a` at the address `k` while the program `I` does not run: it stays with no fewer lamports, or it was not the program's, or was the program's without lamports and is gone. One that becomes the
program's has zeros. An account at an address of `Ours` that was the System program's stays that. -/
structure Aside (I : Svm.Pubkey) (Ours : Svm.Pubkey → Prop) (k : Svm.Pubkey) (a a' : Svm.Account) : Prop where
  each : (a'.owner = a.owner ∧ a'.data = a.data ∧ a.lamports ≤ a'.lamports) ∨ ¬ (a.owner = I ∧ a.lamports ≠ 0) ∧ (a'.owner = I → a'.data.AllZero)
  quiet : Ours k → a.owner = Svm.Pubkey.systemProgram → a'.owner = Svm.Pubkey.systemProgram

theorem Between.aside {I : Svm.Pubkey} {Ours : Svm.Pubkey → Prop} {k : Svm.Pubkey} {a a' : Svm.Account} (h : Between I a a') (q : Ours k → a.owner = Svm.Pubkey.systemProgram → a'.owner = Svm.Pubkey.systemProgram) : Aside I Ours k a a' :=
  ⟨by
    by_cases o : a.owner = I
    · obtain ⟨h1, h2, h3⟩ := h.kept o
      exact .inl ⟨h1.trans o.symm, h2, h3⟩
    · exact .inr ⟨fun c => o c.1, h.blank o⟩, q⟩

#assert_std_axioms accOf_shows shows_like worldOf_shows
end SolanaLift.Ran
