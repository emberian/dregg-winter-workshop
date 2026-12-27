-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabKey
import Dsig.Compiler.SlabCircuitCodec

/-!
# `Dsig.Compiler.SlabKeyCodec` — a key's `SLCL` bytes name one key

`keyBytes K` is what `dsig_slab::slab_circuit` loads, proves and verifies under, and what a key's digest
covers. `decodeKey` reads it back (`decodeKey_encode`), for every key the format holds (`Key.FitsU32`:
counts and indices are `u32`, and each family has its call's ports). So two such keys with one byte string
are one key (`keyBytes_inj`), and two keys with one digest are one key or their bytes are a collision of
the digest's hash.
-/

namespace Dsig.Compiler.SlabKey

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabCircuit.Slbc

set_option autoImplicit false

/-- A key as a circuit, its relations forgotten. -/
def keyCircuit (K : Key) : Circuit :=
  ⟨K.base, K.calls.map fun b => ⟨⟨b.tag, b.params, b.ins, b.outs, fun _ _ => True⟩, b.families⟩⟩

/-- A key's `SLCL` bytes; the digest a node records is of them. -/
def keyBytes (K : Key) : ByteArray := encode (keyCircuit K)

/-! ## The keys the format holds -/

def portFits (p : Nat × Nat) : Prop := p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32

instance (p : Nat × Nat) : Decidable (portFits p) := inferInstanceAs (Decidable (_ ∧ _))

/-- A family of a call with `i` input and `o` output ports. -/
def familyFits (i o : Nat) (f : Family) : Prop :=
  f.count < 2 ^ 32 ∧ f.ins.length = i ∧ f.outs.length = o ∧ (∀ p ∈ f.ins, portFits p) ∧ ∀ p ∈ f.outs, portFits p

instance (i o : Nat) (f : Family) : Decidable (familyFits i o f) := by delta familyFits; infer_instance

def CallForm.FitsU32 (b : CallForm) : Prop :=
  (toL b.tag.toUTF8).length < 2 ^ 32 ∧ b.params.length < 2 ^ 32 ∧ b.ins < 2 ^ 32 ∧ b.outs < 2 ^ 32 ∧
    b.families.length < 2 ^ 32 ∧ ∀ f ∈ b.families, familyFits b.ins b.outs f

instance (b : CallForm) : Decidable b.FitsU32 := by delta CallForm.FitsU32; infer_instance

/-- The keys `SLCL` can carry. -/
def Key.FitsU32 (K : Key) : Prop :=
  K.base.FitsU32 ∧ (encodeSlabCircuitSlbc K.base).size < 2 ^ 32 ∧ K.calls.length < 2 ^ 32 ∧ ∀ b ∈ K.calls, b.FitsU32

instance (K : Key) : Decidable K.FitsU32 := by delta Key.FitsU32; infer_instance

/-! ## The bytes as a list -/

def portBytes (p : Nat × Nat) : List UInt8 := u32Bytes p.1 ++ u32Bytes p.2

def familyBytes (f : Family) : List UInt8 := u32Bytes f.count ++ (f.ins.flatMap portBytes ++ f.outs.flatMap portBytes)

def callBytes (b : CallForm) : List UInt8 :=
  u32Bytes (toL b.tag.toUTF8).length ++ (toL b.tag.toUTF8 ++ (u32Bytes b.params.length ++ (b.params ++
    (u32Bytes b.ins ++ (u32Bytes b.outs ++ (u32Bytes b.families.length ++ b.families.flatMap familyBytes))))))

def keySpecBytes (K : Key) : List UInt8 :=
  u32Bytes 1279478867 ++ (u32Bytes 1 ++ (u32Bytes (toL (encodeSlabCircuitSlbc K.base)).length ++
    (toL (encodeSlabCircuitSlbc K.base) ++ (u32Bytes K.calls.length ++ K.calls.flatMap callBytes))))

theorem toL_length (b : ByteArray) : (toL b).length = b.size := rfl

theorem foldl_push_eq (b acc : ByteArray) : b.foldl ByteArray.push acc = b.data.foldl ByteArray.push acc := by
  unfold ByteArray.foldl Array.foldl
  rw [show b.foldlM (m := Id) (fun a x => pure (ByteArray.push a x)) acc 0 b.size =
    b.data.foldlM (m := Id) (fun a x => pure (ByteArray.push a x)) acc 0 b.data.size from ?_]
  unfold ByteArray.foldlM Array.foldlM
  have go : ∀ (i j : Nat) (x : ByteArray) (h : b.data.size ≤ b.data.size),
      ByteArray.foldlM.loop (m := Id) (fun a x => pure (ByteArray.push a x)) b b.size h i j x =
        Array.foldlM.loop (m := Id) (fun a x => pure (ByteArray.push a x)) b.data b.data.size h i j x := by
    intro i
    induction i with
    | zero => intro j x h; unfold ByteArray.foldlM.loop Array.foldlM.loop; rfl
    | succ i ih =>
      intro j x h
      unfold ByteArray.foldlM.loop Array.foldlM.loop
      split
      · rename_i hj
        rw [dite_eq_left (show j < b.data.size from hj)]
        exact ih (j + 1) _ h
      · rename_i hj
        rw [dite_eq_right (show ¬ j < b.data.size from hj)]
  simp only [show b.size = b.data.size from rfl, Nat.le_refl, dite_true]
  exact go _ _ _ (Nat.le_refl _)

theorem toL_list (l : List UInt8) (acc : ByteArray) : toL (l.foldl ByteArray.push acc) = toL acc ++ l := by
  have := toL_foldl (f := ByteArray.push) (fun x => [x]) toL_push l acc
  simpa using this

theorem toL_bytes (b acc : ByteArray) : toL (b.foldl ByteArray.push acc) = toL acc ++ toL b := by
  rw [foldl_push_eq, ← Array.foldl_toList]; exact toL_list _ _

theorem toL_family (acc : ByteArray) (f : Family) : toL (encodeFamily acc f) = toL acc ++ familyBytes f := by
  unfold encodeFamily
  rw [toL_foldl portBytes (fun a p => by rw [toL_pushU32, toL_pushU32, List.append_assoc]; rfl), toL_pushU32,
    List.flatMap_append, List.append_assoc]
  rfl

theorem toL_call (acc : ByteArray) (b : CallForm) :
    toL (encodeCallBlock acc ⟨⟨b.tag, b.params, b.ins, b.outs, fun _ _ => True⟩, b.families⟩) = toL acc ++ callBytes b := by
  unfold encodeCallBlock callBytes
  simp only [toL_foldl familyBytes toL_family, toL_pushU32, toL_list, toL_bytes, List.append_assoc, toL_length]

theorem toL_keyBytes (K : Key) : toL (keyBytes K) = keySpecBytes K := by
  unfold keyBytes encode keySpecBytes keyCircuit
  simp only [List.foldl_map]
  rw [toL_foldl callBytes toL_call]
  simp only [toL_pushU32, toL_bytes, List.length_map, List.append_assoc, toL_length]
  rfl

/-! ## Reading them -/

/-- The next `n` bytes. -/
def rdBytes (n : Nat) : Parser (List UInt8) := fun s =>
  let t := s.take n
  if t.length = n then some (t, s.drop n) else none

def rdPort : Parser (Nat × Nat) := fun s =>
  (rdU32 s).bind fun (a, s) => (rdU32 s).bind fun (b, s) => some ((a, b), s)

def rdFamily (i o : Nat) : Parser Family := fun s =>
  (rdU32 s).bind fun (n, s) => (rdMany rdPort i s).bind fun (is, s) => (rdMany rdPort o s).bind fun (os, s) =>
    some (⟨n, is, os⟩, s)

def rdCall : Parser CallForm := fun s =>
  (rdU32 s).bind fun (nt, s) =>
  (rdBytes nt s).bind fun (t, s) =>
  (String.fromUTF8? ⟨t.toArray⟩).bind fun tag =>
  (rdU32 s).bind fun (np, s) =>
  (rdBytes np s).bind fun (ps, s) =>
  (rdU32 s).bind fun (i, s) =>
  (rdU32 s).bind fun (o, s) =>
  (rdU32 s).bind fun (nf, s) =>
  (rdMany (rdFamily i o) nf s).bind fun (fs, s) =>
  some (⟨tag, ps, i, o, fs⟩, s)

/-- `"SLCL"` read as a little-endian `u32` is `1279478867`. -/
def rdKey : Parser Key := fun s =>
  (rdU32 s).bind fun (magic, s) =>
  (rdU32 s).bind fun (ver, s) =>
  if magic = 1279478867 ∧ ver = 1 then
    (rdU32 s).bind fun (n, s) =>
    (rdBytes n s).bind fun (b, s) =>
    (decodeSlabCircuitSlbc ⟨b.toArray⟩).bind fun base =>
    (rdU32 s).bind fun (nc, s) =>
    (rdMany rdCall nc s).bind fun (cs, s) =>
    some (⟨base, cs⟩, s)
  else none

/-- The key of an `SLCL` byte string; `none` when it is not one, trailing bytes included. -/
def decodeKey (bytes : ByteArray) : Option Key :=
  match rdKey (toL bytes) with
  | some (K, []) => some K
  | _ => none

theorem rdBytes_enc (l rest : List UInt8) : rdBytes l.length (l ++ rest) = some (l, rest) := by
  simp [rdBytes]

theorem rdPort_enc (p : Nat × Nat) (h : portFits p) (rest : List UInt8) :
    rdPort (portBytes p ++ rest) = some (p, rest) := by
  simp [rdPort, portBytes, List.append_assoc, rdU32_enc _ _ h.1, rdU32_enc _ _ h.2]

theorem rdFamily_enc {i o : Nat} (f : Family) (h : familyFits i o f) (rest : List UInt8) :
    rdFamily i o (familyBytes f ++ rest) = some (f, rest) := by
  obtain ⟨h1, rfl, rfl, h2, h3⟩ := h
  have hi := rdMany_enc rdPort portBytes f.ins fun p hp rest => rdPort_enc p (h2 p hp) rest
  have ho := rdMany_enc rdPort portBytes f.outs fun p hp rest => rdPort_enc p (h3 p hp) rest
  simp [rdFamily, familyBytes, List.append_assoc, rdU32_enc _ _ h1, hi, ho]

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? ⟨(toL s.toUTF8).toArray⟩ = some s := by
  have e : (⟨(toL s.toUTF8).toArray⟩ : ByteArray) = s.toByteArray := by simp [toL]
  rw [e, String.fromUTF8?, dite_eq_left s.isValidUTF8]
  rfl

theorem rdCall_enc (b : CallForm) (h : b.FitsU32) (rest : List UInt8) :
    rdCall (callBytes b ++ rest) = some (b, rest) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hf := rdMany_enc (rdFamily b.ins b.outs) familyBytes b.families fun f hf rest => rdFamily_enc f (h6 f hf) rest
  simp only [rdCall, callBytes, List.append_assoc, rdU32_enc _ _ h1, Option.bind_some, rdBytes_enc, fromUTF8?_toUTF8,
    rdU32_enc _ _ h2, rdU32_enc _ _ h3, rdU32_enc _ _ h4, rdU32_enc _ _ h5, hf]

/-- **A key's bytes read back to the key.** -/
theorem decodeKey_encode (K : Key) (h : K.FitsU32) : decodeKey (keyBytes K) = some K := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc := rdMany_enc rdCall callBytes K.calls (fun b hb rest => rdCall_enc b (h4 b hb) rest) []
  rw [List.append_nil] at hc
  have hb : decodeSlabCircuitSlbc ⟨(toL (encodeSlabCircuitSlbc K.base)).toArray⟩ = some K.base := by
    rw [show (⟨(toL (encodeSlabCircuitSlbc K.base)).toArray⟩ : ByteArray) = encodeSlabCircuitSlbc K.base from by simp [toL]]
    exact decodeSlabCircuitSlbc_encode _ h1
  have hm : (1279478867 : Nat) < 2 ^ 32 := by decide
  have hv : (1 : Nat) < 2 ^ 32 := by decide
  have hk : rdKey (keySpecBytes K) = some (K, []) := by
    simp only [rdKey, keySpecBytes, rdU32_enc _ _ hm, rdU32_enc _ _ hv, Option.bind_some, and_self, ite_true,
      rdU32_enc _ _ (show (toL (encodeSlabCircuitSlbc K.base)).length < 2 ^ 32 from h2), rdBytes_enc, hb, rdU32_enc _ _ h3, hc]
  rw [decodeKey, toL_keyBytes, hk]

/-- **The bytes determine the key**, among the keys the format holds. -/
theorem keyBytes_inj {K K' : Key} (h : K.FitsU32) (h' : K'.FitsU32) (e : keyBytes K = keyBytes K') : K = K' := by
  have := decodeKey_encode K h
  rw [e, decodeKey_encode K' h'] at this
  exact (Option.some.inj this).symm

#assert_std_axioms toL_keyBytes decodeKey_encode keyBytes_inj

/-! ## What the SLCL reader establishes -/

private theorem rdBytes_sound {n : Nat} {s r x : List UInt8} (h : rdBytes n s = some (x, r)) :
    x.length = n ∧ s = x ++ r := by
  unfold rdBytes at h
  dsimp only at h
  split at h
  · rename_i len
    cases Option.some.inj h
    exact ⟨len, (List.take_append_drop ..).symm⟩
  · cases h

theorem rdPort_sound {s r : List UInt8} {p : Nat × Nat} (h : rdPort s = some (p, r)) :
    portFits p ∧ s = portBytes p ++ r := by
  unfold rdPort at h
  obtain ⟨⟨a, t⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b, u⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨ba, rfl⟩ := rdU32_sound ha
  obtain ⟨bb, rfl⟩ := rdU32_sound hb
  exact ⟨⟨ba, bb⟩, by simp only [portBytes, List.append_assoc]⟩

theorem rdFamily_sound {i o : Nat} {s r : List UInt8} {f : Family} (h : rdFamily i o s = some (f, r)) :
    familyFits i o f ∧ s = familyBytes f ++ r := by
  unfold rdFamily at h
  obtain ⟨⟨n, t⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ins, u⟩, hi, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨outs, v⟩, ho, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨bn, rfl⟩ := rdU32_sound hn
  obtain ⟨li, bi, rfl⟩ := rdMany_sound rdPort_sound hi
  obtain ⟨lo, bo, rfl⟩ := rdMany_sound rdPort_sound ho
  exact ⟨⟨bn, li, lo, bi, bo⟩, by simp only [familyBytes, List.append_assoc]⟩

private theorem tag_bytes {bs : List UInt8} {tag : String}
    (h : String.fromUTF8? ⟨bs.toArray⟩ = some tag) : toL tag.toUTF8 = bs := by
  unfold String.fromUTF8? at h
  split at h
  · cases Option.some.inj h
    change bs.toArray.toList = bs
    simp
  · cases h

theorem rdCall_sound {s r : List UInt8} {b : CallForm} (h : rdCall s = some (b, r)) :
    b.FitsU32 ∧ s = callBytes b ++ r := by
  unfold rdCall at h
  obtain ⟨⟨nt, s₁⟩, hnt, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, s₂⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨tag, htag, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨np, s₃⟩, hnp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ps, s₄⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨i, s₅⟩, hi, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨o, s₆⟩, ho, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨nf, s₇⟩, hnf, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨fs, s₈⟩, hf, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨bt, rfl⟩ := rdU32_sound hnt
  obtain ⟨rfl, rfl⟩ := rdBytes_sound ht
  obtain rfl := tag_bytes htag
  obtain ⟨bp, rfl⟩ := rdU32_sound hnp
  obtain ⟨rfl, rfl⟩ := rdBytes_sound hp
  obtain ⟨bi, rfl⟩ := rdU32_sound hi
  obtain ⟨bo, rfl⟩ := rdU32_sound ho
  obtain ⟨bf, rfl⟩ := rdU32_sound hnf
  obtain ⟨rfl, ff, rfl⟩ := rdMany_sound (rdFamily_sound (i := i) (o := o)) hf
  exact ⟨⟨bt, bp, bi, bo, bf, ff⟩, by simp only [callBytes, List.append_assoc]⟩

theorem rdKey_sound {s r : List UInt8} {K : Key} (h : rdKey s = some (K, r)) :
    K.FitsU32 ∧ s = keySpecBytes K ++ r := by
  unfold rdKey at h
  obtain ⟨⟨magic, s₁⟩, hm, rest1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ver, s₂⟩, hv, rest2⟩ := Option.bind_eq_some_iff.1 rest1
  dsimp only at rest2
  split at rest2
  case isFalse => cases rest2
  rename_i hdr
  obtain ⟨rfl, rfl⟩ := hdr
  obtain ⟨⟨n, s₃⟩, hn, rest3⟩ := Option.bind_eq_some_iff.1 rest2
  obtain ⟨⟨b, s₄⟩, hb, rest4⟩ := Option.bind_eq_some_iff.1 rest3
  obtain ⟨base, hbase, rest5⟩ := Option.bind_eq_some_iff.1 rest4
  obtain ⟨⟨nc, s₅⟩, hnc, rest6⟩ := Option.bind_eq_some_iff.1 rest5
  obtain ⟨⟨cs, s₆⟩, hc, rest7⟩ := Option.bind_eq_some_iff.1 rest6
  cases Option.some.inj rest7
  obtain ⟨-, rfl⟩ := rdU32_sound hm
  obtain ⟨-, rfl⟩ := rdU32_sound hv
  obtain ⟨bn, rfl⟩ := rdU32_sound hn
  obtain ⟨rfl, rfl⟩ := rdBytes_sound hb
  obtain ⟨fb, bytes⟩ := decodeSlabCircuitSlbc_sound hbase
  have eb : b = toL (encodeSlabCircuitSlbc base) := by
    rw [toL_encode]
    simpa [toL] using bytes
  subst b
  obtain ⟨bc, rfl⟩ := rdU32_sound hnc
  obtain ⟨rfl, fc, rfl⟩ := rdMany_sound rdCall_sound hc
  exact ⟨⟨fb, bn, bc, fc⟩, by simp only [keySpecBytes, List.append_assoc]⟩

/-- The complete input, including the nested circuit, is the canonical encoding. -/
theorem decodeKey_sound {bytes : ByteArray} {K : Key} (h : decodeKey bytes = some K) :
    K.FitsU32 ∧ toL bytes = keySpecBytes K := by
  unfold decodeKey at h
  split at h
  · rename_i k hk
    cases Option.some.inj h
    simpa only [List.append_nil] using rdKey_sound hk
  · cases h

/-- Equality of encodings identifies keys supplied by the byte reader. -/
theorem decoded_keyBytes_inj {a b : ByteArray} {K K' : Key} (ha : decodeKey a = some K)
    (hb : decodeKey b = some K') (e : keyBytes K = keyBytes K') : K = K' :=
  keyBytes_inj (decodeKey_sound ha).1 (decodeKey_sound hb).1 e

#assert_std_axioms decodeKey_sound decoded_keyBytes_inj

end Dsig.Compiler.SlabKey
