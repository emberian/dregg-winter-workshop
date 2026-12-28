-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Readers
import PanZk.Zkvm.PublicHttpsBytes

/-! # Region 28 at the directory's pinned field

The entry checks the path cells and sends the query for the length block.
The HTTP reader supplies the upper bound on the start of the body. The
JSON scanner receives all three of these inputs.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked recAt chain ChainIn)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (Reading strictReading)
open PanZk.WitnessedCall (Bytes ByteRange PathSeg JVal JObj readJson responseView)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false

/-- The directory entry's actual 22 words, with one field key. -/
def jsonAtPathC (R : Reading) (H : Comp) (Q : Asked) : RegionContract := fun mem pos rlen cs _ =>
  ∀ (base p : Word) (key : Bytes) (acc : Dg),
    cs = ([base, 0#64, 0#64, 0#64, 0#64, p, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 1#64, 10#64, 66#64] ++ (acc.words ++ [0#64])) →
    pos.toNat ≤ rlen.toNat → PathAt mem p [.key key] →
    acc = H Dg.zero ⟨66#64, 0#64, 0#64, 0#64⟩ → Q Dg.zero ⟨66#64, 0#64, 0#64, 0#64⟩ →
    ∃ raw : Bytes, raw.length = 66 ∧ ByteRange raw ∧
      R.value (streamBytes mem base pos.toNat (rlen.toNat - pos.toNat)) [.key key] raw ∧
      (let blocks : List Dg := ⟨66#64, 0#64, 0#64, 0#64⟩ ::
          (valueWords raw 9).map fun w => (⟨w, 0#64, 0#64, 0#64⟩ : Dg)
       recAt mem (BitVec.ofNat 64 cWebWords) = chain H blocks ∧ ChainIn H Q Dg.zero blocks)

private theorem segment_unique {mem : Heap} {p : Word} {a b : PathSeg}
    (ha : SegAt mem p a) (hb : SegAt mem p b) : a = b := by
  cases a <;> cases b <;> simp only [SegAt] at ha hb
  · rename_i k l
    obtain ⟨hk, _, hpk, ek⟩ := ha
    obtain ⟨hl, _, hpl, el⟩ := hb
    have eq := congrArg (fun q : Word × Word => q.2.toNat) (hpk.symm.trans hpl)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k.length < 2^64 by omega),
      Nat.mod_eq_of_lt (show l.length < 2^64 by omega)] at eq
    have e := congrArg (List.take k.length) (ek.symm.trans el)
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, eq,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length] at e
    rw [e]
  · exact absurd (congrArg Prod.fst (ha.2.2.1.symm.trans hb.2)) (by change ¬1#64 = 2#64; decide)
  · exact absurd (congrArg Prod.fst (ha.2.symm.trans hb.2.2.1)) (by change ¬2#64 = 1#64; decide)
  · rename_i i j
    have eq := congrArg (fun q : Word × Word => q.2.toNat) (ha.2.symm.trans hb.2)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by have := ha.1; omega),
      Nat.mod_eq_of_lt (show j < 2^64 by have := hb.1; omega)] at eq
    rw [eq]

/-- Two paths laid from the same cell with the same number of segments
agree, including their exact key bytes and array indices. -/
theorem PathAt.unique {mem : Heap} {p : Word} {a b : List PathSeg}
    (ha : PathAt mem p a) (hb : PathAt mem p b) (len : a.length = b.length) : a = b := by
  induction a generalizing p b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [PathAt] at ha hb
      rw [segment_unique ha.1 hb.1, ih ha.2 hb.2 (Nat.succ.inj len)]

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book (DW)
open PanZk.Zkvm.SolanaSquared.PublicHttps (readBlockByte_bwp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook (readBlockByte U)
open PanZk.WitnessedCall.Text (byteOf streamByte)
open PanZk.WitnessedCall (jsonLex ser parse_ser)

/-- The block returned by `readLinearD` at the first cell after the segment
header. Its second pair starts at the next address for either parity. -/
def keyBlock (mem : Heap) (p : Word) : Dg :=
  let q := p + 1#64
  ⟨(mem q).1, (mem q).2, (mem (q + 1#64)).1, (mem (q + 1#64)).2⟩

private theorem keyBlock_byte (mem : Heap) (p : Word) (i : Nat) (bound : i < 32) :
    byteOf ((keyBlock mem p).words.getD (i / 8 % 4) 0#64) (i % 8) =
      streamByte mem (p + 1#64) i := by
  unfold streamByte
  have step : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  rcases step with e | e | e | e
  · simp [e, show i / 16 = 0 by omega, show i % 16 < 8 by omega, keyBlock, Dg.words]
  · simp [e, show i / 16 = 0 by omega, show ¬ i % 16 < 8 by omega, keyBlock, Dg.words]
  · simp [e, show i / 16 = 1 by omega, show i % 16 < 8 by omega, keyBlock, Dg.words]
  · simp [e, show i / 16 = 1 by omega, show ¬ i % 16 < 8 by omega, keyBlock, Dg.words]

/-- The byte compared by the scanner at an in-range key position.
The bound includes the last byte of a 32-byte key. -/
theorem keyByte_bwp {mem : Heap} {p : Word} {key : Bytes} {d : DW} {i : U}
    {sp : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
    {gv : Bool} {n : Nat} {es : ESt}
    (seg : SegAt mem p (.key key)) (hd : d.Lt n) (hi : i.id < n) (blk : d.v V = keyBlock mem p)
    (bound : (V i.id).toNat < (mem p).2.toNat) :
    SemBWP mem sp CallOk V g gv n es (readBlockByte d i)
      (fun out n' _ => n ≤ n' ∧ out.id < n' ∧ (V out.id).toNat = key.getD (V i.id).toNat 0) := by
  obtain ⟨len, _, header, bytes⟩ := seg
  rw [header] at bound
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show key.length < 2^64 by omega)] at bound
  refine (readBlockByte_bwp hd hi).weaken ?_
  intro out _ _ _ ⟨l, ho, hv⟩
  refine ⟨l, ho, ?_⟩
  have lt : (V i.id).toNat < 32 := by omega
  have eq := congrArg (fun bs : Bytes => bs[(V i.id).toNat]?) bytes
  rw [List.getElem?_append_left bound] at eq
  simp only [streamBytes, List.getElem?_map, List.getElem?_range lt, Option.map_some, Nat.zero_add] at eq
  rw [hv, blk, keyBlock_byte _ _ _ lt, List.getD_eq_getElem?_getD, ← eq]
  rfl

/-- The live comparison flag as the scanner advances through an
unescaped key. The flag stays false if the key in the body grows
longer than the pinned bytes. -/
def KeyPrefix (key seen : Bytes) (ok : Word) : Prop :=
  ok ≠ 0#64 ↔ seen = key.take seen.length

theorem KeyPrefix.start (key : Bytes) : KeyPrefix key [] 1#64 := by
  simp [KeyPrefix]

theorem KeyPrefix.step {key seen : Bytes} {ok : Word} (h : KeyPrefix key seen ok)
    (b wanted : Word)
    (want : seen.length < key.length → wanted.toNat = key.getD seen.length 0) :
    KeyPrefix key (seen ++ [b.toNat])
      (if ok ≠ 0#64 then if seen.length < key.length ∧ b = wanted then 1#64 else 0#64 else ok) := by
  unfold KeyPrefix at *
  rw [List.length_append, List.length_singleton]
  by_cases lt : seen.length < key.length
  · have e := want lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt] at e
    change wanted.toNat = key[seen.length] at e
    rw [List.take_succ_eq_append_getElem lt, ← e]
    by_cases prev : ok ≠ 0#64
    · rw [ite_eq_left prev, ← h.mp prev]
      simp [lt, BitVec.toNat_inj]
    · rw [ite_eq_right prev]
      refine ⟨fun x => False.elim (prev x), fun eq => h.mpr ?_⟩
      exact List.append_inj_left eq (by simp; omega)
  · have ne : seen ++ [b.toNat] ≠ key.take (seen.length + 1) := by
      intro eq
      have := congrArg List.length eq
      simp only [List.length_append, List.length_singleton, List.length_take] at this
      omega
    by_cases prev : ok ≠ 0#64 <;> simp [ne, prev, lt]

theorem KeyPrefix.close {key seen : Bytes} {ok : Word} (h : KeyPrefix key seen ok) :
    ok ≠ 0#64 ∧ seen.length = key.length ↔ seen = key := by
  constructor
  · rintro ⟨p, e⟩
    simpa only [e, List.take_length] using h.mp p
  · rintro rfl
    exact ⟨h.mpr List.take_length.symm, rfl⟩

#assert_std_axioms KeyPrefix.start KeyPrefix.step KeyPrefix.close
#print axioms KeyPrefix.step

/-- A field found after skipping only *different* names. This retains the
first occurrence rule of `JObj.get?`, including in objects with repeated names. -/
inductive FirstField (key : Bytes) (v : JVal) : JObj → Prop
  | here (tail : JObj) : FirstField key v (.cons key v tail)
  | skip {k : Bytes} {w : JVal} {tail : JObj} (ne : key ≠ k) (rest : FirstField key v tail) :
      FirstField key v (.cons k w tail)

theorem FirstField.get {key : Bytes} {v : JVal} {obj : JObj} (hit : FirstField key v obj) :
    obj.get? key = some v := by
  induction hit with
  | here => simp [JObj.get?]
  | skip ne _ ih => simp [JObj.get?, ne, ih]

/-- Close the directory's value clause with the existing lexer and parser.
The two lexical outputs are canonical serializations, allowing the provider
to use whitespace or noncanonical escapes in either input. -/
theorem FirstField.strict {key body raw : Bytes} {v : JVal} {obj : JObj}
    (hit : FirstField key v obj) (docOk : obj.NumsOk)
    (bodyLex : jsonLex body = some (ser (.obj obj)))
    (rawLex : jsonLex raw = some (ser v)) :
    strictReading.value body [.key key] raw := by
  have valOk : v.NumsOk := by
    clear bodyLex
    induction hit with
    | here => exact docOk.1
    | skip _ _ ih => exact ih docOk.2
  refine ⟨.obj obj, v, ?_, ?_, ?_⟩
  · simp only [responseView, readJson, bodyLex, Option.bind_some]
    exact parse_ser _ docOk
  · simp only [JVal.at?, hit.get, Option.bind_some]
  · simp only [readJson, rawLex, Option.bind_some]
    exact parse_ser _ valOk

#assert_std_axioms PathAt.unique keyByte_bwp FirstField.strict
#print axioms FirstField.strict

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
