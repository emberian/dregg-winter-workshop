-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAtPathSound

/-! # A first-field receipt for any word quota

The prefix, exact scanner position, parser results and output queries
all refer to one region 28 run. Truncating the emitted words leaves
the consumed text and its strict lookup unchanged.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp Dg recAt w64)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes JObj JVal readJson parse_ser)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {big : SemBook} {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {r : SRec}
  {cell : Nat} {base p room len : Word} {acc : Dg} {key : Bytes}

/-- A successful call from either caller's initial state. The selection
bit is false along the entire preceding execution, including steps
which replay a byte. The first selected byte is at the reported offset. -/
theorem jsonExtractProg_first (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (args : r.carry = initialCarry base p 1#64 (if room = 0#64 then 0#64 else 1#64) room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (small : r.arg1.toNat < 2^32)
    (seg : SegAt mem p (.key key))
    (init : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    let body := streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat)
    ∃ (before raw after : Bytes) (x : SRec) (obj : JObj) (v : JVal),
      body = before ++ raw ++ after ∧ raw ≠ [] ∧
      ReadPath big mem sp (fun y => selects mem y = false) r x before ∧
      x.arg0.toNat = r.arg0.toNat + before.length ∧ selects mem x = true ∧
      Captured H Q len room (recAt mem (w64 cell)) raw ∧
      readJson body = some (.obj obj) ∧ obj.get? key = some v ∧ readJson raw = some v := by
  obtain ⟨raw, l, t, eq, ne, start, cap⟩ := traced_of_run hb hs hd hr ok args bound rfl init
  have split : remaining mem r = l ++ (raw ++ t) := by
    have ptr : cur r 0 = base := by unfold cur; rw [args]; rfl
    rw [remaining, ptr, eq, List.append_assoc]
  obtain ⟨x, _, pre, _, _, yes, _⟩ := start.firstRead hb hs bound split
  obtain ⟨obj, v, hit, valid, whole, piece⟩ :=
    strictSelected hb hs (r := r) args bound small seg eq cap.1 start
  rw [← eq] at whole
  have body : readJson (streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat)) =
      some (.obj obj) := by
    simp only [readJson, whole, Option.bind_some]
    exact parse_ser _ valid
  obtain ⟨doc, value, parsed, first, read⟩ := hit.strict valid whole piece
  have same : doc = .obj obj := Option.some.inj (parsed.symm.trans body)
  subst doc
  refine ⟨l, raw, t, x, obj, v, eq, ne, pre, (pre.bytes hb bound).2.1, yes, cap,
    body, hit.get, ?_⟩
  simpa only [JVal.at?, hit.get, Option.bind_some] using read.trans first.symm

/-- A missing field is a refusal even when the word quota is zero. -/
theorem jsonExtractProg_missing (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64)
    (args : r.carry = initialCarry base p 1#64 (if room = 0#64 then 0#64 else 1#64) room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (small : r.arg1.toNat < 2^32)
    (seg : SegAt mem p (.key key))
    (init : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩)
    (missing : (readJson (streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat))).bind
      (fun doc => doc.at? [.key key]) = none) : r.status ≠ 0#64 := by
  intro ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, doc, first, _⟩ :=
    jsonExtractProg_first hb hs hd hr ok args bound small seg init
  simp only [doc, Option.bind_some, JVal.at?, first] at missing
  contradiction

#assert_std_axioms jsonExtractProg_first jsonExtractProg_missing
#print axioms jsonExtractProg_first
#print axioms jsonExtractProg_missing

-- Reader controls for {"x":1,"x":2}, {} 2, [1,] and {}.
example : (readJson [123,34,120,34,58,49,44,34,120,34,58,50,125]).bind
    (fun doc => doc.at? [.key [120]]) = some (.num [49]) := by
  let doc := JVal.obj (.cons [120] (.num [49]) (.cons [120] (.num [50]) .nil))
  have valid : doc.NumsOk := ⟨rfl, rfl, trivial⟩
  change (readJson (PanZk.WitnessedCall.ser doc)).bind _ = _
  rw [PanZk.WitnessedCall.readJson_ser doc valid]
  rfl

example : readJson [123,125,32,50] = none := by rfl
example : readJson [91,49,44,93] = none := by rfl
example : (readJson [123,125]).bind (fun doc => doc.at? [.key [120]]) = none := by rfl

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
