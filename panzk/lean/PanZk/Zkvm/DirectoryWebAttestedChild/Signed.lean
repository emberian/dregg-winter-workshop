-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Fields
import PanZk.Zkvm.DirectoryWebAttestedChild.Parsed
import PanZk.Zkvm.DirectoryWebAttestedChild.Keccak

/-! # The policy and the signed fields of the relayed quorum message

All slices refer to the single arena of the successful quorum call.
The time and TLS group come from the directory's byte comparisons. The
quorum contract fixes the seat digest and the signer indices.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length wd wd_shift w64_add)
open PanZk.WitnessedCall.Quorum (quorumContracts)
open PqTlsn.Spec.Wire (parse Core)
set_option autoImplicit false
set_option maxRecDepth 4096

private theorem field2 {m : Heap} {b src off : Word} (pos : Nat)
    (fit : 21 + pos + 2 ≤ 408)
    (h : webBytesC m 2#64 0#64 [b + 128#64, w64 (21+pos), src, off] 0#64) :
    PqTlsn.Spec.Wire.slice (arenaStatement (shifted m b)) pos 2 =
      [byteW m src off, byteW m src (off + 1#64)] := by
  have he : arenaStatement (shifted m b) = (arrBytes m (b + 128#64) 408).drop 21 := by
    simp only [arenaStatement, arrBytes, wd, shifted, BitVec.add_assoc]
  rw [he, PqTlsn.Spec.Wire.slice, List.drop_drop]
  apply List.ext_getElem (by simp [arrBytes_length]; omega)
  intro i _ hi
  have bound : i < 2 := hi
  have e := (h i bound).1
  simp only [List.getD_cons_zero, List.getD_cons_succ, ← w64_add] at e
  have nat : (w64 (21+pos+i)).toNat = 21+pos+i := by
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [List.getElem_take, List.getElem_drop, arrBytes, List.getElem_map, List.getElem_range]
  rw [show PanZk.Zkvm.MlDsaBook.wordByte (wd m (b + 128#64) ((21+pos+i)/8)) ((21+pos+i)%8)
    = byteW m (b + 128#64) (w64 (21+pos+i)) by unfold byteW; rw [nat], e]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [off_zero]; rfl
  · rfl

variable {sp : SpongeRel} {H : Comp} {Q : Asked} {m : Heap} {pre cfg : Dg} {ret : Word} {v : WebVals}

private theorem tls_fields (f : WebEntryFacts sp H Q m pre cfg ret v) :
    let c := Core.parse (arenaStatement (shifted m (v.x 68)))
    c.group = 0x11EC ∧ c.suite = 0x1303 := by
  have group := field2 (m := m) (b := v.x 68) (src := w64 cConst) (off := w64 oGroup)
    90 (by decide) f.stmA.2.1
  have suite := field2 (m := m) (b := v.x 68) (src := w64 cConst) (off := w64 oSuite)
    92 (by decide) f.stmA.2.2.1
  dsimp only [Core.parse]
  rw [group, suite]
  unfold byteW
  rw [← BitVec.zero_add (w64 cConst)]
  simp only [wd_shift]
  rw [f.consts _ (by decide +kernel), f.consts _ (by decide +kernel),
    f.consts _ (by decide +kernel), f.consts _ (by decide +kernel)]
  decide +kernel

/-- Translate the actual shared verifier contract, including the same
message's digest and the time checked in the directory entry. -/
theorem WebEntryFacts.signed_fields (f : WebEntryFacts sp H Q m pre cfg ret v)
    {r : Word} (hq : quorumContracts H Q 0 (shifted m (v.x 68)) (v.x 49) (v.x 48) [] r) :
    let arena := shifted m (v.x 68)
    let stmt := arenaStatement arena
    let pol := arenaPolicy arena (v.x 49) (v.x 48) (v.x 50) (v.x 51)
    pol.Ok ∧ stmt.length = 387 ∧ Signed87 pol stmt ∧
    ∃ sh, parse stmt = some (.shared sh) ∧ StatementUnder pol sh ∧
      sh.core = Core.parse stmt ∧ sh.release = .relayed (PqTlsn.Spec.Wire.slice stmt 355 32) := by
  obtain ⟨ok, len, sig, _, keys⟩ := policy_of_quorum f.tTwo (Nat.le_trans f.time.1 f.time.2) hq
  obtain ⟨group, suite⟩ := tls_fields f
  rw [keccak256_eq_keccak256Sponge] at keys
  refine ⟨ok, len, sig, _, parse_of_quorum hq, ?_, rfl, rfl⟩
  refine ⟨⟨_, rfl⟩, rfl, group, suite, ?_, rfl, keys.symm, ?_⟩
  · simp [arenaPolicy]
  · change (v.x 50).toNat ≤ (Core.parse (arenaStatement (shifted m (v.x 68)))).timeUnix ∧
      (Core.parse (arenaStatement (shifted m (v.x 68)))).timeUnix ≤ (v.x 51).toNat
    rw [f.fields.1]
    exact f.time

#assert_std_axioms WebEntryFacts.signed_fields
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
