-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilLocations
import PanZk.Zkvm.AgentFulfilFields
import PanZk.Zkvm.PublicHttpsTreeHash
import PanZk.Zkvm.DirectoryWebAttestedChild.Sponge

/-! # The two single-block hashes in the fulfilment entry

Apply the response tree's one-block rule to the agent's installed sponge.
The digest is read from the linear output buffer which the entry checks
against the signed message.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW)
open PanZk.Zkvm.SolanaSquared.PublicHttps (spongeAtC)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Tree
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.WitnessedCall (toU8 leBytes)
open PanZk.WitnessedCall.RecordBook (bytesOfWords toU8_bytesOfWords)
open PqTlsn.Spec.Keccak (keccak256Sponge)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem fourBytes (ws : List Word) (h : ws.length = 4) :
    (List.range 32).map (fun i => wordByte (ws.getD (i / 8) 0#64) (i % 8)) =
      toU8 (bytesOfWords ws) := by
  rw [toU8_bytesOfWords]
  simp only [wordByte, Nat.shiftRight_eq_div_pow]
  match ws with
  | [_, _, _, _] => rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h

theorem blockBytes_eq (d : Dg) : blockBytes d = bytes d := fourBytes d.words rfl

private theorem fullWords {V : Nat → Word} {ws : List U} {n : Nat} (b : Below ws n) :
    aligned (full ws) n ∧ fits V (full ws) ∧ enc V (full ws) = bytesOfWords (vs V ws) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact ⟨b w hw, by dsimp only <;> decide, by dsimp only <;> decide⟩
  · intro x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    dsimp only
    rw [show 64 / 8 = 8 by decide]
    exact (V w.id).isLt
  · simp only [full, enc, vs, bytesOfWords, List.flatMap_map, show 64 / 8 = 8 by decide]
    rfl

variable {K : BookContracts book} {sp : SpongeRel} {mem : Heap}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {o : U}

private theorem entryHash (hp : IsPerm sp) (hk : K ridSponge = ranAt sp 2#64)
    (ho : o.id < n) {label : String} (ha : ∀ c ∈ label.toList, c.toNat < 256)
    {fields : List (Nat × U)} (al : aligned fields n) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (keccak1 o label fields)
      (fun _ n' _ => n ≤ n' ∧ (fits V fields →
       ∀ msg : List UInt8, msg.length ≤ 127 →
         PqTlsn.Spec.Wire.ascii label ++ toU8 (enc V fields) = msg →
         blockBytes (digestAt mem (V o.id)) = keccak256Sponge msg)) := by
  let A : BookContracts book := fun i =>
    if i = ridSponge then spongeAtC else fun _ _ _ _ _ => True
  constructor
  intro l bg hg agree ok env
  obtain ⟨le, _, out⟩ := (keccakOutput (mem := mem) (sponge := sp) (CallOk := ContractCallOk K mem)
    (V := V) (g := g) (es := es) (label := label) (fields := fields) (delimit := true) ho).hold l bg hg agree ok env
  have lift : ∀ c, ContractCallOk K mem c → ContractCallOk A mem c := by
    intro c call success
    by_cases h : c.region.toNat = ridSponge
    · have a := call success
      rw [h, hk] at a
      obtain ⟨_, _, run⟩ := a
      rw [h]
      have valid := DirectoryWebChild.spongeAt_sound verifier_sources hp run rfl rfl
      exact valid
    · simp only [A, ite_eq_right h]
  obtain ⟨_, _, hash⟩ := (keccak1_bwp (K := A) (m := mem) (sp := sp) (V := V) (g := g)
    (gv := true) (es := es) (delimit := true) rfl ho ha al).hold l bg hg agree ok
      (fun q hq => ⟨(env q hq).1, fun c hc => lift c ((env q hq).2 c hc)⟩)
  refine ⟨le, ?_⟩
  intro fit msg small eq
  rw [blockBytes_eq, ← out]
  exact hash rfl fit msg 0 small (by simp [eq])

theorem secretHash_bwp (hp : IsPerm sp) (hk : K ridSponge = ranAt sp 2#64)
    (ho : o.id < n) {ws : List U} (b : Below ws n) (len : ws.length = 4) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (keccak1 o "pqtlsn/sats" (full ws))
      (fun _ n' _ => n ≤ n' ∧ blockBytes (digestAt mem (V o.id)) =
        PqTlsn.Spec.Wire.satsCommitment (toU8 (bytesOfWords (vs V ws)))) := by
  obtain ⟨al, fit, encEq⟩ := fullWords (V := V) b
  refine (entryHash hp hk ho (label := "pqtlsn/sats") (by decide +kernel) al).weaken ?_
  intro _ _ _ _ ⟨le, hash⟩
  refine ⟨le, hash fit (PqTlsn.Spec.Wire.ascii "pqtlsn/sats" ++ toU8 (bytesOfWords (vs V ws))) ?_ (by rw [encEq])⟩
  rw [List.length_append, toU8, List.length_map, lenWords, vs, List.length_map, len]
  decide +kernel

private theorem asLE (n k : Nat) : toU8 (leBytes n k) = PqTlsn.Spec.Wire.le n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [leBytes, PqTlsn.Spec.Wire.le]; exact congrArg (_ :: ·) (ih _)

theorem responseHash_bwp (hp : IsPerm sp) (hk : K ridSponge = ranAt sp 2#64)
    (ho : o.id < n) {sid : List U} (b : Below sid n) (len : sid.length = 4)
    {cnt : U} (bc : cnt.id < n) (bound : (V cnt.id).toNat ≤ 65535)
    {root : DW} (br : root.Lt n) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es
      (keccak1 o "pqtlsn/resp/v1" (full sid ++ [(32,cnt)] ++ full root.wires))
      (fun _ n' _ => n ≤ n' ∧ blockBytes (digestAt mem (V o.id)) =
        keccak256Sponge (PqTlsn.Spec.Records.responseDomain ++ toU8 (bytesOfWords (vs V sid)) ++
          PqTlsn.Spec.Wire.le 4 (V cnt.id).toNat ++ bytes (root.v V))) := by
  obtain ⟨a, f, e⟩ := fullWords (V := V) b
  obtain ⟨ar, fr, er⟩ := fullWords (V := V) (ws := root.wires) (n := n)
    (.cons br.a (.cons br.b (.cons br.c (.cons br.d .nil))))
  refine (entryHash hp hk ho (label := "pqtlsn/resp/v1") (by decide +kernel) ?_).weaken ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact a x hx
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨bc, by dsimp only <;> decide, by dsimp only <;> decide⟩
    · exact ar x hx
  intro _ _ _ _ ⟨le, hash⟩
  refine ⟨le, hash ?_ _ ?_ ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact f x hx
      · obtain rfl := List.mem_singleton.mp hx
        dsimp only
        exact Nat.lt_of_le_of_lt bound (by decide +kernel)
    · exact fr x hx
  · have nl : (PqTlsn.Spec.Wire.le 4 (V cnt.id).toNat).length = 4 := rfl
    have rl : (bytes (root.v V)).length = 32 := rfl
    rw [List.length_append, List.length_append, List.length_append, nl, rl,
      toU8, List.length_map, lenWords, vs, List.length_map, len]
    decide +kernel
  · rw [encU8, encU8, e, er]
    have one : toU8 (enc V [(32,cnt)]) = PqTlsn.Spec.Wire.le 4 (V cnt.id).toNat := by
      simpa only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil] using asLE 4 (V cnt.id).toNat
    rw [one, ← List.append_assoc, ← List.append_assoc]
    rfl

#assert_std_axioms secretHash_bwp responseHash_bwp
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
