import PanZk.Passkey.Program
import PanZk.Passkey.Vectors
import PanZk.Passkey.ClientDataDfa

/-! # The glue program on the test vectors

`glueAccepts st a` runs the source semantics of the passkey program (`execAll`, real loads,
stores and calls) on the memory holding `a`, with the calls answered by SHA-256, by ECDSA under
`a`'s own signature, and by the clientDataJSON automaton `cdjDfa` run on the text padded with zeros
to `cdjMaxLen` bytes (what the descriptor of `cdj_dfa.dsig.cbor` reads), and says whether it ends normally
with `result = 0`. On every vector that agrees with `PanZk.Passkey.verifies`: the glue rejects
exactly the vectors the relation rejects. This is evidence for the glue's soundness theorem on
real bytes, not that theorem. -/

namespace PanZk.Passkey.ProgramVectors

open PanZk.Compile PanZk.Zkvm PanZk.Passkey PanZk.Passkey.Vectors
open Dsig.Emit.P256 (ecdsaP256Verify)

/-- The P-256 answer for `a`'s signature. -/
def p256Of (a : Assertion) (cose e : List UInt8) : Bool :=
  match es256Key cose with
  | some q => ecdsaP256Verify q (beNat e) a.sigR a.sigS
  | none => false

/-- The automaton's answer: `cdjDfa` on the text padded with zeros to `cdjMaxLen` symbols. -/
def dfaOk (cdj : List UInt8) : Bool :=
  Dsig.Automata.finDfaAccepts ClientDataDfa.cdjDfa (cdj.map UInt8.toNat ++ List.replicate (ClientDataDfa.cdjMaxLen - cdj.length) 0)

def base : BitVec 64 := BitVec.ofNat 64 4096

def glueAccepts (st : Statement) (a : Assertion) : Bool :=
  let sh := shapeOf st a.clientDataJSON.length
  let L : Layout := { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
  let s : MSt :=
    { vars := inputVars sh st base (List.replicate sh.nResp 0), mem := inputMem sh a, clock := 0, ok := true }
  let fin := execAll (calls sh (p256Of a) dfaOk) L
    sh.program s
  fin.ok && fin.vars.getD Shape.vResult 1 == 0

#guard glueAccepts valid_st valid_a == (failing valid_st valid_a).isEmpty
#guard glueAccepts valid_uv_required_st valid_uv_required_a == (failing valid_uv_required_st valid_uv_required_a).isEmpty
#guard glueAccepts valid_chrome_member_st valid_chrome_member_a == (failing valid_chrome_member_st valid_chrome_member_a).isEmpty
#guard glueAccepts wrong_rp_id_st wrong_rp_id_a == (failing wrong_rp_id_st wrong_rp_id_a).isEmpty
#guard glueAccepts wrong_challenge_st wrong_challenge_a == (failing wrong_challenge_st wrong_challenge_a).isEmpty
#guard glueAccepts wrong_origin_st wrong_origin_a == (failing wrong_origin_st wrong_origin_a).isEmpty
#guard glueAccepts up_clear_st up_clear_a == (failing up_clear_st up_clear_a).isEmpty
#guard glueAccepts uv_missing_st uv_missing_a == (failing uv_missing_st uv_missing_a).isEmpty
#guard glueAccepts bs_without_be_st bs_without_be_a == (failing bs_without_be_st bs_without_be_a).isEmpty
#guard glueAccepts counter_replay_st counter_replay_a == (failing counter_replay_st counter_replay_a).isEmpty
#guard glueAccepts tampered_signature_st tampered_signature_a == (failing tampered_signature_st tampered_signature_a).isEmpty
#guard glueAccepts swapped_key_st swapped_key_a == (failing swapped_key_st swapped_key_a).isEmpty
#guard glueAccepts wrong_blind_st wrong_blind_a == (failing wrong_blind_st wrong_blind_a).isEmpty
#guard glueAccepts duplicate_origin_st duplicate_origin_a == (failing duplicate_origin_st duplicate_origin_a).isEmpty
#guard glueAccepts escaped_origin_key_st escaped_origin_key_a == (failing escaped_origin_key_st escaped_origin_key_a).isEmpty
#guard glueAccepts malformed_json_st malformed_json_a == (failing malformed_json_st malformed_json_a).isEmpty

#guard glueAccepts truncated_after_prefix_st truncated_after_prefix_a == (failing truncated_after_prefix_st truncated_after_prefix_a).isEmpty

#guard glueAccepts duplicate_origin_chrome_length_st duplicate_origin_chrome_length_a == (failing duplicate_origin_chrome_length_st duplicate_origin_chrome_length_a).isEmpty

#guard glueAccepts trailing_zero_chrome_length_st trailing_zero_chrome_length_a == (failing trailing_zero_chrome_length_st trailing_zero_chrome_length_a).isEmpty

#guard glueAccepts ed_without_extensions_st ed_without_extensions_a == (failing ed_without_extensions_st ed_without_extensions_a).isEmpty

-- The automaton alone accepts a JSON text followed by a 0 byte (padded, it is the text): the
-- glue's last-byte check is what rejects it.
#guard dfaOk trailing_zero_chrome_length_a.clientDataJSON
#guard !clientDataOk trailing_zero_chrome_length_a.clientDataJSON trailing_zero_chrome_length_st.challenge
  trailing_zero_chrome_length_st.originCps

end PanZk.Passkey.ProgramVectors
