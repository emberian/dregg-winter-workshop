-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Endpoint
import PanZk.Zkvm.DirectoryWebAttestedChild.Inputs

/-! # The exact public request used by the mode 3 entry

The named origins select literal host and path prefixes. Other origins
use their own bytes as the server name. In both cases the handle bytes
are copied from the same cells the identity and handle checks used. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length wd wordByte)
open PanZk.WitnessedCall (Bytes toU8 ofU8 ascii)
open PanZk.WitnessedCall.Quorum (padWith)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem toU8_back (l : List UInt8) : toU8 (ofU8 l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change UInt8.ofNat x.toNat :: toU8 (ofU8 xs) = _
    rw [UInt8.ofNat_toNat, ih]

private theorem toU8_join (a b : Bytes) : toU8 (a ++ b) = toU8 a ++ toU8 b := List.map_append

variable {m : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

def webEndpoint (m : Heap) (v : WebVals) := endpoint (originAt m v) (handleAt m v)

theorem WebEntryFacts.host_path (f : WebEntryFacts sp H Q m pre cfg ret v) :
    regionBytes m v.hostSrc v.hostOff v.hostLen.toNat = toU8 (webEndpoint m v).host ∧
    regionBytes m (w64 cConst) v.p1Off v.p1Len.toNat ++
      regionBytes m (w64 cHandle) 0#64 (v.x 74).toNat ++
      regionBytes m (w64 cConst) (w64 oJson) v.p2Len.toNat = toU8 (webEndpoint m v).path := by
  have hand : regionBytes m (w64 cHandle) 0#64 (v.x 74).toNat = toU8 (handleAt m v) := by
    rw [handleAt, toU8_back, regionBytes_zero (v.x 74).isLt]
  have orig : regionBytes m (w64 cOrigin) 0#64 (v.x 73).toNat = toU8 (originAt m v) := by
    rw [originAt, toU8_back, regionBytes_zero (v.x 73).isLt]
  rw [hand, f.hostSrc, f.hostOff, f.hostLen, f.p1Off, f.p1Len, f.p2Len]
  simp only [webEndpoint, endpoint, BitVec.getLsbD_or, Bool.or_eq_true, f.selectors.1, f.selectors.2]
  by_cases gh : originAt m v = ascii "github.com"
  · simp only [gh, true_or, ite_true, toU8_join]
    refine ⟨f.constant oGhHost 14 _ (by decide +kernel) (by decide +kernel), ?_⟩
    have pre := f.constant oUsers 7 (toU8 (ascii "/users/")) (by decide +kernel) (by decide +kernel)
    change regionBytes m (w64 cConst) (w64 oUsers) 7 ++ toU8 (handleAt m v) ++ [] = _
    rw [List.append_nil, pre]
  · simp only [gh, ite_false, false_or]
    by_cases bs : originAt m v = ascii "bsky.network"
    · simp only [bs, ite_true, toU8_join]
      refine ⟨f.constant oBsHost 19 _ (by decide +kernel) (by decide +kernel), ?_⟩
      have pre := f.constant oBsky 38 (toU8 (ascii "/xrpc/app.bsky.actor.getProfile?actor="))
        (by decide +kernel) (by decide +kernel)
      change regionBytes m (w64 cConst) (w64 oBsky) 38 ++ toU8 (handleAt m v) ++ [] = _
      rw [List.append_nil, pre]
    · simp only [bs, ite_false, toU8_join]
      have pre := f.constant oWell 19 (toU8 (ascii "/.well-known/dregg/"))
        (by decide +kernel) (by decide +kernel)
      have tail := f.constant oJson 5 (toU8 (ascii ".json")) (by decide +kernel) (by decide +kernel)
      exact ⟨orig, by rw [← pre, ← tail]; rfl⟩

private theorem region_length (m : Heap) (p off : Word) (n : Nat) :
    (regionBytes m p off n).length = n := by simp [regionBytes]

theorem WebEntryFacts.lengths (f : WebEntryFacts sp H Q m pre cfg ret v) :
    let ep := webEndpoint m v
    v.hostLen.toNat = ep.host.length ∧ ep.host.length ≤ 253 ∧
    v.reqLen.toNat = (profileGet ep.host ep.path).length ∧
    v.reqLen.toNat < 1024 ∧ v.tplLen.toNat = v.reqLen.toNat + 31 ∧
    v.srvLen.toNat = v.hostLen.toNat + 46 := by
  have a := congrArg List.length f.host_path.1
  have b := congrArg List.length f.host_path.2
  simp only [List.length_append, region_length, toU8, List.length_map] at a b
  have bound : v.hostLen.toNat ≤ 253 := by
    rw [f.hostLen]
    split
    · decide +kernel
    split
    · decide +kernel
    · exact f.lens.2.1
  have l₁ : v.p1Len.toNat ≤ 38 := by rw [f.p1Len]; split <;> first | decide +kernel | split <;> decide +kernel
  have l₂ : v.p2Len.toNat ≤ 5 := by rw [f.p2Len]; split <;> decide +kernel
  have l₃ := f.lens.2.2.2
  have req : v.reqLen.toNat = v.p1Len.toNat + (v.x 74).toNat + v.p2Len.toNat + v.hostLen.toNat + 90 := by
    rw [f.reqLen]
    simp only [BitVec.toNat_add,
      show (w64 (kGet.length + kHttp.length + kTail.length)).toNat = 90 by decide +kernel]
    omega
  refine ⟨a, by rwa [← a], ?_, by omega, ?_, ?_⟩
  · simp only [profileGet, List.length_append, show (ascii "GET ").length = 4 by decide +kernel,
      show (ascii " HTTP/1.1\r\nHost: ").length = 17 by decide +kernel,
      show (ascii "\r\nUser-Agent: SolanaSquared\r\nConnection: close\r\nContent-Length: 0\r\n\r\n").length = 69 by decide +kernel]
    omega
  · rw [f.tplLen, BitVec.toNat_add, show (w64 (kTpl.length + 8)).toNat = 31 by decide +kernel,
      Nat.mod_eq_of_lt (by omega)]
  · rw [f.srvLen, BitVec.toNat_add, show (w64 (kSrv.length + 33)).toNat = 46 by decide +kernel,
      Nat.mod_eq_of_lt (by omega)]

theorem WebEntryFacts.const_zero (f : WebEntryFacts sp H Q m pre cfg ret v)
    (n : Nat) (small : n ≤ 134) :
    regionBytes m (w64 cConst) (w64 oZero) n = List.replicate n 0 := by
  have h := f.constant oZero 134 (List.replicate 134 0) (by decide +kernel) (by decide +kernel)
  have eq := congrArg (List.take n) h
  rw [show 134 = n + (134 - n) by omega, regionBytes_add,
    List.take_append_of_le_length (by rw [region_length]; exact Nat.le_refl _), List.take_of_length_le (by rw [region_length]; exact Nat.le_refl _)] at eq
  simpa using eq

private theorem pad_keccak (f : WebEntryFacts sp H Q m pre cfg ret v)
    {n : Nat} {ps : List PieceV} {msg : List UInt8} (h : preimage m ps = msg)
    (hlo : 136 * n - 136 ≤ msg.length) (hhi : msg.length < 136 * n) :
    preimage m (ps ++ padPiecesV (w64 cConst) msg.length n oPadK) = padWith 1 136 msg := by
  have start := f.constant oPadK 1 [1] (by decide +kernel) (by decide +kernel)
  have single := f.constant (oPadK+1) 1 [129] (by decide +kernel) (by decide +kernel)
  have stop := f.constant (oPadK+2) 1 [128] (by decide +kernel) (by decide +kernel)
  have join (xs : List PieceV) : preimage m (ps ++ xs) = msg ++ preimage m xs := by
    unfold preimage at *
    rw [List.flatMap_append, h]
  rw [join, padPiecesV, padWith]
  dsimp only
  by_cases one : 136 * n - msg.length = 1
  · rw [ite_eq_left one, ite_eq_left (by omega)]
    change msg ++ (regionBytes m (w64 cConst) (w64 (oPadK+1)) 1 ++ []) = msg ++ [129]
    rw [single, List.append_nil]
  · rw [ite_eq_right one, ite_eq_right (by omega)]
    have z : (w64 (136*n - msg.length - 2)).toNat = 136 - 1 - msg.length % 136 - 1 := by
      rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [preimage, List.flatMap_cons, List.flatMap_nil, List.append_nil, z]
    change msg ++ (regionBytes m (w64 cConst) (w64 oPadK) 1 ++
      (regionBytes m (w64 cConst) (w64 oZero) (136-1-msg.length%136-1) ++
      regionBytes m (w64 cConst) (w64 (oPadK+2)) 1)) = _
    rw [start, f.const_zero _ (by omega), stop]
    simp only [List.append_assoc]

private theorem last_digest {p n : Word} (lo : 1 ≤ n.toNat) (hi : n.toNat ≤ 4) :
    p + ((((n - 1#64) <<< 3) + ((n - 1#64) <<< 1)) + (n - 1#64)) =
    p + w64 (11 * (n.toNat-1)) := by
  have e : n = 1#64 ∨ n = 2#64 ∨ n = 3#64 ∨ n = 4#64 := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega
  rcases e with rfl | rfl | rfl | rfl <;> rfl

theorem WebEntryFacts.server (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hp : Book.IsPerm DirectoryEditChild.keccakP12Perm sp) :
    ∃ spki, spki.length = 32 ∧
      PqTlsn.Spec.Wire.serverId (toU8 (webEndpoint m v).host) spki = some (arrBytes m v.srvDig 32) := by
  let host := toU8 (webEndpoint m v).host
  let spki := arrBytes m 46#64 32
  let msg := PqTlsn.Spec.Wire.ascii "pqtlsn/server" ++ [UInt8.ofNat host.length] ++ host ++ spki
  have hostlen : host.length = v.hostLen.toNat := by
    simp only [host, toU8, List.length_map, f.lengths.1]
  have hostlt : host.length < 256 := by
    have h := f.lengths.2.1
    rw [hostlen, f.lengths.1]
    omega
  have mlen : msg.length = v.srvLen.toNat := by
    simp only [msg, spki, List.length_append, List.length_singleton, arrBytes_length, hostlen,
      show (PqTlsn.Spec.Wire.ascii "pqtlsn/server").length = 13 by decide, f.lengths.2.2.2.2.2]
    omega
  have word : wd m 45#64 0 = v.hostLen := by rw [← f.sHost, f.hdr 90 (by decide)]; rfl
  have piece : regionBytes m 45#64 0#64 1 = [UInt8.ofNat host.length] := by
    rw [regionBytes_zero (by decide), hostlen]
    change [wordByte (wd m 45#64 0) 0] = _
    rw [word]
    simp [wordByte]
  obtain ⟨lo, hi, lower, upper⟩ := f.srvBlocks
  obtain ⟨_, run⟩ := f.srvSponge
  have eq := digest_of_pieces hb hp run f.srvPieces msg (by omega) hi
  refine ⟨spki, arrBytes_length .., ?_⟩
  rw [PqTlsn.Spec.Wire.serverId, ite_eq_left hostlt, f.srvDig, last_digest lo hi]
  apply congrArg some
  apply eq
  rw [f.srvPad, ← mlen]
  refine pad_keccak f ?_ (by omega) (by omega)
  have dom := f.constant oSrv 13 (PqTlsn.Spec.Wire.ascii "pqtlsn/server") (by decide +kernel) (by decide +kernel)
  simp only [preimage, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change regionBytes m (w64 cConst) (w64 oSrv) 13 ++ (regionBytes m 45#64 0#64 1 ++
    (regionBytes m v.hostSrc v.hostOff v.hostLen.toNat ++ regionBytes m 46#64 0#64 32)) = _
  rw [dom, piece, f.host_path.1, regionBytes_zero (by decide)]
  simp only [msg, spki, host, List.append_assoc]

private theorem length_encoding (x y : Word) (hx : x.toNat < 1024) (hy : y.toNat = x.toNat % 256) :
    let code := ((x >>> 8) <<< 16) ^^^ (y <<< 24)
    [wordByte code 0, wordByte code 1, wordByte code 2, wordByte code 3] =
      PqTlsn.Spec.Wire.be 4 x.toNat := by
  have add : ∀ a < 4, ∀ b < 256, ((a * 65536) ^^^ (b * 16777216)) =
      a * 65536 + b * 16777216 := by decide +kernel
  have packed : (((x >>> 8) <<< 16) ^^^ (y <<< 24)).toNat =
      (x.toNat / 256) * 65536 + (x.toNat % 256) * 16777216 := by
    have a : ((x >>> 8) <<< 16).toNat = x.toNat / 256 * 65536 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega
    have b : (y <<< 24).toNat = x.toNat % 256 * 16777216 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hy]
      omega
    rw [BitVec.toNat_xor, a, b]
    exact add _ (by omega) _ (by omega)
  dsimp only
  change _ = [UInt8.ofNat (x.toNat / 256 / 256 / 256 % 256), UInt8.ofNat (x.toNat / 256 / 256 % 256),
    UInt8.ofNat (x.toNat / 256 % 256), UInt8.ofNat (x.toNat % 256)]
  rw [show x.toNat / 256 / 256 = 0 by omega]
  have high : (x.toNat / 256 * 65536 + x.toNat % 256 * 16777216) / 16777216 = x.toNat % 256 := by
    rw [Nat.mul_comm (x.toNat % 256), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  simp only [wordByte, packed, Nat.shiftRight_eq_div_pow, List.cons.injEq, ← UInt8.toNat_inj,
    UInt8.toNat_ofNat', and_true, Nat.mod_mod, Nat.zero_div, Nat.reduceMul, Nat.reducePow, high]
  omega

theorem WebEntryFacts.template (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hp : Book.IsPerm DirectoryEditChild.keccakP12Perm sp) :
    let ep := webEndpoint m v
    requestTemplate (profileGet ep.host ep.path) = arrBytes m v.tplDig 32 := by
  let ep := webEndpoint m v
  let req := profileGet ep.host ep.path
  let msg := PqTlsn.Spec.Wire.ascii "pqtlsn/request-template" ++ PqTlsn.Spec.Wire.templateEncode (toU8 req) []
  obtain ⟨_, _, reqEq, small, tplLen, _⟩ := f.lengths
  have length : (toU8 req).length = v.reqLen.toNat := by
    rw [toU8, List.length_map]
    exact reqEq.symm
  have full : msg.length = v.tplLen.toNat := by
    simp only [msg, PqTlsn.Spec.Wire.templateEncode, PqTlsn.Spec.Wire.be, List.length_append,
      List.length_reverse, PqTlsn.Spec.Wire.le_length, List.map_nil, List.flatten_nil, List.length_nil,
      show (PqTlsn.Spec.Wire.ascii "pqtlsn/request-template").length = 23 by decide, length, tplLen]
    omega
  have lenWord : wd m 44#64 1 = v.x 89 := by rw [f.hdr 89 (by decide)]; rfl
  have encoded : regionBytes m 44#64 8#64 4 = PqTlsn.Spec.Wire.be 4 (toU8 req).length := by
    change [wordByte (wd m 44#64 1) 0, wordByte (wd m 44#64 1) 1, wordByte (wd m 44#64 1) 2,
      wordByte (wd m 44#64 1) 3] = _
    rw [lenWord, f.sReq, length]
    exact length_encoding _ _ small f.rLo
  obtain ⟨lo, hi, lower, upper⟩ := f.tplBlocks
  obtain ⟨_, run⟩ := f.tplSponge
  have eq := digest_of_pieces hb hp run f.tplPieces msg (by omega) hi
  rw [f.tplDig, last_digest lo hi]
  apply eq
  rw [f.tplPad, ← full]
  refine pad_keccak f ?_ (by omega) (by omega)
  have tag := f.constant oTpl 23 (PqTlsn.Spec.Wire.ascii "pqtlsn/request-template")
    (by decide +kernel) (by decide +kernel)
  have get := f.constant oGet 4 (toU8 (ascii "GET ")) (by decide +kernel) (by decide +kernel)
  have http := f.constant oHttp 17 (toU8 (ascii " HTTP/1.1\r\nHost: ")) (by decide +kernel) (by decide +kernel)
  have tail := f.constant oTail 69
    (toU8 (ascii "\r\nUser-Agent: SolanaSquared\r\nConnection: close\r\nContent-Length: 0\r\n\r\n"))
    (by decide +kernel) (by decide +kernel)
  have endReq := f.constant oZero 4 (PqTlsn.Spec.Wire.be 4 0) (by decide +kernel) (by decide +kernel)
  have path := f.host_path.2
  rw [List.append_assoc] at path
  simp only [preimage, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change regionBytes m (w64 cConst) (w64 oTpl) 23 ++ (regionBytes m 44#64 8#64 4 ++
    (regionBytes m (w64 cConst) (w64 oGet) 4 ++ (regionBytes m (w64 cConst) v.p1Off v.p1Len.toNat ++
    (regionBytes m (w64 cHandle) 0#64 (v.x 74).toNat ++ (regionBytes m (w64 cConst) (w64 oJson) v.p2Len.toNat ++
    (regionBytes m (w64 cConst) (w64 oHttp) 17 ++ (regionBytes m v.hostSrc v.hostOff v.hostLen.toNat ++
    (regionBytes m (w64 cConst) (w64 oTail) 69 ++ regionBytes m (w64 cConst) (w64 oZero) 4)))))))) = _
  rw [tag, encoded, get, http, f.host_path.1, tail, endReq]
  simp only [msg, PqTlsn.Spec.Wire.templateEncode, req, profileGet, ep, toU8_join, ← path,
    List.map_nil, List.flatten_nil, List.append_nil, List.append_assoc, List.length_nil]

#assert_std_axioms WebEntryFacts.host_path WebEntryFacts.lengths WebEntryFacts.server WebEntryFacts.template
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
