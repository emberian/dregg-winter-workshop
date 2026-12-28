-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Sponge
import PanZk.Zkvm.DirectoryWebAttestedChild.Facts
import PanZk.Zkvm.DirectoryWebAttestedChild.Keccak

/-! # From checked pieces and a region 2 call to a wire digest -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (wd wordByte arrBytes arrBytes_getD w64_add SpongeRuns getD_append_r getD_append_l)
open PanZk.WitnessedCall.Quorum (padWith padWith_length spongeRuns_absorb_pad)
open PanZk.Zkvm.FpPcsLink (shifted)
set_option autoImplicit false

def regionBytes (m : Heap) (p off : Word) (len : Nat) : List UInt8 :=
  (List.range len).map fun i => byteW m p (off + w64 i)

def preimage (m : Heap) (ps : List PieceV) : List UInt8 :=
  ps.flatMap fun p => regionBytes m p.src p.sOff p.len.toNat

theorem regionBytes_zero {m : Heap} {p : Word} {len : Nat} (hl : len < 2^64) :
    regionBytes m p 0#64 len = arrBytes m p len := by
  apply List.map_congr_left
  intro i hi
  have il := Nat.lt_trans (List.mem_range.mp hi) hl
  simp only [BitVec.zero_add, byteW, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt il]

theorem regionBytes_add (m : Heap) (p off : Word) (n k : Nat) :
    regionBytes m p off (n+k) = regionBytes m p off n ++ regionBytes m p (off + w64 n) k := by
  simp only [regionBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [w64_add, BitVec.add_assoc]

theorem PiecesAt.bytes {m : Heap} {p off : Word} {ps : List PieceV}
    (h : PiecesAt m p off ps) : regionBytes m p off (preimage m ps).length = preimage m ps := by
  induction ps generalizing off with
  | nil => rfl
  | cons a as ih =>
    have cons : preimage m (a :: as) = regionBytes m a.src a.sOff a.len.toNat ++ preimage m as := by
      simp only [preimage, List.flatMap_cons]
    have len : (regionBytes m a.src a.sOff a.len.toNat).length = a.len.toNat := by simp [regionBytes]
    rw [cons, List.length_append, len, regionBytes_add, show w64 a.len.toNat = a.len by simp [w64], ih h.2]
    exact congrArg (· ++ preimage m as) (List.map_congr_left fun i hi =>
      (h.1 i (List.mem_range.mp hi)).1)

private theorem from_zero {m : Heap} {p n out r : Word}
    (run : PublicHttps.spongeAtC m p n (spongeCarry out) r) (nz : n ≠ 0#64) :
    SpongeRuns m n.toNat (fun _ => 0#64) p false true out := by
  have move : shifted m 0#64 = m := by funext i; simp [shifted]
  have tail (i : Nat) (hi : 25 ≤ i) : (spongeCarry out).getD i 0#64 =
      [0#64, 0xFFFFFFFFFFFFFFFF#64, out, 0#64].getD (i - 25) 0#64 := by
    rw [spongeCarry, getD_append_r (by simpa using hi), List.length_replicate]
  have base : (spongeCarry out).getD 28 0#64 = 0#64 := tail 28 (by decide)
  have sc := run (by rw [base]; decide)
  rw [base, move] at sc
  have hr := sc nz
  have half : (spongeCarry out).getD 25 0#64 = 0#64 := tail 25 (by decide)
  have has : (spongeCarry out).getD 26 0#64 = 0xFFFFFFFFFFFFFFFF#64 := tail 26 (by decide)
  have dest : (spongeCarry out).getD 27 0#64 = out := tail 27 (by decide)
  rw [half, has, dest, show (0#64).getLsbD 0 = false by decide,
      show (0xFFFFFFFFFFFFFFFF#64).getLsbD 0 = true by decide] at hr
  obtain ⟨st, init, step⟩ := hr
  refine ⟨st, fun i hi => ?_, step⟩
  rw [init i hi]
  change (spongeCarry out).getD i 0#64 = 0#64
  rw [spongeCarry, getD_append_l (by simpa using hi), List.getD_eq_getElem?_getD,
    List.getElem?_replicate_of_lt hi, Option.getD_some]

private theorem sponge_runs {m : Heap} {sp : SpongeRel} {p n out r : Word}
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hp : Book.IsPerm DirectoryEditChild.keccakP12Perm sp)
    (run : ranAt sp 2#64 m p n (spongeCarry out) r) (nz : n ≠ 0#64) :
    SpongeRuns m n.toNat (fun _ => 0#64) p false true out := by
  obtain ⟨fi, fo, hd⟩ := run
  exact from_zero (r := r) (spongeAt_sound hb (DirectoryEditChild.mlDsaIsPerm_of_bookIsPerm hp)
    (r := ⟨2#64, p, n, fi, r, fo, 0#64, spongeCarry out⟩) hd rfl rfl) nz

/-- The bytes supplied by the entry are the bytes absorbed, and the result
is read at the last of the `n` output cells (stride 11). -/
theorem digest_of_pieces {m : Heap} {sp : SpongeRel} {p n out r : Word} {ps : List PieceV}
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hp : Book.IsPerm DirectoryEditChild.keccakP12Perm sp)
    (run : ranAt sp 2#64 m p n (spongeCarry out) r)
    (h : PiecesAt m p 0#64 ps) (msg : List UInt8)
    (hn : msg.length / 136 + 1 = n.toNat) (small : n.toNat ≤ 4)
    (pad : preimage m ps = padWith 1 136 msg) :
    PqTlsn.Spec.Keccak.keccak256Sponge msg =
      arrBytes m (out + w64 (11 * (n.toNat - 1))) 32 := by
  have nz : n ≠ 0#64 := by intro e; rw [e] at hn; simp at hn
  have hpadded := h.bytes
  rw [pad, padWith_length _ _ _ (by decide), hn, regionBytes_zero (by omega)] at hpadded
  rw [← keccak256_eq_keccak256Sponge]
  refine spongeRuns_absorb_pad (n := n.toNat) (by omega) 1 (sponge_runs hb hp run nz) msg hn ?_ 32 (by decide)
  intro i hi
  rw [← hpadded, arrBytes_getD _ _ _ _ hi]

#assert_std_axioms PiecesAt.bytes digest_of_pieces
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
