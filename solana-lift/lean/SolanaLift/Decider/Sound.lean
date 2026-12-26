-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.Program
import SolanaLift.Asm.Back
import SolanaLift.Asm.Machine
import SolanaLift.LastProof.Machine
import SolanaLift.LastProof.PathMerge
import Dsig.ConcreteSecurity.BinPcsAffine
import Dsig.Prelude.CollisionIn
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# SSQBDEC1 algebra and machine contracts

The machine lemmas cover assembly, back-translation and the named subroutines.
The account theorems start from the specification predicate, which includes
payload acceptance. The query estimate is for independent samples at a given
agreement bound. It is separate from the codeword identities below.
-/

namespace SolanaLift.Decider

set_option autoImplicit false

open Dsig (CollisionIn)
open Trjitt Trjitt.Sbpf SolanaLift.Asm Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Piop.MosaicGbf2Acc
open Dsig.ConcreteSecurity.BinPcsAffine

/-! ## Section 1: sBPF v3 Code Verification, Assembly & Machine Back-Translation -/

/-- Every function of `SolanaLift.Decider.functions` (`17` functions) has valid registers, short
jumps, and described instructions (`Code.ok && Code.short && Code.described`). -/
theorem decider_functions_checked :
    functions.all SolanaLift.LastProof.codeChecked = true := by
  decide +kernel

/-- The entry function of `SolanaLift.Decider.functions` has no early `.ret` / `.guard`. -/
theorem decider_entry_straight :
    (Code.seq mainCode (.ops [movi r0 0])).straight = true := by
  decide +kernel

theorem decider_functions_ok : functions.all Code.ok = true :=
  List.all_eq_true.mpr fun c hc => by
    have h := List.all_eq_true.mp decider_functions_checked c hc
    simp only [SolanaLift.LastProof.codeChecked, Bool.and_eq_true] at h
    exact h.1.1

theorem decider_functions_short : functions.all Code.short = true :=
  List.all_eq_true.mpr fun c hc => by
    have h := List.all_eq_true.mp decider_functions_checked c hc
    simp only [SolanaLift.LastProof.codeChecked, Bool.and_eq_true] at h
    exact h.1.2

theorem decider_functions_described : functions.all Code.described = true :=
  List.all_eq_true.mpr fun c hc => by
    have h := List.all_eq_true.mp decider_functions_checked c hc
    simp only [SolanaLift.LastProof.codeChecked, Bool.and_eq_true] at h
    exact h.2

/-- **Assembly Soundness (`decider_build_is`)**: whenever `SolanaLift.Decider.build = .ok out`,
trjitt's loader and verifier checked `out.prog` as `SolanaLift.Decider.functions` with
`Tower.tables` in `rodata`, establishing `Tower.TablesOk` on any `Flat` guest memory. -/
theorem decider_build_is {out : Assembled} (h : build = .ok out) :
    Is out.prog functions ∧ out.image.rodata.data = Tower.tables.data ∧
    ∀ g : GuestMem, Flat g → g.rodata.data = Tower.tables → Tower.TablesOk (memOf g).byte := by
  unfold build at h
  split at h
  · rename_i hc
    obtain ⟨hi, hr⟩ := assemble_is h decider_functions_ok decider_functions_short
    exact ⟨hi, hr, fun g F e => Tower.tablesOk_of_check hc F e⟩
  · cases h

/-- **Machine Back-Translation (`decider_accepts_exec`)**: any successful execution of the assembled
`decider.so` ELF under `Refine.asmHandler` from `pc = 0, frames = #[]` induces an `Exec` of
`mainCode` consuming within `vm.cu` compute units and ending with `memOf v.mem = t.mem`. -/
theorem decider_accepts_exec {out : Assembled} (hb : build = .ok out)
    {s : St} {vm v : VmState} (R : VRel vm s) (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    {k : Nat} (h : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v) :
    ∃ d n t, Exec functions d mainCode s n t ∧
      ((n + 1 : Nat) : Int) ≤ vm.cu.toInt ∧ VRel v (t.set r0 0) ∧ memOf v.mem = t.mem := by
  obtain ⟨P, -, -⟩ := decider_build_is hb
  have hf : functions[0]? = some (.seq mainCode (.ops [movi r0 0])) := rfl
  obtain ⟨d, n', t', X, hcu, Rv, -⟩ :=
    Is.accepts_exec P decider_functions_described hf decider_entry_straight R hpc hfr h
  obtain ⟨t, n1, n2, X1, X2, rfl⟩ := SolanaLift.LastProof.exec_seq X
  obtain ⟨-, ht'⟩ := SolanaLift.LastProof.exec_ops X2 (fun _ e => by cases e)
  have hrun : run [movi r0 0] t = t.set r0 0 := rfl
  rw [hrun] at ht'
  subst ht'
  refine ⟨d, n1, t, X1, by omega, Rv, Rv.mem⟩

/-! ## Section 2: Helper & Field Kernel Contracts on `SolanaLift.Decider.functions` -/

def val3At (b : UInt64 → UInt8) (a : UInt64) : K192 :=
  val3 (get64 b a) (get64 b (a + 8)) (get64 b (a + 16))

theorem val3At_eq_iff (b : UInt64 → UInt8) (a1 a2 : UInt64) :
    val3At b a1 = val3At b a2 ↔
      get64 b a1 = get64 b a2 ∧ get64 b (a1 + 8) = get64 b (a2 + 8) ∧ get64 b (a1 + 16) = get64 b (a2 + 16) := by
  constructor
  · intro h; exact val3_inj h
  · rintro ⟨h0, h1, h2⟩; unfold val3At; rw [h0, h1, h2]

def Far8 (a a' : UInt64) : Prop :=
  ∀ i : UInt64, i < 8 → ¬ (a' + i - a < 8)

theorem decider_require_inv {fs : List Code} {D n : Nat} {c : Cond} {s t : St}
    (h : Exec fs D (require c) s n t) (hrej : ¬ s.mem.reads st8_zero_check 8) :
    c.holds s = true ∧ t = s :=
  SolanaLift.LastProof.require_inv h hrej

private theorem holds_eq_reg (s : St) (a b : Reg) :
    Cond.holds ⟨.eq, a, .reg b⟩ s = true ↔ s.reg a = s.reg b := by
  simp [Cond.holds, Src.val, evalJcc64]

theorem eq3F_inv {fs : List Code} {D n : Nat} {s t : St}
    (h : Exec fs D eq3F s n t) (hrej : ¬ s.mem.reads st8_zero_check 8) :
    get64 s.mem.byte (s.reg r1) = get64 s.mem.byte (s.reg r2) ∧
    get64 s.mem.byte (s.reg r1 + 8) = get64 s.mem.byte (s.reg r2 + 8) ∧
    get64 s.mem.byte (s.reg r1 + 16) = get64 s.mem.byte (s.reg r2 + 16) ∧
    val3At s.mem.byte (s.reg r1) = val3At s.mem.byte (s.reg r2) ∧
    t.mem = s.mem := by
  unfold eq3F at h
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, Code.all] at h
  obtain ⟨u1, _, _, h0, hrest1, -⟩ := SolanaLift.LastProof.exec_seq h
  obtain ⟨u2, _, _, h1, h2, -⟩ := SolanaLift.LastProof.exec_seq hrest1
  obtain ⟨v0, _, _, h0ld, h0req, -⟩ := SolanaLift.LastProof.exec_seq h0
  obtain ⟨-, hv0⟩ := SolanaLift.LastProof.exec_ops h0ld (fun _ e => by cases e)
  have hrej0 : ¬ v0.mem.reads st8_zero_check 8 := by rw [hv0]; exact hrej
  obtain ⟨hc0, hu1⟩ := decider_require_inv h0req hrej0
  rw [hu1, hv0] at h1
  rw [holds_eq_reg, hv0] at hc0
  have w0 : get64 s.mem.byte (s.reg r1) = get64 s.mem.byte (s.reg r2) := by
    have lhs : (run [ld64 r0 r1 (i16 0), ld64 r4 r2 (i16 0)] s).reg r0 = get64 s.mem.byte (s.reg r1) := by asm [i16]
    have rhs : (run [ld64 r0 r1 (i16 0), ld64 r4 r2 (i16 0)] s).reg r4 = get64 s.mem.byte (s.reg r2) := by asm [i16]
    rwa [lhs, rhs] at hc0
  let s1 := run [ld64 r0 r1 (i16 (8 * 0)), ld64 r4 r2 (i16 (8 * 0))] s
  obtain ⟨v1, _, _, h1ld, h1req, -⟩ := SolanaLift.LastProof.exec_seq h1
  obtain ⟨-, hv1⟩ := SolanaLift.LastProof.exec_ops h1ld (fun _ e => by cases e)
  have hrej1 : ¬ v1.mem.reads st8_zero_check 8 := by rw [hv1]; exact hrej
  obtain ⟨hc1, hu2⟩ := decider_require_inv h1req hrej1
  rw [hu2, hv1] at h2
  rw [holds_eq_reg, hv1] at hc1
  have w1 : get64 s.mem.byte (s.reg r1 + 8) = get64 s.mem.byte (s.reg r2 + 8) := by
    have lhs : (run [ld64 r0 r1 (i16 (8 * 1)), ld64 r4 r2 (i16 (8 * 1))] s1).reg r0 = get64 s.mem.byte (s.reg r1 + 8) := by
      simp only [s1]; asm [i16]
    have rhs : (run [ld64 r0 r1 (i16 (8 * 1)), ld64 r4 r2 (i16 (8 * 1))] s1).reg r4 = get64 s.mem.byte (s.reg r2 + 8) := by
      simp only [s1]; asm [i16]
    rwa [lhs, rhs] at hc1
  let s2 := run [ld64 r0 r1 (i16 (8 * 1)), ld64 r4 r2 (i16 (8 * 1))] s1
  obtain ⟨v2, _, _, h2ld, h2req, -⟩ := SolanaLift.LastProof.exec_seq h2
  obtain ⟨-, hv2⟩ := SolanaLift.LastProof.exec_ops h2ld (fun _ e => by cases e)
  have hrej2 : ¬ v2.mem.reads st8_zero_check 8 := by rw [hv2]; exact hrej
  obtain ⟨hc2, ht⟩ := decider_require_inv h2req hrej2
  rw [holds_eq_reg, hv2] at hc2
  have w2 : get64 s.mem.byte (s.reg r1 + 16) = get64 s.mem.byte (s.reg r2 + 16) := by
    have lhs : (run [ld64 r0 r1 (i16 (8 * 2)), ld64 r4 r2 (i16 (8 * 2))] s2).reg r0 = get64 s.mem.byte (s.reg r1 + 16) := by
      simp only [s2, s1]; asm [i16]
    have rhs : (run [ld64 r0 r1 (i16 (8 * 2)), ld64 r4 r2 (i16 (8 * 2))] s2).reg r4 = get64 s.mem.byte (s.reg r2 + 16) := by
      simp only [s2, s1]; asm [i16]
    rwa [lhs, rhs] at hc2
  have hmem : t.mem = s.mem := by rw [ht, hv2]; asm [i16]
  exact ⟨w0, w1, w2, (val3At_eq_iff s.mem.byte (s.reg r1) (s.reg r2)).mpr ⟨w0, w1, w2⟩, hmem⟩

private theorem far8_add8 (a : UInt64) : Far8 (a + 8) a :=
  SolanaLift.LastProof.far8 (a + 8) a (by
    have : (a - (a + 8)).toNat = 18446744073709551608 := by
      rw [show a - (a + 8) = (0 : UInt64) - 8 by grind]; decide
    rw [this]; decide)

private theorem far8_add16_0 (a : UInt64) : Far8 (a + 16) a :=
  SolanaLift.LastProof.far8 (a + 16) a (by
    have : (a - (a + 16)).toNat = 18446744073709551600 := by
      rw [show a - (a + 16) = (0 : UInt64) - 16 by grind]; decide
    rw [this]; decide)

private theorem far8_add16_8 (a : UInt64) : Far8 (a + 16) (a + 8) :=
  SolanaLift.LastProof.far8 (a + 16) (a + 8) (by
    have : ((a + 8) - (a + 16)).toNat = 18446744073709551608 := by
      rw [show (a + 8) - (a + 16) = (0 : UInt64) - 8 by grind]; decide
    rw [this]; decide)

def XorApart (src dst : UInt64) : Prop :=
  Far8 dst (src + 8) ∧ Far8 dst (src + 16) ∧ Far8 (dst + 8) (src + 16)

theorem xorApart_self (a : UInt64) : XorApart a a := by
  refine ⟨?_, ?_, ?_⟩
  · exact SolanaLift.LastProof.far8 a (a + 8) (by rw [show (a + 8) - a = 8 by grind]; decide)
  · exact SolanaLift.LastProof.far8 a (a + 16) (by rw [show (a + 16) - a = 16 by grind]; decide)
  · exact SolanaLift.LastProof.far8 (a + 8) (a + 16) (by rw [show (a + 16) - (a + 8) = 8 by grind]; decide)

theorem xor3F_spec {fs : List Code} {D n : Nat} {s t : St}
    (h : Exec fs D xor3F s n t)
    (h1 : XorApart (s.reg r1) (s.reg r3)) (h2 : XorApart (s.reg r2) (s.reg r3)) :
    val3At t.mem.byte (s.reg r3) =
      CommRingOps.add (val3At s.mem.byte (s.reg r1)) (val3At s.mem.byte (s.reg r2)) := by
  obtain ⟨-, ht⟩ := SolanaLift.LastProof.exec_ops h (fun _ e => by cases e)
  let b0 := put64 s.mem.byte (s.reg r3) (get64 s.mem.byte (s.reg r1) ^^^ get64 s.mem.byte (s.reg r2))
  let b1 := put64 b0 (s.reg r3 + 8) (get64 b0 (s.reg r1 + 8) ^^^ get64 b0 (s.reg r2 + 8))
  have hmem : t.mem.byte =
      put64 b1 (s.reg r3 + 16) (get64 b1 (s.reg r1 + 16) ^^^ get64 b1 (s.reg r2 + 16)) := by
    rw [ht]
    simp only [b1, b0, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    asm [i16]
  have hb0_1 : get64 b0 (s.reg r1 + 8) = get64 s.mem.byte (s.reg r1 + 8) := get64_put64_far h1.1
  have hb0_2 : get64 b0 (s.reg r2 + 8) = get64 s.mem.byte (s.reg r2 + 8) := get64_put64_far h2.1
  have hb1_1 : get64 b1 (s.reg r1 + 16) = get64 s.mem.byte (s.reg r1 + 16) :=
    (get64_put64_far h1.2.2).trans (get64_put64_far h1.2.1)
  have hb1_2 : get64 b1 (s.reg r2 + 16) = get64 s.mem.byte (s.reg r2 + 16) :=
    (get64_put64_far h2.2.2).trans (get64_put64_far h2.2.1)
  unfold val3At
  rw [hmem,
      get64_put64_far (far8_add16_0 (s.reg r3)),
      get64_put64_far (far8_add16_8 (s.reg r3)),
      get64_put64_far (far8_add8 (s.reg r3)),
      get64_put64, get64_put64, get64_put64,
      hb0_1, hb0_2, hb1_1, hb1_2]
  unfold val3
  simp only [phi_xor]
  apply K.ext
  rfl

theorem copy3F_spec {fs : List Code} {D n : Nat} {s t : St}
    (h : Exec fs D copy3F s n t) (hApart : XorApart (s.reg r2) (s.reg r1)) :
    val3At t.mem.byte (s.reg r1) = val3At s.mem.byte (s.reg r2) := by
  obtain ⟨-, ht⟩ := SolanaLift.LastProof.exec_ops h (fun _ e => by cases e)
  let b0 := put64 s.mem.byte (s.reg r1) (get64 s.mem.byte (s.reg r2))
  let b1 := put64 b0 (s.reg r1 + 8) (get64 b0 (s.reg r2 + 8))
  have hmem : t.mem.byte = put64 b1 (s.reg r1 + 16) (get64 b1 (s.reg r2 + 16)) := by
    rw [ht]
    simp only [b1, b0, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    asm [i16]
  have hb0 : get64 b0 (s.reg r2 + 8) = get64 s.mem.byte (s.reg r2 + 8) := get64_put64_far hApart.1
  have hb1 : get64 b1 (s.reg r2 + 16) = get64 s.mem.byte (s.reg r2 + 16) :=
    (get64_put64_far hApart.2.2).trans (get64_put64_far hApart.2.1)
  unfold val3At
  rw [hmem,
      get64_put64_far (far8_add16_0 (s.reg r1)),
      get64_put64_far (far8_add16_8 (s.reg r1)),
      get64_put64_far (far8_add8 (s.reg r1)),
      get64_put64, get64_put64, get64_put64,
      hb0, hb1]

theorem decider_prod_exec (d : Nat) (s : St) (P : Tower.ProdPre s) :
    ∃ n t, Exec functions (d + 1) (Tower.prod fCook fMul) s n t ∧ n ≤ 787 ∧
      val3At t.mem.byte (s.reg r3) =
        CommRingOps.mul (val3At s.mem.byte (s.reg r1)) (val3At s.mem.byte (s.reg r2)) ∧
      t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧
      (∀ x, ¬ (x - (s.reg fp - 160) < 160) → ¬ (x - (s.reg fp + 4040) < 56) → ¬ (x - s.reg r3 < 24) →
        t.mem.byte x = s.mem.byte x) ∧
      t.reg fp = s.reg fp :=
  Tower.prod_exec functions d fCook fMul rfl rfl s P

theorem decider_takeF_spec {D n : Nat} {s t : St}
    (h : Exec functions D takeF s n t)
    (hA : ∀ j, j < (s.reg 2).toNat → ¬ (s.reg 1 + UInt64.ofNat j - 0x300000040 < 32)) :
    SolanaLift.LastProof.digestAt t.mem.byte =
      Dsig.Sha256.sha256 (SolanaLift.LastProof.digestAt s.mem.byte ++ bytesAt s.mem.byte (s.reg 1) (s.reg 2).toNat) ∧
    (∀ x, ¬ (x - 0x300000000 < 32) → ¬ (x - 0x300000040 < 32) → t.mem.byte x = s.mem.byte x) := by
  have hSpec := SolanaLift.LastProof.takeF_spec (fs := functions) h hA
  exact ⟨hSpec.1, hSpec.2.1⟩

theorem decider_stepF_spec {D n : Nat} {s t : St}
    (h : Exec functions D stepF s n t) :
    SolanaLift.LastProof.digestAt t.mem.byte =
      Dsig.Sha256.sha256 (SolanaLift.LastProof.digestAt s.mem.byte) ∧
    (∀ x, ¬ (x - 0x300000000 < 32) → ¬ (x - 0x300000040 < 32) → t.mem.byte x = s.mem.byte x) := by
  have hSpec := SolanaLift.LastProof.nextF_spec (fs := functions) h
  exact ⟨hSpec.1, hSpec.2.1⟩

private theorem range'_shift : ∀ (n start : Nat),
    List.range' (start + 1) n = (List.range' start n).map (· + 1)
  | 0, _ => rfl
  | m + 1, start => by
    simp only [List.range'_succ, List.map_cons, range'_shift m (start + 1)]

theorem climb_eq_merkleClimbSha256 (payload : List UInt8) (M : UInt64 → UInt8) :
    ∀ (depth idx baseAddr relOff : Nat) (cur : List UInt8),
      (∀ k, k < depth →
        bytesAt M (UInt64.ofNat (baseAddr + 32 * k)) 32 = (payload.drop (relOff + 32 * k)).take 32) →
      Dsig.LastProof.Multiproof.climb SolanaLift.LastProof.node2 idx cur
        (SolanaLift.LastProof.chunks M baseAddr depth) =
      merkleClimbSha256 payload depth idx relOff cur
  | 0, _, _, _, cur, _ => rfl
  | rem + 1, idx, baseAddr, relOff, cur, hSib => by
    have hHead : SolanaLift.LastProof.chunks M baseAddr (rem + 1) =
        bytesAt M (UInt64.ofNat baseAddr) 32 :: SolanaLift.LastProof.chunks M (baseAddr + 32) rem := by
      unfold SolanaLift.LastProof.chunks
      rw [List.range_eq_range', List.range'_succ]
      simp only [List.map_cons, Nat.mul_zero, Nat.add_zero]
      congr 1
      rw [range'_shift rem 0, List.range_eq_range', List.map_map]
      apply List.map_congr_left
      intro j _
      dsimp
      rw [show baseAddr + 32 * (j + 1) = baseAddr + 32 + 32 * j by omega]
    rw [hHead]
    simp only [Dsig.LastProof.Multiproof.climb, merkleClimbSha256,
      Dsig.LastProof.Multiproof.up, SolanaLift.LastProof.node2, SolanaLift.LastProof.sha]
    have h0 := hSib 0 (Nat.zero_lt_succ rem)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0]
    have hNext : (if idx % 2 = 0 then Dsig.Sha256.sha256 (cur ++ (payload.drop relOff).take 32)
        else Dsig.Sha256.sha256 ((payload.drop relOff).take 32 ++ cur)) =
        (if idx % 2 == 0 then Dsig.Sha256.sha256 (cur ++ (payload.drop relOff).take 32)
        else Dsig.Sha256.sha256 ((payload.drop relOff).take 32 ++ cur)) := by
      by_cases he : idx % 2 = 0 <;> simp [he]
    rw [hNext]
    exact climb_eq_merkleClimbSha256 payload M rem (idx / 2) (baseAddr + 32) (relOff + 32) _ fun k hk => by
      have hk1 := hSib (k + 1) (Nat.succ_lt_succ hk)
      rwa [show baseAddr + 32 * (k + 1) = baseAddr + 32 + 32 * k by omega,
           show relOff + 32 * (k + 1) = relOff + 32 + 32 * k by omega] at hk1

theorem decider_pathF_spec {D n : Nat} {s t : St}
    (h : Exec functions D pathF s n t)
    (payload : List UInt8) {depth idx sibAddr relOff nodeAddr : Nat}
    (hDepthBound : depth < 2 ^ 64)
    (h1 : s.reg 1 = UInt64.ofNat idx) (h2 : s.reg 2 = UInt64.ofNat sibAddr)
    (h3 : s.reg 3 = UInt64.ofNat depth) (h4 : s.reg 4 = UInt64.ofNat nodeAddr)
    (hIdx : idx < 2 ^ 64)
    (hSibBound : sibAddr + 32 * depth ≤ 2 ^ 64) (hNodeBound : nodeAddr + 32 ≤ 2 ^ 64)
    (dNodeSib : nodeAddr + 32 ≤ sibAddr ∨ sibAddr + 32 * depth ≤ nodeAddr)
    (dNodeSlices : nodeAddr + 32 ≤ hSlices ∨ hSlices + 32 ≤ nodeAddr)
    (dSibSlices : sibAddr + 32 * depth ≤ hSlices ∨ hSlices + 32 ≤ sibAddr)
    (hSibBytes : ∀ k, k < depth →
      bytesAt s.mem.byte (UInt64.ofNat (sibAddr + 32 * k)) 32 = (payload.drop (relOff + 32 * k)).take 32) :
    bytesAt t.mem.byte (UInt64.ofNat nodeAddr) 32 =
      merkleClimbSha256 payload depth idx relOff (bytesAt s.mem.byte (UInt64.ofNat nodeAddr) 32) := by
  obtain ⟨hClimb, -⟩ := SolanaLift.LastProof.pathF_spec (fs := functions) h
    h1 h2 h3 h4 hIdx hDepthBound hSibBound hNodeBound dNodeSib dNodeSlices dSibSlices
  rw [hClimb]
  exact climb_eq_merkleClimbSha256 payload s.mem.byte depth idx sibAddr relOff _ hSibBytes

/-! ## Section 3: Tower Bijection, `RootPublicFrame` Injectivity, `.mosvk` Pinning & `Eq. (1)` -/

def phiInv (a : GF2_64) : UInt64 :=
  SolanaLift.Asm.word (SolanaLift.Asm.psi a)

theorem psi_add (a b : GF2_64) : SolanaLift.Asm.psi (a + b) = SolanaLift.Asm.psi a + SolanaLift.Asm.psi b := by
  unfold SolanaLift.Asm.psi
  rw [SolanaLift.Asm.word_add, SolanaLift.Asm.phiTo_xor]

theorem phi_phiInv (a : GF2_64) : phi (phiInv a) = a := by
  have hExt : ∀ w : UInt64, phi (phiInv (GF2_64.ofNat w.toNat)) = GF2_64.ofNat w.toNat := by
    intro w
    refine additive_ext
      (F := fun x => phi (phiInv (GF2_64.ofNat x.toNat)))
      (G := fun x => GF2_64.ofNat x.toNat) ?_ ofNat_xor ?_ w
    · intro x y
      unfold phiInv
      rw [ofNat_xor, psi_add, word_add, phi_xor]
    · have h64 : (List.range 64).all (fun i =>
          decide (phi (phiInv (GF2_64.ofNat (1 <<< UInt64.ofNat i : UInt64).toNat)) =
            GF2_64.ofNat (1 <<< UInt64.ofNat i : UInt64).toNat)) = true := by
        decide +kernel
      exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h64 i (List.mem_range.mpr hi))
  have ha : GF2_64.ofNat (UInt64.ofNat a.val).toNat = a := by
    apply GF2_64.ext
    show (UInt64.ofNat a.val).toNat % 2 ^ 64 = a.val
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a.isLt]
  have h := hExt (UInt64.ofNat a.val)
  rwa [ha] at h

theorem u64ToLeBytes_length (w : UInt64) : (u64ToLeBytes w).length = 8 := rfl

theorem leWordAt_u64ToLeBytes (w : UInt64) : leWordAt (u64ToLeBytes w) 0 = w := by
  have hEq : leWordAt (u64ToLeBytes w) 0 = get64 (put64 (fun _ => 0) 0 w) 0 := rfl
  rw [hEq, get64_put64]

theorem u64ToLeBytes_leWordAt_slice (bs : List UInt8) (off : Nat) (hBound : off + 8 ≤ bs.length) :
    u64ToLeBytes (leWordAt bs off) = (bs.drop off).take 8 := by
  have hLen : ((bs.drop off).take 8).length = 8 := by rw [List.length_take, List.length_drop]; omega
  apply List.ext_getElem (by rw [u64ToLeBytes_length, hLen])
  intro k hk1 hk2
  have hk : k < 8 := by rw [u64ToLeBytes_length] at hk1; exact hk1
  rw [List.getElem_take, List.getElem_drop]
  change ((List.range 8).map fun i => (leWordAt bs off >>> UInt64.ofNat (8 * i)).toUInt8)[k]'(by simp; exact hk) =
    bs[off + k]'_
  rw [List.getElem_map, List.getElem_range]
  have getByte : bs.getD (off + k) 0 = bs[off + k]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [← getByte]
  have unpack (a b c d e f g h : UInt8) :
      let w := a.toUInt64 ||| b.toUInt64 <<< 8 ||| c.toUInt64 <<< 16 ||| d.toUInt64 <<< 24 |||
        e.toUInt64 <<< 32 ||| f.toUInt64 <<< 40 ||| g.toUInt64 <<< 48 ||| h.toUInt64 <<< 56
      w.toUInt8 = a ∧ (w >>> 8).toUInt8 = b ∧ (w >>> 16).toUInt8 = c ∧
      (w >>> 24).toUInt8 = d ∧ (w >>> 32).toUInt8 = e ∧ (w >>> 40).toUInt8 = f ∧
      (w >>> 48).toUInt8 = g ∧ (w >>> 56).toUInt8 = h := by
    dsimp only
    repeat' apply And.intro
    all_goals
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp (disch := omega) [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
        BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_of_ge, Nat.add_sub_cancel_left]
    all_goals
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := unpack (bs.getD off 0) (bs.getD (off+1) 0)
    (bs.getD (off+2) 0) (bs.getD (off+3) 0) (bs.getD (off+4) 0)
    (bs.getD (off+5) 0) (bs.getD (off+6) 0) (bs.getD (off+7) 0)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.shiftRight_zero]; exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg
  · exact hh

/-- **Injectivity of `framePubTable` on 256-Byte `RootPublicFrame`s (`framePubTable_inj`)**:
Two 256-byte `RootPublicFrame` byte lists with equal `framePubTable`s are byte-for-byte identical! -/
theorem framePubTable_inj {f₁ f₂ : List UInt8}
    (h₁ : f₁.length = frameBytes) (h₂ : f₂.length = frameBytes)
    (hEq : framePubTable f₁ = framePubTable f₂) :
    f₁ = f₂ := by
  have h₁' : f₁.length = 256 := h₁
  have h₂' : f₂.length = 256 := h₂
  have word_eq : ∀ i : Nat, i < 32 → leWordAt f₁ (8 * i) = leWordAt f₂ (8 * i) := by
    intro i hi
    have hElem := congrArg (fun l => l[i]?) hEq
    unfold framePubTable at hElem
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.map_some, Option.some.injEq] at hElem
    exact (val3_inj hElem).1
  apply List.ext_getElem (h₁'.trans h₂'.symm)
  intro idx hIdx1 hIdx2
  have hIdxLt : idx < 256 := h₁' ▸ hIdx1
  let wIdx := idx / 8
  let bIdx := idx % 8
  have hwLt : wIdx < 32 := by omega
  have hbLt : bIdx < 8 := Nat.mod_lt idx (by decide)
  have hSliceEq : (f₁.drop (8 * wIdx)).take 8 = (f₂.drop (8 * wIdx)).take 8 := by
    rw [← u64ToLeBytes_leWordAt_slice f₁ (8 * wIdx) (by omega),
        ← u64ToLeBytes_leWordAt_slice f₂ (8 * wIdx) (by omega),
        word_eq wIdx hwLt]
  have hByte := congrArg (fun l => l[bIdx]?) hSliceEq
  have hL1 : bIdx < ((f₁.drop (8 * wIdx)).take 8).length := by
    rw [List.length_take, List.length_drop, h₁']; omega
  have hL2 : bIdx < ((f₂.drop (8 * wIdx)).take 8).length := by
    rw [List.length_take, List.length_drop, h₂']; omega
  rw [List.getElem?_eq_getElem hL1, List.getElem?_eq_getElem hL2,
      Option.some.injEq, List.getElem_take, List.getElem_drop,
      List.getElem_take, List.getElem_drop] at hByte
  have hSplit : 8 * wIdx + bIdx = idx := Nat.div_add_mod idx 8
  simpa only [hSplit] using hByte

/-- Canonical `MosaicSubcubeDesc` Properties: valid, wire-fitting, and in deployable `2^8..2^22` range. -/
theorem canonicalDeciderMosaicDesc_valid :
    canonicalDeciderMosaicDesc.valid = true ∧
    canonicalDeciderMosaicDesc.fitsWire = true ∧
    canonicalDeciderMosaicDesc.allInDeployableRange = true ∧
    canonicalDeciderMosaicDesc.totalVars = structTotalVars ∧
    expectedMosvkDescBytes.length = mosvkDescBytesLen := by
  decide +kernel

/-- **Located SHA-256 Collision Resistance of `deriveDeciderKeyId`
(`deriveDeciderKeyId_eq_or_collisionIn`)**:
Any two wire-fitting `.mosvk` configurations producing the same 32-byte `decider_key_id` either
have identical `(MosaicSubcubeDesc, gbfStructureRoot)` or exhibit an explicit `Dsig.Sha256.sha256`
collision! -/
theorem deriveDeciderKeyId_eq_or_collisionIn
    {d₁ d₂ : MosaicSubcubeDesc} {r₁ r₂ : List UInt8}
    (hFit₁ : d₁.fitsWire = true) (hFit₂ : d₂.fitsWire = true)
    (hKey : deriveDeciderKeyId (encodeMosaicSubcubeDesc d₁) r₁ =
            deriveDeciderKeyId (encodeMosaicSubcubeDesc d₂) r₂) :
    (d₁ = d₂ ∧ r₁ = r₂) ∨
      CollisionIn Dsig.Sha256.sha256
        [deciderKeyDomainBytes ++ (encodeMosaicSubcubeDesc d₁ ++ r₁),
         deciderKeyDomainBytes ++ (encodeMosaicSubcubeDesc d₂ ++ r₂)] := by
  let p₁ := deciderKeyDomainBytes ++ (encodeMosaicSubcubeDesc d₁ ++ r₁)
  let p₂ := deciderKeyDomainBytes ++ (encodeMosaicSubcubeDesc d₂ ++ r₂)
  by_cases hPre : p₁ = p₂
  · have hTail := List.append_cancel_left hPre
    exact .inl (encodeMosaicSubcubeDesc_append_inj hFit₁ hFit₂ hTail)
  · right
    exact ⟨p₁, List.mem_cons_self, p₂, List.mem_cons_of_mem _ List.mem_cons_self, hPre, hKey⟩

/-- Interleave witness `w` (`y_0 = 0` even entries) and public frame `xPub` (`y_0 = 1` odd entries). -/
def interleaveTables {E : Type} : List E → List E → List E
  | a :: as, b :: bs => a :: b :: interleaveTables as bs
  | _, _ => []

theorem interleaveTables_length {E : Type} :
    ∀ (w x : List E), w.length = x.length → (interleaveTables w x).length = 2 * w.length
  | [], [], _ => rfl
  | _ :: ws, _ :: xs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [interleaveTables, List.length_cons, interleaveTables_length ws xs h]
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Characteristic-2 addition in `K192`: `x + x = 0`. -/
theorem k192_add_self (x : K192) : add x x = zero := by
  rcases x with ⟨l, hl⟩
  have hlen : l.length = 3 := hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | l⟩⟩⟩ <;> simp at hlen
  apply K.ext
  show padd [a, b, c] [a, b, c] = [zero, zero, zero]
  simp [padd, GF.add_self]

theorem k192_add_cancel_right (x y : K192) : add (add x y) y = x := by
  rw [add_assoc, k192_add_self, add_zero]

theorem k192_add_cancel_left (x y : K192) : add x (add x y) = y := by
  rw [← add_assoc, k192_add_self, zero_add]

theorem k192_sub_eq_add (x y : K192) : sub x y = add x y := by
  rw [← k192_add_cancel_right (sub x y) y, add_comm (sub x y) y, add_sub_cancel_left]

private theorem pairsOfList_eq_length :
    ∀ (a b : List K192), a.length = b.length → (pairsOfList a).length = (pairsOfList b).length
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: _ :: as, _ :: _ :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [pairsOfList, List.length_cons, pairsOfList_eq_length as bs h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

private theorem mleFold1_linear :
    ∀ (a b : List K192) (c1 c2 r : K192),
      a.length = b.length →
      mleFold1 (List.zipWith (fun u v => add (mul c1 u) (mul c2 v)) a b) r =
        List.zipWith (fun u v => add (mul c1 u) (mul c2 v)) (mleFold1 a r) (mleFold1 b r)
  | [], [], _, _, _, _ => rfl
  | [_], [_], _, _, _, _ => rfl
  | a0 :: a1 :: as, b0 :: b1 :: bs, c1, c2, r, hLen => by
    simp only [List.length_cons, Nat.succ.injEq] at hLen
    have hTail := mleFold1_linear as bs c1 c2 r hLen
    unfold mleFold1 at hTail ⊢
    simp only [List.zipWith, pairsOfList, List.map_cons]
    congr 1
    · rw [k192_sub_eq_add, k192_sub_eq_add, k192_sub_eq_add]
      have rearrange : ∀ u0 u1 v0 v1 : K192,
          add (add u0 v0) (mul r (add (add u1 v1) (add u0 v0))) =
            add (add u0 (mul r (add u1 u0))) (add v0 (mul r (add v1 v0))) := by
        intro u0 u1 v0 v1
        have hMid : add (add u1 v1) (add u0 v0) = add (add u1 u0) (add v1 v0) := by
          rw [add_assoc u1 v1 (add u0 v0), ← add_assoc v1 u0 v0, add_comm v1 u0,
              add_assoc u0 v1 v0, ← add_assoc u1 u0 (add v1 v0)]
        rw [hMid, left_distrib r (add u1 u0) (add v1 v0),
            add_assoc u0 v0 (add (mul r (add u1 u0)) (mul r (add v1 v0))),
            ← add_assoc v0 (mul r (add u1 u0)) _, add_comm v0 (mul r (add u1 u0)),
            add_assoc (mul r (add u1 u0)) v0 _, ← add_assoc u0 (mul r (add u1 u0)) _]
      rw [rearrange (mul c1 a0) (mul c1 a1) (mul c2 b0) (mul c2 b1),
          ← left_distrib c1 a1 a0, ← left_distrib c2 b1 b0]
      have comm_mul : ∀ k x : K192, mul r (mul k x) = mul k (mul r x) := fun k x => by
        rw [← mul_assoc r k x, mul_comm r k, mul_assoc k r x]
      rw [comm_mul c1, comm_mul c2, ← left_distrib c1 a0, ← left_distrib c2 b0]
  | [], _ :: _, _, _, _, hLen => by simp at hLen
  | _ :: _, [], _, _, _, hLen => by simp at hLen
  | [_], _ :: _ :: _, _, _, _, hLen => by simp at hLen
  | _ :: _ :: _, [_], _, _, _, hLen => by simp at hLen

private theorem mleEvalPoly_linear :
    ∀ (rs : List K192) (a b : List K192) (c1 c2 : K192),
      a.length = b.length →
      0 < a.length →
      mleEvalPoly (List.zipWith (fun u v => add (mul c1 u) (mul c2 v)) a b) rs =
        add (mul c1 (mleEvalPoly a rs)) (mul c2 (mleEvalPoly b rs))
  | [], a, b, c1, c2, hLen, hPos => by
    cases a with
    | nil => simp at hPos
    | cons x _ =>
      cases b with
      | nil => simp at hLen
      | cons y _ => rfl
  | r :: rs, a, b, c1, c2, hLen, hPos => by
    cases a with
    | nil => simp at hPos
    | cons a0 as =>
      cases as with
      | nil =>
        cases b with
        | nil => simp at hLen
        | cons b0 bs =>
          cases bs with
          | nil =>
            have hZero : ∀ rs' : List K192, mleEvalPoly ([] : List K192) rs' = zero := by
              intro rs'
              induction rs' with
              | nil => rfl
              | cons _ tl ih => exact ih
            simp only [List.zipWith, mleEvalPoly, mleFold1, pairsOfList, List.map_nil, hZero,
              LawfulCommRing.mul_zero, add_zero]
          | cons _ _ => simp at hLen
      | cons a1 as' =>
        cases b with
        | nil => simp at hLen
        | cons b0 bs =>
          cases bs with
          | nil => simp at hLen
          | cons b1 bs' =>
            simp only [mleEvalPoly, mleFold1_linear (a0 :: a1 :: as') (b0 :: b1 :: bs') c1 c2 r hLen]
            have hFoldLen : (mleFold1 (a0 :: a1 :: as') r).length = (mleFold1 (b0 :: b1 :: bs') r).length := by
              unfold mleFold1
              rw [List.length_map, List.length_map]
              exact pairsOfList_eq_length _ _ hLen
            have hFoldPos : 0 < (mleFold1 (a0 :: a1 :: as') r).length := by
              simp [mleFold1, pairsOfList]
            exact mleEvalPoly_linear rs _ _ c1 c2 hFoldLen hFoldPos

private theorem mleFold1_interleave :
    ∀ (w x : List K192) (ry0 : K192),
      w.length = x.length →
      mleFold1 (interleaveTables w x) ry0 =
        List.zipWith (fun u v => add (mul (add one ry0) u) (mul ry0 v)) w x
  | [], [], _, _ => rfl
  | u :: ws, v :: xs, ry0, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    have hTail := mleFold1_interleave ws xs ry0 h
    unfold mleFold1 at hTail ⊢
    simp only [interleaveTables, pairsOfList, List.map_cons, List.zipWith]
    congr 1
    rw [k192_sub_eq_add, add_comm v u, right_distrib one ry0 u, one_mul,
        add_assoc u (mul ry0 u) (mul ry0 v), ← left_distrib ry0 u v]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- **Exact Mechanization of `Eq. (1)` (`mleEvalPoly_interleave_eq1`)**:
For any witness table `w` and public-input table `xPub` of equal non-empty length,
`mleEvalPoly (interleaveTables w xPub) (ry0 :: ryTail) =
 evalCombinedStateZ ry0 (mleEvalPoly w ryTail) (mleEvalPoly xPub ryTail)`. -/
theorem mleEvalPoly_interleave_eq1 (w xPub : List K192) (ry0 : K192) (ryTail : List K192)
    (hLen : w.length = xPub.length) (hPos : 0 < w.length) :
    mleEvalPoly (interleaveTables w xPub) (ry0 :: ryTail) =
      evalCombinedStateZ ry0 (mleEvalPoly w ryTail) (mleEvalPoly xPub ryTail) := by
  simp only [mleEvalPoly, mleFold1_interleave w xPub ry0 hLen]
  exact mleEvalPoly_linear ryTail w xPub (add one ry0) ry0 hLen hPos

/-! ## Section 4: `eq(τ, r)`, Sumcheck Polynomials, Subspace Recurrence & Novel-Basis BaseFold -/

/-- Characteristic-2 identity: `a * b + (1 + a) * (1 + b) = 1 + a + b`. -/
theorem eq1K192_eq_one_add_add (a b : K192) :
    eq1K192 a b = add one (add a b) := by
  unfold eq1K192
  rw [left_distrib (add one a) one b, mul_one, right_distrib one a b, one_mul]
  calc add (mul a b) (add (add one a) (add b (mul a b)))
      = add (add (mul a b) (mul a b)) (add (add one a) b) := by
          rw [add_comm b (mul a b), ← add_assoc (add one a) (mul a b) b,
              add_comm (add one a) (mul a b), add_assoc (mul a b) (add one a) b,
              ← add_assoc (mul a b) (mul a b) (add (add one a) b)]
    _ = add one (add a b) := by
          rw [k192_add_self, zero_add, add_assoc]

/-- Boolean selector property of `eqPolyEval`: on Boolean points `boolPoint K192 m idx1` and
`boolPoint K192 m idx2` (`idx1, idx2 < 2^m`), `eqPolyEval` is `one` iff `idx1 = idx2`, else `zero`. -/
theorem eqPolyEval_boolPoint_indicator :
    ∀ (m idx1 idx2 : Nat), idx1 < 2 ^ m → idx2 < 2 ^ m →
      eqPolyEval (boolPoint K192 m idx1) (boolPoint K192 m idx2) =
        (if idx1 = idx2 then one else zero)
  | 0, idx1, idx2, h1, h2 => by
    have e1 : idx1 = 0 := by simpa using h1
    have e2 : idx2 = 0 := by simpa using h2
    subst e1 e2; rfl
  | m + 1, idx1, idx2, h1, h2 => by
    simp only [boolPoint, eqPolyEval]
    rw [eqPolyEval_boolPoint_indicator m (idx1 / 2) (idx2 / 2) (by omega) (by omega)]
    have hBit : eq1K192 (if idx1 % 2 == 1 then one else zero) (if idx2 % 2 == 1 then one else zero) =
        (if idx1 % 2 = idx2 % 2 then one else zero) := by
      rcases Nat.mod_two_eq_zero_or_one idx1 with b1 | b1 <;>
      rcases Nat.mod_two_eq_zero_or_one idx2 with b2 | b2 <;>
      simp [b1, b2, eq1K192, k192_add_self, mul_one, LawfulCommRing.mul_zero, add_zero, zero_add]
    rw [hBit]
    by_cases hm : idx1 % 2 = idx2 % 2 <;> by_cases hd : idx1 / 2 = idx2 / 2
    · have hEq : idx1 = idx2 := by omega
      rw [ite_eq_left hm, ite_eq_left hd, ite_eq_left hEq, mul_one]
    · have hNe : idx1 ≠ idx2 := by omega
      rw [ite_eq_left hm, ite_eq_right hd, ite_eq_right hNe, LawfulCommRing.mul_zero]
    · have hNe : idx1 ≠ idx2 := by omega
      rw [ite_eq_right hm, ite_eq_left hd, ite_eq_right hNe, zero_mul]
    · have hNe : idx1 ≠ idx2 := by omega
      rw [ite_eq_right hm, ite_eq_right hd, ite_eq_right hNe, LawfulCommRing.mul_zero]

/-- **Characteristic-2 Degree-2 Sumcheck Consistency**:
For $P(X) = c_0 + (\mathrm{claim} + c_2) X + c_2 X^2$ over `K192`, $P(0) + P(1) = \mathrm{claim}$
and $P(r) = \mathrm{sumcheckRoundStep}\ \mathrm{claim}\ c_0\ c_2\ r$. -/
theorem sumcheckRoundStep_poly_consistency (claim c0 c2 r : K192) :
    let evalP (x : K192) : K192 := add c0 (add (mul (add claim c2) x) (mul c2 (mul x x)))
    add (evalP zero) (evalP one) = claim ∧ evalP r = sumcheckRoundStep claim c0 c2 r := by
  dsimp only
  constructor
  · rw [LawfulCommRing.mul_zero, LawfulCommRing.mul_zero, LawfulCommRing.mul_zero, add_zero, add_zero,
        mul_one, mul_one, mul_one, k192_add_cancel_left, k192_add_cancel_right]
  · unfold sumcheckRoundStep
    congr 1
    rw [left_distrib r (add claim c2) (mul r c2), mul_comm (add claim c2) r]
    congr 1
    rw [← mul_assoc c2 r r, mul_comm (mul c2 r) r, mul_comm c2 r]

/-- **Characteristic-2 Degree-3 Sumcheck Consistency**:
For $P(X) = c_0 + (\mathrm{claim} + c_2 + c_3) X + c_2 X^2 + c_3 X^3$ over `K192`,
$P(0) + P(1) = \mathrm{claim}$ and $P(r) = \mathrm{deg3SumcheckStep}\ \mathrm{claim}\ c_0\ c_2\ c_3\ r$. -/
theorem deg3SumcheckStep_poly_consistency (claim c0 c2 c3 r : K192) :
    let c1 := add claim (add c2 c3)
    let evalP (x : K192) : K192 :=
      add c0 (add (mul c1 x) (add (mul c2 (mul x x)) (mul c3 (mul x (mul x x)))))
    add (evalP zero) (evalP one) = claim ∧ evalP r = deg3SumcheckStep claim c0 c2 c3 r := by
  dsimp only
  constructor
  · simp only [LawfulCommRing.mul_zero, mul_one, add_zero]
    rw [k192_add_cancel_left, k192_add_cancel_right]
  · unfold deg3SumcheckStep
    congr 1
    rw [left_distrib r (add claim (add c2 c3)) (mul r (add c2 (mul r c3))),
        mul_comm r (add claim (add c2 c3))]
    congr 1
    rw [left_distrib r c2 (mul r c3), left_distrib r (mul r c2) (mul r (mul r c3))]
    have h2 : mul r (mul r c2) = mul c2 (mul r r) := by
      rw [← mul_assoc r r c2, mul_comm (mul r r) c2]
    have h3 : mul r (mul r (mul r c3)) = mul c3 (mul r (mul r r)) := by
      rw [mul_comm r c3, ← mul_assoc r c3 r, mul_comm r c3, mul_assoc c3 r r,
          ← mul_assoc r c3 (mul r r), mul_comm r c3, mul_assoc c3 r (mul r r)]
    rw [h2, h3]

/-- **Mechanized Verification of the 10-Level Wiedemann Subspace Halving Tower
(`twWordsTable_halving_recurrence`)**:
Verifies that level `0` is `[2^1, ..., 2^{13}]`, every halving scale `a_s = v_1^2 + v_1` is nonzero
in `GF2_64`, and `a_s * phi(twWord (s + 1) b) = phi(twWord s (b + 1))^2 + phi(twWord s (b + 1))`
across all `s < 9` and `b < 12 - s`. -/
theorem twWordsTable_halving_recurrence :
    ((List.range 13).all fun b => twWord 0 b == (1 <<< UInt64.ofNat (b + 1))) = true ∧
    ((List.range 9).all fun s =>
      let v1 := phi (twWord s 0)
      let a := add (mul v1 v1) v1
      decide (a ≠ zero) &&
      ((List.range (12 - s)).all fun b =>
        let cur := phi (twWord s (b + 1))
        let nxt := phi (twWord (s + 1) b)
        decide (mul a nxt = add (mul cur cur) cur))) = true := by
  decide +kernel

/-- Split `tab` into even entries `[tab[0], tab[2], ...]` and pairwise XOR differences
`[tab[0] + tab[1], tab[2] + tab[3], ...]`. -/
def splitEvenDiff : List K192 → List K192 × List K192
  | a :: b :: rest =>
    let (ev, df) := splitEvenDiff rest
    (a :: ev, add a b :: df)
  | _ => ([], [])

theorem splitEvenDiff_lengths :
    ∀ (m : Nat) (tab : List K192),
      tab.length = 2 * m →
      (splitEvenDiff tab).1.length = m ∧ (splitEvenDiff tab).2.length = m
  | 0, tab, h => by cases tab <;> simp at h ⊢; exact ⟨rfl, rfl⟩
  | m + 1, tab, h => by
    match tab with
    | a :: b :: rest =>
      simp only [List.length_cons] at h
      obtain ⟨h1, h2⟩ := splitEvenDiff_lengths m rest (by omega)
      simp [splitEvenDiff, h1, h2]
    | [] => simp at h
    | [_] => simp at h; omega

theorem mleFold1_eq_zipWith_splitEvenDiff :
    ∀ (tab : List K192) (alpha : K192),
      mleFold1 tab alpha =
        List.zipWith (fun e d => add e (mul alpha d)) (splitEvenDiff tab).1 (splitEvenDiff tab).2
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, alpha => by
    have hTail := mleFold1_eq_zipWith_splitEvenDiff rest alpha
    unfold mleFold1 at hTail ⊢
    simp only [pairsOfList, List.map_cons, splitEvenDiff, List.zipWith]
    rw [k192_sub_eq_add, add_comm b a, hTail]

/-- Weave two length-`N` half-codewords `(ce, co)` at BaseFold level `s` into a length-`2N`
Novel-Basis Reed–Solomon codeword:
`C[2j] = ce[j] + x^{(s)}(j) * co[j]`, `C[2j + 1] = C[2j] + co[j]`. -/
def weaveCodeword (s : Nat) (ce co : List K192) : List K192 :=
  (List.range ce.length).flatMap fun j =>
    let ej := ce.getD j zero
    let oj := co.getD j zero
    let lo := add ej (mul (evenDomainPoint s j) oj)
    [lo, add lo oj]

/-- **Novel-Basis Reed–Solomon BaseFold Encoder (`basefoldEncode`)** at rate `ρ = 2^{-logInvRate}` (`1/16`):
encodes a `2^k`-entry multilinear table `tab` starting at subspace level `s` into a `2^{k + 4}`-entry
codeword over `K192`. -/
def basefoldEncode : Nat → Nat → List K192 → List K192
  | _, 0, tab => List.replicate (2 ^ logInvRate) (tab.headD zero)
  | s, k + 1, tab =>
    let (ev, df) := splitEvenDiff tab
    weaveCodeword s (basefoldEncode (s + 1) k ev) (basefoldEncode (s + 1) k df)

theorem weaveCodeword_length (s : Nat) (ce co : List K192) :
    (weaveCodeword s ce co).length = 2 * ce.length := by
  unfold weaveCodeword
  have h : ∀ (l : List Nat),
      (l.flatMap fun j =>
        let ej := ce.getD j zero
        let oj := co.getD j zero
        let lo := add ej (mul (evenDomainPoint s j) oj)
        [lo, add lo oj]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  rw [h, List.length_range]

theorem basefoldEncode_length :
    ∀ (k s : Nat) (tab : List K192),
      (basefoldEncode s k tab).length = 2 ^ (k + logInvRate)
  | 0, _, _ => by simp [basefoldEncode]
  | k + 1, s, tab => by
    simp only [basefoldEncode]
    rw [weaveCodeword_length, basefoldEncode_length k (s + 1),
        show k + 1 + logInvRate = (k + logInvRate) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

/-- Fold an entire codeword `cw` of length `2N` pairwise at level `s` with challenge `alpha`. -/
def foldCodeword1Var (s : Nat) (alpha : K192) (cw : List K192) : List K192 :=
  (List.range (cw.length / 2)).map fun j =>
    fold1Var s j alpha (cw.getD (2 * j) zero) (cw.getD (2 * j + 1) zero)

private theorem flatMap_pair_getD (f : Nat → K192 × K192) :
    ∀ (n : Nat),
      (((List.range n).flatMap fun i => [(f i).1, (f i).2]).length = 2 * n) ∧
      (∀ j < n,
        ((List.range n).flatMap fun i => [(f i).1, (f i).2]).getD (2 * j) zero = (f j).1 ∧
        ((List.range n).flatMap fun i => [(f i).1, (f i).2]).getD (2 * j + 1) zero = (f j).2)
  | 0 => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hLen, ih⟩ := flatMap_pair_getD f n
    let pre := (List.range n).flatMap fun i => [(f i).1, (f i).2]
    have hEq : ((List.range (n + 1)).flatMap fun i => [(f i).1, (f i).2]) =
        pre ++ [(f n).1, (f n).2] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by rw [hEq, List.length_append, hLen]; simp; omega, fun j hj => ?_⟩
    rw [hEq]
    by_cases hjn : j < n
    · obtain ⟨h0, h1⟩ := ih j hjn
      constructor
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hLen]; omega),
            ← List.getD_eq_getElem?_getD]
        exact h0
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hLen]; omega),
            ← List.getD_eq_getElem?_getD]
        exact h1
    · have rflJ : j = n := by omega
      subst rflJ
      constructor
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hLen]; exact Nat.le_refl _), hLen, Nat.sub_self]
        rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hLen]; omega), hLen,
            show 2 * j + 1 - 2 * j = 1 by omega]
        rfl

private theorem weaveCodeword_pair_getD (s : Nat) (ce co : List K192) (j : Nat) (hj : j < ce.length) :
    let cw := weaveCodeword s ce co
    cw.getD (2 * j) zero = add (ce.getD j zero) (mul (evenDomainPoint s j) (co.getD j zero)) ∧
    cw.getD (2 * j + 1) zero =
      add (add (ce.getD j zero) (mul (evenDomainPoint s j) (co.getD j zero))) (co.getD j zero) := by
  let f (idx : Nat) : K192 × K192 :=
    let ej := ce.getD idx zero
    let oj := co.getD idx zero
    let lo := add ej (mul (evenDomainPoint s idx) oj)
    (lo, add lo oj)
  exact (flatMap_pair_getD f ce.length).2 j hj

/-- Pointwise algebraic identity of `fold1Var` on a `weaveCodeword` fiber pair:
`fold1Var(s, j, α, ej + x * oj, (ej + x * oj) + oj) = ej + α * oj`! -/
theorem fold1Var_weave_pair (s j : Nat) (alpha ej oj : K192) :
    let lo := add ej (mul (evenDomainPoint s j) oj)
    let hi := add lo oj
    fold1Var s j alpha lo hi = add ej (mul alpha oj) := by
  dsimp only
  unfold fold1Var
  have hDiff : add (add ej (mul (evenDomainPoint s j) oj))
      (add (add ej (mul (evenDomainPoint s j) oj)) oj) = oj :=
    k192_add_cancel_left _ oj
  rw [hDiff, right_distrib (evenDomainPoint s j) alpha oj,
      ← add_assoc (add ej (mul (evenDomainPoint s j) oj)) (mul (evenDomainPoint s j) oj) (mul alpha oj),
      k192_add_cancel_right]

private theorem splitEvenDiff_zipWith (alpha : K192) :
    ∀ (a b : List K192),
      splitEvenDiff (List.zipWith (fun e d => add e (mul alpha d)) a b) =
        (List.zipWith (fun e d => add e (mul alpha d)) (splitEvenDiff a).1 (splitEvenDiff b).1,
         List.zipWith (fun e d => add e (mul alpha d)) (splitEvenDiff a).2 (splitEvenDiff b).2)
  | a0 :: a1 :: as, b0 :: b1 :: bs => by
    have ih := splitEvenDiff_zipWith alpha as bs
    simp only [List.zipWith, splitEvenDiff]
    rw [ih]
    dsimp only
    have hhead : add (add a0 (mul alpha b0)) (add a1 (mul alpha b1)) =
        add (add a0 a1) (mul alpha (add b0 b1)) := by
      calc add (add a0 (mul alpha b0)) (add a1 (mul alpha b1))
          = add a0 (add (mul alpha b0) (add a1 (mul alpha b1))) := by rw [add_assoc]
        _ = add a0 (add a1 (add (mul alpha b0) (mul alpha b1))) := by
            rw [← add_assoc (mul alpha b0) a1 (mul alpha b1),
                add_comm (mul alpha b0) a1, add_assoc a1 (mul alpha b0) (mul alpha b1)]
        _ = add (add a0 a1) (mul alpha (add b0 b1)) := by
            rw [← left_distrib alpha b0 b1, ← add_assoc]
    rw [hhead]
  | [], _ => by cases ‹List K192› <;> rfl
  | [_], [] => rfl
  | [_], [_] => rfl
  | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, [] => rfl
  | _ :: _ :: _, [_] => rfl

private theorem basefoldEncode_linear :
    ∀ (k s : Nat) (a b : List K192) (alpha : K192),
      a.length = 2 ^ k → b.length = 2 ^ k →
      basefoldEncode s k (List.zipWith (fun e d => add e (mul alpha d)) a b) =
        List.zipWith (fun e d => add e (mul alpha d)) (basefoldEncode s k a) (basefoldEncode s k b)
  | 0, s, a, b, alpha, ha, hb => by
    match a, b with
    | [x], [y] =>
      simp only [List.zipWith, basefoldEncode, List.headD_cons]
      have hRep : ∀ n (u v : K192),
          List.replicate n (add u (mul alpha v)) =
            List.zipWith (fun e d => add e (mul alpha d)) (List.replicate n u) (List.replicate n v) := by
        intro n u v
        induction n with
        | zero => rfl
        | succ m ih => simp only [List.replicate_succ, List.zipWith, ih]
      exact hRep (2 ^ logInvRate) x y
    | [], _ => simp at ha
    | _ :: _ :: _, _ => simp at ha
    | [_], [] => simp at hb
    | [_], _ :: _ :: _ => simp at hb
  | k + 1, s, a, b, alpha, ha, hb => by
    have hTwoA : a.length = 2 * 2 ^ k := by rw [ha, Nat.pow_succ, Nat.mul_comm]
    have hTwoB : b.length = 2 * 2 ^ k := by rw [hb, Nat.pow_succ, Nat.mul_comm]
    have hSplitZip := splitEvenDiff_zipWith alpha a b
    obtain ⟨ha1, ha2⟩ := splitEvenDiff_lengths (2 ^ k) a hTwoA
    obtain ⟨hb1, hb2⟩ := splitEvenDiff_lengths (2 ^ k) b hTwoB
    simp only [basefoldEncode, hSplitZip]
    rw [basefoldEncode_linear k (s + 1) _ _ alpha ha1 hb1,
        basefoldEncode_linear k (s + 1) _ _ alpha ha2 hb2]
    let ceA := basefoldEncode (s + 1) k (splitEvenDiff a).1
    let ceB := basefoldEncode (s + 1) k (splitEvenDiff b).1
    let coA := basefoldEncode (s + 1) k (splitEvenDiff a).2
    let coB := basefoldEncode (s + 1) k (splitEvenDiff b).2
    have hL : ceA.length = ceB.length ∧ coA.length = ceA.length ∧ coB.length = ceA.length := by
      simp [ceA, ceB, coA, coB, basefoldEncode_length]
    have hZipLen : (List.zipWith (fun e d => add e (mul alpha d)) ceA ceB).length = ceA.length := by
      rw [List.length_zipWith, hL.1, Nat.min_self]
    apply List.ext_getElem
    · rw [weaveCodeword_length, hZipLen, List.length_zipWith, weaveCodeword_length,
          weaveCodeword_length, hL.1, Nat.min_self]
    · intro idx h1 h2
      have hIdxLt : idx < 2 * ceA.length := by
        rw [weaveCodeword_length, hZipLen] at h1; exact h1
      let j := idx / 2
      have hj : j < ceA.length := by omega
      have hGetD_eq : ∀ (l : List K192) (p : Nat) (hp : p < l.length), l[p]'hp = l.getD p zero := by
        intro l p hp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
      rw [List.getElem_zipWith, hGetD_eq _ idx h1, hGetD_eq (weaveCodeword s ceA coA) idx (by rw [weaveCodeword_length]; exact hIdxLt),
          hGetD_eq (weaveCodeword s ceB coB) idx (by rw [weaveCodeword_length, ← hL.1]; exact hIdxLt)]
      have pZ := weaveCodeword_pair_getD s
        (List.zipWith (fun e d => add e (mul alpha d)) ceA ceB)
        (List.zipWith (fun e d => add e (mul alpha d)) coA coB) j (by rw [hZipLen]; exact hj)
      have pA := weaveCodeword_pair_getD s ceA coA j hj
      have pB := weaveCodeword_pair_getD s ceB coB j (by rw [← hL.1]; exact hj)
      have zE : (List.zipWith (fun e d => add e (mul alpha d)) ceA ceB).getD j zero =
          add (ceA.getD j zero) (mul alpha (ceB.getD j zero)) := by
        rw [← hGetD_eq _ j (by rw [hZipLen]; exact hj), List.getElem_zipWith,
            hGetD_eq ceA j hj, hGetD_eq ceB j (by rw [← hL.1]; exact hj)]
      have zO : (List.zipWith (fun e d => add e (mul alpha d)) coA coB).getD j zero =
          add (coA.getD j zero) (mul alpha (coB.getD j zero)) := by
        have hCoZip : (List.zipWith (fun e d => add e (mul alpha d)) coA coB).length = ceA.length := by
          rw [List.length_zipWith, hL.2.1, hL.2.2, Nat.min_self]
        rw [← hGetD_eq _ j (by rw [hCoZip]; exact hj), List.getElem_zipWith,
            hGetD_eq coA j (by rw [hL.2.1]; exact hj), hGetD_eq coB j (by rw [hL.2.2]; exact hj)]
      let x := evenDomainPoint s j
      let ea := ceA.getD j zero; let eb := ceB.getD j zero
      let oa := coA.getD j zero; let ob := coB.getD j zero
      have hLoAlg : add (add ea (mul alpha eb)) (mul x (add oa (mul alpha ob))) =
          add (add ea (mul x oa)) (mul alpha (add eb (mul x ob))) := by
        rw [left_distrib x oa (mul alpha ob), left_distrib alpha eb (mul x ob)]
        have hComm : mul x (mul alpha ob) = mul alpha (mul x ob) := by
          rw [← mul_assoc x alpha ob, mul_comm x alpha, mul_assoc alpha x ob]
        rw [hComm, add_assoc ea (mul alpha eb) (add (mul x oa) (mul alpha (mul x ob))),
            ← add_assoc (mul alpha eb) (mul x oa) (mul alpha (mul x ob)),
            add_comm (mul alpha eb) (mul x oa),
            add_assoc (mul x oa) (mul alpha eb) (mul alpha (mul x ob)),
            ← add_assoc ea (mul x oa) (add (mul alpha eb) (mul alpha (mul x ob)))]
      rcases Nat.mod_two_eq_zero_or_one idx with hEven | hOdd
      · have hIdx2 : idx = 2 * j := by omega
        rw [hIdx2, pZ.1, pA.1, pB.1, zE, zO]
        exact hLoAlg
      · have hIdx2 : idx = 2 * j + 1 := by omega
        rw [hIdx2, pZ.2, pA.2, pB.2, zE, zO]
        dsimp only [x, ea, eb, oa, ob] at hLoAlg ⊢
        rw [hLoAlg, left_distrib alpha (add eb (mul x ob)) ob,
            add_assoc (add ea (mul x oa)) (mul alpha (add eb (mul x ob))) (add oa (mul alpha ob)),
            ← add_assoc (mul alpha (add eb (mul x ob))) oa (mul alpha ob),
            add_comm (mul alpha (add eb (mul x ob))) oa,
            add_assoc oa (mul alpha (add eb (mul x ob))) (mul alpha ob),
            ← add_assoc (add ea (mul x oa)) oa _]

/-- **One-Round Lockstep BaseFold Commutation (`basefoldEncode_fold1_step`)**:
Folding `basefoldEncode s (k + 1) tab` with challenge `alpha` produces the exact Novel-Basis
Reed–Solomon encoding of `mleFold1 tab alpha` at level `s + 1`! -/
theorem basefoldEncode_fold1_step (s k : Nat) (tab : List K192) (alpha : K192)
    (hLen : tab.length = 2 ^ (k + 1)) :
    foldCodeword1Var s alpha (basefoldEncode s (k + 1) tab) =
      basefoldEncode (s + 1) k (mleFold1 tab alpha) := by
  have hTwo : tab.length = 2 * 2 ^ k := by rw [hLen, Nat.pow_succ, Nat.mul_comm]
  obtain ⟨hEv, hDf⟩ := splitEvenDiff_lengths (2 ^ k) tab hTwo
  rw [mleFold1_eq_zipWith_splitEvenDiff, basefoldEncode_linear k (s + 1) _ _ alpha hEv hDf]
  unfold foldCodeword1Var
  simp only [basefoldEncode]
  let ce := basefoldEncode (s + 1) k (splitEvenDiff tab).1
  let co := basefoldEncode (s + 1) k (splitEvenDiff tab).2
  have hCeLen : ce.length = 2 ^ (k + logInvRate) := basefoldEncode_length k (s + 1) _
  have hCoLen : co.length = 2 ^ (k + logInvRate) := basefoldEncode_length k (s + 1) _
  have hHalf : (weaveCodeword s ce co).length / 2 = ce.length := by
    rw [weaveCodeword_length]; omega
  rw [hHalf]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_zipWith, hCeLen, hCoLen, Nat.min_self]
  · intro j hj1 hj2
    have hj : j < ce.length := by simpa using hj1
    rw [List.getElem_map, List.getElem_range, List.getElem_zipWith]
    have p := weaveCodeword_pair_getD s ce co j hj
    rw [p.1, p.2, fold1Var_weave_pair]
    have g1 : ce.getD j zero = ce[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have g2 : co.getD j zero = co[j]'(by rw [hCoLen, ← hCeLen]; exact hj) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hCoLen, ← hCeLen]; exact hj), Option.getD_some]
    rw [g1, g2]

/-- Fold a codeword across a full list of challenges `[r_0, ..., r_{k-1}]` starting at level `s`. -/
def foldCodewordMany : Nat → List K192 → List K192 → List K192
  | _, [], cw => cw
  | s, r :: rs, cw => foldCodewordMany (s + 1) rs (foldCodeword1Var s r cw)

/-- **Full All-Round BaseFold Evaluation Theorem (`basefoldEncode_foldMany_eval`)**:
Folding `basefoldEncode s k tab` across ALL `k` challenges `rs = [r_0, ..., r_{k-1}]` (`0` ignored
rounds!) produces the `16`-element constant codeword `List.replicate 16 (mleEvalPoly tab rs)`! -/
theorem basefoldEncode_foldMany_eval :
    ∀ (k s : Nat) (tab rs : List K192),
      tab.length = 2 ^ k → rs.length = k →
      foldCodewordMany s rs (basefoldEncode s k tab) =
        List.replicate (2 ^ logInvRate) (mleEvalPoly tab rs)
  | 0, s, tab, rs, _, hRs => by
    cases rs with
    | nil => rfl
    | cons _ _ => simp at hRs
  | k + 1, s, tab, rs, hTab, hRs => by
    cases rs with
    | nil => simp at hRs
    | cons r tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hRs
      simp only [foldCodewordMany, mleEvalPoly]
      rw [basefoldEncode_fold1_step s k tab r hTab]
      have hNextTab : (mleFold1 tab r).length = 2 ^ k :=
        mleFold1_length_even (2 ^ k) tab (by rw [hTab, Nat.pow_succ, Nat.mul_comm]) r
      exact basefoldEncode_foldMany_eval k (s + 1) (mleFold1 tab r) tl hNextTab hRs

/-! ## Section 5: 120-Bit Unique-Decoding & `[CWYZ26]` Proximity Soundness Bounds -/

/-- Integer bound on the product of 132 fractions each at most 17/32. -/
theorem decider_120bit_unique_decoding_query_bound :
    numQueries = 132 ∧
    logInvRate = 4 ∧
    17 ^ numQueries * 2 ^ 120 < 32 ^ numQueries := by
  decide +kernel

/-- BinPcsAffine parameter arithmetic for the first six levels (10 down to 4).
This calculation by itself does not cover the final four levels. -/
theorem decider_120bit_cwyz26_proximity_bound :
    (proximity 10 4 4 370727 3 25).isSome = true ∧
    (match mcaSumAt 192 10 4 4 370727 3 25 with
     | some mca => decide (mca * 2 ^ 120 < 2 ^ 384)
     | none => false) = true ∧
    370727 ^ 80 * 2 ^ 120 < (2 ^ 20) ^ 80 ∧
    370727 ^ numQueries * 2 ^ 198 < (2 ^ 20) ^ numQueries := by
  decide +kernel

/-! ## Circuit relation and combiner bounds -/

/-- A 4-gate inhomogeneous 64-variable R1CS circuit over `K192` committed under
`canonicalDeciderMosaicDesc` (`[(0, 8), (1, 8), (2, 8), (3, 8)]`):
- `mA, mB, mC, mD`: `2^8 = 256` `K192` entries each (`4` gates × `64` state wires, gate index `x ∈ {0,1}^2`
  in LSB coordinates `[0..1]`, state index `y = (y_0, y') ∈ {0,1}^6` in coordinates `[2..7]`!). -/
structure DeciderCircuit where
  mA : List K192
  mB : List K192
  mC : List K192
  mD : List K192
  lenA : mA.length = 256
  lenB : mB.length = 256
  lenC : mC.length = 256
  lenD : mD.length = 256

/-- Encode any `x : K192` into its canonical `24`-byte Wiedemann tower representation. -/
def encodeK192Tower (x : K192) : List UInt8 :=
  u64ToLeBytes (phiInv (x.val.getD 0 0)) ++
  u64ToLeBytes (phiInv (x.val.getD 1 0)) ++
  u64ToLeBytes (phiInv (x.val.getD 2 0))

theorem encodeK192Tower_length (x : K192) : (encodeK192Tower x).length = 24 := rfl

theorem mk3_of_k192 (x : K192) :
    K192.mk3 (x.val.getD 0 0) (x.val.getD 1 0) (x.val.getD 2 0) = x := by
  rcases x with ⟨l, hl⟩
  have hlen : l.length = 3 := hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | l⟩⟩⟩ <;> simp at hlen
  rfl

theorem leWordAt_append_mid (pre mid post : List UInt8) (hMid : mid.length = 8) :
    leWordAt (pre ++ mid ++ post) pre.length = leWordAt mid 0 := by
  have get_at : ∀ k : Nat, k < 8 → (pre ++ mid ++ post).getD (pre.length + k) 0 = mid.getD k 0 := by
    intro k hk
    rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega)]
  have g0 : (pre ++ mid ++ post).getD pre.length 0 = mid.getD 0 0 := by
    simpa using get_at 0 (by decide)
  unfold leWordAt
  simp only [Nat.zero_add]
  rw [g0, get_at 1 (by decide), get_at 2 (by decide), get_at 3 (by decide),
      get_at 4 (by decide), get_at 5 (by decide), get_at 6 (by decide), get_at 7 (by decide)]

theorem elemAt_encodeK192Tower (pre post : List UInt8) (x : K192) :
    elemAt (pre ++ encodeK192Tower x ++ post) pre.length = x := by
  let w0 := u64ToLeBytes (phiInv (x.val.getD 0 0))
  let w1 := u64ToLeBytes (phiInv (x.val.getD 1 0))
  let w2 := u64ToLeBytes (phiInv (x.val.getD 2 0))
  have e0 : pre ++ (w0 ++ w1 ++ w2) ++ post = pre ++ w0 ++ (w1 ++ w2 ++ post) := by simp [List.append_assoc]
  have e1 : pre ++ (w0 ++ w1 ++ w2) ++ post = (pre ++ w0) ++ w1 ++ (w2 ++ post) := by simp [List.append_assoc]
  have e2 : pre ++ (w0 ++ w1 ++ w2) ++ post = (pre ++ w0 ++ w1) ++ w2 ++ post := by simp [List.append_assoc]
  have l0 : (pre ++ w0).length = pre.length + 8 := by simp [w0, u64ToLeBytes_length]
  have l1 : (pre ++ w0 ++ w1).length = pre.length + 16 := by
    rw [List.length_append, l0, show w1.length = 8 from rfl]
  have r0 : leWordAt (pre ++ (w0 ++ w1 ++ w2) ++ post) pre.length = phiInv (x.val.getD 0 0) := by
    rw [e0, leWordAt_append_mid pre w0 _ rfl, leWordAt_u64ToLeBytes]
  have r1 : leWordAt (pre ++ (w0 ++ w1 ++ w2) ++ post) (pre.length + 8) = phiInv (x.val.getD 1 0) := by
    rw [e1, ← l0, leWordAt_append_mid (pre ++ w0) w1 _ rfl, leWordAt_u64ToLeBytes]
  have r2 : leWordAt (pre ++ (w0 ++ w1 ++ w2) ++ post) (pre.length + 16) = phiInv (x.val.getD 2 0) := by
    rw [e2, ← l1, leWordAt_append_mid (pre ++ w0 ++ w1) w2 _ rfl, leWordAt_u64ToLeBytes]
  change val3
      (leWordAt (pre ++ (w0 ++ w1 ++ w2) ++ post) pre.length)
      (leWordAt (pre ++ (w0 ++ w1 ++ w2) ++ post) (pre.length + 8))
      (leWordAt (pre ++ (w0 ++ w1 ++ w2) ++ post) (pre.length + 16)) = x
  rw [r0, r1, r2]
  unfold val3
  rw [phi_phiInv, phi_phiInv, phi_phiInv, mk3_of_k192]

/-- Assemble the 1,024-entry `MosaicPCS` global structure table `G_S` of `C`. -/
def DeciderCircuit.globalTable (C : DeciderCircuit) : List K192 :=
  assembleMosaicTable K192 canonicalDeciderMosaicDesc fun tid =>
    if tid == 0 then C.mA
    else if tid == 1 then C.mB
    else if tid == 2 then C.mC
    else C.mD

/-- Binary SHA-256 Merkle tree builder from leaf byte slices (`leaves.length = 2^depth`). -/
def buildMerkleLevels (leafDigests : List (List UInt8)) : Nat → List (List UInt8)
  | 0 => leafDigests
  | d + 1 =>
    let cur := buildMerkleLevels leafDigests d
    (pairsOfList cur).map fun (l, r) => Dsig.Sha256.sha256 (l ++ r)

def buildMerkleRootOfLeaves (leafPayloads : List (List UInt8)) (depth : Nat) : List UInt8 :=
  (buildMerkleLevels (leafPayloads.map Dsig.Sha256.sha256) depth).headD (List.replicate 32 0)

/-- Group a `4N`-element codeword into `N` 96-byte 4-tuple fiber payloads. -/
def quadFiberPayloads (cw : List K192) : List (List UInt8) :=
  (List.range (cw.length / 4)).map fun q =>
    encodeK192Tower (cw.getD (4 * q) zero) ++
    encodeK192Tower (cw.getD (4 * q + 1) zero) ++
    encodeK192Tower (cw.getD (4 * q + 2) zero) ++
    encodeK192Tower (cw.getD (4 * q + 3) zero)

/-- Group a `2N`-element codeword into `N` 48-byte pair fiber payloads. -/
def pairFiberPayloads (cw : List K192) : List (List UInt8) :=
  (List.range (cw.length / 2)).map fun j =>
    encodeK192Tower (cw.getD (2 * j) zero) ++
    encodeK192Tower (cw.getD (2 * j + 1) zero)

/-- Canonical `.mosvk` `gbf_structure_root` (`32` bytes) of `C` (`height = 12`, `4,096` 4-tuple leaves). -/
def DeciderCircuit.gbfRoot (C : DeciderCircuit) : List UInt8 :=
  buildMerkleRootOfLeaves (quadFiberPayloads (basefoldEncode 0 structTotalVars C.globalTable)) 12

/-- Canonical `.mosvk`-pinned 32-byte `decider_key_id` of `C`. -/
def DeciderCircuit.deciderKeyId (C : DeciderCircuit) : List UInt8 :=
  deriveDeciderKeyId expectedMosvkDescBytes C.gbfRoot

/-- Gate linear form evaluation $\overline{M}(g) = \sum_{u < 64} M[g + 4 \cdot u] \cdot z[u]$
(matching LSB gate coordinates `g ∈ {0, 1, 2, 3}` and state coordinates `u ∈ {0..63}`). -/
def evalGateLin (mat z : List K192) (g : Nat) : K192 :=
  (List.range 64).foldl
    (fun acc u => add acc (mul (mat.getD (g + 4 * u) zero) (z.getD u zero)))
    zero

/-- Inhomogeneous constant sum $\overline{K}(g) = \sum_{u < 64} M_D[g + 4 \cdot u]$ at gate `g`. -/
def evalGateConst (mD : List K192) (g : Nat) : K192 :=
  (List.range 64).foldl (fun acc u => add acc (mD.getD (g + 4 * u) zero)) zero

/-- Per-gate inhomogeneous R1CS defect $\Delta_g(z) = \overline{A}(g) \cdot \overline{B}(g) + \overline{C}(g) + \overline{K}(g)$. -/
def gateDefect (C : DeciderCircuit) (z : List K192) (g : Nat) : K192 :=
  add (mul (evalGateLin C.mA z g) (evalGateLin C.mB z g))
      (add (evalGateLin C.mC z g) (evalGateConst C.mD g))

/-- Computable boolean satisfaction predicate for `(C, frame, w)` via **Eq. (1)**
(`z = interleaveTables w (framePubTable frame)`). -/
def checkCircuitSatisfied (C : DeciderCircuit) (frame : List UInt8) (w : List K192) : Bool :=
  (frame.length == frameBytes) &&
  (w.length == 32) &&
  ((List.range 4).all fun g => decide (gateDefect C (interleaveTables w (framePubTable frame)) g = zero))

/-- Propositional circuit satisfaction relation `circuitSatisfied C frame w`. -/
def circuitSatisfied (C : DeciderCircuit) (frame : List UInt8) (w : List K192) : Prop :=
  checkCircuitSatisfied C frame w = true

/-! ### Explicit Soundness Error Accounting & Substantive Acceptance Theorem -/

/-- The 4-entry multilinear gate-defect table $[\Delta_0(z), \Delta_1(z), \Delta_2(z), \Delta_3(z)]$. -/
def gateDefectTable (C : DeciderCircuit) (frame : List UInt8) (w : List K192) : List K192 :=
  let z := interleaveTables w (framePubTable frame)
  (List.range 4).map (gateDefect C z)

/-- Whenever `¬ circuitSatisfied C frame w` (for valid lengths `frame.length = 256, w.length = 32`),
at least one gate `g < 4` has `gateDefect C z g ≠ zero`! -/
theorem not_circuitSatisfied_exists_nonzero_gate (C : DeciderCircuit)
    (frame : List UInt8) (w : List K192)
    (hFrame : frame.length = frameBytes) (hW : w.length = 32)
    (hUnsat : ¬ circuitSatisfied C frame w) :
    ∃ g < 4, (gateDefectTable C frame w).getD g zero ≠ zero := by
  unfold circuitSatisfied checkCircuitSatisfied at hUnsat
  simp only [hFrame, beq_self_eq_true, hW, Bool.true_and, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Classical.not_forall] at hUnsat
  obtain ⟨g, hg, hNe⟩ := hUnsat
  refine ⟨g, hg, ?_⟩
  unfold gateDefectTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg,
      Option.map_some, Option.getD_some]
  exact hNe

/-- Degree-3 combiner defect polynomial $D(\gamma) = (v_A - \tilde{A}) + \gamma (v_B - \tilde{B}) + \gamma^2 (v_C - \tilde{C}) + \gamma^3 (v_K - \tilde{K})$:
if any of $(v_A, v_B, v_C, v_K)$ disagrees with the true multilinear gate projections
$(\tilde{A}(r_x), \tilde{B}(r_x), \tilde{C}(r_x), \tilde{K}(r_x))$, then at most **`3` elements**
$\gamma \in K192$ out of `|K192| = 2^192` cause $D(\gamma) = 0$! -/
theorem combinerGamma_badChallenges_le_three
    (vA vB vC vK trueA trueB trueC trueK : K192)
    (hDisagree : vA ≠ trueA ∨ vB ≠ trueB ∨ vC ≠ trueC ∨ vK ≠ trueK) :
    let p : UniPoly K192 := ⟨[sub vA trueA, sub vB trueB, sub vC trueC, sub vK trueK]⟩
    (K192.elems.filter fun γ => decide (p.eval γ = zero)).length ≤ 3 ∧
    K192.elems.length = 2 ^ 192 := by
  intro p
  have hNz : ∃ c ∈ p.coeffs, c ≠ zero := by
    rcases hDisagree with h | h | h | h
    · exact ⟨sub vA trueA, List.mem_cons_self, fun h0 => h (eq_of_sub_eq_zero h0)⟩
    · exact ⟨sub vB trueB, List.mem_cons_of_mem _ List.mem_cons_self, fun h0 => h (eq_of_sub_eq_zero h0)⟩
    · exact ⟨sub vC trueC, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
             fun h0 => h (eq_of_sub_eq_zero h0)⟩
    · exact ⟨sub vK trueK,
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
             fun h0 => h (eq_of_sub_eq_zero h0)⟩
  exact ⟨schwartzZippel_roots_le_deg 3 p K192.elems K192.nodup_elems (Nat.le_refl 4) hNz,
         K192.length_elems⟩

/-- The exact leaf commitment for the 32-word assignment, before any challenges. -/
def assignmentRoot (w : List K192) : List UInt8 :=
  buildMerkleRootOfLeaves (pairFiberPayloads (basefoldEncode 0 pubWitVars w)) 8

def gateProjections (C : DeciderCircuit) (z rx : List K192) : Projections :=
  let atRows := fun f => mleEvalPoly ((List.range 4).map f) rx
  ⟨atRows (evalGateLin C.mA z), atRows (evalGateLin C.mB z),
   atRows (evalGateLin C.mC z), atRows (evalGateConst C.mD)⟩

def matrixProjections (C : DeciderCircuit) (point : List K192) : Projections :=
  ⟨mleEvalPoly C.mA point, mleEvalPoly C.mB point,
   mleEvalPoly C.mC point, mleEvalPoly C.mD point⟩

/-- Coincidences, each at one challenge of the replayed transcript: a defect table that is not zero
vanishes at `tau`; the gate claims differ from the true ones and combine alike at `gamma`; the final
matrix values differ from the true ones and select alike at `rs`; or a sumcheck endpoint holds for
values that are not the ones it was run on. Each is a root of a nonzero polynomial of small degree
in that challenge (`combinerGamma_badChallenges_le_three` counts the second). -/
def Replay.coincidence (r : Replay) (C : DeciderCircuit)
    (frame : List UInt8) (w : List K192) : Prop :=
  let z := interleaveTables w (framePubTable frame)
  let gates := gateProjections C z r.rx
  let matrices := matrixProjections C r.matrixPoint
  let defects := gateDefectTable C frame w
  let weighted := mleEvalPoly defects r.tau
  ((∃ i < 4, defects.getD i zero ≠ zero) ∧ weighted = zero) ∨
  (weighted ≠ zero ∧ mul (eqPolyEval r.tau r.rx) gates.gate = r.outerClaim) ∨
  (r.gates ≠ gates ∧ r.gates.combine r.gamma = gates.combine r.gamma) ∨
  (r.gates.combine r.gamma ≠ gates.combine r.gamma ∧
    matrices.inner r.gamma (mleEvalPoly z (r.ry0 :: r.tailPoint)) = r.innerClaim) ∨
  (r.matrices ≠ matrices ∧ r.matrices.select r.rs = matrices.select r.rs)

/-- The final values in the proof are not the evaluations of the committed tables: the witness value
is not that of `w` at the fold point, or the selected matrix value is not that of the circuit's
matrices. This is no coincidence at a challenge. Excluding it is what the opened oracles, their
Merkle paths and the fold checks at the queried positions are for, and no theorem here does it yet:
`(replay p).queries p = true` is used in no proof. -/
def Replay.openingWrong (r : Replay) (C : DeciderCircuit) (w : List K192) : Prop :=
  r.witness ≠ mleEvalPoly w r.tailPoint ∨
  r.matrices.select r.rs ≠ (matrixProjections C r.matrixPoint).select r.rs

/-- The sumcheck half of acceptance, for a supplied assignment: when the replayed algebra holds,
the assignment satisfies the circuit, or the final values are not its evaluations, or one of the
challenges hit a coincidence. -/
theorem replay_satisfied_or_opening_wrong_or_coincidence (r : Replay) (C : DeciderCircuit)
    (frame : List UInt8) (w : List K192) (hf : frame.length = frameBytes)
    (hw : w.length = 32) (ok : r.algebra frame = true) :
    circuitSatisfied C frame w ∨ r.openingWrong C w ∨ r.coincidence C frame w := by
  by_cases sat : circuitSatisfied C frame w
  · exact .inl sat
  right
  by_cases he : r.witness = mleEvalPoly w r.tailPoint
  · by_cases hsel : r.matrices.select r.rs = (matrixProjections C r.matrixPoint).select r.rs
    · right
      unfold Replay.algebra at ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨outer, inner⟩ := ok
      unfold Replay.coincidence
      dsimp only
      let z := interleaveTables w (framePubTable frame)
      let g := gateProjections C z r.rx
      let m := matrixProjections C r.matrixPoint
      by_cases weight : mleEvalPoly (gateDefectTable C frame w) r.tau = zero
      · exact .inl ⟨not_circuitSatisfied_exists_nonzero_gate C frame w hf hw sat, weight⟩
      right
      by_cases hg : r.gates = g
      · rw [hg] at outer
        exact .inl ⟨weight, outer⟩
      right
      by_cases mix : r.gates.combine r.gamma = g.combine r.gamma
      · exact .inl ⟨hg, mix⟩
      right
      by_cases hm : r.matrices = m
      · rw [hm, he] at inner
        have hlen : w.length = (framePubTable frame).length := by
          simp [framePubTable, hw]
        left
        refine ⟨mix, ?_⟩
        rw [mleEvalPoly_interleave_eq1 _ _ _ _ hlen (by omega)]
        exact inner
      · exact .inr ⟨hm, hsel⟩
    · exact .inl (.inr hsel)
  · exact .inl (.inl he)

def KeyCollision (C : DeciderCircuit) (p : List UInt8) : Prop :=
  CollisionIn Dsig.Sha256.sha256
    [deciderKeyDomainBytes ++ (expectedMosvkDescBytes ++ C.gbfRoot),
     deciderKeyDomainBytes ++ (expectedMosvkDescBytes ++ (p.drop offGbfRoot).take 32)]

/-- Specification-level acceptance with a supplied opening of the initial
witness root. The key is fixed outside the proof. Every event is about
the *replayed* transcript, including its two equality challenges.
This lemma neither extracts an opening nor bounds `openingWrong`: the
query phase is a conjunct of the conclusion and is not used for it. -/
theorem decider_sound_binds_frame_and_mosvk
    {state proof opener p : List UInt8}
    (valid : ValidDecidedStateAccount state proof opener p)
    (C : DeciderCircuit) (pin : (state.drop 8).take 32 = C.deciderKeyId)
    (w : List K192) (hw : w.length = 32)
    (opened : (p.drop offWitRoot0).take 32 = assignmentRoot w) :
    let frame := (state.drop 136).take 256
    frame = p.take frameBytes ∧ p.length = payloadBytes ∧
    canonicalDescriptor p = true ∧ verifyBatchCommitments p = true ∧
    (replay p).algebra frame = true ∧ (replay p).queries p = true ∧
    (KeyCollision C p ∨
      ((p.drop offGbfRoot).take 32 = C.gbfRoot ∧
       (p.drop offWitRoot0).take 32 = assignmentRoot w ∧
       (circuitSatisfied C frame w ∨ (replay p).openingWrong C w ∨
         (replay p).coincidence C frame w))) := by
  intro frame
  have acc := valid.deciderSound
  unfold deciderAcceptsPayload at acc
  by_cases bad : p.length != payloadBytes
  · rw [ite_eq_left bad] at acc
    contradiction
  rw [ite_eq_right bad] at acc
  have len : p.length = payloadBytes := by simpa using bad
  simp only [Bool.and_eq_true] at acc
  obtain ⟨⟨⟨desc, alg⟩, batches⟩, queries⟩ := acc
  have f : frame = p.take frameBytes := valid.frameEq
  rw [f]
  refine ⟨rfl, len, desc, batches, alg, queries, ?_⟩
  have hk := pin.symm.trans valid.keyIdEq
  have hd : (p.drop offMosvkDesc).take mosvkDescBytesLen = expectedMosvkDescBytes :=
    beq_iff_eq.mp desc
  unfold DeciderCircuit.deciderKeyId payloadDeciderKeyId at hk
  rw [hd] at hk
  rcases deriveDeciderKeyId_eq_or_collisionIn
      canonicalDeciderMosaicDesc_valid.2.1 canonicalDeciderMosaicDesc_valid.2.1 hk with h | h
  · have hf : (p.take frameBytes).length = frameBytes := by
      rw [List.length_take, len]
      decide
    exact .inr ⟨h.2.symm, opened, replay_satisfied_or_opening_wrong_or_coincidence _ C _ w hf hw alg⟩
  · exact .inl h

/-- No valid account for an assignment that does not satisfy the circuit, when the final values
are its evaluations and no challenge hit a coincidence. That the final values are its evaluations
is a premise here, not something the account gives. -/
#tooth decider_unsatisfied_opening_rejected_tooth :
    ∀ {state proof opener p : List UInt8} (C : DeciderCircuit) (w : List K192),
      (state.drop 8).take 32 = C.deciderKeyId →
      w.length = 32 → (p.drop offWitRoot0).take 32 = assignmentRoot w →
      ¬ KeyCollision C p →
      ¬ (replay p).openingWrong C w →
      ¬ (replay p).coincidence C ((state.drop 136).take 256) w →
      ¬ circuitSatisfied C ((state.drop 136).take 256) w →
      ¬ ValidDecidedStateAccount state proof opener p := by
  intro state proof opener p C w pin hw opened nc nw ne ns valid
  obtain ⟨_, _, _, _, _, _, conclusion⟩ :=
    decider_sound_binds_frame_and_mosvk valid C pin w hw opened
  rcases conclusion with coll | ⟨_, _, sat | wrong | co⟩
  · exact nc coll
  · exact ns sat
  · exact nw wrong
  · exact ne co

/-! ## Examples and account invariants -/

/-- Non-zero frame-word weight $\alpha_i = \mathrm{val3}(i + 1, 1, 0) \neq 0$ for each of the 32
`RootPublicFrame` words $i \in \{0..31\}$. -/
def frameWeight (i : Nat) : K192 :=
  val3 (UInt64.ofNat (i + 1)) 1 0

/-- Test fixture. Row zero uses every frame word. The remaining rows test
chained witness values with public words 4, 8 and 12. This example admits
a witness for every frame. It does not check a ledger transition. -/
def canonicalSettlementDemoCircuit : DeciderCircuit where
  mA := (List.range 256).map fun idx =>
    let g := idx % 4
    let u := idx / 4
    if g == 0 then
      if u == 0 then one
      else if u % 2 == 1 then frameWeight (u / 2)
      else zero
    else
      if u == 2 * (2 * g + 1) then one
      else if u == 2 * (4 * g) + 1 then one
      else zero
  mB := (List.range 256).map fun idx =>
    let g := idx % 4
    let u := idx / 4
    if g == 0 then (if u == 2 then one else zero)
    else (if u == 2 * (2 * g + 2) then one else zero)
  mC := (List.range 256).map fun idx =>
    let g := idx % 4
    let u := idx / 4
    if g == 0 then (if u == 4 then one else zero)
    else (if u == 2 * (2 * g + 3) then one else zero)
  mD := (List.range 256).map fun idx =>
    let u := idx / 4
    if u == 0 then one else zero
  lenA := List.length_map .. |>.trans (List.length_range (n := 256))
  lenB := List.length_map .. |>.trans (List.length_range (n := 256))
  lenC := List.length_map .. |>.trans (List.length_range (n := 256))
  lenD := List.length_map .. |>.trans (List.length_range (n := 256))

/-- Synthesize a canonical satisfying 32-element `K192` witness `w` for `canonicalSettlementDemoCircuit`
on any 256-byte `RootPublicFrame`. -/
def synthesizeCanonicalWitness (frame : List UInt8) : List K192 :=
  let xPub := framePubTable frame
  let frameLin := (List.range 32).foldl
    (fun acc i => add acc (mul (frameWeight i) (xPub.getD i zero)))
    zero
  let w0 := add one frameLin
  let w7 := add one (xPub.getD 12 zero)
  let w5 := add w7 (add one (xPub.getD 8 zero))
  (List.range 32).map fun k =>
    if k == 0 then w0
    else if k == 1 then one
    else if k == 3 then add w5 (add one (xPub.getD 4 zero))
    else if k == 4 then one
    else if k == 5 then w5
    else if k == 6 then one
    else if k == 7 then w7
    else if k == 8 then one
    else zero

def sampleRootPublicFrame : List UInt8 :=
  (List.range 32).flatMap fun i => u64ToLeBytes ((0x5353513200000001 : UInt64) + UInt64.ofNat i)

theorem sampleRootPublicFrame_length : sampleRootPublicFrame.length = frameBytes := by
  decide +kernel

/-- **Inhabited Circuit Satisfaction Witness (`canonicalSettlementDemoCircuit_sat_sample`)**:
`synthesizeCanonicalWitness sampleRootPublicFrame` satisfies `canonicalSettlementDemoCircuit` on
`sampleRootPublicFrame`! -/
theorem canonicalSettlementDemoCircuit_sat_sample :
    circuitSatisfied canonicalSettlementDemoCircuit sampleRootPublicFrame
      (synthesizeCanonicalWitness sampleRootPublicFrame) := by
  show checkCircuitSatisfied canonicalSettlementDemoCircuit sampleRootPublicFrame
    (synthesizeCanonicalWitness sampleRootPublicFrame) = true
  decide +kernel

/-- Row zero has constant one and both B and C vanish on the zero witness. -/
#tooth decider_zero_witness_forgery_impossible_tooth :
    ∀ (frame : List UInt8),
      ¬ circuitSatisfied canonicalSettlementDemoCircuit frame (List.replicate 32 zero) := by
  intro frame hSat
  unfold circuitSatisfied checkCircuitSatisfied at hSat
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hSat
  obtain ⟨⟨hFLen, _⟩, hGates⟩ := hSat
  have hG0 := hGates 0 (by decide)
  -- At gate 0 with w = replicate 32 zero: z[2*i] = 0 for all i, so evalGateLin mB z 0 = 0 and evalGateLin mC z 0 = 0,
  -- while evalGateConst mD 0 = 1!
  have hZEven : ∀ i < 32, (interleaveTables (List.replicate 32 (zero : K192)) (framePubTable frame)).getD (2 * i) zero = zero := by
    have hXLen : (framePubTable frame).length = 32 := by simp [framePubTable]
    clear hG0 hGates hFLen
    generalize framePubTable frame = xs at hXLen
    have gen : ∀ (n : Nat) (ys : List K192), ys.length = n →
        ∀ i < n, (interleaveTables (List.replicate n (zero : K192)) ys).getD (2 * i) zero = zero := by
      intro n
      induction n with
      | zero => intro _ _ _ hi; omega
      | succ m ih =>
        intro ys hYL i hi
        cases ys with
        | nil => simp at hYL
        | cons y tl =>
          simp only [List.length_cons, Nat.succ.injEq] at hYL
          cases i with
          | zero => rfl
          | succ i' =>
            show (zero :: y :: interleaveTables (List.replicate m zero) tl).getD (2 * i' + 2) zero = zero
            exact ih tl hYL i' (by omega)
    exact gen 32 xs hXLen
  have hB0 : evalGateLin canonicalSettlementDemoCircuit.mB
      (interleaveTables (List.replicate 32 zero) (framePubTable frame)) 0 = zero := by
    unfold evalGateLin
    have hTerms : ∀ u ∈ List.range 64,
        mul (canonicalSettlementDemoCircuit.mB.getD (0 + 4 * u) zero)
            ((interleaveTables (List.replicate 32 zero) (framePubTable frame)).getD u zero) = zero := by
      intro u hu
      have huLt : u < 64 := List.mem_range.mp hu
      by_cases hu2 : u = 2
      · subst hu2
        have hz2 := hZEven 1 (by decide)
        simp only [Nat.mul_one] at hz2
        rw [hz2, LawfulCommRing.mul_zero]
      · have hM0 : canonicalSettlementDemoCircuit.mB.getD (0 + 4 * u) zero = zero := by
          unfold canonicalSettlementDemoCircuit
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
          simp [Nat.mul_mod_right, show (4 * u) / 4 = u by omega, hu2]
        rw [hM0, zero_mul]
    clear hZEven hG0 hGates hFLen
    generalize interleaveTables (List.replicate 32 zero) (framePubTable frame) = z at hTerms
    have fold_zero : ∀ (l : List Nat),
        (∀ u ∈ l, mul (canonicalSettlementDemoCircuit.mB.getD (0 + 4 * u) zero) (z.getD u zero) = zero) →
        l.foldl (fun acc u => add acc (mul (canonicalSettlementDemoCircuit.mB.getD (0 + 4 * u) zero) (z.getD u zero))) zero = zero := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldl_cons, hl x List.mem_cons_self, add_zero]
        exact ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    exact fold_zero (List.range 64) hTerms
  have hC0 : evalGateLin canonicalSettlementDemoCircuit.mC
      (interleaveTables (List.replicate 32 zero) (framePubTable frame)) 0 = zero := by
    unfold evalGateLin
    have hTerms : ∀ u ∈ List.range 64,
        mul (canonicalSettlementDemoCircuit.mC.getD (0 + 4 * u) zero)
            ((interleaveTables (List.replicate 32 zero) (framePubTable frame)).getD u zero) = zero := by
      intro u hu
      have huLt : u < 64 := List.mem_range.mp hu
      by_cases hu4 : u = 4
      · subst hu4
        have hz4 := hZEven 2 (by decide)
        rw [hz4, LawfulCommRing.mul_zero]
      · have hM0 : canonicalSettlementDemoCircuit.mC.getD (0 + 4 * u) zero = zero := by
          unfold canonicalSettlementDemoCircuit
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
          simp [Nat.mul_mod_right, show (4 * u) / 4 = u by omega, hu4]
        rw [hM0, zero_mul]
    clear hZEven hG0 hGates hFLen hB0
    generalize interleaveTables (List.replicate 32 zero) (framePubTable frame) = z at hTerms
    have fold_zero : ∀ (l : List Nat),
        (∀ u ∈ l, mul (canonicalSettlementDemoCircuit.mC.getD (0 + 4 * u) zero) (z.getD u zero) = zero) →
        l.foldl (fun acc u => add acc (mul (canonicalSettlementDemoCircuit.mC.getD (0 + 4 * u) zero) (z.getD u zero))) zero = zero := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldl_cons, hl x List.mem_cons_self, add_zero]
        exact ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    exact fold_zero (List.range 64) hTerms
  have hK0 : evalGateConst canonicalSettlementDemoCircuit.mD 0 = one := by
    decide +kernel
  unfold gateDefect at hG0
  rw [hB0, hC0, hK0, LawfulCommRing.mul_zero, zero_add, zero_add] at hG0
  exact absurd hG0 (by decide +kernel)

/-- **`#tooth` — In-Flight Cranked State Accounts (`status ∈ {3, 4, 5}`) Are Unconditionally Rejected
(`decider_half_cranked_rejected_tooth`)**:
Any in-flight cranked state account (`status = 3, 4, 5`) is rejected by `ValidDecidedStateAccount`
(and by `OP_SETTLE`, `OP_ESCAPE_FROZEN`, and `TAKE_DECIDER`). -/
#tooth decider_half_cranked_rejected_tooth :
    ∀ {stateBytes proofPubkey openerPubkey payload : List UInt8},
      leWordAt stateBytes 0 ∈ ([3, 4, 5] : List UInt64) →
      ¬ ValidDecidedStateAccount stateBytes proofPubkey openerPubkey payload := by
  intro stateBytes proofPubkey openerPubkey payload hMem hValid
  rw [hValid.statusTwo] at hMem
  simp at hMem

/-- **`#tooth` — Non-Zero Guard Bytes at `[392..448)` Are Unconditionally Rejected
(`decider_nonzero_guard_rejected_tooth`)**. -/
#tooth decider_nonzero_guard_rejected_tooth :
    ∀ {stateBytes proofPubkey openerPubkey payload : List UInt8},
      (stateBytes.drop 392).take 56 ≠ List.replicate 56 0 →
      ¬ ValidDecidedStateAccount stateBytes proofPubkey openerPubkey payload := by
  intro _ _ _ _ hDirty hValid
  exact hDirty hValid.guardZeros

/-- **`#tooth` — Mismatched `.mosvk` `decider_key_id` Is Unconditionally Rejected
(`decider_wrong_mosvk_key_rejected_tooth`)**. -/
#tooth decider_wrong_mosvk_key_rejected_tooth :
    ∀ {stateBytes proofPubkey openerPubkey payload : List UInt8} (pinnedKeyId : List UInt8),
      ValidDecidedStateAccount stateBytes proofPubkey openerPubkey payload →
      payloadDeciderKeyId payload ≠ pinnedKeyId →
      (stateBytes.drop 8).take 32 ≠ pinnedKeyId := by
  intro _ _ _ _ pinnedKeyId hValid hNe hEq
  exact hNe (hValid.keyIdEq.symm.trans hEq)

/-- Construct the canonical 448-byte `SSQBDEC1` state account written by `decider.so` upon
completing Crank 3 (`status = 5 -> status = 2`). -/
def buildDecidedStateAccount (proofPubkey openerPubkey payload : List UInt8) : List UInt8 :=
  u64ToLeBytes 2 ++
  payloadDeciderKeyId payload ++
  proofPubkey ++
  payloadHeaderSha256 payload ++
  openerPubkey ++
  payload.take 256 ++
  List.replicate 56 0

private theorem drop_take_mid (pre mid post : List UInt8) :
    ((pre ++ mid ++ post).drop pre.length).take mid.length = mid := by
  rw [List.append_assoc, List.drop_left, List.take_left]

/-- Any accepted `SSQBDEC1` payload produces a valid 448-byte `ValidDecidedStateAccount`. -/
theorem buildDecidedStateAccount_valid {proofPubkey openerPubkey payload : List UInt8}
    (hAcc : deciderAcceptsPayload payload = true)
    (hProofKey : proofPubkey.length = 32)
    (hOpenerKey : openerPubkey.length = 32) :
    ValidDecidedStateAccount
      (buildDecidedStateAccount proofPubkey openerPubkey payload)
      proofPubkey openerPubkey payload := by
  have hPayLen : payload.length = payloadBytes := by
    unfold deciderAcceptsPayload at hAcc
    by_cases hNe : payload.length != payloadBytes
    · rw [ite_eq_left hNe] at hAcc; cases hAcc
    · revert hNe; cases payload.length == payloadBytes <;> simp_all
  have hKeyLen : (payloadDeciderKeyId payload).length = 32 := SolanaLift.Refine.sha256_length _
  have hShaLen : (payloadHeaderSha256 payload).length = 32 := SolanaLift.Refine.sha256_length _
  have hFrameLen : (payload.take 256).length = 256 := by rw [List.length_take, hPayLen]; decide
  let s := buildDecidedStateAccount proofPubkey openerPubkey payload
  change ValidDecidedStateAccount s proofPubkey openerPubkey payload
  have hsDef : s = u64ToLeBytes 2 ++ payloadDeciderKeyId payload ++ proofPubkey ++
      payloadHeaderSha256 payload ++ openerPubkey ++ payload.take 256 ++ List.replicate 56 0 := rfl
  refine
    { stateLen := by
        simp [hsDef, u64ToLeBytes_length, hKeyLen, hProofKey, hShaLen, hOpenerKey, hFrameLen, stateAccountBytes]
      statusTwo := by
        have e : s = ([] : List UInt8) ++ u64ToLeBytes 2 ++
            (payloadDeciderKeyId payload ++ proofPubkey ++ payloadHeaderSha256 payload ++
             openerPubkey ++ payload.take 256 ++ List.replicate 56 0) := by simp [hsDef, List.append_assoc]
        rw [e, show (0 : Nat) = ([] : List UInt8).length from rfl,
            leWordAt_append_mid [] (u64ToLeBytes 2) _ rfl, leWordAt_u64ToLeBytes]
      keyIdEq := by
        have e : s = u64ToLeBytes 2 ++ payloadDeciderKeyId payload ++
            (proofPubkey ++ payloadHeaderSha256 payload ++ openerPubkey ++
             payload.take 256 ++ List.replicate 56 0) := by simp [hsDef, List.append_assoc]
        rw [e, show (8 : Nat) = (u64ToLeBytes 2).length from rfl, ← hKeyLen, drop_take_mid]
      proofAcctEq := by
        have e : s = (u64ToLeBytes 2 ++ payloadDeciderKeyId payload) ++ proofPubkey ++
            (payloadHeaderSha256 payload ++ openerPubkey ++ payload.take 256 ++ List.replicate 56 0) := by
          simp [hsDef, List.append_assoc]
        have hPre : (u64ToLeBytes 2 ++ payloadDeciderKeyId payload).length = 40 := by
          simp [u64ToLeBytes_length, hKeyLen]
        rw [e, ← hPre, ← hProofKey, drop_take_mid]
      digestEq := by
        have e : s = (u64ToLeBytes 2 ++ payloadDeciderKeyId payload ++ proofPubkey) ++ payloadHeaderSha256 payload ++
            (openerPubkey ++ payload.take 256 ++ List.replicate 56 0) := by simp [hsDef, List.append_assoc]
        have hPre : (u64ToLeBytes 2 ++ payloadDeciderKeyId payload ++ proofPubkey).length = 72 := by
          simp [u64ToLeBytes_length, hKeyLen, hProofKey]
        rw [e, ← hPre, ← hShaLen, drop_take_mid]
      openerEq := by
        have e : s = (u64ToLeBytes 2 ++ payloadDeciderKeyId payload ++ proofPubkey ++ payloadHeaderSha256 payload) ++
            openerPubkey ++ (payload.take 256 ++ List.replicate 56 0) := by simp [hsDef, List.append_assoc]
        have hPre : (u64ToLeBytes 2 ++ payloadDeciderKeyId payload ++ proofPubkey ++ payloadHeaderSha256 payload).length = 104 := by
          simp [u64ToLeBytes_length, hKeyLen, hProofKey, hShaLen]
        rw [e, ← hPre, ← hOpenerKey, drop_take_mid]
      frameEq := by
        let pre136 := u64ToLeBytes 2 ++ payloadDeciderKeyId payload ++ proofPubkey ++
            payloadHeaderSha256 payload ++ openerPubkey
        have hPre : pre136.length = 136 := by
          simp [pre136, u64ToLeBytes_length, hKeyLen, hProofKey, hShaLen, hOpenerKey]
        have hDT := drop_take_mid pre136 (payload.take 256) (List.replicate 56 0)
        rw [hPre, hFrameLen] at hDT
        simpa [hsDef, pre136, List.append_assoc] using hDT
      guardZeros := by
        let pre392 := u64ToLeBytes 2 ++ payloadDeciderKeyId payload ++ proofPubkey ++
            payloadHeaderSha256 payload ++ openerPubkey ++ payload.take 256
        have hPre : pre392.length = 392 := by
          simp [pre392, u64ToLeBytes_length, hKeyLen, hProofKey, hShaLen, hOpenerKey, hFrameLen]
        have hDT := drop_take_mid pre392 (List.replicate 56 (0 : UInt8)) []
        rw [hPre, show (List.replicate 56 (0 : UInt8)).length = 56 from rfl, List.append_nil] at hDT
        simpa [hsDef, pre392, List.append_assoc] using hDT
      deciderSound := hAcc }

/-! ## Axiom Audits -/

#assert_std_axioms
  decider_functions_checked
  decider_entry_straight
  decider_build_is
  decider_accepts_exec
  decider_require_inv
  eq3F_inv
  xor3F_spec
  copy3F_spec
  decider_prod_exec
  decider_takeF_spec
  decider_stepF_spec
  climb_eq_merkleClimbSha256
  decider_pathF_spec
  phi_phiInv
  leWordAt_u64ToLeBytes
  framePubTable_inj
  canonicalDeciderMosaicDesc_valid
  deriveDeciderKeyId_eq_or_collisionIn
  mleEvalPoly_interleave_eq1
  eq1K192_eq_one_add_add
  eqPolyEval_boolPoint_indicator
  sumcheckRoundStep_poly_consistency
  deg3SumcheckStep_poly_consistency
  twWordsTable_halving_recurrence
  basefoldEncode_fold1_step
  basefoldEncode_foldMany_eval
  decider_120bit_unique_decoding_query_bound
  decider_120bit_cwyz26_proximity_bound
  combinerGamma_badChallenges_le_three
  replay_satisfied_or_opening_wrong_or_coincidence
  decider_sound_binds_frame_and_mosvk
  decider_unsatisfied_opening_rejected_tooth
  canonicalSettlementDemoCircuit_sat_sample
  decider_zero_witness_forgery_impossible_tooth
  decider_half_cranked_rejected_tooth
  decider_nonzero_guard_rejected_tooth
  decider_wrong_mosvk_key_rejected_tooth
  buildDecidedStateAccount_valid

end SolanaLift.Decider
