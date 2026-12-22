-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Path.ReadBackHeaders
import SolanaLift.Refine.RunSyscalls

/-!
# SPL Token's CloseAccount in the deployed bytecode

The symbolic executor follows CloseAccount (tag 9) of the mainnet `spl_token.so` on the runtime's mapped input in under
130 units: it tests the instruction's tag, the closing account's state, native tag, amount and close authority, compares
the authority's address, adds the account's lamports to the destination's and clears 48 bytes of the closing account's
record: its owner, lamports and data length.

* `closeConds`, `closeCell`: the path's branch conditions and the input it leaves, written out, for an account that is
  wrapped SOL or not (`native`) and has a close authority or not (`alt`).
* `closeCheck`: runs the executor on a program for one shape of input and compares, a computation; `ClosePath` is what it
  establishes (`closePath_of_check`). It holds of `programs/spl_token.so` on the shapes `SolanaClosePath` lists.
* `close_run`: for a program with that certificate, `Svm.bpfExecute` of the instruction closes the account and pays the
  destination, at any invocation depth.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Decompile SolanaLift.Refine SolanaLift.CutRun

set_option autoImplicit false

/-- Which CloseAccount. -/
structure CloseKind where
  /-- The account is wrapped SOL, so it may hold a balance. -/
  native : Bool
  /-- The account has a close authority, which signs. -/
  alt : Bool
  deriving DecidableEq, Repr

/-- The first word of the incinerator's address: an account it owns takes another path. -/
def incinerator : UInt64 := 6922371884362248960

def branch64 (c : JmpCond) (a b : Sym.E) (taken : Bool) : Sym.Cond := .jcc false c a b taken

/-- The path's conditions: the instruction's data is at `ix`, the authority's record at `h₂`; the closing account's data
starts at 96. -/
def closeConds (k : CloseKind) (h₂ ix : Nat) : List Sym.Cond :=
  [branch64 .eq (.rd .b1 ix) (.k 255) false, branch64 .sgt (.rd .b1 ix) (.k 11) false, branch64 .sgt (.rd .b1 ix) (.k 6) true,
    branch64 .eq (.rd .b1 ix) (.k 7) false, branch64 .eq (.rd .b1 ix) (.k 8) false, branch64 .ne (.rd .b1 ix) (.k 9) false,
    branch64 .gt (.rd .b1 204) (.k 2) false, branch64 .eq (.rd .b1 204) (.k 0) false,
    branch64 .eq (.rd .b1 205) (.k 1) k.native, branch64 .eq (.rd .b1 225) (.k 1) k.alt,
    branch64 .eq (.rd .b8 128) (.k incinerator) false, branch64 .ne (.rd .b8 128) (.k 0) true] ++
  (if k.native then [] else [branch64 .ne (.rd .b8 160) (.k 0) false]) ++
  (List.range 4).map fun i => branch64 .ne (.rd .b8 ((if k.alt then 229 else 128) + 8 * i)) (.rd .b8 (h₂ + 8 + 8 * i)) false

/-- Byte `p` of the input the path leaves, the destination's record at `h₁`. -/
def closeCell (cx : Sym.Ctx) (h₁ p : Nat) : Sym.E :=
  if 48 ≤ p ∧ p < 96 then .k 0
  else if h₁ + 72 ≤ p ∧ p < h₁ + 80 then
    .bsel (p - (h₁ + 72)) (.alu false false .add (.rd .b8 (h₁ + 72)) (.rd .b8 80))
  else Sym.inputByte cx p

/-- The executor's context: the memory and log syscalls, no sysvars. -/
def closeCtx (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape) (known : List (Nat × UInt8)) : Sym.Ctx :=
  runCtx image prog sh known [] memLogSymKeys

/-- **What is certified of a program on one shape of input.** -/
structure ClosePath (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape) (known : List (Nat × UInt8)) (k : CloseKind)
    (n h₁ h₂ ix units : Nat) : Prop where
  ok : sh.ok n = true
  slots : prog.insns.size = prog.numSlots
  run : ∃ fuel hints rest final conds,
    Sym.run (closeCtx image prog sh known) none (fun _ => false) units fuel (runSt prog sh []) hints [] =
        .ok (.exit final, rest, conds) ∧
      (∀ c ∈ conds, c ∈ closeConds k h₂ ix) ∧ final.regs[0]! = .k 0 ∧ final.used = units ∧
      ∀ i, i < sh.regions.size → ∀ j, j < (sh.regions[i]!).size →
        final.cell (closeCtx image prog sh known) (rgnAt i) j = closeCell (closeCtx image prog sh known) h₁ ((sh.regions[i]!).off + j)

/-- The check of an executor's result in a given context. The context is an argument, so it is built once. -/
def closeResult (cx : Sym.Ctx) (sh : RunShape) (k : CloseKind) (h₁ h₂ ix units : Nat) : Except String (Sym.Out × List Bool × List Sym.Cond) → Bool
  | .ok (.exit final, _, conds) =>
    conds.all (fun c => decide (c ∈ closeConds k h₂ ix)) && decide (final.regs[0]! = .k 0) && decide (final.used = units) &&
      (List.range sh.regions.size).all fun i =>
        let r := sh.regions[i]!
        (List.range r.size).all fun j => decide (final.cell cx (rgnAt i) j = closeCell cx h₁ (r.off + j))
  | _ => false

/-- The certificate's check: run the executor and compare. -/
def closeCheck (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape) (known : List (Nat × UInt8)) (k : CloseKind)
    (n h₁ h₂ ix units fuel : Nat) (hints : List Bool) : Bool :=
  sh.ok n && decide (prog.insns.size = prog.numSlots) &&
  (fun cx => closeResult cx sh k h₁ h₂ ix units (Sym.run cx none (fun _ => false) units fuel (runSt prog sh []) hints []))
    (closeCtx image prog sh known)

theorem closePath_of_check {image : LoadedElf} {prog : VerifiedProgram} {sh : RunShape} {known : List (Nat × UInt8)} {k : CloseKind}
    {n h₁ h₂ ix units fuel : Nat} {hints : List Bool} (h : closeCheck image prog sh known k n h₁ h₂ ix units fuel hints = true) :
    ClosePath image prog sh known k n h₁ h₂ ix units := by
  unfold closeCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have h := h.2
  simp only at h
  unfold closeResult at h
  split at h
  · rename_i final rest conds e
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
    exact ⟨fuel, hints, rest, final, conds, e, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-! ## What the path leaves -/

/-- The input space after the path. -/
def closedSpace (L : ByteArray) (h₁ : Nat) : ByteArray :=
  ⟨(Array.range L.size).map fun p =>
    if 48 ≤ p ∧ p < 96 then 0
    else if h₁ + 72 ≤ p ∧ p < h₁ + 80 then
      (Svm.Bytes.u64le (readU64LE L (h₁ + 72) + readU64LE L 80).toNat).get! (p - (h₁ + 72))
    else L.get! p⟩

theorem closedSpace_size (L : ByteArray) (h₁ : Nat) : (closedSpace L h₁).size = L.size := by
  show ((Array.range L.size).map _).size = _
  rw [Array.size_map, Array.size_range]

theorem closedSpace_get (L : ByteArray) (h₁ p : Nat) (hp : p < L.size) : (closedSpace L h₁).get! p =
    if 48 ≤ p ∧ p < 96 then 0
    else if h₁ + 72 ≤ p ∧ p < h₁ + 80 then
      (Svm.Bytes.u64le (readU64LE L (h₁ + 72) + readU64LE L 80).toNat).get! (p - (h₁ + 72))
    else L.get! p := by
  simp only [closedSpace, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rw [Array.getElem?_range]
  simp [hp]

theorem sel_byte (v : UInt64) (i : Nat) (hi : i < 8) :
    ((v >>> (8 * i).toUInt64) &&& 255).toUInt8 = (Svm.Bytes.u64le v.toNat).get! i := by
  rw [u64le_get _ _ hi]
  apply UInt8.toNat_inj.mp
  have m : ∀ x : Nat, x &&& 255 = x % 256 := fun x => Nat.and_two_pow_sub_one_eq_mod x 8
  have s : (8 * i).toUInt64.toNat = 8 * i := by
    show (UInt64.ofNat (8 * i)).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, s, Nat.mod_eq_of_lt (show 8 * i < 64 by omega),
    show (255 : UInt64).toNat = 255 from rfl, m, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat', Nat.pow_mul]

theorem closeCell_eval {known : List (Nat × UInt8)} {L : ByteArray} (hk : ∀ j v, Sym.lookup known j = some v → L.get! j = v)
    {cx : Sym.Ctx} (hcx : cx.known = known) {ρ : Sym.Env} (hρ : ρ.input = L) (h₁ p : Nat) (hp : p < L.size) :
    ((closeCell cx h₁ p).eval ρ).toUInt8 = (closedSpace L h₁).get! p := by
  rw [closedSpace_get L h₁ p hp]
  unfold closeCell
  split
  · rfl
  · split
    · rename_i h
      rw [← sel_byte _ _ (by omega)]
      show (((Sym.evalAlu ρ.ver false false .add (readU64LE ρ.input (h₁ + 72)) (readU64LE ρ.input 80)).getD 0 >>> _) &&& 255).toUInt8 = _
      rw [hρ]; rfl
    · exact inputByte_eval hk cx hcx ρ hρ p

/-- `inputAt_final` for a context without sysvars. -/
theorem inputAt_close {image : LoadedElf} {prog : VerifiedProgram} {sh : RunShape}
    {known : List (Nat × UInt8)} {ρ : Sym.Env} {c0 : Int} {final : Sym.St}
    {out : VmState} (rel : Sym.Rel (closeCtx image prog sh known) ρ c0 final out)
    {n : Nat} (hok : sh.ok n = true) {i : Nat} (hi : i < sh.regions.size) :
    (inputAt out.mem i).data = finalBytes (closeCtx image prog sh known) final ρ (sh.regions[i]).size i ∧
      (inputAt out.mem i).writable = (sh.regions[i]).writable := by
  obtain ⟨-, hoff, hw, -, -⟩ := ok_parts hok
  by_cases h0 : i = 0
  · subst h0
    have hf : sh.first = sh.regions[0] := by
      unfold RunShape.first
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    have hr := rel.input
    refine ⟨ba_ext ?_ (fun j hj => ?_), ?_⟩
    · rw [finalBytes_size, inputAt_zero, hr.size]; simp [closeCtx, runCtx, hf]
    · have hj' : j < sh.regions[0].size := by
        rw [inputAt_zero, hr.size] at hj; simpa [closeCtx, runCtx, hf] using hj
      rw [finalBytes_get _ _ _ 0 hj', inputAt_zero, hr.bytes j (by simpa [closeCtx, runCtx, hf] using hj')]
      rfl
    · rw [inputAt_zero, hr.writable, ← hf, hw]
  · have hi' : i - 1 < sh.rest.size := by simp [RunShape.rest]; omega
    have hcx : i - 1 < (closeCtx image prog sh known).ext.size := by simpa [closeCtx, runCtx] using hi'
    have hr := rel.ext (i - 1) hcx
    have hx : (closeCtx image prog sh known).ext[i - 1]! =
        ⟨inputBase + sh.rest[i - 1].off.toUInt64, sh.rest[i - 1].size, sh.rest[i - 1].writable⟩ := by
      rw [getElem!_pos (closeCtx image prog sh known).ext (i - 1) hcx]
      simp [closeCtx, runCtx]
    have hrest : sh.rest[i - 1] = sh.regions[i] := by
      simp only [RunShape.rest, Array.getElem_extract]
      congr 1; omega
    have hat : inputAt out.mem i = out.mem.extRegions[i - 1]! := by
      unfold inputAt; rw [if_neg h0]
    rw [hx] at hr
    have hrg : rgnAt i = .ext (i - 1) := by unfold rgnAt; rw [if_neg h0]
    refine ⟨ba_ext ?_ (fun j hj => ?_), ?_⟩
    · rw [finalBytes_size, hat, hr.size, hrest]
    · have hj' : j < sh.regions[i].size := by rw [hat, hr.size, hrest] at hj; exact hj
      rw [finalBytes_get _ _ _ i hj', hat, hr.bytes j (by rw [hrest]; exact hj'), hrg]
    · rw [hat, hr.writable, hrest]

/-! ## The conditions, from the bytes of the input -/

/-- What the input holds when the path is the one taken. -/
structure CloseBytes (k : CloseKind) (L : ByteArray) (h₂ ix : Nat) : Prop where
  tag : L.get! ix = 9
  state : L.get! 204 = 1
  native : (L.get! 205 = 1) ↔ k.native = true
  alt : (L.get! 225 = 1) ↔ k.alt = true
  empty : k.native = false → readU64LE L 160 = 0
  owner : readU64LE L 128 ≠ incinerator ∧ readU64LE L 128 ≠ 0
  auth : ∀ i, i < 4 → readU64LE L ((if k.alt then 229 else 128) + 8 * i) = readU64LE L (h₂ + 8 + 8 * i)

theorem closeConds_hold {k : CloseKind} {L : ByteArray} {h₂ ix : Nat} (h : CloseBytes k L h₂ ix) {ρ : Sym.Env} (hρ : ρ.input = L) :
    ∀ c ∈ closeConds k h₂ ix, c.holds ρ := by
  have r1 : ∀ o, (Sym.E.rd .b1 o).eval ρ = (L.get! o).toUInt64 := fun o => by rw [← hρ]; rfl
  have r8 : ∀ o, (Sym.E.rd .b8 o).eval ρ = readU64LE L o := fun o => by rw [← hρ]; rfl
  have one : ∀ x : UInt8, (x.toUInt64 = 1) ↔ x = 1 := fun x =>
    ⟨fun e => by have := congrArg UInt64.toUInt8 e; simpa using this, fun e => by rw [e]; rfl⟩
  have hold : ∀ c a b t, (branch64 c a b t).holds ρ ↔ evalJcc64 c (a.eval ρ) (b.eval ρ) = t := fun _ _ _ _ => Iff.rfl
  have kv : ∀ v, (Sym.E.k v).eval ρ = v := fun _ => rfl
  intro c hc
  simp only [closeConds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hc
  rcases hc with (hc | hc) | ⟨i, hi, rfl⟩
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [hold]
    all_goals simp only [r1, r8, kv, h.tag, h.state]
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · show ((L.get! 205).toUInt64 == 1) = _
      rw [Bool.eq_iff_iff, beq_iff_eq, one, h.native]
    · show ((L.get! 225).toUInt64 == 1) = _
      rw [Bool.eq_iff_iff, beq_iff_eq, one, h.alt]
    · show (_ == _) = false
      exact beq_eq_false_iff_ne.2 h.owner.1
    · show (_ != _) = true
      exact bne_iff_ne.2 h.owner.2
  · split at hc
    · cases hc
    · rename_i n
      obtain rfl := List.mem_singleton.1 hc
      rw [hold, r8, kv, h.empty (by simpa using n)]; decide
  · rw [hold, r8, r8, h.auth i hi]
    show (_ != _) = false
    simp

/-! ## The instruction -/

variable {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey}

/-- The path leaves the closing account's record empty, the destination's with both balances, and every data byte and
the authority's record as they were. -/
theorem closed_left {L : ByteArray} {h₁ : Nat} (e₁ : recOff acc 1 = h₁)
    (R : ∀ i, i < instr.accounts.size → RecordAt L (recOff acc i) (instr.accounts.getD i default).isSigner (key i) (acc i))
    (count : instr.accounts.size = 3) (s₀ : (acc 0).data.size = 165)
    (fits : (acc 1).lamports + (acc 0).lamports < 2 ^ 64) : ClosedLeft acc L (closedSpace L h₁) := by
  have R0 := R 0 (by omega)
  have R1 := R 1 (by omega)
  have R2 := R 2 (by omega)
  have o0 : recOff acc 0 = 8 := rfl
  have o1 : recOff acc 1 = 10512 := by
    show 8 + (Layout.aligned (acc 0).data.size + 10336) = 10512
    rw [s₀]; rfl
  have o2 : 20848 ≤ recOff acc 2 := by
    rw [show recOff acc 2 = recOff acc 1 + (Layout.aligned (acc 1).data.size + 10336) from rfl, o1]; omega
  have f0 := R0.fits
  have f1 := R1.fits
  have f2 := R2.fits
  rw [e₁] at o1
  subst o1
  rw [e₁] at R1 f1
  rw [o0] at R0 f0
  have get := fun p hp => closedSpace_get L 10512 p hp
  have away : ∀ p, p < L.size → ¬ (48 ≤ p ∧ p < 96) → ¬ (10512 + 72 ≤ p ∧ p < 10512 + 80) → (closedSpace L 10512).get! p = L.get! p :=
    fun p hp a b => by rw [get p hp, ite_eq_right a, ite_eq_right b]
  have zero : ∀ p, 48 ≤ p → p < 96 → (closedSpace L 10512).get! p = 0 := fun p a b => by
    rw [get p (by omega), ite_eq_left ⟨a, b⟩]
  have zero8 : ∀ p, 48 ≤ p → p + 8 ≤ 96 → readU64LE (closedSpace L 10512) p = 0 := fun p a b => by
    rw [read64_congr (c := Svm.Bytes.u64le 0) (q := 0) fun x hx => by
      rw [zero _ (by omega) (by omega), Nat.zero_add, u64le_get _ _ hx, Nat.zero_div]; rfl]
    exact read64_u64le 0
  refine ⟨fun i hi => ?_, by rw [o0]; exact zero8 _ (by omega) (by omega), by rw [o0]; exact zero8 _ (by omega) (by omega),
    fun x hx => by rw [o0]; exact zero _ (by omega) (by omega), ?_, fun x hx nx => ?_, fun x hx => ?_⟩
  · have r := (R i (by omega))
    have sg : Seg (closedSpace L 10512) (recOff acc i + 88) (acc i).data := by
      refine ⟨by rw [closedSpace_size]; exact r.dataSeg.fits, fun x hx => ?_⟩
      rw [← r.dataSeg.get x hx]
      have fit := r.dataSeg.fits
      have : recOff acc i = 8 ∨ recOff acc i = 10512 ∨ 20848 ≤ recOff acc i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl e₁)
        · exact .inr (.inr o2)
      have lt : i = 0 → x < 165 := fun e => by subst e; rw [s₀] at hx; exact hx
      refine away _ (by omega) ?_ ?_
      · rcases this with h | h | h <;> omega
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · have := lt rfl; rw [o0]; omega
        · rw [e₁]; omega
        · omega
    exact sg.extract
  · rw [e₁, read64_congr (c := Svm.Bytes.u64le (readU64LE L (10512 + 72) + readU64LE L 80).toNat) (q := 0) fun x hx => by
      rw [get _ (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
        show 10512 + 72 + x - (10512 + 72) = 0 + x by omega]]
    have l0 : readU64LE L 80 = UInt64.ofNat (acc 0).lamports := R0.lamports
    have l1 : readU64LE L (10512 + 72) = UInt64.ofNat (acc 1).lamports := R1.lamports
    rw [read64_u64le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (UInt64.toNat_lt _), l0, l1,
      UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show (acc 1).lamports < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (acc 0).lamports < 2 ^ 64 by omega), Nat.mod_eq_of_lt fits]
  · rw [e₁]; exact away _ (by omega) (by omega) (by omega)
  · exact away _ (by omega) (by omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- **CloseAccount of a certified program is the close.** The program's certificate for the shape of this instruction's input
(`cert`, a computation), and an input whose bytes are the path's (`bytes`): `Svm.bpfExecute` charges the heap and the path's
units and leaves the closing account empty and the System program's, the destination with its lamports, every other account
as it was. It holds at any invocation depth: the path makes one `sol_memset_` and no other syscall. -/
theorem close_run (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
    (fm : Mapped env.features) {pk : Svm.Pubkey} (count : instr.accounts.size = 3) (prog : t.programKey? instr = some pk)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i))
    {k : CloseKind} {units : Nat}
    (cert : ClosePath rc.image rc.prog (leafShape (Shape.of (.ofFeatures env.features) t instr) (canChange t instr)
        (r2Of env.features (Shape.of (.ofFeatures env.features) t instr))) (Shape.of (.ofFeatures env.features) t instr).known k
      (Shape.of (.ofFeatures env.features) t instr).size (recOff acc 1) (recOff acc 2) (Shape.of (.ofFeatures env.features) t instr).ixOff units)
    (bytes : CloseBytes k (legacyBuf (.ofFeatures env.features) t instr pk) (recOff acc 2) (Shape.of (.ofFeatures env.features) t instr).ixOff)
    (s₀ : (acc 0).data.size = 165) (own : (acc 0).owner = pk) (notSystem : pk ≠ Svm.Pubkey.systemProgram)
    (w₀ : (instr.accounts.getD 0 default).isWritable = true) (w₁ : (instr.accounts.getD 1 default).isWritable = true)
    (some₀ : (acc 0).lamports ≠ 0) (sum : (acc 1).lamports + (acc 0).lamports < 2 ^ 64)
    (growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn) (lam₂ : (acc 2).lamports < 2 ^ 64)
    (big : ∀ i, i < instr.accounts.size → (acc i).data.size ≤ Svm.maxPermittedDataLength)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + units ≤ cu) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      ⟨closedTable t instr (acc 0) (acc 1), cu - Svm.heapCost env.heapSize - units, .ok ()⟩ := by
  have res : Resolves t instr := fun i hi _ => by
    rw [show (instr.accounts.getD i default).indexInTxn = idxOf instr i from rfl, hacc i hi, hkey i hi]
    exact ⟨rfl, rfl⟩
  have max3 : instr.accounts.size ≤ Svm.maxInstrAccounts := by rw [count]; decide
  obtain ⟨sr, ok, mo, addr, -, pre⟩ := serialize_mapped (.ofFeatures env.features) fm.vas fm.direct t instr pk max3 prog res
  have hpre : ∀ i, i < instr.accounts.size → sr.preLens.getD i 0 = (acc i).data.size := by
    intro i hi
    have ha := hacc i hi
    unfold idxOf at ha
    rw [pre i hi]
    simp only [legacyPreLen, fresh i hi, ha, Option.getD_some]
  have hsize : (legacyBuf (.ofFeatures env.features) t instr pk).size = (Shape.of (.ofFeatures env.features) t instr).size :=
    legacyBuf_size _ _ _ _
  have hknown := legacyBuf_known (.ofFeatures env.features) t instr pk max3 prog res
  have R : ∀ i, i < instr.accounts.size → RecordAt (legacyBuf (.ofFeatures env.features) t instr pk) (recOff acc i)
      (instr.accounts.getD i default).isSigner (key i) (acc i) := fun i hi => by
    refine records_at fresh hacc hkey ?_ i hi
    have sg := Seg.refl (legacyBuf (.ofFeatures env.features) t instr pk)
    exact sg.inl.inl.inl.inl
  have hr2 : r2Of env.features (Shape.of (.ofFeatures env.features) t instr) = UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0) := by
    rw [r2Of, addr, Shape.ixOff, legacyRecords_size', show 16 + recsSize (Shape.of (.ofFeatures env.features) t instr).accounts =
        8 + recsSize (posList t instr instr.accounts.size) + 8 by
          rw [show (Shape.of (.ofFeatures env.features) t instr).accounts = posList t instr instr.accounts.size from rfl]; omega]
  have left := closed_left (L := legacyBuf (.ofFeatures env.features) t instr pk) rfl R count s₀ sum
  have shOk := cert.ok
  rw [← hsize] at shOk
  generalize hS : Shape.of (.ofFeatures env.features) t instr = S at mo cert bytes hknown hr2 shOk
  generalize hL : legacyBuf (.ofFeatures env.features) t instr pk = L at mo bytes hknown R left shOk
  -- The run.
  obtain ⟨regs_, stack_, heap_, regions_⟩ : (leafShape S (canChange t instr) (r2Of env.features S)).regs =
      entryRegs (r2Of env.features S) ∧ (leafShape S (canChange t instr) (r2Of env.features S)).stack = 4096 ∧
      (leafShape S (canChange t instr) (r2Of env.features S)).heap = 32768 ∧
      (leafShape S (canChange t instr) (r2Of env.features S)).regions = S.mapped (canChange t instr) := ⟨rfl, rfl, rfl, rfl⟩
  generalize leafShape S (canChange t instr) (r2Of env.features S) = sh at cert shOk regs_ stack_ heap_ regions_
  let ρ := spaceEnv rc.prog L []
  let c : SyscallCfg := { vm := rc.prog.cfg, crypto := svmCrypto }
  obtain ⟨fuel, hints, rest, final, conds, ran, only, r0, used, cells⟩ := cert.run
  have hc0 : (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt = ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  obtain ⟨out, n, hn, rel⟩ := run_path_rel (sv := c.sysvars) cert.slots (sysOk_memLog c rfl) ran
    (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) shOk hknown (vars := []) (Sym.SvRel.nil rfl _ _)
    (by rw [hc0]; omega) (fun x hx => closeConds_hold bytes rfl x (only x hx))
  have hreg : sh.regions = (sr.inputRegions t instr).map regionShape := regions_.trans mo.shape.symm
  have hsz : sh.regions.size = (sr.inputRegions t instr).size := by rw [hreg, Array.size_map]
  have hin : (sr.inputRegions t instr).size = sr.regions.size := by simp [Svm.Serialized.inputRegions]
  have hri : ∀ i (h : i < sr.regions.size), sh.regions[i]'(by omega) = descShape sr.regions[i] := by
    intro i h
    have : sh.regions = sr.regions.map descShape := regions_.trans mo.shapes.symm
    simp only [this, Array.getElem_map]
  let B' := closedSpace L (recOff acc 1)
  let D : Nat → ByteArray := fun i => (leftRegion B' (sr.regions.getD i default)).data
  have within : ∀ r ∈ sh.regions, r.off + r.size ≤ L.size := (ok_parts shOk).2.2.2.2
  have exec := bpfExecute_of_space invoke env rc (Q := fun _ => True) (sysJ := memLogHandler c)
    (fun key => keyRel_memLog (c := c) rc.progRel.cfgRel rfl env.features invoke key) (fun _ _ _ _ _ => trivial) ok
    (mo.laid (Nat.le_of_lt (ok_parts shOk).2.2.2.1)) hreg mo.space (by rw [← hr2]; exact regs_)
    (by rw [stack_]; decide) (by rw [heap_]; exact heap) cu units hcu heapMax budget 0 D
    ⟨out, n + 0, hn 0, by
      show out.regs[0]! = 0
      rw [rel.regs 0 (by omega), r0]; rfl, cu_sub (by omega) (by omega) (by rw [rel.cu, hc0, used]), by
      rw [rel.next, ← hsz]
      have := ok_nonempty shOk
      show ((sh.rest.map _).size) + 1 = _
      rw [Array.size_map]
      simp only [RunShape.rest, Array.size_extract]
      omega, fun i hi => by
      have hi' : i < sh.regions.size := by omega
      obtain ⟨hd, hw⟩ := inputAt_close rel shOk hi'
      have mem := within _ (Array.getElem_mem hi')
      refine ⟨?_, ?_⟩
      · rw [hd]
        have er : (sr.regions.getD i default) = sr.regions[i]'(by omega) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
        have eo : (sh.regions[i]).off = (sr.regions[i]'(by omega)).vaddrOffset ∧ (sh.regions[i]).size = (sr.regions[i]'(by omega)).regionSz := by
          rw [hri i (by omega)]; exact ⟨rfl, rfl⟩
        show _ = B'.extract _ _
        rw [er, ← eo.1, ← eo.2]
        have bs : B'.size = L.size := closedSpace_size _ _
        refine ba_ext (by rw [finalBytes_size, ByteArray.size_extract, bs]; omega) fun j hj => ?_
        rw [finalBytes_size] at hj
        rw [finalBytes_get _ _ _ i hj, extract_get!' (by rw [bs]; exact mem) hj]
        have cell := cells i hi' j (by rw [getElem!_pos sh.regions i hi']; exact hj)
        rw [getElem!_pos sh.regions i hi'] at cell
        rw [cell]
        exact closeCell_eval hknown rfl rfl _ _ (by omega)
      · rw [hw]
        simp only [hreg, Array.getElem_map, regionShape]⟩
  rw [exec]
  -- The read-back.
  obtain ⟨pull, back⟩ := readBack_closed (.ofFeatures env.features) fm.vas fm.direct count prog fresh hacc hkey ok mo hpre R
    (closedSpace_size _ _) left own notSystem w₀ w₁ some₀ (by rw [s₀]; decide) growth lam₂ big
  have hw : (withData (sr.inputRegions t instr) D).map seen = (sr.regions.map (leftRegion B')).map seen := by
    apply Array.ext (by simp [withData, hin])
    intro i h1 h2
    have hi : i < sr.regions.size := by simpa using h2
    have hw := (inputRegions_get sr t instr i (by omega)).2.2.2
    simp only [Array.getElem_map, withData, Array.getElem_mapIdx, seen]
    rw [hw]
    show Svm.InputRegion.mk _ _ _ _ _ = Svm.InputRegion.mk _ _ _ _ _
    simp only [D, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  have p : Svm.pullAccounts sr.regions instr t (finMem (sr.inputRegions t instr) D t.resizeDelta) = t :=
    (pull_congr sr.regions instr t (a := finMem (sr.inputRegions t instr) D t.resizeDelta)
      (b := { Svm.Memory.empty with input := sr.regions.map (leftRegion B'), resizeDelta := t.resizeDelta }) rfl hw).trans pull
  unfold spaceReturn
  simp only [p, UInt64.toNat_zero, ne_eq, not_true_eq_false, ite_false, bufferAfter_congr sr hw]
  rw [back]; rfl

end SolanaLift.Path

#assert_std_axioms SolanaLift.Path.closePath_of_check SolanaLift.Path.closeConds_hold SolanaLift.Path.closeCell_eval
  SolanaLift.Path.inputAt_close SolanaLift.Path.closed_left SolanaLift.Path.close_run
