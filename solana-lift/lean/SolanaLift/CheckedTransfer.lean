import SolanaLift.CheckedRows
import SolanaLift.Accounts
import Trjitt.Decompile.CheckedInput

/-!
# SPL Token TransferChecked: the word rows run the mainnet bytecode

trjitt lifts the owner path of TransferChecked (tag 12) out of the mainnet
`spl_token.so`: 105 executed instructions become one guard on the serialized
input, two stores and one stack spill
(`Trjitt.Decompile.SplToken.transferCheckedGuard`, `transferChecked`,
`transferCheckedSpills`), with `CheckedCertificate.scenario` relating them to
`Sbpf.runFuel` for every input satisfying the guard. This file joins
`SolanaLift.Checked.checkedRows` to that statement.

* `CheckedSerialized` says which words of a serialized input buffer the
  circuit words are: the buffer holds a source, a mint, a destination and an
  authority, in that order, followed by the instruction.
* `checkedInput` turns `CheckedToken` and `CheckedSerialized` into trjitt's
  `CheckedInput`, hence `transferCheckedGuard`.
* `checked_executes`: for any certificate of the ELF, `runFuel` from the
  ELF entry halts with success, and the output buffer serializes the
  circuit's output images. The run also leaves the source balance in one
  stack slot; the statement is about the input region and r0.
* `checked_relation_executes` restates this for the registered relation.
-/

namespace SolanaLift.Checked
open Trjitt Trjitt.Sbpf Trjitt.Decompile
open Trjitt.Decompile.SplToken (CheckedLengths CheckedInput CheckedCertificate transferChecked
  transferChecked_untouched)
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound
open PanZk.Solana (leBytes)
open Transfer (leBytes_eq_map)
open Transfer (at! ImageAt bytesAt wordsBytes_read byte_of_read bytesAt_append wordBytes)

set_option autoImplicit false
set_option maxRecDepth 48000

/-! ## The serialized input -/

/-- Offset of the instruction data in a four-account input whose authority
    has `n` bytes of data: `Trjitt.Decompile.SplToken.CheckedLengths.ix`. -/
def checkedIx (n : UInt64) : Nat := Layout.aligned n.toNat + 41784

/-- The account record at header offset `h` of buffer `b` holds the mint image
    at circuit words `o ..< o + 21`. -/
structure MintAt (b : ByteArray) (h : Nat) (w : Nat → Word) (o : Nat) : Prop where
  lamports : readU64LE b (h + 72) = U (w o)
  data : ∀ i, i < 10 → readU64LE b (h + 88 + 8 * i) = U (w (o + 1 + i))
  /-- Data bytes 80 and 81. The bytes after them belong to the reallocation
      padding. -/
  tail : (readU64LE b (h + 168)).toBitVec &&& 0xffff#64 = w (o + 11)
  executable : (b.get! (h + 3)).toUInt64 = U (w (o + 12))
  owner : ∀ i, i < 4 → readU64LE b (h + 40 + 8 * i) = U (w (o + 13 + i))
  key : ∀ i, i < 4 → readU64LE b (h + 8 + 8 * i) = U (w (o + 17 + i))

/-- Buffer `b` is the aligned serialization of exactly a 165-byte source, an
    82-byte mint, a 165-byte destination and a signing authority with `n`
    data bytes, none a duplicate, followed by a TransferChecked instruction
    (tag, amount, decimals), and the circuit words at `s`, `m` and `d` are the
    three account images.

    Discharged by: the runtime half (`SolanaLift.Refine`), from
    `Svm.serializeParameters` on the transaction's instruction and accounts. -/
structure CheckedSerialized (n : UInt64) (b : ByteArray) (w : Nat → Word) (s m d : Nat) : Prop where
  size : checkedIx n + 10 ≤ b.size
  bounded : base.toNat + b.size < UInt64.size
  count : b.get! 0 = 4
  srcLen : readU64LE b 88 = 165
  mintMark : b.get! 10512 = 255
  mintLen : readU64LE b 10592 = 82
  dstMark : b.get! 20936 = 255
  dstLen : readU64LE b 21016 = 165
  authMark : b.get! 31440 = 255
  authLen : readU64LE b 31520 = n
  authLenWord : n = U (w authLenW)
  signer : b.get! 31441 = 1
  ixLen : 10 ≤ readU64LE b (checkedIx n - 8)
  tag : b.get! (checkedIx n) = 12
  amount : readU64LE b (checkedIx n + 1) = U (w amountW)
  decimals : (b.get! (checkedIx n + 9)).toUInt64 = U (w decimalsW)
  authKey : ∀ i, i < 4 → readU64LE b (31448 + 8 * i) = U (w (authW + i))
  src : ImageAt b 8 w s
  mint : MintAt b 10512 w m
  dst : ImageAt b 20936 w d

variable {n : UInt64} {b : ByteArray} {w : Nat → Word}

private theorem mintHeader_eq : (⟨165, 82, 165, n⟩ : CheckedLengths).mintHeader = 10512 := by
  simp [CheckedLengths.mintHeader, Layout.after, Layout.aligned, Layout.data, Layout.first]

private theorem dstHeader_eq : (⟨165, 82, 165, n⟩ : CheckedLengths).dstHeader = 20936 := by
  simp [CheckedLengths.dstHeader, CheckedLengths.mintHeader, Layout.after, Layout.aligned,
    Layout.data, Layout.first]

private theorem authHeader_eq : (⟨165, 82, 165, n⟩ : CheckedLengths).authHeader = 31440 := by
  simp [CheckedLengths.authHeader, CheckedLengths.dstHeader, CheckedLengths.mintHeader,
    Layout.after, Layout.aligned, Layout.data, Layout.first]

private theorem ix_eq : (⟨165, 82, 165, n⟩ : CheckedLengths).ix = checkedIx n := by
  simp [CheckedLengths.ix, CheckedLengths.authHeader, CheckedLengths.dstHeader,
    CheckedLengths.mintHeader, Layout.after, Layout.aligned, Layout.data, Layout.first, checkedIx]

private theorem byte_bits (x : UInt8) (j : Nat) (hj : j < 8) :
    (0xff#64).getLsbD j = true ∧ x.toUInt64.toBitVec.getLsbD j = x.toBitVec.getLsbD j := by
  have mask : ∀ j, j < 8 → (0xff#64).getLsbD j = true := by decide
  refine ⟨mask j hj, ?_⟩
  rw [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  simp only [show j < 64 by omega, decide_true, Bool.true_and]

/-- **The circuit's decision is trjitt's precondition.** -/
theorem checkedInput (tok : CheckedToken w) (ser : CheckedSerialized n b w srcW mintW dstW) :
    CheckedInput ⟨165, 82, 165, n⟩ b where
  size := by rw [ix_eq]; exact ser.size
  bounded := ser.bounded
  count := ser.count
  srcLen := ser.srcLen
  freshMint := by rw [mintHeader_eq]; exact ser.mintMark
  mintLen := by rw [mintHeader_eq]; exact ser.mintLen
  freshDst := by rw [dstHeader_eq]; exact ser.dstMark
  dstLen := by rw [dstHeader_eq]; exact ser.dstLen
  freshAuth := by rw [authHeader_eq]; exact ser.authMark
  authLen := by rw [authHeader_eq]; exact ser.authLen
  tokenSrc := rfl
  mintSize := rfl
  tokenDst := rfl
  ordinary := by
    intro eq
    have := ser.authLenWord
    rw [show (⟨165, 82, 165, n⟩ : CheckedLengths).owner = n from rfl] at eq
    rw [eq] at this
    exact tok.ordinary (U_inj this).symm
  ixLen := by rw [ix_eq]; exact ser.ixLen
  tag := by rw [ix_eq]; exact ser.tag
  initializedSrc := byte_of_mask b 200 4 32 _ _ 1 _ (by decide) (ser.src.data 13 (by decide))
    tok.srcState (by decide +kernel)
  initializedDst := by
    rw [dstHeader_eq]
    exact byte_of_mask b 21128 4 32 _ _ 1 _ (by decide) (ser.dst.data 13 (by decide))
      tok.dstState (by decide +kernel)
  mint := by
    rw [dstHeader_eq]
    have s := ser.src.data
    have d := ser.dst.data
    have m := tok.mint
    exact ⟨(s 0 (by decide)).trans ((congrArg U (m 0 (by decide))).trans (d 0 (by decide)).symm),
      (s 1 (by decide)).trans ((congrArg U (m 1 (by decide))).trans (d 1 (by decide)).symm),
      (s 2 (by decide)).trans ((congrArg U (m 2 (by decide))).trans (d 2 (by decide)).symm),
      (s 3 (by decide)).trans ((congrArg U (m 3 (by decide))).trans (d 3 (by decide)).symm)⟩
  mintKey := by
    rw [mintHeader_eq]
    have s := ser.src.data
    have k := ser.mint.key
    have m := tok.mintKey
    exact ⟨(k 0 (by decide)).trans ((congrArg U (m 0 (by decide))).trans (s 0 (by decide)).symm),
      (k 1 (by decide)).trans ((congrArg U (m 1 (by decide))).trans (s 1 (by decide)).symm),
      (k 2 (by decide)).trans ((congrArg U (m 2 (by decide))).trans (s 2 (by decide)).symm),
      (k 3 (by decide)).trans ((congrArg U (m 3 (by decide))).trans (s 3 (by decide)).symm)⟩
  mintInitialized := by
    rw [mintHeader_eq]
    exact byte_of_mask b 10640 5 40 _ _ 1 _ (by decide) (ser.mint.data 5 (by decide))
      tok.mintInitialized (by decide +kernel)
  decimals := by
    rw [ix_eq, mintHeader_eq]
    have e : w decimalsW = (b.get! (checkedIx n + 9)).toUInt64.toBitVec :=
      (congrArg UInt64.toBitVec ser.decimals).symm
    have dec := tok.decimals
    rw [e] at dec
    exact (byte_of_mask b 10640 4 32 _ _ (b.get! (checkedIx n + 9)) _ (by decide)
      (ser.mint.data 5 (by decide)) dec fun j hj => by
        rw [show 8 * 4 - 32 + j = j by omega]
        exact ⟨by decide, byte_bits _ j hj⟩).symm
  owner := by
    rw [authHeader_eq]
    have s := ser.src.data
    have a := ser.authKey
    have o := tok.owner
    exact ⟨(s 4 (by decide)).trans ((congrArg U (o 0 (by decide))).trans (a 0 (by decide)).symm),
      (s 5 (by decide)).trans ((congrArg U (o 1 (by decide))).trans (a 1 (by decide)).symm),
      (s 6 (by decide)).trans ((congrArg U (o 2 (by decide))).trans (a 2 (by decide)).symm),
      (s 7 (by decide)).trans ((congrArg U (o 3 (by decide))).trans (a 3 (by decide)).symm)⟩
  noDelegate := by
    have z : b.get! (168 + 0) = 0 := byte_of_mask b 168 0 0 _ _ 0 _ (by decide)
      (ser.src.data 9 (by decide)) (by simpa using tok.noDelegate) (by decide +kernel)
    show b.get! 168 ≠ 1
    rw [show (168 : Nat) = 168 + 0 from rfl, z]
    decide
  signer := by rw [authHeader_eq, show 31440 + 1 = 31441 from rfl, ser.signer]; decide
  nonNative := by
    have z : b.get! (200 + 5) = 0 := byte_of_mask b 200 5 32 _ _ 0 _ (by decide)
      (ser.src.data 13 (by decide)) tok.srcState (by decide +kernel)
    show b.get! 205 ≠ 1
    rw [show (205 : Nat) = 200 + 5 from rfl, z]
    decide
  positive := by
    rw [ix_eq, ser.amount]
    intro eq
    have := congrArg UInt64.toNat eq
    have pos := tok.positive
    rw [U_toNat] at this
    change (w amountW).toNat = 0 at this
    omega
  funds := by
    rw [ix_eq, ser.amount, show Layout.amountField Layout.first = 160 from rfl,
      ser.src.data 8 (by decide)]
    apply UInt64.le_iff_toNat_le.mpr
    have : (w (srcOutW + 9)).toNat + (w amountW).toNat = (w (srcW + 1 + 8)).toNat := tok.debit
    simp only [U_toNat]
    omega

#assert_std_axioms checkedInput

/-! ## The output records -/

/-- A token record whose reads other than the balance word are unchanged,
    whose balance word is the new image's and whose image words other than
    the balance are carried, holds the new image. -/
theorem imageAt_carry {b B : ByteArray} {h : Nat} {o o' : Nat} (img : ImageAt b h w o)
    (fr : ∀ j, j < 31 → j ≠ 9 → w (o' + j) = w (o + j))
    (read : ∀ p, h ≤ p → p + 8 ≤ h + 256 → (p + 8 ≤ h + 152 ∨ h + 160 ≤ p) →
      readU64LE B p = readU64LE b p)
    (get : B.get! (h + 3) = b.get! (h + 3))
    (bal : readU64LE B (h + 152) = U (w (o' + 9))) : ImageAt B h w o' where
  lamports := by
    rw [read _ (by omega) (by omega) (by omega), show o' = o' + 0 from rfl, fr 0 (by decide) (by decide)]
    exact img.lamports
  data i hi := by
    by_cases at8 : i = 8
    · subst at8
      rw [show h + 88 + 8 * 8 = h + 152 by omega, show o' + 1 + 8 = o' + 9 by omega]
      exact bal
    · rw [read _ (by omega) (by omega) (by omega), show o' + 1 + i = o' + (1 + i) by omega,
        fr (1 + i) (by omega) (by omega), show o + (1 + i) = o + 1 + i by omega]
      exact img.data i hi
  tail := by
    rw [read _ (by omega) (by omega) (by omega), fr 21 (by decide) (by decide)]
    exact img.tail
  executable := by
    rw [get, fr 22 (by decide) (by decide)]
    exact img.executable
  owner i hi := by
    rw [read _ (by omega) (by omega) (by omega), show o' + 23 + i = o' + (23 + i) by omega,
      fr (23 + i) (by omega) (by omega), show o + (23 + i) = o + 23 + i by omega]
    exact img.owner i hi
  key i hi := by
    rw [read _ (by omega) (by omega) (by omega), show o' + 27 + i = o' + (27 + i) by omega,
      fr (27 + i) (by omega) (by omega), show o + (27 + i) = o + 27 + i by omega]
    exact img.key i hi

/-- A mint record whose reads are unchanged holds the carried image. -/
theorem MintAt.carry {b B : ByteArray} {h : Nat} {o o' : Nat} (img : MintAt b h w o)
    (fr : ∀ j, j < 21 → w (o' + j) = w (o + j))
    (read : ∀ p, h ≤ p → p + 8 ≤ h + 176 → readU64LE B p = readU64LE b p)
    (get : B.get! (h + 3) = b.get! (h + 3)) : MintAt B h w o' where
  lamports := by
    rw [read _ (by omega) (by omega), show o' = o' + 0 from rfl, fr 0 (by decide)]
    exact img.lamports
  data i hi := by
    rw [read _ (by omega) (by omega), show o' + 1 + i = o' + (1 + i) by omega,
      fr (1 + i) (by omega), show o + (1 + i) = o + 1 + i by omega]
    exact img.data i hi
  tail := by
    rw [read _ (by omega) (by omega), fr 11 (by decide)]
    exact img.tail
  executable := by
    rw [get, fr 12 (by decide)]
    exact img.executable
  owner i hi := by
    rw [read _ (by omega) (by omega), show o' + 13 + i = o' + (13 + i) by omega,
      fr (13 + i) (by omega), show o + (13 + i) = o + 13 + i by omega]
    exact img.owner i hi
  key i hi := by
    rw [read _ (by omega) (by omega), show o' + 17 + i = o' + (17 + i) by omega,
      fr (17 + i) (by omega), show o + (17 + i) = o + 17 + i by omega]
    exact img.key i hi

set_option maxHeartbeats 1600000 in
/-- **A satisfied circuit and the real bytecode agree.** For any certificate
    of the ELF (the loader and verifier accept it, the entry is 225 and the
    105 relocated words are those trjitt lifted) and any serialized input
    holding the circuit's pre-state images, the reference machine halts with
    success after 105 instructions, returns zero, and leaves the input buffer
    with the two balance words replaced by the circuit's: it serializes the
    circuit's post-state images, the mint unchanged, and every byte outside
    the two balance words is unchanged.

    `c` is discharged by `Trjitt.Decompile.SplToken.certifyChecked` on the
    program bytes, an executable check. `ser` is the runtime's serialization. -/
theorem checked_executes {elf : ByteArray} (c : CheckedCertificate elf) (tok : CheckedToken w)
    (ser : CheckedSerialized n b w srcW mintW dstW) (sys : SyscallHandler) (cu : Int64) (fuel : Nat)
    (budget : 105 ≤ cu.toInt) (r2 : UInt64 := 0) :
    ∃ out, runFuel c.prog sys (fuel + 105) (MainnetBench.scenarioVm c.image c.prog b cu r2) =
        .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu = cu - 105 ∧
      out.mem.input.data =
        write64 (write64 b 160 (U (w (srcOutW + 9)))) 21088 (U (w (dstOutW + 9))) ∧
      CheckedSerialized n out.mem.input.data w srcOutW mintOutW dstOutW ∧
      ∀ j, ¬within64 160 j → ¬within64 21088 j → out.mem.input.data.get! j = b.get! j := by
  have input := checkedInput tok ser
  have run := c.scenario input.guard sys cu fuel budget r2
  have stores : (transferChecked b 0x200001000 r2).data =
      write64 (write64 b 160 (readU64LE b 160 - U (w amountW))) 21088
        (readU64LE b 21088 + U (w amountW)) := by
    simpa only [dstHeader_eq, ix_eq, ser.amount, Layout.amountField, Layout.data, Layout.first,
      Nat.reduceAdd] using input.balances 0x200001000 r2
  have size := ser.size
  unfold checkedIx at size
  have debit : readU64LE b 160 - U (w amountW) = U (w (srcOutW + 9)) := by
    rw [ser.src.data 8 (by decide), U_sub]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have : (w (srcOutW + 9)).toNat + (w amountW).toNat = (w (srcW + 1 + 8)).toNat := tok.debit
    rw [BitVec.toNat_sub]
    have lt := (w (srcW + 1 + 8)).isLt
    omega
  have credit : readU64LE b 21088 + U (w amountW) = U (w (dstOutW + 9)) := by
    rw [ser.dst.data 8 (by decide), U_add]
    exact congrArg U tok.credit.symm
  rw [debit, credit] at stores
  refine ⟨_, run, rfl, rfl, stores, ?_, ?_⟩
  · change CheckedSerialized n (transferChecked b 0x200001000 r2).data w srcOutW mintOutW dstOutW
    rw [stores]
    refine {
      size := by rw [write64_size, write64_size]; exact ser.size
      bounded := by rw [write64_size, write64_size]; exact ser.bounded
      count := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.count
      srcLen := by rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.srcLen
      mintMark := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.mintMark
      mintLen := by rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.mintLen
      dstMark := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.dstMark
      dstLen := by rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.dstLen
      authMark := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.authMark
      authLen := by rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.authLen
      authLenWord := ser.authLenWord
      signer := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.signer
      ixLen := by
        rw [read_after _ _ _ _ (by unfold checkedIx; omega) (by unfold checkedIx; omega)]
        exact ser.ixLen
      tag := by
        rw [get_after _ _ _ _ (by unfold checkedIx; omega) (by unfold checkedIx; omega)]
        exact ser.tag
      amount := by
        rw [read_after _ _ _ _ (by unfold checkedIx; omega) (by unfold checkedIx; omega)]
        exact ser.amount
      decimals := by
        rw [get_after _ _ _ _ (by unfold checkedIx; omega) (by unfold checkedIx; omega)]
        exact ser.decimals
      authKey := fun i hi => by
        rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.authKey i hi
      src := imageAt_carry ser.src (fun j hj ne => by simpa only [Nat.zero_add] using tok.srcFrame j hj ne)
        (fun p lo hi ap => read_after _ _ _ _ (by omega) (by omega))
        (get_after _ _ _ _ (by omega) (by omega))
        (read_debit _ _ _ (by omega) (by omega))
      mint := ser.mint.carry tok.mintFrame
        (fun p lo hi => read_after _ _ _ _ (by omega) (by omega))
        (get_after _ _ _ _ (by omega) (by omega))
      dst := imageAt_carry ser.dst tok.dstFrame
        (fun p lo hi ap => read_after _ _ _ _ (by omega) (by omega))
        (get_after _ _ _ _ (by omega) (by omega))
        (read_credit _ _ _ (by omega)) }
  · intro j hs hd
    change (transferChecked b 0x200001000 r2).data.get! j = b.get! j
    exact transferChecked_untouched b _ _ j hs hd

#assert_std_axioms checked_executes

/-! ## The registered relation -/

/-- The word trace a state and its published words stand for. -/
def checkedView (state pub : List Word) (i : Nat) : Word :=
  if i < 83 then at! state i else at! pub (i - 83)

/-- Buffer `b` serializes the three images of `state` and the instruction of
    `pub`, with an authority of `n` data bytes. -/
def CheckedInputs (n : UInt64) (b : ByteArray) (state pub : List Word) : Prop :=
  CheckedSerialized n b (checkedView state pub) srcW mintW dstW

theorem MintAt.congr {b : ByteArray} {h : Nat} {w v : Nat → Word} {o p : Nat}
    (same : ∀ j, j < 21 → v (p + j) = w (o + j)) (img : MintAt b h w o) : MintAt b h v p where
  lamports := by rw [show p = p + 0 from rfl, same 0 (by decide)]; exact img.lamports
  data i hi := by
    rw [show p + 1 + i = p + (1 + i) by omega, same (1 + i) (by omega),
      show o + (1 + i) = o + 1 + i by omega]
    exact img.data i hi
  tail := by rw [same 11 (by decide)]; exact img.tail
  executable := by rw [same 12 (by decide)]; exact img.executable
  owner i hi := by
    rw [show p + 13 + i = p + (13 + i) by omega, same (13 + i) (by omega),
      show o + (13 + i) = o + 13 + i by omega]
    exact img.owner i hi
  key i hi := by
    rw [show p + 17 + i = p + (17 + i) by omega, same (17 + i) (by omega),
      show o + (17 + i) = o + 17 + i by omega]
    exact img.key i hi

theorem CheckedSerialized.congr {w v : Nat → Word} {s m d s' m' d' : Nat}
    (src : ∀ j, j < 31 → v (s' + j) = w (s + j)) (mint : ∀ j, j < 21 → v (m' + j) = w (m + j))
    (dst : ∀ j, j < 31 → v (d' + j) = w (d + j))
    (pub : ∀ j, j < 7 → v (83 + j) = w (83 + j)) (ser : CheckedSerialized n b w s m d) :
    CheckedSerialized n b v s' m' d' where
  size := ser.size
  bounded := ser.bounded
  count := ser.count
  srcLen := ser.srcLen
  mintMark := ser.mintMark
  mintLen := ser.mintLen
  dstMark := ser.dstMark
  dstLen := ser.dstLen
  authMark := ser.authMark
  authLen := ser.authLen
  authLenWord := by rw [show (89 : Nat) = 83 + 6 from rfl, pub 6 (by decide)]; exact ser.authLenWord
  signer := ser.signer
  ixLen := ser.ixLen
  tag := ser.tag
  amount := by rw [show (83 : Nat) = 83 + 0 from rfl, pub 0 (by decide)]; exact ser.amount
  decimals := by rw [show (84 : Nat) = 83 + 1 from rfl, pub 1 (by decide)]; exact ser.decimals
  authKey i hi := by
    rw [show 85 + i = 83 + (2 + i) by omega, pub (2 + i) (by omega),
      show 83 + (2 + i) = 85 + i by omega]
    exact ser.authKey i hi
  src := ser.src.congr src
  mint := ser.mint.congr mint
  dst := ser.dst.congr dst

private theorem view_in (w : Nat → Word) (i : Nat) (hi : i < 90) :
    checkedView (checkedPorts.stateIn.map w) (checkedPorts.pub.map w) i = w i := by
  unfold checkedView
  by_cases lt : i < 83
  · rw [ite_eq_left lt]
    exact stateIn_at w i lt
  · rw [ite_eq_right lt, pub_at w (i - 83) (by omega)]
    congr 1
    omega

private theorem view_out (w : Nat → Word) (i : Nat) (hi : i < 90) :
    checkedView (checkedPorts.stateOut.map w) (checkedPorts.pub.map w) i =
      if i < 83 then w (94 + i) else w i := by
  unfold checkedView
  by_cases lt : i < 83
  · rw [ite_eq_left lt, ite_eq_left lt]
    exact stateOut_at w i lt
  · rw [ite_eq_right lt, ite_eq_right lt, pub_at w (i - 83) (by omega)]
    congr 1
    omega

/-- In a step of the registered relation, the owner words of all three
    account images are the SPL Token program id. -/
theorem checked_relation_program {s x t : List Word} (rel : Relation checkedStep checkedPorts s x t)
    (i : Nat) (hi : i < 4) :
    checkedView s x (srcW + 23 + i) = Transfer.programWord i ∧
    checkedView s x (mintW + 13 + i) = Transfer.programWord i ∧
    checkedView s x (dstW + 23 + i) = Transfer.programWord i := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := checkedRows_sound sat.1
  rw [view_in w _ (by omega), view_in w _ (by omega), view_in w _ (by omega)]
  exact ⟨tok.srcImage.program i hi, tok.mintImage.program i hi, tok.dstImage.program i hi⟩

/-- In a step of the registered relation, all three account images hold lamports. -/
theorem checked_relation_live {s x t : List Word} (rel : Relation checkedStep checkedPorts s x t) :
    1 ≤ (checkedView s x srcW).toNat ∧ 1 ≤ (checkedView s x mintW).toNat ∧
      1 ≤ (checkedView s x dstW).toNat := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := checkedRows_sound sat.1
  rw [view_in w _ (by omega), view_in w _ (by omega), view_in w _ (by omega)]
  exact ⟨tok.srcImage.live, tok.mintImage.live, tok.dstImage.live⟩

/-- **The registered relation is execution of the mainnet bytecode.** For
    every state `s`, published words `x` and successor `t` in the relation
    of the emitted circuit, every certificate of the program bytes and every
    serialized input holding `s` and `x`: the reference machine run from the
    ELF entry halts with success after 105 instructions, returns zero, and
    its input buffer is the one it received with the two balance words of
    `t` stored at offsets 160 and 21088, which holds `t` and `x`. -/
theorem checked_relation_executes {s x t : List Word} (rel : Relation checkedStep checkedPorts s x t)
    {elf : ByteArray} (c : CheckedCertificate elf) {n : UInt64} {b : ByteArray}
    (ser : CheckedInputs n b s x)
    (sys : SyscallHandler) (cu : Int64) (fuel : Nat) (budget : 105 ≤ cu.toInt)
    (r2 : UInt64 := 0) :
    ∃ out, runFuel c.prog sys (fuel + 105) (MainnetBench.scenarioVm c.image c.prog b cu r2) =
        .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu = cu - 105 ∧
      out.mem.input.data =
        write64 (write64 b 160 (U (checkedView t x 9))) 21088 (U (checkedView t x 61)) ∧
      CheckedInputs n out.mem.input.data t x ∧
      ∀ j, ¬within64 160 j → ¬within64 21088 j → out.mem.input.data.get! j = b.get! j := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := checkedRows_sound sat.1
  have pre : CheckedSerialized n b w srcW mintW dstW :=
    CheckedSerialized.congr (fun j hj => (view_in w (0 + j) (by omega)).symm)
      (fun j hj => (view_in w (31 + j) (by omega)).symm)
      (fun j hj => (view_in w (52 + j) (by omega)).symm)
      (fun j hj => (view_in w (83 + j) (by omega)).symm) ser
  obtain ⟨out, run, r0, left, stores, post, frame⟩ := checked_executes c tok pre sys cu fuel budget r2
  refine ⟨out, run, r0, left, ?_, ?_, frame⟩
  · rw [stores, view_out w 9 (by decide), view_out w 61 (by decide)]
    rfl
  exact CheckedSerialized.congr
    (fun j hj => by rw [view_out w (0 + j) (by omega), ite_eq_left (by omega), Nat.zero_add])
    (fun j hj => by
      rw [view_out w (31 + j) (by omega), ite_eq_left (by omega)]
      congr 1
      omega)
    (fun j hj => by
      rw [view_out w (52 + j) (by omega), ite_eq_left (by omega)]
      congr 1
      omega)
    (fun j hj => by rw [view_out w (83 + j) (by omega), ite_eq_right (by omega)]) post

/-- **What the path does to the buffer, whatever regions it is cut into.** A step of the
    registered relation on a serialized input meets the lifted path's precondition, and the
    path's final buffer is the input with the two balance words of `t` stored. -/
theorem checked_path {s x t : List Word} (rel : Relation checkedStep checkedPorts s x t)
    {elf : ByteArray} (c : CheckedCertificate elf) {n : UInt64} {b : ByteArray}
    (ser : CheckedInputs n b s x) :
    CheckedInput ⟨165, 82, 165, n⟩ b ∧ ∀ r2, (transferChecked b 0x200001000 r2).data =
      write64 (write64 b 160 (U (checkedView t x 9))) 21088 (U (checkedView t x 61)) := by
  have input : CheckedInput ⟨165, 82, 165, n⟩ b := by
    obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
    exact checkedInput (checkedRows_sound sat.1)
      (CheckedSerialized.congr (fun j hj => (view_in w (0 + j) (by omega)).symm)
        (fun j hj => (view_in w (31 + j) (by omega)).symm)
        (fun j hj => (view_in w (52 + j) (by omega)).symm)
        (fun j hj => (view_in w (83 + j) (by omega)).symm) ser)
  refine ⟨input, fun r2 => ?_⟩
  obtain ⟨out, run, -, -, stores, -, -⟩ :=
    checked_relation_executes rel c ser defaultSyscallHandler 105 0 (by decide) r2
  have run' := c.scenario input.guard defaultSyscallHandler 105 0 (by decide) r2
  have e := (StepOutcome.halt.inj (run'.symm.trans run)).2
  rw [← e] at stores
  exact stores

#assert_std_axioms checked_relation_executes checked_relation_program checked_relation_live checked_path

/-! ## The decoded mint account is the serialized mint record -/

/-- The two tail bytes: the masked word keeps the two bytes it was read with. -/
theorem tail2_read (b : ByteArray) (p : Nat) (x : Word)
    (h : (readU64LE b p).toBitVec &&& 0xffff#64 = x) :
    leBytes 2 x.toNat = bytesAt b p 2 := by
  unfold bytesAt
  rw [leBytes_eq_map]
  apply List.map_congr_left
  intro k hk
  have hk := List.mem_range.1 hk
  rw [← byte_of_read b p k (by omega)]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, ← h]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and]
    have lt : j + 8 * k < 16 := by omega
    rw [show (readU64LE b p).toNat = (readU64LE b p).toBitVec.toNat from rfl]
    have mask : ∀ i, i < 16 → (0xffff#64).getLsbD i = true := by decide
    rw [← BitVec.getLsbD, ← BitVec.getLsbD, BitVec.getLsbD_and, mask _ lt, Bool.and_true]
  · simp [hj]

/-- **The decoded mint account is the serialized mint record.** -/
theorem MintAt.account {b : ByteArray} {h : Nat} {o : Nat} (img : MintAt b h w o) :
    mintAddress w o = bytesAt b (h + 8) 32 ∧
    (mintAccount w o).owner = bytesAt b (h + 40) 32 ∧
    (mintAccount w o).lamports = readU64LE b (h + 72) ∧
    (mintAccount w o).data = bytesAt b (h + 88) 82 ∧
    (mintAccount w o).executable = (b.get! (h + 3) != 0) := by
  refine ⟨wordsBytes_read img.key, wordsBytes_read img.owner, img.lamports.symm, ?_, ?_⟩
  · show mintData w o = _
    unfold mintData
    rw [wordsBytes_read (p := h + 88) (n := 10) img.data, tail2_read b (h + 168) _ img.tail,
      show h + 168 = h + 88 + 8 * 10 by omega, bytesAt_append]
  · show (w (o + 12) != 0#64) = (b.get! (h + 3) != 0)
    have e := img.executable
    rw [show w (o + 12) = (b.get! (h + 3)).toUInt64.toBitVec by rw [e]; rfl]
    cases hb : b.get! (h + 3) using UInt8.casesOn with
    | ofBitVec v =>
      simp only [bne]
      constructor <;> intro _ <;> simp_all [UInt8.toUInt64, BitVec.setWidth] <;> bv_omega

#assert_std_axioms MintAt.account

end SolanaLift.Checked
