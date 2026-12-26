import SolanaLift.Bytes
import SolanaLift.Refine.Loaded
import Trjitt.SvmSyscalls
import Dsig.Tooth

/-!
# SPL Token Transfer: the word rows run the mainnet bytecode

trjitt lifts the owner path of the legacy SPL Token `Transfer` out of the
mainnet `spl_token.so`: 76 executed instructions become one guard on the
serialized input and two stores (`Trjitt.Decompile.SplToken.transferGuard`,
`transfer`), with `Certificate.scenario` relating them to `Sbpf.runFuel` for
every input satisfying the guard. This file joins `SolanaLift.Transfer.tokenRows`
to that statement.

* `Serialized` says which words of a serialized input buffer the circuit
  words are: the buffer the program received is the serialization of these
  three accounts and this instruction. `SolanaLift.Refine.transfer_input`
  proves it of the buffer the runtime model builds.
* `ownerInput` turns `Token` and `Serialized` into trjitt's `OwnerInput`,
  hence `transferGuard`.
* `executes`: for any certificate of the ELF, `runFuel` from the ELF entry
  halts with success, and the output buffer serializes the circuit's output
  images. The guard and the stores enter only through `OwnerInput.guard`,
  `OwnerInput.balances` and `Certificate.scenario`.
* `relation_executes` gives the run for each step of the registered relation.
* `transfers` checks the whole ELF against the mainnet manifest and relates
  each step of an accepted receipt to that program and its runtime load.
-/

namespace SolanaLift.Transfer
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.SplToken
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false
set_option maxRecDepth 48000

/-- The program address the rows fix as the owner of both accounts is
    trjitt's SPL Token program id. -/
theorem token_program_word : ∀ i, i < 4 → programWord i = (readU64LE MainnetBench.splTokenProgramId (8 * i)).toBitVec := by
  decide

/-! ## The serialized input -/

/-- Offset of the instruction data in a three-account input whose authority
    has `n` bytes of data: `Trjitt.Decompile.SplToken.Lengths.ix`. -/
def ixAt (n : UInt64) : Nat := Layout.aligned n.toNat + 31360

/-- The account record at header offset `h` of buffer `b` holds the image at
    circuit words `o ..< o + 31`. -/
structure ImageAt (b : ByteArray) (h : Nat) (w : Nat → Word) (o : Nat) : Prop where
  lamports : readU64LE b (h + 72) = U (w o)
  data : ∀ i, i < 20 → readU64LE b (h + 88 + 8 * i) = U (w (o + 1 + i))
  /-- Data bytes 160 to 164. The three bytes after them belong to the
      reallocation padding. -/
  tail : (readU64LE b (h + 248)).toBitVec &&& 0xffffffffff#64 = w (o + 21)
  executable : (b.get! (h + 3)).toUInt64 = U (w (o + 22))
  owner : ∀ i, i < 4 → readU64LE b (h + 40 + 8 * i) = U (w (o + 23 + i))
  key : ∀ i, i < 4 → readU64LE b (h + 8 + 8 * i) = U (w (o + 27 + i))

/-- Buffer `b` is the aligned serialization of exactly a 165-byte source, a
    165-byte destination and a signing authority with `n` data bytes, none a
    duplicate, followed by a `Transfer` instruction, and the circuit words
    at `s` and `d` are the two token account images.

    Discharged by: `SolanaLift.Refine.transfer_input`, from
    `Svm.serializeParameters` on the transaction's instruction and accounts. -/
structure Serialized (n : UInt64) (b : ByteArray) (w : Nat → Word) (s d : Nat) : Prop where
  size : ixAt n + 9 ≤ b.size
  bounded : base.toNat + b.size < UInt64.size
  count : b.get! 0 = 3
  srcLen : readU64LE b 88 = 165
  dstMark : b.get! 10512 = 255
  dstLen : readU64LE b 10592 = 165
  authMark : b.get! 21016 = 255
  authLen : readU64LE b 21096 = n
  authLenWord : n = U (w authLenW)
  signer : b.get! 21017 = 1
  ixLen : 9 ≤ readU64LE b (ixAt n - 8)
  tag : b.get! (ixAt n) = 3
  amount : readU64LE b (ixAt n + 1) = U (w amountW)
  authKey : ∀ i, i < 4 → readU64LE b (21024 + 8 * i) = U (w (authW + i))
  src : ImageAt b 8 w s
  dst : ImageAt b 10512 w d

variable {n : UInt64} {b : ByteArray} {w : Nat → Word}

private theorem dstHeader_eq : (⟨165, 165, n⟩ : Lengths).dstHeader = 10512 := by
  simp [Lengths.dstHeader, Layout.after, Layout.aligned, Layout.data, Layout.first]

private theorem authHeader_eq : (⟨165, 165, n⟩ : Lengths).authHeader = 21016 := by
  simp [Lengths.authHeader, Lengths.dstHeader, Layout.after, Layout.aligned, Layout.data,
    Layout.first]

private theorem ix_eq : (⟨165, 165, n⟩ : Lengths).ix = ixAt n := by
  simp [Lengths.ix, Lengths.authHeader, Lengths.dstHeader, Layout.after, Layout.aligned,
    Layout.data, Layout.first, ixAt]

/-- **The circuit's decision is trjitt's precondition.** -/
theorem ownerInput (tok : Token w) (ser : Serialized n b w srcW dstW) :
    OwnerInput ⟨165, 165, n⟩ b where
  size := by rw [ix_eq]; exact ser.size
  bounded := ser.bounded
  count := ser.count
  srcLen := ser.srcLen
  freshDst := by rw [dstHeader_eq]; exact ser.dstMark
  dstLen := by rw [dstHeader_eq]; exact ser.dstLen
  freshAuth := by rw [authHeader_eq]; exact ser.authMark
  authLen := by rw [authHeader_eq]; exact ser.authLen
  legacySrc := rfl
  legacyDst := rfl
  ordinary := by
    intro eq
    have := ser.authLenWord
    rw [show (⟨165, 165, n⟩ : Lengths).owner = n from rfl] at eq
    rw [eq] at this
    exact tok.ordinary (U_inj this).symm
  ixLen := by rw [ix_eq]; exact ser.ixLen
  tag := by rw [ix_eq]; exact ser.tag
  initializedSrc := byte_of_mask b 200 4 32 _ _ 1 _ (by decide) (ser.src.data 13 (by decide))
    tok.srcState (by decide +kernel)
  initializedDst := by
    rw [dstHeader_eq]
    exact byte_of_mask b 10704 4 32 _ _ 1 _ (by decide) (ser.dst.data 13 (by decide))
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
  owner := by
    rw [authHeader_eq]
    have s := ser.src.data
    have a := ser.authKey
    have o := tok.owner
    exact ⟨(s 4 (by decide)).trans ((congrArg U (o 0 (by decide))).trans (a 0 (by decide)).symm),
      (s 5 (by decide)).trans ((congrArg U (o 1 (by decide))).trans (a 1 (by decide)).symm),
      (s 6 (by decide)).trans ((congrArg U (o 2 (by decide))).trans (a 2 (by decide)).symm),
      (s 7 (by decide)).trans ((congrArg U (o 3 (by decide))).trans (a 3 (by decide)).symm)⟩
  noDelegate := byte_of_mask b 168 0 0 _ _ 0 _ (by decide) (ser.src.data 9 (by decide))
    (by simpa using tok.noDelegate) (by decide +kernel)
  signer := by rw [authHeader_eq]; exact ser.signer
  nonNative := byte_of_mask b 200 5 32 _ _ 0 _ (by decide) (ser.src.data 13 (by decide))
    tok.srcState (by decide +kernel)
  positive := by
    rw [ix_eq, ser.amount]
    intro eq
    have := congrArg UInt64.toNat eq
    have pos := tok.positive
    rw [U_toNat] at this
    change (w amountW).toNat = 0 at this
    omega
  funds := by
    rw [ix_eq, ser.amount, show SplToken.src = 160 from rfl, ser.src.data 8 (by decide)]
    apply UInt64.le_iff_toNat_le.mpr
    have : (w (srcOutW + 9)).toNat + (w amountW).toNat = (w (srcW + 1 + 8)).toNat := tok.debit
    simp only [U_toNat]
    omega

set_option maxHeartbeats 1600000 in
/-- **A satisfied circuit and the real bytecode agree.** For any certificate
    of the ELF (the loader and verifier accept it, the entry is 225 and the
    76 relocated words are those trjitt lifted) and any serialized input
    holding the circuit's pre-state images, the reference machine halts
    with success after 76 instructions, returns zero, and leaves the input
    buffer with the two balance words replaced by the circuit's: it
    serializes the circuit's post-state images, and every byte outside the
    two balance words is unchanged.

    `c` is discharged by `Trjitt.Decompile.SplToken.certify` on the program
    bytes, an executable check. `ser` is the runtime's serialization. -/
theorem executes {elf : ByteArray} (c : Certificate elf) (tok : Token w)
    (ser : Serialized n b w srcW dstW) (sys : SyscallHandler) (cu : Int64) (fuel : Nat)
    (budget : 76 ≤ cu.toInt) (r2 : UInt64 := 0) :
    ∃ out, runFuel c.prog sys (fuel + 76) (MainnetBench.scenarioVm c.image c.prog b cu r2) =
        .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu = cu - 76 ∧
      out.mem.input.data =
        write64 (write64 b 160 (U (w (srcOutW + 9)))) 10664 (U (w (dstOutW + 9))) ∧
      Serialized n out.mem.input.data w srcOutW dstOutW ∧
      ∀ j, ¬within64 160 j → ¬within64 10664 j → out.mem.input.data.get! j = b.get! j := by
  have input := ownerInput tok ser
  have run := c.scenario input.guard sys cu fuel budget r2
  have stores : (transfer b 0x200001000).data =
      write64 (write64 b 160 (readU64LE b 160 - U (w amountW))) 10664
        (readU64LE b 10664 + U (w amountW)) := by
    simpa only [dstHeader_eq, ix_eq, ser.amount, Layout.amountField, Layout.data, Layout.first,
      Nat.reduceAdd] using input.balances 0x200001000
  have aligned := Layout.aligned_pad n.toNat
  have size := ser.size
  unfold ixAt at size
  have debit : readU64LE b 160 - U (w amountW) = U (w (srcOutW + 9)) := by
    rw [ser.src.data 8 (by decide), U_sub]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have : (w (srcOutW + 9)).toNat + (w amountW).toNat = (w (srcW + 1 + 8)).toNat := tok.debit
    rw [BitVec.toNat_sub]
    have lt := (w (srcW + 1 + 8)).isLt
    omega
  have credit : readU64LE b 10664 + U (w amountW) = U (w (dstOutW + 9)) := by
    rw [ser.dst.data 8 (by decide), U_add]
    exact congrArg U tok.credit.symm
  rw [debit, credit] at stores
  refine ⟨_, run, rfl, rfl, stores, ?_, ?_⟩
  · change Serialized n (transfer b 0x200001000).data w srcOutW dstOutW
    rw [stores]
    have sf := tok.srcFrame
    have df := tok.dstFrame
    refine {
      size := by rw [write64_size, write64_size]; exact ser.size
      bounded := by rw [write64_size, write64_size]; exact ser.bounded
      count := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.count
      srcLen := by rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.srcLen
      dstMark := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.dstMark
      dstLen := by rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.dstLen
      authMark := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.authMark
      authLen := by rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.authLen
      authLenWord := ser.authLenWord
      signer := by rw [get_after _ _ _ _ (by omega) (by omega)]; exact ser.signer
      ixLen := by
        rw [read_after _ _ _ _ (by unfold ixAt; omega) (by unfold ixAt; omega)]; exact ser.ixLen
      tag := by
        rw [get_after _ _ _ _ (by unfold ixAt; omega) (by unfold ixAt; omega)]; exact ser.tag
      amount := by
        rw [read_after _ _ _ _ (by unfold ixAt; omega) (by unfold ixAt; omega)]; exact ser.amount
      authKey := fun i hi => by
        rw [read_after _ _ _ _ (by omega) (by omega)]; exact ser.authKey i hi
      src := {
        lamports := by
          rw [read_after _ _ _ _ (by omega) (by omega), sf 0 (by decide) (by decide)]
          exact ser.src.lamports
        data := fun i hi => by
          by_cases at8 : i = 8
          · subst at8
            exact read_debit _ _ _ (by omega) (by omega)
          · rw [read_after _ _ _ _ (by omega) (by omega),
              show srcOutW + 1 + i = srcOutW + (1 + i) by omega, sf (1 + i) (by omega) (by omega),
              show srcW + (1 + i) = srcW + 1 + i by omega]
            exact ser.src.data i hi
        tail := by
          rw [read_after _ _ _ _ (by omega) (by omega), sf 21 (by decide) (by decide)]
          exact ser.src.tail
        executable := by
          rw [get_after _ _ _ _ (by omega) (by omega), sf 22 (by decide) (by decide)]
          exact ser.src.executable
        owner := fun i hi => by
          rw [read_after _ _ _ _ (by omega) (by omega),
            show srcOutW + 23 + i = srcOutW + (23 + i) by omega, sf (23 + i) (by omega) (by omega),
            show srcW + (23 + i) = srcW + 23 + i by omega]
          exact ser.src.owner i hi
        key := fun i hi => by
          rw [read_after _ _ _ _ (by omega) (by omega),
            show srcOutW + 27 + i = srcOutW + (27 + i) by omega, sf (27 + i) (by omega) (by omega),
            show srcW + (27 + i) = srcW + 27 + i by omega]
          exact ser.src.key i hi }
      dst := {
        lamports := by
          rw [read_after _ _ _ _ (by omega) (by omega), df 0 (by decide) (by decide)]
          exact ser.dst.lamports
        data := fun i hi => by
          by_cases at8 : i = 8
          · subst at8
            exact read_credit _ _ _ (by omega)
          · rw [read_after _ _ _ _ (by omega) (by omega),
              show dstOutW + 1 + i = dstOutW + (1 + i) by omega, df (1 + i) (by omega) (by omega),
              show dstW + (1 + i) = dstW + 1 + i by omega]
            exact ser.dst.data i hi
        tail := by
          rw [read_after _ _ _ _ (by omega) (by omega), df 21 (by decide) (by decide)]
          exact ser.dst.tail
        executable := by
          rw [get_after _ _ _ _ (by omega) (by omega), df 22 (by decide) (by decide)]
          exact ser.dst.executable
        owner := fun i hi => by
          rw [read_after _ _ _ _ (by omega) (by omega),
            show dstOutW + 23 + i = dstOutW + (23 + i) by omega, df (23 + i) (by omega) (by omega),
            show dstW + (23 + i) = dstW + 23 + i by omega]
          exact ser.dst.owner i hi
        key := fun i hi => by
          rw [read_after _ _ _ _ (by omega) (by omega),
            show dstOutW + 27 + i = dstOutW + (27 + i) by omega, df (27 + i) (by omega) (by omega),
            show dstW + (27 + i) = dstW + 27 + i by omega]
          exact ser.dst.key i hi } }
  · intro j hs hd
    change (transfer b 0x200001000).data.get! j = b.get! j
    exact transfer_untouched b _ j hs hd

#assert_std_axioms ownerInput executes


/-! ## The registered relation and the cycle -/

/-- The word trace a state and its published words stand for. -/
def view (state pub : List Word) (i : Nat) : Word :=
  if i < 62 then at! state i else at! pub (i - 62)

/-- Buffer `b` serializes the two images of `state` and the instruction of
    `pub`, with an authority of `n` data bytes. -/
def Input (n : UInt64) (b : ByteArray) (state pub : List Word) : Prop :=
  Serialized n b (view state pub) srcW dstW

theorem ImageAt.congr {b : ByteArray} {h : Nat} {w v : Nat → Word} {o p : Nat}
    (same : ∀ j, j < 31 → v (p + j) = w (o + j)) (img : ImageAt b h w o) : ImageAt b h v p where
  lamports := by rw [show p = p + 0 from rfl, same 0 (by decide)]; exact img.lamports
  data i hi := by
    rw [show p + 1 + i = p + (1 + i) by omega, same (1 + i) (by omega),
      show o + (1 + i) = o + 1 + i by omega]
    exact img.data i hi
  tail := by rw [same 21 (by decide)]; exact img.tail
  executable := by rw [same 22 (by decide)]; exact img.executable
  owner i hi := by
    rw [show p + 23 + i = p + (23 + i) by omega, same (23 + i) (by omega),
      show o + (23 + i) = o + 23 + i by omega]
    exact img.owner i hi
  key i hi := by
    rw [show p + 27 + i = p + (27 + i) by omega, same (27 + i) (by omega),
      show o + (27 + i) = o + 27 + i by omega]
    exact img.key i hi

theorem Serialized.congr {n : UInt64} {b : ByteArray} {w v : Nat → Word} {s d s' d' : Nat}
    (src : ∀ j, j < 31 → v (s' + j) = w (s + j)) (dst : ∀ j, j < 31 → v (d' + j) = w (d + j))
    (pub : ∀ j, j < 6 → v (62 + j) = w (62 + j)) (ser : Serialized n b w s d) :
    Serialized n b v s' d' where
  size := ser.size
  bounded := ser.bounded
  count := ser.count
  srcLen := ser.srcLen
  dstMark := ser.dstMark
  dstLen := ser.dstLen
  authMark := ser.authMark
  authLen := ser.authLen
  authLenWord := by rw [show (67 : Nat) = 62 + 5 from rfl, pub 5 (by decide)]; exact ser.authLenWord
  signer := ser.signer
  ixLen := ser.ixLen
  tag := ser.tag
  amount := by rw [show (62 : Nat) = 62 + 0 from rfl, pub 0 (by decide)]; exact ser.amount
  authKey i hi := by
    rw [show 63 + i = 62 + (1 + i) by omega, pub (1 + i) (by omega),
      show 62 + (1 + i) = 63 + i by omega]
    exact ser.authKey i hi
  src := ser.src.congr src
  dst := ser.dst.congr dst

private theorem view_in (w : Nat → Word) (i : Nat) (hi : i < 68) :
    view (ports.stateIn.map w) (ports.pub.map w) i = w i := by
  unfold view
  by_cases lt : i < 62
  · rw [ite_eq_left lt]
    exact stateIn_at w i lt
  · rw [ite_eq_right lt, pub_at w (i - 62) (by omega)]
    congr 1
    omega

private theorem view_out (w : Nat → Word) (i : Nat) (hi : i < 68) :
    view (ports.stateOut.map w) (ports.pub.map w) i = if i < 62 then w (72 + i) else w i := by
  unfold view
  by_cases lt : i < 62
  · rw [ite_eq_left lt, ite_eq_left lt]
    exact stateOut_at w i lt
  · rw [ite_eq_right lt, ite_eq_right lt, pub_at w (i - 62) (by omega)]
    congr 1
    omega

/-- In a step of the registered relation, the owner words of both account
    images are the SPL Token program id. -/
theorem relation_program {s x t : List Word} (rel : Relation transferStep ports s x t) (i : Nat)
    (hi : i < 4) :
    view s x (srcW + 23 + i) = programWord i ∧ view s x (dstW + 23 + i) = programWord i := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := tokenRows_sound sat.1
  rw [view_in w _ (by omega), view_in w _ (by omega)]
  exact ⟨tok.srcImage.program i hi, tok.dstImage.program i hi⟩

/-- In a step of the registered relation, both account images hold lamports. -/
theorem relation_live {s x t : List Word} (rel : Relation transferStep ports s x t) :
    1 ≤ (view s x srcW).toNat ∧ 1 ≤ (view s x dstW).toNat := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := tokenRows_sound sat.1
  rw [view_in w _ (by omega), view_in w _ (by omega)]
  exact ⟨tok.srcImage.live, tok.dstImage.live⟩

/-- **The registered relation is execution of the mainnet bytecode.** For
    every state `s`, published words `x` and successor `t` in the relation
    of the emitted circuit, every certificate of the program bytes and every
    serialized input holding `s` and `x`: the reference machine run from the
    ELF entry halts with success after 76 instructions, returns zero, and
    its input buffer is the one it received with the two balance words of
    `t` stored at offsets 160 and 10664, which holds `t` and `x`. -/
theorem relation_executes {s x t : List Word} (rel : Relation transferStep ports s x t)
    {elf : ByteArray} (c : Certificate elf) {n : UInt64} {b : ByteArray} (ser : Input n b s x)
    (sys : SyscallHandler) (cu : Int64) (fuel : Nat) (budget : 76 ≤ cu.toInt)
    (r2 : UInt64 := 0) :
    ∃ out, runFuel c.prog sys (fuel + 76) (MainnetBench.scenarioVm c.image c.prog b cu r2) =
        .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu = cu - 76 ∧
      out.mem.input.data = write64 (write64 b 160 (U (view t x 9))) 10664 (U (view t x 40)) ∧
      Input n out.mem.input.data t x ∧
      ∀ j, ¬within64 160 j → ¬within64 10664 j → out.mem.input.data.get! j = b.get! j := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := tokenRows_sound sat.1
  have pre : Serialized n b w srcW dstW :=
    Serialized.congr (fun j hj => (view_in w (0 + j) (by omega)).symm)
      (fun j hj => (view_in w (31 + j) (by omega)).symm)
      (fun j hj => (view_in w (62 + j) (by omega)).symm) ser
  obtain ⟨out, run, r0, left, stores, post, frame⟩ := executes c tok pre sys cu fuel budget r2
  refine ⟨out, run, r0, left, ?_, ?_, frame⟩
  · rw [stores, view_out w 9 (by decide), view_out w 40 (by decide)]
    rfl
  exact Serialized.congr
    (fun j hj => by rw [view_out w (0 + j) (by omega), ite_eq_left (by omega), Nat.zero_add])
    (fun j hj => by
      rw [view_out w (31 + j) (by omega), ite_eq_left (by omega)]
      congr 1
      omega)
    (fun j hj => by rw [view_out w (62 + j) (by omega), ite_eq_right (by omega)]) post

/-- **What the path does to the buffer, whatever regions it is cut into.** A step of the
    registered relation on a serialized input meets the lifted path's precondition, and the
    path's final buffer is the input with the two balance words of `t` stored. -/
theorem relation_path {s x t : List Word} (rel : Relation transferStep ports s x t)
    {elf : ByteArray} (c : Certificate elf) {n : UInt64} {b : ByteArray} (ser : Input n b s x) :
    OwnerInput ⟨165, 165, n⟩ b ∧ ∀ r2, (Trjitt.Decompile.SplToken.transfer b 0x200001000 r2).data =
      write64 (write64 b 160 (U (view t x 9))) 10664 (U (view t x 40)) := by
  have input : OwnerInput ⟨165, 165, n⟩ b := by
    obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
    exact ownerInput (tokenRows_sound sat.1)
      (Serialized.congr (fun j hj => (view_in w (0 + j) (by omega)).symm)
        (fun j hj => (view_in w (31 + j) (by omega)).symm)
        (fun j hj => (view_in w (62 + j) (by omega)).symm) ser)
  refine ⟨input, fun r2 => ?_⟩
  obtain ⟨out, run, -, -, stores, -, -⟩ :=
    relation_executes rel c ser defaultSyscallHandler 76 0 (by decide) r2
  have run' := c.scenario input.guard defaultSyscallHandler 76 0 (by decide) r2
  have e := (StepOutcome.halt.inj (run'.symm.trans run)).2
  rw [← e] at stores
  exact stores

/-! ## The program recorded for the Transfer cycle -/

/-- SHA-256 of the captured mainnet SPL Token ELF. -/
def mainnetTokenDigest : ByteArray := ⟨#[
  0x81, 0x90, 0xd3, 0xf7, 0xce, 0xb6, 0xcb, 0x7a, 0x7a, 0x8d, 0x89, 0x24, 0xbf, 0xf8, 0x9f, 0x9f,
  0x61, 0x1e, 0x15, 0xce, 0x1f, 0x80, 0x6f, 0x2b, 0x62, 0x37, 0xf3, 0x31, 0x1a, 0x98, 0xf6, 0x97]⟩

/-- The checked-in record includes the filename and the program address. -/
def tokenManifest : String := include_str "../../programs/SHA256SUMS"

def tokenManifestEntry (digest : ByteArray) : String :=
  let hex := digest.data.toList.map fun byte =>
    let digits := String.ofList (Nat.toDigits 16 byte.toNat)
    if byte < 16 then "0" ++ digits else digits
  String.join hex ++ "  spl_token.so  TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA\n"

theorem mainnetToken_entry : tokenManifestEntry mainnetTokenDigest = tokenManifest := by
  decide +kernel

/-- `solana-lift-replay` uses the copied-input ABI with v0 stack frame gaps. -/
def transferFeatures : Svm.FeatureSet :=
  { active := fun g => g != Svm.Feature.virtual_address_space_adjustments }

def tokenPin (size : Nat) (digest : ByteArray) : Bool :=
  decide (size = 108600) && decide (digest = mainnetTokenDigest)

/-- A change to the last bit of the digest or to the ELF length fails the pin. -/
#tooth tooth_token_pin :
    tokenPin 108600 mainnetTokenDigest = true ∧
    tokenPin 108600 (mainnetTokenDigest.set! 31 0x96) = false ∧
    tokenPin 108599 mainnetTokenDigest = false := by decide +kernel

/-- Check the entire ELF, the lifted instruction path and the runtime's
load and verification of the same bytes. -/
def checkTransferProgram (elf : ByteArray) : Bool :=
  tokenPin elf.size (Trjitt.SvmSyscalls.sha256 elf) &&
    (Trjitt.Decompile.SplToken.certify elf).isOk &&
    (Refine.certifyRuntime transferFeatures elf).isOk

private theorem ok_of_isOk {ε α : Type} {r : Except ε α} (ok : r.isOk = true) :
    ∃ x, r = .ok x := by
  cases r with
  | ok x => exact ⟨x, rfl⟩
  | error e => cases ok

/-- Every step uses this same verified program on any matching serialized input. -/
def Ran {elf : ByteArray} (c : Certificate elf) (s x t : List Word) : Prop :=
  ∀ (n : UInt64) (b : ByteArray), Input n b s x →
    ∀ (sys : SyscallHandler) (cu : Int64) (fuel : Nat), 76 ≤ cu.toInt →
      ∃ out, runFuel c.prog sys (fuel + 76) (MainnetBench.scenarioVm c.image c.prog b cu) =
          .halt .ok out ∧
        out.getReg 0 = 0 ∧ out.cu = cu - 76 ∧
        out.mem.input.data = write64 (write64 b 160 (U (view t x 9))) 10664 (U (view t x 40)) ∧
        Input n out.mem.input.data t x ∧
        ∀ j, ¬within64 160 j → ¬within64 10664 j → out.mem.input.data.get! j = b.get! j

/-- An empty file cannot stand in for the registered program even for a
    step that has no serialized input. -/
#tooth tooth_empty_elf : ∀ s x t, ¬ ∃ c : Certificate ByteArray.empty, Ran c s x t := by
  rintro s x t ⟨c, _⟩
  have invalid : (parseElf ByteArray.empty).toOption = none := rfl
  rw [c.loaded] at invalid
  cases invalid

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι} {p : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- An accepted Transfer receipt outside the failure event gives a chain
of the stated length and digest. The checked program hashes to the mainnet
manifest entry. Its certified image and program agree with the runtime's
loader and verifier, and every step runs that program on any matching
serialized input. Both accounts name the SPL Token program as owner. -/
theorem transfers (elf : ByteArray) (approved : checkTransferProgram elf = true)
    (res : Residual (Relation transferStep ports) (fun _ _ _ _ => False) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure e (Relation transferStep ports) (fun _ _ _ _ => False) L H G k p κ
      count coins) :
    elf.size = 108600 ∧ Trjitt.SvmSyscalls.sha256 elf = mainnetTokenDigest ∧
    tokenManifestEntry (Trjitt.SvmSyscalls.sha256 elf) = tokenManifest ∧
    ∃ (cert : Certificate elf) (loaded : Svm.Elf.Loaded),
      Trjitt.Decompile.SplToken.certify elf = .ok cert ∧
      Svm.Elf.load (Svm.Elf.configFor transferFeatures false) elf = .ok loaded ∧
      loaded.valid transferFeatures false = true ∧
      Refine.ProgRel cert.prog (loaded.toProgram transferFeatures) ∧
      Refine.rodataB cert.image loaded = true ∧
      ∃ (s : List Word) (es : List Entry), e.start a s ∧
        es.length = PanZk.Zkvm.CycleCounter.value count ∧
        Executed (Ran cert) s es f.state ∧
        Executed (fun s x _ => ∀ i, i < 4 →
          view s x (srcW + 23 + i) = (readU64LE MainnetBench.splTokenProgramId (8 * i)).toBitVec ∧
          view s x (dstW + 23 + i) = (readU64LE MainnetBench.splTokenProgramId (8 * i)).toBitVec)
          s es f.state ∧
        Executed (fun s _ t => ∀ c ∈ (effect s t).changes, c.WF) s es f.state ∧
        rolling H (L s) es = f.digest := by
  simp only [checkTransferProgram, tokenPin, Bool.and_eq_true, decide_eq_true_eq] at approved
  obtain ⟨⟨⟨size, digest⟩, path⟩, runtime⟩ := approved
  obtain ⟨cert, hc⟩ := ok_of_isOk path
  obtain ⟨rc, _⟩ := ok_of_isOk runtime
  obtain ⟨image, prog⟩ := rc.transfer cert rfl
  obtain ⟨s, es, st, len, exec, roll⟩ := reaches_chain res ok clean
  refine ⟨size, digest, by rw [digest, mainnetToken_entry], cert, rc.loaded, hc, rc.load,
    rc.valid, by rw [prog]; exact rc.progRel, by rw [image]; exact rc.rodata,
    s, es, st, len, exec.mono (fun _ _ _ rel _ _ ser sys cu fuel budget =>
      relation_executes rel cert ser sys cu fuel budget),
    exec.mono (fun _ _ _ rel i hi => ?_),
    exec.mono (fun _ _ _ rel => (relation_effect rel).1), roll⟩
  rw [← token_program_word i hi]
  exact relation_program rel i hi

#assert_std_axioms relation_executes relation_path tooth_empty_elf
#assert_std_axioms token_program_word mainnetToken_entry tooth_token_pin transfers

end SolanaLift.Transfer
