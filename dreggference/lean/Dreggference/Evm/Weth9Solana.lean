-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Closed
import Trjitt.Compile.WethSpec

/-!
# WETH9's `transfer` on Solana refines its `transfer` on Ethereum

The Ethereum side is the deployed WETH9 bytes run by Jaune, through `transfer_success` and
`transfer_reverts` (`Weth9Closed`, from `transfer_rel`). The Solana side is trjitt's
`wethBytes`, the transfer program as a function of the runtime's serialized input
(`Trjitt.Compile.WethSpec`); `wethTransfer_spec` and `wethElf_runs` in trjitt carry it to the
program on the runtime's memory and to the compiled ELF.

## The state mapping

* **Words.** A 256-bit EVM word `w` is four little-endian 64-bit limbs at input offset `k`
  when `u256At d k = w.toNat`.
* **Names.** `N : Nat → U256` names the EVM address word a Solana key stands for, the key read
  as a 256-bit number (`u256At` of its four limbs). The mapping is stated for any `N`; nothing
  on either chain checks it.
* **The call** (`CallRel N ctx d`): the instruction is well formed (`Shape`: three accounts,
  account 0 signed with no data, accounts 1 and 2 not repeats and of 64 bytes, 32 bytes of
  instruction data); the key stored in account 1 is account 0's (`HolderSigns`, the key fields
  of `Accepts`); the signer stands for `msg.sender` (`ctx.caller = N (key of account 0)`); the
  key stored in account 2 stands for the recipient word `mask160 & cd[4]`; the instruction
  data at 31152 is the call's `wad`.
* **Storage as accounts** (`Holds N S d`): the balance at 10464 in account 1 is the word of the
  storage slot `balanceSlot (N k1)` for `k1` the key stored in account 1, the balance at 20864
  in account 2 that of `balanceSlot (N k2)` for `k2` the key stored in account 2, and the two
  slots are distinct.
* **Gas as compute units.** Neither side is assumed to run out; the bounds stand side by side,
  unrelated: on Ethereum, `transfer_success_gas` (exactly `8,662 + pA + pB` gas, `pA`, `pB` 100
  or 2,100 for a warm or cold first read of each slot, so 12,862 for two cold slots, on its
  pattern of nonzero balances); on Solana, trjitt's `wethElf_runs` (at most `B` compute units
  for `stepBound out.prog = some B`, 163 for the ELF trjitt d3b17aa emits; the emitter writes it beside the ELF). The theorems below
  keep Jaune's exceptional halt as a case of the EVM run.

## The refinement

`transfer_refines`: for every EVM call of the deployed code on `transfer` call data with no
value and every Solana input related to it by the mapping, either `wethBytes d` is
`.ok (credited d)` and the EVM run returns `1` (or halts exceptionally) with storage and input
again related (`CallRel` and `Holds` on the new storage and input, every other slot and every
other input byte unchanged), or `wethBytes d` returns code 10 with the input unchanged and the
EVM run reverts with storage unchanged (or halts exceptionally). `transfer_refines_iff`: when
the EVM run does not halt exceptionally, it returns exactly when `wethBytes d` is `.ok`.

## What the mapping does not carry

* The `Transfer` log: the EVM appends it, the Solana program emits none (trjitt's compiler has
  no syscalls yet).
* The return word: the EVM returns the 32-byte word `1`, the Solana program `0` in `r0`.
* A transfer to oneself: on Ethereum it succeeds and changes nothing (`transferStore_same`); the
  Solana program needs two distinct accounts and refuses a repeated one (code 6). `Holds`
  requires distinct slots, so such calls are outside the mapping.
* The 160-bit mask: the EVM recipient is `mask160 & cd[4]`; a Solana account is named by a
  32-byte key. `N` relates the two; which keys name which addresses is not checked anywhere.
* Which holder account 2 belongs to: the program does not read the key stored in account 2.
  The mapping says that key names the recipient; the program would credit any account the
  program owns (the runtime refuses changes to data of accounts it does not own).
* Call value: the mapping assumes none is sent. With value the EVM reverts; Solana has no
  counterpart in this instruction.
* Calls: WETH9's `withdraw` ends in a `CALL` that sends ether. A mapping for it would relate
  `CALL` to a cross-program invocation (lamports moved by the system program, the callee's
  account list named up front, its return data and failure); it is not attempted here.

One call is stated. The step re-establishes `Holds` for its two accounts and `CallRel` for the
same call; a sequence of calls is not stated.

The `example` at the end meets every hypothesis of `transfer_refines` except those on the frame
state (`hs`, `hm` and the storage it holds, which `Holds` takes as any function `S`): a call of
the deployed code on `transfer(2, 7)` from address `1` with no value, an input of the runtime's
shape, a naming and a storage with balances 100 and 5 in two distinct slots.
-/

namespace Dreggference.Evm.Weth9Solana
open Jaune Dreggference.Evm.Sym Dreggference.Evm.Weth9
open Trjitt.Compile.Weth (u256At Accepts wethBytes credited)
open Trjitt.Decompile (write64)
set_option autoImplicit false

local notation "rd" => Trjitt.Sbpf.readU64LE

/-! ## The mapping -/

/-- The instruction's shape: `Accepts` without its key and funds fields, and room for the
input. -/
structure Shape (d : ByteArray) : Prop where
  size : 31216 ≤ d.size
  accounts : rd d 0 = 3
  signed : ¬ (d.get! 9 = 0)
  holderEmpty : rd d 88 = 0
  srcFresh : d.get! 10344 = 255
  srcLen : rd d 10424 = 64
  dstFresh : d.get! 20744 = 255
  dstLen : rd d 20824 = 64
  ixLen : rd d 31144 = 32

/-- The key stored in account 1 is account 0's key, limb by limb. -/
structure HolderSigns (d : ByteArray) : Prop where
  key0 : rd d 16 = rd d 10432
  key1 : rd d 24 = rd d 10440
  key2 : rd d 32 = rd d 10448
  key3 : rd d 40 = rd d 10456

/-- The EVM call as the Solana instruction, under the naming `N`. -/
structure CallRel (N : Nat → U256) (ctx : CallContext) (d : ByteArray) : Prop where
  shape : Shape d
  holder : HolderSigns d
  /-- The signer stands for `msg.sender`. -/
  caller : ctx.caller.toU256 = N (u256At d 16)
  /-- The key stored in account 2 stands for the recipient word. -/
  recipient : dstOf ctx = N (u256At d 20832)
  wad : u256At d 31152 = (wadOf ctx).toNat

/-- The token's storage as the two balance accounts, under the naming `N`. -/
structure Holds (N : Nat → U256) (S : U256 → U256) (d : ByteArray) : Prop where
  src : u256At d 10464 = (S (balanceSlot (N (u256At d 10432)))).toNat
  dst : u256At d 20864 = (S (balanceSlot (N (u256At d 20832)))).toNat
  distinct : balanceSlot (N (u256At d 10432)) ≠ balanceSlot (N (u256At d 20832))

theorem accepts_of (d : ByteArray) (h : Shape d) (hk : HolderSigns d)
    (hf : u256At d 31152 ≤ u256At d 10464) : Accepts d :=
  ⟨h.accounts, h.signed, h.holderEmpty, h.srcFresh, h.srcLen, h.dstFresh, h.dstLen, h.ixLen,
    hk.key0, hk.key1, hk.key2, hk.key3, hf⟩

/-- With the shape and the holder's key in place, the only code the program returns is 10. -/
theorem wethBytes_funds (d : ByteArray) (h : Shape d) (hk : HolderSigns d)
    (hf : ¬ u256At d 31152 ≤ u256At d 10464) : wethBytes d = .error 10 := by
  have hb := mt (Trjitt.Compile.Weth.funds_iff d).mp hf
  have h9 : (d.get! 9).toUInt64 ≠ 0 := fun e => h.signed ((Trjitt.Compile.Weth.byte_toUInt64_eq_zero _).mp e)
  have h4 : (d.get! 10344).toUInt64 = 255 := (Trjitt.Compile.Weth.byte_toUInt64_eq_255 _).mpr h.srcFresh
  have h6 : (d.get! 20744).toUInt64 = 255 := (Trjitt.Compile.Weth.byte_toUInt64_eq_255 _).mpr h.dstFresh
  unfold wethBytes
  simp [h.accounts, h.holderEmpty, h.srcLen, h.dstLen, h.ixLen, hk.key0, hk.key1, hk.key2,
    hk.key3, h9, h4, h6, hb]

/-- A 256-bit number apart from the two balances reads the same in the credited input. -/
theorem credited_u256At (d : ByteArray) (k : Nat) (hs : k + 32 ≤ 10464 ∨ 10496 ≤ k)
    (ht : k + 32 ≤ 20864 ∨ 20896 ≤ k) : u256At (credited d) k = u256At d k := by
  unfold u256At
  rw [Trjitt.Compile.Weth.credited_read d k (by omega) (by omega),
    Trjitt.Compile.Weth.credited_read d (k + 8) (by omega) (by omega),
    Trjitt.Compile.Weth.credited_read d (k + 16) (by omega) (by omega),
    Trjitt.Compile.Weth.credited_read d (k + 24) (by omega) (by omega)]

theorem credited_rd (d : ByteArray) (k : Nat) (hs : k + 8 ≤ 10464 ∨ 10496 ≤ k)
    (ht : k + 8 ≤ 20864 ∨ 20896 ≤ k) : rd (credited d) k = rd d k :=
  Trjitt.Compile.Weth.credited_read d k hs ht

theorem credited_get (d : ByteArray) (j : Nat) (hs : j < 10464 ∨ 10496 ≤ j)
    (ht : j < 20864 ∨ 20896 ≤ j) : (credited d).get! j = d.get! j :=
  Trjitt.Compile.Weth.credited_frame d j (by omega) (by omega)

/-- The call is still the instruction after the program credits: nothing it reads moved. -/
theorem CallRel.credited {N : Nat → U256} {ctx : CallContext} {d : ByteArray}
    (hc : CallRel N ctx d) : CallRel N ctx (credited d) where
  shape :=
    { size := by rw [Trjitt.Compile.Weth.credited_size]; exact hc.shape.size
      accounts := by rw [credited_rd d 0 (by omega) (by omega)]; exact hc.shape.accounts
      signed := by rw [credited_get d 9 (by omega) (by omega)]; exact hc.shape.signed
      holderEmpty := by rw [credited_rd d 88 (by omega) (by omega)]; exact hc.shape.holderEmpty
      srcFresh := by rw [credited_get d 10344 (by omega) (by omega)]; exact hc.shape.srcFresh
      srcLen := by rw [credited_rd d 10424 (by omega) (by omega)]; exact hc.shape.srcLen
      dstFresh := by rw [credited_get d 20744 (by omega) (by omega)]; exact hc.shape.dstFresh
      dstLen := by rw [credited_rd d 20824 (by omega) (by omega)]; exact hc.shape.dstLen
      ixLen := by rw [credited_rd d 31144 (by omega) (by omega)]; exact hc.shape.ixLen }
  holder :=
    { key0 := by
        rw [credited_rd d 16 (by omega) (by omega), credited_rd d 10432 (by omega) (by omega)]
        exact hc.holder.key0
      key1 := by
        rw [credited_rd d 24 (by omega) (by omega), credited_rd d 10440 (by omega) (by omega)]
        exact hc.holder.key1
      key2 := by
        rw [credited_rd d 32 (by omega) (by omega), credited_rd d 10448 (by omega) (by omega)]
        exact hc.holder.key2
      key3 := by
        rw [credited_rd d 40 (by omega) (by omega), credited_rd d 10456 (by omega) (by omega)]
        exact hc.holder.key3 }
  caller := by rw [credited_u256At d 16 (by omega) (by omega)]; exact hc.caller
  recipient := by rw [credited_u256At d 20832 (by omega) (by omega)]; exact hc.recipient
  wad := by rw [credited_u256At d 31152 (by omega) (by omega)]; exact hc.wad

/-- Account 1 is the caller's balance account: its stored key is the signer's. -/
theorem CallRel.src_slot {N : Nat → U256} {ctx : CallContext} {d : ByteArray}
    (hc : CallRel N ctx d) : balanceSlot (N (u256At d 10432)) = balanceSlot ctx.caller.toU256 := by
  have : u256At d 10432 = u256At d 16 := by
    unfold u256At
    rw [hc.holder.key0, hc.holder.key1, hc.holder.key2, hc.holder.key3]
  rw [this, hc.caller]

theorem CallRel.dst_slot {N : Nat → U256} {ctx : CallContext} {d : ByteArray}
    (hc : CallRel N ctx d) : balanceSlot (N (u256At d 20832)) = balanceSlot (dstOf ctx) := by
  rw [hc.recipient]

/-! ## The refinement -/

/-- **The Solana transfer refines WETH9's `transfer`.** For every call context running the
deployed WETH9 bytes on `transfer` call data at its first instruction (`hcode`, `hargs`, `hcd`,
`hs`, `hm`, as in `transfer_rel`) with no value (`hv`), every naming `N` and every Solana input
`d` related to the call (`hc`) and to the token's entry storage (`hh`):

* either the program accepts (`wethBytes d = .ok (credited d)`) and Jaune's run halts
  exceptionally or returns the word `1` in a state whose storage is again related to the
  credited input (`CallRel`, `Holds`), with every other storage slot and every input byte
  outside the two balances unchanged;
* or the program returns code 10 with the input unchanged, and Jaune's run halts exceptionally
  or reverts with no data and the entry storage.

`hc` and `hh` are the mapping: who discharges them is whoever builds the Solana transaction
for an EVM call (the account list, the instruction data) and keeps the balance accounts as the
token's storage; the EVM hypotheses are `transfer_rel`'s. -/
theorem transfer_refines (N : Nat → U256) (ctx : CallContext) (hcode : ctx.code = code)
    (args : Bytes) (hargs : args.length = 64) (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hv : ctx.value = 0) (d : ByteArray) (hc : CallRel N ctx d) (hh : Holds N (storeOf ctx s) d) :
    (wethBytes d = .ok (credited d) ∧
      ((∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
        ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
          CallRel N ctx (credited d) ∧ Holds N (storeOf ctx e') (credited d) ∧
          (∀ x, x ≠ balanceSlot ctx.caller.toU256 → x ≠ balanceSlot (dstOf ctx) →
            storeOf ctx e' x = storeOf ctx s x) ∧
          (∀ j, ¬ (10464 ≤ j ∧ j < 10496) → ¬ (20864 ≤ j ∧ j < 20896) →
            (credited d).get! j = d.get! j))) ∨
    (wethBytes d = .error 10 ∧
      ((∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
        ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s)) := by
  have ha := hc.src_slot
  have hb := hc.dst_slot
  have hab : balanceSlot ctx.caller.toU256 ≠ balanceSlot (dstOf ctx) := by
    rw [← ha, ← hb]; exact hh.distinct
  have hsrc : u256At d 10464 = (storeOf ctx s (balanceSlot ctx.caller.toU256)).toNat := by
    rw [hh.src, ha]
  have hdst : u256At d 20864 = (storeOf ctx s (balanceSlot (dstOf ctx))).toNat := by
    rw [hh.dst, hb]
  have hsize := hc.shape.size
  by_cases hf : u256At d 31152 ≤ u256At d 10464
  · refine Or.inl ⟨(Trjitt.Compile.Weth.wethBytes_ok_iff d _).mpr
      ⟨accepts_of d hc.shape hc.holder hf, rfl⟩, ?_⟩
    have hf' : (wadOf ctx).toNat ≤ (storeOf ctx s (balanceSlot ctx.caller.toU256)).toNat := by
      rw [← hc.wad, ← hsrc]; exact hf
    rcases transfer_success ctx hcode args hargs hcd s hs hm hv hf' with h | ⟨e', h, hst⟩
    · exact Or.inl h
    · have hc' := hc.credited
      refine Or.inr ⟨e', h, hc', ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [hc'.src_slot, hst, transferStore_debit_toNat ctx _ hab hf',
            Trjitt.Compile.Weth.credited_src d hsize hf, hsrc, hc.wad]
        · rw [hc'.dst_slot, hst, transferStore_credit_toNat ctx _ hab,
            Trjitt.Compile.Weth.credited_dst d hsize, hdst, hc.wad]
        · rw [hc'.src_slot, hc'.dst_slot]; exact hab
      · intro x hxa hxb
        rw [hst]
        exact (transferStore_apart ctx _ hab).2.2 x hxa hxb
      · intro j hj1 hj2
        exact Trjitt.Compile.Weth.credited_frame d j hj1 hj2
  · refine Or.inr ⟨wethBytes_funds d hc.shape hc.holder hf, ?_⟩
    apply transfer_reverts ctx hcode args hargs hcd s hs hm
    right
    rw [← hc.wad, ← hsrc]
    omega

/-- **Success exactly when the program accepts.** Under the hypotheses of `transfer_refines`, if
Jaune's run does not halt exceptionally (`hgas`; `transfer_success_gas` gives it on its
pattern of balances and gas), it returns (with the word `1`) exactly when `wethBytes d` is
`.ok`. -/
theorem transfer_refines_iff (N : Nat → U256) (ctx : CallContext) (hcode : ctx.code = code)
    (args : Bytes) (hargs : args.length = 64) (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hv : ctx.value = 0) (d : ByteArray) (hc : CallRel N ctx d) (hh : Holds N (storeOf ctx s) d)
    (hgas : ∀ v, Res.of (Frame.run ⟨0, ctx, s⟩) ≠ .halted v) :
    (∃ d', wethBytes d = .ok d') ↔
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' := by
  rcases transfer_refines N ctx hcode args hargs hcd s hs hm hv d hc hh with
    ⟨hok, h | ⟨e', h, _⟩⟩ | ⟨herr, h | ⟨e', h, _⟩⟩
  · obtain ⟨v, h⟩ := h; exact absurd h (hgas v)
  · exact ⟨fun _ => ⟨e', h⟩, fun _ => ⟨_, hok⟩⟩
  · obtain ⟨v, h⟩ := h; exact absurd h (hgas v)
  · constructor
    · rintro ⟨d', hd'⟩
      rw [herr] at hd'
      cases hd'
    · rintro ⟨e'', h''⟩
      rw [h] at h''
      cases h''

/-! ## The mapping is inhabited -/

/-- Words written over a buffer, in order. -/
def writeAll (b : ByteArray) : List (Nat × UInt64) → ByteArray
  | [] => b
  | (k, v) :: ws => writeAll (write64 b k v) ws

/-- Two 8-byte words that do not overlap. -/
def Apart (i j : Nat) : Prop := i + 8 ≤ j ∨ j + 8 ≤ i

instance (i j : Nat) : Decidable (Apart i j) := inferInstanceAs (Decidable (_ ∨ _))

theorem writeAll_size (b : ByteArray) : ∀ ws, (writeAll b ws).size = b.size
  | [] => rfl
  | (k, v) :: ws => by
    rw [writeAll, writeAll_size _ ws, Trjitt.Decompile.write64_size]

theorem rd_writeAll_apart (k : Nat) : ∀ (b : ByteArray) (ws : List (Nat × UInt64)),
    (∀ e ∈ ws, Apart e.1 k) → rd (writeAll b ws) k = rd b k
  | _, [], _ => rfl
  | b, (i, v) :: ws, h => by
    rw [writeAll, rd_writeAll_apart k _ ws (fun e he => h e (List.mem_cons_of_mem _ he)),
      Trjitt.Compile.Weth.read_write_apart b i k v (h _ List.mem_cons_self)]

theorem rd_writeAll (k : Nat) (v : UInt64) : ∀ (b : ByteArray) (ws : List (Nat × UInt64)),
    (k, v) ∈ ws → ws.Pairwise (fun x y => Apart x.1 y.1) → k + 8 ≤ b.size →
    rd (writeAll b ws) k = v
  | _, [], hm, _, _ => absurd hm List.not_mem_nil
  | b, (i, w) :: ws, hm, hp, hs => by
    rw [writeAll]
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      rw [rd_writeAll_apart k _ ws (fun e he => Or.symm (hp.1 e he)),
        Trjitt.Decompile.read64_write64 b k v hs]
    · exact rd_writeAll k v _ ws hm hp.2 (by rw [Trjitt.Decompile.write64_size]; exact hs)

theorem get_writeAll (j : Nat) : ∀ (b : ByteArray) (ws : List (Nat × UInt64)),
    (∀ e ∈ ws, j < e.1 ∨ e.1 + 8 ≤ j) → (writeAll b ws).get! j = b.get! j
  | _, [], _ => rfl
  | b, (i, v) :: ws, h => by
    rw [writeAll, get_writeAll j _ ws (fun e he => h e (List.mem_cons_of_mem _ he))]
    exact Trjitt.Ir.writeBytesLE_get!_out b i j .b8 v (h _ List.mem_cons_self)


/-- The words of a sample input: three accounts; account 0's key `1`; account 1 of 64 bytes
holding key `1` and balance `100`; account 2 of 64 bytes holding key `2` and balance `5`;
32 bytes of instruction data, `wad = 7`. Every word the mapping reads is listed. -/
def sampleWords : List (Nat × UInt64) :=
  [(0, 3), (88, 0), (10424, 64), (20824, 64), (31144, 32),
   (16, 1), (24, 0), (32, 0), (40, 0),
   (10432, 1), (10440, 0), (10448, 0), (10456, 0),
   (10464, 100), (10472, 0), (10480, 0), (10488, 0),
   (20832, 2), (20840, 0), (20848, 0), (20856, 0),
   (20864, 5), (20872, 0), (20880, 0), (20888, 0),
   (31152, 7), (31160, 0), (31168, 0), (31176, 0)]

/-- A zero buffer of 31216 bytes with byte 9 (account 0 signed) and bytes 10344 and 20744
(accounts 1 and 2 not repeats) set. -/
def sampleBase : ByteArray :=
  (((⟨Array.replicate 31216 0⟩ : ByteArray).set! 9 1).set! 10344 255).set! 20744 255

/-- The sample input: `sampleWords` over `sampleBase`. -/
def sampleInput : ByteArray := writeAll sampleBase sampleWords

theorem sampleBase_size : sampleBase.size = 31216 := by
  simp only [sampleBase, ByteArray.size_set!]
  exact Array.size_replicate

theorem sample_rd (k : Nat) (v : UInt64) (h : (k, v) ∈ sampleWords := by decide) :
    rd sampleInput k = v := by
  have hs : ∀ e ∈ sampleWords, e.1 + 8 ≤ 31216 := by decide
  exact rd_writeAll k v _ _ h (by decide) (by rw [sampleBase_size]; exact hs _ h)

theorem sample_get (j : Nat) (hj : ∀ e ∈ sampleWords, j < e.1 ∨ e.1 + 8 ≤ j := by decide) :
    sampleInput.get! j = sampleBase.get! j :=
  get_writeAll j _ _ hj

theorem sample_u256At (k : Nat) (v0 v1 v2 v3 : UInt64)
    (h : (k, v0) ∈ sampleWords ∧ (k + 8, v1) ∈ sampleWords ∧ (k + 16, v2) ∈ sampleWords ∧
      (k + 24, v3) ∈ sampleWords := by decide) :
    u256At sampleInput k = Trjitt.Compile.val4 v0 v1 v2 v3 := by
  unfold u256At
  rw [sample_rd k v0 h.1, sample_rd _ v1 h.2.1, sample_rd _ v2 h.2.2.1, sample_rd _ v3 h.2.2.2]


theorem zeros_size : (⟨Array.replicate 31216 0⟩ : ByteArray).size = 31216 :=
  Array.size_replicate

theorem sampleBase_get20744 : sampleBase.get! 20744 = 255 :=
  Trjitt.Ir.byteArray_get!_set!_self_pb _ _ _ (by simp only [ByteArray.size_set!, zeros_size]; decide)

theorem sampleBase_get10344 : sampleBase.get! 10344 = 255 := by
  rw [sampleBase, Trjitt.Ir.byteArray_get!_set!_ne_pb _ _ _ _ (by decide)]
  exact Trjitt.Ir.byteArray_get!_set!_self_pb _ _ _ (by simp only [ByteArray.size_set!, zeros_size]; decide)

theorem sampleBase_get9 : sampleBase.get! 9 = 1 := by
  rw [sampleBase, Trjitt.Ir.byteArray_get!_set!_ne_pb _ _ _ _ (by decide),
    Trjitt.Ir.byteArray_get!_set!_ne_pb _ _ _ _ (by decide)]
  exact Trjitt.Ir.byteArray_get!_set!_self_pb _ _ _ (by rw [zeros_size]; decide)

/-- A call of `transfer(2, 7)` from address `1`. -/
def sampleCtx : CallContext :=
  { caller := 1, recipient := 0, value := 0
    calldata := [0xa9, 0x05, 0x9c, 0xbb] ++ ((Nat.toU256 2).toBytes ++ (Nat.toU256 7).toBytes)
    code := code, depthLeft := 1024, isStatic := false, tx := default, block := default }

/-- Key `1` names address `1`, every other key address `2`. -/
def sampleNames (k : Nat) : U256 := if k = 1 then (1 : Address).toU256 else Nat.toU256 2

/-- Address `1` holds 100, every other slot 5. -/
def sampleStore (x : U256) : U256 :=
  if x = balanceSlot (1 : Address).toU256 then Nat.toU256 100 else Nat.toU256 5

set_option maxRecDepth 100000 in
/-- The hypotheses of `transfer_refines` other than the frame state's are met together: the
sample call is a `transfer` call of the deployed code with no value, and the sample input, names
and storage are related to it by the mapping. -/
example : ∃ args : Bytes, sampleCtx.code = code ∧ args.length = 64 ∧
    sampleCtx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args ∧ sampleCtx.value = 0 ∧
    CallRel sampleNames sampleCtx sampleInput ∧ Holds sampleNames sampleStore sampleInput := by
  have h16 : u256At sampleInput 16 = 1 := sample_u256At 16 1 0 0 0
  have h10432 : u256At sampleInput 10432 = 1 := sample_u256At 10432 1 0 0 0
  have h20832 : u256At sampleInput 20832 = 2 := sample_u256At 20832 2 0 0 0
  refine ⟨(Nat.toU256 2).toBytes ++ (Nat.toU256 7).toBytes, rfl, rfl, rfl, rfl,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [sampleInput, writeAll_size, sampleBase_size]
  · exact sample_rd 0 3
  · rw [sample_get 9, sampleBase_get9]; decide
  · exact sample_rd 88 0
  · rw [sample_get 10344, sampleBase_get10344]
  · exact sample_rd 10424 64
  · rw [sample_get 20744, sampleBase_get20744]
  · exact sample_rd 20824 64
  · exact sample_rd 31144 32
  · rw [sample_rd 16 1, sample_rd 10432 1]
  · rw [sample_rd 24 0, sample_rd 10440 0]
  · rw [sample_rd 32 0, sample_rd 10448 0]
  · rw [sample_rd 40 0, sample_rd 10456 0]
  · rw [h16]; rfl
  · rw [h20832]; decide +kernel
  · rw [sample_u256At 31152 7 0 0 0]; decide +kernel
  · rw [sample_u256At 10464 100 0 0 0, h10432]; decide +kernel
  · rw [sample_u256At 20864 5 0 0 0, h20832]; decide +kernel
  · rw [h10432, h20832]; decide +kernel


#assert_std_axioms transfer_refines transfer_refines_iff

end Dreggference.Evm.Weth9Solana
