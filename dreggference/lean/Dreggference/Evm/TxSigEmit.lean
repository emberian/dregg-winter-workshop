-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Recording
import Dreggference.Evm.TxSigLink
import Dreggference.Evm.SlabSolve
import Dsig.Sidecar.Secp256k1Witness

/-!
# `evm-sig-emit`: a recorded block's signatures as instances of `TxSigLink.senders_linked`

`evm-sig-emit <recording dir> [<outDir> [<linked copies> [sat]]]` reads a block recorded by
`consensus/ethcap` and, for every transaction, builds what the signature path proves it from and
evaluates each hypothesis of `TxSigLink.senders_linked` that is a statement about data:

* the public words `io` of its signature circuit `TxSigCircuit.sigCircuit len` (`len` the length
  of `TxSig.sigPayload tx`): the sender Jaune's `recoverSender` gives, the key
  `Dsig.Curves.Secp256k1.ecrecover` recovers, the signing hash, `r`, `s`, the parity, the payload;
* a witness of the circuit, solved from `io` (`SlabSolve.solve`), and `SlabSolve.checkB` on it:
  `(sigCircuit len).Sat io w` (`SlabSolve.checkB_sat`);
* `decodedB`, which decides `TxSigCircuit.Decoded len io chainId tx snd` (`decodedB_decoded`);
* word 6 below 2;
* Dsig's `ecrecover` of words 3 to 6 giving words 1 and 2 (what `Linked` and the sidecar's batch
  give through `linked_ecrecover`), and `keyAddress` of the key being the sender;
* the sidecar's input vector for the same integers (`Dsig.Sidecar.Secp256k1.Witness.witness`) and
  the per-signature circuit's checks on it (`checksVanish`).

It prints the block's transactions by kind and shape, how many meet every hypothesis, how many
were in the case of the signature circuit this one replaced (an EIP-1559 call without call data or
access list), and the circuits' sizes by payload length.

With an output directory it writes, for the first `<linked copies>` (default 8) transactions:
`evm_sig_<N>.link.wit` (the sidecar's input vectors, 1,943 elements of 32 little-endian bytes each),
`evm_sig_<N>.link.bits` (each copy's 1,281 linked bits, one byte each: `LinkVals.bit` of
`TxSigLink.sigVals io`), `evm_sig_<N>.link.pub` (each copy's seven head words, 28 little-endian
64-bit limbs) and, with `sat`, per transaction `evm_sig_<N>.<i>.pub` and `.sat` (the signature
circuit's public limbs and witness words). `dsig-sidecar`'s test `evm_sig_link` proves the linked
batch on the vectors, computes the receiver's MACs from the bits and verifies against them.
-/

namespace Dreggference.Evm.TxSigEmit
open Jaune Recording
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.TxSig Dreggference.Evm.TxSigCircuit Dreggference.Evm.TxSigLink
open Dsig.Compiler.SlabCircuit
set_option autoImplicit false

/-- A 256-bit word as four little-endian 64-bit limbs. -/
def limbs64 (n : Nat) : List (BitVec 64) := (List.range 4).map fun i => BitVec.ofNat 64 (n / 2 ^ (64 * i))

/-- Bytes as 64-bit limbs, eight to a limb, least significant first; the last limb zero-padded. -/
def packLE (bs : Array UInt8) : List (BitVec 64) :=
  (List.range ((bs.size + 7) / 8)).map fun k =>
    BitVec.ofNat 64 ((List.range 8).foldl (fun acc j => acc + (bs.getD (8 * k + j) 0).toNat <<< (8 * j)) 0)

def bytesOf (ws : List (BitVec 64)) : ByteArray := ws.foldl (fun b (x : BitVec 64) =>
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty

/-! ## Deciding the hypotheses -/

/-- Decides `TxSig.Parity chainId tx y`. -/
def parityB (chainId : UInt64) (tx : Jaune.Transaction) (y : Nat) : Bool :=
  match tx.type with
  | .legacy _ _ => tx.v == 35 + 2 * chainId.toNat + y || tx.v == 27 + y
  | _ => tx.v == y

theorem parityB_parity {chainId : UInt64} {tx : Jaune.Transaction} {y : Nat}
    (h : parityB chainId tx y = true) : Parity chainId tx y := by
  unfold parityB at h
  split at h
  · rename_i gp to ht
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
    exact h.elim (Parity.eip155 ht) (Parity.pre155 ht)
  · rename_i hn
    exact Parity.typed (fun gp to ht => hn gp to ht) (beq_iff_eq.1 h)

/-- Decides `TxSigCircuit.Decoded len io chainId tx snd`. -/
def decodedB (len : Nat) (io : List (BitVec 64)) (chainId : UInt64) (tx : Jaune.Transaction) (snd : Address) :
    Bool :=
  sigBytes io len == sigPayload tx && Sym.pubNat io 0 == snd.toNat && Sym.pubNat io 4 == tx.r.toU256.toNat &&
    Sym.pubNat io 5 == tx.s.toU256.toNat && parityB chainId tx (Sym.pubNat io 6)

/-- **What `decodedB` decides.** -/
theorem decodedB_decoded {len : Nat} {io : List (BitVec 64)} {chainId : UInt64} {tx : Jaune.Transaction}
    {snd : Address} (h : decodedB len io chainId tx snd = true) : Decoded len io chainId tx snd := by
  simp only [decodedB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp, hs⟩, hr⟩, hss⟩, hy⟩ := h
  exact ⟨hp, hs, hr, hss, parityB_parity hy⟩

#assert_std_axioms decodedB_decoded

/-- The parity a transaction's `v` holds, by its kind. -/
def parityOf (chainId : UInt64) (tx : Jaune.Transaction) : Nat :=
  match tx.type with
  | .legacy _ _ => if tx.v = 27 ∨ tx.v = 28 then tx.v - 27 else tx.v - 35 - 2 * chainId.toNat
  | _ => tx.v

/-! ## Kinds and shapes -/

/-- A transaction's kind and shape, for the coverage table. -/
def kindOf (tx : Jaune.Transaction) : String :=
  let d := if tx.data.isEmpty then "no data" else "data"
  let al (xs : AccessList) := if xs.isEmpty then "" else ", access list"
  match tx.type with
  | .legacy _ to =>
    (if tx.v = 27 ∨ tx.v = 28 then "legacy (before EIP-155)" else "legacy (EIP-155)") ++
      (if to.isNone then ", creation" else s!", {d}")
  | .eip2930 _ _ to xs => "EIP-2930" ++ (if to.isNone then ", creation" else s!", {d}") ++ al xs
  | .eip1559 _ _ _ to xs => "EIP-1559" ++ (if to.isNone then ", creation" else s!", {d}") ++ al xs
  | .eip4844 _ _ _ _ xs _ _ => s!"EIP-4844, {d}" ++ al xs
  | .eip7702 _ _ _ _ xs _ => s!"EIP-7702, {d}" ++ al xs

/-- The case of the signature circuit this one replaced: an EIP-1559 call with no call data and
no access list. -/
def plain1559 (tx : Jaune.Transaction) : Bool :=
  match tx.type with
  | .eip1559 _ _ _ (some _) [] => tx.data.isEmpty
  | _ => false

/-- One transaction's instance. -/
structure Inst where
  index : Nat
  len : Nat
  io : List (BitVec 64)
  wit : Array (BitVec 64)
  side : Array Dsig.Curves.Secp256k1.K

/-- Every hypothesis on one transaction; the instance, or the first hypothesis that fails. -/
def instOf (c : SlabCircuit) (chainId : UInt64) (i : Nat) (tx : Jaune.Transaction) : Except String Inst := do
  let pay := sigPayload tx
  let len := pay.length
  let some h := tx.signingHash | throw "no signing hash"
  let snd ← match recoverSender chainId tx with
    | .ok s => pure s
    | .error _ => throw "recoverSender fails"
  let r := tx.r.toU256.toNat
  let s := tx.s.toU256.toNat
  let y := parityOf chainId tx
  let some Q := Dsig.Curves.Secp256k1.ecrecover h.toNat r s y | throw "Dsig's ecrecover gives no key"
  let io := limbs64 snd.toNat ++ limbs64 Q.1 ++ limbs64 Q.2 ++ limbs64 h.toNat ++ limbs64 r ++ limbs64 s ++
    limbs64 y ++ packLE pay.toArray
  unless decodedB len io chainId tx snd do throw "Decoded fails"
  unless Sym.pubNat io 6 < 2 do throw "word 6 is not a bit"
  let v := sigVals io
  unless Dsig.Curves.Secp256k1.ecrecover v.e v.r v.s v.v == some (v.qx, v.qy) do throw "ecrecover of the words"
  unless keyAddress (v.qx, v.qy) == some snd do throw "the key's address is not the sender"
  let wit ← match SlabSolve.solve c [] (c.pubIoWords.zip io) with
    | .ok w => pure w
    | .error e => throw s!"witness: {e}"
  unless SlabSolve.checkB c io (fun k => wit.getD k 0#64) do
    throw s!"the witness does not satisfy the circuit: {SlabSolve.firstFailure c io (fun k => wit.getD k 0#64)}"
  let some side := Dsig.Sidecar.Secp256k1.Witness.witness Q h.toNat r s y | throw "no sidecar input vector"
  unless Dsig.Sidecar.checksVanish Dsig.Sidecar.Secp256k1.circuit side do
    throw "the sidecar circuit's checks do not vanish"
  return ⟨i, len, io, wit, side⟩

def run (dir : String) (out : Option String) (copies : Nat) (sat : Bool) : IO UInt32 := do
  let r ← load dir
  let chainId := r.block.chainId
  let mut circuits : Std.HashMap Nat SlabCircuit := {}
  let mut kinds : Std.HashMap String (Nat × Nat) := {}
  let mut insts : Array Inst := #[]
  let mut failed : Array (Nat × String) := #[]
  let mut plain := 0
  let mut rows := 0
  let mut bytes := 0
  let t0 ← IO.monoMsNow
  for raw in r.transactions, i in [0:r.transactions.size] do
    let tx ← match decodeRaw raw with
      | .ok tx => pure tx
      | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    let len := (sigPayload tx).length
    let c ← match circuits[len]? with
      | some c => pure c
      | none =>
        let c := sigCircuit len
        circuits := circuits.insert len c
        pure c
    let k := kindOf tx
    let (n, okN) := kinds.getD k (0, 0)
    if plain1559 tx then plain := plain + 1
    match instOf c chainId i tx with
    | .ok inst =>
      kinds := kinds.insert k (n + 1, okN + 1)
      rows := rows + c.andRows.length
      bytes := bytes + len
      if insts.size < copies then insts := insts.push inst
      else insts := insts.push { inst with wit := #[], side := #[] }
    | .error why =>
      kinds := kinds.insert k (n + 1, okN)
      failed := failed.push (i, why)
  let ms := (← IO.monoMsNow) - t0
  let total := r.transactions.size
  IO.println s!"block {r.number}: {total} transactions; every hypothesis of senders_linked that is data holds on \
    {insts.size}; {failed.size} fail: {failed.toList}; {ms} ms"
  IO.println s!"the replaced circuit's case (EIP-1559 call, no call data, no access list): {plain} of {total}"
  IO.println "kind and shape | transactions | covered"
  for (k, (n, okN)) in kinds.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"{k} | {n} | {okN}"
  let lens := circuits.toList.map (·.1)
  let blocksOf (len : Nat) := len / 136 + 1
  IO.println s!"signature circuits: {circuits.size} payload lengths ({lens.foldl min (lens.headD 0)} to \
    {lens.foldl max 0} bytes), {(lens.map blocksOf).eraseDups.length} sponge block counts; {bytes} payload bytes, {(insts.map fun x => blocksOf x.len + 1).foldl (· + ·) 0} \
    Keccak-f permutations in rows; {rows} AND rows in all"
  for len in [lens.foldl min (lens.headD 0), lens.foldl max 0] do
    if let some c := circuits[len]? then
      IO.println s!"  payload of {len} bytes: {c.numWords} words, {c.andRows.length} AND rows, \
        {c.pubIoWords.length} public limbs, {blocksOf len + 1} Keccak-f"
  if let some o := out then
    IO.FS.createDirAll o
    let linked := insts.extract 0 copies
    let name := s!"{o}/evm_sig_{r.number}"
    let mut wit := ByteArray.empty
    let mut bits := ByteArray.empty
    let mut pub : List (BitVec 64) := []
    for x in linked do
      wit := wit ++ Dsig.Sidecar.encodeWitness x.side
      let v := sigVals x.io
      for t in [0:1281] do
        bits := bits.push (if v.bit t then 1 else 0)
      pub := pub ++ x.io.take payBase
      if sat then
        IO.FS.writeBinFile s!"{name}.{x.index}.pub" (bytesOf x.io)
        IO.FS.writeBinFile s!"{name}.{x.index}.sat" (bytesOf x.wit.toList)
    IO.FS.writeBinFile s!"{name}.link.wit" wit
    IO.FS.writeBinFile s!"{name}.link.bits" bits
    IO.FS.writeBinFile s!"{name}.link.pub" (bytesOf pub)
    IO.println s!"wrote {name}.link.wit ({wit.size} bytes), .link.bits ({bits.size}), .link.pub \
      {if sat then "and .<i>.pub/.sat " else ""}for transactions {linked.toList.map (·.index)}"
  return if failed.isEmpty then 0 else 1

end Dreggference.Evm.TxSigEmit

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => Dreggference.Evm.TxSigEmit.run dir none 0 false
  | [dir, out] => Dreggference.Evm.TxSigEmit.run dir (some out) 8 false
  | [dir, out, n] => Dreggference.Evm.TxSigEmit.run dir (some out) n.toNat! false
  | [dir, out, n, "sat"] => Dreggference.Evm.TxSigEmit.run dir (some out) n.toNat! true
  | _ => IO.eprintln "usage: evm-sig-emit <recording dir> [<outDir> [<linked copies> [sat]]]"; return 2
