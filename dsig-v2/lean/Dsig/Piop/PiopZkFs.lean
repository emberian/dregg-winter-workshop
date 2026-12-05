/-
# `Dsig.Piop.PiopZkFs` — the Fiat-Shamir channel of the hiding-mode verifier

The channel `Dsig.Piop.ZkVerifier.verifyZk` runs on in Rust: `ZkPiopProof::from_bytes` (the
proof parsed before anything is checked), the shape checks at the top of `verify_zk`, and the
`Transcript` of `Dsig.Piop.PiopFs`. The KAT gives the proof bytes up to the WHIR openings, so
the parse here is `from_bytes` on that prefix: commitments are opaque blobs (their own parse is
the commitment scheme's) and every byte must be consumed.

The parsed proof is laid out as the queue of items the verifier asks for, in transcript order:
commitments, list lengths (`count`: the number of rounds of a sum-check, the number of tables of
the channel check) and messages. Only the KAT uses this file; no theorem depends on it.
-/
import Dsig.Piop.PiopZkVerifier
import Dsig.Piop.PiopFs

namespace Dsig.Piop.PiopZkFs

open Dsig.Ir Dsig.Piop.Verifier Dsig.Piop.ZkVerifier Dsig.Piop.PiopFs

set_option autoImplicit false

/-! ## 1. `from_bytes` on the proof up to its openings -/

/-- A masked sum-check: `S_G`, the rounds, the mask values. -/
structure ScMsg where
  maskSum : Ext5
  rounds : List (List Ext5)
  maskEvals : List Ext5

structure ZkProofData where
  batch : List UInt8
  psi : Option (List UInt8)
  zerochecks : List (ScMsg × List Ext5)
  invChecks : List (ScMsg × List Ext5 × List Ext5)
  channel : Option (ScMsg × List (List Ext5 × List Ext5))
  /-- The second-phase commitment, after everything else (`ZkPiopProof::phase2`). -/
  phase2 : Option (List UInt8)

abbrev P := StateT (List UInt8) (Except ZErr)

def takeB (n : Nat) : P (List UInt8) := do
  let bs ← get
  if n ≤ bs.length then do set (bs.drop n); pure (bs.take n) else throw (.parse "truncated")

def u32 : P Nat := do return leNat (← takeB 4)

/-- A length for items of at least `minItem` bytes, bounded by the input left. -/
def countP (minItem : Nat) : P Nat := do
  let n ← u32
  if n * minItem > (← get).length then throw (.parse "count") else pure n

def flagP : P Bool := do
  match ← takeB 1 with
  | [0] => pure false
  | [1] => pure true
  | _ => throw (.parse "flag")

def extP : P Ext5 := do
  match decodeExt (← takeB 40) with
  | .ok x => pure x
  | .error _ => throw (.parse "noncanonical")

def repeatP {α : Type} (p : P α) : Nat → P (List α)
  | 0 => pure []
  | n + 1 => do let x ← p; let xs ← repeatP p n; pure (x :: xs)

def extsP : P (List Ext5) := do repeatP extP (← countP 40)

def scP : P ScMsg := do
  let ms ← extP
  let rounds ← repeatP extsP (← countP 4)
  let me ← extsP
  pure ⟨ms, rounds, me⟩

def blobP : P (List UInt8) := do takeB (← countP 1)

def proofP : P ZkProofData := do
  let batch ← blobP
  let psi ← if ← flagP then some <$> blobP else pure none
  let zc ← repeatP (do let sc ← scP; let ce ← extsP; pure (sc, ce)) (← countP 4)
  let inv ← repeatP (do let sc ← scP; let ce ← extsP; let pe ← extsP; pure (sc, ce, pe)) (← countP 4)
  let ch ← if ← flagP then do
      let sc ← scP
      let tes ← repeatP (do let ce ← extsP; let pe ← extsP; pure (ce, pe)) (← countP 8)
      pure (some (sc, tes))
    else pure none
  let p2 ← if (← get).isEmpty then pure none else some <$> blobP
  pure ⟨batch, psi, zc, inv, ch, p2⟩

def parseProof (bs : List UInt8) : Except ZErr ZkProofData := do
  let (p, rest) ← proofP.run bs
  if rest.isEmpty then .ok p else .error (.parse "trailing")

/-! ## 2. The queue and the channel -/

inductive Item where
  | msg (vs : List Ext5)
  | cnt (n : Nat)
  | blob (bs : List UInt8)

def scItems (sc : ScMsg) : List Item :=
  [.cnt sc.rounds.length, .msg [sc.maskSum]] ++ sc.rounds.map .msg ++ [.msg sc.maskEvals]

/-- The queue; `external` is the caller's bytes of a second phase, received after the batch, and
`nGkr` is the number of bus tables whose channel entries carry `psi` evaluations (later channel
entries belong to eval tables and must carry empty `psi` lists). -/
def items (p : ZkProofData) (external : Option (List UInt8)) (nGkr : Nat) : List Item :=
  [.blob p.batch] ++ (match external with | some e => [.blob e] | none => []) ++
  (match p.phase2 with | some b => [.blob b] | none => []) ++
  (match p.psi with | some b => [.blob b] | none => []) ++
  p.zerochecks.flatMap (fun (sc, ce) => scItems sc ++ [.msg ce]) ++
  p.invChecks.flatMap (fun (sc, ce, pe) => scItems sc ++ [.msg ce, .msg pe]) ++
  (match p.channel with
    | some (sc, tes) =>
      [.cnt tes.length] ++ scItems sc ++
      (tes.take nGkr).flatMap (fun (ce, pe) => [.msg ce, .msg pe]) ++
      (tes.drop nGkr).flatMap (fun (ce, pe) => [.msg ce, .cnt pe.length])
    | none => [])

def zfsChan : ZChan Ext5 (FsSt × List Item) where
  recv s label n := match s.2 with
    | .msg vs :: q => if vs.length = n then .ok (vs, (absorb s.1 label (vs.flatMap extBytes), q))
        else .error .shape
    | _ => .error (.parse "queue")
  count s n := match s.2 with
    | .cnt k :: q => if k = n then .ok (s.1, q) else .error .shape
    | _ => .error (.parse "queue")
  blob s label := match s.2 with
    | .blob bs :: q => .ok (absorb s.1 label bs, q)
    | _ => .error (.parse "queue")
  draw s := match challengeExt s.1 with
    | .ok (x, t) => .ok (x, (t, s.2))
    | .error _ => .error (.parse "sampling")
  pubs s label cols := .ok (cols.foldl (fun t vs => absorb t label (vs.flatMap (fun v => le64 v.val))) s.1, s.2)

/-- `X^l` in `Ext5`. -/
def ext5Limb (l : Nat) : Ext5 :=
  ⟨if l = 0 then Fp61.one else Fp61.zero, if l = 1 then Fp61.one else Fp61.zero,
   if l = 2 then Fp61.one else Fp61.zero, if l = 3 then Fp61.one else Fp61.zero,
   if l = 4 then Fp61.one else Fp61.zero⟩

/-- The Lean verdict on a proof prefix: parse, the shape checks of `verify_zk`, then `verifyZk`
on the Fiat-Shamir channel, with `K` bus terms per committed inverse. With a second phase, `external` is the caller's bytes and `pub2` the
verifier's second-phase public columns at the challenge. -/
def verifyZkBytes (protocol descBytes : List UInt8) (d : CanonicalDescriptor) (pub : TableAssignment)
    (K : Nat) (external : List UInt8) (pub2 : Ext5 → TableAssignment) (proof : List UInt8) :
    Except ZErr (ZClaims Ext5) := do
  let p ← parseProof proof
  let bus := !(gkrTables d).isEmpty
  let chan := bus || !(evalTables d).isEmpty
  if p.zerochecks.length ≠ (zcTables d).length || p.invChecks.length ≠ (gkrTables d).length ||
      p.channel.isSome ≠ chan || p.psi.isSome ≠ bus ||
      p.phase2.isSome ≠ !(secondColumns d isCommittedCol).isEmpty then throw .shape
  let ext := if d.secondPhase.isSome then some external else none
  verifyZk ext5Base ext5Limb zfsChan d pub K pub2
    (initState protocol descBytes d pub [] [], items p ext (gkrTables d).length)

end Dsig.Piop.PiopZkFs
