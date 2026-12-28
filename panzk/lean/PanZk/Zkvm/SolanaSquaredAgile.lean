-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.SemVmBook
import PanZk.ZkLean.AgileVerifierEnv
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgram
import PanZk.Zkvm.ProofFission.Program

/-!
# An agile-verifier account as a ClosingBook lane-18 program

Verifies every move of an account whose verifier can be replaced without changing the account's
identity (`PanZk.ZkLean.AgileVerifier`, `AgileVerifierChain`, `AgileVerifierMachine`).

The account's key is a `ProvenKey::bound_vk()` (`StateAbi ⟨4, 17⟩`, ClosingBook lane 18) naming the
two shapes of this book (`agile-step` and `agile-upgrade`) and the hash of its `Terms` (including
the pinned `AgileVerifierEnv` root/depth and the descriptor digest of a `zkLeanSemBook` shard proof).

## Architecture (22 regions, 0..21)

* `0..8`: `TransparentMachine.machineBook.srcs` (`childM`) — verifies each `LastWireProof` shard of
  a sharded `ZoleanCertDag` (`DRGLINK/BUS/v1`) recursively in O(1) steps per shard.
* `9..10`: `climb` and `sig` — one-time hash signature verification (`SigOk`, `keyDepth = 10`) under
  `bookInterp`.
* `11..13`: canonical ZkLean expression hashing for `Bits` (0..256 bits, including `finder`), unary
  `Nat`, and the full `AgileVerifier` AST (`Tm`, `Fm`, `Code`, `Tms`, `Ports`, `Lbls`) together with
  exact `steps(Code)` accounting.
* `14..16`: full `AgileVerifierMachine` interpreter (`Tm.eval` over 256-bit `DW` words with checked
  add/mul/alu64/`SigOk`, `Fm.check`, `Code.go` with loops, Fiat-Shamir `absorb`/`fsChal` over
  arbitrary `rounds`, and `Tms` evaluation for `view` / `Translation.there.to`).
* `17..18`: `DRGLINK/BUS/v1` 384-bit bus-port chain + `ShardedReceiver.checkPorts` over a
  pre-populated write-once exported-ports table, verifying multi-shard `.zolean` DAGs for
  `AdmitsVerifier`, `Migrates`, and finder-named `ParetoEquiv ∧ finder = finder`.
* `19`: `entryProg` dispatching `Init` (0), `Fund` (1), `Deposit` (2), `Step` (3), `Replace` (4),
  `Improve` (5) and `Defer` (6) under `StateAbi ⟨4, 17⟩`.
* `20..21`: the products of 256-bit and of 64-bit words. A proof ties the four words of each product of a lane to the multiplier
  one by one, in every lane that the region has room for, whether the lane multiplies or not. So the interpreter and the AST
  have none of their own and call these, which need a lane for each product alone.

## Deferral

The account commits to two verifiers, as `AgileVerifier.Cell'` has them: the one in force and the one
that its root is written for. The first block of its commitment is the hash of their digests
(`heldM`). `Defer` puts a better one in force for a prize and leaves the root, the steward and the
second verifier as they are, so whoever finds it needs no opening of the state. It checks what
`Run'.defer` asks: `AdmitsVerifier`, `ParetoEquiv` and `Migrates`, the last two from the verifier that
the root is written for. `Step` runs that verifier, so nothing the holder could do before is taken
away. `Replace`, which the holder signs, and `Improve` write the root anew.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
  (Word Dg DW readD allocD sameD hashD chainM dwAt muxD amountM linkM sigSum keyDepth eqD belowM add256M)
open PanZk.Zkvm.SolanaSquared.Fold
  (childM wordM fourM nameWords settledAt)
open PanZk.ZkLean.SemVmBook
  (domLvlNode domExprNode domZoleanPre domZoleanGoal domDrgLinkA domDrgLinkB)
open PanZk.ZkLean.AgileVerifierEnv

set_option autoImplicit false

/-! ## Region IDs (after `TransparentMachine.machineBook` 0..8) -/

def climbId    : Nat := 9
def sigId      : Nat := 10
def bitsId     : Nat := 11
def natId      : Nat := 12
def astId      : Nat := 13
def evalTmId   : Nat := 14
def evalCodeId : Nat := 15
def auxLoopId  : Nat := 16
def busPortId  : Nat := 17
def checkDagId : Nat := 18
def entryId    : Nat := 19
def mul256Id   : Nat := 20
def mul64Id    : Nat := 21

/-- The product of two words, low and high (region `mul64Id`). -/
def mul64M (a b : W .u64) : SemM (W .u64 × W .u64) := do
  let k ← constW (BitVec.ofNat 64 mul64Id)
  let r ← callW k a b
  consReadW r.toConsPtr

/-- `21`: the two words of `arg0 * arg1`. -/
def mul64Prog : SemM (W .u64) := do
  let a ← arg0W
  let b ← arg1W
  let m ← ProofFission.Book.mulW a b
  let c ← consAllocW m.1 m.2
  pure c.fromConsPtr

/-- The first word of the salt that the counterparty account signs on `Improve`: `SSQPORT1`. -/
def portTag : Word := 0x3154524f50515353#64

/-- Cost charged for one signature term in `agile::steps` (`1 + SIGNATURE_STEPS`). -/
def sigStepCost : Nat := 513

/-- A program of `2 ^ stepBits` steps or more is none that this book counts. -/
def stepBits : UInt8 := 61

/-- Fold bitwise OR over a list of wires. -/
def orAllW {α : SemTy} (init : W α) (xs : List (W α)) : SemM (W α) :=
  xs.foldlM orW init

/-! ## Dictionary of `AgileVerifierEnv` constants in the heap -/

/-- The 32 constants needed to build `AdmitsVerifier`, `Migrates`, and `ParetoEquiv ∧ f = f`
goals over `AgileVerifierEnv.env`, stored at heap cells `dict + 2 * i`. -/
inductive K where
  | and | natZero | natSucc | bitsNil | bitsB0 | bitsB1
  | portsNil | portsCons | lblsNil | lblsCons
  | codeSet | codeAssert | codeSeq | codeLoop
  | tmLit | tmReg | tmRd | tmHash | tmAdd | tmMul | tmOp | tmSig | tmExt
  | fmTt | fmEq | fmAnd | fmOr
  | tmsNil | tmsCons
  | admits | migrates | pareto | eqBits
  deriving DecidableEq, Repr

def K.id : K → Nat
  | .and        => 6
  | .natZero    => 16
  | .natSucc    => 17
  | .bitsNil    => 20
  | .bitsB0     => 21
  | .bitsB1     => 22
  | .portsNil   => iPortsNil
  | .portsCons  => iPortsCons
  | .lblsNil    => iLblsNil
  | .lblsCons   => iLblsCons
  | .codeSet    => iCodeSet
  | .codeAssert => iCodeAssert
  | .codeSeq    => iCodeSeq
  | .codeLoop   => iCodeLoop
  | .tmLit      => iTmLit
  | .tmReg      => iTmReg
  | .tmRd       => iTmRd
  | .tmHash     => iTmHash
  | .tmAdd      => iTmAdd
  | .tmMul      => iTmMul
  | .tmOp       => iTmOp
  | .tmSig      => iTmSig
  | .tmExt      => iTmExt
  | .fmTt       => iFmTt
  | .fmEq       => iFmEq
  | .fmAnd      => iFmAnd
  | .fmOr       => iFmOr
  | .tmsNil     => iTmsNil
  | .tmsCons    => iTmsCons
  | .admits     => iAdmitsVerifier
  | .migrates   => iMigrates
  | .pareto     => iParetoEquiv
  | .eqBits     => 1

def plain : List K :=
  [.and, .natZero, .natSucc, .bitsNil, .bitsB0, .bitsB1,
   .portsNil, .portsCons, .lblsNil, .lblsCons,
   .codeSet, .codeAssert, .codeSeq, .codeLoop,
   .tmLit, .tmReg, .tmRd, .tmHash, .tmAdd, .tmMul, .tmOp, .tmSig, .tmExt,
   .fmTt, .fmEq, .fmAnd, .fmOr,
   .tmsNil, .tmsCons,
   .admits, .migrates, .pareto]

def K.at (c : K) : Nat := if c = .eqBits then plain.length else plain.idxOf c

/-- Heap cell where the dictionary starts (`33 * 2 = 66` cells: `64 .. 129`). -/
def dict : Nat := 64

def constK (c : K) : SemM DW := do
  let p ← constW (BitVec.ofNat 64 (dict + 2 * c.at))
  readD p

/-- Hash of `Expr.app f a` for closed constructor/predicate expressions. -/
def appM (f a : DW) : SemM DW := do
  let p ← hashD f a
  let dom ← constW domExprNode
  let tag ← constW 4#64
  let zero ← constW 0#64
  hashD ⟨dom, tag, p.a, p.b⟩ ⟨p.c, p.d, zero, zero⟩

def plainM (expr three zero : W .u64) (none_ : DW) : List K → SemM Unit
  | [] => pure ()
  | c :: l => do
    let i ← constW (BitVec.ofNat 64 c.id)
    let x ← hashD ⟨expr, three, i, zero⟩ none_
    let y ← constK c
    sameD y x
    plainM expr three zero none_ l

/-- Authenticate all 33 `AgileVerifierEnv` dictionary entries once per run. -/
def dictM : SemM Unit := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let three ← constW 3#64
  let five ← constW 5#64
  let six ← constW 6#64
  let lvl ← constW domLvlNode
  let expr ← constW domExprNode
  let z : DW := ⟨zero, zero, zero, zero⟩
  let none_ ← hashD ⟨lvl, five, zero, zero⟩ z
  plainM expr three zero none_ plain
  -- `Eq.{1} Bits` for finder-named `ParetoEquiv ∧ f = f`.
  let l0 ← hashD ⟨lvl, zero, zero, zero⟩ z
  let l1 ← hashD ⟨lvl, one, l0.a, l0.b⟩ ⟨l0.c, l0.d, zero, zero⟩
  let p ← hashD l1 none_
  let us ← hashD ⟨lvl, six, p.a, p.b⟩ ⟨p.c, p.d, zero, zero⟩
  let eq ← constW 1#64
  let e ← hashD ⟨expr, three, eq, one⟩ us
  let bits ← constW 19#64
  let b ← hashD ⟨expr, three, bits, zero⟩ none_
  let x ← appM e b
  let y ← constK .eqBits
  sameD y x

/-! ## Regions 9 & 10: One-time signature verifier (`bookInterp.sg`) -/

/-- `9`: Merkle path climb (`keyDepth` levels). -/
def climbAgileProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let idx ← carryInW 0
  let v : DW := dwAt 3
  let w : DW := dwAt 7
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 climbId)
  let more ← neZeroW n
  let r ← withGuard more (do
    let s ← readD p
    let odd ← bit0W idx
    let l ← muxD odd s v
    let r ← muxD odd v s
    let v' ← hashD l r
    let l' ← muxD odd s w
    let r' ← muxD odd w s
    let w' ← hashD l' r'
    let idx' ← shrW idx 1
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW self p' n' (idx' :: (v'.wires ++ w'.wires)))
  let last ← ~w more
  let e ← withGuard last (do
    requireEqW idx zero
    let x ← allocD v
    let y ← allocD w
    consAllocW x.fromHashPtr y.fromHashPtr)
  muxW more r (⟨e.id⟩ : W .u64)

/-- `10`: Winternitz one-time signature verifier (one byte per lane, 32 lanes). -/
def sigAgileProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let m : DW := dwAt 2
  let acc : DW := dwAt 6
  let sum ← carryInW 8
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 sigId)
  let l₀ ← linkM zero m.a 0 p acc sum
  let p₁ ← addKW p 2#64
  let l₁ ← linkM zero m.a 2 p₁ l₀.1 l₀.2
  let p₂ ← addKW p 4#64
  let l₂ ← linkM zero m.a 4 p₂ l₁.1 l₁.2
  let p₃ ← addKW p 6#64
  let l₃ ← linkM zero m.a 6 p₃ l₂.1 l₂.2
  let a₀ ← shrW m.a 8
  let a₃ ← shlW m.b 56
  let ma ← a₀ ||w a₃
  let b₀ ← shrW m.b 8
  let b₃ ← shlW m.c 56
  let mb ← b₀ ||w b₃
  let c₀ ← shrW m.c 8
  let c₃ ← shlW m.d 56
  let mc ← c₀ ||w c₃
  let md ← shrW m.d 8
  let p' ← addKW p 8#64
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← withGuard more (callNextW self p' n' ([ma, mb, mc, md] ++ l₃.1.wires ++ [l₃.2]))
  let last ← ~w more
  let e ← withGuard last (do
    let t ← constW (BitVec.ofNat 64 sigSum)
    requireEqW l₃.2 t
    allocD l₃.1)
  muxW more r (⟨e.id⟩ : W .u64)

/-- Verify a one-time signature of message `l` under tree root `vk` at key index `nonce`. -/
def signedAgileM (l vk : DW) (nonce salt sig ksib zero : W .u64) : SemM Unit := do
  let kSig ← constW (BitVec.ofNat 64 sigId)
  let kClimb ← constW (BitVec.ofNat 64 climbId)
  let lanes ← constW 32#64
  let low ← constW 1023#64
  let place ← nonce &&w low
  let top ← constW (BitVec.ofNat 64 (2 ^ keyDepth))
  requireLtW place top
  let gen ← shrW nonce 10
  let start : DW := ⟨zero, gen, zero, zero⟩
  let msg ← hashD l ⟨salt, zero, zero, zero⟩
  let o ← callW kSig sig lanes (msg.wires ++ start.wires ++ [zero])
  let key ← readD o
  let depth ← constW (BitVec.ofNat 64 keyDepth)
  let c ← callW kClimb ksib depth (place :: (key.wires ++ key.wires))
  let pair ← consReadW c.toConsPtr
  let root ← readD pair.1
  sameD root vk

/-! ## Regions 11 & 12: Canonical `Bits` (0..256 bits) and unary `Nat` hashing -/

/-- `11`: Hash `arg0` bits of carried `x : DW` into `Bits` (`nil`/`b0`/`b1`), enforcing that
no high bits remain when `arg0 == 0`. If `arg1 == 1` (canonical integer literal), also enforces
that when `arg0 == 1`, `x.a == 1` (no leading zero bits). -/
def bits256Prog : SemM (W .u64) := do
  let n ← arg0W
  let canon ← arg1W
  let x : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 bitsId)
  let more ← neZeroW n
  let r ← withGuard more (do
    let isOne ← eqW n one
    let checkMsb ← isOne &&w (← neZeroW canon)
    let odd ← bit0W x.a
    withGuard checkMsb (requireW odd)
    let a ← (← shrW x.a 1) ||w (← shlW x.b 63)
    let b ← (← shrW x.b 1) ||w (← shlW x.c 63)
    let c ← (← shrW x.c 1) ||w (← shlW x.d 63)
    let d ← shrW x.d 1
    let t ← readD (← callW self (← n -w one) canon [a, b, c, d])
    let f ← muxD odd (← constK .bitsB1) (← constK .bitsB0)
    allocD (← appM f t))
  let last ← ~w more
  let e ← withGuard last (do
    let hi ← (← (← x.a ||w x.b) ||w x.c) ||w x.d
    requireEqW hi zero
    allocD (← constK .bitsNil))
  muxW more (⟨r.id⟩ : W .u64) ⟨e.id⟩

/-- `12`: Hash unary `Nat` (`Nat.zero` / `Nat.succ`). -/
def natProg : SemM (W .u64) := do
  let k ← arg0W
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 natId)
  let more ← neZeroW k
  let r ← withGuard more (do
    let t ← readD (← callW self (← k -w one) zero)
    allocD (← appM (← constK .natSucc) t))
  let last ← ~w more
  let e ← withGuard last (do allocD (← constK .natZero))
  muxW more (⟨r.id⟩ : W .u64) ⟨e.id⟩

def natHashM (v : W .u64) : SemM DW := do
  let zero ← constW 0#64
  let k ← constW (BitVec.ofNat 64 natId)
  readD (← callW k v zero)

def bitsHashM (bitlen canon : W .u64) (v : DW) : SemM DW := do
  let k ← constW (BitVec.ofNat 64 bitsId)
  readD (← callW k bitlen canon v.wires)

/-! ## Region 13: Unified AST expression hash + exact `steps` counter -/

/-- `13`: Given AST node at `arg0 = p`, returns `consAllocW exprHashPtr stepsCount`.
Node layout at `p`: `(tag, aux)` at `p`, child pointers at `p+1` (and `p+2` for `lit`/`sig`/`Ports.cons`). -/
def astProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 astId)
  let (tag, aux) ← consReadW p.toConsPtr
  let maxTag ← constW 22#64
  requireLeW tag maxTag
  let p1 ← addKW p 1#64
  let p2 ← addKW p 2#64

  let callAst := fun (q : W .u64) => do
    let res ← callW self q zero
    let (hp, st) ← consReadW res.toConsPtr
    let h ← readD hp
    pure (h, st)

  -- Tag dispatch helpers
  let isTag := fun (n : Nat) => do eqW tag (← constW (BitVec.ofNat 64 n))

  -- Classify arity & kind
  let isLit   ← isTag 0
  let isReg   ← isTag 1
  let isRd    ← isTag 2
  let isHash  ← isTag 3
  let isAdd   ← isTag 4
  let isMul   ← isTag 5
  let isOp    ← isTag 6
  let isSig   ← isTag 7
  let isExt   ← isTag 8
  let isTt    ← isTag 9
  let isEq    ← isTag 10
  let isAnd   ← isTag 11
  let isOr    ← isTag 12
  let isSet   ← isTag 13
  let isAss   ← isTag 14
  let isSeq   ← isTag 15
  let isLoop  ← isTag 16
  let isTmsN  ← isTag 17
  let isTmsC  ← isTag 18
  let isPrtN  ← isTag 19
  let isPrtC  ← isTag 20
  let isLblC  ← isTag 22

  let isBin ← orAllW isRd [isHash, isAdd, isMul, isEq, isAnd, isOr, isSeq, isTmsC, isOp, isLblC]
  let isUn  ← orAllW isSet [isAss, isLoop]

  -- Leaf literals / unary numerals (`lit`, `reg`, `ext`)
  let (hLit, sLit) ← withGuard isLit (do
    let v ← readD p2
    let b ← bitsHashM aux one v
    let h ← appM (← constK .tmLit) b
    pure (h, one))
  let (hReg, sReg) ← withGuard isReg (do
    let nr ← natHashM aux
    let h ← appM (← constK .tmReg) nr
    pure (h, one))
  let (hExt, sExt) ← withGuard isExt (do
    let nn ← natHashM aux
    let h ← appM (← constK .tmExt) nn
    pure (h, one))

  -- Unary child (`Code.set`, `Code.assert`, `Code.loop`)
  let (hUn, sUn) ← withGuard isUn (do
    let (c0, c1) ← consReadW p1.toConsPtr
    let (hc, sc) ← callAst c0
    let hSet ← withGuard isSet (appM (← constK .codeSet) hc)
    let hAss ← withGuard isAss (appM (← constK .codeAssert) hc)
    let (hLp, sLp) ← withGuard isLoop (do
      -- `aux` = loop count `n`, `c1` = canonical bitlen of `n`
      let maxLoop ← constW 256#64
      requireLeW aux maxLoop
      let bn ← bitsHashM c1 one ⟨aux, zero, zero, zero⟩
      let h1 ← appM (← constK .codeLoop) bn
      let h ← appM h1 hc
      let m ← mul64M aux sc
      requireEqW m.2 zero
      requireEqW (← shrW m.1 stepBits) zero
      let st ← m.1 +w one
      pure (h, st))
    let s1 ← sc +w one
    let h0 ← muxD isSet hSet hAss
    let h ← muxD isLoop hLp h0
    let s ← muxW isLoop sLp s1
    pure (h, s))

  -- Binary children (`rd`, `hash`, `add`, `mul`, `op`, `eq`, `and`, `or`, `seq`, `Tms.cons`, `Lbls.cons`)
  let (hBin, sBin) ← withGuard isBin (do
    let (ca, cb) ← consReadW p1.toConsPtr
    let (ha, sa) ← callAst ca
    let (hb, sb) ← callAst cb
    let sum ← sa +w sb
    let sum1 ← sum +w one
    let ctor ←
      muxD isRd (← constK .tmRd) (←
      muxD isHash (← constK .tmHash) (←
      muxD isAdd (← constK .tmAdd) (←
      muxD isMul (← constK .tmMul) (←
      muxD isEq (← constK .fmEq) (←
      muxD isAnd (← constK .fmAnd) (←
      muxD isOr (← constK .fmOr) (←
      muxD isSeq (← constK .codeSeq) (←
      muxD isTmsC (← constK .tmsCons) (← constK .tmRd)))))))))
    let isOpOrLbl ← isOp ||w isLblC
    let hStd ← withGuard (← ~w isOpOrLbl) (do appM (← appM ctor ha) hb)
    let hOp ← withGuard isOp (do
      -- `aux` = opcode `o` (low 8 bits) | bitlen (bits 8..16)
      let mask8 ← constW 255#64
      let o ← aux &&w mask8
      let bl ← shrW aux 8
      let bo ← bitsHashM bl one ⟨o, zero, zero, zero⟩
      let h1 ← appM (← constK .tmOp) bo
      appM (← appM h1 ha) hb)
    let hLbl ← withGuard isLblC (do
      let nn ← natHashM aux
      let h1 ← appM (← constK .lblsCons) nn
      appM (← appM h1 ha) hb)
    let h ← muxD isOp hOp (← muxD isLblC hLbl hStd)
    let isZeroStep ← isTmsC ||w isLblC
    let s ← muxW isZeroStep (← muxW isTmsC sum zero) sum1
    pure (h, s))

  -- `Tm.sig` (4 children)
  let (hSig, sSig) ← withGuard isSig (do
    let (pk, pm) ← consReadW p1.toConsPtr
    let (pr, ps) ← consReadW p2.toConsPtr
    let (hk, sk) ← callAst pk
    let (hm, sm) ← callAst pm
    let (hr, sr) ← callAst pr
    let (hs, ss) ← callAst ps
    let h1 ← appM (← constK .tmSig) hk
    let h2 ← appM h1 hm
    let h3 ← appM h2 hr
    let h ← appM h3 hs
    let base ← constW (BitVec.ofNat 64 sigStepCost)
    let s ← (← (← (← base +w sk) +w sm) +w sr) +w ss
    pure (h, s))

  -- `Ports.cons` (`aux = kind`, `p1 = (capBitlen, restPtr)`, `p2 = DW cap`)
  let hPrtC ← withGuard isPrtC (do
    let (bl, pr) ← consReadW p1.toConsPtr
    let cap ← readD p2
    let nk ← natHashM aux
    let bc ← bitsHashM bl one cap
    let (hr, _) ← callAst pr
    let h1 ← appM (← constK .portsCons) nk
    let h2 ← appM h1 bc
    appM h2 hr)

  -- Combine all arms cleanly
  let hOut ← muxD isLit hLit (←
             muxD isReg hReg (←
             muxD isExt hExt (←
             muxD isUn hUn (←
             muxD isBin hBin (←
             muxD isSig hSig (←
             muxD isPrtC hPrtC (←
             muxD isTt (← constK .fmTt) (←
             muxD isTmsN (← constK .tmsNil) (←
             muxD isPrtN (← constK .portsNil) (← constK .lblsNil))))))))))
  let sOut ← muxW isLit sLit (←
             muxW isReg sReg (←
             muxW isExt sExt (←
             muxW isUn sUn (←
             muxW isBin sBin (←
             muxW isSig sSig (←
             muxW isTt one zero))))))

  -- Every count is below `2 ^ stepBits`, so no sum of the counts of children above wraps.
  requireEqW (← shrW sOut stepBits) zero

  let hp ← allocD hOut
  let ret ← consAllocW hp.fromHashPtr sOut
  pure ret.fromConsPtr

/-! ## 256-bit arithmetic & `alu64` for `AgileVerifierMachine` -/

/-- Checked 256-bit multiply (`x * y < 2^256`) via `ProofFission.Book.mulW`. -/
def mul256M (zero : W .u64) (x y : DW) : SemM DW := do
  -- Partial products contributing to limbs 0..3; any product at limb >= 4 must be zero.
  let p00 ← ProofFission.Book.mulW x.a y.a
  let p01 ← ProofFission.Book.mulW x.a y.b
  let p10 ← ProofFission.Book.mulW x.b y.a
  let p02 ← ProofFission.Book.mulW x.a y.c
  let p11 ← ProofFission.Book.mulW x.b y.b
  let p20 ← ProofFission.Book.mulW x.c y.a
  let p03 ← ProofFission.Book.mulW x.a y.d
  let p12 ← ProofFission.Book.mulW x.b y.c
  let p21 ← ProofFission.Book.mulW x.c y.b
  let p30 ← ProofFission.Book.mulW x.d y.a
  -- High cross terms must all be zero
  let q13 ← ProofFission.Book.mulW x.b y.d
  let q22 ← ProofFission.Book.mulW x.c y.c
  let q31 ← ProofFission.Book.mulW x.d y.b
  let q23 ← ProofFission.Book.mulW x.c y.d
  let q32 ← ProofFission.Book.mulW x.d y.c
  let q33 ← ProofFission.Book.mulW x.d y.d
  let hiBad ← orAllW q13.1 [q13.2, q22.1, q22.2, q31.1, q31.2, q23.1, q23.2, q32.1, q32.2, q33.1, q33.2, p03.2, p12.2, p21.2, p30.2]
  requireEqW hiBad zero
  let one ← constW 1#64
  let addC := fun (a b : W .u64) => do
    let s ← a +w b
    let c ← muxW (← s <w a) one zero
    pure (s, c)
  -- Limb 0: p00.1
  -- Limb 1: p00.2 + p01.1 + p10.1
  let (l1a, c1a) ← addC p00.2 p01.1
  let (l1, c1b) ← addC l1a p10.1
  -- Only sums of carry bits fit unconditionally. The high halves are full
  -- words, and either addition here can contribute to limb 3.
  let (k1a, c1c) ← addC p01.2 p10.2
  let (k1, c1d) ← addC k1a (← c1a +w c1b)
  -- Limb 2: k1 + p02.1 + p11.1 + p20.1
  let (l2a, c2a) ← addC k1 p02.1
  let (l2b, c2b) ← addC l2a p11.1
  let (l2, c2c) ← addC l2b p20.1
  let bits ← (← c1c +w c1d) +w (← (← c2a +w c2b) +w c2c)
  let (k2a, c2d) ← addC p02.2 p11.2
  let (k2b, c2e) ← addC k2a p20.2
  let (k2, c2f) ← addC k2b bits
  -- Limb 3: k2 + p03.1 + p12.1 + p21.1 + p30.1 (no overflow out of limb 3)
  let (l3a, c3a) ← addC k2 p03.1
  let (l3b, c3b) ← addC l3a p12.1
  let (l3c, c3c) ← addC l3b p21.1
  let (l3, c3d) ← addC l3c p30.1
  let c3 ← orAllW c2d [c2e, c2f, c3a, c3b, c3c, c3d]
  requireEqW c3 zero
  pure ⟨p00.1, l1, l2, l3⟩

/-- `20`: the checked product of the two carried words. -/
def mul256Prog : SemM (W .u64) := do
  let zero ← constW 0#64
  let r ← allocD (← mul256M zero (dwAt 2) (dwAt 6))
  pure r.fromHashPtr

/-- `op64` for opcodes `0..7` (`add, sub, mulLo, mulHi, lt, xor, and, or`); traps on `8..12`. -/
def alu64M (zero one : W .u64) (o a b : W .u64) : SemM DW := do
  let lt ← muxW (← a <w b) one zero
  let r0 ← a +w b
  let r1 ← a -w b
  let r5 ← xorW a b
  let r6 ← andW a b
  let r7 ← orW a b
  let is0 ← isZeroW o
  let is1 ← eqW o one
  let is2 ← eqW o (← constW 2#64)
  let is3 ← eqW o (← constW 3#64)
  let is4 ← eqW o (← constW 4#64)
  let is5 ← eqW o (← constW 5#64)
  let is6 ← eqW o (← constW 6#64)
  let is7 ← eqW o (← constW 7#64)
  let high ← ltW (← constW 12#64) o
  let ok ← orAllW is0 [is1, is2, is3, is4, is5, is6, is7, high]
  requireW ok
  let m ← withGuard (← is2 ||w is3) (mul64M a b)
  let out ←
    muxW is0 r0 (←
    muxW is1 r1 (←
    muxW is2 m.1 (←
    muxW is3 m.2 (←
    muxW is4 lt (←
    muxW is5 r5 (←
    muxW is6 r6 (←
    muxW is7 r7 zero)))))))
  pure ⟨out, zero, zero, zero⟩

/-! ## Regions 14, 15, 16: `AgileVerifierMachine` interpreter (`Tm`, `Fm`, `Code`, `loop`, `fsChal`) -/

/-- `14`: Evaluate `Tm` node `arg0 = p` under `arg1 = statePtr` where `statePtr` holds
`(tb, regsPtr, hintCursor, zero)`. Returns `consAllocW valHashPtr hintCursorOut`. -/
def evalTmProg : SemM (W .u64) := do
  let p ← arg0W
  let stPtr ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 evalTmId)
  let auxLoop ← constW (BitVec.ofNat 64 auxLoopId)
  let (tb, regsPtr, hpIn, _) ← hashReadW stPtr.toHashPtr
  let (tag, aux) ← consReadW p.toConsPtr
  let maxTm ← constW 8#64
  requireLeW tag maxTm
  let p1 ← addKW p 1#64
  let p2 ← addKW p 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩

  let isTag := fun (n : Nat) => do eqW tag (← constW (BitVec.ofNat 64 n))
  let isLit  ← isTag 0
  let isReg  ← isTag 1
  let isRd   ← isTag 2
  let isHash ← isTag 3
  let isAdd  ← isTag 4
  let isMul  ← isTag 5
  let isOp   ← isTag 6
  let isSig  ← isTag 7
  let isBin  ← orAllW isRd [isHash, isAdd, isMul, isOp]

  let evalChild := fun (nodePtr curHp : W .u64) => do
    let sp ← hashAllocW tb regsPtr curHp zero
    let res ← callW self nodePtr sp.fromHashPtr
    let (vp, nhp) ← consReadW res.toConsPtr
    let v ← readD vp
    pure (v, nhp)

  let vLit ← withGuard isLit (readD p2)
  let vReg ← withGuard isReg (do
    -- mode 1 of `auxLoop`: walk `aux` cons cells from `regsPtr`
    let modeArg ← orW (← shlW aux 2) one
    let vp ← callW auxLoop modeArg regsPtr [zero, zero, zero, zero]
    let ok ← neZeroW vp
    let v ← withGuard ok (readD vp)
    muxD ok v z)

  let (vBin, hpBin) ← withGuard isBin (do
    let (pa, pb) ← consReadW p1.toConsPtr
    let (va, hp1) ← evalChild pa hpIn
    let (vb, hp2) ← evalChild pb hp1
    let vRd ← withGuard isRd (do
      -- Tape read: `tb` holds `8` tape headers `(base, len)` (supports up to 3-round proofs!)
      let eight ← constW 8#64
      let okT ← belowM va eight
      let ts ← muxW okT va.a zero
      let ta ← tb +w ts
      let (base, len) ← consReadW ta.toConsPtr
      let okI ← belowM vb len
      let is_ ← muxW okI vb.a zero
      let addr ← base +w (← shlW is_ 1)
      let v ← readD addr
      muxD (← okT &&w okI) v z)
    let vHash ← withGuard isHash (hashD va vb)
    let vAdd ← withGuard isAdd (add256M ⟨tb, hpIn, zero, one⟩ va vb)
    let vMul ← withGuard isMul (do
      let k ← constW (BitVec.ofNat 64 mul256Id)
      readD (← callW k zero zero (va.wires ++ vb.wires)))
    let vOp ← withGuard isOp (do
      let mask8 ← constW 255#64
      let o ← aux &&w mask8
      alu64M zero one o va.a vb.a)
    let v ←
      muxD isRd vRd (←
      muxD isHash vHash (←
      muxD isAdd vAdd (←
      muxD isMul vMul vOp)))
    pure (v, hp2))

  let (vSig, hpSig) ← withGuard isSig (do
    let (pk, pm) ← consReadW p1.toConsPtr
    let (pr, ps) ← consReadW p2.toConsPtr
    let (vk, hp1) ← evalChild pk hpIn
    let (vm, hp2) ← evalChild pm hp1
    let (vr, hp3) ← evalChild pr hp2
    let (_, hp4) ← evalChild ps hp3
    let (sigPtr, ksibPtr) ← consReadW hp4.toConsPtr
    let hp5 ← addKW hp4 1#64
    let (salt, _) ← consReadW hp5.toConsPtr
    signedAgileM vm vk vr.a salt sigPtr ksibPtr zero
    let hp6 ← addKW hp4 2#64
    pure (⟨one, zero, zero, zero⟩, hp6))

  let vOut ←
    muxD isLit vLit (←
    muxD isReg vReg (←
    muxD isBin vBin (←
    muxD isSig vSig z)))
  let hpOut ←
    muxW isBin hpBin (←
    muxW isSig hpSig hpIn)
  let vp ← allocD vOut
  let ret ← consAllocW vp.fromHashPtr hpOut
  pure ret.fromConsPtr

/-- `15`: Evaluate `Fm` (tags `9..12`) or `Code` (tags `13..16`) at `arg0 = p`, `arg1 = statePtr`.
For `Fm`: returns `(boolVal, hpOut)` (`0` or `1`).
For `Code`: returns `(regsPtrOut, hpOut)`, trapping on failed `assert`. -/
def evalCodeProg : SemM (W .u64) := do
  let p ← arg0W
  let stPtr ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 evalCodeId)
  let kTm ← constW (BitVec.ofNat 64 evalTmId)
  let kLoop ← constW (BitVec.ofNat 64 auxLoopId)
  let (tb, regsPtr, hpIn, _) ← hashReadW stPtr.toHashPtr
  let (tag, aux) ← consReadW p.toConsPtr
  let minTag ← constW 9#64
  let maxTag ← constW 16#64
  requireLeW minTag tag
  requireLeW tag maxTag
  let p1 ← addKW p 1#64

  let isTag := fun (n : Nat) => do eqW tag (← constW (BitVec.ofNat 64 n))
  let isTt   ← isTag 9
  let isEq   ← isTag 10
  let isAnd  ← isTag 11
  let isOr   ← isTag 12
  let isSet  ← isTag 13
  let isAss  ← isTag 14
  let isSeq  ← isTag 15
  let isLoop ← isTag 16

  let evalTm := fun (np rp curHp : W .u64) => do
    let sp ← hashAllocW tb rp curHp zero
    let res ← callW kTm np sp.fromHashPtr
    let (vp, nhp) ← consReadW res.toConsPtr
    pure (vp, nhp)

  let evalSub := fun (np rp curHp : W .u64) => do
    let sp ← hashAllocW tb rp curHp zero
    let res ← callW self np sp.fromHashPtr
    consReadW res.toConsPtr

  -- `Fm.eq`
  let (rEq, hpEq) ← withGuard isEq (do
    let (pa, pb) ← consReadW p1.toConsPtr
    let (vaPtr, hp1) ← evalTm pa regsPtr hpIn
    let (vbPtr, hp2) ← evalTm pb regsPtr hp1
    let eq ← eqD (← readD vaPtr) (← readD vbPtr)
    pure (← muxW eq one zero, hp2))

  -- `Fm.and`
  let (rAnd, hpAnd) ← withGuard isAnd (do
    let (pf, pg) ← consReadW p1.toConsPtr
    let (bf, hp1) ← evalSub pf regsPtr hpIn
    let (bg, hp2) ← evalSub pg regsPtr hp1
    let ok ← (← neZeroW bf) &&w (← neZeroW bg)
    pure (← muxW ok one zero, hp2))

  -- `Fm.or`: witness bit at `hpIn` chooses which branch runs (so untaken `Sig` is not forced)
  let (rOr, hpOr) ← withGuard isOr (do
    let (pf, pg) ← consReadW p1.toConsPtr
    let (pick, _) ← consReadW hpIn.toConsPtr
    let hp1 ← addKW hpIn 1#64
    let left ← bit0W pick
    let right ← ~w left
    let (bl, hpl) ← withGuard left (evalSub pf regsPtr hp1)
    let (br, hpr) ← withGuard right (evalSub pg regsPtr hp1)
    pure (← muxW left bl br, ← muxW left hpl hpr))

  -- `Code.set`
  let (rSet, hpSet) ← withGuard isSet (do
    let (pe, _) ← consReadW p1.toConsPtr
    let (vp, hp1) ← evalTm pe regsPtr hpIn
    let nr ← consAllocW vp regsPtr
    -- Register lookup uses zero for both the empty list and a missing value.
    requireW (← neZeroW vp)
    requireW (← neZeroW nr)
    pure (nr.fromConsPtr, hp1))

  -- `Code.assert`
  let (rAss, hpAss) ← withGuard isAss (do
    let (pf, _) ← consReadW p1.toConsPtr
    let (bf, hp1) ← evalSub pf regsPtr hpIn
    requireEqW bf one
    pure (regsPtr, hp1))

  -- `Code.seq`
  let (rSeq, hpSeq) ← withGuard isSeq (do
    let (pc, pd) ← consReadW p1.toConsPtr
    let (rp1, hp1) ← evalSub pc regsPtr hpIn
    evalSub pd rp1 hp1)

  -- `Code.loop` (mode 0 of `auxLoop`)
  let (rLoop, hpLoop) ← withGuard isLoop (do
    let (pc, _) ← consReadW p1.toConsPtr
    let modeArg ← shlW aux 2
    let sp ← hashAllocW tb regsPtr hpIn pc
    let res ← callW kLoop modeArg sp.fromHashPtr [zero, zero, zero, zero]
    consReadW res.toConsPtr)

  let out0 ←
    muxW isTt one (←
    muxW isEq rEq (←
    muxW isAnd rAnd (←
    muxW isOr rOr (←
    muxW isSet rSet (←
    muxW isAss rAss (←
    muxW isSeq rSeq rLoop))))))
  let out1 ←
    muxW isTt hpIn (←
    muxW isEq hpEq (←
    muxW isAnd hpAnd (←
    muxW isOr hpOr (←
    muxW isSet hpSet (←
    muxW isAss hpAss (←
    muxW isSeq hpSeq hpLoop))))))
  let ret ← consAllocW out0 out1
  pure ret.fromConsPtr

/-- `16`: Four-mode loop helper (`mode = arg0 &&& 3`, `count = arg0 >>> 2`):
* `0`: `Code.loop` — runs `evalCodeId` on `bodyPtr` `count` times, returns `(regsPtr, hpOut)`.
* `1`: `regLookup` — walks `count` cons cells from `regsPtr = arg1`, returns `valPtr` (or `0`).
* `2`: `fsAbsorb` — hashes `count` words at `arg1` into carried `acc : DW`, returns `accHashPtr`.
* `3`: `evalTms` — evaluates `Tms` list at `arg1` on state tape `carry[0]` and verifies outputs at `carry[1]`, returning `carry[2]` (0). -/
def auxLoopProg : SemM (W .u64) := do
  let packed ← arg0W
  let arg1 ← arg1W
  let acc : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let self ← constW (BitVec.ofNat 64 auxLoopId)
  let kCode ← constW (BitVec.ofNat 64 evalCodeId)
  let kTm ← constW (BitVec.ofNat 64 evalTmId)
  let mode ← packed &&w three
  let cnt ← shrW packed 2
  let is0 ← isZeroW mode
  let is1 ← eqW mode one
  let is2 ← eqW mode two
  let is3 ← eqW mode three
  let more ← neZeroW cnt

  -- Mode 0: `Code.loop`
  let r0 ← withGuard is0 (do
    let (tb, regsPtr, hpIn, bodyPtr) ← hashReadW arg1.toHashPtr
    let rec0 ← withGuard more (do
      let sp ← hashAllocW tb regsPtr hpIn zero
      let res ← callW kCode bodyPtr sp.fromHashPtr
      let (rp1, hp1) ← consReadW res.toConsPtr
      let sp1 ← hashAllocW tb rp1 hp1 bodyPtr
      let nextP ← shlW (← cnt -w one) 2
      callW self nextP sp1.fromHashPtr acc.wires)
    let done0 ← withGuard (← ~w more) (do
      let c ← consAllocW regsPtr hpIn
      pure c.fromConsPtr)
    muxW more rec0 done0)

  -- Mode 1: `regLookup`
  let r1 ← withGuard is1 (do
    let nonEmpty ← neZeroW arg1
    let (hd, tl) ← withGuard nonEmpty (consReadW arg1.toConsPtr)
    let step1 ← nonEmpty &&w more
    let rec1 ← withGuard step1 (do
      let nextP ← orW (← shlW (← cnt -w one) 2) one
      callW self nextP tl acc.wires)
    let stop1 ← nonEmpty &&w (← ~w more)
    muxW step1 rec1 (← muxW stop1 hd zero))

  -- Mode 2: `fsAbsorb`
  let r2 ← withGuard is2 (do
    let rec2 ← withGuard more (do
      let w ← readD arg1
      let acc' ← hashD acc w
      let nextP ← orW (← shlW (← cnt -w one) 2) two
      callW self nextP (← addKW arg1 2#64) acc'.wires)
    let done2 ← withGuard (← ~w more) (do
      let h ← allocD acc
      pure h.fromHashPtr)
    muxW more rec2 done2)

  -- Mode 3: `evalTms` (`arg1` = `Tms` node ptr, `acc.a` = `tb`, `acc.b` = `outArrPtr`); returns item count
  let r3 ← withGuard is3 (do
    let (tag, _) ← consReadW arg1.toConsPtr
    let isCons ← eqW tag (← constW 18#64)
    let isNil ← eqW tag (← constW 17#64)
    requireW (← isCons ||w isNil)
    let rec3 ← withGuard isCons (do
      let (pt, pr) ← consReadW (← addKW arg1 1#64).toConsPtr
      let sp ← hashAllocW acc.a zero zero zero
      let res ← callW kTm pt sp.fromHashPtr
      let (vp, _) ← consReadW res.toConsPtr
      let got ← readD vp
      let want ← readD acc.b
      sameD got want
      let nextP ← orW (← shlW (← cnt +w one) 2) three
      callW self nextP pr [acc.a, ← addKW acc.b 2#64, acc.c, acc.d])
    muxW isCons rec3 cnt)

  muxW is0 r0 (← muxW is1 r1 (← muxW is2 r2 r3))

/-! ## Regions 17 & 18: Multi-shard `ZoleanCertDag` verifier over `childM` -/

/-- `17`: Walks `i = arg0.lo32 .. arg0.hi32 - 1` over a shard's `DRGLINK/BUS/v1` port table,
computing the exact 384-bit `busAcc48` (`SemVmBook.mkBusPortChainSrc`) AND checking
`ShardedReceiver.checkPorts` against the immutable pre-populated `expArr` table.

State at `arg1`: 4-word record `(portArr, accLoPtr, accHiPtr, metaPtr)` where `metaPtr` holds
`(ghPtr, expArr, expCount, zero)`. Each port entry at `portArr[i]` is 8 cells:
* `p+0`: `(dirSlot, schema, c4, c5)`
* `p+2`: `(w0, w1, w2, w3)`
* `p+4`: `(s0, s1, s2, s3)`
* `p+6`: `(matchIdx, 0)` (used when `dir == 1` Import to index `expArr[matchIdx]`, `matchIdx < expCount`)
Each entry in `expArr[j]` is 4 cells: `(schema, c4, c5, 0)` + `(c0, c1, c2, c3)`. -/
def busPortProg : SemM (W .u64) := do
  let idxCnt ← arg0W
  let stPtr ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let six ← constW 6#64
  let mask32 ← constW 0xFFFFFFFF#64
  let self ← constW (BitVec.ofNat 64 busPortId)
  let dA ← constW domDrgLinkA
  let dA1 ← constW (domDrgLinkA ^^^ 1#64)
  let dB ← constW domDrgLinkB
  let idx ← idxCnt &&w mask32
  let cnt ← shrW idxCnt 32
  let (arrPtr, accLoPtr, accHiPtr, metaPtr) ← hashReadW stPtr.toHashPtr
  let cont ← ltW idx cnt
  let recSt ← withGuard cont (do
    let (ghPtr, expArr, expCnt, _) ← hashReadW metaPtr.toHashPtr
    let slotCell ← arrPtr +w idx
    let (_, pPtr) ← consReadW slotCell.toConsPtr
    let (dirSlot, schema, c4, c5) ← hashReadW pPtr.toHashPtr
    let slotOf ← shrW dirSlot 1
    requireEqW slotOf idx
    let isImport ← bit0W dirSlot
    let isExport ← ~w isImport
    let w ← readD (← addKW pPtr 2#64)
    withGuard isExport (do sameD w (← readD ghPtr))
    let s ← readD (← addKW pPtr 4#64)
    let sh ← hashD ⟨dA, dB, schema, s.a⟩ ⟨s.b, s.c, s.d, six⟩
    let c ← hashD sh w
    let ws0 ← xorW w.a s.a
    let ws1 ← xorW w.b s.b
    let ws2 ← xorW w.c s.c
    let ws3 ← xorW w.d s.d
    let ch ← hashD ⟨dA1, schema, ws0, ws1⟩ ⟨ws2, ws3, c.a, c.b⟩
    requireEqW c4 ch.a
    requireEqW c5 ch.b
    -- Check `ShardedReceiver.checkPorts` against `expArr`
    let (matchIdx, _) ← consReadW (← addKW pPtr 6#64).toConsPtr
    withGuard isImport (requireLtW matchIdx expCnt)
    let entryIdx ← muxW isImport matchIdx expCnt
    let entryPtr ← expArr +w (← shlW entryIdx 2)
    let (eSch, eC4, eC5, _) ← hashReadW entryPtr.toHashPtr
    let eC ← readD (← addKW entryPtr 2#64)
    requireEqW eSch schema
    requireEqW eC4 c4
    requireEqW eC5 c5
    sameD eC c
    let expCnt' ← muxW isExport (← expCnt +w one) expCnt
    -- Fold 384-bit `busAcc` identically to `SemVmBook.mkBusPortChainSrc`
    let aLo ← readD accLoPtr
    let (a4, a5, _, _) ← hashReadW accHiPtr.toHashPtr
    let f ← hashD aLo ⟨a4, a5, dirSlot, schema⟩
    let nLo ← hashD f c
    let fx ← xorW f.a dA1
    let nHi ← hashD ⟨fx, f.b, c4, c5⟩ ⟨dirSlot, schema, c.a, c.c⟩
    let nextAccLo ← allocD nLo
    let nextAccHi ← hashAllocW nHi.a nHi.b zero zero
    let nextMeta ← hashAllocW ghPtr expArr expCnt' zero
    let nextSt ← hashAllocW arrPtr nextAccLo.fromHashPtr nextAccHi.fromHashPtr nextMeta.fromHashPtr
    let idx1 ← idx +w one
    let nextIC ← orW idx1 (← shlW cnt 32)
    callW self nextIC nextSt.fromHashPtr)
  muxW cont recSt stPtr

/-- `18`: Verify a `ZoleanCertDag` of `nShards` transparent `zkLeanSemBook` shard proofs.
`arg0` = `shardIdx | (nShards << 32)` (requires `nShards >= 1`).
`arg1` = `dagPtr` holding 4 words `(shardsArr, cfgPtr, expCnt, _)`.
`cfgPtr` holds 8 cells:
* `cfg+0`: `er : DW` (`er0..er3`)
* `cfg+2`: `(e4, e5, envDepth, expArr)`
* `cfg+4`: `zoleanShape : DW` (pinned descriptor name of `zolean-agile-shard`)
* `cfg+6`: `targetGoal : DW` (expected goal hash of the final shard)
Each `shardsArr[k]` is 4 cells: `(childBase, portArr, nPorts, _)` + `gh : DW` (`gh0..gh3`). -/
def checkDagProg : SemM (W .u64) := do
  let idxCnt ← arg0W
  let dagPtr ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let mask32 ← constW 0xFFFFFFFF#64
  let self ← constW (BitVec.ofNat 64 checkDagId)
  let kBus ← constW (BitVec.ofNat 64 busPortId)
  let idx ← idxCnt &&w mask32
  let cnt ← shrW idxCnt 32
  requireLtW zero cnt
  let (shardsArr, cfgPtr, expCnt, _) ← hashReadW dagPtr.toHashPtr
  let (erPtr, metaPtr, zShapePtr, targetPtr) ← hashReadW cfgPtr.toHashPtr
  let er ← readD erPtr
  let (e4, e5, envDepth, expArr) ← hashReadW metaPtr.toHashPtr
  let zShape ← readD zShapePtr
  let targetGoal ← readD targetPtr
  -- Read shard `idx`
  let sPtr ← shardsArr +w (← shlW idx 2)
  let (childBase, portArr, nPorts, _) ← hashReadW sPtr.toHashPtr
  let ghPtr ← addKW sPtr 2#64
  let gh ← readD ghPtr
  -- 1. Verify transparent `zkLeanSemBook` proof via `childM` (regions 0..8)
  let outRec ← childM childBase
  let gotShape ← fourM (fun i => wordM outRec (0 + i)) 0
  sameD gotShape zShape
  let gotSettled ← fourM (fun i => wordM outRec (nameWords + i)) settledAt
  -- 2. Verify shard's bus ports and update `expCnt`
  let zAcc ← allocD ⟨zero, zero, zero, zero⟩
  let initMeta ← hashAllocW ghPtr expArr expCnt zero
  let initBus ← hashAllocW portArr zAcc.fromHashPtr zAcc.fromHashPtr initMeta.fromHashPtr
  let hasPorts ← neZeroW nPorts
  let busIC ← shlW nPorts 32
  let outBus ← withGuard hasPorts (callW kBus busIC initBus.fromHashPtr)
  let finBus ← muxW hasPorts outBus initBus.fromHashPtr
  let (_, finLo, finHi, finMeta) ← hashReadW finBus.toHashPtr
  let baLo ← readD finLo
  let (ba4, ba5, _, _) ← hashReadW finHi.toHashPtr
  let (_, _, expCnt', _) ← hashReadW finMeta.toHashPtr
  -- 3. Recompute `zlRootSrc` settled root for `modeFlag = 0`
  let dG1 ← constW (domZoleanGoal ^^^ 1#64)
  let ghi ← hashD ⟨dG1, gh.a, gh.b, gh.c⟩ ⟨gh.d, zero, zero, zero⟩
  let dPre ← constW domZoleanPre
  let p ← hashD ⟨dPre, er.a, er.b, er.c⟩ ⟨er.d, e4, e5, envDepth⟩
  let bp ← hashD p baLo
  let bph ← hashD bp ⟨ba4, ba5, envDepth, zero⟩
  let dGoal ← constW domZoleanGoal
  let bg ← hashD ⟨dGoal, gh.a, gh.b, gh.c⟩ ⟨gh.d, ghi.a, ghi.b, zero⟩
  let wantSettled ← hashD bph bg
  sameD gotSettled wantSettled
  -- 4. Recurse or assert final goal hash
  let idx1 ← idx +w one
  let more ← ltW idx1 cnt
  let _ ← withGuard more (do
    let nextDag ← hashAllocW shardsArr cfgPtr expCnt' zero
    let nextIC ← orW idx1 (← shlW cnt 32)
    callW self nextIC nextDag.fromHashPtr)
  withGuard (← ~w more) (sameD gh targetGoal)
  pure zero

/-! ## Goal & commitment helpers for `entryProg` -/

/-- Read `i`-th 4-word block from move header (starting at cell `2`). -/
def blockM (i : Nat) : SemM DW := do
  let p ← constW (BitVec.ofNat 64 (2 * i + 2))
  readD p

def listM (t : W .u64) : List (W .u64) → SemM (W .u64)
  | [] => pure t
  | x :: l => do
    let r ← listM t l
    let c ← consAllocW x r
    pure c.fromConsPtr

/-- Hash an AST node and return `(exprHash, steps)`. -/
def astM (p zero : W .u64) : SemM (DW × W .u64) := do
  let k ← constW (BitVec.ofNat 64 astId)
  let r ← callW k p zero
  let (hp, st) ← consReadW r.toConsPtr
  pure (← readD hp, st)

/-- Hash an `Impl` record at `implPtr` (6 cells: `(codePtr, vkPtr, rounds, boundBitlen)`, `boundVal: DW`, `(comPtr, viewPtr, invPtr, labelsPtr)`).
Returns `(implDigest, codeH, vkH, roundsH, boundH, comH, viewH, invH, labelsH, codeSteps)`. -/
structure ImplH where
  digest  : DW
  codeH   : DW
  vkH     : DW
  roundsH : DW
  boundH  : DW
  comH    : DW
  viewH   : DW
  invH    : DW
  labelsH : DW
  steps   : W .u64
  codePtr : W .u64
  rounds  : W .u64
  comPtr  : W .u64
  viewPtr : W .u64
  invPtr  : W .u64

def openImplM (p zero one : W .u64) : SemM ImplH := do
  let (codePtr, vkPtr, rounds, boundBl) ← hashReadW p.toHashPtr
  let boundVal ← readD (← addKW p 2#64)
  let (comPtr, viewPtr, invPtr, labelsPtr) ← hashReadW (← addKW p 4#64).toHashPtr
  let (codeH, steps) ← astM codePtr zero
  let (vkH, _) ← astM vkPtr zero
  let roundsH ← natHashM rounds
  let boundH ← bitsHashM boundBl one boundVal
  let (comH, _) ← astM comPtr zero
  let (viewH, _) ← astM viewPtr zero
  let (invH, _) ← astM invPtr zero
  let (labelsH, _) ← astM labelsPtr zero
  let z : DW := ⟨zero, zero, zero, zero⟩
  let digest ← chainM z [codeH, vkH, ⟨rounds, zero, zero, zero⟩, boundH, comH, viewH, invH, labelsH]
  pure ⟨digest, codeH, vkH, roundsH, boundH, comH, viewH, invH, labelsH, steps, codePtr, rounds, comPtr, viewPtr, invPtr⟩

/-- Hash a `Mig` record at `migPtr` (4 cells: `(codePtr, vkPtr, rounds, boundBitlen)`, `boundVal: DW`). -/
def openMigM (p zero one : W .u64) : SemM (DW × DW × DW × DW × W .u64 × W .u64) := do
  let (codePtr, vkPtr, rounds, boundBl) ← hashReadW p.toHashPtr
  let boundVal ← readD (← addKW p 2#64)
  let (codeH, _) ← astM codePtr zero
  let (vkH, _) ← astM vkPtr zero
  let roundsH ← natHashM rounds
  let boundH ← bitsHashM boundBl one boundVal
  pure (codeH, vkH, roundsH, boundH, codePtr, rounds)

/-- `AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels`. -/
def admitsGoalM (portsH exitH permH : DW) (im : ImplH) : SemM DW := do
  [portsH, exitH, permH, im.codeH, im.vkH, im.roundsH, im.boundH, im.comH, im.viewH, im.invH, im.labelsH].foldlM appM (← constK .admits)

/-- `Migrates code vk rounds bound com view inv com' view' inv'`. -/
def migratesGoalM (mCode mVk mRounds mBound : DW) (cur nxt : ImplH) : SemM DW := do
  [mCode, mVk, mRounds, mBound, cur.comH, cur.viewH, cur.invH, nxt.comH, nxt.viewH, nxt.invH].foldlM appM (← constK .migrates)

/-- `ParetoEquiv ports cur nxt trans ∧ finder = finder`. -/
def paretoGoalM (portsH : DW) (cur nxt : ImplH) (toH nxtH witH backH nxt'H wit'H finder : DW) (zero : W .u64) : SemM DW := do
  let g ← [portsH, cur.codeH, cur.vkH, cur.comH, cur.viewH, cur.invH,
           nxt.codeH, nxt.vkH, nxt.comH, nxt.viewH, nxt.invH,
           toH, nxtH, witH, backH, nxt'H, wit'H].foldlM appM (← constK .pareto)
  let n256 ← constW 256#64
  let f ← bitsHashM n256 zero finder
  let eqF ← appM (← appM (← constK .eqBits) f) f
  appM (← appM (← constK .and) g) eqF

/-- What an account commits to of its verifiers: the one in force and the one its root is written for. -/
def heldM (inForce written : DW) : SemM DW := hashD inForce written

/-- Commitment of `Held`: `chainM 0 [heldM by written, root, [bounty, inbox0, inbox1, 0], steward]`. -/
def heldComM (zero : W .u64) (byDigest root steward : DW) (bounty in0 in1 : W .u64) : SemM DW :=
  chainM ⟨zero, zero, zero, zero⟩ [byDigest, root, ⟨bounty, in0, in1, zero⟩, steward]

/-- Compute Fiat-Shamir `absorb(t, msg)` and verify `rounds` proof messages + `chals` tape at `tb`. -/
def fsCheckM (zero : W .u64) (seed : DW) (rounds tb : W .u64) : SemM Unit := do
  -- `tb` layout: `[0]=vk, [1]=hd, [2]=inn, [3]=out, [4]=chals, [5..5+rounds]=msgs (newest first = playedC)`
  -- For `rounds == 0`: `chals` length must be 0.
  -- For `rounds == 2` (`foldImpl`): `msgs[0]` is at `tb[7]`, `msgs[1]` at `tb[6]`, `msgs[2]` at `tb[5]`,
  -- and `chals[0] = low128(fsState 0)`, `chals[1] = low128(fsState 1)` at `tb[4]` (reversed by `pushC`).
  let kLoop ← constW (BitVec.ofNat 64 auxLoopId)
  let two ← constW 2#64
  let r0 ← isZeroW rounds
  let r2 ← eqW rounds two
  requireW (← r0 ||w r2)
  let (chBase, chLen) ← consReadW (← addKW tb 4#64).toConsPtr
  withGuard r0 (requireEqW chLen zero)
  withGuard r2 (do
    requireEqW chLen two
    let (m0Base, m0Len) ← consReadW (← addKW tb 7#64).toConsPtr
    let (m1Base, m1Len) ← consReadW (← addKW tb 6#64).toConsPtr
    -- Round 0: `s0 = absorb(seed, m0)`
    let s0Init ← hashD seed ⟨m0Len, zero, zero, zero⟩
    let p0 ← orW (← shlW m0Len 2) two
    let s0 ← readD (← callW kLoop p0 m0Base s0Init.wires)
    -- `chals` has `[chal1, chal0]` after `pushC(chal1, pushC(chal0, zeros))`
    let c0Got ← readD (← addKW chBase 2#64)
    sameD c0Got ⟨s0.a, s0.b, zero, zero⟩
    -- Round 1: `s1 = absorb(s0, m1)`
    let s1Init ← hashD s0 ⟨m1Len, zero, zero, zero⟩
    let p1 ← orW (← shlW m1Len 2) two
    let s1 ← readD (← callW kLoop p1 m1Base s1Init.wires)
    let c1Got ← readD chBase
    sameD c1Got ⟨s1.a, s1.b, zero, zero⟩)

/-- Run `checkDagId` on a `ZoleanCertDag` at `dagHeadPtr` (`(shardsArr, nShards, expArr, _)`). -/
def runDagM (zero : W .u64) (dagHeadPtr : W .u64) (er zShape goal : DW) (e4 e5 envDepth : W .u64) : SemM Unit := do
  let kDag ← constW (BitVec.ofNat 64 checkDagId)
  let (shardsArr, nShards, expArr, _) ← hashReadW dagHeadPtr.toHashPtr
  let erPtr ← allocD er
  let metaPtr ← hashAllocW e4 e5 envDepth expArr
  let zShapePtr ← allocD zShape
  let goalPtr ← allocD goal
  let cfg ← hashAllocW erPtr.fromHashPtr metaPtr.fromHashPtr zShapePtr.fromHashPtr goalPtr.fromHashPtr
  let dag ← hashAllocW shardsArr cfg.fromHashPtr zero zero
  let ic ← shlW nShards 32
  let _ ← callW kDag ic dag.fromHashPtr
  pure ()

/-! ## Region 19: `entryProg` (`StateAbi ⟨4, 17⟩`) -/

/-- `19`: One move of an agile-verifier account.
Move header blocks (from cell `2` on, 2 cells per block):
* `0`: `curRoot` (or `0` on `Init`)
* `1`: `(bounty, inbox0, inbox1, moveKind)` where `moveKind`:
       `0 = Init`, `1 = Fund`, `2 = Deposit`, `3 = Step`, `4 = Replace`, `5 = Improve`, `6 = Defer`
* `2`: `steward` (one-time key tree root of the holder/steward; `0` if none on `Opened`)
* `3`: `identityH` = `chainM 0 [portsH, [exit, 0, 0, 0], permH]`
* `4`: `(asset1, storeFlag, reward, number)` (`storeFlag`: `0 = Opened`, `1 = Committed`)
* `5`: `er` (`er0..er3` of `AgileVerifierEnv`)
* `6`: `(e4, e5, envDepth, 0)`
* `7`: `zShape` (descriptor digest of `zolean-agile-shard`)
* `8`: `tx` (transaction digest)
* `9`: `(nonce, slot, auxA, auxB)`
       - `Fund`: `auxA = bountyAdd`
       - `Deposit`: `auxA = dep0`, `auxB = dep1`
       - `Step`: `auxA = netIn0_or_out0_flags`, handled via block `16`
* `10`: `me` (this account key)
* `11`: `inst` (ledger instance)
* `12`: `other` (finder/counterparty account on `Improve` and `Defer`, or `0`)
* `13`: `salt` (transaction salt)
* `14`: `vk` (this account's `bound_vk`)
* `15`: `newRoot` (post-move state root; `curRoot` on `Defer`)
* `16`: `(in0, in1, out0, out1)` (total port inflows & outflows on `Step`, or `swept` in block `17`)
* `17`: `(swept0, swept1, flipOther, 0)`
* `18`: `(writtenImplPtr, nextImplPtr, migOrTransPtr, statePtrs)`; on `Defer` `(writtenImplPtr, nextImplPtr, transPtr, migPtr)`
* `19`: `(admitsDagPtr, secondDagPtr, tbPtr, hintPtr)`; on `Defer` `(admitsDagPtr, paretoDagPtr, migratesDagPtr, 0)`
* `20`: `(portsAstPtr, exitNat, permAstPtr, holderSigPtr)` (`holderSigPtr` = `(nonce, salt, sigPtr, ksibPtr)`)
* `21`: `newSteward` (steward after `Step`, or equal to `steward`)
* `22`: digest of the verifier in force
* `23`: digest of the verifier that `curRoot` is written for
* `24`: `(inForceImplPtr, 0, 0, 0)`, read when those two differ and the move pays for steps saved -/
def entryProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let four ← constW 4#64
  let five ← constW 5#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  dictM

  let curRoot ← blockM 0
  let s ← blockM 1
  let steward ← blockM 2
  let idH ← blockM 3
  let cfg ← blockM 4
  let er ← blockM 5
  let envMeta ← blockM 6
  let zShape ← blockM 7
  let tx ← blockM 8
  let at_ ← blockM 9
  let me ← blockM 10
  let inst ← blockM 11
  let other ← blockM 12
  let salt ← blockM 13
  let vk ← blockM 14
  let newRoot ← blockM 15
  let flows ← blockM 16
  let swept ← blockM 17
  let ptrsA ← blockM 18
  let ptrsB ← blockM 19
  let idAst ← blockM 20
  let newSteward ← blockM 21
  let byH ← blockM 22
  let wrH ← blockM 23
  let ptrsC ← blockM 24
  let implH ← heldM byH wrH

  -- Authenticate `terms` against `dwAt 6`
  let terms ← chainM z [idH, cfg, er, envMeta, zShape]
  sameD (dwAt 6) terms
  requireLeW cfg.b one -- `storeFlag ∈ {0, 1}`

  -- Move kind ∈ 0..=6
  let kind := s.d
  let six ← constW 6#64
  requireLeW kind six
  let isInit ← isZeroW kind
  let isFund ← eqW kind one
  let isDep  ← eqW kind two
  let isStep ← eqW kind three
  let isRep  ← eqW kind four
  let isImp  ← eqW kind five
  let isDef  ← eqW kind six
  let isPaid ← isImp ||w isDef

  -- Authenticate `idAst` (`portsAstPtr`, `exitNat`, `permAstPtr`) against `idH` whenever needed (`Init`, `Replace`, `Improve`, `Defer`)
  let needsId ← orAllW isInit [isRep, isPaid]
  let (portsH, exitH, permH) ← withGuard needsId (do
    let (pH, _) ← astM idAst.a zero
    let eH ← natHashM idAst.b
    let (lH, _) ← astM idAst.c zero
    let gotId ← chainM z [pH, ⟨idAst.b, zero, zero, zero⟩, lH]
    sameD gotId idH
    pure (pH, eH, lH))

  -- Open the `Impl` that the root is written for (all moves except `Init`). Its code takes the
  -- steps, and equivalence and the change of layout are from it.
  let notInit ← ~w isInit
  let curIm ← withGuard notInit (openImplM ptrsA.a zero one)
  withGuard notInit (sameD curIm.digest wrH)
  let beforeCom ← withGuard notInit (heldComM zero implH curRoot steward s.a s.b s.c)
  let wantBefore ← muxD isInit z beforeCom
  sameD (dwAt 2) wantBefore
  amountM s.a
  amountM s.b
  amountM s.c

  -- Compute leg digest (used by `Step` and `Replace` holder signatures)
  let kTm ← constW (BitVec.ofNat 64 evalTmId)
  let kCode ← constW (BitVec.ofNat 64 evalCodeId)
  let kLoop ← constW (BitVec.ofNat 64 auxLoopId)

  -- === Move 0: Init ===
  let (initBy, initRoot, initStew) ← withGuard isInit (do
    let im ← openImplM ptrsA.b zero one
    let goal ← admitsGoalM portsH exitH permH im
    runDagM zero ptrsB.a er zShape goal envMeta.a envMeta.b envMeta.c
    -- Evaluate `com` and `view` on initial state tape `ptrsB.c` (`tb[0] = state`)
    let sp ← hashAllocW ptrsB.c zero zero zero
    let rRes ← callW kTm im.comPtr sp.fromHashPtr
    let (rPtr, _) ← consReadW rRes.toConsPtr
    let r0 ← readD rPtr
    sameD r0 newRoot
    -- Verify `inv` holds on initial state
    let iRes ← callW kCode im.invPtr sp.fromHashPtr
    let (iOk, _) ← consReadW iRes.toConsPtr
    requireEqW iOk one
    -- Verify `view` outputs at `ptrsA.d` (`[bal0=0, bal1=0, key=steward]`, exactly 3 ports)
    let vMode ← constW 3#64
    let vCnt ← callW kLoop vMode im.viewPtr [ptrsB.c, ptrsA.d, zero, zero]
    requireEqW vCnt three
    let b0 ← readD ptrsA.d
    let b1 ← readD (← addKW ptrsA.d 2#64)
    let k0 ← readD (← addKW ptrsA.d 4#64)
    sameD b0 z
    sameD b1 z
    sameD k0 newSteward
    pure (← heldM im.digest im.digest, r0, newSteward))

  -- === Move 1: Fund ===
  let bountyAdd ← muxW isFund at_.c zero
  amountM bountyAdd

  -- === Move 2: Deposit ===
  let dep0 ← muxW isDep at_.c zero
  let dep1 ← muxW isDep at_.d zero
  amountM dep0
  amountM dep1

  -- === Move 3: Step ===
  let (stepG0, stepG1, stepIn0, stepIn1) ← withGuard isStep (do
    requireLeW swept.a s.b
    requireLeW swept.b s.c
    requireLeW swept.a flows.a
    requireLeW swept.b flows.b
    amountM flows.a
    amountM flows.b
    amountM flows.c
    amountM flows.d
    let netIn0 ← flows.a -w swept.a
    let netIn1 ← flows.b -w swept.b
    let g0 ← netIn0 -w flows.c
    let g1 ← netIn1 -w flows.d
    let in0' ← s.b -w swept.a
    let in1' ← s.c -w swept.b
    -- Check post-commitment and compute step context `ctx`
    let postStep ← heldComM zero implH newRoot newSteward s.a in0' in1'
    let ctx ← chainM z [inst, tx, me, ⟨at_.a, at_.b, g0, g1⟩, beforeCom, postStep]
    -- Check `tb` tapes `[1]=hd=[curRoot, newRoot, ctx]`, `[2]=inn=[flows.a, flows.b]`, `[3]=out=[flows.c, flows.d]`
    let tb := ptrsB.c
    let (hdBase, hdLen) ← consReadW (← addKW tb 1#64).toConsPtr
    requireEqW hdLen three
    sameD (← readD hdBase) curRoot
    sameD (← readD (← addKW hdBase 2#64)) newRoot
    sameD (← readD (← addKW hdBase 4#64)) ctx
    let (inBase, inLen) ← consReadW (← addKW tb 2#64).toConsPtr
    requireEqW inLen two
    sameD (← readD inBase) ⟨flows.a, zero, zero, zero⟩
    sameD (← readD (← addKW inBase 2#64)) ⟨flows.b, zero, zero, zero⟩
    let (outBase, outLen) ← consReadW (← addKW tb 3#64).toConsPtr
    requireEqW outLen two
    sameD (← readD outBase) ⟨flows.c, zero, zero, zero⟩
    sameD (← readD (← addKW outBase 2#64)) ⟨flows.d, zero, zero, zero⟩
    -- Compute `dig` (Fiat-Shamir seed for 3 ports: asset0, asset1, guard=0) and check `rounds` challenges
    let f2 ← hashD z (← hashD z z)
    let f1 ← hashD ⟨flows.b, zero, zero, zero⟩ (← hashD ⟨flows.d, zero, zero, zero⟩ f2)
    let f0 ← hashD ⟨flows.a, zero, zero, zero⟩ (← hashD ⟨flows.c, zero, zero, zero⟩ f1)
    let dig ← hashD ctx (← hashD curRoot (← hashD newRoot f0))
    fsCheckM zero dig curIm.rounds tb
    -- Execute the verifier program `curIm.codePtr`!
    let sp ← hashAllocW tb zero ptrsB.d zero
    let _ ← callW kCode curIm.codePtr sp.fromHashPtr
    -- Steward must sign `ctx` whenever `Committed` (`cfg.b == 1`) OR whenever `steward` changes
    let isComm ← eqW cfg.b one
    let stewChanged ← ~w (← eqD newSteward steward)
    let needStewSig ← isComm ||w stewChanged
    withGuard needStewSig (do
      let (sNonce, sSalt, sSig, sKsib) ← hashReadW idAst.d.toHashPtr
      signedAgileM ctx steward sNonce sSalt sSig sKsib zero)
    pure (g0, g1, in0', in1'))

  -- === Move 4: Replace ===
  let repBy ← withGuard isRep (do
    let nxtIm ← openImplM ptrsA.b zero one
    let (mCode, mVk, mRounds, mBound, migCodePtr, migRounds) ← openMigM ptrsA.c zero one
    requireEqW migRounds zero
    -- Holder/steward must sign the replacement context!
    let repH ← heldM nxtIm.digest nxtIm.digest
    let postRep ← heldComM zero repH newRoot steward s.a s.b s.c
    let ctx ← chainM z [inst, tx, me, ⟨at_.a, at_.b, zero, zero⟩, beforeCom, postRep]
    let (sNonce, sSalt, sSig, sKsib) ← hashReadW idAst.d.toHashPtr
    signedAgileM ctx steward sNonce sSalt sSig sKsib zero
    -- Verify `AdmitsVerifier` and `Migrates` sharded `.zolean` DAGs via `childM`!
    let gAdm ← admitsGoalM portsH exitH permH nxtIm
    runDagM zero ptrsB.a er zShape gAdm envMeta.a envMeta.b envMeta.c
    let gMig ← migratesGoalM mCode mVk mRounds mBound curIm nxtIm
    runDagM zero ptrsB.b er zShape gMig envMeta.a envMeta.b envMeta.c
    -- Run migration verifier `migCodePtr` on `tb` (`hd = [curRoot, newRoot, ctx]`, 0 rounds)
    let tb := ptrsB.c
    let (hdBase, hdLen) ← consReadW (← addKW tb 1#64).toConsPtr
    requireEqW hdLen three
    sameD (← readD hdBase) curRoot
    sameD (← readD (← addKW hdBase 2#64)) newRoot
    sameD (← readD (← addKW hdBase 4#64)) ctx
    let (_, chLen) ← consReadW (← addKW tb 4#64).toConsPtr
    requireEqW chLen zero
    let sp ← hashAllocW tb zero ptrsB.d zero
    let _ ← callW kCode migCodePtr sp.fromHashPtr
    pure repH)

  -- What the prize is counted from: the steps of the verifier in force. It is opened only where a
  -- deferral made it another than the one above.
  let settled ← eqD byH wrH
  let opensBy ← isPaid &&w (← ~w settled)
  let pendingSteps ← withGuard opensBy (do
    let im ← openImplM ptrsC.a zero one
    sameD im.digest byH
    pure im.steps)
  let bySteps ← muxW opensBy pendingSteps curIm.steps

  -- === Move 5: Improve ===
  let (impBy, impPrize) ← withGuard isImp (do
    let nxtIm ← openImplM ptrsA.b zero one
    -- `ParetoEquiv` characterizes 0-round verifiers only, and requires strictly fewer steps!
    requireEqW curIm.rounds zero
    requireEqW nxtIm.rounds zero
    requireLtW nxtIm.steps bySteps
    let saved ← bySteps -w nxtIm.steps
    let m ← ProofFission.Book.mulW cfg.c saved
    let small ← isZeroW m.2
    let less ← m.1 <w s.a
    let prize ← muxW (← small &&w less) m.1 s.a
    -- Read 6 `Tms` pointers of `Translation` (`to, nxt, wit, back, nxt', wit'`) at `ptrsA.c`
    let (toPtr, nxtPtr, witPtr, backPtr) ← hashReadW ptrsA.c.toHashPtr
    let (nxt'Ptr, wit'Ptr, _, _) ← hashReadW (← addKW ptrsA.c 2#64).toHashPtr
    let (toH, _) ← astM toPtr zero
    let (nxtH, _) ← astM nxtPtr zero
    let (witH, _) ← astM witPtr zero
    let (backH, _) ← astM backPtr zero
    let (nxt'H, _) ← astM nxt'Ptr zero
    let (wit'H, _) ← astM wit'Ptr zero
    -- Verify `AdmitsVerifier` and finder-named `ParetoEquiv ∧ other = other` sharded `.zolean` DAGs!
    let gAdm ← admitsGoalM portsH exitH permH nxtIm
    runDagM zero ptrsB.a er zShape gAdm envMeta.a envMeta.b envMeta.c
    let gPar ← paretoGoalM portsH curIm nxtIm toH nxtH witH backH nxt'H wit'H other zero
    runDagM zero ptrsB.b er zShape gPar envMeta.a envMeta.b envMeta.c
    -- Translate old state -> new state (`tb[0] = oldState`, `ptrsA.d` = `newState` tape table `[0] = newState`)
    let spOld ← hashAllocW ptrsB.c zero zero zero
    let rOldRes ← callW kTm curIm.comPtr spOld.fromHashPtr
    let (rOldPtr, _) ← consReadW rOldRes.toConsPtr
    let rOld ← readD rOldPtr
    sameD rOld curRoot
    let iOldRes ← callW kCode curIm.invPtr spOld.fromHashPtr
    let (iOldOk, _) ← consReadW iOldRes.toConsPtr
    requireEqW iOldOk one
    let (newStateBase, newStateLen) ← consReadW ptrsA.d.toConsPtr
    let vMode ← constW 3#64
    let toCnt ← callW kLoop vMode toPtr [ptrsB.c, newStateBase, zero, zero]
    requireEqW newStateLen toCnt
    let spNew ← hashAllocW ptrsA.d zero zero zero
    let rNewRes ← callW kTm nxtIm.comPtr spNew.fromHashPtr
    let (rNewPtr, _) ← consReadW rNewRes.toConsPtr
    let rNew ← readD rNewPtr
    sameD rNew newRoot
    pure (← heldM nxtIm.digest nxtIm.digest, prize))

  -- === Move 6: Defer ===
  let (defBy, defPrize) ← withGuard isDef (do
    -- A public state is there to be moved: an opened account takes `Improve`.
    requireEqW cfg.b one
    sameD newRoot curRoot
    let nxtIm ← openImplM ptrsA.b zero one
    requireEqW curIm.rounds zero
    requireEqW nxtIm.rounds zero
    requireLtW nxtIm.steps bySteps
    let saved ← bySteps -w nxtIm.steps
    let m ← ProofFission.Book.mulW cfg.c saved
    let small ← isZeroW m.2
    let less ← m.1 <w s.a
    let prize ← muxW (← small &&w less) m.1 s.a
    let (toPtr, nxtPtr, witPtr, backPtr) ← hashReadW ptrsA.c.toHashPtr
    let (nxt'Ptr, wit'Ptr, _, _) ← hashReadW (← addKW ptrsA.c 2#64).toHashPtr
    let (toH, _) ← astM toPtr zero
    let (nxtH, _) ← astM nxtPtr zero
    let (witH, _) ← astM witPtr zero
    let (backH, _) ← astM backPtr zero
    let (nxt'H, _) ← astM nxt'Ptr zero
    let (wit'H, _) ← astM wit'Ptr zero
    let (mCode, mVk, mRounds, mBound, _, _) ← openMigM ptrsA.d zero one
    -- The three premises of `Run'.defer`. None mentions the root.
    let gAdm ← admitsGoalM portsH exitH permH nxtIm
    runDagM zero ptrsB.a er zShape gAdm envMeta.a envMeta.b envMeta.c
    let gPar ← paretoGoalM portsH curIm nxtIm toH nxtH witH backH nxt'H wit'H other zero
    runDagM zero ptrsB.b er zShape gPar envMeta.a envMeta.b envMeta.c
    let gMig ← migratesGoalM mCode mVk mRounds mBound curIm nxtIm
    runDagM zero ptrsB.c er zShape gMig envMeta.a envMeta.b envMeta.c
    pure (← heldM nxtIm.digest wrH, prize))
  let paidBy ← muxD isDef defBy impBy
  let prize ← muxW isDef defPrize impPrize

  -- Compute post-state fields and gains
  let by' ←
    muxD isInit initBy (←
    muxD isRep repBy (←
    muxD isPaid paidBy implH))
  let keepRoot ← isFund ||w isDep
  let root' ←
    muxD isInit initRoot (←
    muxD keepRoot curRoot newRoot)
  let stew' ←
    muxD isInit initStew (←
    muxD isStep newSteward steward)
  let bounty' ←
    muxW isInit zero (←
    muxW isFund (← s.a +w bountyAdd) (←
    muxW isPaid (← s.a -w prize) s.a))
  let in0' ←
    muxW isInit zero (←
    muxW isDep (← s.b +w dep0) (←
    muxW isStep stepIn0 s.b))
  let in1' ←
    muxW isInit zero (←
    muxW isDep (← s.c +w dep1) (←
    muxW isStep stepIn1 s.c))
  amountM bounty'
  amountM in0'
  amountM in1'

  let gain0 ←
    muxW isFund bountyAdd (←
    muxW isDep dep0 (←
    muxW isStep stepG0 (←
    muxW isPaid (← zero -w prize) zero)))
  let gain1 ←
    muxW isDep dep1 (←
    muxW isStep stepG1 zero)

  let held' ← heldComM zero by' root' stew' bounty' in0' in1'

  -- On `Improve` and `Defer`, bind `tx` as a two-party transaction paying `other` (finder) the prize (`agreeM`).
  withGuard isPaid (do
    let otherFirst ← neZeroW swept.c
    let left ← muxD otherFirst other me
    let right ← muxD otherFirst me other
    let tag ← constW portTag
    let c ← chainM z [⟨tag, zero, zero, zero⟩, me, vk, wantBefore, held', ⟨at_.a, gain0, cfg.a, zero⟩]
    sameD salt c
    let salted ← hashD salt z
    let wantTx ← chainM z [salted, left, right]
    sameD tx wantTx)

  -- Return `StateAbi ⟨4, 17⟩` output list
  let post ← allocD held'
  let l ← listM zero ([zero, gain0, gain1] ++ tx.wires ++ [at_.a, at_.b] ++ me.wires ++ inst.wires)
  let ret ← consAllocW post.fromHashPtr l
  pure ret.fromConsPtr

/-! ## The book -/

def climbSrc    : SemSrc := SemM.regionC climbId    "ssq_agile_climb" 1 9 climbAgileProg
def sigSrc      : SemSrc := SemM.regionC sigId      "ssq_agile_sig"   1 9 sigAgileProg
def bitsSrc     : SemSrc := SemM.regionC bitsId     "ssq_agile_bits"  1 4 bits256Prog
def natSrc      : SemSrc := SemM.regionC natId      "ssq_agile_nat"   1 0 natProg
def astSrc      : SemSrc := SemM.regionC astId      "ssq_agile_ast"   1 0 astProg
def evalTmSrc   : SemSrc := SemM.regionC evalTmId   "ssq_agile_tm"    1 0 evalTmProg
def evalCodeSrc : SemSrc := SemM.regionC evalCodeId "ssq_agile_code"  1 0 evalCodeProg
def auxLoopSrc  : SemSrc := SemM.regionC auxLoopId  "ssq_agile_loop"  1 4 auxLoopProg
def busPortSrc  : SemSrc := SemM.regionC busPortId  "ssq_agile_bus"   1 0 busPortProg
def checkDagSrc : SemSrc := SemM.regionC checkDagId "ssq_agile_dag"   1 0 checkDagProg
def entrySrc    : SemSrc := SemM.regionC entryId    "ssq_agile"       1 8 entryProg
def mul256Src   : SemSrc := SemM.regionC mul256Id   "ssq_agile_mul"   1 8 mul256Prog
def mul64Src    : SemSrc := SemM.regionC mul64Id    "ssq_agile_mul64" 1 0 mul64Prog

/-- **The 22-region book of an agile-verifier account** (`0..8` transparent child verifier,
`9..19` agile machine + sharded `.zolean` DAG verifier + entry, `20..21` products). -/
def agileBook : SemBook :=
  { name := "solana_squared_agile", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := PanZk.Zkvm.TransparentMachine.machineBook.srcs ++
      [climbSrc, sigSrc, bitsSrc, natSrc, astSrc, evalTmSrc, evalCodeSrc, auxLoopSrc,
       busPortSrc, checkDagSrc, entrySrc, mul256Src, mul64Src] }

/-- `StateAbi ⟨4, 17⟩` matching `ClosingBook` lane 18 (`BOUND`). -/
def agileAbi : StateAbi := ⟨4, 17⟩

/-- Emit `solana_squared_agile.semstate` and `.digest` into `dir`. -/
def emit (dir : String) : IO Unit :=
  Fold.writeBook dir "solana_squared_agile" agileBook agileAbi

#assert_std_axioms agileBook agileAbi emit

end PanZk.Zkvm.SolanaSquared.Agile
