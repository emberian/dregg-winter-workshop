-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Program
import PanZk.Zkvm.SolanaSquaredBook.MempoolBook
import PanZk.Zkvm.SolanaSquaredFold

/-!
# Permissionless SettleV3 over a closed span

The verifier occupies regions 0 through 8. Region 9 opens the old header
and the vault instance, checks a single span against a constant registry
digest, and requires the empty residual chain. Its public words are exactly
those of the custody book. The two additional cells after the metadata
identify the child and the array of descriptor names.

For a native forced public transaction the crossing carries SSQPLD01,
bound to the refund key. A refund is an authenticated kBack exit with
the same inbox index. Only calls that did not go back add an action.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.CustodyWrap

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState

set_option autoImplicit false

def crossing (H : Comp) (r : Record) : Crossing :=
  if r.mint = Dg.zero then
    if r.kind = 1#64 then ⟨r.recipient, r.amount, kCall, carried H r.refund r.payload⟩
    else ⟨r.recipient, r.amount, kValue, carried H r.refund Dg.zero⟩
  else ⟨r.recipient, r.amount, tokenKind r.decimals, carried H r.refund r.mint⟩

def EntersAs (H : Comp) (r : Record) (x : Crossing) : Prop := crossing H r = x

def calls (es : List Crossing) : Word → List Crossing → Nat
  | _, [] => 0
  | i, x :: xs => (if x.kind = kCall ∧ wentBack es i = false then 1 else 0) + calls es (i + 1#64) xs

theorem actions (es : List Crossing) (i : Word) (xs : List Crossing) :
    owes es i xs = xs.length + calls es i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [owes, calls, List.length_cons, ih]
    split <;> omega

#tooth call_and_refund : ∀ (H : Comp) (r : Record), r.mint = Dg.zero → r.kind = 1#64 →
    EntersAs H r ⟨r.recipient, r.amount, kCall, carried H r.refund r.payload⟩ ∧
    owes [] r.seq [crossing H r] = 2 ∧
    owes [givenBack r.refund r.amount r.seq] r.seq [crossing H r] = 1 := by
  intro H r native forced
  simp [EntersAs, crossing, native, forced, owes, back_word, wentBack, givenBack]

#tooth token_precedence : ∀ (H : Comp) (r : Record), r.mint ≠ Dg.zero →
    EntersAs H r ⟨r.recipient, r.amount, tokenKind r.decimals, carried H r.refund r.mint⟩ := by
  intro H r minted
  simp [EntersAs, crossing, minted]

def scanId : Nat := 15
def recordId : Nat := 11

/-- Search only the exit tape whose digest is checked by the output region. -/
def returnedProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let seq ← carryInW 0
  let zero ← constW 0#64
  let one ← constW 1#64
  let back ← constW kBack
  let self ← constW (BitVec.ofNat 64 scanId)
  let more ← neZeroW n
  let answer ← withGuard more (do
    let q ← addKW p 2#64
    let data ← readPair q
    let t ← addKW p 4#64
    let (_, tag) ← consReadW t.toConsPtr
    let refund ← eqW tag back
    let ours ← eqD data ⟨seq, zero, zero, zero⟩
    let hit ← refund &&w ours
    let skip ← ~w hit
    let next ← addKW p 5#64
    let left ← n -w one
    let rest ← withGuard skip (callNextW self next left [seq])
    muxW hit one rest)
  muxW more answer zero

def recordProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let k : DW := dwAt 10
  let seq ← carryInW 12
  let ref ← carryInW 13
  let calls ← carryInW 14
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (sq, posted) ← consReadW p.toConsPtr
  let p₁ ← addKW p 1#64
  let mint ← readPair p₁
  let p₃ ← addKW p 3#64
  let (amount, kd) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 4#64
  let refund ← readPair p₄
  let p₆ ← addKW p 6#64
  let recipient ← readPair p₆
  let p₈ ← addKW p 8#64
  let payload ← readPair p₈
  requireEqW sq seq
  requireLeW posted ref
  -- Token records keep their mint even when the low tag is one.
  let tok ← someD mint
  let dec ← shrW kd 32
  let d8 ← shlW dec 8
  let five ← constW 5#64
  let tk ← d8 ||w five
  let mask ← constW 0xffffffff#64
  let kind ← kd &&w mask
  let publicTx ← eqW kind one
  let native ← ~w tok
  let forced ← native &&w publicTx
  let nativeKind ← muxW forced one zero
  let ckind ← muxW tok tk nativeKind
  let nativeWhat ← muxD forced payload z
  let what ← muxD tok mint nativeWhat
  let extra ← withGuard forced (do
    let h ← constW 9#64
    let (_, names) ← consReadW h.toConsPtr
    let countsAt ← addKW names 10#64
    let (_, exits) ← consReadW countsAt.toConsPtr
    let xt ← addKW names 12#64
    let (tape, _) ← consReadW xt.toConsPtr
    let scan ← constW (BitVec.ofNat 64 scanId)
    let sentBack ← callW scan tape exits [seq]
    one -w sentBack)
  let increment ← muxW forced extra zero
  let calls' ← calls +w increment
  let data ← hashD refund what
  let acc' ← chainM acc [recipient, data, ⟨one, amount, ckind, zero⟩]
  -- The vault's chain.
  let tag ← constW tagLink
  let top ← constW padEnd
  let o ← twoBlocksK ([tag] ++ k.wires ++ [sq, posted] ++ mint.wires ++ [amount] ++ refund.wires ++ recipient.wires ++ [kd] ++ payload.wires ++
    [one] ++ List.replicate 7 zero ++ [top]) zero
  let k' := headD o
  let seq' ← seq +w one
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← constW (BitVec.ofNat 64 recordId)
  let p' ← addKW p 10#64
  let o₁ ← withGuard more (callNextW r p' n' (acc'.wires ++ target.wires ++ k'.wires ++ [seq', ref, calls', zero]))
  let last ← ~w more
  let e ← withGuard last (do
    sameD acc' target
    let s4 ← consAllocW calls' zero
    let s3 ← consAllocW k'.d s4.fromConsPtr
    let s2 ← consAllocW k'.c s3.fromConsPtr
    let s1 ← consAllocW k'.b s2.fromConsPtr
    let s0 ← consAllocW k'.a s1.fromConsPtr
    pure s0.fromConsPtr)
  muxW more o₁ e

/-- A force-window receipt always has zero committee and rotation.
Neither the proof nor the arena chooses which registry to use. -/
def settleProg (fixed : Dg) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let vault : DW := dwAt 6
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let nine ← constW 9#64
  let (_, names) ← consReadW nine.toConsPtr
  let (inst, _) ← instM names vault zero
  let i0 ← openM pre z zero
  let h ← addKW names 10#64
  let (nrec, nexit) ← consReadW h.toConsPtr
  let h₁ ← addKW names 11#64
  let (ref, rtape) ← consReadW h₁.toConsPtr
  let h₂ ← addKW names 12#64
  let (xtape, _) ← consReadW h₂.toConsPtr
  let h₃ ← addKW names 13#64
  let k0 ← readPair h₃
  let p ← addKW names 19#64
  let (base, j) ← consReadW p.toConsPtr
  let q ← addKW names 20#64
  let (first, count) ← consReadW q.toConsPtr
  let keys ← Fold.keysM (some fixed)
  let hash ← constW 10#64
  let res ← callW hash first count (z.wires ++ z.wires)
  let (digest, _) ← consReadW res.toConsPtr
  let actual ← readD digest
  sameD actual keys
  let cp ← Fold.childM base
  let cq ← Fold.keyM cp j first count keys
  let child ← Fold.statementM cp cq
  sameD child.pre pre
  sameD child.inst inst
  sameD child.claims z
  let bound ← constW (BitVec.ofNat 64 Fold.actsBound)
  requireLtW child.acts bound
  let root ← allocD child.post
  let acts := child.acts
  let took := child.deposits
  let pays := child.exits
  let com := z
  let rot := z
  let maxRecords ← constW 0x100000000#64
  requireLtW zero nrec
  requireLtW nrec maxRecords
  let cap ← constW 2048#64
  requireLeW nexit cap
  -- The entries.
  let someR ← neZeroW nrec
  let noneR ← ~w someR
  let kr ← constW (BitVec.ofNat 64 recordId)
  let (kEnd, calls₀) ← withGuard someR (do
    let rr ← callW kr rtape nrec (z.wires ++ took.wires ++ k0.wires ++ [i0, ref, zero, zero])
    let (a, t₁) ← consReadW rr.toConsPtr
    let (b, t₂) ← consReadW t₁.toConsPtr
    let (c, t₃) ← consReadW t₂.toConsPtr
    let (d, t₄) ← consReadW t₃.toConsPtr
    let (cl, _) ← consReadW t₄.toConsPtr
    pure ((⟨a, b, c, d⟩ : DW), cl))
  withGuard noneR (sameD took z)
  let inbox ← muxD someR kEnd z
  let calls ← muxW someR calls₀ zero
  let upTo ← i0 +w nrec
  -- The exits.
  let someX ← neZeroW nexit
  let noneX ← ~w someX
  let ko ← constW (BitVec.ofNat 64 12)
  let kn ← constW (BitVec.ofNat 64 13)
  let (total₀, tree₀) ← withGuard someX (do
    let s ← callW ko xtape nexit (z.wires ++ pays.wires ++ [zero, zero])
    let tp ← callW kn zero cap ([xtape, nexit] ++ vault.wires)
    let t ← readD tp
    pure (s, t))
  withGuard noneX (sameD pays z)
  let total ← muxW someX total₀ zero
  let exits ← muxD someX tree₀ z
  let due ← nrec +w calls
  requireEqW acts due
  -- The root after and the statement's twenty words.
  let s19 ← consAllocW ref zero
  let s18 ← consAllocW upTo s19.fromConsPtr
  let s17 ← consAllocW inbox.d s18.fromConsPtr
  let s16 ← consAllocW inbox.c s17.fromConsPtr
  let s15 ← consAllocW inbox.b s16.fromConsPtr
  let s14 ← consAllocW inbox.a s15.fromConsPtr
  let s13 ← consAllocW com.d s14.fromConsPtr
  let s12 ← consAllocW com.c s13.fromConsPtr
  let s11 ← consAllocW com.b s12.fromConsPtr
  let s10 ← consAllocW com.a s11.fromConsPtr
  let s9 ← consAllocW total s10.fromConsPtr
  let s8 ← consAllocW nexit s9.fromConsPtr
  let s7 ← consAllocW exits.d s8.fromConsPtr
  let s6 ← consAllocW exits.c s7.fromConsPtr
  let s5 ← consAllocW exits.b s6.fromConsPtr
  let s4 ← consAllocW exits.a s5.fromConsPtr
  let s3 ← consAllocW rot.d s4.fromConsPtr
  let s2 ← consAllocW rot.c s3.fromConsPtr
  let s1 ← consAllocW rot.b s2.fromConsPtr
  let s0 ← consAllocW rot.a s1.fromConsPtr
  let ret ← consAllocW root s0.fromConsPtr
  pure ret.fromConsPtr


def book (fixed : Dg) : SemBook where
  name := "solana_squared_custody_wrap"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++ [
    SemM.regionC 9 "ssq_force_settle" 1 8 (settleProg fixed),
    SemM.regionC 10 "ssq_force_chain" 1 8 (Fold.chainProg 10),
    SemM.regionC recordId "ssq_force_record" 1 16 recordProg,
    SemM.regionC 12 "ssq_force_out" 1 10 (outProgAt 12),
    SemM.regionC 13 "ssq_force_node" 1 6 (nodeProgAt 13 14),
    SemM.regionC 14 "ssq_force_leaf" 1 6 leafProg,
    SemM.regionC scanId "ssq_force_returned" 1 1 returnedProg]

def emit (dir : String) (words : List String) : IO Unit := do
  let some [a, b, c, d] := words.mapM String.toNat? | throw (IO.userError "expected four decimal key words")
  unless [a, b, c, d].all (· < 2 ^ 64) do throw (IO.userError "key word overflow")
  let fixed : Dg := ⟨w64 a, w64 b, w64 c, w64 d⟩
  Fold.writeBook dir "solana_squared_custody_wrap" (book fixed) custodyAbi

#assert_std_axioms actions call_and_refund token_precedence returnedProg recordProg settleProg book emit

end PanZk.Zkvm.SolanaSquared.Book.CustodyWrap
