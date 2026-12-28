-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.ProofFission.Program
import Dsig.Tooth

/-!
# Bound launch account, ClosingBook lane 18

An account per venue. One transition updates a leaf of the 128-pocket tree.
- `Open` and `Close` bind a companion Pool5 leg via `tx_of` (real shielded spend
  on `Open`; cash in Pool5, with a second standard DRGPOOL5 note in the issuer tree for goods, or split SOL to `owner` on `Close`).
- `Row` binds a companion leg at the pocket's named `signer` account (any nonzero
  account chosen at `Open`; private auction selection, `check_funding`, and
  distributed TIBE/RSS clearing belong to a separate clearing verifier).
- `Release` enforces `signer == creator` (the creator signing account committed at
  `Create`) and `epoch >= launchEpoch + minCliff`, where `slot` is the bound claim's
  ledger slot and `epoch = slot / epochSlots` is checked at full width.
- Pre-graduation `Row` enforces `(vs + sol') * (vt + tok') >= (vs + sol) * (vt + tok)`
  and allows per-pocket multi-batch windows (`1, 2, 8, 16, 64, 256`) with inclusive
  ledger-slot deadline `slot + windows - 1` (retiring at `slot + windows` or upon
  graduation, matching DF123's clocked `S..=S+H-1` horizon; no venue-wide lock).
- The graduated account binds the pool commitment and both vault balances.
  The runtime executes the ladder and checks its opening. The program checks
  conservation across a trade and the pocket exit, not the ladder algorithm.

`SolanaSquaredLaunchpadLegSound` proves the signer check and the two
balance equations on the actual heap of a successful run.
-/
namespace PanZk.Zkvm.SolanaSquared.LaunchpadLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (mulW)
set_option autoImplicit false
set_option maxRecDepth 12000

abbrev U := W .u64
private abbrev Part := Nat × List U

private def lit (x : Nat) : SemM U := constW (BitVec.ofNat 64 x)
def block (i : Nat) : SemM DW := do readD (← constW (BitVec.ofNat 64 (2*i)))

private def plus (x y : U) : SemM U := do
  let a ← x +w y
  requireLeW x a
  return a

private def permW (st : List U) : SemM (List U) := fun _ => do
  let a ← CertSP.emitOp (.hashAl (st.map W.id) 25) rfl
  return (List.range 25).map fun i => ⟨a + i⟩

private def xorL : List U → List U → SemM (List U)
  | x :: xs, y :: ys => do
    let z ← x ^w y
    let r ← xorL xs ys
    pure (z :: r)
  | _, ys => pure ys

private def tag (s : String) : SemM Part := do
  let b := s.toUTF8.data
  let mut ws := #[]
  for i in [0:(b.size+7)/8] do
    let mut n := 0
    for j in [0:8] do
      n := n + (b[8*i+j]?.getD 0).toNat * 256 ^ j
    ws := ws.push (← lit n)
  return (b.size, ws.toList)

private def packParts (parts : List Part) : SemM Part := do
  let z ← lit 0
  let size := parts.foldl (fun n p => n + p.1) 0
  let mut words := Array.replicate ((size + 7) / 8 + 1) z
  let mut len := 0
  for (n, xs) in parts do
    let mut atByte := len
    for x in xs do
      let i := atByte / 8
      let shift := (atByte % 8) * 8
      let lo ← if shift == 0 then pure x else shlW x (UInt8.ofNat shift)
      let hi ← if shift == 0 then pure z else shrW x (UInt8.ofNat (64 - shift))
      words := (words.set! i (← xorW (words[i]?.getD z) lo)).set! (i + 1) hi
      atByte := atByte + 8
    len := len + n
  return (len, words.toList.take ((len + 7) / 8))

/-- Exact TurboSHAKE256 (domain `0x1F`) of concatenated byte slices without length prefixes. -/
def hash32RawM (parts : List Part) : SemM DW := do
  let (len, packed) ← packParts (parts ++ [(1, [← lit 31])])
  let words := packed.toArray
  let z ← lit 0
  let mut st := List.replicate 25 z
  for i in [0:(len + 135) / 136] do
    let mut blk := #[]
    for j in [0:17] do
      let x := words[17 * i + j]?.getD z
      let w ← if j == 16 && (i + 1) * 136 ≥ len then xorW x (← constW 0x8000000000000000#64) else pure x
      blk := blk.push w
    st ← permW (← xorL blk.toList st)
  return ⟨st.getD 0 z, st.getD 1 z, st.getD 2 z, st.getD 3 z⟩

/-- Exact `digest50_framed` (`TurboSHAKE256`, domain `0x1F`) truncated to 32 bytes (`DW`). -/
def hash32FramedM (label : String) (parts : List Part) : SemM DW := do
  let mut msg := #[]
  for p in (← tag label) :: parts do
    msg := (msg.push (8, [← lit p.1])).push p
  hash32RawM msg.toList

/-- Simultaneously climb `oldLeaf` and `newLeaf` along the same depth-7 Merkle siblings. -/
private def climbPairM (oldLeaf newLeaf : DW) (idx : U) : List DW → SemM (DW × DW)
  | [] => pure (oldLeaf, newLeaf)
  | s :: rest => do
    let side ← bit0W idx
    let a ← hashD (← muxD side s oldLeaf) (← muxD side oldLeaf s)
    let b ← hashD (← muxD side s newLeaf) (← muxD side newLeaf s)
    climbPairM a b (← shrW idx 1) rest

/-- Kind zero, the 50-byte padded address, and the issuer namespace bit. -/
def assetM (home : DW) (z : U) : SemM U := do
  let digest ← hash32RawM [← tag "DRGRIGHT/v1", (50, home.wires ++ [z,z,z]), (8,[z])]
  orW digest.a (← lit (2^63))

def sessionM (pk bal salt : DW) : SemM DW := do
  hash32RawM [← tag "DRGSESS1", (32,pk.wires), (24,[bal.a,bal.b,bal.c]), (32,salt.wires)]

def noteM (asset amount : U) (owner salt z : DW) : SemM DW := do
  hash32RawM [(7,[← lit 0x01354e50475244]), (32,[asset,z.a,z.a,z.a]), (8,[amount]),
    (32,owner.wires), (32,z.wires), (24,[salt.a,salt.b,salt.c])]

def invariantM (params old fresh : DW) : SemM Unit := do
  let a ← mulW (← plus params.a old.a) (← plus params.b old.b)
  let b ← mulW (← plus params.a fresh.a) (← plus params.b fresh.b)
  requireW (← orW (← ltW a.2 b.2) (← andW (← eqW a.2 b.2) (← leW a.1 b.1)))

private def resultM (post tx home inst : DW) (nonce slot cash z : U) : SemM U := do
  let root ← allocD post
  let mut tail := z
  for x in ([z,cash,z] ++ tx.wires ++ [nonce,slot] ++ home.wires ++ inst.wires).reverse do
    tail := (← consAllocW x tail).fromConsPtr
  return (← consAllocW root.fromHashPtr tail).fromConsPtr

/-- Quote owed by the two bins of the graduated pool. One bin starts sold.
The unallocated dust and the per-trade fee stay in the vault. -/
private def owedM (floorGoods depth bid ask goods z : U) : SemM U := do
  let upper ← plus floorGoods depth
  requireLeW goods upper
  let sold ← upper -w goods
  requireLeW sold (← plus depth depth)
  let top ← ltW depth sold
  let l ← mulW bid (← muxW top depth sold)
  let r ← mulW ask (← muxW top (← sold -w depth) z)
  requireEqW l.2 z
  requireEqW r.2 z
  plus l.1 r.1

private def ladderM (phase old fresh : DW) (z one : U) : SemM Unit := do
  let witness ← block 33
  let depth ← muxW (← ltW phase.c phase.d) phase.c phase.d
  requireLtW witness.b depth
  let v ← mulW witness.a depth
  requireEqW v.2 z
  requireEqW phase.c (← plus v.1 witness.b)
  let ask ← plus witness.a (← muxW (← isZeroW witness.b) z one)
  let before ← owedM phase.d depth witness.a ask old.b z
  let after ← owedM phase.d depth witness.a ask fresh.b z
  requireW (← ~w (← eqW old.b fresh.b))
  requireLeW before old.a
  requireEqW fresh.a (← plus (← plus (← old.a -w before) after) one)

/-- The fixed tape layout is shared with step/closing/launchpad.rs.
Clock = launch epoch, minimum cliff, original allocation, slots per epoch.
Reserve = real SOL, real tokens, remaining grant, row number.
Phase = asset, graduation slot (0 before graduation), floor SOL, floor tokens.
Balance = money, tokens, pocket nonce, remaining passive windows.
Meta (block 30) = prior window deadline slot, 0, 0, 0. -/
def bodyM (place creator signer old fresh a b : DW) : SemM U := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let one ← lit 1
  let tx ← block 0
  let home ← block 1
  let inst ← block 2
  let pool ← block 4
  let cfg ← block 5
  let clock ← block 6
  let symbol ← block 8
  let phase ← block 11
  let pk ← block 12
  let owner ← block 13
  let salt ← block 17
  let nextSalt ← block 18
  let tape ← block 19
  let row ← block 20
  let aux ← block 21
  let exitKey ← block 29
  let viewKey ← block 37
  let oldDeadline := (← block 30).a
  let slot := place.b
  let epoch := aux.c
  let init ← eqW place.c z
  let fund ← eqW place.c one
  let tap ← eqW place.c (← lit 2)
  let release ← eqW place.c (← lit 3)
  let close ← eqW place.c (← lit 4)
  let redeem ← eqW place.c (← lit 5)
  -- Block 16 counts the whole successor cash inventory, including the
  -- transaction fee. Only the net balance is committed into the pocket.
  let fee := (← block 34).a
  requireLeW fee b.a
  whenW (← ~w tap) do requireEqW fee z
  let b : DW := ⟨← b.a -w fee,b.b,b.c,b.d⟩
  requireLtW place.d (← lit 128)
  let cliff ← lit 256
  sameD (dwAt 6) (← hashD pool ⟨clock.d,cliff,z,z⟩)
  let prod ← mulW epoch clock.d
  requireEqW prod.2 z
  requireLtW aux.d clock.d
  requireEqW slot (← plus prod.1 aux.d)
  requireLeW cliff clock.b
  let unlock ← plus clock.a clock.b
  requireLeW clock.a epoch
  for v in cfg.wires do
    amountM v
    requireLtW z v
  for v in [old.d,fresh.d,a.c,a.d,b.c,b.d] do amountM v
  whenW (← isZeroW phase.b) do requireLtW z fresh.b
  requireLeW fresh.b cfg.c
  let asset ← assetM home z
  requireEqW phase.a asset
  let grad ← ~w (← isZeroW phase.b)
  let ready ← leW cfg.d fresh.a
  -- Per-pocket window life anchored to the ledger's own slot clock (aligned with DF123):
  -- a horizon H opened at slot S is live on S..=S+H-1 (deadline = S + H - 1) and
  -- retires at S + H (`slot > oldDeadline`) or upon graduation. Other pockets trade freely.
  let liveWindow ← andW (← ~w (← isZeroW a.d)) (← andW (← leW slot oldDeadline) (← ~w grad))
  let freshDeadline ← plus (← muxW tap slot z) (← muxW tap (← aux.b -w one) z)
  let nextDeadline ← muxW tap (← muxW (← isZeroW b.d) z (← muxW liveWindow oldDeadline freshDeadline)) z
  let cross ← andW (← ~w grad) ready
  let nextPhase ← muxD (← andW tap cross) ⟨asset,slot,fresh.a,fresh.b⟩ phase
  let opened ← orW init fund
  let changed ← orW tap release
  let previous ← sessionM pk a salt
  let successor ← sessionM pk b nextSalt
  let nativeOnly ← isZeroW a.b
  let half ← muxW nativeOnly (← shrW a.a 1) z
  let s0 ← block 35
  let s1 ← block 36
  let left ← noteM z (← a.a -w half) owner s0 zero
  let right ← noteM (← muxW nativeOnly z asset) (← muxW nativeOnly half a.b) owner s1 zero
  let splitSalt ← hash32FramedM "solana-squared.shield/v1" [(64,left.wires ++ right.wires),(8,[place.a])]
  -- The configured Pool5 account only holds its configured assets. Rights
  -- remain under the issuer, in a distinct leaf for a standard goods note.
  let cashSalt ← hash32FramedM "solana-squared.shield/v1" [(32,left.wires),(8,[place.a])]
  let payout ← muxD nativeOnly splitSalt cashSalt
  let marker : DW := ⟨← lit 0x35544f4e475244,z,z,z⟩
  let receipt ← chainM marker [right,signer]
  let spent ← chainM marker [← noteM asset a.b owner row zero,signer]
  let oldLeaf ← chainM zero [previous,owner,signer,exitKey,viewKey,tape,⟨a.d,aux.a,oldDeadline,z⟩]
  let head ← hashD tape (← chainM zero [row,⟨slot,fresh.d,a.c,b.d⟩,previous,successor])
  let opening ← orW fund redeem
  let newLeaf ← chainM zero [successor,owner,signer,exitKey,viewKey,← muxD opening zero head,⟨b.d,← muxW opening z slot,nextDeadline,z⟩]
  let mut path := #[]
  for i in [0:7] do path := path.push (← block (22+i))
  let withdrawn ← muxD (← orW init nativeOnly) zero receipt
  let roots ← climbPairM (← muxD opened zero (← muxD redeem spent oldLeaf))
    (← muxD (← orW init close) withdrawn newLeaf) place.d path.toList
  let config ← chainM zero [cfg,clock,creator,symbol]
  let oldPool ← block 31
  let nextPool ← block 32
  sameD (← muxD grad zero oldPool) zero
  let afterGrad ← neZeroW nextPhase.b
  requireW (← eqW afterGrad (← ~w (← eqDM nextPool zero)))
  whenW (← ~w tap) do sameD oldPool nextPool
  let pre ← chainM config [old,phase,roots.1,oldPool]
  let post ← chainM config [fresh,nextPhase,roots.2,nextPool]
  let before ← muxD init zero pre
  sameD (dwAt 2) before
  whenW init do
    requireEqW place.a z
    requireEqW epoch clock.a
    let cap ← mulW clock.c (← lit 10)
    requireEqW cap.2 z
    requireLeW cap.1 cfg.c
    whenW (← ltW z clock.c) do requireW (← ~w (← eqDM creator zero))
    sameD old ⟨z,← cfg.c -w clock.c,clock.c,z⟩
    sameD phase ⟨asset,z,z,z⟩
    let mut empty := zero
    for _ in [0:7] do empty ← hashD empty empty
    sameD roots.2 empty
  whenW (← ~w init) do
    requireW (← ~w (← eqDM owner zero))
    requireW (← ~w (← eqDM signer zero))
    requireW (← ~w (← eqDM pk zero))
  whenW redeem do
    requireLtW z a.b
    sameD b ⟨z,a.b,z,z⟩
    requireW (← ~w (← eqDM exitKey zero))
    requireW (← ~w (← eqDM nextSalt zero))
  whenW fund do
    requireLeW (← lit 2) b.a
    requireW (← ~w (← eqDM exitKey zero))
    sameD b ⟨b.a,z,z,z⟩
    requireW (← ~w (← eqDM nextSalt zero))
  whenW (← ~w changed) do sameD old fresh
  whenW changed do
    requireLtW aux.a slot
    requireEqW b.c (← plus a.c one)
    requireW (← ~w (← eqDM row zero))
    requireW (← ~w (← eqDM nextSalt zero))
    requireW (← ~w (← eqDM nextSalt salt))
  whenW tap do
    requireEqW fresh.c old.c
    requireEqW fresh.d (← plus old.d one)
    whenW (← ~w grad) do invariantM cfg old fresh
    whenW grad do ladderM phase old fresh z one
    let short ← orW (← orW (← eqW aux.b (← lit 2)) (← eqW aux.b (← lit 8))) (← eqW aux.b (← lit 16))
    let long ← orW (← eqW aux.b (← lit 64)) (← eqW aux.b (← lit 256))
    requireW (← orW (← orW short long) (← eqW aux.b one))
    whenW (← orW liveWindow grad) do requireEqW aux.b one
    -- A certified missing opening can retire the reservation without
    -- moving either asset. Only an unchanged portfolio may skip rows.
    let retire ← andW liveWindow (← isZeroW b.d)
    whenW (← andW retire (← ltW one a.d)) do
      requireEqW fee z
      requireEqW old.a fresh.a
      requireEqW old.b fresh.b
    requireEqW (← plus b.d one) (← muxW retire one (← muxW liveWindow a.d aux.b))
  whenW release do
    requireLeW unlock epoch
    requireLtW z old.c
    requireW (← ~w liveWindow)
    requireEqW b.d z
    sameD fresh ⟨old.a,old.b,z,old.d⟩
  -- The two salts differ even on an empty pocket. A pure SOL exit keeps the two-note split.
  whenW close do
    requireEqW s0.d z
    requireEqW s1.d z
    requireW (← ~w (← eqDM s0 s1))
    sameD row (← hashD s0 s1)
    sameD exitKey (← hashD row pk)
    requireW (← ~w liveWindow)
  -- The wallet can independently authorize this opening without receiving
  -- the issuer's entire pocket tree. The current root still binds the path.
  let target ← muxD fund newLeaf post
  let action ← chainM zero [inst,home,before,target,⟨place.a,place.c,place.d,← muxW fund b.a z⟩]
  let id ← chainM zero [← hashD (← muxD close payout action) zero,home]
  let other ← muxD (← orW changed redeem) signer pool
  sameD tx (← muxD init id (← hashD id other))
  let gain ← muxW fund b.a (← muxW close (← z -w a.a) (← z -w fee))
  resultM post tx home inst place.a slot gain z

/-- The two totals fit in a word because each summand is below 2^62. -/
def totalsM (v p : DW) : SemM DW := do
  amountM v.a
  amountM v.b
  amountM v.c
  amountM p.a
  amountM p.b
  let cash ← v.a +w p.a
  let goods ← (← v.b +w v.c) +w p.b
  return ⟨cash,goods,cash,goods⟩

def entryM : SemM U := do
  let place ← block 3
  let creator ← block 7
  let signer ← block 14
  requireLtW place.c (← constW 6#64)
  let release ← eqW place.c (← constW 3#64)
  sameD (← muxD release signer creator) creator
  let old ← block 9
  let fresh ← block 10
  let a ← block 15
  let b ← block 16
  let pre ← totalsM old a
  let post ← totalsM fresh b
  let row ← eqW place.c (← constW 2#64)
  sameD (← muxD (← orW row release) pre post) post
  bodyM place creator signer old fresh a b

def abi : StateAbi := ⟨4,17⟩
def book : SemBook where
  name := "ssq_launchpad"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [SemM.regionC 0 "ssq_launchpad" 1 8 entryM]

def emit (dir : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid launchpad book")
  IO.FS.writeBinFile s!"{dir}/ssq_launchpad.semstate" (encodeStateBook book abi)

def product (vs vt cash goods : Nat) := (vs+cash)*(vt+goods)
def unlocked (launch cliff now : Nat) : Prop := launch + cliff ≤ now
def advances (old fresh remaining next : Nat) : Prop := fresh = old+1 ∧ remaining = next+1
def windowLive (remaining slot deadline gradSlot : Nat) : Prop :=
  0 < remaining ∧ slot ≤ deadline ∧ gradSlot = 0

structure Inventory where
  curve : Nat
  locked : Nat
  pockets : Nat

def Inventory.total (x : Inventory) := x.curve + x.locked + x.pockets

inductive Batch : Inventory → Inventory → Prop where
  | order (x y : Inventory) (held : x.locked = y.locked)
      (trade : x.curve + x.pockets = y.curve + y.pockets) : Batch x y
  | grant (x : Inventory) : Batch x ⟨x.curve, 0, x.pockets + x.locked⟩
  | seq {x y z : Inventory} : Batch x y → Batch y z → Batch x z

theorem supply {x y : Inventory} (h : Batch x y) : x.total = y.total := by
  induction h with
  | order => unfold Inventory.total; omega
  | grant => simp [Inventory.total, Nat.add_comm, Nat.add_left_comm]
  | seq _ _ ih jh => exact ih.trans jh

#tooth underpaid : ¬ product 100 100 0 800 ≤ product 100 100 1 700 := by decide
#tooth postgradUnderpaid : ¬ product 0 0 100000 8000 ≤ product 0 0 88888 9000 := by decide
#tooth premature : ¬ unlocked 7 256 262 := by unfold unlocked; decide
#tooth repeated : ¬ advances 9 9 16 15 ∧ ¬ advances 9 10 16 14 := by unfold advances; decide
#tooth expiredWindow : ¬ windowLive 255 289 288 0 ∧ ¬ windowLive 255 40 288 39 := by
  unfold windowLive; decide
#assert_std_axioms supply underpaid postgradUnderpaid premature repeated expiredWindow invariantM sessionM assetM noteM hash32RawM hash32FramedM entryM book

end PanZk.Zkvm.SolanaSquared.LaunchpadLeg
