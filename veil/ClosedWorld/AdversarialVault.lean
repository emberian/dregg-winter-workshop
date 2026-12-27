-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Ends
import SolanaLift.Vault.Emitted

/-!
# Lives of a vault among people who send anything

The world of `ClosedWorld.Ends`, in which now and then mallory sends an instruction. It is one that somebody could send in that state (`plans`): an entry of each kind, the word on what is sealed, a settlement by a
true check, the committee's successor, the end, whatever is due, and a stake and what becomes of it. Then up to two things about it are changed (`twisted`): an account is given twice, or is another; a word of the
data is one of those at which sums wrap; a byte differs; the data end early or go on; an account is left out. Among the other accounts are copies of the vault's own records that a program of mallory's has, with
more lamports in them, and records of a second vault, whose committee is mallory alone (`decoys`). Mallory signs for her own addresses and for her seat of the committee, and for nothing else.

What the program refuses changes nothing. After what it takes:

* nobody else has less, of lamports or of tokens (`harmed`);
* the vault has what its own counts say it owes, those counts are in their order, and there are tokens for every stake (`short`);
* the ledger's state, the counts of what batches took and paid, and the committee changed only by a settlement that is the one an honest settler would have made of the same batch, signed by a quorum (`settles`), and the
  vault ended only when its time was over;
* from there the vault is frozen and emptied: alice has all that is due to her, the vault keeps its rent, and mallory has no more than what is hers (`endsWell`); and at the end of the life the honest staker has the
  whole stake back (`stakesOut`).

A new entry of mallory's is taken into the ledger as what its record says, so the life goes on with it.

A walk that finds nothing proves nothing. What it would have found is told by programs with one check taken out (`Stm.without`): `closed-world-adversary` runs those too.
-/

namespace SolanaLift.Vault

/-- The statement with the refusals of number `n` taken out: a fault, planted. -/
def Stm.without (n : Nat) : Stm → Stm
  | .refuse m => if m = n then .skip else .refuse m
  | .seq a b => .seq (a.without n) (b.without n)
  | .unless t s => .unless t (s.without n)
  | .loop s t => .loop (s.without n) t
  | .ite t a b => .ite t (a.without n) (b.without n)
  | s => s

/-- The file of the program without that check. -/
def buildWithout (n : Nat) : Except String ByteArray := do
  let fs := statements.map (Stm.without n)
  if fs == statements then throw s!"no check has the number {n}"
  return (← buildOf fs).elf

end SolanaLift.Vault

namespace ClosedWorld.Ends.Hostile
open Svm hiding Account
open ClosedWorld.Vault SolanaLift.Vault SolanaLift.Vault.Life SolanaLift.Vault.Crossing SolanaLift.Vault.Settle
open SolanaLift.Vault.Stakers hiding said

set_option autoImplicit false

/-- What an entry, a payment or an exit may be of: a little, as much as an empty account has to have and one less, and a lot. -/
def amounts : List Nat := [1, 2, 890879, 890880, 10 ^ 9, 10 ^ 12]

/-- The move with another amount, where it has one. -/
def _root_.ClosedWorld.Ends.Move.of (n : Nat) : Move → Move
  | .sends a b _ => .sends a b n
  | .pays a b _ => .pays a b n
  | .exits a _ => .exits a n
  | m => m

def _root_.ClosedWorld.Ends.Move.isDue : Move → Bool | .due _ => true | _ => false
/-! ## Who else there is -/

/-- It pays the fees of what mallory sends. -/
def mule := key 105
/-- An honest staker. -/
def ann := key 106
def annPurse := key 107
def purse := key 108
def bounty := key 109

def tokenProgram : Pubkey := (Pubkey.ofBytes? (tokenKey.foldl (fun b w => b ++ u64 w.toNat) .empty)).getD default
def tokenOf (owner : Pubkey) (n : Nat) : Svm.Account := ⟨2039280, mint.bytes ++ owner.bytes ++ u64 n ++ zeros 36 ++ ⟨#[1]⟩ ++ zeros 56, tokenProgram, false⟩
def tokensIn (c : Chain) (k : Pubkey) : Nat := word64 (Chain.data c k ++ zeros 72) 64
def purseHad : Nat := 1000

/-- A program of mallory's, and the address of the second vault. -/
def foreign := checker
def vault2 := (pda program [text "SSQVAULT", mallory.bytes, zeros 32]).1
def entry2 (i : Nat) : Pubkey := (pda program [text "SSQDEPST", vault2.bytes, u64 i]).1
def batch2 (i : Nat) : Pubkey := (pda program [text "SSQBATCH", vault2.bytes, u64 i]).1
def fakes : List Pubkey := [key 62, key 63, key 64]

/-- `b` with these bytes at `o`. -/
def over (b : B) (o : Nat) (x : B) : B := if o + x.size ≤ b.size then b.extract 0 o ++ x ++ b.extract (o + x.size) b.size else b

/-- An exit of a batch of the second vault, whose committee put its root there. -/
def booty : Out := let x : Crossed := ⟨mallory.bytes, 5, kValue, zeros 32⟩; ⟨0, 0, x, [x]⟩

/-- Copies of the vault's records as mallory would like them, held by a program of hers; and records of the vault that is hers, which this program made. -/
def decoys (c : Chain) : Chain :=
  let vault := Chain.data c vault
  let first := Chain.data c (entryAt (field c vInbox))
  -- As much as the vault can be made to give, whose own entries that wait are of a few lamports.
  let wish (r : B) : B := over (over (over r dAmount (u64 5)) dBack mallory.bytes) dPayer mallory.bytes
  let batch := text "SSQBATCH" ++ zeros 32 ++ exitsRootOf booty.seq booty.among ++ mallory.bytes ++ mallory.bytes ++ u64 5 ++ zeros 32
  let mine := over (over vault vAuthority mallory.bytes) vCommittee (zeros 72 ++ keccak [text "SSQMEMB1", seat4.key] ++ Bytes.le 4 1 ++ Bytes.le 4 0 ++ Bytes.le 4 1)
  let entry := wish (if first.isEmpty then text "SSQDEPST" ++ zeros (depositLen - 8) else first)
  let theirs (d : B) : Svm.Account := ⟨10 ^ 9, d, foreign, false⟩
  let ours (d : B) : Svm.Account := ⟨10 ^ 9, d, program, false⟩
  [(key 62, theirs entry), (key 63, theirs batch), (key 64, theirs (vault.set! vFrozen 1)), (vault2, ours (mine.set! vFrozen 1)),
    (entry2 0, ours (over entry dIndex (u64 (field c vDeposits)))), (batch2 0, ours batch)].foldl (fun c (k, a) => c.put k a) c

/-! ## Stakes -/

def stakeOf (k : Pubkey) : Pubkey := (pda program [text "SSQSTAKE", vault.bytes, k.bytes]).1
def stakeAt (c : Chain) (k : Pubkey) : Option B := let d := Chain.data c (stakeOf k); if d.isEmpty then none else some d
def word32 (b : B) (o : Nat) : Nat := word64 (b.extract o (o + 4) ++ zeros 4) 0
def pagesOf (c : Chain) (k : Pubkey) : List Named :=
  let v := Chain.data c vault
  let place := match stakeAt c k with | some r => word32 r sPlace | none => if word32 v vVacant != 0 then word32 v vVacant - 1 else word32 v vPlaces
  (List.range 4).map fun l => rw (pda program [text "SSQTABLE", vault.bytes, ⟨#[l.toUInt8]⟩, Bytes.le 4 (place / 32 ^ (l + 1))]).1
/-- The records of those that a stake stood behind. -/
def stoodOf (c : Chain) (k : Pubkey) : List Named := match stakeAt c k with
  | none => []
  | some r => ((sTo :: (List.range 4).map fun i => sStood + stoodLen * i).filterMap fun o => Pubkey.ofBytes? (dg r o)).eraseDups.filter (fun x => x != k && x.bytes != zeros 32) |>.map fun x => ro (stakeOf x)
/-- Whom it stands behind. -/
def behind (c : Chain) (k : Pubkey) : Pubkey := (((stakeAt c k).bind fun r => Pubkey.ofBytes? (dg r sTo)).map stakeOf).getD (stakeOf k)

def bondCall (c : Chain) (who tokens to : Pubkey) (n : Nat) : Call :=
  ⟨"STAKER_BOND", [by_ who, rw vault, rw (stakeOf who), rw (behind c who), rw (stakeOf to), rw tokens, rw tokens, rw bonds, ro tokenProgram, ro system] ++ pagesOf c who ++ stoodOf c who,
    ⟨#[37]⟩ ++ u64 n ++ who.bytes ++ to.bytes⟩
def unbondCall (c : Chain) (who : Pubkey) (n : Nat) : Call := ⟨"STAKER_UNBOND", [by_ who, rw vault, rw (stakeOf who), rw (behind c who)] ++ pagesOf c who ++ stoodOf c who, ⟨#[38]⟩ ++ u64 n⟩
def releaseCall (c : Chain) (who tokens : Pubkey) : Call :=
  ⟨"STAKER_RELEASE", [rw who, rw vault, rw (stakeOf who), rw tokens, rw bonds, ro tokenProgram] ++ (pagesOf c who).take 1 ++ stoodOf c who, ⟨#[39]⟩⟩

/-- Two blocks for one slot. -/
def twoBlocks : List (Sign.Signer × B) := [1, 2].map fun i => (seat4, text "SSQBLOK1" ++ vault.bytes ++ u64 7 ++ u64 i ++ zeros 24)
def slashCall (c : Chain) (who : Pubkey) : Call :=
  ⟨"STAKER_SLASH", [rw vault, rw (stakeOf who), rw (behind c who), rw bonds, rw mint, rw bounty, ro tokenProgram, ro Pubkey.sysvarInstructions] ++ pagesOf c who, ⟨#[40, 0]⟩⟩

/-- What a stake has at risk. -/
def atRisk (c : Chain) (k : Pubkey) : Nat := ((stakeAt c k).map fun r => word64 r sBonded + word64 r sUnbonding).getD 0

/-! ## What mallory sends -/

/-- Something to send, in a chain with what it reads. Where it settles, the world as it is then; and what fields of the data are worth changing. -/
structure Plan where
  what : String
  c : Chain
  txs : List Sent_
  fields : List Nat := []
  settles : Option World := none
  /-- Whether a quorum signed. -/
  signed : Bool := true

/-- As mallory sends it: she pays where whoever sends it would. -/
def ofCall (c : Chain) (x : Call) (fields : List Nat := []) (before : List (Pubkey × List Named × B) := []) : Plan :=
  let accounts := x.accounts.map fun a => if a.signs && !theirs.contains a.key then { a with key := mallory } else a
  ⟨x.what, c, [⟨x.what, mule, before ++ [(program, accounts, x.data)]⟩], fields, none, true⟩

/-- Keys that sit in no committee. -/
def outsiders : List Sign.Signer := [3001, 3002, 3003, 3004].map Sign.signer

/-- An account that says what the runtime's account of a transaction's instructions would, had its first one checked these signatures. -/
def forgedWord (said : List (Sign.Signer × B)) : B :=
  let data := Sign.shown said
  Bytes.le 2 1 ++ Bytes.le 2 4 ++ Bytes.le 2 0 ++ Pubkey.ed25519Precompile.bytes ++ Bytes.le 2 data.size ++ data ++ Bytes.le 2 0

/-- What there is to send in a state, kind by kind, each with how often it is tried. What a frozen vault refuses is tried seldom. -/
def plans (t : Terms) (w : World) (n : Nat) : List (Nat × (Unit → List Plan)) :=
  let live (k : Nat) : Nat := if isFrozen_ w then 1 else k
  let dead (k : Nat) : Nat := if isFrozen_ w then k else 1
  let c := decoys (stocked w)
  let call (x : Call) (fields : List Nat := []) := ofCall c x fields
  let next := rw (entryAt (field c vDeposits))
  let sends (to back : Pubkey) : Plan := call ⟨"DEPOSIT", [by_ mallory, rw vault, next, ro system], ⟨#[33]⟩ ++ u64 n ++ to.bytes ++ zeros 18 ++ back.bytes⟩ [1]
  let message : B := ⟨#[1, 0, 1, 2]⟩ ++ mallory.bytes ++ system.bytes ++ blockhash ++ ⟨#[0]⟩
  let entries := fun () => [sends alice mallory, sends mallory mallory, sends mallory alice,
    call ⟨"POST", [by_ mallory, rw vault, next, ro system, by_ mallory], ⟨#[80]⟩ ++ u64 n ++ mallory.bytes ++ message⟩ [1],
    (let (seals, data) := sealed mallory mallory n (sealOf mallory (zeros 32) message) c; call ⟨"SEAL", seals, data⟩ [1]),
    call ⟨"TAKE of a burrow", [by_ burrow, ro burrow, by_ mallory, rw (shellOf burrow), rw vault, next, ro system], ⟨#[70]⟩⟩]
  -- What waits: by the holders' word, which anybody may bring, and without it.
  let first := field c vResolved
  let turns := fun () => (List.range (min 3 (field c vDeposits - first))).map fun k =>
    let kinds := (List.range (k + 1)).map fun i => word64 (Chain.data c (entryAt (first + i))) dKind
    call ⟨"RESOLVE", [rw vault, ro Pubkey.sysvarInstructions] ++ (List.range (k + 1)).map fun i => rw (entryAt (first + i)),
      ⟨#[85, 0, 0]⟩ ++ kinds.foldl (fun b x => b.push (if x = kSealed then 3 else 0)) ByteArray.empty⟩
  let told := fun () => match resolution t w with | some is => [⟨"RESOLVE, by the holders", c, [⟨"RESOLVE", mule, is⟩], [], none, true⟩] | none => []
  -- A settlement, with a quorum; and with mallory's signature alone, or that three times.
  let batches := fun () => match nextBatch t { w with c } with
    | .error _ => []
    | .ok (v, b) =>
      let of (what : String) (signed : List Sign.Signer) (fair : Bool) : Plan :=
        let (c, txs) := settlement t c b mallory signed
        ⟨what, c, txs, [hTotal, hInbox, hSeq, hEpoch], some v, fair⟩
      [of "a settlement" (t.seats.take t.quorum) true, of "a settlement" (t.seats.drop (t.seats.length - t.quorum)) true, of "a settlement that mallory signs" [seat4] false,
        of "a settlement that mallory signs three times" [seat4, seat4, seat4] false, of "a settlement that strangers sign" outsiders false] ++
      -- With a roster of hers; with what a quorum signed of another batch; and with the word of an account that is not the runtime's.
      (let (h, txs) := settlement { t with seats := outsiders } c b mallory outsiders
       let (h', txs') := settlement t c b mallory (t.seats.take t.quorum)
       let last (l : List Sent_) (f : List (Pubkey × List Named × B) → List (Pubkey × List Named × B)) : List Sent_ := l.dropLast ++ (l.getLast?.map fun x => { x with is := f x.is }).toList
       let old := (t.seats.take t.quorum).map (·, certOf (zeros 442))
       let shown := (txs'.getLast?.bind fun x => x.is.getLast?).map fun x => certOf (x.2.2.extract 1 443)
       let named := fun (a : Named) => if a.key == Pubkey.sysvarInstructions then ro (key 65) else a
       [⟨"a settlement by another roster", h, txs, [], some v, false⟩,
        ⟨"a settlement with signatures of another batch", h', last txs' fun is => (Pubkey.ed25519Precompile, [], Sign.shown old) :: is.drop 1, [], some v, false⟩,
        ⟨"a settlement on the word of an account of mallory's", h'.put (key 65) ⟨10 ^ 9, forgedWord ((t.seats.take t.quorum).map fun s => ({ s with secret := 1 }, shown.getD .empty)), foreign, false⟩,
          last txs' fun is => (is.drop 1).map fun (q, l, d) => (q, l.map named, d), [], some v, false⟩]) ++
      -- A quorum that lies: it signs a header that says something else than the proof does.
      (let (h, txs) := settlement t c b mallory (t.seats.take t.quorum)
       [(hPre, "state before"), (hPost, "state after"), (hInbox, "count of entries"), (hChain, "chain of entries"), (hExits, "exits"), (hTotal, "total"), (hTrail, "trail")].filterMap fun (o, says) =>
        txs.getLast?.bind fun x => x.is.getLast?.map fun (q, l, d) =>
          let d := d.set! o (d.get! o ^^^ 1)
          ⟨s!"a settlement whose quorum lies about the {says}", h, txs.dropLast ++ [{ x with is := [(Pubkey.ed25519Precompile, [], Sign.shown ((t.seats.take t.quorum).map (·, certOf (d.extract 1 443)))), (q, l, d)] }], [], some v, true⟩)
  -- A committee that is mallory alone, after the present one, by her own signatures.
  let v := Chain.data c vault
  let hands := fun () =>
    let committee : B := u64 1 ++ keccak [text "SSQHAND1", vault.bytes, v.extract vCommittee (vCommittee + 116)] ++ v.extract vLastBatch (vLastBatch + 32) ++ keccak [text "SSQMEMB1", seat4.key] ++
      Bytes.le 4 1 ++ Bytes.le 4 0 ++ Bytes.le 4 1
    [1, 3].map fun k => ofCall c ⟨"HAND_OFF", [rw vault, ro Pubkey.sysvarInstructions], ⟨#[36]⟩ ++ committee ++ ⟨#[0]⟩ ++ rosterOf t.seats⟩ []
      [(Pubkey.ed25519Precompile, [], Sign.shown (List.replicate k (seat4, text "SSQHAND1" ++ vault.bytes ++ committee)))]
  let opens := fun () => [call ⟨"OPEN", [by_ mallory, rw vault, ro bonds, ro system], openData t⟩ [181, 189, 197, 205],
    call ⟨"FREEZE", [rw vault], ⟨#[60]⟩⟩]
  let robs := fun () => [call ⟨"CLAIM on the other vault's batch", [rw vault, rw (batch2 0), rw mallory, rw mallory], ⟨#[35]⟩ ++ claimData booty⟩ [13],
    call ⟨"RECLAIM of the other vault's entry", [rw vault, rw (entry2 0), rw mallory, rw mallory], ⟨#[61]⟩⟩]
  let stakes := fun () => [call (bondCall c villain purse villain 300) [1], call (bondCall c villain purse ann 50) [1], call (unbondCall c villain (atRisk c villain)) [1], call (releaseCall c villain purse), call (unbondCall c ann (atRisk c ann)) [1], call (releaseCall c ann annPurse), call { bondCall c ann purse ann 0 with what := "STAKER_BOND of ann's stake" } [1],
    ofCall c (slashCall c villain) [] [(Pubkey.ed25519Precompile, [], Sign.shown twoBlocks)], ofCall c (slashCall c ann) [] [(Pubkey.ed25519Precompile, [], Sign.shown twoBlocks)]]
  -- Lamports are at the same place in the data of a claim, and in the opening of a plain escape.
  let due (l : World → List Call) : Unit → List Plan := fun () => (l w).map fun x => call x (if x.data.size = claimLen then [cAmount] else if x.data.size = 2 + openingLen then [2 + 96 + 72, 2 + 96 + 64] else [])
  let closes (x : Call) : Bool := x.data.get! 0 == 66
  [(live 5, entries), (2, turns), (2, told), (live 5, batches), (1, hands), (2, opens), (2, robs), (3, stakes), (5, due ofExits), (dead 5, due fun w => (ofEntries w).filter (!closes ·)),
    (1, due fun w => (ofEntries w).filter closes), (dead 5, due ofAccounts), (2, due ofNest)]

/-! ## Changes -/

/-- Words at which something wraps, or a bound lies. -/
def edges (was : Nat) : List Nat := [0, 1, 2 ^ 64 - 1, 2 ^ 63, 2 ^ 62, 2 ^ 62 - 1, 2 ^ 32, was + 1, was - 1, 2 * was, was + 10 ^ 9, 2 ^ 64 - was].map (· % 2 ^ 64)

/-- Whose account it might be. -/
def strangers (w : World) : List Pubkey :=
  let c := w.c
  let i := field c vInbox
  others ++ fakes ++ [vault2, entry2 0, batch2 0, burrow, shellOf burrow, villain, ann, annPurse, purse, bounty, bonds, mint, stakeOf villain, stakeOf ann, check, said, bytesAt_, Pubkey.sysvarInstructions, tokenProgram, program,
    entryAt i, entryAt (i + 1), entryAt (i - 1), entryAt (field c vDeposits - 1), batchAt (field c vSeq), batchAt (field c vSeq - 1)]

/-- Those among them that are mallory's: her addresses, what a program of hers has, and the records of her vault. -/
def hers : List Pubkey := fakes ++ [vault2, entry2 0, batch2 0, mallory, burrow, shellOf burrow, villain, stakeOf villain, purse]

/-- One thing about the last instruction of one of its transactions is another. -/
def twisted (w : World) (p : Plan) (g : StdGen) : Plan × StdGen :=
  let (x, g) := randNat g 0 (p.txs.length - 1)
  -- Of several transactions the last is where most is said.
  let (l, g) := randNat g 0 1
  let x := if l = 0 then p.txs.length - 1 else x
  match p.txs[x]? with
  | none => (p, g)
  | some tx => match tx.is.getLast? with
    | none => (p, g)
    | some (q, accounts, data) =>
      let put (note : String) (accounts : List Named) (data : B) : Plan :=
        { p with what := s!"{p.what}, {if p.txs.length > 1 then s!"in {tx.what} " else ""}{note}", txs := p.txs.set x { tx with is := tx.is.dropLast ++ [(q, accounts, data)] } }
      let (r, g) := randNat g 0 11
      let (i, g) := randNat g 0 (accounts.length - 1)
      let (j, g) := randNat g 0 (accounts.length - 1)
      let as_ (k : Pubkey) : List Named := match accounts[i]? with
        | some a => accounts.set i { a with key := k, signs := a.signs && theirs.contains k }
        | none => accounts
      if r < 4 then (put s!"with account {j} for {i} too" (as_ ((accounts[j]?.map (·.key)).getD mallory)) data, g)
      else if r < 7 then
        let l := strangers w
        let (k, g) := randNat g 0 (l.length - 1)
        (put s!"with number {k} of the others for account {i}" (as_ (l.getD k mallory)) data, g)
      else if r < 9 then
        let (f, g) := randNat g 0 (p.fields.length + 1)
        let (any, g) := randNat g 1 (data.size - 1)
        let o := p.fields.getD f any
        if o + 8 > data.size then (p, g) else
        let l := edges (word64 data o)
        let (k, g) := randNat g 0 (l.length - 1)
        (put s!"with {l.getD k 0} at {o}" accounts (over data o (u64 (l.getD k 0))), g)
      else if r = 9 then
        let (o, g) := randNat g 0 (data.size - 1)
        let (b, g) := randNat g 1 255
        (put s!"with byte {o} another" accounts (data.set! o (data.get! o ^^^ b.toUInt8)), g)
      else if r = 10 then
        let (k, g) := randNat g 0 40
        if k < 20 then (put s!"without the last {k} bytes" accounts (data.extract 0 (data.size - k)), g) else (put s!"with {k - 20} zeros more" accounts (data ++ zeros (k - 20)), g)
      else (put s!"without account {i}" (accounts.eraseIdx i) data, g)

/-! ## What must not happen -/

/-- Somebody else has less. An account that is away is the bridge's, and what it costs to keep is whose who paid for it. -/
def harmed (before after : Chain) : Option String :=
  let bridged (k : Pubkey) : Bool := ownerIs before k program || ownerIs after k program
  let purses := [("alice", alice), ("nest", nest), ("the settler", carrier), ("a stranger", stranger), ("the vault's authority", authority), ("ann", ann)]
  (purses.findSome? fun (n, k) => if after.lamports k < before.lamports k && !bridged k then some s!"{n} has {before.lamports k - after.lamports k} lamports less" else none) <|>
  (if tokensIn after annPurse + atRisk after ann < tokensIn before annPurse + atRisk before ann then some "ann has fewer tokens, in hand and at stake" else none) <|>
  -- Ann signs nothing here: her stake stays in the table, and where it goes back to, its key and whom it stands behind are as she said.
  (match stakeAt before ann, stakeAt after ann with
    | some r, some r' => if r.extract Stakers.sKey sUnbonding != r'.extract Stakers.sKey sUnbonding then some "ann's stake was changed without her" else none
    | _, _ => none) <|>
  -- A stake on its way out is at risk until its slot.
  ([ann, villain].findSome? fun k => (stakeAt before k).bind fun r =>
    let left := ((stakeAt after k).map (word64 · sUnbonding)).getD 0
    if left < word64 r sUnbonding && word64 r sRelease ≥ before.slot && (((stakeAt after k).map (·.get! sConvicted)).getD 0 == 0) then some "a stake was released before its time" else none)

/-- The record of an entry or a batch is gone, and who paid for it does not have what was in it. -/
def unpaidRent (w : World) (after : Chain) : Option String :=
  let gone := ((List.range (field w.c vDeposits)).map fun i => (entryAt i, dPayer)) ++ (List.range (field w.c vSeq)).map fun i => (batchAt i, bPayer)
  let gone := gone.filterMap fun (k, o) => if after.lamports k = 0 && w.c.lamports k != 0 then (Pubkey.ofBytes? (dg (Chain.data w.c k) o)).map (·, w.c.lamports k) else none
  gone.findSome? fun (who, n) => if theirs.contains who || after.lamports who ≥ w.c.lamports who + n then none else some s!"a record went, and who paid for it is {w.c.lamports who + n - after.lamports who} lamports short" 

/-- The vault does not have what it says that it owes. -/
def short (rent : Nat) (c : Chain) : Option String :=
  let f := field c
  let (deposited, taken, exited, claimed, reclaimed, escaped) := (f vDeposited, f vTaken, f vExited, f vClaimed, f vReclaimed, f vEscaped)
  if claimed > exited || exited + escaped > taken || taken + reclaimed > deposited then some s!"the counts: {deposited} came, {taken} were taken, {exited} exited, {claimed} claimed, {reclaimed} reclaimed, {escaped} escaped"
  else if c.lamports vault + claimed + reclaimed + escaped < rent + deposited then some s!"the vault is {rent + deposited - claimed - reclaimed - escaped - c.lamports vault} lamports short"
  else if tokensIn c bonds < atRisk c ann + atRisk c villain then some "the stakes are more than there are tokens"
  else none

/-- What only a settlement changes, or a hand-over: the vault's terms, its committee, the state, and what batches took and paid. The table of stakes is another matter. -/
def fixedPart (c : Chain) : List B :=
  let v := Chain.data c vault
  [v.extract 0 vTable, v.extract (vTable + 32) vDeposits, v.extract vInbox vClaimed, v.extract (vClaimed + 8) vStaked, v.extract vWindSlots vFrozen, v.extract vExecution vResolved, v.extract vKeys (vEntries + 1), v.extract vTip (vTip + 42), v.extract vGap vNext]

structure Life where
  w : World
  /-- Whether mallory did something that people who follow the rules do not. -/
  hostile : Bool := false

/-- The vault pays everybody out from here. Mallory may have given something away, to the vault too. -/
def endsWell (L : Life) (had : Nat) : Option String :=
  let w := L.w
  let c := { stocked w with slot := w.c.slot + 100000 }
  let c := if (Chain.data c vault).get! vFrozen = 1 then c else (freeze_ c).toOption.getD c
  if (Chain.data c vault).get! vFrozen != 1 then some "it cannot be frozen" else
  let (c, said) := drain w 6 (dues w) c []
  let a := (hasAlice c : Int) - start_ - nestHad
  let m : Nat := ((theirs ++ [mule, husk]).map c.lamports).foldl (· + ·) 0
  -- What mallory pays for records and fees is hers to lose.
  if c.lamports vault ≥ w.rent && a ≥ w.gift && (m : Int) ≤ had - w.gift && !ownerIs c nest program then none
  else some s!"the vault keeps {(c.lamports vault : Int) - w.rent}; alice has {a} more and is due {w.gift}, mallory {(m : Int) - had} and is due {-w.gift}; refused: {said.filter fun x => !"custom 551".isPrefixOf ((x.splitOn "InstrError.").getD 1 "")}"

/-- The honest staker leaves with the whole stake. -/
def stakesOut (c : Chain) : Option String := Id.run do
  let some r := stakeAt c ann | return none
  let n := word64 r sBonded
  let epochs := 3 * epochSlots + 20
  let sent (c : Chain) (x : Call) : Except String Chain := labelled x.what (c.send mule [(program, x.accounts, x.data)])
  let c := { c with slot := c.slot + epochs }
  let c := if n = 0 then .ok c else sent c (unbondCall c ann n)
  match c with
  | .error e => return some s!"ann cannot leave: {e}"
  | .ok c =>
    let c := { c with slot := c.slot + epochs }
    match sent c (releaseCall c ann annPurse) with
    | .error e => return some s!"ann's stake is not released: {e}"
    | .ok c => return if tokensIn c annPurse = purseHad then none else some s!"ann has {tokensIn c annPurse} tokens of {purseHad}"

/-! ## A life goes on -/

/-- The entries that there are more now, as their records say. -/
def arrived (w : World) (c : Chain) : List Entry :=
  (List.range (field c vDeposits - field w.c vDeposits)).map fun k =>
    let i := field w.c vDeposits + k
    let r := Chain.data c (entryAt i)
    let e := entryOf c i
    let who (o : Nat) := (Pubkey.ofBytes? (dg r o)).getD default
    ⟨e, who dBack, who dPayer, if e.kind = kAccount then some (dgOf r depositLen) else none, none⟩

/-- What mallory put beside the vault for one transaction. The lamports in it are hers, and came from nowhere. -/
def props : List Pubkey := fakes ++ [key 65, vault2, entry2 0, batch2 0, said, check, claimsAt, bytesAt_]
/-- What the chain looks like without that: what came out of it is nobody's again. -/
def swept (before after : Chain) : Chain :=
  let sum (c : Chain) := (props.map c.lamports).foldl (· + ·) 0
  let c := { after with accounts := after.accounts.filter fun (k, _) => !props.contains k }
  match c.get mallory with
  | some a => c.put mallory { a with lamports := a.lamports - (sum before - sum after) }
  | none => c

/-- What mallory sent went through and left `c`: the life goes on, or something is wrong. -/
def taken (t : Terms) (L : Life) (p : Plan) (c : Chain) : Except String Life := do
  let w := L.w
  let c' := swept p.c c
  if let some e := harmed p.c c <|> unpaidRent w c' <|> short w.rent c' then throw e
  let late : Bool := w.c.slot > field w.c vSettled + field w.c vLease + field w.c vWindSlots
  let frozen (c : Chain) := (Chain.data c vault).get! vFrozen
  if frozen c' = 0 && (field c' vReclaimed != 0 || field c' vEscaped != 0) then throw "a vault that lives paid what only a frozen one pays"
  if frozen c' != frozen w.c && !late then throw "the vault is frozen before its time"
  if fixedPart c' == fixedPart w.c then
    let entries := w.entries ++ arrived w c'
    let v ← unsealed { w with c := c', entries }
    return ⟨v, true⟩
  let some v := p.settles | throw "the ledger's state, its counts or the vault's terms changed, and nothing settled"
  if !p.signed then throw "a batch settled that no quorum signed"
  -- The same batch, as it settles when nothing is changed.
  let some b := (nextBatch t w).toOption | throw "a batch settled where there was none"
  let (h, txs) := settlement t p.c b.2 mallory (t.seats.take t.quorum)
  let h ← labelled "the same batch as it is" (txs.foldlM Sent_.go h)
  if Chain.data h vault != Chain.data c' vault || Chain.data h (batchAt (field w.c vSeq)) != Chain.data c' (batchAt (field w.c vSeq)) then throw "a batch settled as another than it is"
  return ⟨{ v with c := { c' with slot := c'.slot + t.pace } }, true⟩

/-! ## The walk -/

/-- How a life ended. -/
structure Lived where
  /-- Moves that went through; what mallory sent, and how much of that the program took. -/
  steps : Nat := 0
  sent : Nat := 0
  took : Nat := 0
  broken : Option (String × List String) := none
  /-- What of mallory's was taken. -/
  names : List String := []

def begin_ (elf token : B) (t : Terms) : Except String World := do
  let w ← start elf t
  let c := w.c
  let c := c.put mallory (wallet start_) |>.put burrow (wallet nestHad) |>.put mule (wallet start_) |>.put villain (wallet start_) |>.put ann (wallet start_)
  let c := c.put annPurse (tokenOf ann purseHad) |>.put purse (tokenOf villain purseHad) |>.put bounty (tokenOf mallory 0)
  let c := c.put mint ⟨1461600, Bytes.le 4 0 ++ zeros 32 ++ u64 (2 * purseHad) ++ ⟨#[0, 1]⟩ ++ zeros 36, tokenProgram, false⟩
  let c := (c.put tokenProgram ⟨10 ^ 9, token, Pubkey.bpfLoader, true⟩).known
  let x := bondCall c ann annPurse ann 500
  return { w with c := ← labelled "ann's stake" (c.send mule [(program, x.accounts, x.data)]) }

/-- A thing of a kind, the kinds as often as they say. -/
def drawn (l : List (Nat × (Unit → List Plan))) (g : StdGen) : Option Plan × StdGen :=
  let (i, g) := randNat g 0 ((l.map (·.1)).foldl (· + ·) 0 - 1)
  let kind := (l.foldl (fun (i, f) (n, x) => match f with
    | some _ => (i, f)
    | none => if i < n then (i, some x) else (i - n, none)) (i, none)).2
  let ps := match kind with | some f => f () | none => []
  let (j, g) := randNat g 0 (ps.length - 1)
  (ps[j]?, g)

/-- A life of `n` tries more. `had` is what mallory's addresses had at first. At `end_` tries left the lease goes by, and the vault is frozen; what mallory did last she may do again. -/
def live (t : Terms) (had end_ : Nat) (last : Option Plan) : Nat → Life → List String → Lived → StdGen → Lived
  | 0, L, path, r, _ => match endsWell L had <|> stakesOut L.w.c with
    | some e => { r with broken := some (e, path.reverse) }
    | none => r
  | n + 1, L, path, r, g =>
    let (who, g) := randNat g 0 9
    let (a, g) := randNat g 0 (amounts.length - 1)
    if !isFrozen_ L.w && (who < 5 || n = end_) then
      -- Somebody who follows the rules.
      let from_ := (moves false L.w).filter (fun m => !m.isDue && !(m matches .freeze)) ++ [.round, .round, .round]
      let (i, g) := randNat g 0 (from_.length - 1)
      let m := if n = end_ then .freeze else (from_.getD i .round).of (amounts.getD a 1)
      match step t L.w m with
      | none => live t had end_ last n L path r g
      | some w =>
        let path := tell L.w m :: path
        let r := { r with steps := r.steps + 1 }
        match w.refused with
        | some e => { r with broken := some (e, path.reverse) }
        | none => live t had end_ last n { L with w } path r g
    else
      let (again, g) := randNat g 0 3
      let (p, g) := match last with
        | some p => if again = 0 then (some { p with c := decoys (stocked L.w) }, g) else drawn (plans t L.w (amounts.getD a 1)) g
        | none => drawn (plans t L.w (amounts.getD a 1)) g
      match p with
      | none => live t had end_ last n L path r g
      | some p =>
        let (k, g) := randNat g 0 4
        let (p, g) := if k < 2 then (p, g) else twisted L.w p g
        let (p, g) := if k = 4 then twisted L.w p g else (p, g)
        let r := { r with sent := r.sent + 1 }
        match p.txs.foldlM Sent_.go p.c with
        | .error _ => live t had end_ last n L path r g
        | .ok c =>
          let path := s!"mallory: {p.what}" :: path
          let r := { r with steps := r.steps + 1, took := r.took + 1, names := p.what :: r.names }
          match taken t L p c with
          | .error e => { r with broken := some (e, path.reverse) }
          -- Emptying the vault costs as much as all the rest, and what is wrong in it stays wrong: it is asked after every third, and at the end.
          | .ok L => match if r.took % 3 = 0 then endsWell L had else none with
            | some e => { r with broken := some (e, path.reverse) }
            | none => live t had end_ (if p.settles.isSome then none else some p) n L path r g

/-! ## Every change, from a few states -/

/-- With the account `i` the one at `k`: nobody signs for it but mallory. -/
def instead (accounts : List Named) (i : Nat) (k : Pubkey) : List Named := match accounts[i]? with
  | some a => accounts.set i { a with key := k, signs := a.signs && theirs.contains k }
  | none => accounts

/-- One thing that mallory could send, and all of its changes: two of its accounts are one, an account is one of the others, a word is at an edge, the data are a byte shorter or longer or an account is not there. Of
several transactions those before the last have gone through, and it is the last that is changed. -/
def allOf (w : World) (whose : List Pubkey) (p : Plan) : List Plan := match p.txs.getLast? with
  | none => []
  | some tx => match p.txs.dropLast.foldlM Sent_.go p.c, tx.is.getLast? with
    | .ok c, some (q, accounts, data) =>
      let p := { p with c, txs := [tx] }
      let put (note : String) (accounts : List Named) (data : B) : Plan := { p with what := s!"{p.what}, {note}", txs := [{ tx with is := tx.is.dropLast ++ [(q, accounts, data)] }] }
      let at_ := List.range accounts.length
      let twice := at_.flatMap fun i => at_.filterMap fun j => match accounts[i]?, accounts[j]? with
        | some a, some b => if a.key == b.key then none else some (put s!"with account {j} for {i} too" (instead accounts i b.key) data)
        | _, _ => none
      let others := at_.flatMap fun i => whose.zipIdx.filterMap fun (k, n) => if accounts.any (·.key == k) then none else some (put s!"with number {n} of the others for account {i}" (instead accounts i k) data)
      let words := p.fields.flatMap fun o => if o + 8 > data.size then [] else (edges (word64 data o)).map fun x => put s!"with {x} at {o}" accounts (over data o (u64 x))
      p :: twice ++ others ++ words ++ [put "without the last byte" accounts (data.extract 0 (data.size - 1)), put "with a zero more" accounts (data.push 0)] ++ at_.map fun i => put s!"without account {i}" (accounts.eraseIdx i) data
    | _, _ => []

/-- What is wrong when it is sent, if it is taken; and when it is then sent once more. -/
def wrongs (t : Terms) (had : Nat) (w : World) (p : Plan) : Option String := do
  let sent (L : Life) (p : Plan) : Option (Except String Life) := match p.txs.foldlM Sent_.go p.c with
    | .error _ => none
    | .ok c => some (taken t L p c >>= fun L => match endsWell L had with | some e => .error e | none => .ok L)
  match ← sent ⟨w, false⟩ p with
  | .error e => some e
  | .ok L => match ← sent L { p with c := decoys (stocked L.w), settles := none } with
    | .error e => some s!"when it is sent twice: {e}"
    | .ok _ => none

/-- Pay Alice from the frozen state and repeat the same call against the receipt it made.
As in `lean_vault/life.rs`, the repeat must stop at `leavePlace`. With a receipt per
address, `createF` also refuses to create it again. That is a different refusal,
even though Alice still gets only one payment. -/
def paidOnce (w : World) : Except String (Option String) := do
  let due := lamportsAt w.last.1 alice
  let some x := (ofAccounts w).find? (fun x => x.accounts[3]?.any (·.key == alice))
    | throw "no settled balance for Alice to escape"
  let c ← x.go w.c
  unless due > 0 && c.lamports alice == w.c.lamports alice + due &&
      c.lamports vault + due == w.c.lamports vault && field c vEscaped == field w.c vEscaped + due &&
      ownerIs c (placesOf alice) program && Chain.data c (placesOf alice) == text "SSQESCAP" do
    throw s!"{x.what}: expected a payment of {due} and its receipt"
  let tx := ClosedWorld.message carrier [(program, x.accounts, x.data)]
  match Exec.executeTxn c.cache c.bank tx with
  | .ok (.executed _ (some (.instructionError 0 (.custom code)))) =>
    if code == (refusal 352).toUInt32 then return none
    if code == (refusal 22).toUInt32 then
      return some s!"{x.what}: paid {due} once, repeat refused by createF (22) instead of leavePlace (352)"
    throw s!"{x.what}: unexpected custom error {code} on repeat"
  | .ok (.executed _ none) => return some s!"{x.what}: the repeat was accepted"
  | .ok o => throw s!"{x.what}: unexpected repeat result {repr o.error}"
  | .error _ => throw s!"{x.what}: a gap of the semantics on repeat"

/-- What of mallory's addresses there is at first. -/
def hadBy (w : World) : Nat := ((theirs ++ [mule, husk]).map w.c.lamports).foldl (· + ·) 0

/-- Some states of a life: entries wait; mallory has a stake, and a batch has exits; the vault is frozen, with a batch's exits and an entry still to be paid; one exit of the batch
is left, and two stakes are on their way out; and these have waited. With each state what is sent in it, by how it begins: in the last two what they are for. -/
def states (t : Terms) (w : World) : Except String (List (String × List String × World)) := do
  let go (w : World) (l : List Move) : Except String World := l.foldlM (fun w m => match step t w m with
    | some v => match v.refused with | some e => .error e | none => .ok v
    | none => .error s!"{tell w m}: it does not go through") w
  let one ← go w [.sends 0 0 (10 ^ 9), .sends 1 1 (10 ^ 9), .seals]
  let x := bondCall one.c villain purse villain 300
  let c ← labelled x.what (one.c.send mule [(program, x.accounts, x.data)])
  let two ← go { one with c } [.round, .exits 0 5, .exits 1 6, .down, .round, .sends 0 0 7]
  let three ← go two [.freeze]
  let sent (c : Chain) (x : Call) : Except String Chain := labelled x.what (c.send mule [(program, x.accounts, x.data)])
  let c ← (((ofExits two).filter (·.what.startsWith "CLAIM")).dropLast).foldlM sent two.c
  let c ← sent c (unbondCall c ann 500)
  let c ← sent c (unbondCall c villain 300)
  let four := { two with c }
  let five := { four with c := { c with slot := c.slot + 3 * epochSlots + 20 } }
  let few := ["CLAIM", "LAND", "STAKER"]
  return [("entries wait", [""], one), ("a batch has exits", [""], two), ("the vault is frozen", [""], three), ("one exit is left, and stakes leave", few, four), ("stakes have waited", ["STAKER"], five)]

/-- The life with that number. -/
def lifeOf (t : Terms) (w : World) (tries seed : Nat) : Lived :=
  live t (hadBy w) (tries / 3) none tries ⟨w, false⟩ [] {} (mkStdGen (mixHash seed.toUInt64 0x9E3779B97F4A7C15).toNat)

end ClosedWorld.Ends.Hostile
