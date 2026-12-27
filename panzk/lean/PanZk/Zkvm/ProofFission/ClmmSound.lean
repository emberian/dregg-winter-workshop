-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmStep
import PanZk.Zkvm.ProofFission.ClmmRegions
import PanZk.Zkvm.ProofFission.ClmmEntry
import PanZk.Zkvm.ProofFission.Sound

/-!
# What a proof of a batch of orders on a concentrated pool says

* `clmmFissionBook_sound`: an accepted run is a `Batch`: a pool under the root before, orders that take it to a pool under the root
  after, and outputs that are the orders' number, what the pool's account gained, and the digest of the orders with what each was paid.
* `clmm_batch_fills`: a receiver that knows the pool and has the orders, each with what its owner's leg was paid, learns that the pool
  after is the one the orders leave one after another, and that each was paid what the pool pays it.
* `clmm_orders_settle_as_transactions`: the kernel's one transaction with that leg leaves what a transaction an order would.

The last two hold unless the blocks that were hashed are `Broken`. `Example` has the negative cases.
-/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.SolanaSquared (Backend L2State Leg Key Config Asset native solvent applyAll put)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## An accepted run -/

theorem clmmFissionBook_anchors_ok : checkBookAnchors clmmFissionBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

theorem clmmFissionBook_regions {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    ∀ src ∈ clmmFissionBook.srcs, RegionSatisfiesContract clmmFissionBook sponge (clmmContracts H Q) src := by
  intro src m
  simp only [clmmFissionBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact clmm_entry_region hs
  · exact clmm_tick_region hs
  · exact clmm_fission_step_sound hs
  · exact clmm_end_region hs

/-- What a statement of the book says: the terms `t`, the pool's commitment before and after, and the outputs. -/
def Accepted (H : Comp) (Q : Asked) (pre t post : Dg) (outs : List Word) : Prop :=
  ∃ (p sp : Dg) (ts : List Dg) (ks : List Slip) (q sq : Dg), CommitIn H Q p sp (chain H ts) ∧ ChainIn H Q Dg.zero ts ∧
    commit H p sp (chain H ts) = pre ∧ (clmmOf p sp ts).Ok ∧ (termsOf t).Ok ∧ ks ≠ [] ∧
    (∀ ht : (termsOf t).Ok, (clmm (termsOf t) ht).Took orderOf paidOf (clmmOf p sp ts) ks (clmmOf q sq ts)) ∧ ChainIn H Q Dg.zero (flat ks) ∧
    CommitIn H Q q sq (chain H ts) ∧ commit H q sq (chain H ts) = post ∧
    outs = w64 ks.length :: (q.a + q.c - (p.a + p.c)) :: (q.b + q.d - (p.b + p.d)) :: (chain H (flat ks)).words

/-- **What an accepted proof of the book says.** Lanes satisfying their circuits, the state entry satisfied on region `0` with status
`0`, and the link facts (as in `solanaSquaredStepBook_sound`). -/
theorem clmmFissionBook_sound {sponge : SpongeRel} (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ clmmFissionBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit clmmAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord clmmAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts clmmAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    Accepted H Q (dgAt (entryPreRoots.map we) 0) (dgAt ((stateEntryArgs clmmAbi obl).map we) 0) (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts clmmAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract clmmFissionBook clmmAbi 0 obl clmmFissionBook_anchors_ok sponge
    (clmmContracts H Q) (clmmFissionBook_regions hs) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  obtain ⟨p, sp, ts, ks, q, sq, hp, hts, e, okp, okt, ne, took, hin, hq, root, outs⟩ := hC
  refine ⟨p, sp, ts, ks, q, sq, hp, hts, e, okp, okt, ne, took, hin, hq, ?_, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact root.symm
  · rw [← outs]
    simp only [stateEntryOuts, clmmAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-! ## What its receiver learns -/

/-- A number as its two words. -/
def lowW (n : Nat) : Word := w64 (n % 18446744073709551616)
def highW (n : Nat) : Word := w64 (n / 18446744073709551616)

def dgOfSpot (s : Spot) : Dg := ⟨lowW s.price, highW s.price, w64 s.liq, w64 s.tick⟩
def dgOfTick (t : Tick) : Dg := ⟨lowW t.price, highW t.price, BitVec.ofInt 64 t.net, 0#64⟩

/-- A pool's commitment, as the kernel's account has it. -/
def commitOf (H : Comp) (p : ClmmPool) : SolanaSquared.Digest :=
  wide (commit H (dgOf p.reserves) (dgOfSpot p.spot) (chain H (p.ticks.map dgOfTick)))

/-- The blocks of a pool's own commitment were hashed. -/
def PoolIn (H : Comp) (Q : Asked) (p : ClmmPool) : Prop :=
  CommitIn H Q (dgOf p.reserves) (dgOfSpot p.spot) (chain H (p.ticks.map dgOfTick)) ∧ ChainIn H Q Dg.zero (p.ticks.map dgOfTick)

/-- Every `(left, right)` block pair hashed in `chainFrom H acc ks`. -/
def chainPairs (H : Comp) : Dg → List Dg → List (Dg × Dg)
  | _, [] => []
  | acc, k :: ks => (acc, k) :: chainPairs H (H acc k) ks

theorem chainIn_of_pairs {H : Comp} {Q : Asked} :
    ∀ {acc : Dg} {ks : List Dg}, (∀ a b, (a, b) ∈ chainPairs H acc ks → Q a b) → ChainIn H Q acc ks
  | _, [], _ => trivial
  | acc, k :: ks, h =>
    ⟨h acc k List.mem_cons_self, chainIn_of_pairs fun a b m => h a b (List.mem_cons_of_mem _ m)⟩

/-- Every `(left, right)` block pair hashed to form `commitOf H p`. -/
def poolHashInputs (H : Comp) (p : ClmmPool) : List (Dg × Dg) :=
  let ts := p.ticks.map dgOfTick
  let r := dgOf p.reserves
  let s := dgOfSpot p.spot
  let rt := chain H ts
  (r, s) :: (H r s, rt) :: (H (H r s) rt, clmmPoolTag) :: chainPairs H Dg.zero ts

theorem poolIn_of_asked {H : Comp} {Q : Asked} {p : ClmmPool}
    (h : ∀ a b, (a, b) ∈ poolHashInputs H p → Q a b) :
    PoolIn H Q p :=
  ⟨⟨h _ _ List.mem_cons_self,
    h _ _ (List.mem_cons_of_mem _ List.mem_cons_self),
    h _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩,
   chainIn_of_pairs fun a b m =>
     h a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))⟩

/-- What of a pool its words have room for: fewer than `lim` ticks, and signed words of liquidity at them. -/
structure Fits (p : ClmmPool) : Prop where
  ticks : p.ticks.length < lim
  nets : ∀ t ∈ p.ticks, -9223372036854775808 ≤ t.net ∧ t.net < 9223372036854775808

theorem two_words {n : Nat} (h : n < 340282366920938463463374607431768211456) : two (lowW n) (highW n) = n := by
  unfold two lowW highW
  rw [w64_toNat (by omega), w64_toNat (by omega)]; omega

theorem w64_self (x : Word) : w64 x.toNat = x := by simp [w64]

theorem words_two (a b : Word) : lowW (two a b) = a ∧ highW (two a b) = b := by
  have := a.isLt; have := b.isLt
  have e₁ : two a b % 18446744073709551616 = a.toNat := by unfold two; omega
  have e₂ : two a b / 18446744073709551616 = b.toNat := by unfold two; omega
  exact ⟨by unfold lowW; rw [e₁, w64_self], by unfold highW; rw [e₂, w64_self]⟩

theorem Rise.all : ∀ {ts : List Tick} {lo : Nat}, Rise lo ts → ∀ t ∈ ts, t.price < high
  | [], _, _, _, m => absurd m List.not_mem_nil
  | t :: ts, _, h, x, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact h.2.1
    · exact Rise.all h.2.2 x m

theorem tickOf_dgOf {t : Tick} (h : t.price < high) (b : -9223372036854775808 ≤ t.net ∧ t.net < 9223372036854775808) : tickOf (dgOfTick t) = t := by
  unfold high at h
  show (⟨two (lowW t.price) (highW t.price), (BitVec.ofInt 64 t.net).toInt⟩ : Tick) = t
  rw [two_words (by omega), BitVec.toInt_ofInt, Int.bmod_def]
  congr 1
  omega

theorem spotOf_dgOf {ts : List Tick} {s : Spot} (r : Rise 0 ts) (h : Placed ts s) (l : ts.length < lim) : spotOf (dgOfSpot s) = s := by
  have ph : s.price < high := Nat.lt_of_le_of_lt h.hi (Rise.get r h.tick).2
  have := h.tick
  have := h.liq.2
  unfold high at ph
  unfold lim at *
  show (⟨two (lowW s.price) (highW s.price), (w64 s.liq).toNat, (w64 s.tick).toNat⟩ : Spot) = s
  rw [two_words (by omega), w64_toNat (by omega), w64_toNat (by omega)]

theorem dgOf_spotOf (x : Dg) : dgOfSpot (spotOf x) = x := by
  simp only [dgOfSpot, spotOf, words_two, w64_self]

theorem ticksOf_dgOf {p : ClmmPool} (h : p.Ok) (f : Fits p) : ticksOf (p.ticks.map dgOfTick) = p.ticks := by
  unfold ticksOf
  rw [List.map_map]
  exact (List.map_congr_left fun t m => tickOf_dgOf (Rise.all h.rise t m) (f.nets t m)).trans (List.map_id _)

theorem words_eq {x y : Dg} (h : x.words = y.words) : x = y := by
  simp only [Dg.words, List.cons.injEq, and_true] at h
  exact Dg.ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- **The orders a receiver has are the ones that were proved.** It knows the pool `p` its account is committed to; `ks` are the orders
of the legs it saw, each with what the leg was paid, and their number and digest are the outputs'. Then the account's commitment after
is of the pool the orders leave one after another, each was paid what the pool pays it, and the leg moves the difference. -/
theorem clmm_batch_fills (nb : ¬ Broken H Q) {t post : Dg} {n d0 d1 : Word} {p : ClmmPool} (okp : p.Ok) (fit : Fits p) (asked : PoolIn H Q p)
    {ks : List Slip} (canon : ∀ k ∈ ks, k.Canon) (hin : ChainIn H Q Dg.zero (flat ks))
    (h : Accepted H Q (commit H (dgOf p.reserves) (dgOfSpot p.spot) (chain H (p.ticks.map dgOfTick))) t post
      (n :: d0 :: d1 :: (chain H (flat ks)).words)) :
    ∃ (q : ClmmPool) (ht : (termsOf t).Ok), q.Ok ∧ q.ticks = p.ticks ∧ wide post = commitOf H q ∧ n = w64 ks.length ∧
      (clmm (termsOf t) ht).runs p (ks.map orderOf) = (q, ks.map fun k => (orderOf k, paidOf k)) ∧
      ∀ asset, legMoves asset d0 d1 = movesTo asset p.reserves q.reserves := by
  obtain ⟨x, sx, ts, ks', y, sy, hx, hts, e, okx, okt, _, took, hin', _, hy, outs⟩ := h
  obtain ⟨⟨a₁, a₂, a₃⟩, a₄⟩ := asked
  obtain ⟨b₁, b₂, b₃⟩ := hx
  obtain ⟨e₃, _⟩ := block_inj nb b₃ a₃ e
  obtain ⟨e₂, r⟩ := block_inj nb b₂ a₂ e₃
  obtain ⟨rfl, rfl⟩ := block_inj nb b₁ a₁ e₂
  obtain rfl := chain_eq nb hts a₄ r
  simp only [List.cons.injEq] at outs
  obtain ⟨hn, h₀, h₁, hd⟩ := outs
  have took := took okt
  obtain rfl : ks = ks' := flat_inj canon took.canon (chain_eq nb hin hin' (words_eq hd))
  have me : clmmOf (dgOf p.reserves) (dgOfSpot p.spot) (p.ticks.map dgOfTick) = p := by
    unfold clmmOf
    rw [poolOf_dgOf okp.reserves, spotOf_dgOf okp.rise okp.placed fit.ticks, ticksOf_dgOf okp fit]
  rw [me] at took
  have f := took.runs
  have okq : (clmmOf y sy (p.ticks.map dgOfTick)).Ok := by
    have := (clmm (termsOf t) okt).runs_ok (ks.map orderOf) okp
    rwa [f] at this
  have qt : (clmmOf y sy (p.ticks.map dgOfTick)).ticks = p.ticks := ticksOf_dgOf okp fit
  refine ⟨_, okt, okq, qt, ?_, hn, f, fun asset => ?_⟩
  · unfold commitOf
    rw [qt, ← hy]
    show _ = wide (commit H (dgOf (poolOf y)) (dgOfSpot (spotOf sy)) _)
    rw [dgOf_poolOf, dgOf_spotOf]
  · have w := poolOf_dgOf okp.reserves
    have okx : (poolOf (dgOf p.reserves)).Ok := by rw [w]; exact okp.reserves
    have okq := okq.reserves
    have s₀ := gained_word okq.sol okx.sol
    have s₁ := gained_word okq.token okx.token
    have p₀ : (((dgOf p.reserves).a.toNat + (dgOf p.reserves).c.toNat : Nat) : Int) = p.reserves.sol.held := congrArg (fun z : Pool => (z.sol.held : Int)) w
    have p₁ : (((dgOf p.reserves).b.toNat + (dgOf p.reserves).d.toNat : Nat) : Int) = p.reserves.token.held :=
      congrArg (fun z : Pool => (z.token.held : Int)) w
    rw [h₀, h₁]
    rw [s₀, s₁, p₀, p₁]
    rfl

theorem clmm_batch_fills_of_asked (nb : ¬ Broken H Q) {t post : Dg} {n d0 d1 : Word} {p : ClmmPool}
    (okp : p.Ok) (fit : Fits p) (hpool : ∀ a b, (a, b) ∈ poolHashInputs H p → Q a b)
    {ks : List Slip} (canon : ∀ k ∈ ks, k.Canon)
    (hks : ∀ a b, (a, b) ∈ chainPairs H Dg.zero (flat ks) → Q a b)
    (h : Accepted H Q (commit H (dgOf p.reserves) (dgOfSpot p.spot) (chain H (p.ticks.map dgOfTick))) t post
      (n :: d0 :: d1 :: (chain H (flat ks)).words)) :
    ∃ (q : ClmmPool) (ht : (termsOf t).Ok), q.Ok ∧ q.ticks = p.ticks ∧ wide post = commitOf H q ∧ n = w64 ks.length ∧
      (clmm (termsOf t) ht).runs p (ks.map orderOf) = (q, ks.map fun k => (orderOf k, paidOf k)) ∧
      ∀ asset, legMoves asset d0 d1 = movesTo asset p.reserves q.reserves :=
  clmm_batch_fills nb okp fit (poolIn_of_asked hpool) canon (chainIn_of_pairs hks) h

/-- **A batch settles as its orders' transactions do**, however many ticks they cross: the kernel opens the ledger at the pool once.
The kernel took one transaction with the pool's leg and the owners', and is at `u`. Transactions with one order each, `sides` being the
owners' parts of them, that the kernel's other conditions allow (`Contends`) are accepted one after another, and leave the same
accounts, but for the count of the pool's legs, the same fees and the same vault. -/
theorem clmm_orders_settle_as_transactions {P : Type} (nb : ¬ Broken H Q) {t post : Dg} {n d0 d1 : Word} {p : ClmmPool} (okp : p.Ok)
    (fit : Fits p) (asked : PoolIn H Q p) {ks : List Slip} (canon : ∀ k ∈ ks, k.Canon) (hin : ChainIn H Q Dg.zero (flat ks))
    (proved : Accepted H Q (commit H (dgOf p.reserves) (dgOfSpot p.spot) (chain H (p.ticks.map dgOfTick))) t post
      (n :: d0 :: d1 :: (chain H (flat ks)).words))
    {cfg : Config} {be : Backend P} {hot : Key} {vk : SolanaSquared.Digest} {floor : Option SolanaSquared.Digest} {asset : Asset}
    (other : asset ≠ native) (ht : (termsOf t).Ok) {s u : L2State} {nonce : Nat} {sides : List (Side P)} {l : SolanaSquared.Ledger}
    {tx : SolanaSquared.Digest} {legs : List (Leg P)} {proof : P} (len : sides.length = ks.length)
    (at_ : SolanaSquared.get hot s.accounts = some (hotAccount (clmmSpec (commitOf H) asset other (termsOf t) ht) vk floor p nonce))
    (cold : coldAll be s.slot s.accounts sides = some l)
    (c : Contends (clmmSpec (commitOf H) asset other (termsOf t) ht) cfg be hot vk s nonce
      (((clmm (termsOf t) ht).rows p (ks.map orderOf)).zip sides))
    (backed : solvent s.vault = true) (same : legs.map effect = (sides.flatMap (·.cold)).map effect)
    (accepted : SolanaSquared.apply cfg be s (.exec ⟨tx, [], .builtin proof, legs ++ [⟨hot, wide post, legMoves asset d0 d1, proof, 0⟩], [],
      (sides.map (·.fee)).sum⟩) = some u) :
    ∃ q : ClmmPool, (clmm (termsOf t) ht).runs p (ks.map orderOf) = (q, ks.map fun k => (orderOf k, paidOf k)) ∧
      u.accounts = put hot (hotAccount (clmmSpec (commitOf H) asset other (termsOf t) ht) vk floor q (nonce + 1)) l ∧
      applyAll cfg be s ((((clmm (termsOf t) ht).rows p (ks.map orderOf)).zip sides).map fun x =>
          .exec (rowExec (clmmSpec (commitOf H) asset other (termsOf t) ht) hot x)) =
        some { u with
          accounts := put hot (hotAccount (clmmSpec (commitOf H) asset other (termsOf t) ht) vk floor q (nonce + ks.length)) l
          done := (sides.map (·.tx)).reverse ++ s.done } := by
  obtain ⟨q, _, _, _, post_, _, f, moves⟩ := clmm_batch_fills nb okp fit asked canon hin proved
  have fq : ((clmm (termsOf t) ht).runs p (ks.map orderOf)).1 = q := congrArg Prod.fst f
  have r := (clmm (termsOf t) ht).settles_as_transactions (commit := commitOf H) (asset := asset) (other := other) (os := ks.map orderOf)
    (tx := tx) (legs := legs) (proof := proof) (floor := floor) okp (by rw [len, List.length_map]) at_ cold c backed same
    (by rw [fq, ← post_]; rw [moves asset] at accepted; exact accepted)
  rw [fq, List.length_map] at r
  exact ⟨q, f, r⟩

/-- The digest that names the state book in a statement. -/
def clmmBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List clmmStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

/-! ## Examples, and what is refused -/

namespace Example

def usd : Asset := 7#64
theorem other : usd ≠ native := by decide
/-- 30 parts in 10,000 for the pool; one in a hundred for the token, up to 5,000. -/
def terms : Terms := ⟨⟨30, lim⟩, ⟨100, 5000⟩⟩
theorem terms_ok : terms.Ok := ⟨by decide, by decide⟩

/-- Three intervals about a price of one, the outer two with a third of the liquidity of the middle. -/
def ticks : List Tick := [⟨18262276632972456099, 1000000⟩, ⟨18354510353341003857, 2000000⟩, ⟨18538977794078099374, -2000000⟩,
  ⟨18631211514446647132, -1000000⟩]
def pool : ClmmPool := ⟨⟨1000000, 1000000, 0, 0⟩, ⟨18446744073709551616, 3000000, 1⟩, ticks⟩
def commit (p : ClmmPool) : SolanaSquared.Digest := BitVec.ofNat 400 (p.spot.price + 2 ^ 96 * p.spot.liq + 2 ^ 160 * p.reserves.lamports)
def F : FissionedChainSpec ClmmPool ClmmOrder := clmmSpec commit usd other terms terms_ok

theorem pool_ok : pool.Ok := ⟨⟨by decide, by decide⟩, by unfold Rise; simp only [pool, ticks, Rise]; decide, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Inside the middle interval; past the tick below it; the same asking more than it is paid; the same with a limit just above the
tick; and lamports for tokens. -/
def near : ClmmOrder := ⟨true, 5000, 1, none⟩
def far : ClmmOrder := ⟨true, 20000, 1, none⟩
def probe : ClmmOrder := ⟨true, 20000, 20000, none⟩
def limited : ClmmOrder := ⟨true, 20000, 1, some 18354510353341003858⟩
def back : ClmmOrder := ⟨false, 30000, 1, none⟩

theorem run_eq : ((clmm terms terms_ok).runs pool [far, back, probe]).2.map (·.2) = [19595, 29717, 0] ∧
    ((clmm terms terms_ok).runs pool [far, back, probe]).1.spot = ⟨18509801193868182099, 3000000, 1⟩ ∧
    ((clmm terms terms_ok).runs pool [near, probe, limited]).2.map (·.2) = [4926, 0, 0] := by kernel_decide

/-- **A tick that is not looked at, and one passed the wrong way.** With the liquidity before the tick, the 19,800 tokens of `far` that
the fee leaves would take the price past it and be owed 19,670 lamports; the pool owes 19,654. The place a lane would leave so is not
between its ticks, nor is the step the pool's; and neither is one that adds the liquidity a falling price should lose. -/
#tooth tooth_clmm_wrong_tick_direction :
    nextPrice true 3000000 18446744073709551616 19800 < target ticks true pool.spot ∧
    got true 3000000 18446744073709551616 (nextPrice true 3000000 18446744073709551616 19800) = 19670 ∧
    (fill terms pool far).2 + 59 = 19654 ∧
    ¬ Placed ticks ⟨nextPrice true 3000000 18446744073709551616 19800, 3000000, 1⟩ ∧
    ¬ Row.Ok F ⟨pool, far, { (fill terms pool far).1 with spot := ⟨(fill terms pool far).1.spot.price, 5000000, 0⟩ }⟩ :=
  ⟨by kernel_decide, by kernel_decide, by kernel_decide, fun h => absurd h.lo (by kernel_decide),
    fun h => absurd (congrArg (·.spot) h.2) (by show _ ≠ (fill terms pool far).1.spot; kernel_decide)⟩

/-- A pool whose tick below has more liquidity to lose than there is. -/
def dry : ClmmPool := { pool with ticks := [⟨18262276632972456099, 1000000⟩, ⟨18354510353341003857, 3000001⟩,
  ⟨18538977794078099374, -2000000⟩, ⟨18631211514446647132, -1000000⟩] }

/-- **Liquidity below zero.** The order that would pass that tick is not filled, and a step that passes it is not the pool's; as a word
the liquidity would be `2^64 - 1`, which is not below the limit a lane requires. -/
#tooth tooth_clmm_liquidity_underflow :
    behind dry.ticks true dry.spot = -1 ∧ fill terms dry far = (dry, 0) ∧ goesOn dry.ticks true dry.spot true = false ∧
    ¬ (3000000#64 - 3000001#64).toNat < lim ∧
    ¬ Row.Ok F ⟨dry, far, { dry with spot := ⟨18354510353341003857, 1, 0⟩ }⟩ :=
  ⟨by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide,
    fun h => absurd (congrArg (·.spot) h.2) (by show _ ≠ (fill terms dry far).1.spot; kernel_decide)⟩

/-- **A price rounded down pays a lamport more**, and no lane's certificate has it: the equation of a move with that price has no
solution, whatever is given for the remainder and the amounts. -/
#tooth tooth_clmm_rounding_inflation :
    let L := 4000000000000000001
    nextPrice true L 18446744073709551616 1000003 = 18446744073704939917 ∧
    got true L 18446744073709551616 18446744073704939917 = 1000002 ∧ got true L 18446744073709551616 18446744073704939916 = 1000003 ∧
    ∀ x din dout l0 l1 e, ¬ Move true false L 18446744073709551616 18446744073704939916 x 1000003 din dout l0 l1 e :=
  ⟨by kernel_decide, by kernel_decide, by kernel_decide, fun _ _ _ _ _ _ m => absurd ((move_exact m).2.2 rfl) (by kernel_decide)⟩

/-- **An order that is not filled takes the tick with it.** `probe` passes a tick on its way, as `far` does, and asks for more than it is
paid: the pool keeps its price, its liquidity and its tick, and a lane that leaves it where the order got to is not the pool's step. -/
#tooth tooth_clmm_failed_probe_mutates_tick :
    (fill terms pool far).1.spot = ⟨18268640799499850749, 1000000, 0⟩ ∧ fill terms pool probe = (pool, 0) ∧
    ¬ Row.Ok F ⟨pool, probe, { pool with spot := (fill terms pool far).1.spot }⟩ :=
  ⟨by kernel_decide, by kernel_decide, fun h => absurd (congrArg (·.spot) h.2) (by show _ ≠ (fill terms pool probe).1.spot; kernel_decide)⟩

end Example

#assert_std_axioms clmmFissionBook_regions clmmFissionBook_sound clmm_batch_fills clmm_orders_settle_as_transactions chainIn_of_pairs poolIn_of_asked clmm_batch_fills_of_asked Example.pool_ok Example.run_eq
  Example.tooth_clmm_wrong_tick_direction Example.tooth_clmm_liquidity_underflow Example.tooth_clmm_rounding_inflation
  Example.tooth_clmm_failed_probe_mutates_tick

end PanZk.Zkvm.ProofFission.Clmm
