-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Regions
import PanZk.Zkvm.SemBookLookFree
import PanZk.Zkvm.SemVmBookDigest

/-!
# What a proof of a batch of orders says

* `cpmmFissionBook_sound`: an accepted run is a `Batch`: a pool under the root before, orders that take it to a pool under the root
  after, and outputs that are the orders' number, what the pool's account gained, and the digest of the orders with what each was
  paid.
* `batch_fills`: for a receiver that knows the pool under the root before and has a list of orders, each with what its owner's leg
  was paid, with the digest and the number of the outputs: the pool under the root after is `fills` of those orders, and each was
  paid what `fills` pays it.
* `orders_settle_as_transactions`: the kernel's one transaction with that leg leaves what the kernel leaves after a transaction an
  order.

The last two hold unless the blocks that were hashed are `Broken`.
-/

namespace PanZk.Zkvm.ProofFission.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared (Backend L2State Leg Key Config Asset native adjust ofDeltas solvent applyAll put)
open PanZk.Bushel (DeltaVec AssetDelta)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## An accepted run -/

theorem cpmmFissionBook_anchors_ok : checkBookAnchors cpmmFissionBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

theorem cpmmFissionBook_regions {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    ∀ src ∈ cpmmFissionBook.srcs, RegionSatisfiesContract cpmmFissionBook sponge (cpmmContracts H Q) src := by
  intro src m
  simp only [cpmmFissionBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact entry_region hs
  · exact lane_region hs
  · exact end_region hs

/-- **An accepted run of the book's semantics** from region `0` with status `0` is a batch. -/
theorem cpmmFissionBook_semantics {sponge : SpongeRel} (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem cpmmFissionBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    Batch H Q mem (dgAt rec.carry 0) (dgAt rec.carry 4) rec.ret :=
  prove_sembook_sound cpmmFissionBook 0 cpmmFissionBook_anchors_ok sponge (cpmmContracts H Q) (cpmmFissionBook_regions hs) mem rec sem entry ok

/-- An accepted run of `cpmmFissionBook` exhibits nonempty order blocks taking the pre-pool to the post-pool (`Took`). -/
theorem cpmmFissionBook_took {sponge : SpongeRel} (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem cpmmFissionBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    ∃ (p : Dg) (ks : List Dg) (q : Dg), ks ≠ [] ∧ Took (termsOf (dgAt rec.carry 4)) (poolOf p) ks (poolOf q) := by
  obtain ⟨p, ks, q, _, _, _, _, hne, htook, _⟩ := cpmmFissionBook_semantics hs mem rec sem entry ok
  exact ⟨p, ks, q, hne, htook⟩

/-- What a statement of the book says: the terms `t`, the pool's commitment before and after, and the outputs. -/
def Accepted (H : Comp) (Q : Asked) (pre t post : Dg) (outs : List Word) : Prop :=
  ∃ (p : Dg) (ks : List Dg) (q : Dg), Q p poolTag ∧ H p poolTag = pre ∧ (poolOf p).Ok ∧ (termsOf t).Ok ∧ ks ≠ [] ∧
    Took (termsOf t) (poolOf p) ks (poolOf q) ∧ ChainIn H Q Dg.zero ks ∧ Q q poolTag ∧ H q poolTag = post ∧
    outs = w64 ks.length :: (q.a + q.c - (p.a + p.c)) :: (q.b + q.d - (p.b + p.d)) :: (chain H ks).words

/-- **What an accepted proof of the book says.** Lanes satisfying their circuits, the state entry satisfied on region `0` with status
`0`, and the link facts (as in `solanaSquaredStepBook_sound`). -/
theorem cpmmFissionBook_sound {sponge : SpongeRel} (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ cpmmFissionBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit cpmmAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord cpmmAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts cpmmAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    Accepted H Q (dgAt (entryPreRoots.map we) 0) (dgAt ((stateEntryArgs cpmmAbi obl).map we) 0) (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts cpmmAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract cpmmFissionBook cpmmAbi 0 obl cpmmFissionBook_anchors_ok sponge
    (cpmmContracts H Q) (cpmmFissionBook_regions hs) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  obtain ⟨p, ks, q, hp, e, okp, okt, ne, took, hin, hq, root, outs⟩ := hC
  refine ⟨p, ks, q, hp, e, okp, okt, ne, took, hin, hq, ?_, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact root.symm
  · rw [← outs]
    simp only [stateEntryOuts, cpmmAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-! ## What its receiver learns -/

/-- A pool as its commitment's first block. -/
def dgOf (p : Pool) : Dg := ⟨w64 p.lamports, w64 p.tokens, w64 p.fees, w64 p.withheld⟩

/-- The pool's commitment, as the kernel's account has it. -/
def commitOf (H : Comp) (p : Pool) : SolanaSquared.Digest := wide (H (dgOf p) poolTag)

theorem dgOf_poolOf (x : Dg) : dgOf (poolOf x) = x := by
  have w : ∀ y : Word, w64 y.toNat = y := fun y => by simp [w64]
  simp only [dgOf, poolOf, w]

theorem poolOf_dgOf {p : Pool} (h : p.Ok) : poolOf (dgOf p) = p := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [Pool.sol, Pool.token, Half.held, lim] at h₁ h₂
  have w : ∀ n : Nat, n < 2 ^ 62 → (w64 n).toNat = n := fun n l => w64_toNat (by omega)
  simp only [dgOf, poolOf]
  rw [w _ (by omega), w _ (by omega), w _ (by omega), w _ (by omega)]

theorem held_word {a b : Word} (h : a.toNat + b.toNat < lim) : (a + b).toNat = a.toNat + b.toNat := by
  unfold lim at h; exact add_word (by omega)

/-- The words of what the account gained are the changes themselves. -/
theorem gained_word {a b c d : Word} (h : a.toNat + b.toNat < lim) (h' : c.toNat + d.toNat < lim) :
    a + b - (c + d) = BitVec.ofInt 64 (((a.toNat + b.toNat : Nat) : Int) - ((c.toNat + d.toNat : Nat) : Int)) := by
  rw [← held_word h, ← held_word h']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt]
  have := (a + b).isLt
  have := (c + d).isLt
  omega

/-- The leg of the pool's account that the outputs `d0`, `d1` name. -/
def legMoves (asset : Asset) (d0 d1 : Word) : DeltaVec := [⟨native, d0⟩, ⟨asset, d1⟩]

/-- **The orders a receiver has are the ones that were proved.** It knows the pool `p` its account is committed to; `ks` are the orders
of the legs it saw, each with what the leg was paid, and their number and digest are the outputs'. Then the account's commitment after
is of the pool `fills` leaves, each order was paid what `fills` pays it, and the leg moves the difference. -/
theorem batch_fills (nb : ¬ Broken H Q) {t post : Dg} {n d0 d1 : Word} {p : Pool} (okp : p.Ok) (asked : Q (dgOf p) poolTag)
    {ks : List Dg} (hin : ChainIn H Q Dg.zero ks) (h : Accepted H Q (H (dgOf p) poolTag) t post (n :: d0 :: d1 :: (chain H ks).words)) :
    ∃ q : Pool, q.Ok ∧ (termsOf t).Ok ∧ post = H (dgOf q) poolTag ∧ n = w64 ks.length ∧
      fills (termsOf t) p (ks.map orderOf) = (q, ks.map fun k => (orderOf k, k.d.toNat)) ∧
      ∀ asset, legMoves asset d0 d1 = movesTo asset p q := by
  obtain ⟨x, ks', y, hx, e, _, okt, _, took, hin', _, hy, outs⟩ := h
  obtain ⟨rfl, _⟩ := block_inj nb hx asked e
  simp only [List.cons.injEq] at outs
  obtain ⟨hn, h₀, h₁, hd⟩ := outs
  obtain rfl : ks = ks' := chain_eq nb hin hin' (dg_of_words' hd)
  rw [poolOf_dgOf okp] at took
  have f := took.fills
  have okq : (poolOf y).Ok := by have := fills_ok okt (ks.map orderOf) okp; rwa [f] at this
  refine ⟨poolOf y, okq, okt, by rw [dgOf_poolOf]; exact hy.symm, hn, f, fun asset => ?_⟩
  have w := poolOf_dgOf okp
  have okx : (poolOf (dgOf p)).Ok := by rw [w]; exact okp
  have s₀ := gained_word okq.sol okx.sol
  have s₁ := gained_word okq.token okx.token
  have p₀ : (((dgOf p).a.toNat + (dgOf p).c.toNat : Nat) : Int) = p.sol.held := congrArg (fun z : Pool => (z.sol.held : Int)) w
  have p₁ : (((dgOf p).b.toNat + (dgOf p).d.toNat : Nat) : Int) = p.token.held := congrArg (fun z : Pool => (z.token.held : Int)) w
  rw [h₀, h₁]
  rw [s₀, s₁, p₀, p₁]
  rfl
where
  dg_of_words' {x y : Dg} (h : x.words = y.words) : x = y := by
    simp only [Dg.words, List.cons.injEq, and_true] at h
    exact Dg.ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- **A batch settles as its orders' transactions do.** The kernel took one transaction with the pool's leg and the owners', and is at
`u`. Transactions with one order each, `sides` being the owners' parts of them, that the kernel's other conditions allow (`Contends`)
are accepted one after another, and leave the same accounts, but for the count of the pool's legs, the same fees and the same vault. -/
theorem orders_settle_as_transactions {P : Type} (nb : ¬ Broken H Q) {t post : Dg} {n d0 d1 : Word} {p : Pool} (okp : p.Ok)
    (asked : Q (dgOf p) poolTag) {ks : List Dg} (hin : ChainIn H Q Dg.zero ks)
    (proved : Accepted H Q (H (dgOf p) poolTag) t post (n :: d0 :: d1 :: (chain H ks).words))
    {cfg : Config} {be : Backend P} {hot : Key} {vk : SolanaSquared.Digest} {floor : Option SolanaSquared.Digest} {asset : Asset}
    (other : asset ≠ native) (ht : (termsOf t).Ok) {s u : L2State} {nonce : Nat} {sides : List (Side P)} {l : SolanaSquared.Ledger}
    {tx : SolanaSquared.Digest} {legs : List (Leg P)} {proof : P} (len : sides.length = ks.length)
    (at_ : SolanaSquared.get hot s.accounts = some (hotAccount (cpmmSpec (commitOf H) asset other (termsOf t) ht) vk floor p nonce))
    (cold : coldAll be s.slot s.accounts sides = some l)
    (c : Contends (cpmmSpec (commitOf H) asset other (termsOf t) ht) cfg be hot vk s nonce ((rows (termsOf t) p (ks.map orderOf)).zip sides))
    (backed : solvent s.vault = true) (same : legs.map effect = (sides.flatMap (·.cold)).map effect)
    (accepted : SolanaSquared.apply cfg be s (.exec ⟨tx, [], .builtin proof, legs ++ [⟨hot, wide post, legMoves asset d0 d1, proof, 0⟩], [],
      (sides.map (·.fee)).sum⟩) = some u) :
    ∃ q : Pool, fills (termsOf t) p (ks.map orderOf) = (q, ks.map fun k => (orderOf k, k.d.toNat)) ∧
      u.accounts = put hot (hotAccount (cpmmSpec (commitOf H) asset other (termsOf t) ht) vk floor q (nonce + 1)) l ∧
      applyAll cfg be s (((rows (termsOf t) p (ks.map orderOf)).zip sides).map fun x =>
          .exec (rowExec (cpmmSpec (commitOf H) asset other (termsOf t) ht) hot x)) =
        some { u with
          accounts := put hot (hotAccount (cpmmSpec (commitOf H) asset other (termsOf t) ht) vk floor q (nonce + ks.length)) l
          done := (sides.map (·.tx)).reverse ++ s.done } := by
  obtain ⟨q, okq, _, rfl, _, f, moves⟩ := batch_fills nb okp asked hin proved
  have rl : ∀ (os : List Order) (p : Pool), (rows (termsOf t) p os).length = os.length := by
    intro os
    induction os with
    | nil => intro _; rfl
    | cons o os ih => intro p; simp only [rows, List.length_cons, ih]
  have rl := (rl (ks.map orderOf) p).trans (List.length_map ..)
  have m₁ : ((rows (termsOf t) p (ks.map orderOf)).zip sides).map (·.1) = rows (termsOf t) p (ks.map orderOf) :=
    List.map_fst_zip (by omega)
  have m₂ : ((rows (termsOf t) p (ks.map orderOf)).zip sides).map (·.2) = sides := List.map_snd_zip (by omega)
  have comp : ∀ {γ : Type} (g : Side P → γ),
      ((rows (termsOf t) p (ks.map orderOf)).zip sides).map (fun x => g x.2) = sides.map g := fun g => by
    have := congrArg (List.map g) m₂
    rw [List.map_map] at this
    exact this
  have ch := rows_chain (commit := commitOf H) (asset := asset) (other := other) ht (ks.map orderOf) okp
  rw [f] at ch
  have r := fissioned_exec_agrees (cpmmSpec (commitOf H) asset other (termsOf t) ht) (floor := floor) (tx := tx) (legs := legs) (p := proof)
    (moved := legMoves asset d0 d1) at_ (by rw [m₁]; exact ch) (by rw [m₂]; exact cold) c backed (by rw [m₂]; exact same)
    (by rw [moves]; exact port_movesTo other okp okq) (by rw [comp (·.fee)]; exact accepted)
  rw [comp (·.tx), List.length_zip, rl, len, Nat.min_self] at r
  exact ⟨q, f, r.1, r.2⟩

/-- The digest that names the state book in a statement. -/
def cpmmBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List cpmmStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

#assert_std_axioms cpmmFissionBook_semantics cpmmFissionBook_took cpmmFissionBook_sound batch_fills orders_settle_as_transactions

end PanZk.Zkvm.ProofFission.Book
