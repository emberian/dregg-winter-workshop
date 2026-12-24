-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosing
import PanZk.Zkvm.SolanaSquaredFoldSound
import PanZk.Zkvm.SolanaSquaredBook.SignedOrders

/-!
# What a batch closed with the proofs of its claims states

`SolanaSquaredClosing.closingBook` verifies the proof of a batch or of a fold of batches, and the proofs of some of the claims it leaves.

* `closingBook_run`: what an accepted run of the emitted book establishes (`ClosingRun`): its child was checked as a fold checks one, and every claim of the child had its lane, in
  order (`Walk`): it is left, and is in the digest the run states; or a proof shows it (`ByProof`); or it is one of a stretch of claims that two proofs show, the legs of orders and that of the
  market that filled them (`Traded`).
* `ShownLeg`: the claim is a leg of an account whose key names the shapes of a program's proofs (`provenKey`); the one verifier returned on a part of the heap whose descriptor has one of
  those names (`Checked`; `checked_proof`: so the part holds the streams of a proof of that shape, or other words of its descriptor's name, which are given); and that proof's
  statement is of a run from the leg's commitment before to the one after, on the key's terms, that gained what the leg moves (`Gains`).
* `closing_is_closed`: with the child's statement that of a run of the step book, the closing's is that of a step whose claims are shown but for those it leaves (`ClosedBy`).
* `closing_settles`: who compares the outputs with a deposit list, an exit list and the claims it checked itself has a batch of the kernel, under any verifiers that take what the
  proofs say. `closing_settles_alone`: with no claims left, under `provenBackend`, which takes one-time signatures, such proofs, and orders as a market filled them (`Ordered`), and
  nothing else.
* `provenKey_is_not_one` (`SolanaSquaredClosingVenue`): nobody signs for an account whose key names programs.

What is taken as given of a proof is what the soundness of its proof system gives (`Says`): that a checked part of the heap of the name `n` states what is so.
The other statements hold unless two blocks that were hashed collide (`Broken`).
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (IsMachine has_of machineBook ids describes nameOf readBy Child IsProof)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-! ## The lanes of claims, as values -/

/-- The claims of a list that are left, those with `false`. -/
def kept : List (Dg × Bool) → List Dg
  | [] => []
  | (_, true) :: l => kept l
  | (y, false) :: l => y :: kept l

/-- From the chain `acc` to the chain `target` by claims of which each is shown (`By`) or left, `out` being the chain `left` with those left. -/
def Walked (H : Comp) (Q : Asked) (By : Dg → Prop) (acc target left out : Dg) : Prop :=
  ∃ l : List (Dg × Bool), (∀ y, (y, true) ∈ l → By y) ∧ ChainIn H Q acc (l.map (·.1)) ∧ chainFrom H acc (l.map (·.1)) = target ∧
    ChainIn H Q left (kept l) ∧ out = chainFrom H left (kept l)

/-- The same as the run has it: a stretch of claims may be known by its two ends alone (`Some`), as a proof's statement has it. -/
inductive Walk (H : Comp) (Q : Asked) (By : Dg → Prop) (Some_ : Dg → Dg → Prop) (target : Dg) : Dg → Dg → Dg → Prop
  | done (left : Dg) : Walk H Q By Some_ target target left left
  | leave {acc left out y : Dg} (qa : Q acc y) (ql : Q left y) (h : Walk H Q By Some_ target (H acc y) (H left y) out) : Walk H Q By Some_ target acc left out
  | show {acc left out y : Dg} (qa : Q acc y) (hy : By y) (h : Walk H Q By Some_ target (H acc y) left out) : Walk H Q By Some_ target acc left out
  | stretch {acc acc' left out : Dg} (hs : Some_ acc acc') (h : Walk H Q By Some_ target acc' left out) : Walk H Q By Some_ target acc left out

/-- A walk is over claims, when each stretch is of claims that are shown. -/
theorem Walk.walked {By By' : Dg → Prop} {Some_ : Dg → Dg → Prop} (one : ∀ y, By y → By' y)
    (some_ : ∀ x x', Some_ x x' → ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, By' y) {target acc left out : Dg}
    (h : Walk H Q By Some_ target acc left out) : Walked H Q By' acc target left out := by
  induction h with
  | done left => exact ⟨[], fun _ h => absurd h List.not_mem_nil, trivial, rfl, trivial, rfl⟩
  | @leave acc left out y qa ql _ ih =>
    obtain ⟨l, by_, hc, e, hk, o⟩ := ih
    refine ⟨(y, false) :: l, fun z m => ?_, ⟨qa, hc⟩, e, ⟨ql, hk⟩, o⟩
    rcases List.mem_cons.1 m with m | m
    · cases m
    · exact by_ z m
  | @«show» acc left out y qa hy _ ih =>
    obtain ⟨l, by_, hc, e, hk, o⟩ := ih
    refine ⟨(y, true) :: l, fun z m => ?_, ⟨qa, hc⟩, e, hk, o⟩
    rcases List.mem_cons.1 m with m | m
    · cases m; exact one _ hy
    · exact by_ z m
  | @stretch acc acc' left out hs _ ih =>
    obtain ⟨l, by_, hc, e, hk, o⟩ := ih
    obtain ⟨m, mc, me, all⟩ := some_ _ _ hs
    have fst : (m.map fun y => (y, true)).map (·.1) = m := by rw [List.map_map]; exact List.map_id m
    have none_ : ∀ m : List Dg, kept ((m.map fun y => (y, true)) ++ l) = kept l := by
      intro m
      induction m with
      | nil => rfl
      | cons y m ih => exact ih
    refine ⟨(m.map fun y => (y, true)) ++ l, fun z h => ?_, ?_, ?_, by rw [none_]; exact hk, by rw [none_]; exact o⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
        cases e; exact all _ hy
      · exact by_ z h
    · rw [List.map_append, fst]; exact ChainIn.append.2 ⟨mc, by rw [me]; exact hc⟩
    · rw [List.map_append, fst, chainFrom_append, me]; exact e

/-! ## What a proof shows -/

/-- The words of the out record of the part of the heap at `base`: its descriptor's name, then the statement. -/
def outOf (mem : Heap) (base : Word) : Nat → Word := heapStream mem (base + (mem (base + 4#64)).2)

/-- The verifier was called on the part of the heap at `base`, an even cell below `2^32`, and returned, and its out record has the name `name`. -/
structure Checked (CallOk : SRec → Prop) (mem : Heap) (base : Word) (name : Dg) : Prop where
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  call : ∃ f f', CallOk ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩
  name : dgS (outOf mem base) 0 = name

theorem Checked.mono {C C' : SRec → Prop} (h : ∀ c, C c → C' c) {mem : Heap} {base : Word} {name : Dg} (k : Checked C mem base name) :
    Checked C' mem base name :=
  { k with call := let ⟨f, f', c⟩ := k.call; ⟨f, f', h _ c⟩ }

/-- The statement in the out record `S` is of a run from `before` to `after` on the arguments `terms`, whose second and third outputs are `d0` and `d1`. -/
structure Gains (S : Nat → Word) (before after terms : Dg) (d0 d1 : Word) : Prop where
  before : dgS S (nameWords + preAt) = before
  after : dgS S (nameWords + settledAt) = after
  terms : dgS S (nameWords + instAt) = terms
  lamports : S (nameWords + (outsAt + 1)) = d0
  amount : S (nameWords + (outsAt + 2)) = d1

/-- **The claim `y` is shown by a proof**, whose out record is `S`: it is the leg of the account `key` in the transaction `tx`, for the instance `inst`, that moves the asset `a`; the account's
key is `provenKey` of a list of names; a part of the heap was checked whose name is in the list; and that proof's statement is of a run that makes the leg. -/
def ShownLeg (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst y tx key : Dg) (a : Word) (S : Nat → Word) : Prop :=
  ∃ (com : Dg) (d0 d1 : Word) (before : Dg) (nonce slot : Word) (l : List Dg) (terms : Dg) (base : Word) (name : Dg),
    y = chain H (legOf tx key com d0 a d1 before (provenKey H (chain H l) terms a) inst nonce slot) ∧
    ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before (provenKey H (chain H l) terms a) inst nonce slot) ∧
    ChainIn H Q (provenHead a) (provenBlocks (chain H l) terms) ∧ ChainIn H Q Dg.zero l ∧
    name ∈ l ∧ Checked CallOk mem base name ∧ S = outOf mem base ∧ Gains S before com terms d0 d1

def ByProof (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst y : Dg) : Prop :=
  ∃ tx key a S, ShownLeg H Q CallOk mem inst y tx key a S

/-- The statement in the out record `S` is of the orders' book: for the instance `inst`, from the chain `acc` to `mid`, with `count` orders of the transaction `tx` on the account `market` and
its asset `a`, of the digest `slips`. -/
structure OrdersOf (S : Nat → Word) (inst acc mid : Dg) (count : Word) (tx market : Dg) (a : Word) (slips : Dg) : Prop where
  acc : dgS S (nameWords + preAt) = acc
  mid : dgS S (nameWords + settledAt) = mid
  inst : dgS S (nameWords + instAt) = inst
  count : S (nameWords + outsAt) = count
  tx : dgS S (nameWords + (outsAt + 1)) = tx
  market : dgS S (nameWords + (outsAt + 5)) = market
  asset : S (nameWords + (outsAt + 9)) = a
  slips : dgS S (nameWords + (outsAt + 10)) = slips

/-- **Claims from the chain `acc` to `acc'` that two proofs show**: the legs of orders, by a proof of the orders' book, whose name is of the list that hashes to `signers`; and after them the leg
of the market, by a proof that its key names, which has as many orders, of the same digest. -/
def Traded (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst signers acc acc' : Dg) : Prop :=
  ∃ (ns : List Dg) (name : Dg) (base : Word) (mid y tx key : Dg) (a count : Word) (slips : Dg) (S : Nat → Word),
    chain H ns = signers ∧ ChainIn H Q Dg.zero ns ∧ name ∈ ns ∧ Checked CallOk mem base name ∧ OrdersOf (outOf mem base) inst acc mid count tx key a slips ∧
    ShownLeg H Q CallOk mem inst y tx key a S ∧ S (nameWords + outsAt) = count ∧ dgS S (nameWords + (outsAt + 3)) = slips ∧ Q mid y ∧ acc' = H mid y

/-- A record of a list of blocks is one of them. -/
theorem mem_blocksAt (mem : Heap) : ∀ (n j : Nat) (p : Word), j < n → recAt mem (p + BitVec.ofNat 64 (2 * j)) ∈ blocksAt mem p n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, p, _ => by
    show recAt mem (p + 0#64) ∈ recAt mem p :: _
    rw [BitVec.add_zero]; exact List.mem_cons_self
  | n + 1, j + 1, p, h => by
    refine List.mem_cons_of_mem _ ?_
    have e : p + BitVec.ofNat 64 (2 * (j + 1)) = p + 2#64 + BitVec.ofNat 64 (2 * j) := by
      rw [BitVec.add_assoc, show 2 * (j + 1) = 2 + 2 * j by omega, BitVec.ofNat_add]
    rw [e]
    exact mem_blocksAt mem n j (p + 2#64) (by omega)

/-! ## The contracts -/

/-- The chain's lanes hash blocks; a lane of a claim walks the claims from there on; nothing is asked of another region. `D` is what is known of every call. -/
def closingContracts (H : Comp) (Q : Asked) (book : SemBook) (D : Heap → SRec → Prop) : BookContracts book := fun k =>
  if k = chainId then Chained H Q
  else if k < chainId then fun _ _ _ _ _ => True
  else fun mem _ _ cs ret => Walk H Q (ByProof H Q (D mem) mem (dgAt cs 12)) (Traded H Q (D mem) mem (dgAt cs 12) (dgAt cs 16)) (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (recAt mem ret)

theorem contracts_low {book : SemBook} {D : Heap → SRec → Prop} {k : Nat} (h : k < chainId) : closingContracts H Q book D k = fun _ _ _ _ _ => True := by
  unfold closingContracts
  rw [ite_eq_right (by omega), ite_eq_left h]

theorem contracts_chain {book : SemBook} {D : Heap → SRec → Prop} : closingContracts H Q book D chainId = Chained H Q := by
  unfold closingContracts
  rw [ite_eq_left rfl]

/-- What is known of a call in a run of `book`: it derives, and it meets its region's contract. -/
def Known (H : Comp) (Q : Asked) (book : SemBook) (sponge : SpongeRel) (mem : Heap) (c : SRec) : Prop :=
  BookSem book mem sponge c ∧ ContractCallOk (closingContracts H Q book fun m => BookSem book m sponge) mem c

theorem Known.chained {book : SemBook} {mem : Heap} (c : SRec) (h : Known H Q book sponge mem c) (hr : c.region = BitVec.ofNat 64 chainId) (hs : c.status = 0#64) :
    Chained H Q mem c.arg0 c.arg1 c.carry c.ret := by
  have h := h.2 hs
  rw [hr] at h
  exact h

/-- **By induction on a run's calls**: a contract that every region of a book meets, when each of its calls derives and meets its own, is met by every
record that derives. (`prove_sembook_all_records`, whose regions are not told that their calls derive.) -/
theorem records_meet (book : SemBook) (hIds : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64) (C : BookContracts book) (mem : Heap)
    (hR : ∀ src ∈ book.srcs, ∀ (a0 a1 fuelIn : Word) (cs : List Word) (rs : List Reply), cs.length = src.ncarry →
      (evalSrc src a0 a1 fuelIn cs rs).status = 0#64 →
      (∀ qr ∈ (evalSrc src a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (fun c => BookSem book mem sponge c ∧ ContractCallOk C mem c) qr) →
      C src.regionId mem a0 a1 cs (evalSrc src a0 a1 fuelIn cs rs).ret)
    (rec : SRec) (hsem : BookSem book mem sponge rec) : ContractCallOk C mem rec := by
  induction hsem with
  | mk r calls hruns hcalls ih =>
    intro hok
    obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hToNat : r.region.toNat = src.regionId := by
      rw [← hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hIds src hsrc)]
    rw [hToNat, ← hret]
    refine hR src hsrc r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hst.trans hok) fun qr hqr => ⟨hlogOk qr hqr, fun c hcr => ?_⟩
    have m : c ∈ calls := by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
    exact ⟨hcalls c m, ih c m⟩

/-- A region meets its contract when its program does, by the rules of `SemBookWP`, over calls of which `K` is known. -/
theorem meets_of_bwp {α : SemTy} {K : SRec → Prop} {mem : Heap} {P : Word → Word → List Word → Word → Prop} (id : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α))
    (h : ∀ (a0 a1 : Word) (cs : List Word), cs.length = ncarry → ∀ (V : Nat → Word) (es₁ : ESt), V 0 = a0 → V 1 = a1 → (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge K V ⟨2 + ncarry⟩ true (3 + ncarry) es₁ prog (fun r _ _ => P a0 a1 cs (V r.id)))
    (a0 a1 fuelIn : Word) (cs : List Word) (rs : List Reply) (hcs : cs.length = (SemM.regionC id name cost ncarry prog).ncarry)
    (hst : (evalSrc (SemM.regionC id name cost ncarry prog) a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc (SemM.regionC id name cost ncarry prog) a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge K qr) :
    P a0 a1 cs (evalSrc (SemM.regionC id name cost ncarry prog) a0 a1 fuelIn cs rs).ret := by
  obtain ⟨hsrc, _, _, _⟩ := semRegionC_no_slots id name cost ncarry prog
  have hnc : (SemM.regionC id name cost ncarry prog).ncarry = ncarry := by rw [hsrc]
  rw [hnc] at hcs
  exact (SemM.evalSrcC_wp id name cost ncarry prog a0 a1 fuelIn cs hcs rs (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge K qr) → P a0 a1 cs ret)
    (fun V es₁ h0 h1 hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => (h a0 a1 cs hcs V es₁ h0 h1 hvc).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩) hst).2 hlog

/-! ## The lanes -/

section Lanes

variable {book : SemBook} {mem : Heap} {V : Nat → Word} {g : W .mask}

/-- What a lane of a claim establishes of the claims from it on, by the words it carries. -/
def Rest_ (H : Comp) (Q : Asked) (book : SemBook) (sponge : SpongeRel) (mem : Heap) (inst signers target acc left out : Dg) : Prop :=
  Walk H Q (ByProof H Q (BookSem book mem sponge) mem inst) (Traded H Q (BookSem book mem sponge) mem inst signers) target acc left out

/-- The call of the next claim's lane walks the rest. -/
theorem nextM_bwp {n : Nat} {es : ESt} {p : W .u64} {acc target left inst signers : DW} (hp : p.id < n) (ha : acc.Lt n) (ht : target.Lt n) (hl : left.Lt n) (hi : inst.Lt n)
    (hg : signers.Lt n) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (nextM p acc target left inst signers) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      Rest_ H Q book sponge mem (inst.v V) (signers.v V) (target.v V) (acc.v V) (left.v V) (recAt mem (V o.id))) := by
  obtain ⟨_, _, _, _⟩ := ha
  obtain ⟨_, _, _, _⟩ := ht
  obtain ⟨_, _, _, _⟩ := hl
  obtain ⟨_, _, _, _⟩ := hi
  obtain ⟨_, _, _, _⟩ := hg
  unfold nextM
  bstep t h1
  bstep b h2
  bstep u h3
  bstep q h4
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro o _ _ _ ⟨_, _, h5, _⟩
  have h5 := (h5 rfl).2 rfl
  have gt : chainId < (V t.1.id).toNat := by rw [h2] at h3; exact h3
  dsimp only [closingContracts] at h5
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h5
  exact ⟨by omega, by omega, h5⟩

/-- What a lane of a claim has to give, by its carried wires. -/
def Lane_ (H : Comp) (Q : Asked) (book : SemBook) (sponge : SpongeRel) (mem : Heap) (V : Nat → Word) (r : Word) : Prop :=
  Rest_ H Q book sponge mem ((dwAt 14).v V) ((dwAt 18).v V) ((dwAt 6).v V) ((dwAt 2).v V) ((dwAt 10).v V) (recAt mem r)

/-- **A claim that is left.** -/
theorem left_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es leftProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold leftProg
  bstep p h1
  bfrag readD_bwp (by wlt) with y h2
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc h3
  bfrag hashD_bwp hs (by dlt) (by dlt) with left h4
  bstep q h5
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, _, w⟩
  rw [h3.1, h4.1] at w
  exact .leave h3.2 h4.2 w

/-- The list of names hashes to `names`, and the result is one of them. -/
theorem namedM_bwp {n : Nat} {es : ESt} {names z : DW} {j first count : W .u64} (hz : z.Lt n) (hd : names.Lt n) (hj : j.id < n) (hf : first.id < n) (hc : count.id < n)
    (z0 : z.v V = Dg.zero) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (namedM names z j first count) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      ∃ l, chain H l = names.v V ∧ ChainIn H Q Dg.zero l ∧ o.v V ∈ l) := by
  obtain ⟨_, _, _, _⟩ := hz
  obtain ⟨_, _, _, _⟩ := hd
  unfold namedM
  bstep u1 h1
  bstep k h2
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro r _ _ _ ⟨_, _, h3, _⟩
  have h3 := Known.chained _ (h3 rfl) h2 rfl
  bstep e h4
  bfrag readD_bwp (by wlt) with x h5
  refine SemBWP.step (sameD_bwp (by dlt) ⟨by omega, by omega, by omega, by omega⟩) ?_
  intro _ _ _ _ ⟨_, h6⟩
  have h6 := h6 rfl
  bstep t h7
  bstep c h8
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, h9⟩
  obtain ⟨⟨c1, c2, _⟩, _⟩ := items_of_chained h3 (cur := z.v V) z0 rfl (d := names.v V) (by rw [← h6, h5, h4.1]; rfl) rfl
  refine ⟨by omega, ho, _, c1, c2, ?_⟩
  have two : V j.id + V j.id = BitVec.ofNat 64 (2 * (V j.id).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e : V c.id = V first.id + BitVec.ofNat 64 (2 * (V j.id).toNat) := by rw [h8, h7, two]
  rw [h9 rfl]
  show recAt mem (V c.id) ∈ _
  rw [e]
  exact mem_blocksAt mem _ _ _ h1

/-- **A part of the heap that a lane takes in was checked**, and has one of the names. -/
theorem takenM_bwp {n : Nat} {es : ESt} {p : W .u64} {names z : DW} (hp : p.id < n) (hd : names.Lt n) (hz : z.Lt n) (z0 : z.v V = Dg.zero) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (takenM p names z) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      ∃ (l : List Dg) (base : Word) (name : Dg), chain H l = names.v V ∧ ChainIn H Q Dg.zero l ∧ name ∈ l ∧ Checked (BookSem book mem sponge) mem base name ∧
        heapStream mem (V o.id) = outOf mem base) := by
  unfold takenM
  bstep b h1
  bstep q h2
  bstep f h3
  bfrag namedM_bwp (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) z0 with want hw
  refine SemBWP.step (childM_bwp (by wlt)) ?_
  intro o _ _ _ ⟨_, _, ev, lt, call, ho⟩
  bfrag fourM_bwp (by omega) _ _ with name j1
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  obtain ⟨l, c1, c2, m⟩ := hw
  have hS : heapStream mem (V o.id) = outOf mem (V b.1.id) := by rw [ho]; rfl
  rw [hS] at j1
  refine .pure fun _ _ _ => ⟨by omega, by omega, l, V b.1.id, want.v V, c1, c2, m, ⟨ev, lt, ?_, j1.symm.trans e1⟩, hS⟩
  obtain ⟨f₁, f₂, c⟩ := call
  exact ⟨f₁, f₂, c.1⟩

structure LegW.Lt (l : LegW) (n : Nat) : Prop where
  y : l.y.Lt n
  tx : l.tx.Lt n
  key : l.key.Lt n
  asset : l.asset.id < n
  out : l.out.id < n

set_option maxHeartbeats 4000000 in
/-- **A leg that a proof shows.** -/
theorem legM_bwp (hs : IsComp H Q sponge) {n : Nat} {es : ESt} {p : W .u64} {inst : DW} (hp : p.id < n) (hi : inst.Lt n) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (legM p inst) (fun l n' _ => n ≤ n' ∧ l.Lt n' ∧
      ShownLeg H Q (BookSem book mem sponge) mem (inst.v V) (l.y.v V) (l.tx.v V) (l.key.v V) (V l.asset.id) (heapStream mem (V l.out.id))) := by
  unfold legM
  dsimp only
  bstep zero h0
  bstep one h1
  bfrag readD_bwp (by wlt) with tx i1
  rename_i htx
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with key i3
  rename_i hkey
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with com i5
  bstep p₃ i6
  bstep x i7
  bstep p₄ i8
  bstep w i9
  bstep p₅ i10
  bfrag readD_bwp (by wlt) with before i11
  bstep p₆ i12
  bstep u i13
  bstep p₇ i14
  bfrag readD_bwp (by wlt) with names i15
  bstep p₈ i16
  bfrag readD_bwp (by wlt) with terms i17
  bstep head i22
  bstep tail i23
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (List.forall_mem_append.2 ⟨by dall, fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩⟩)) ?_
  intro vk _ _ _ ⟨_, _, hvk⟩
  have hvk := hvk rfl
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y hy
  rename_i hyl
  bstep p₉ i18
  refine SemBWP.step (takenM_bwp (by wlt) (by dlt) (by dlt) vz) ?_
  intro o _ _ _ ⟨_, _, l, base, name, c1, c2, m, chk, hS⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords preAt) ?_
  intro pre _ _ _ ⟨_, _, j2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords settledAt) ?_
  intro post _ _ _ ⟨_, _, j3⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  have e3 := e3 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords instAt) ?_
  intro args _ _ _ ⟨_, _, j4⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e4⟩
  have e4 := e4 rfl
  bfrag wordM_bwp (by omega) _ with g0 j5
  bstep u5 e5
  bfrag wordM_bwp (by omega) _ with g1 j6
  bstep u6 e6
  have headv : DW.v V ⟨head, x.2, zero, zero⟩ = provenHead (V x.2.id) := by simp only [DW.v, i22, h0]; rfl
  have tailv : DW.v V ⟨tail, zero, zero, zero⟩ = provenTail := by simp only [DW.v, i23, h0]; rfl
  rw [List.map_append, List.map_replicate, tailv, headv] at hvk
  simp only [List.map_cons, List.map_nil] at hvk
  rw [← c1] at hvk
  have ek : vk.v V = provenKey H (chain H l) (terms.v V) (V x.2.id) := hvk.1
  simp only [List.map_cons, List.map_nil, vz, dwv, h0, h1] at hy
  have ey : y.v V = chain H (legOf (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V w.1.id) (before.v V) (vk.v V) (inst.v V)
      (V u.1.id) (V u.2.id)) := hy.1
  have hq : ChainIn H Q Dg.zero (legOf (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V w.1.id) (before.v V) (vk.v V) (inst.v V)
      (V u.1.id) (V u.2.id)) := hy.2
  rw [ek] at ey hq
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by wlt, by wlt⟩, com.v V, V x.1.id, V w.1.id, before.v V, V u.1.id, V u.2.id, l, terms.v V, base, name, ey, hq, hvk.2, c2, m, chk, hS,
    ⟨j2.symm.trans e2, j3.symm.trans e3, j4.symm.trans e4, j5.symm.trans e5, j6.symm.trans e6⟩⟩

/-- **The lane of a leg that a proof shows.** -/
theorem proved_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es provedProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold provedProg
  bstep p h1
  refine SemBWP.step (legM_bwp hs (by wlt) (by dlt)) ?_
  intro l _ _ _ ⟨_, ⟨_, _, _, _, _⟩, h2⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc h3
  bstep q h4
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, _, w⟩
  rw [h3.1] at w
  exact .show h3.2 ⟨_, _, _, _, h2⟩ w

set_option maxHeartbeats 2000000 in
/-- **The lane of orders and the market that filled them.** -/
theorem traded_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es tradedProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold tradedProg
  bstep p h1
  bstep zero h0
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (takenM_bwp (by wlt) (by dlt) (by dlt) vz) ?_
  intro o _ _ _ ⟨_, _, ns, base, name, c1, c2, m, chk, hS⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords preAt) ?_
  intro pre _ _ _ ⟨_, _, j1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords instAt) ?_
  intro args _ _ _ ⟨_, _, j2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords settledAt) ?_
  intro mid _ _ _ ⟨_, hmid, j3⟩
  bfrag wordM_bwp (by omega) _ with count j4
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 1)) ?_
  intro tx _ _ _ ⟨_, htx, j5⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 5)) ?_
  intro market _ _ _ ⟨_, hmarket, j6⟩
  bfrag wordM_bwp (by omega) _ with asset j7
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 10)) ?_
  intro slips _ _ _ ⟨_, hslips, j8⟩
  bstep p₁ h2
  refine SemBWP.step (legM_bwp hs (by wlt) (by dlt)) ?_
  intro l _ _ _ ⟨_, ⟨_, _, _, _, _⟩, h3⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  have e3 := e3 rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e4⟩
  have e4 := e4 rfl
  bstep u5 e5
  bfrag wordM_bwp (by omega) _ with count' j9
  bstep u6 e6
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 3)) ?_
  intro slips' _ _ _ ⟨_, _, j10⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e7⟩
  have e7 := e7 rfl
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc h4
  bstep q h5
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro r _ _ _ ⟨_, _, walk⟩
  rw [hS] at j1 j2 j3 j4 j5 j6 j7 j8
  refine .stretch ⟨ns, name, base, mid.v V, l.y.v V, l.tx.v V, l.key.v V, V l.asset.id, V count.id, slips.v V, heapStream mem (V l.out.id), c1, c2, m, chk,
    ⟨j1.symm.trans e1, j3.symm, j2.symm.trans e2, j4.symm, j5.symm.trans e3.symm, j6.symm.trans e4.symm, j7.symm.trans e5.symm, j8.symm⟩, h3, j9.symm.trans e6, j10.symm.trans e7, h4.2, h4.1⟩ walk

/-- **The last lane**: the chain is where it has to end. -/
theorem done_bwp {es : ESt} : SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es doneProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold doneProg
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e⟩
  have e := e rfl
  bfrag allocD_bwp (by dlt) with l h
  refine .pure fun _ _ _ => ?_
  show Walk H Q _ _ _ _ _ (recAt mem (V l.id))
  rw [h, e]
  exact .done _

end Lanes

/-! ## The entry -/

/-- What a run of the entry establishes, from the root `pre`, for the instance `inst` and the keys that hash to `keys`, when it returns `ret`: `keys` is the hash of the hash
`batches` of the names the heap has as a fold's keys, and of `signers`; the child was checked as a fold checks its first; it starts at `pre`; each of its claims is shown, or left; and
the result has the child's root and outputs, with the digest `left` of the claims left. -/
structure ClosingRun (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (pre inst keys : Dg) (ret : Word) (batches signers left : Dg) : Prop where
  both : chain H [batches, signers] = keys ∧ ChainIn H Q Dg.zero [batches, signers]
  named : chain H (blocksAt mem (keysFirst mem 1) (keysCount mem 1).toNat) = batches ∧
    ChainIn H Q Dg.zero (blocksAt mem (keysFirst mem 1) (keysCount mem 1).toNat)
  kid : KidChecked CallOk mem inst batches (keysFirst mem 1) (keysCount mem 1) 0
  starts : (kidAt mem 0).pre = pre
  walked : Walk H Q (ByProof H Q CallOk mem inst) (Traded H Q CallOk mem inst signers) (kidAt mem 0).claims Dg.zero Dg.zero left
  post : recAt mem (mem ret).1 = (kidAt mem 0).post
  outs : (List.range 13).map (spineWord mem (mem ret).2) = (⟨left, (kidAt mem 0).deposits, (kidAt mem 0).exits, (kidAt mem 0).acts⟩ : Ac).words

set_option maxHeartbeats 2000000 in
/-- **What a run of the entry establishes.** Carried are the root before (words 2 to 5), the instance (6 to 9) and, unless it is fixed, the hash of the keys (10 to 13). -/
theorem closingProg_bwp (hs : IsComp H Q sponge) {book : SemBook} {mem : Heap} {V : Nat → Word} {es : ESt} (fixed : Option Dg) :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨2 + Fold.carried fixed⟩ true (3 + Fold.carried fixed) es (closingProg fixed) (fun r _ _ =>
      ∃ batches signers left, ClosingRun H Q (BookSem book mem sponge) mem ((dwAt 2).v V) ((dwAt 6).v V) (fixed.getD ((dwAt 10).v V)) (V r.id) batches signers left) := by
  have hc : 8 ≤ Fold.carried fixed := by unfold Fold.carried; split <;> decide
  have hch : ∀ c, Known H Q book sponge mem c → c.region = BitVec.ofNat 64 chainId → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret :=
    fun c h => h.chained c
  unfold closingProg
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  refine SemBWP.step (keysM_bwp fixed (by omega)) ?_
  intro keys _ _ _ ⟨_, lk, hkeys⟩
  rw [← hkeys]
  bstep zero h0
  bstep bound hb
  have zv : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bstep six b1
  bfrag readD_bwp (by wlt) with signers b2
  bstep eight b3
  bfrag readD_bwp (by wlt) with batches b4
  bfrag chainM_bwp hs _ (by dlt) (by dall) with both b5
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, b6⟩
  have b6 := b6 rfl
  simp only [List.map_cons, List.map_nil, zv] at b5
  refine SemBWP.step (itemsM_bwp (by dlt) (by dlt) (by dlt) chainId _) ?_
  intro kz _ _ _ ⟨_, _, f1, r1, g1, cs1, call1, z1, c1, d1, o1⟩
  obtain ⟨⟨kk1, kk2, _⟩, _⟩ := items_of_chained (hch _ call1 rfl rfl) (z1.trans zv) c1 d1 o1
  bstep kc hkc
  bstep kl hkl
  bstep bd hbd
  refine SemBWP.step (childM_bwp (by omega)) ?_
  intro p _ _ _ ⟨_, _, ev, lt, call, hp⟩
  refine SemBWP.step (keyM_bwp (by omega) (by omega) (by omega) (by omega) (by dlt)) ?_
  intro q _ _ _ ⟨_, _, num, nam, own, hq⟩
  refine SemBWP.step (statementM_bwp (by omega) (by omega)) ?_
  intro st _ _ _ ⟨_, ⟨l1, l2, l3, l4, l5, l6, l7⟩, sat⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  bstep u3 e3
  bstep cc hcc
  bstep cl hcl
  bfrag nextM_bwp (by omega) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) with r walk
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro left _ _ _ ⟨_, ⟨_, _, _, _⟩, hleft⟩
  have hleft : left.v V = recAt mem (V r.id) := hleft rfl
  have hfirst : V kl.1.id = keysFirst mem 1 := by rw [hkl.1]; show (mem (V kc.id)).1 = _; rw [hkc]; rfl
  have hcount : V kl.2.id = keysCount mem 1 := by rw [hkl.2]; show (mem (V kc.id)).2 = _; rw [hkc]; rfl
  have hbase : V bd.1.id = kidBase mem 0 := by rw [hbd.1]; show (mem (V zero.id)).1 = _; rw [h0]; rfl
  have hkey : V bd.2.id = kidKey mem 0 := by rw [hbd.2]; show (mem (V zero.id)).2 = _; rw [h0]; rfl
  have hP : V p.id = kidBase mem 0 + kidOut mem 0 := by rw [hp, hbase]; rfl
  have hS : heapStream mem (V p.id) = kidStream mem 0 := by rw [hP]; rfl
  have hT : heapStream mem (V q.id) = kidTail mem 0 := by rw [hq, hP, hkey]; rfl
  rw [hS, hT] at sat
  rw [hbase] at ev lt call
  rw [hkey, hcount] at num
  rw [hS, hkey, hfirst] at nam
  rw [hS, hkey] at own
  rw [hb, sat.acts] at e3
  have e3 : (kidTail mem 0 (nameWords + outsAt)).toNat < actsBound := e3
  obtain ⟨_, _, _, _⟩ := l6
  obtain ⟨_, _, _, _⟩ := l7
  bfrag allocD_bwp (by dlt) with post h4
  bstep s12 e12
  bstep s11 e11
  bstep s10 e10
  bstep s9 e9
  bstep s8 e8
  bstep s7 e7
  bstep s6 e6
  bstep s5 e5
  bstep s4 e4
  bstep s3 e3'
  bstep s2 e2'
  bstep s1 e1'
  bstep s0 e0
  bstep ret er
  refine .pure fun _ _ _ => ⟨batches.v V, signers.v V, left.v V, ⟨b5.1.symm.trans b6, b5.2⟩, ⟨kk1, kk2⟩, ⟨ev, lt, ?_, num, nam, own, sat.inst.symm.trans e2, e3⟩, sat.pre.symm.trans e1, ?_, ?_, ?_⟩
  · obtain ⟨f₁, f₂, c⟩ := call
    exact ⟨f₁, f₂, c.1⟩
  · rw [zv, sat.claims] at walk
    rw [hleft]; exact walk
  · rw [er]; exact h4.trans sat.post
  · have d : (kidAt mem 0).deposits = st.deposits.v V := sat.deposits.symm
    have x : (kidAt mem 0).exits = st.exits.v V := sat.exits.symm
    have n : (kidAt mem 0).acts = V st.acts.id := sat.acts.symm
    rw [er, d, x, n]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e0, e1', e2', e3', e4, e5, e6, e7, e8,
      e9, e10, e11, e12, h0]
    rfl

/-! ## The book -/

theorem regionC_id {α : SemTy} (id : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α)) : (SemM.regionC id name cost ncarry prog).regionId = id := by
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots id name cost ncarry prog
  rw [e]

theorem entrySrc_id (fixed : Option Dg) : (entrySrc fixed).regionId = entryId := regionC_id ..
theorem chainSrc_id : chainSrc.regionId = chainId := regionC_id ..

theorem closingBook_ids (fixed : Option Dg) : (closingBook fixed).srcs.map (·.regionId) = List.range 15 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  simp only [List.map_cons, List.map_nil, entrySrc_id, chainSrc_id, show leftSrc.regionId = leftId from regionC_id .., show provedSrc.regionId = provedId from regionC_id ..,
    show doneSrc.regionId = doneId from regionC_id .., show tradedSrc.regionId = tradedId from regionC_id ..]
  rfl

/-- The verifier in this book is the one verifier. -/
theorem closingBook_is (fixed : Option Dg) : IsMachine (closingBook fixed) := by
  have key := has_of (closingBook fixed) 15 (by decide) (closingBook_ids fixed)
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

theorem closingBook_small (fixed : Option Dg) : ∀ src ∈ (closingBook fixed).srcs, src.regionId < 2 ^ 64 := fun s hm => by
  have := List.mem_map_of_mem (f := (·.regionId)) hm
  rw [closingBook_ids, List.mem_range] at this
  exact Nat.lt_trans this (by decide)

/-- A region of the book is one of the verifier's nine or of the six here. -/
theorem closingBook_cases {fixed : Option Dg} {src : SemSrc} (h : src ∈ (closingBook fixed).srcs) :
    src.regionId < entryId ∨ src = entrySrc fixed ∨ src = chainSrc ∨ src = leftSrc ∨ src = provedSrc ∨ src = doneSrc ∨ src = tradedSrc := by
  rcases List.mem_append.1 (show src ∈ machineBook.srcs ++ _ from h) with m | m
  · have := List.mem_map_of_mem (f := (·.regionId)) m
    rw [ids] at this
    refine .inl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    unfold entryId; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    exact .inr m

/-- A lane of a claim meets its contract when its program does over its carried wires. -/
theorem lane_meets {fixed : Option Dg} {mem : Heap} {id : Nat} (hid : chainId < id) (name : String) (prog : SemM (W .u64))
    (h : ∀ (V : Nat → Word) (es : ESt), SemBWP mem sponge (Known H Q (closingBook fixed) sponge mem) V ⟨22⟩ true 23 es prog (fun o _ _ => Lane_ H Q (closingBook fixed) sponge mem V (V o.id)))
    (a0 a1 fuelIn : Word) (cs : List Word) (rs : List Reply) (hcs : cs.length = (SemM.regionC id name 1 20 prog).ncarry)
    (hst : (evalSrc (SemM.regionC id name 1 20 prog) a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc (SemM.regionC id name 1 20 prog) a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (Known H Q (closingBook fixed) sponge mem) qr) :
    closingContracts H Q (closingBook fixed) (fun m => BookSem (closingBook fixed) m sponge) (SemM.regionC id name 1 20 prog).regionId mem a0 a1 cs
      (evalSrc (SemM.regionC id name 1 20 prog) a0 a1 fuelIn cs rs).ret := by
  have own : closingContracts H Q (closingBook fixed) (fun m => BookSem (closingBook fixed) m sponge) id = fun mem _ _ cs ret =>
      Rest_ H Q (closingBook fixed) sponge mem (dgAt cs 12) (dgAt cs 16) (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (recAt mem ret) := by
    unfold closingContracts
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  rw [regionC_id, own]
  refine meets_of_bwp (P := fun _ _ cs ret => Rest_ H Q (closingBook fixed) sponge mem (dgAt cs 12) (dgAt cs 16) (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (recAt mem ret)) id name 1 20 prog
    (fun a0 a1 cs _ V es₁ _ _ hv => ?_) a0 a1 fuelIn cs rs hcs hst hlog
  have at_ : ∀ j (_ : j + 3 < 20), DW.v V (dwAt (2 + j)) = dgAt cs j := fun j hj => Dg.ext (hv j (by omega)) (hv (j + 1) (by omega)) (hv (j + 2) (by omega)) (hv (j + 3) (by omega))
  rw [← at_ 0 (by decide), ← at_ 4 (by decide), ← at_ 8 (by decide), ← at_ 12 (by decide), ← at_ 16 (by decide)]
  exact h V es₁

/-- **Every record that derives in the book meets its region's contract.** -/
theorem closingBook_known (hs : IsComp H Q sponge) (fixed : Option Dg) (mem : Heap) (r : SRec) (hder : BookSem (closingBook fixed) mem sponge r) :
    Known H Q (closingBook fixed) sponge mem r := by
  refine ⟨hder, records_meet _ (closingBook_small fixed) _ mem (fun src hsrc a0 a1 fuelIn cs rs hcs hst hlog => ?_) r hder⟩
  rcases closingBook_cases hsrc with low | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [contracts_low (Nat.lt_of_lt_of_le low (by decide))]; trivial
  · rw [entrySrc_id, contracts_low (by decide)]; trivial
  · have c := chain_region (chain := chainId) hs (closingBook fixed) (by decide) mem a0 a1 fuelIn cs rs hcs hst fun qr m => ⟨(hlog qr m).1, fun c e st => by
      have h := ((hlog qr m).2 c e).2 st
      unfold foldContracts
      split
      · rename_i q
        rw [q, contracts_chain] at h; exact h
      · trivial⟩
    have own : foldContracts H Q (closingBook fixed) chainId chainId = Chained H Q := by unfold foldContracts; rw [ite_eq_left rfl]
    rw [regionC_id, own] at c
    rw [chainSrc_id, contracts_chain]
    exact c
  · exact lane_meets (by decide) _ _ (fun _ _ => left_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (by decide) _ _ (fun _ _ => proved_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (by decide) _ _ (fun _ _ => done_bwp) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (by decide) _ _ (fun _ _ => traded_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog

/-- **What a proof of a run of the emitted book says** (`ClosingRun`), for a record of its entry that derives in the book's semantics with status `0`, carrying the
root before, the instance and, unless it is fixed, the hash of the keys. -/
theorem closingBook_run (hs : IsComp H Q sponge) (fixed : Option Dg) (mem : Heap) (r : SRec) (hder : BookSem (closingBook fixed) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 entryId) (hst : r.status = 0#64) :
    ∃ batches signers left, ClosingRun H Q (BookSem (closingBook fixed) mem sponge) mem (dgAt r.carry 0) (dgAt r.carry 4) (keysOf fixed r.carry) r.ret batches signers left := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = entryId := by
      have e := congrArg BitVec.toNat (hid.trans hreg)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (closingBook_small fixed src hsrc), Nat.mod_eq_of_lt (by decide)] at e
    have hsrc' : src = entrySrc fixed := has_of (closingBook fixed) 15 (by decide) (closingBook_ids fixed) entryId (entrySrc fixed) rfl src hsrc (by rw [hz])
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc (entrySrc fixed) r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sponge (Known H Q (closingBook fixed) sponge mem) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc => closingBook_known hs fixed mem c (hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩))⟩
    have key := meets_of_bwp (P := fun _ _ cs ret => ∃ batches signers left, ClosingRun H Q (BookSem (closingBook fixed) mem sponge) mem (dgAt cs 0) (dgAt cs 4) (keysOf fixed cs) ret batches signers left)
      entryId "ssq_closing" 1 (Fold.carried fixed) (closingProg fixed) (fun a0 a1 cs _ V es₁ _ _ hvc => by
        have hd : ∀ j (_ : j + 3 < Fold.carried fixed), DW.v V (dwAt (2 + j)) = dgAt cs j := fun j hj =>
          Dg.ext (hvc j (by omega)) (hvc (j + 1) (by omega)) (hvc (j + 2) (by omega)) (hvc (j + 3) (by omega))
        have hc : 8 ≤ Fold.carried fixed := by unfold Fold.carried; split <;> decide
        have hk : fixed.getD (DW.v V (dwAt 10)) = keysOf fixed cs := by
          cases fixed with
          | none => exact hd 8 (by decide)
          | some d => rfl
        rw [← hd 0 (by omega), ← hd 4 (by omega), ← hk]
        exact closingProg_bwp hs fixed)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
    rw [← hret]
    exact key

/-- **A checked part of the heap holds a proof of the shape its name names.** Let `D` be the descriptor of a child `c`, and `name` its name. Then either
the run read other words of that name, which are given; or the part holds the streams of a proof of the shape `c`, whose statement is what the run read. -/
theorem checked_proof (fixed : Option Dg) {mem : Heap} {dom : UInt8} {base : Word} {name : Dg}
    (h : Checked (BookSem (closingBook fixed) mem (realSponge 12 dom)) mem base name) (D : List Word) (c : Child) (hD : describes D c = true)
    (hname : name = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → outOf mem base (nameWords + j) = S 0 w :=
  called_proof (closingBook_is fixed) h.even h.low h.call (h.name.trans hname) c hD

/-! ## What it means for the ledger -/

/-- The statement of a batch closed over some of its claims: the book runs from `pre` to `post`; each claim the run leaves is one that `By` has or is in the digest of
those left; and the other outputs are the run's. -/
def ClosedBy (H : Comp) (Q : Asked) (By : Dg → Prop) (inst pre post : Dg) (outs : List Word) : Prop :=
  ∃ (x : Left) (l : List (Dg × Bool)), BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧ l.map (·.1) = x.claims ∧ (∀ y, (y, true) ∈ l → By y) ∧
    ChainIn H Q Dg.zero (kept l) ∧ outs = ({ zeroAc.after H x with claims := chain H (kept l) } : Ac).words

/-- **A closing states a step whose claims are shown, but for those it leaves**: with the child's statement that of a run of the step book, which the soundness of the
child's proof gives (`Fold.kid_proof` says of which shape it is) and `Fold.proved_is_run` where the child is a fold. `one` and `some_` say what the proofs that show claims are taken to
show (`ByProof.shown`, `Traded.shown`). -/
theorem closing_is_closed (nb : ¬ Book.Broken H Q) {C : SRec → Prop} {mem : Heap} {pre inst keys batches signers left : Dg} {r : Word}
    (run : ClosingRun H Q C mem pre inst keys r batches signers left) (child : IsRun H Q inst (kidAt mem 0).pre (kidAt mem 0).post (kidAt mem 0).outs) {By : Dg → Prop}
    (one : ∀ y, ByProof H Q C mem inst y → By y)
    (some_ : ∀ x x', Traded H Q C mem inst signers x x' → ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, By y) :
    ClosedBy H Q By inst pre (recAt mem (mem r).1) ((List.range 13).map (spineWord mem (mem r).2)) := by
  obtain ⟨x, step, xin, xo⟩ := child
  obtain ⟨o0, o1, o2, o3⟩ := outs_eq xo
  obtain ⟨l, by_, hc, e, hk, o⟩ := run.walked.walked one some_
  have ec : l.map (·.1) = x.claims := chain_eq nb hc xin.claims (e.trans o1.symm)
  refine ⟨x, l, ?_, xin, ec, by_, hk, ?_⟩
  · rw [run.post, ← run.starts]; exact step
  · rw [run.outs, ← o0, ← o2, ← o3, o]
    simp [Ac.after, zeroAc, chain]

/-- A claim that is not left was shown. -/
theorem shown_or_kept {l : List (Dg × Bool)} {y : Dg} (h : y ∈ l.map (·.1)) : (y, true) ∈ l ∨ y ∈ kept l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨z, b⟩ := a
    rcases List.mem_cons.1 h with rfl | h
    · cases b
      · exact .inr List.mem_cons_self
      · exact .inl List.mem_cons_self
    · rcases ih h with m | m
      · exact .inl (List.mem_cons_of_mem _ m)
      · cases b
        · exact .inr (List.mem_cons_of_mem _ m)
        · exact .inr m

/-- **A closed batch settles.** Its receiver compares the outputs with `n` actions, the claims `cl` it checked itself, the deposits `ds` it made and the exits `es`
it is asked to pay. Some `n` actions of the kernel then take the state under `pre` to one under `post`, or the blocks are broken. -/
theorem closing_settles {E : Type} [Nonempty E] {cfg : Config} {be : Backend E} (bc : BookCfg H Q cfg) {By : Dg → Prop} {pre inst post : Dg} (sigs : TakesSigs H Q be inst)
    (takes : ∀ y, By y → Held H Q be inst y) {n : Word} {cl : List Dg} {ds es : List Crossing} (hc : ChainIn H Q Dg.zero cl) (held : ∀ y ∈ cl, Held H Q be inst y)
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (h : ClosedBy H Q By inst pre post (n :: ((chain H cl).words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Book.Broken H Q ∨ ∃ (acts : List (Action E)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
      rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => (native, e.n.toNat) := by
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  obtain ⟨x, l, step, hin, el, by_, hk, outs⟩ := h
  have o := outs.symm
  simp only [Ac.words, List.cons.injEq] at o
  obtain ⟨o₀, o⟩ := o
  obtain ⟨o₁, o⟩ := List.append_inj o rfl
  obtain ⟨o₂, o₃⟩ := List.append_inj o rfl
  have k0 : kept l = cl := chain_eq nb hk hc (dg_of_words o₁)
  have d0 := inBlocks_inj (chain_eq nb hin.deposits hd (dg_of_words o₂))
  have e0 := outBlocks_inj (chain_eq nb hin.exits he (dg_of_words o₃))
  have n0 : w64 x.acts = n := by rw [← o₀]; simp [Ac.after, zeroAc]
  have all : ∀ y ∈ x.claims, Held H Q be inst y := fun y m => by
    rcases shown_or_kept (el ▸ m) with m | m
    · exact takes y (by_ y m)
    · exact held y (k0 ▸ m)
  refine (step_refines bc sigs step all g w ri e (by rw [d0]; exact nd)).imp id ?_
  rintro ⟨acts, s', run, g', w', r', e', len, ex⟩
  exact ⟨acts, s', run, g', w', r', e', by rw [len]; exact n0, by rw [ex, e0]⟩

/-! ## The verifiers that such a proof stands for

`Says name S`: a proof whose descriptor has the name `name` states the words `S`, and what it states is so. For a venue's book it is that the book took the orders that its
outputs name (`ProofFission.Book.Accepted`), and for the orders' book that they were signed (`OrdersSaid`). -/

/-- A leg under a key that is a program: something is so (`Says`) under one of the key's names whose statement `S` makes the leg. -/
def ProvenBy (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (S : Nat → Word) (vk : Dg) (before com : Dg) (d0 a d1 : Word) : Prop :=
  ∃ (l : List Dg) (terms name : Dg), vk = provenKey H (chain H l) terms a ∧ ChainIn H Q (provenHead a) (provenBlocks (chain H l) terms) ∧
    ChainIn H Q Dg.zero l ∧ name ∈ l ∧ Says name S ∧ Gains S before com terms d0 d1

/-- What the statement `S` of the orders' book says, by its words. -/
def OrdersSay (H : Comp) (Q : Asked) (S : Nat → Word) : Prop :=
  OrdersSaid H Q (dgS S (nameWords + instAt)) (dgS S (nameWords + preAt)) (dgS S (nameWords + settledAt)) ((List.range 14).map fun i => S (nameWords + (outsAt + i)))

/-- **An order that a market filled**: the leg is of the good order `o` of the account's owner on the account `market`, and is one of the orders `all`; and what a proof states under the key of that
account's leg has all of them, each with what it was paid. So what the owner is paid is what the market's program says. -/
def Ordered (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst : Dg) (vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  ∃ (o : Filled) (all : List Filled) (market : Dg) (S : Nat → Word) (mk mb mc : Dg) (m0 m1 : Word), o ∈ all ∧ o.Good H Q inst market a ∧
    (vk = o.vk ∧ key = o.key ∧ before = o.com ∧ com = o.com ∧ d0 = o.lamports ∧ d1 = o.tokens ∧ nonce = o.nonce ∧ slot = o.slot) ∧
    ProvenBy H Q Says S mk mb mc m0 a m1 ∧ S (nameWords + outsAt) = w64 all.length ∧ dgS S (nameWords + (outsAt + 3)) = chain H (all.map Filled.slip) ∧
    ChainIn H Q Dg.zero (all.map Filled.slip)

/-- A leg that is shown: by a proof, or as an order that a market filled. -/
def Proven (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  (∃ S, ProvenBy H Q Says S vk before com d0 a d1) ∨ Ordered H Q Says inst vk key before com d0 a d1 nonce slot

/-- The claim `y` is a leg that is `Proven`. -/
def Shown_ (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst y : Dg) : Prop :=
  ∃ (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word), y = chain H (legOf tx key com d0 a d1 before vk inst nonce slot) ∧
    ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before vk inst nonce slot) ∧ Proven H Q Says inst vk key before com d0 a d1 nonce slot

theorem ByProof.shown {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base)) {inst y : Dg}
    (h : ByProof H Q C mem inst y) : Shown_ H Q Says inst y := by
  obtain ⟨tx, key, a, S, com, d0, d1, before, nonce, slot, l, terms, base, name, e, h₁, h₂, h₃, m, c, rfl, g⟩ := h
  exact ⟨tx, key, com, d0, a, d1, before, _, nonce, slot, e, h₁, .inl ⟨_, l, terms, name, rfl, h₂, h₃, m, sound base name c, g⟩⟩

/-- **A stretch of claims that two proofs show is of legs that are shown**: the orders' and the market's. `signed`: what the proofs under the names `signers` state is that orders were signed. -/
theorem Traded.shown (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns) (signed : ∀ name ∈ ns, ∀ S, Says name S → OrdersSay H Q S) {inst x x' : Dg} (h : Traded H Q C mem inst (chain H ns) x x') :
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, Shown_ H Q Says inst y := by
  obtain ⟨ns', name, base, mid, y, tx, key, a, count, slips, S, en, hns', m, chk, st, leg, hcount, hslips, q, ex⟩ := h
  obtain rfl : ns' = ns := chain_eq nb hns' hns en
  obtain ⟨tx', market, asset, l, _, good, legs, c1, e1, c2, outs⟩ := signed name m _ (sound base name chk)
  rw [st.inst] at good legs c1 e1
  rw [st.acc] at c1 e1
  rw [st.mid] at e1
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at outs
  obtain ⟨o0, t0, t1, t2, t3, m0, m1, m2, m3, as, s0, s1, s2, s3⟩ := outs
  have etx : tx = tx' := st.tx.symm.trans (Dg.ext t0 t1 t2 t3)
  have ekey : key = market := st.market.symm.trans (Dg.ext m0 m1 m2 m3)
  have ea : a = asset := st.asset.symm.trans as
  have eslips : slips = chain H (l.map Filled.slip) := st.slips.symm.trans (Dg.ext s0 s1 s2 s3)
  have ecount : count = w64 l.length := st.count.symm.trans o0
  subst etx ekey ea
  have by_ : ByProof H Q C mem inst y := ⟨_, _, _, _, leg⟩
  obtain ⟨com, d0, d1, before, nonce, slot, names, terms, base', name', _, _, k₂, k₃, m', c', rfl, g⟩ := leg
  refine ⟨(l.map fun o => chain H (o.leg tx inst a)) ++ [y], ChainIn.append.2 ⟨c1, by rw [← e1]; exact ⟨q, trivial⟩⟩, by rw [chainFrom_append, ← e1]; exact ex.symm, fun z hz => ?_⟩
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hz
    exact ⟨tx, o.key, o.com, o.lamports, a, o.tokens, o.com, o.vk, o.nonce, o.slot, rfl, legs o ho, .inr ⟨o, l, key, _, _, before, com, d0, d1, ho, good o ho,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨names, terms, name', rfl, k₂, k₃, m', sound base' name' c', g⟩, hcount.trans ecount, hslips.trans eslips, c2⟩⟩
  · rw [List.mem_singleton.1 hz]
    exact by_.shown sound

/-- The verifiers take a leg that is `Proven`. -/
def TakesProofs {E : Type} (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (be : Backend E) (inst : Dg) : Prop :=
  ∀ (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word), Proven H Q Says inst vk key before com d0 a d1 nonce slot →
    ∃ p, be.leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) p = true

/-- A claim that is shown holds, for verifiers that take such legs. -/
theorem Shown_.held {E : Type} {be : Backend E} {Says : Dg → (Nat → Word) → Prop} {inst y : Dg} (takes : TakesProofs H Q Says be inst) (h : Shown_ H Q Says inst y) : Held H Q be inst y := by
  obtain ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, e, h₁, pr⟩ := h
  obtain ⟨p, ok⟩ := takes tx key com d0 a d1 before vk nonce slot pr
  exact ⟨_, .leg tx key com d0 a d1 before vk nonce slot p ok, h₁, e.symm⟩

open Classical in
/-- **The verifiers a batch closed over every claim stands for**: a leg that the account's key signs with a one-time signature, or that is `Proven`; a change of key that
the present key signs. No evidence of a Solana account's change is good, and no floor. -/
noncomputable def provenBackend (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : Backend Unit where
  builtin _ _ := false
  bytecode _ _ := false
  ordered _ _ := false
  leg vk st _ := decide (∃ (tx key com : Dg) (d0 a d1 : Word) (before v : Dg) (nonce slot : Word), vk = wide v ∧
    st = legSt tx key com d0 a d1 before nonce slot ∧ ((∃ ps path, SigOk H Q v nonce.toNat (chain H (legOf tx key com d0 a d1 before v inst nonce slot)) ps path) ∨
      Proven H Q Says inst v key before com d0 a d1 nonce slot))
  handover vk u key n next _ := decide (∃ (v k x : Dg) (m : Word) (ps : Sig) (path : List Dg), vk = wide v ∧ key = wide k ∧ next = wide x ∧ n = m.toNat ∧
    u = wide (chain H (handoverOf k x m)) ∧ SigOk H Q v m.toNat (chain H (changeOf H v k x m inst)) ps path)
  floor _ _ _ := false

theorem provenBackend_sigs (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : TakesSigs H Q (provenBackend H Q Says inst) inst where
  leg tx key com d0 a d1 before vk nonce slot ps path _ h :=
    ⟨(), by classical exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, .inl ⟨ps, path, h⟩⟩⟩
  change vk key next n ps path _ _ h := ⟨(), by classical exact decide_eq_true ⟨vk, key, next, n, ps, path, rfl, rfl, rfl, rfl, rfl, h⟩⟩

theorem provenBackend_proofs (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : TakesProofs H Q Says (provenBackend H Q Says inst) inst :=
  fun tx key com d0 a d1 before vk nonce slot h =>
    ⟨(), by classical exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, .inr h⟩⟩

/-- **One proof settles a batch whose accounts are under signatures and programs.** Its receiver holds the proof's outputs, in which the digest of the claims is of nothing, and the
entries and exits it told itself; and it knows the keys, the hash of the names `ns` of the orders' proofs among them. The state goes where the kernel's own actions take it
under `provenBackend`: an account moves by its key's one-time signature, or by its order as a market filled it, or as a proof of the program that its key names states. The receiver holds
no proof but this one, and hears of no claim. `sound` is what the soundness of the proofs checked inside gives, and `signed` what it gives of the orders' book (`ordersBook_semantics`). -/
theorem closing_settles_alone {cfg : Config} (bc : BookCfg H Q cfg) {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} {pre inst batches left : Dg} {ns : List Dg} {r n : Word}
    {ds es : List Crossing} (hns : ChainIn H Q Dg.zero ns) (keys : ChainIn H Q Dg.zero [batches, chain H ns])
    (run : ∃ b s, ClosingRun H Q C mem pre inst (chain H [batches, chain H ns]) r b s left) (child : IsRun H Q inst (kidAt mem 0).pre (kidAt mem 0).post (kidAt mem 0).outs)
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base)) (signed : ∀ name ∈ ns, ∀ S, Says name S → OrdersSay H Q S)
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (outs : (List.range 13).map (spineWord mem (mem r).2) = n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Book.Broken H Q ∨ ∃ (acts : List (Action Unit)) (s' : L2State), applyAll cfg (provenBackend H Q Says inst) s acts = some s' ∧
      rootOf H s' = recAt mem (mem r).1 ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => (native, e.n.toNat) := by
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  obtain ⟨b, sg, run⟩ := run
  have two := chain_eq nb run.both.2 keys run.both.1
  simp only [List.cons.injEq, and_true] at two
  obtain ⟨_, rfl⟩ := two
  have h := closing_is_closed nb run child (fun _ => ByProof.shown sound) (fun _ _ => Traded.shown nb sound hns signed)
  rw [outs] at h
  refine (closing_settles (cl := []) bc (provenBackend_sigs Says inst) (fun _ m => m.held (provenBackend_proofs Says inst)) trivial (fun _ m => absurd m List.not_mem_nil)
    hd he h g w ri e nd).imp id ?_
  rintro ⟨acts, s', run, _, _, _, e', len, ex⟩
  exact ⟨acts, s', run, e', len, ex⟩

#assert_std_axioms Walk.walked mem_blocksAt records_meet meets_of_bwp nextM_bwp left_bwp namedM_bwp takenM_bwp legM_bwp proved_bwp traded_bwp done_bwp closingProg_bwp closingBook_is
  closingBook_known closingBook_run checked_proof closing_is_closed closing_settles ByProof.shown Traded.shown Shown_.held provenBackend_sigs provenBackend_proofs closing_settles_alone

end PanZk.Zkvm.SolanaSquared.Closing
