-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookSharedVM

/-!
# The shared book's authenticated storage

A path proof is local. Here it is interpreted against the account's
entire opening. The only hash premise is the usual one on the blocks
actually used to construct and to update the opening. Forks remember both
best prices, and every leaf remembers its owner and posting nonce.
-/
namespace PanZk.Zkvm.ProofFission.Lob.Shared
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

structure Receipt where
  owner : Dg
  once : Word
  order : SlotW

def receipt (who : Dg) (once : Word) (s : SlotW) : Receipt :=
  ⟨if s.maker ≠ 0#64 then who else Dg.zero, if s.maker ≠ 0#64 then once else 0#64,s⟩

inductive KnownTree (H : Comp) (Q : Asked) : Nat → Node → List Receipt → Prop
  | leaf {who once s} (q : LeafIn Q who s) :
    KnownTree H Q 0 (leafOf H who once s) [receipt who once s]
  | fork {k a b xs ys} (l : KnownTree H Q k a xs) (r : KnownTree H Q k b ys)
      (q : Joined H Q false a b) : KnownTree H Q (k+1) (parent H false a b) (xs ++ ys)

variable {H : Comp} {Q : Asked} {k : Nat} {a b : Node} {xs ys : List Receipt}

theorem KnownTree.size (h : KnownTree H Q k a xs) : xs.length = 2^k := by
  induction h with
  | leaf => rfl
  | fork _ _ _ l r => rw [List.length_append,l,r,Nat.pow_succ,Nat.mul_two]

private theorem best_comm (u v : Dg) : bestOf u v = bestOf v u := by
  apply Dg.ext <;> simp only [bestOf,prior,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,← BitVec.toNat_inj]
    <;> split <;> split <;> omega

private theorem right_eq (H : Comp) (u v : Node) :
    parent H true u v = parent H false v u := by
  simp only [parent,pair,ite_true,Bool.false_eq_true,ite_false,best_comm u.best v.best]

private theorem flip {u v : Node} (q : Joined H Q true u v) : Joined H Q false v u :=
  ⟨q.2.1,q.1,q.2.2⟩

private theorem fork_inj (nb : ¬ Broken H Q) {c d : Node}
    (p : Joined H Q false a b) (q : Joined H Q false c d)
    (e : parent H false a b = parent H false c d) : a = c ∧ b = d := by
  obtain ⟨ao,bo⟩ := block_inj nb p.2.2.1 q.2.2.1 (congrArg Node.orders e)
  obtain ⟨af,bf⟩ := block_inj nb p.2.2.2 q.2.2.2 (congrArg Node.fills e)
  obtain ⟨am,ax⟩ := block_inj nb p.1 q.1 ao
  obtain ⟨bm,bx⟩ := block_inj nb p.2.1 q.2.1 bo
  cases a; cases b; cases c; cases d
  simp_all only [and_self]

private theorem split_fork (nb : ¬ Broken H Q) (q : Joined H Q false a b)
    (h : KnownTree H Q (k+1) (parent H false a b) xs) :
    ∃ l r, xs = l ++ r ∧ KnownTree H Q k a l ∧ KnownTree H Q k b r := by
  generalize e : parent H false a b = n at h
  cases h with
  | fork l r made =>
    obtain ⟨rfl,rfl⟩ := fork_inj nb q made e
    exact ⟨_,_,rfl,l,r⟩

/-- A context is a prefix and a suffix of untouched receipts. This form
does not need a numeric location supplied by a maker or taker. -/
theorem open_path (nb : ¬ Broken H Q) : ∀ (l : List (Bool × Node)) {k a xs},
    ClimbIn H Q l a → KnownTree H Q (k + l.length) (climb H l a) xs →
    ∃ left mid right, xs = left ++ mid ++ right ∧ KnownTree H Q k a mid ∧
      ∀ b ys, ClimbIn H Q l b → KnownTree H Q k b ys →
        KnownTree H Q (k + l.length) (climb H l b) (left ++ ys ++ right)
  | [], k, a, xs, _, h => by
    refine ⟨[],xs,[],by simp,h,fun b ys _ g => ?_⟩
    simpa [climb] using g
  | (side,s)::l, k, a, xs, seen, h => by
    obtain ⟨q,tail⟩ := seen
    have h' : KnownTree H Q (k+1+l.length) (climb H l (parent H side a s)) xs := by
      rw [show k+1+l.length = k+((side,s)::l).length by simp; omega]
      exact h
    obtain ⟨p,m,t,eq,hm,put⟩ := open_path nb l tail h'
    cases side
    · obtain ⟨u,v,rfl,lu,rv⟩ := split_fork nb q hm
      refine ⟨p,u,v ++ t,by simp [eq,List.append_assoc],lu,fun b ys seen' bys => ?_⟩
      obtain ⟨q',tail'⟩ := seen'
      have w := put _ _ tail' (.fork bys rv q')
      rw [show k+1+l.length = k+((false,s)::l).length by simp; omega] at w
      simpa only [climb,List.append_assoc] using w
    · rw [right_eq] at hm
      obtain ⟨u,v,rfl,lu,rv⟩ := split_fork nb (flip q) hm
      refine ⟨p ++ u,v,t,by simp [eq,List.append_assoc],rv,fun b ys seen' bys => ?_⟩
      obtain ⟨q',tail'⟩ := seen'
      rw [right_eq] at tail'
      have w := put _ _ tail' (.fork lu bys (flip q'))
      rw [show k+1+l.length = k+((true,s)::l).length by simp; omega] at w
      simpa only [climb,right_eq,List.append_assoc] using w

theorem leaf_unique (nb : ¬ Broken H Q) {who once s} (q : LeafIn Q who s)
    (h : KnownTree H Q 0 (leafOf H who once s) xs) : xs = [receipt who once s] := by
  generalize e : leafOf H who once s = n at h
  cases h with
  | @leaf who' once' s' q' =>
    have ord := congrArg Node.orders e
    have fill := congrArg Node.fills e
    obtain ⟨owner,rest⟩ := block_inj nb q q' ord
    have slot : s = s' := SlotW.ext (congrArg Dg.a rest) (congrArg Dg.b rest)
      (congrArg Dg.c rest) (congrArg Dg.d rest) (congrArg Dg.a fill)
    have salt : (if s.maker ≠ 0#64 then once else 0#64) =
        (if s'.maker ≠ 0#64 then once' else 0#64) := congrArg Dg.b fill
    unfold receipt
    rw [owner,salt,slot]

/-- Every active edit writes precisely one leaf of the known book. The
maker's address and original nonce persist on a fill. Both roots and the
two best prices are recomputed up to the top. -/
theorem edit_full (nb : ¬ Broken H Q) {actor x y : Dg} {once : Word} {s t : SlotW}
    (e : Edit H Q actor x y once a s t b) (known : KnownTree H Q depth a xs)
    (used : s.maker ≠ 0#64 ∨ t.maker ≠ 0#64) :
    ∃ (owner : Dg) (nonce : Word) (p r : List Receipt),
      xs = p ++ [receipt owner nonce s] ++ r ∧
      KnownTree H Q depth b (p ++ [receipt owner nonce t] ++ r) ∧
      (isQuote x.a = true → owner = actor ∧ (if t.maker ≠ 0#64 then t.maker else s.maker) = y.a) ∧
      (isQuote x.a = false →
        (s.price ^^^ maskOf (x.a.getLsbD 0)) = (if x.a.getLsbD 0 then a.best.c else a.best.a) ∧
        s.key = (if x.a.getLsbD 0 then a.best.d else a.best.b)) := by
  obtain ⟨who,n,l,len,qs,qt,cs,ct,path,hit,auth,num,_⟩ := e
  have live : (decide (s.maker ≠ 0#64) || decide (t.maker ≠ 0#64)) = true := by simpa using used
  rw [ite_eq_left live] at path
  obtain ⟨rfl,rfl⟩ := path
  rw [← len,← Nat.zero_add l.length] at known
  obtain ⟨p,m,r,eq,mid,put⟩ := open_path nb l cs known
  rw [leaf_unique nb qs mid] at eq
  have wrote := put _ _ ct (.leaf qt)
  rw [Nat.zero_add,len] at wrote
  refine ⟨who,n,p,r,eq,wrote,fun mk => ?_,fun tak => ?_⟩
  · exact ⟨auth (by rw [mk,live]; rfl),by simpa using congrArg Dg.b (num (by rw [mk,live]; rfl))⟩
  · have v := hit (by rw [tak,live]; rfl)
    exact ⟨congrArg Dg.a v,congrArg Dg.b v⟩

#assert_std_axioms KnownTree.size open_path leaf_unique edit_full


/-- A pair of 64-bit words is compared lexicographically. -/
abbrev Rank := Word × Word

def rank (sell : Bool) (d : Dg) : Rank := if sell then (d.c,d.d) else (d.a,d.b)
def score (sell : Bool) (s : SlotW) : Rank := (s.price ^^^ maskOf sell,s.key)
def wins (p q : Rank) := prior p.1 p.2 q.1 q.2
def minRank (p q : Rank) := if wins p q then p else q

private theorem wins_trans {x y z : Rank} (h : wins x y = false) (i : wins y z = false) :
    wins x z = false := by
  simp only [wins,prior,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,← BitVec.toNat_inj] at *
  omega

private theorem wins_self (x : Rank) : wins x x = false := by simp [wins,prior]

private theorem wins_reverse {x y : Rank} (h : wins x y = true) : wins y x = false := by
  simp only [wins,prior,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,← BitVec.toNat_inj] at *
  omega

theorem parent_rank (H : Comp) (r sell : Bool) (a b : Node) :
    rank sell (parent H r a b).best = minRank (rank sell a.best) (rank sell b.best) := by
  cases sell <;> simp only [parent,bestOf,rank,minRank,wins,Bool.false_eq_true,ite_false,ite_true]
    <;> split <;> rfl

private theorem leaf_rank {s : SlotW} {sell : Bool} (owner : Dg) (once : Word) (H : Comp)
    (hit : s.slot.meets sell = true) :
    rank sell (leafOf H owner once s).best = score sell s := by
  have nz : s.qty ≠ 0#64 := by
    intro z
    have bad := meets_qty hit
    exact bad (by simp [SlotW.slot,z])
  have side := meets_side hit
  unfold leafOf rank score
  simp only [ite_eq_left nz,side]
  cases sell
  · simp only [Bool.not_false,Bool.false_eq_true,ite_false,ite_true,maskOf,BitVec.xor_zero]
  · simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true,maskOf,BitVec.xor_allOnes]

/-- Every sibling summary is the best of all of its leaves. In particular
an authenticated quote equal to the root rank cannot pass a better order. -/
theorem KnownTree.no_earlier (tree : KnownTree H Q k a xs) (sell : Bool) :
    ∀ r ∈ xs, r.order.slot.meets sell = true → wins (score sell r.order) (rank sell a.best) = false := by
  induction tree with
  | @leaf who once s _ =>
    intro r m live
    obtain rfl := List.mem_singleton.mp m
    rw [leaf_rank who once H (s := s) live]
    exact wins_self _
  | @fork n l r X Y hl hr q ihl ihr =>
    intro u hu live
    rw [parent_rank,minRank]
    rcases List.mem_append.mp hu with m | m
    · split
      · exact ihl u m live
      · rename_i w
        exact wins_trans (ihl u m live) (Bool.eq_false_iff.mpr w)
    · split
      · rename_i w
        exact wins_trans (ihr u m live) (wins_reverse w)
      · exact ihr u m live

theorem KnownTree.priority (tree : KnownTree H Q k a xs) {sell : Bool} {s : SlotW}
    (hit : s.slot.meets sell = true) (best : score sell s = rank sell a.best) :
    ∀ r ∈ xs, r.order.slot.meets sell = true → r.order.slot.before sell s.slot = false := by
  intro r m live
  have e := tree.no_earlier sell r m live
  rw [← best] at e
  rw [← before_words live hit]
  exact e

def emptySlot : SlotW := ⟨0#64,0#64,0#64,0#64,0#64⟩
def vacant (H : Comp) : Nat → Node
  | 0 => leafOf H Dg.zero 0#64 emptySlot
  | n+1 => parent H false (vacant H n) (vacant H n)

theorem known_empty (leaf : LeafIn Q Dg.zero emptySlot)
    (forks : ∀ i < k, Joined H Q false (vacant H i) (vacant H i)) :
    KnownTree H Q k (vacant H k) (List.replicate (2^k) (receipt Dg.zero 0#64 emptySlot)) := by
  induction k with
  | zero => exact .leaf leaf
  | succ n ih =>
    have h := ih (fun i hi => forks i (by omega))
    have plus (m n : Nat) (v : Receipt) : List.replicate (m+n) v = List.replicate m v ++ List.replicate n v := by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]
    rw [Nat.pow_succ,Nat.mul_two,plus]
    exact .fork h h (forks n (by omega))

theorem KnownTree.determined (nb : ¬ Broken H Q) (l : KnownTree H Q k a xs)
    (r : KnownTree H Q k a ys) : xs = ys := by
  induction l generalizing ys with
  | leaf q => exact (leaf_unique nb q r).symm
  | fork _ _ made ih₁ ih₂ =>
    obtain ⟨u,v,rfl,hu,hv⟩ := split_fork nb made r
    rw [ih₁ hu,ih₂ hv]

def Change (actor x y : Dg) (xs : List Receipt) (s t : SlotW) (ys : List Receipt) : Prop :=
  ((s = t ∧ xs = ys) ∨
        ∃ who nonce p r, xs = p ++ [receipt who nonce s] ++ r ∧ ys = p ++ [receipt who nonce t] ++ r ∧
          (isQuote x.a = true → who = actor ∧ (if t.maker ≠ 0#64 then t.maker else s.maker) = y.a) ∧
          (isQuote x.a = false → s.slot.meets (x.a.getLsbD 0) = true ∧
            ∀ other ∈ xs, other.order.slot.meets (x.a.getLsbD 0) = true →
              other.order.slot.before (x.a.getLsbD 0) s.slot = false))

theorem edit_carries_tree (nb : ¬ Broken H Q) {actor x y : Dg} {once : Word} {s t : SlotW}
    (e : Edit H Q actor x y once a s t b) (known : KnownTree H Q depth a xs) :
    ∃ ys, KnownTree H Q depth b ys ∧
      Change actor x y xs s t ys := by
  unfold Change
  by_cases used : s.maker ≠ 0#64 ∨ t.maker ≠ 0#64
  · obtain ⟨who,nonce,p,r,at_,out,own,best⟩ := edit_full nb e known used
    refine ⟨_,out,.inr ⟨who,nonce,p,r,at_,rfl,own,fun tak => ?_⟩⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := e
    have live : (decide (s.maker ≠ 0#64) || decide (t.maker ≠ 0#64)) = true := by simpa using used
    have mask := congrArg Dg.c (hit (by rw [tak,live]; rfl))
    have bits := congrArg (fun w : Word => w.getLsbD 0) mask
    have good : s.slot.meets (x.a.getLsbD 0) = true := by
      dsimp only at bits
      rw [maskOf_getLsbD_zero,show maxW.getLsbD 0 = true by decide] at bits
      rw [Bool.and_eq_true] at bits
      obtain ⟨side,qty⟩ := bits
      rw [Slot.meets,Bool.and_eq_true]
      exact ⟨decide_eq_true (fun z => (of_decide_eq_true qty) (BitVec.eq_of_toNat_eq z)),side⟩
    have same : score (x.a.getLsbD 0) s = rank (x.a.getLsbD 0) a.best := by
      obtain ⟨e₁,e₂⟩ := best tak
      unfold score rank
      rw [e₁,e₂]
      split <;> rfl
    exact ⟨good,known.priority good same⟩
  · obtain ⟨_,_,_,_,_,_,_,_,path,_,_,_,_,ps,pt⟩ := e
    have off : s.maker = 0#64 ∧ t.maker = 0#64 := by simpa using used
    simp only [off.1,off.2,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.false_eq_true,ite_false] at path
    rw [path]
    have pad : (!(decide (s.maker ≠ 0#64) || decide (t.maker ≠ 0#64))) = true := by simp [off.1,off.2]
    have eq := (ps pad).trans (pt pad).symm
    have same : s = t := SlotW.ext (off.1.trans off.2.symm) (congrArg Dg.a eq) (congrArg Dg.b eq)
      (congrArg Dg.c eq) (congrArg Dg.d eq)
    exact ⟨_,known,.inl ⟨same,rfl⟩⟩

#assert_std_axioms parent_rank KnownTree.no_earlier KnownTree.priority known_empty KnownTree.determined edit_carries_tree


open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book

private theorem header_inj {r u : Dg} {n m q q' v v' : Word} (e : header r n q v a = header u m q' v' b) :
    r = u ∧ n = m ∧ q = q' ∧ v = v' ∧ a = b := by
  cases a; cases b
  simpa [header,and_assoc] using e

/-- Movement in the window accounts for precisely the change in *every*
receipt. This is independent of which physical slots the three winners
came from and also holds for a debit or credit of zero. -/
def due (f : Slot → Nat) (l : List Receipt) : Nat := (l.map fun r => f r.order.slot).sum

theorem Change.due_eq {actor x y : Dg} {s t : SlotW} (e : Change actor x y xs s t ys)
    (f : Slot → Nat) : due f ys + f s.slot = due f xs + f t.slot := by
  unfold Change at e
  rcases e with ⟨rfl,rfl⟩ | ⟨who,n,p,r,rfl,rfl,_⟩
  · rfl
  · simp only [due,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,receipt]
    omega

/-- The transaction's moves are checked on the same reserves that are
in the outer header. The three edits are sequential *full-list* changes.
Each one that trades contains the global price/time comparison at that
point. Receipt movements telescope for both quoteIn and baseIn. -/
theorem settled_tree {sponge : SpongeRel} (hs : IsComp H Q sponge) (nb : ¬ Broken H Q)
    (mem : Heap) (rec : SRec) (run : BookSem book mem sponge rec)
    (entry : rec.region = 4#64) (ok : rec.status = 0#64)
    {r : Dg} {next mq mb : Word} (known : KnownTree H Q depth a xs)
    (opened : ChainIn H Q Dg.zero (header r next mq mb a))
    (pre : dgAt rec.carry 0 = chain H (header r next mq mb a)) :
    let t := dgAt rec.carry 4
    ∃ (market actor inst r' : Dg) (k : Slip) (nonce slot once next' d0 d1 : Word)
      (d : Node) (u v w u' v' w' : SlotW) (l m ys : List Receipt),
      recAt mem (mem rec.ret).1 = chain H (header r' next' mq mb d) ∧
      ChainIn H Q Dg.zero (header r' next' mq mb d) ∧ KnownTree H Q depth d ys ∧
      xs.length = 256 ∧ ys.length = 256 ∧
      k.two = true ∧ MeetsMinimum mq mb k.x ∧
      Change actor k.x k.y xs u u' l ∧ Change actor k.x k.y l v v' m ∧ Change actor k.x k.y m w w' ys ∧
      (termsOf t).Ok ∧
      answer (termsOf t) (bookOf r next (window u v w)) (opOf k) =
        (bookOf r' next' (window u' v' w'),answerOf k) ∧
      (∀ f, due f ys + (f u.slot + f v.slot + f w.slot) = due f xs + (f u'.slot + f v'.slot + f w'.slot)) ∧
      (∀ asset, legMoves asset d0 d1 = movesTo asset (poolOf r) (poolOf r')) ∧
      (List.range 17).map (spineWord mem (mem rec.ret).2) =
        1#64 :: d0 :: d1 :: ((chain H (Personal.txBlocks H market actor k once)).words ++
          (nonce :: slot :: (market.words ++ inst.words))) := by
  obtain ⟨market,actor,inst,r₀,r',k,nonce,slot,once,n₀,next',q₀,b₀,d0,d1,a₀,b,c,d,u,v,w,u',v',w',
    eq,post,qa,qd,two,floorOK,guard,eff,e₁,e₂,e₃,_,_,terms,ans,gain,outs⟩ := single_fill hs nb mem rec run entry ok
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := header_inj (chain_eq nb opened qa (pre.symm.trans eq))
  obtain ⟨l,kl,cl⟩ := edit_carries_tree nb e₁ known
  obtain ⟨m,km,cm⟩ := edit_carries_tree nb e₂ kl
  obtain ⟨ys,ky,cy⟩ := edit_carries_tree nb e₃ km
  refine ⟨market,actor,inst,r',k,nonce,slot,once,next',d0,d1,d,u,v,w,u',v',w',l,m,ys,post,qd,ky,
    known.size,ky.size,two,floorOK,cl,cm,cy,terms,ans,?_,gain,outs⟩
  intro f
  have ueq := cl.due_eq f
  have veq := cm.due_eq f
  have weq := cy.due_eq f
  omega

#assert_std_axioms Change.due_eq settled_tree


/-! An actual path in a completely opened 256-leaf book. Its log consists
of the two leaf inputs and the fork inputs in the empty and updated trees.
The compression function is arbitrary. No injectivity assumption is
needed to construct the transition. -/
namespace FirstPost

def maker : Dg := ⟨11#64,22#64,33#64,44#64⟩
def offer : SlotW := ⟨1#64,1000000#64,100000000#64,1#64,0#64⟩
def x : Dg := ⟨7#64,offer.price,offer.qty,0#64⟩
def y : Dg := ⟨1#64,0#64,0#64 - offer.qty,0#64⟩
def written (H : Comp) : Nat → Node
  | 0 => leafOf H maker 17#64 offer
  | n+1 => parent H false (written H n) (vacant H n)
def route (H : Comp) (i n : Nat) : List (Bool × Node) :=
  (List.range n).map fun j => (false,vacant H (i+j))

def log (H : Comp) : Asked := fun l r =>
  (l = Dg.zero ∧ r = Dg.zero) ∨
  (l = maker ∧ r = ⟨offer.maker,offer.price,offer.qty,offer.key⟩) ∨
  ∃ i < depth, ∃ a ∈ [vacant H i,written H i],
    (l = a.best ∧ r = a.orders) ∨
    (l = H a.best a.orders ∧ r = H (vacant H i).best (vacant H i).orders) ∨
    (l = a.fills ∧ r = (vacant H i).fills)

theorem empty_in (H : Comp) : LeafIn (log H) Dg.zero emptySlot :=
  .inl ⟨rfl,rfl⟩
theorem offer_in (H : Comp) : LeafIn (log H) maker offer :=
  .inr (.inl ⟨rfl,rfl⟩)

theorem fork_in (H : Comp) (i : Nat) (h : i < depth) {a : Node}
    (m : a ∈ [vacant H i,written H i]) : Joined H (log H) false a (vacant H i) :=
  ⟨.inr (.inr ⟨i,h,a,m,.inl ⟨rfl,rfl⟩⟩),
    .inr (.inr ⟨i,h,_,List.mem_cons_self,.inl ⟨rfl,rfl⟩⟩),
    .inr (.inr ⟨i,h,a,m,.inr (.inl ⟨rfl,rfl⟩)⟩),
    .inr (.inr ⟨i,h,a,m,.inr (.inr ⟨rfl,rfl⟩)⟩)⟩

def free : Receipt := receipt Dg.zero 0#64 emptySlot
theorem initial (H : Comp) (n : Nat) (small : n ≤ depth) :
    KnownTree H (log H) n (vacant H n) (List.replicate (2^n) free) :=
  known_empty (empty_in H) (fun i hi => fork_in H i (by omega) List.mem_cons_self)

theorem full (H : Comp) : KnownTree H (log H) depth (vacant H depth) (List.replicate 256 free) :=
  initial H depth (Nat.le_refl _)

private theorem path_ok (H : Comp) (f : Nat → Node)
    (next : ∀ i, f (i+1) = parent H false (f i) (vacant H i))
    (member : ∀ i, f i ∈ [vacant H i,written H i]) (i n : Nat) (h : i+n ≤ depth) :
    ClimbIn H (log H) (route H i n) (f i) ∧ climb H (route H i n) (f i) = f (i+n) := by
  induction n generalizing i with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    have step : route H i (n+1) = (false,vacant H i) :: route H (i+1) n := by
      unfold route
      rw [List.range_succ_eq_map,List.map_cons,List.map_map]
      simp only [Nat.add_zero,List.cons.injEq,true_and]
      apply List.map_congr_left
      intro j _
      simp [Nat.add_comm,Nat.add_left_comm]
    rw [step,ClimbIn,climb,← next]
    obtain ⟨seen,eq⟩ := ih (i+1) (by omega)
    exact ⟨⟨fork_in H i (by omega) (member i),seen⟩,eq.trans (congrArg f (by omega))⟩

theorem empty_path (H : Comp) : ClimbIn H (log H) (route H 0 depth) (vacant H 0) :=
  (path_ok H (vacant H) (fun _ => rfl) (fun _ => List.mem_cons_self) 0 depth (by omega)).1

theorem offer_path (H : Comp) : ClimbIn H (log H) (route H 0 depth) (written H 0) :=
  (path_ok H (written H) (fun _ => rfl) (fun _ => by simp) 0 depth (by omega)).1

private theorem top_empty (H : Comp) (i : Nat) : (vacant H i).best = ⟨maxW,maxW,maxW,maxW⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [vacant,parent,ih,bestOf,ite_self]

theorem valid (H : Comp) :
    Edit H (log H) maker x y 17#64 (vacant H depth) emptySlot offer (written H depth) := by
  have start := (path_ok H (vacant H) (fun _ => rfl) (fun _ => List.mem_cons_self) 0 depth (by omega)).2
  have stop := (path_ok H (written H) (fun _ => rfl) (fun _ => by simp) 0 depth (by omega)).2
  rw [Nat.zero_add] at start stop
  refine ⟨maker,17#64,route H 0 depth,by simp [route],empty_in H,offer_in H,
    empty_path H,offer_path H,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨start.symm,stop.symm⟩
  · intro h; contradiction
  · exact fun _ => rfl
  · exact fun _ => rfl
  · rw [top_empty]; decide
  · intro h; contradiction
  · intro h; contradiction

theorem change : Change maker x y (List.replicate 256 free) emptySlot offer
    (receipt maker 17#64 offer :: List.replicate 255 free) :=
  .inr ⟨maker,17#64,[],List.replicate 255 free,rfl,rfl,fun _ => ⟨rfl,rfl⟩,fun h => by contradiction⟩

theorem meets : MeetsMinimum 100000000#64 100000#64 x := by
  intro _ _
  exact ⟨fun _ => by decide,by decide⟩
end FirstPost

#assert_std_axioms FirstPost.full FirstPost.empty_path FirstPost.offer_path FirstPost.valid FirstPost.change FirstPost.meets


open PanZk.Zkvm.ProofFission.Clmm (feeIn)

/-- Even at price zero the arithmetic inequality is true. The post rule
rules that price out, but backing does not need an extra price premise. -/
private theorem hit_reserves {sell : Bool} {s : Slot} (rem : Nat) (m : s.meets sell = true) :
    (s.hit sell rem).quoteIn + (if sell then get_ sell s rem else 0) ≤ s.quoteIn + (if sell then 0 else give sell s rem) ∧
    (s.hit sell rem).baseIn + (if sell then 0 else get_ sell s rem) ≤ s.baseIn + (if sell then give sell s rem else 0) := by
  by_cases h : s.price = 0
  · have zero (q : Nat) : cost 0 q = 0 := by simp [cost,Clmm.ceilDiv,scale]
    cases side : s.ask <;> cases sell <;>
      simp [Slot.meets,side,Slot.hit,Slot.less,Slot.quoteIn,Slot.baseIn,give,get_,whole,h,zero,worth] at m ⊢
  · exact hit_backed m h

private theorem sweep_reserves {sell : Bool} {limit : Option Nat} : ∀ {n : Nat} {l l' : List Slot} {rem out g : Nat},
    sweep sell limit n l rem out = some (l',g) →
    quoteAll l' + (if sell then g else 0) ≤ quoteAll l + (if sell then out else rem) ∧
    baseAll l' + (if sell then 0 else g) ≤ baseAll l + (if sell then rem else out)
  | 0,_,_,_,_,_,h => by simp [sweep] at h
  | _+1,l,l',rem,out,g,h => by
    unfold sweep at h
    split at h
    · cases h
    rename_i i s hs
    obtain ⟨at_,m,_⟩ := scan_some hs
    obtain ⟨h₁,h₂⟩ := hit_reserves rem m
    have s₁ := sum_set Slot.quoteIn (s.hit sell rem) at_
    have s₂ := sum_set Slot.baseIn (s.hit sell rem) at_
    have gl := give_le sell s rem
    split at h
    · cases h
    split at h
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      unfold quoteAll baseAll
      cases sell <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
    · obtain ⟨a,b⟩ := sweep_reserves h
      unfold quoteAll baseAll at *
      cases sell <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega

/-- Any reserve surplus (including backing for the other 253 orders)
survives the operation. No assumptions on the window's reserves. -/
theorem slack {t : Terms} (ht : t.Ok) (b : Orderbook) (op : LobOp) :
    let a := (answer t b op).1
    quoteAll a.slots + b.reserves.lamports ≤ quoteAll b.slots + a.reserves.lamports ∧
    baseAll a.slots + b.reserves.tokens ≤ baseAll b.slots + a.reserves.tokens := by
  unfold answer
  split
  · cases op with
    | quote maker i ask p q =>
      simp only [step,quote]
      split
      · rename_i h
        obtain ⟨len,_,_,_,_,_,_,_⟩ := h
        have eq := getD_of_lt len
        have one := sum_set Slot.quoteIn (fresh maker ask p q b.next) eq
        have two := sum_set Slot.baseIn (fresh maker ask p q b.next) eq
        simp only [quoteAll,baseAll]
        omega
      · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | take sell amount least price =>
      simp only [step,take,finish]
      split
      · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      · rename_i l g w
        split
        · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
        · rename_i z
          obtain ⟨q,b'⟩ := sweep_reserves w
          have fee : (feeIn t sell).of amount ≤ amount := by
            unfold feeIn
            split
            · exact Rate.of_le ht.transfer _
            · exact Rate.of_le ht.fee _
          unfold swapped settled at z ⊢
          cases sell <;> simp only [Bool.false_eq_true,ite_true,ite_false,feeIn] at q b' z fee ⊢ <;>
            split at z <;> rename_i c <;> first
            | exact absurd rfl z
            | (rw [ite_eq_left c]; have bound := c.2.2.2
               simp only [Pool.of,Pool.sol,Pool.token] at bound ⊢
               omega)
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩

private theorem window_sum (f : Slot → Nat) (u v w : SlotW) :
    ((slotsOf (window u v w)).map f).sum =
      f u.slot + f v.slot + f w.slot + ((slotsOf (List.replicate (slotCount - width) emptySlot)).map f).sum := by
  simp only [window,slotsOf,emptySlot,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]
  omega

theorem whole_backed {t : Terms} (ht : t.Ok) {op : LobOp} {ans : Answer} {r r' : Dg} {n n' : Word}
    {u v w u' v' w' : SlotW}
    (fill : answer t (bookOf r n (window u v w)) op = (bookOf r' n' (window u' v' w'),ans))
    (totals : ∀ f, due f ys + (f u.slot + f v.slot + f w.slot) = due f xs + (f u'.slot + f v'.slot + f w'.slot))
    (back : due Slot.quoteIn xs ≤ (poolOf r).lamports ∧ due Slot.baseIn xs ≤ (poolOf r).tokens) :
    due Slot.quoteIn ys ≤ (poolOf r').lamports ∧ due Slot.baseIn ys ≤ (poolOf r').tokens := by
  have m := slack ht (bookOf r n (window u v w)) op
  rw [fill] at m
  simp only [bookOf,quoteAll,baseAll,window_sum] at m
  have q := totals Slot.quoteIn
  have b := totals Slot.baseIn
  omega

/-- The opposite best is global. A fresh buy is strictly below every
resting ask, and a fresh sale is strictly above every resting bid. -/
theorem post_clear {actor x y : Dg} {once : Word} {s t : SlotW}
    (e : Edit H Q actor x y once a s t b) (tree : KnownTree H Q depth a xs)
    (mk : isQuote x.a = true) (posted : t.maker ≠ 0#64) :
    ∀ r ∈ xs, r.order.slot.meets (x.a.getLsbD 0) = true →
      if x.a.getLsbD 0 then r.order.price.toNat < x.b.toNat else x.b.toNat < r.order.price.toNat := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,clear,_⟩ := e
  have cmp := congrArg Dg.a (clear (by simp [mk,posted]))
  have bits := congrArg (fun w : Word => w.getLsbD 0) cmp
  dsimp only at bits
  rw [maskOf_getLsbD_zero,show maxW.getLsbD 0 = true by decide,decide_eq_true_eq] at bits
  intro r m live
  have earlier := tree.no_earlier _ r m live
  have bound : (rank (x.a.getLsbD 0) a.best).1.toNat ≤ (score (x.a.getLsbD 0) r.order).1.toNat := by
    simp only [wins,prior,Bool.or_eq_false_iff,decide_eq_false_iff_not] at earlier
    exact Nat.le_of_not_lt earlier.1
  rw [← rank_lt (b := x.a.getLsbD 0)]
  apply Nat.lt_of_lt_of_le _ bound
  cases h : x.a.getLsbD 0 <;>
    simp only [rank,maskOf,h,Bool.false_eq_true,ite_false,ite_true,BitVec.xor_zero,BitVec.xor_allOnes] at bits ⊢ <;> exact bits

#assert_std_axioms slack whole_backed post_clear

end PanZk.Zkvm.ProofFission.Lob.Shared
