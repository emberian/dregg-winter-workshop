-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RegionsClimb
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords
import PanZk.Zkvm.SolanaSquaredDirectoryLeg
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.CredentialLedger

namespace PanZk.Zkvm.SolanaSquared.DirectoryFrame

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentMachine (IsMachine describes nameOf readBy Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

/-- All four comparisons use the very same out record of the verifier
call. In particular a proof for one request cannot answer another. -/
def Answers (C : SRec → Prop) (mem : Heap) (base : Word) (shape config pre post : Dg) : Prop :=
  Closing.Checked C mem base shape ∧
    dgS (Closing.outOf mem base) (nameWords + instAt) = config ∧
    dgS (Closing.outOf mem base) (nameWords + preAt) = pre ∧
    dgS (Closing.outOf mem base) (nameWords + settledAt) = post

theorem requireChildM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {base : Wire} {shape config pre post : DW} (hb : base.id < n)
    (hs : shape.Lt n) (hc : config.Lt n) (hp : pre.Lt n) (hq : post.Lt n) :
    SemBWP mem sponge C V g true n es (requireChildM base shape config pre post)
      (fun _ m _ => n ≤ m ∧ Answers C mem (V base.id) (shape.v V) (config.v V) (pre.v V) (post.v V)) := by
  unfold requireChildM
  refine SemBWP.step (childM_bwp hb) ?_
  intro o _ _ _ ⟨_, _, ev, lt, call, ho⟩
  have stream : heapStream mem (V o.id) = Closing.outOf mem (V base.id) := by rw [ho]; rfl
  bfrag fourM_bwp (by omega) 0 0 with name e₁
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h₁⟩
  bfrag fourM_bwp (by omega) nameWords instAt with terms e₂
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h₂⟩
  bfrag fourM_bwp (by omega) nameWords preAt with before e₃
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h₃⟩
  bfrag fourM_bwp (by omega) nameWords settledAt with after e₄
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, h₄⟩
  rw [stream] at e₁ e₂ e₃ e₄
  exact ⟨by omega, ⟨ev, lt, call, ((h₁ rfl).trans e₁).symm⟩,
    ((h₂ rfl).trans e₂).symm, ((h₃ rfl).trans e₃).symm, ((h₄ rfl).trans e₄).symm⟩

/-- The descriptor and statement come from verification. As in
Closing.checked_proof, a different descriptor of that name gives the
two inputs with equal hashes. -/
theorem receiver_proof {b : SemBook} {mem : Heap} {dom : UInt8} {base : Word}
    {shape config pre post : Dg} (machine : IsMachine b)
    (h : Answers (BookSem b mem (realSponge 12 dom)) mem base shape config pre post)
    (D : List Word) (c : Child) (desc : describes D c = true)
    (pin : shape = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧
        (∀ j w, c.stated[j]? = some w → Closing.outOf mem base (nameWords + j) = S 0 w) ∧
        dgS (Closing.outOf mem base) (nameWords + instAt) = config ∧
        dgS (Closing.outOf mem base) (nameWords + preAt) = pre ∧
        dgS (Closing.outOf mem base) (nameWords + settledAt) = post := by
  rcases called_proof machine h.1.even h.1.low h.1.call (h.1.name.trans pin) c desc with e | ⟨s,p,w⟩
  · exact .inl e
  · exact .inr ⟨s,p,w,h.2⟩

variable {H : Comp} {Q : Asked}

/-- The two paths checked for a scoped admission, using every bit of
the index, from the low bit of the first limb to the high bit of the last. -/
def EntersTag (H : Comp) (Q : Asked) (scope tag before after : Dg) : Prop :=
  Q scope tag ∧ ∃ l : List Dg, l.length = 256 ∧
    Path H Q l (H scope tag).nat Dg.zero before ∧ Path H Q l (H scope tag).nat (H scope tag) after

theorem consumes (nb : ¬ Book.Broken H Q) {scope tag after : Dg} {f : Nat → Dg}
    (asked : TreeIn H Q 256 f) (h : EntersTag H Q scope tag (treeRoot H 256 f) after) :
    let i := H scope tag
    f i.nat = Dg.zero ∧ after = treeRoot H 256 (Book.set f i.nat i) ∧
    TreeIn H Q 256 (Book.set f i.nat i) := by
  obtain ⟨_, l, len, old, new⟩ := h
  obtain ⟨_, e, r, t⟩ := path_opens nb (f := f) (by rw [len]; exact asked) old new (by rw [len])
  rw [len] at r t
  exact ⟨e.symm, r, t⟩

theorem no_second_use (nb : ¬ Book.Broken H Q) {scope tag after : Dg} {f : Nat → Dg}
    (asked : TreeIn H Q 256 f) (h : EntersTag H Q scope tag (treeRoot H 256 f) after)
    (later : Dg) : ¬ EntersTag H Q scope tag after later := by
  obtain ⟨_, rfl, next⟩ := consumes nb asked h
  intro again
  have e := (consumes nb next again).1
  exact block_ne_zero nb h.1 (by simpa [Book.set] using e)

#assert_std_axioms requireChildM_bwp receiver_proof consumes no_second_use

open PanZk.Pool.PoolSpend (Pool)
open PanZk.Pool.Pool5Spend (pool5Root)
open PanZk.Authmesh.UniformBlindVc (uniformBlindVcCircuit)

/-- Every tag retained in the credential ledger is marked as spent.
The converse is unnecessary, even when the ledger forgets old days. -/
def Tracks (H : Comp) (f : Nat → Dg) (b : CredentialGate.Book) : Prop :=
  ∀ s t : Dg, (s.words, t.words) ∈ b.acted → f (H s t).nat ≠ Dg.zero

/-- The receiver must supply admission and satisfaction of the pinned
circuit. Given those facts, the two tree paths suffice for the ledger's
act rule, including freshness against every earlier retained act. -/
theorem credential_step (nb : ¬ Book.Broken H Q)
    {scope tag after : Dg} {f : Nat → Dg}
    (asked : TreeIn H Q 256 f) (h : EntersTag H Q scope tag (treeRoot H 256 f) after)
    (pol : CredentialGate.CredentialPolicy)
    (depth : pol.dCred = 5) (reg : pol.dReg = 5) (hops : pol.hops = 2)
    (dated : Nat → CredentialLedger.Scope) (standing : List CredentialLedger.Scope)
    (d : CredentialLedger.Doors) (tracked : Tracks H f d.book)
    (today : scope.words = dated d.era ∨ scope.words ∈ standing)
    (credLeaves regLeaves : Pool) (live : credLeaves ∈ d.trees)
    (hcred : ∀ j leaf, credLeaves j = some leaf → leaf.length = 4)
    (hreg : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    (era : CredentialGate.Era) (epoch : era.issuerEpoch = BitVec.ofNat 64 d.era)
    (credRoot : era.credRoot = pool5Root pol.dCred credLeaves)
    (regRoot : era.regRoot = pool5Root pol.dReg regLeaves)
    (slot : BitVec 64) (s : CredentialGate.Statement) (sameTag : s.scopeTag = tag.words)
    (adm : CredentialGate.Admits pol era scope.words slot s)
    (sat : ∃ w, (uniformBlindVcCircuit 5 5 2).Sat s.words w) :
    ∃ d' f', CredentialLedger.Step pol dated standing d (.act scope.words tag.words) d' ∧
      after = treeRoot H 256 f' ∧ TreeIn H Q 256 f' ∧ Tracks H f' d'.book := by
  obtain ⟨old,root,tree⟩ := consumes nb asked h
  have fresh : (scope.words,tag.words) ∉ d.book.acted := fun mem => tracked scope tag mem old
  obtain ⟨w, hw⟩ := sat
  obtain ⟨held,_⟩ := CredentialGate.admitted_holds_credential pol (by omega) (by omega)
    credLeaves regLeaves hcred hreg era credRoot regRoot scope.words slot s adm w
    (by rw [depth, reg, hops]; exact hw)
  let b : CredentialGate.Book := ⟨(scope.words, tag.words) :: d.book.acted⟩
  have act : d.book.act scope.words tag.words = some b := by simp [CredentialGate.Book.act, fresh, b]
  refine ⟨_, _, CredentialLedger.Step.act d _ _ credLeaves b today live
    (by rw [← epoch, ← sameTag]; exact ⟨held⟩) act, root, tree, ?_⟩
  intro u v mem
  change (u.words, v.words) ∈ (scope.words, tag.words) :: d.book.acted at mem
  simp only [Book.set]
  split
  · exact block_ne_zero nb h.1
  · rename_i ne
    rcases List.mem_cons.mp mem with p | p
    · obtain ⟨hu,hv⟩ := Prod.mk.inj p
      exact (ne (by rw [Book.dg_of_words hu, Book.dg_of_words hv])).elim
    · exact tracked u v p

#assert_std_axioms credential_step

/-- Extending the high part of a path with the low bits of one word. -/
def ExtendsPath (H : Comp) (Q : Asked) (l : List Dg) (i : Nat) (v w : Dg) : Prop :=
  ∀ (tail : List Dg) (hi : Nat) (r : Dg), Path H Q tail hi w r →
    Path H Q (l ++ tail) (i + 2 ^ l.length * hi) v r

private theorem extend_cons {s a b x y : Dg} {l : List Dg} {i : Nat}
    (left : a = if decide (i % 2 = 1) then s else x)
    (right : b = if decide (i % 2 = 1) then x else s)
    (hash : Q a b) (h : ExtendsPath H Q l (i / 2) (H a b) y) :
    ExtendsPath H Q (s :: l) i x y := by
  intro tail hi r p
  have step := h tail hi r p
  simp only [List.cons_append, List.length_cons, Nat.pow_succ, Nat.mul_right_comm (2 ^ l.length) 2 hi]
  rw [Path, show (i + 2 ^ l.length * hi * 2) % 2 = i % 2 by omega,
    show (i + 2 ^ l.length * hi * 2) / 2 = i / 2 + 2 ^ l.length * hi by omega]
  by_cases bit : i % 2 = 1 <;> simp [bit] at left right ⊢ <;> subst a <;> subst b <;> exact ⟨hash,step⟩

section
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt}

set_option maxHeartbeats 1000000 in
theorem limbM_bwp (hs : IsComp H Q sponge) (l : List DW)
    {x y : DW} {i : Wire} (hx : x.Lt n) (hy : y.Lt n) (hi : i.id < n)
    (hl : ∀ u ∈ l, u.Lt n) (bound : (V i.id).toNat < 2 ^ l.length) :
    SemBWP mem sponge C V g true n es (limbM x y i l) (fun o m _ =>
      n ≤ m ∧ o.1.Lt m ∧ o.2.Lt m ∧
      ExtendsPath H Q (l.map (DW.v V)) (V i.id).toNat (x.v V) (o.1.v V) ∧
      ExtendsPath H Q (l.map (DW.v V)) (V i.id).toNat (y.v V) (o.2.v V)) := by
  induction l generalizing n es x y i with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at bound
    have z : (V i.id).toNat = 0 := by omega
    rw [limbM]
    refine .pure fun _ _ _ => ⟨Nat.le_refl _,hx,hy,?_,?_⟩ <;>
      intro tail hi r p <;> simpa [z] using p
  | cons s l ih =>
    obtain ⟨hsib,hrest⟩ := List.forall_mem_cons.mp hl
    rw [limbM]
    bstep side hbit
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with a ha
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with b hb
    bfrag hashD_bwp hs (by dlt) (by dlt) with v hv
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with c hc
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with d hd
    bfrag hashD_bwp hs (by dlt) (by dlt) with w hw
    bstep j hj
    have hdiv : (V j.id).toNat = (V i.id).toNat / 2 := by rw [hj]; exact half _
    refine (ih (by dlt) (by dlt) (by wlt) (fun u hu => (hrest u hu).mono (by omega)) ?_).weaken ?_
    · rw [hdiv]; rw [List.length_cons, Nat.pow_succ] at bound; omega
    intro o _ _ _ ⟨_,h₁,h₂,p,q⟩
    rw [hdiv, hv.1] at p
    rw [hdiv, hw.1] at q
    rw [hbit, maskOf_getLsbD_zero, odd_bit] at ha hb hc hd
    exact ⟨by omega,h₁,h₂,extend_cons ha hb hv.2 p,extend_cons hc hd hw.2 q⟩

end
#assert_std_axioms limbM_bwp

private theorem four_limbs {la lb lc ld : List Dg}
    (ha : la.length = 64) (hb : lb.length = 64) (hc : lc.length = 64) (hd : ld.length = 64)
    {x v a b c r : Dg}
    (pa : ExtendsPath H Q la x.a.toNat v a)
    (pb : ExtendsPath H Q lb x.b.toNat a b)
    (pc : ExtendsPath H Q lc x.c.toNat b c)
    (pd : ExtendsPath H Q ld x.d.toNat c r) :
    Path H Q (la ++ (lb ++ (lc ++ ld))) x.nat v r := by
  have p := pa _ _ _ (pb _ _ _ (pc _ _ _ (pd [] 0 r ⟨rfl,rfl⟩)))
  simp only [ha,hb,hc,hd,List.append_nil,Nat.mul_zero,Nat.add_zero] at p
  exact p

private theorem full_word {sibling : Nat → DW} {off : Nat} {V : Nat → Word} :
    ((siblings sibling off).map (DW.v V)).length = 64 := by simp [siblings]

private theorem in_range {sibling : Nat → DW} {off n m : Nat} (hl : ∀ i < 256, (sibling i).Lt n)
    (bound : off ≤ 192) (le : n ≤ m) : ∀ u ∈ siblings sibling off, u.Lt m := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  exact (hl _ (by have := List.mem_range.mp hi; omega)).mono le

set_option maxHeartbeats 1400000 in
theorem insertM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} (hs : IsComp H Q sponge)
    {s t root z : DW} {sibling : Nat → DW}
    (hS : s.Lt n) (hT : t.Lt n) (hR : root.Lt n) (hZ : z.Lt n) (zero : z.v V = Dg.zero)
    (hl : ∀ i < 256, (sibling i).Lt n) :
    SemBWP mem sponge C V g true n es (insertM s t root z sibling) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ EntersTag H Q (s.v V) (t.v V) (root.v V) (o.v V)) := by
  unfold insertM
  bfrag eqD_bwp hS hZ with e₁ h₁
  bstep neg₁ h₁
  bstep check₁ h₁
  bfrag eqD_bwp (by dlt) (by dlt) with e₂ h₂
  bstep neg₂ h₂
  bstep check₂ h₂
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro i _ _ _ ⟨_,hi,h⟩
  obtain ⟨index,asked⟩ := h rfl
  bfrag eqD_bwp (by dlt) (by dlt) with e₃ h₃
  bstep neg₃ h₃
  bstep check₃ h₃
  refine SemBWP.step (limbM_bwp hs _ (by dlt) (by dlt) (Nat.lt_of_lt_of_le hi.a (by omega))
    (in_range hl (by decide) (by omega)) (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)) ?_
  intro a _ _ _ ⟨_,ha,ha',pa,pa'⟩
  refine SemBWP.step (limbM_bwp hs _ ha ha' (Nat.lt_of_lt_of_le hi.b (by omega))
    (in_range hl (by decide) (by omega)) (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)) ?_
  intro b _ _ _ ⟨_,hb,hb',pb,pb'⟩
  refine SemBWP.step (limbM_bwp hs _ hb hb' (Nat.lt_of_lt_of_le hi.c (by omega))
    (in_range hl (by decide) (by omega)) (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)) ?_
  intro c _ _ _ ⟨_,hc,hc',pc,pc'⟩
  refine SemBWP.step (limbM_bwp hs _ hc hc' (Nat.lt_of_lt_of_le hi.d (by omega))
    (in_range hl (by decide) (by omega)) (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)) ?_
  intro d _ _ _ ⟨_,hd,hd',pd,pd'⟩
  refine SemBWP.step (sameD_bwp hd (by dlt)) ?_
  intro _ _ _ _ ⟨le,eq⟩
  refine .pure fun _ _ _ => ⟨by omega,hd'.mono le,asked,?_,?_,?_,?_⟩
  · exact ((siblings sibling 0).map (DW.v V)) ++ ((siblings sibling 64).map (DW.v V) ++
      ((siblings sibling 128).map (DW.v V) ++ (siblings sibling 192).map (DW.v V)))
  · simp only [List.length_append,full_word]
  · rw [← index, ← eq rfl, ← zero]
    exact four_limbs full_word full_word full_word full_word pa pb pc pd
  · rw [← index]
    exact four_limbs full_word full_word full_word full_word pa' pb' pc' pd'

#assert_std_axioms insertM_bwp

/-- Build the empty roots in the same order as the prover. Only one
compression per height is needed, even at depth 256. -/
def emptyRoot (H : Comp) : Nat → Dg → Dg
  | 0, x => x
  | n+1, x => emptyRoot H n (H x x)

def emptyAsked (H : Comp) (Q : Asked) : Nat → Dg → Prop
  | 0, _ => True
  | n+1, x => Q x x ∧ emptyAsked H Q n (H x x)

theorem empty_tree {n : Nat} {x : Dg} (asked : emptyAsked H Q n x) :
    emptyRoot H n x = treeRoot H n (fun _ => x) ∧ TreeIn H Q n (fun _ => x) := by
  induction n generalizing x with
  | zero => exact ⟨rfl, trivial⟩
  | succ n ih =>
    obtain ⟨eq, live⟩ := ih asked.2
    exact ⟨eq, fun _ _ => asked.1, live⟩

/-- Only scoped actions change the spent-tag root. Keep the actions in
reverse order, including actions of days which the ledger has forgotten. -/
inductive TagHistory (H : Comp) (Q : Asked) : List (Dg × Dg) → Dg → Prop where
  | empty (asked : emptyAsked H Q 256 Dg.zero) : TagHistory H Q [] (emptyRoot H 256 Dg.zero)
  | act {past : List (Dg × Dg)} {r s t r' : Dg} (earlier : TagHistory H Q past r)
      (insert : EntersTag H Q s t r r') : TagHistory H Q ((s,t) :: past) r'

theorem history_spent (nb : ¬ Book.Broken H Q) {past : List (Dg × Dg)} {r : Dg} (run : TagHistory H Q past r) :
    past.Nodup ∧ ∃ f, r = treeRoot H 256 f ∧ TreeIn H Q 256 f ∧
      ∀ s t, (s,t) ∈ past → f (H s t).nat ≠ Dg.zero := by
  induction run with
  | empty asked =>
    obtain ⟨eq, tree⟩ := empty_tree asked
    exact ⟨List.nodup_nil, _, eq, tree, fun _ _ h => (List.not_mem_nil h).elim⟩
  | @act past r s t r' earlier insert ih =>
    obtain ⟨nodup,f,rfl,tree,spent⟩ := ih
    obtain ⟨old,root,next⟩ := consumes nb tree insert
    refine ⟨List.nodup_cons.mpr ⟨fun h => spent s t h old,nodup⟩,_,root,next,?_⟩
    intro u v p
    simp only [Book.set]
    split
    · exact block_ne_zero nb insert.1
    · rename_i ne
      rcases List.mem_cons.mp p with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact (ne rfl).elim
      · exact spent u v h

theorem never_again (nb : ¬ Book.Broken H Q) {past : List (Dg × Dg)} {r s t : Dg}
    (run : TagHistory H Q past r) (used : (s,t) ∈ past) (later : Dg) :
    ¬ EntersTag H Q s t r later := by
  obtain ⟨_,_,rfl,tree,spent⟩ := history_spent nb run
  exact fun h => spent s t used (consumes nb tree h).1

#assert_std_axioms empty_tree history_spent never_again
end PanZk.Zkvm.SolanaSquared.DirectoryFrame
