-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenSolanaSquared
import PanZk.Zkvm.SemVmHiddenTiled

/-! Settlement for a pre-state whose entire hash tree need not appear
in the proof. The comparison includes the blocks of this state's own
commitment and the verifier's two lists. This finite list describes the
domain of a possible collision. The verifier never enumerates the trees. -/

namespace PanZk.Zkvm.SolanaSquared.Book

open SemVmLinks HiddenPlacement HiddenBookSound HiddenSponge HiddenRows
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

abbrev Queries := List (Dg × Dg)

def chainInputs (H : Comp) : Dg → List Dg → Queries
  | _, [] => []
  | x, y :: ys => (x,y) :: chainInputs H (H x y) ys

def treeInputs (H : Comp) : Nat → (Nat → Dg) → Queries
  | 0, _ => []
  | n+1, f => ((List.range (2^n)).map fun i => (f (2*i), f (2*i+1))) ++ treeInputs H n (up H f)

def Covers (Q : Asked) (qs : Queries) : Prop := ∀ a b, (a,b) ∈ qs → Q a b

variable {H : Comp} {Q : Asked}

theorem Covers.split {xs ys : Queries} (h : Covers Q (xs ++ ys)) : Covers Q xs ∧ Covers Q ys :=
  ⟨fun a b hm => h a b (List.mem_append_left _ hm), fun a b hm => h a b (List.mem_append_right _ hm)⟩

theorem Covers.chain : ∀ {ys : List Dg} {x}, Covers Q (chainInputs H x ys) → ChainIn H Q x ys
  | [], _, _ => True.intro
  | y :: _, x, h => ⟨h x y List.mem_cons_self, Covers.chain fun a b hm => h a b (List.mem_cons_of_mem _ hm)⟩

theorem Covers.tree : ∀ {n f}, Covers Q (treeInputs H n f) → TreeIn H Q n f
  | 0, _, _ => True.intro
  | n+1, f, h => by
    rw [treeInputs] at h
    exact ⟨fun i hi => h.split.1 _ _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), Covers.tree h.split.2⟩

/-- A state with the book's mint invariant, independently of any query set. -/
def RegisteredMints (H : Comp) (s : L2State) := MintsIn H (fun _ _ => True) s.registry s.accounts

def mintInputs (H : Comp) (e : Key × Account) : Queries :=
  match e.2 with
  | .mint .. => chainInputs H Dg.zero (assetOfL (nar e.1))
  | _ => []

def stateInputs (H : Comp) (s : L2State) : Queries :=
  let a := treeRoot H depth (accLeaf H s.accounts)
  let d := treeRoot H depth (setLeaf s.done)
  let r := treeRoot H depth (setLeaf s.registry)
  s.accounts.flatMap (mintInputs H) ++
  (treeInputs H depth (accLeaf H s.accounts) ++
  ((s.accounts.flatMap fun e => chainInputs H Dg.zero (enc e.1 e.2)) ++
  (treeInputs H depth (setLeaf s.done) ++
  (treeInputs H depth (setLeaf s.registry) ++
  (chainInputs H Dg.zero [a, d, ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩] ++
   chainInputs H Dg.zero [nar (header (commit H) s).accountTreeRoot, r, ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩])))))

theorem Covers.state {s : L2State} (reg : RegisteredMints H s) (h : Covers Q (stateInputs H s)) : StateIn H Q s ∧ RootIn H Q s := by
  unfold stateInputs at h
  obtain ⟨hm,h⟩ := h.split
  obtain ⟨ha,h⟩ := h.split
  obtain ⟨he,h⟩ := h.split
  obtain ⟨hd,h⟩ := h.split
  obtain ⟨hr,h⟩ := h.split
  obtain ⟨hx,hy⟩ := h.split
  refine ⟨⟨⟨ha.tree, fun e hm => Covers.chain fun a b hab => he a b (List.mem_flatMap.mpr ⟨e,hm,hab⟩)⟩,
    hd.tree, hr.tree, ?_⟩, hx.chain, hy.chain⟩
  intro e mem n b m d eq
  obtain ⟨hb,hr,_⟩ := reg e mem n b m d eq
  refine ⟨hb, hr, Covers.chain fun a b hab => hm a b (List.mem_flatMap.mpr ⟨e,mem,?_⟩)⟩
  simpa only [mintInputs, eq] using hab

/-- An explicit collision domain for this proof, state and pair of public lists. -/
def settlementInputs (T : Trace) (s : L2State) (ds es : List (Dg × Word)) : Queries :=
  blocks T ++ (stateInputs turbo s ++
    (chainInputs turbo Dg.zero (inBlocks ds) ++ chainInputs turbo Dg.zero (outBlocks es)))

def settlementAsked (T : Trace) (s : L2State) (ds es : List (Dg × Word)) : Asked :=
  fun a b => (a,b) ∈ settlementInputs T s ds es

theorem settlement_coverage (T : Trace) (s : L2State) (reg : RegisteredMints turbo s) (ds es : List (Dg × Word)) :
    let D := settlementAsked T s ds es
    (∀ a b, asked T a b → D a b) ∧ StateIn turbo D s ∧ RootIn turbo D s ∧
      ChainIn turbo D Dg.zero (inBlocks ds) ∧ ChainIn turbo D Dg.zero (outBlocks es) := by
  intro D
  have h : Covers D (settlementInputs T s ds es) := fun _ _ h => h
  unfold settlementInputs at h
  obtain ⟨ht,h⟩ := h.split
  obtain ⟨hs,h⟩ := h.split
  obtain ⟨hd,he⟩ := h.split
  exact ⟨ht, (hs.state reg).1, (hs.state reg).2, hd.chain, he.chain⟩

/-- **One canonical layout, an arbitrary good pre-state with registered mints.** In this form
the kernel uses the book's configuration and signature backend. No coverage
premises on the trace, or assumptions about collision resistance. The possible
break now includes the comparison against the external commitments. -/
theorem tiled_hiding_settles {R : Type} [LawfulField R] [DecidableEq R]
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Qopen : List R → R → Bool) (hQ : ∀ x e, Qopen x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (rows : Nat) (inst post : Dg) (n : Word) (ds es : List (Dg × Word))
    (bank : Nat → R) (A : List R → Adv R) (s : L2State) (good : Good s)
    (reg : RegisteredMints turbo s) (deposits : List Deposit) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    let D := settlementAsked T s ds es
    let cfg := bookCfg turbo D deposits
    ShapeOk G T → BookRuns cs node G solanaSquaredStepBook T →
    BatchRuns S Qopen cs rows G sh W (rootOf turbo s) inst post n ds es Dg.zero → NextDeposits cfg s.inbox ds →
    (∃ x acts t, BookStep turbo D (rootOf turbo s) inst post x ∧ x.claims = [] ∧ x.deposits = ds ∧ x.exits = es ∧
      applyAll cfg (sigBackend turbo D inst) s acts = some t ∧ Good t ∧ rootOf turbo t = post ∧
      t.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => (native, e.2.toNat)) ∨
    Broken turbo D ∨ Few S Qopen cs (totalBound R G T rows) bank A := by
  intro G T D cfg hsh runs checks nd
  by_cases few : Few S Qopen cs (totalBound R G T rows) bank A
  · exact .inr (.inr few)
  by_cases broken : Broken turbo D
  · exact .inr (.inl broken)
  obtain ⟨covers, w, ri, hd, he⟩ := settlement_coverage T s reg ds es
  obtain ⟨x, hx, hin, outs⟩ := hiding_step S hS h2 G sh W hW hsh (HiddenTiled.step_apart sh logK W).1
    Qopen hQ node h0 h1 hnd cs runs _ inst post n ds es rows checks bank A few D covers
  obtain ⟨y, hy, c, d, e, go⟩ := batch_execution (bookCfg_ok broken deposits)
    (sigBackend_ok inst) hd he hx hin outs broken
  obtain ⟨acts, t, run, gt, _, _, root, cur, len, ex⟩ := go s good w ri rfl nd
  exact .inl ⟨y, acts, t, hy, c, d, e, run, gt, root, cur, len, ex⟩

#assert_std_axioms Covers.split Covers.chain Covers.tree Covers.state settlement_coverage tiled_hiding_settles

end PanZk.Zkvm.SolanaSquared.Book
