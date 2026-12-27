-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenSolanaSquared
import PanZk.Zkvm.SolanaSquaredBook.Queries
import PanZk.Zkvm.SemVmHiddenTiled

/-! Settlement for a pre-state whose entire hash tree need not appear
in the proof. The comparison includes the blocks of this state's own
commitment and the verifier's two lists. This finite list describes the
domain of a possible collision. The verifier never enumerates the trees. -/

namespace PanZk.Zkvm.SolanaSquared.Book

open SemVmLinks HiddenPlacement HiddenBookSound HiddenSponge HiddenRows
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- A state with the book's mint invariant, independently of any query set. -/
def RegisteredMints (H : Comp) (s : L2State) := MintsIn H (fun _ _ => True) s.registry s.accounts

/-- A ledger without accounts has no mint that is not registered. -/
theorem registeredMints_opened {s : L2State} (accounts : s.accounts = []) : RegisteredMints H s := by
  intro e he
  rw [accounts] at he
  exact absurd he List.not_mem_nil

/-- **Every state that a proof is of has its mints registered**: it is part of what the proof's trace has of the state (`StateIn`), whatever blocks that trace hashed. -/
theorem registeredMints_of_within {s : L2State} (w : StateIn H Q s) : RegisteredMints H s := by
  have all : ∀ (l : List Dg) (x : Dg), ChainIn H (fun _ _ => True) x l := by
    intro l
    induction l with
    | nil => exact fun _ => trivial
    | cons _ _ ih => exact fun _ => ⟨trivial, ih _⟩
  exact fun e he n b m d eq => let ⟨a, r, _⟩ := w.mints e he n b m d eq; ⟨a, r, all _ _⟩

def mintInputs (H : Comp) (e : Key × Account) : Queries :=
  match e.2 with
  | .mint .. => chainInputs H Dg.zero (assetOfL (nar e.1))
  | _ => []

noncomputable def stateInputs (H : Comp) (s : L2State) : Queries :=
  let a := mapRoot H (accLeaf H s.accounts)
  let d := mapRoot H (setLeaf H s.done)
  let r := mapRoot H (setLeaf H s.registry)
  s.accounts.flatMap (mintInputs H) ++
  (mapInputs H (accLeaf H s.accounts) ++
  ((s.accounts.flatMap fun e => chainInputs H Dg.zero (enc e.1 e.2)) ++
  (setInputs H s.done ++
  (setInputs H s.registry ++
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
  have recs : ∀ e ∈ s.accounts, ChainIn H Q Dg.zero (enc e.1 e.2) := fun e hm => Covers.chain fun a b hab => he a b (List.mem_flatMap.mpr ⟨e,hm,hab⟩)
  refine ⟨⟨⟨ha.map (accLeaf_vals recs), recs⟩, hd.set, hr.set, ?_⟩, hx.chain, hy.chain⟩
  intro e mem n b m d eq
  obtain ⟨hb,hr,_⟩ := reg e mem n b m d eq
  refine ⟨hb, hr, Covers.chain fun a b hab => hm a b (List.mem_flatMap.mpr ⟨e,mem,?_⟩)⟩
  simpa only [mintInputs, eq] using hab

/-- An explicit collision domain for this proof, state and pair of public lists. -/
noncomputable def settlementInputs (T : Trace) (s : L2State) (ds es : List Crossing) : Queries :=
  blocks T ++ (stateInputs turbo s ++
    (chainInputs turbo Dg.zero (inBlocks ds) ++ chainInputs turbo Dg.zero (outBlocks es)))

def settlementAsked (T : Trace) (s : L2State) (ds es : List Crossing) : Asked :=
  fun a b => (a,b) ∈ settlementInputs T s ds es

theorem settlement_coverage (T : Trace) (s : L2State) (reg : RegisteredMints turbo s) (ds es : List Crossing) :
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
    (cs : List (Co R (List R))) (rows : Nat) (inst post : Dg) (n : Word) (ds es : List Crossing)
    (bank : Nat → R) (A : List R → Adv R) (s : L2State) (good : Good s)
    (reg : RegisteredMints turbo s) (deposits : List Deposit) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    let D := settlementAsked T s ds es
    let cfg := bookCfg turbo D deposits
    ShapeOk G T → BookRuns cs node G solanaSquaredStepBook T →
    BatchRuns S Qopen cs rows G sh W (rootOf turbo s) inst post n ds es Dg.zero → NextDeposits turbo D cfg s.inbox ds →
    (∃ x acts t, BookStep turbo D (rootOf turbo s) inst post x ∧ x.claims = [] ∧ x.deposits = ds ∧ x.exits = es ∧
      applyAll cfg (sigBackend turbo D inst) s acts = some t ∧ Good t ∧ rootOf turbo t = post ∧
      t.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays turbo) ∨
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
