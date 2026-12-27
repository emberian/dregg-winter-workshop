-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.L1Claims

/-!
# Many batches settled on L1 by one proof

A span is consecutive batches of a ledger, `r₀ → r₁ → … → r_K`, each a run of the step book. Their tapes one after another are one
tape, and the book's run on it is a run from `r₀` to `r_K` that leaves what all of them leave, in order (`span_is_one_run`): the
actions counted together, and one chain each of their claims, of the deposits they took in and of the exits they paid. So a span has
one proof of the same book, L1 checks it with the program it has for one batch, and its work grows with the logarithm of the span.

`span_settles_on_l1` is what L1's settlement then says. By L1's own checks, and with no trust in who signed: some actions of the
kernel take the state under `r₀` to one under `r_K`, taking in every batch's deposits and paying every batch's exits, and every claim of
every batch was established by L1. And for whoever checked the batches one by one (a member of the committee, a light client): the
same settlement carries the ledger through each root `r_i`, with that batch's own actions and exits between it and the last.

What does not settle: a span with a claim, a deposit or an exit of one of its batches left out, or one that starts where L1 is not
(the `#tooth`s).
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## Two runs are one -/

/-- Two states between actions that agree in all that outlives an action. -/
structure SameTop (c d : Cx) : Prop where
  idle : c.op = 0#64
  idle' : d.op = 0#64
  acc : c.acc = d.acc
  done : c.done = d.done
  reg : c.reg = d.reg
  inst : c.inst = d.inst
  vault : c.vault = d.vault
  fees : c.fees = d.fees
  inbox : c.inbox = d.inbox
  slot : c.slot = d.slot
  bond : c.bond = d.bond

/-- **Between actions the finished one is forgotten**: `begin` sets every word the last transaction left. -/
theorem Run.same {k : Nat} {c : Cx} {x : Left} {r : Dg} (h : Run H Q k c x r) : ∀ {d : Cx}, SameTop c d → Run H Q k d x r := by
  induction h with
  | halt c idle h₁ h₂ =>
    intro d e
    have a : accBlocks c = accBlocks d := by simp only [accBlocks, e.acc, e.done, e.fees, e.inbox]
    have t : topBlocks H c = topBlocks H d := by simp only [topBlocks, a, e.reg, e.vault, e.slot, e.bond]
    rw [t] at h₂ ⊢; rw [a] at h₁
    exact .halt d e.idle' h₁ h₂
  | @more k k' c c' x y r step rest ih =>
    intro d e
    obtain ⟨idle, idle', e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ := e
    obtain ⟨acc, done, reg, inst, tx, nm, ev, pay, vault, fees, inbox, slot, bond, fn, fa, fv, op, wr⟩ := d
    simp only at idle' e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
    subst idle' e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
    cases step with
    | tick _ _ room => exact .more (.tick _ rfl room) (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | deposit _ k vk m fl cm pt pt' acc' data n _ room tag amount paid held old new put =>
      exact .more (.deposit _ k vk m fl cm pt pt' acc' data n rfl room tag amount paid held old new put)
        (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | begin _ tx s pay _ hs hn he => exact .more (.begin _ tx s pay rfl hs hn he) rest
    | write _ _ _ _ _ _ _ _ _ _ _ _ _ first => exact absurd (idle.symm.trans first) (by decide)
    | leg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened => exact absurd idle opened
    | exit _ _ _ opened => exact absurd idle opened
    | finish _ _ _ opened => exact absurd idle opened
    | upgrade _ k vk m fl cm pt vk' acc' done' signed _ n later tag room some_ known old new put hu hc hf putDone sig =>
      exact .more (.upgrade _ k vk m fl cm pt vk' acc' done' signed rfl n later tag room some_ known old new put hu hc hf putDone sig)
        (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | credit _ k x m acc' data there n _ room amount kind fresh total held old new put =>
      exact .more (.credit _ k x m acc' data there n rfl room amount kind fresh total held old new put)
        (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | call _ k x m acc' back s tx pay there n _ room amount kind fresh total held old new put hd hs hn he =>
      exact .more (.call _ k x m acc' back s tx pay there n rfl room amount kind fresh total held old new put hd hs hn he) rest
    | bounce _ k back s n kind more _ room amount hd h₁ h₂ hs =>
      exact .more (.bounce _ k back s n kind more rfl room amount hd h₁ h₂ hs) (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | arrive _ k acc' back what l n there _ room amount fresh total held old new put hd =>
      exact .more (.arrive _ k acc' back what l n there rfl room amount fresh total held old new put hd)
        (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | bring _ k vk m fl cm pt pt' acc' back mint n kind token low _ room tag amount used paid hb known old new put hd =>
      exact .more (.bring _ k vk m fl cm pt pt' acc' back mint n kind token low rfl room tag amount used paid hb known old new put hd)
        (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | send _ _ _ _ _ opened => exact absurd idle opened
    | tokens _ k back mint n kind token low _ room hd hb why =>
      exact .more (.tokens _ k back mint n kind token low rfl room hd hb why) (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | create _ k vk fl cm acc' floored there number l _ some_ plain known home at_ old new put hf =>
      exact .more (.create _ k vk fl cm acc' floored there number l rfl some_ plain known home at_ old new put hf)
        (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | register _ vk reg' _ some_ put =>
      exact .more (.register _ vk reg' rfl some_ put) (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | draw _ n _ amount has held =>
      exact .more (.draw _ n rfl amount has held) (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | mint _ k reg' _ some_ hashed put =>
      exact .more (.mint _ k reg' rfl some_ hashed put) (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | bridge _ mint reg' kind _ token low hashed put =>
      exact .more (.bridge _ mint reg' kind rfl token low hashed put) (ih ⟨idle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem Step.inst {k : Nat} {c c' : Cx} {x : Left} (h : Step H Q k c x c') : c'.inst = c.inst := by cases h <;> rfl

theorem Left.zero_add (y : Left) : Left.add {} y = y := by simp [Left.add]

theorem Left.add_assoc (x y z : Left) : (x.add y).add z = x.add (y.add z) := by simp [Left.add, Nat.add_assoc]

/-- States between actions under one root are the same. -/
theorem same_of_root (nb : ¬ Broken H Q) {c d : Cx} (ic : c.op = 0#64) (id : d.op = 0#64) (i : c.inst = d.inst)
    (c₁ : ChainIn H Q Dg.zero (accBlocks c)) (c₂ : ChainIn H Q Dg.zero (topBlocks H c))
    (d₁ : ChainIn H Q Dg.zero (accBlocks d)) (d₂ : ChainIn H Q Dg.zero (topBlocks H d))
    (e : chain H (topBlocks H c) = chain H (topBlocks H d)) : SameTop c d := by
  have t := chain_eq nb c₂ d₂ e
  simp only [topBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at t
  obtain ⟨ta, tr, tv, ts, tb⟩ := t
  have a := chain_eq nb c₁ d₁ ta
  simp only [accBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at a
  exact ⟨ic, id, a.1, a.2.1, tr, i, tv, a.2.2.1, a.2.2.2, ts, tb⟩

theorem Run.trans (nb : ¬ Broken H Q) {k : Nat} {c : Cx} {x : Left} {mid : Dg} (h : Run H Q k c x mid) :
    ∀ {k' : Nat} {d : Cx} {y : Left} {post : Dg}, d.op = 0#64 → c.inst = d.inst → ChainIn H Q Dg.zero (accBlocks d) →
      ChainIn H Q Dg.zero (topBlocks H d) → chain H (topBlocks H d) = mid → Run H Q k' d y post → ∃ j, Run H Q j c (x.add y) post := by
  induction h with
  | halt c idle h₁ h₂ =>
    intro k' d y post id i d₁ d₂ e run
    rw [Left.zero_add]
    exact ⟨k', run.same (same_of_root nb id idle i.symm d₁ d₂ h₁ h₂ e)⟩
  | more step _ ih =>
    intro k' d y post id i d₁ d₂ e run
    obtain ⟨j, rest⟩ := ih id (step.inst.trans i) d₁ d₂ e run
    rw [Left.add_assoc]
    exact ⟨_, .more step rest⟩

/-- **A batch, and one from where it ends, are one batch**: the book's run on the two tapes one after the other. -/
theorem BookStep.trans (nb : ¬ Broken H Q) {pre inst mid post : Dg} {x y : Left} (one : BookStep H Q pre inst mid x)
    (two : BookStep H Q mid inst post y) : BookStep H Q pre inst post (x.add y) := by
  obtain ⟨k, c, op, ci, h₁, h₂, ep, run⟩ := one
  obtain ⟨k', d, op', di, d₁, d₂, ep', run'⟩ := two
  obtain ⟨j, all⟩ := run.trans nb op' (ci.trans di.symm) d₁ d₂ ep' run'
  exact ⟨j, c, op, ci, h₁, h₂, ep, all⟩

/-! ## A span -/

/-- A batch of a span: the root it leaves, and its claims, deposits, exits and actions. -/
structure Part where
  post : Dg
  left : Left

/-- Each batch is a run of the book from where the one before it ends. -/
def Linked (H : Comp) (Q : Asked) (inst : Dg) : Dg → List Part → Prop
  | _, [] => True
  | r, p :: ps => BookStep H Q r inst p.post p.left ∧ Linked H Q inst p.post ps

/-- The root a span ends at. -/
def lastRoot : Dg → List Part → Dg
  | r, [] => r
  | _, p :: ps => lastRoot p.post ps

/-- What a span leaves: what its batches do, in order. -/
def total : List Part → Left
  | [] => {}
  | p :: ps => p.left.add (total ps)

theorem total_append : ∀ (a b : List Part), total (a ++ b) = (total a).add (total b)
  | [], b => (Left.zero_add _).symm
  | p :: a, b => by simp only [List.cons_append, total, total_append a b, Left.add_assoc]

/-- **A span is one run**: `K` linked batches are one step of the book from the first root to the last, which leaves all they leave.
This is the run the span's one proof is of. -/
theorem span_is_one_run (nb : ¬ Broken H Q) {inst : Dg} : ∀ {ps : List Part} {r : Dg}, Linked H Q inst r ps → ps ≠ [] →
    BookStep H Q r inst (lastRoot r ps) (total ps)
  | [], _, _, ne => absurd rfl ne
  | [p], _, l, _ => by simpa only [lastRoot, total, Left.add, List.append_nil, Nat.add_zero] using l.1
  | p :: q :: ps, _, l, _ => l.1.trans nb (span_is_one_run nb l.2 (by simp))

variable {M : Type}

/-- The kernel goes through a span batch by batch: from `s` by the actions `as` to `s'`, at each batch's root when its actions end,
each batch paying its own exits. -/
def Passes (H : Comp) {P : Type} (cfg : Config) (be : Backend P) : L2State → List Part → List (List (Action P)) → L2State → Prop
  | s, [], [], s' => s = s'
  | s, p :: ps, a :: as, s' => ∃ m, applyAll cfg be s a = some m ∧ Good m ∧ rootOf H m = p.post ∧ a.length = p.left.acts ∧
      a.flatMap exitsOf = (p.left.exits.map fun e => e.pays H) ∧ Passes H cfg be m ps as s'
  | _, _, _, _ => False

theorem NextDeposits.append {cfg : Config} : ∀ {a b : List Crossing} {n : Nat}, NextDeposits H Q cfg n (a ++ b) →
    NextDeposits H Q cfg n a ∧ NextDeposits H Q cfg (n + a.length) b
  | a, b, n, h => by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (a.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this

/-- What L1 compares before it moves by one proof from the root `pre` to `post` with the outputs `outs`: that it is at `pre`; that the
outputs are of the deposits `ds` and the exits `es` it is told, `n` actions and the claims `claims`; a quorum; and the claims' account. -/
def movesL1 (H : Comp) (state pre : Dg) (outs : List Word) (n : Word) (claims : Dg) (ds es : List Crossing) (quorum : Nat)
    (signers : List Nat) (account : Option Dg) : Prop :=
  state = pre ∧ outs = n :: (claims.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)) ∧
    settlesOnL1 quorum signers claims account

/-! ## Settlement -/

theorem Step.inbox {k : Nat} {c c' : Cx} {x : Left} (h : Step H Q k c x c') : c'.inbox.toNat = c.inbox.toNat + x.deposits.length := by
  cases h <;> first | rfl | exact succ_word ‹c.inbox + 1#64 ≠ 0#64›

/-- Where a run ends: its last counters, past the deposits it took in. -/
theorem Run.ends {k : Nat} {c : Cx} {x : Left} {r : Dg} (h : Run H Q k c x r) :
    ∃ d : Cx, d.op = 0#64 ∧ ChainIn H Q Dg.zero (accBlocks d) ∧ ChainIn H Q Dg.zero (topBlocks H d) ∧ chain H (topBlocks H d) = r ∧
      d.inbox.toNat = c.inbox.toNat + x.deposits.length := by
  induction h with
  | halt c idle h₁ h₂ => exact ⟨c, idle, h₁, h₂, rfl, rfl⟩
  | more step _ ih =>
    obtain ⟨d, i, d₁, d₂, e, n⟩ := ih
    refine ⟨d, i, d₁, d₂, e, ?_⟩
    rw [n, step.inbox]; simp [Left.add, Nat.add_assoc]

variable {P : Type} {cfg : Config} {be : Backend P}

/-- The state after a batch has taken in the batch's deposits, so the next batch's are L1's next. -/
theorem BookStep.inbox (nb : ¬ Broken H Q) {pre inst post : Dg} {x : Left} (h : BookStep H Q pre inst post x) {s m : L2State}
    (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (g' : Good m) (w' : StateIn H Q m) (ri' : RootIn H Q m)
    (e' : rootOf H m = post) : m.inbox = s.inbox + x.deposits.length := by
  obtain ⟨k, c, _, _, h₁, h₂, ep, run⟩ := h
  obtain ⟨d, _, d₁, d₂, ed, n⟩ := run.ends
  have a := (rel_of_root nb g w ri h₁ h₂ (ep.trans e.symm)).inbox
  have b := (rel_of_root nb g' w' ri' d₁ d₂ (ed.trans e'.symm)).inbox
  rw [a, b, n]

/-- **The kernel goes through every root of a span** whose claims hold. -/
theorem span_passes [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst) :
    ∀ {ps : List Part} {r : Dg} {s : L2State}, Linked H Q inst r ps → (∀ y ∈ (total ps).claims, Held H Q be inst y) → Good s → StateIn H Q s →
      RootIn H Q s → rootOf H s = r → NextDeposits H Q cfg s.inbox (total ps).deposits →
      ∃ (as : List (List (Action P))) (s' : L2State), Passes H cfg be s ps as s' ∧ applyAll cfg be s as.flatten = some s' ∧ Good s' ∧
        rootOf H s' = lastRoot r ps
  | [], _, s, _, _, g, _, _, e, _ => ⟨[], s, rfl, rfl, g, e⟩
  | p :: ps, r, s, l, held, g, w, ri, e, nd => by
    obtain ⟨nd₁, nd₂⟩ := NextDeposits.append nd
    obtain ⟨a, m, run, gm, wm, rm, em, len, ex⟩ :=
      (step_refines bc sigs l.1 (fun y h => held y (List.mem_append_left _ h)) g w ri e nd₁).resolve_left nb
    obtain ⟨as, s', pass, all, g', e'⟩ := span_passes nb bc sigs l.2 (fun y h => held y (List.mem_append_right _ h)) gm wm rm em
      (by rw [l.1.inbox nb g w ri e gm wm rm em]; exact nd₂)
    exact ⟨a :: as, s', ⟨m, run, gm, em, len, ex, pass⟩, applyAll_append run all, g', e'⟩

/-- **A span settles on L1 by one proof.** L1 was at `state` and moved: it checked one proof of the step book, from `pre` to `post`, and
made the comparisons of `movesL1` with the deposits and the exits of the whole span and with the claims it established by the calls `cs`.
Then
* `n` actions of the kernel take L1's state to the one under `post`, taking in those deposits and paying those exits, on what L1 itself
  saw; no signer is trusted for it;
* and if `ps` are the span's batches, each checked by whoever took it before (linked from `pre` to `post`, with the claims and the
  deposits of the span), then L1's settlement goes through the root each of them left, by that batch's actions and with that batch's exits. -/
theorem span_settles_on_l1 (bc : BookCfg H Q cfg) (N : Native M) {state pre inst post claims : Dg} {x : Left} (h : BookStep H Q pre inst post x)
    (hin : zeroAc.In H Q x) {n : Word} {ds es : List Crossing} (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    {cs : List (Call M)} (hq : Hashing H Q N inst cs) {quorum : Nat} {signers : List Nat}
    (moved : movesL1 H state pre (zeroAc.after H x).words n claims ds es quorum signers (established H N inst Dg.zero cs))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = state) (nd : NextDeposits H Q cfg s.inbox ds) :
    Broken H Q ∨
      (∃ (acts : List (Action (Seen M))) (s' : L2State), applyAll cfg (l1Backend H Q N inst) s acts = some s' ∧ Good s' ∧ rootOf H s' = post ∧
        w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays H) ∧
      ∀ ps : List Part, Linked H Q inst pre ps → lastRoot pre ps = post → ChainIn H Q Dg.zero (total ps).claims →
        chain H (total ps).claims = claims → (total ps).deposits = ds →
        ∃ (as : List (List (Action (Seen M)))) (s' : L2State), Passes H cfg (l1Backend H Q N inst) s ps as s' ∧
          applyAll cfg (l1Backend H Q N inst) s as.flatten = some s' ∧ rootOf H s' = post := by
  haveI : Nonempty (Seen M) := ⟨.oneTime default []⟩
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨at_, outs, settled⟩ := moved
  refine .inr ⟨?_, fun ps l last hc ec ed => ?_⟩
  · obtain ⟨acts, s', run, g', _, _, e', len, ex⟩ :=
      (l1_claims_chain_settles bc N h hin hd he outs hq settled g w ri (e.trans at_) nd).resolve_left nb
    exact ⟨acts, s', run, g', e', len, ex⟩
  · have held : ∀ y ∈ (total ps).claims, Held H Q (l1Backend H Q N inst) inst y := by
      intro y m
      rcases settled.2 with z | a
      · exact absurd (ec.trans z) (chain_ne_zero nb hc fun q => by rw [q] at m; cases m)
      · obtain ⟨bundle, f, _, q⟩ := established_eq a
        rw [chain_eq nb hc (hq _ f).2 (ec.trans q)] at m
        obtain ⟨d, hd', rfl⟩ := List.mem_map.1 m
        exact Discharge.held (List.all_eq_true.1 (found_ok f) d hd') ((hq _ f).1 d hd')
    obtain ⟨as, s', pass, all, _, e'⟩ := span_passes nb bc (l1Backend_sigs N inst) l held g w ri (e.trans at_) (by rw [ed]; exact nd)
    exact ⟨as, s', pass, all, e'.trans last⟩

/-! ## What does not settle -/

/-- **A batch's claims left out.** The proof is of the batches `a`, `p` and `b`, and `p` has claims. L1 established those of `a` and `b`
alone. With every member's signature it refuses the span. -/
#tooth tooth_span_leaves_out_a_batchs_claims : ∀ (N : Native M) {inst : Dg} {a b : List Part} {p : Part} {cs : List (Call M)},
    p.left.claims ≠ [] → ChainIn H Q Dg.zero (total (a ++ p :: b)).claims → ChainIn H Q Dg.zero (total (a ++ b)).claims →
    established H N inst Dg.zero cs = some (chain H (total (a ++ b)).claims) → ∀ n : Nat,
    Broken H Q ∨ ¬ settlesOnL1 n (List.range n) (chain H (total (a ++ p :: b)).claims) (established H N inst Dg.zero cs) := by
  intro N inst a b p cs ne hall hless est n
  by_cases nb : Broken H Q
  · exact .inl nb
  have longer : (total (a ++ p :: b)).claims.length = (total (a ++ b)).claims.length + p.left.claims.length := by
    simp only [total_append, total, Left.add, List.length_append]; omega
  have pos := List.length_pos_iff.2 ne
  refine .inr fun st => ?_
  rcases st.2 with z | q
  · exact chain_ne_zero nb hall (fun q => by rw [q, List.length_nil] at longer; omega) z
  · rw [est] at q
    have := congrArg List.length (chain_eq nb hless hall (Option.some.inj q))
    omega

/-- **A batch's exits left out.** The proof is of `a`, `p` and `b`, and `p` pays somebody; L1 is told the exits of `a` and `b`. -/
#tooth tooth_span_leaves_out_a_batchs_exits : ∀ {state pre claims : Dg} {a b : List Part} {p : Part} {n : Word} {ds : List Crossing}
    {account : Option Dg}, p.left.exits ≠ [] → ChainIn H Q Dg.zero (outBlocks (total (a ++ p :: b)).exits) →
    ChainIn H Q Dg.zero (outBlocks (total (a ++ b)).exits) → ∀ k : Nat,
    Broken H Q ∨ ¬ movesL1 H state pre (zeroAc.after H (total (a ++ p :: b))).words n claims ds (total (a ++ b)).exits k (List.range k) account := by
  intro state pre claims a b p n ds account ne hall hless k
  by_cases nb : Broken H Q
  · exact .inl nb
  refine .inr fun m => ?_
  have e := outBlocks_inj (chain_eq nb hall hless (outs_eq m.2.1).2.2.2)
  have longer : (total (a ++ p :: b)).exits.length = (total (a ++ b)).exits.length + p.left.exits.length := by
    simp only [total_append, total, Left.add, List.length_append]; omega
  have pos := List.length_pos_iff.2 ne
  rw [e] at longer; omega

/-- **A gap.** L1 is where one span ended, and the next proof starts at another root: the batches between are missing, or are not this
ledger's. Whoever signs, L1 does not move. -/
#tooth tooth_span_after_a_gap : ∀ {pre r claims : Dg} {ps : List Part} {outs : List Word} {n : Word} {ds es : List Crossing}
    {account : Option Dg}, r ≠ lastRoot pre ps → ∀ k : Nat, ¬ movesL1 H (lastRoot pre ps) r outs n claims ds es k (List.range k) account :=
  fun ne _ m => ne m.1.symm

/-- The hypotheses are met: a tick and a tick are two linked batches, and one run of two actions. -/
theorem a_span (c : Cx) (idle : c.op = 0#64) (r₁ : c.slot + 1#64 ≠ 0#64) (r₂ : c.slot + 1#64 + 1#64 ≠ 0#64) :
    ∃ r₀ r₁ r₂ : Dg, Linked H (fun _ _ => True) c.inst r₀ [⟨r₁, { acts := 1 }⟩, ⟨r₂, { acts := 1 }⟩] := by
  have four : ∀ l : List Dg, ∀ x, ChainIn H (fun _ _ => True) x l := fun l => by
    induction l with
    | nil => exact fun _ => trivial
    | cons y l ih => exact fun _ => ⟨trivial, ih _⟩
  exact ⟨_, _, _, ⟨4, c, idle, rfl, four _ _, four _ _, rfl, a_run c idle r₁⟩,
    ⟨4, { c with slot := c.slot + 1#64 }, idle, rfl, four _ _, four _ _, rfl, a_run _ idle r₂⟩, trivial⟩

#assert_std_axioms Run.same Run.trans BookStep.trans span_is_one_run BookStep.inbox span_passes span_settles_on_l1
  tooth_span_leaves_out_a_batchs_claims tooth_span_leaves_out_a_batchs_exits tooth_span_after_a_gap a_span

end PanZk.Zkvm.SolanaSquared.Book
