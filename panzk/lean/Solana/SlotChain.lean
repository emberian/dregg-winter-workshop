-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.BankKey
import PanZk.Solana.FoldJoin

/-!
# A slot's flat bank-step proof is a leaf of the bank fold, and a tree of them is a chain of banks

The recursive cycle accepts a tree of applications of the fold's Join program
(`PanZk.Solana.FoldJoin.joinCircuit`) whose leaves are starts its registration admits
(`CycleSound.Experiment.start`). `Solana.FoldChain.fold_sound` holds for any start predicate whose
starts satisfy the fold's invariant `Inv`. This module names the start a slot leaf states and
proves what a tree of them is.

* `BankCircuit`: a bank circuit as a leaf sees it, the public words it proves and where they hold
  the parent and child bank hashes. `wholeStep` and `openStep` are today's per-slot emitted
  circuits (`BankStep.stepCircuit shape`, `BankOpen.stepCircuit shape`, for a shape that checks);
  a slot-independent bank circuit is another value. `Whole` and `Roots` are its front-end theorem,
  over whole images or over root records (`wholeStep_whole`, `openStep_roots`).
* `OneBank s h0 h`: the fold's state words `s` are a chain of one bank (`banks`, `k = 1`) from
  `h0` to `h`. `SlotStart c s`: some public words `c` proves, and `OneBank` of their two hashes.
  A verified leaf's rows enforce `OneBank` between the flat proof's public words and its start.
* `slotStart_inv`: for `c.Whole`, `SlotStart c s → Inv (dec s) ∧ s.length = stateWords`;
  it is `fold_sound`'s hypothesis `st`.
* `chain_of_slots`: a run of the cycle whose leaves are `SlotStart c`, with no Step and the fold's
  Join relation (any `J` performing `Fold.JAct`), ends at a chain of exactly `log.size + 1` banks
  (as many as the run has leaves): a `Chain.Receipt` of that many blocks from any checkpoint at
  `h0` to `h`, or a SHA-256 collision is exhibited. `chain_of_slots_join` is it at the registered
  Join program, `fold_sound`'s `hJ` discharged by `joinCircuit_jact`. `slots_reached` is it for an
  accepted cycle receipt, through `CycleSound.reaches`.

The tree-opened step proves `Root.Step`, a step over BLAKE3 root records, and `Inv`'s chains of
banks (`FoldChain.BankInv`) are over whole images; a root-record step is not one
(`BankKey.bank_root` goes the other way). So for tree-opened leaves the invariant is generalised
over the chain kind instead: `RootInv` is `BankInv` with `Root.Chain`, and `open_slots_inv`
proves it of every state a run of tree-opened leaves reaches, for any Step relation performing
`Fold.Acts` and any Join performing `Fold.JAct`: from a chain of banks the only action a Step can
take is `begin` (every other action requires a run of changes), and the only Join of two chains
of banks is `chain`. `open_chain_of_slots` and `open_slots_reached` are the count and the receipt over root records.
-/

namespace Solana.SlotChain

open PanZk.Solana.Fold (Word dec stateWords Act Acts JAct)
open PanZk.Zkvm.CycleSound (Run Log JoinRelation)
open FoldChain (Inv BankInv Opened)
open BankKey (Bank RootBank parentHash childHash)
open Chain (State Collision)
open PanZk.Solana.BankSlab (Raw serialize bankHash)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## The start a slot leaf states -/

/-- `BankInv` over root records: a `Root.Chain` of `k` banks from a bank whose hash is `h0` (whose
vector is opened from `h0` once the chain is not empty) to a bank whose hash is `h`. -/
def RootInv (h0 h : Bytes) (k : Nat) : Prop :=
  ∃ (s0 s : State) (bs : List Root.Block), bs.length = k ∧ s0.hash = h0 ∧ Root.Chain s0 bs s ∧
    s.hash = h ∧ (k ≠ 0 → Opened h0 s0.raw)

/-- **A bank circuit as a slot leaf sees it**: the public words of which some trace satisfies the
circuit (`Proved`), and where in them the parent and the child bank hashes are. Today's circuits
are emitted per slot from the slot's change table (`wholeStep`, `openStep`: some shape that checks
and a trace of its circuit); a slot-independent bank circuit is one more value of this structure,
its shape a committed part of its public words. -/
structure BankCircuit where
  Proved : List Word → Prop
  parent : List Word → Bytes
  child : List Word → Bytes

/-- The circuit's front-end theorem, whole images: proved public words are the fold's chain of one
bank between the two hashes they hold. Who discharges it: the circuit's soundness
(`wholeStep_whole` for the emitted whole-image step). -/
def BankCircuit.Whole (c : BankCircuit) : Prop :=
  ∀ p, c.Proved p → BankInv (c.parent p) (c.child p) 1

/-- The circuit's front-end theorem over root records: proved public words are a chain of one
bank over BLAKE3 root records between the two hashes. Who discharges it: the circuit's soundness
(`openStep_roots` for the emitted tree-opened step). -/
def BankCircuit.Roots (c : BankCircuit) : Prop :=
  ∀ p, c.Proved p → RootInv (c.parent p) (c.child p) 1

/-- **The fold's state words of one bank.** `s` has the fold's width and decodes to a chain of one
bank from `h0` to `h`. A verified leaf's rows enforce it between the flat proof's public words and
its stated start. -/
def OneBank (s : List Word) (h0 h : Bytes) : Prop :=
  s.length = stateWords ∧ (dec s).banks = true ∧ (dec s).k = 1 ∧ (dec s).h0 = h0 ∧ (dec s).h = h

/-- **A slot leaf's start**: some public words the bank circuit `c` proves, and `s` is the chain of
one bank they name. -/
def SlotStart (c : BankCircuit) (s : List Word) : Prop :=
  ∃ p, c.Proved p ∧ OneBank s (c.parent p) (c.child p)

/-- The emitted whole-image bank step: some shape that checks and a trace of its circuit. -/
def wholeStep : BankCircuit where
  Proved p := ∃ (shape : BankKey.Shape) (w : Nat → Word),
    BankKey.shapeOk shape = true ∧ (PanZk.Solana.BankStep.stepCircuit shape).Sat p w
  parent := parentHash
  child := childHash

/-- The emitted tree-opened bank step: some shape that checks and a trace of its circuit. -/
def openStep : BankCircuit where
  Proved p := ∃ (shape : BankKey.OpenShape) (w : Nat → Word),
    PanZk.Solana.BankOpen.openShapeOk shape = true ∧ (PanZk.Solana.BankOpen.stepCircuit shape).Sat p w
  parent := parentHash
  child := childHash

/-- **The emitted whole-image step is a fold bank**, by `BankKey.step_pub` and `bank_fold`. -/
theorem wholeStep_whole : wholeStep.Whole := by
  intro p ⟨shape, w, ok, sat⟩
  simp only [BankKey.shapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact BankKey.bank_fold (BankKey.step_pub sat (fun c hc => BankKey.changeOk_wf (ok.1 c hc)) ok.2)

/-- **The emitted tree-opened step is a bank over root records**, by `BankKey.open_pub`. -/
theorem openStep_roots : openStep.Roots := by
  intro p ⟨shape, w, ok, sat⟩
  simp only [PanZk.Solana.BankOpen.openShapeOk, List.all_eq_true] at ok
  obtain ⟨pr, cr, d, st, op⟩ := BankKey.open_pub (fun c hc => PanZk.Solana.BankOpen.openChangeOk_wf (ok c hc))
    (fun c hc => PanZk.Solana.BankOpen.openChangeOk_read (ok c hc)) sat
  exact ⟨⟨parentHash p, pr⟩, ⟨childHash p, cr⟩, [⟨BankKey.signatures p, BankKey.lastHash p, d⟩],
    rfl, rfl, Root.Chain.snoc (Root.Chain.nil _) st, rfl, fun _ => op⟩

/-- **A slot leaf is a start of the fold.** The hypothesis `st` of `FoldChain.fold_sound` at
`St := SlotStart c`, for any bank circuit with its whole-image front-end theorem. -/
theorem slotStart_inv {c : BankCircuit} (hc : c.Whole) {s : List Word} (h : SlotStart c s) :
    Inv (dec s) ∧ s.length = stateWords := by
  obtain ⟨p, pr, len, hb, hk, h0, hh⟩ := h
  refine ⟨.inl ⟨hb, ?_⟩, len⟩
  rw [hk, h0, hh]
  exact hc p pr

/-- A slot leaf's start is a chain of one bank of the fold's width. -/
theorem slotStart_one {c : BankCircuit} {s : List Word} (h : SlotStart c s) :
    s.length = stateWords ∧ (dec s).banks = true ∧ (dec s).k = 1 := by
  obtain ⟨_, _, len, hb, hk, _⟩ := h
  exact ⟨len, hb, hk⟩

/-- A slot leaf's start is a chain of one bank over root records. -/
theorem slotStart_roots {c : BankCircuit} (hc : c.Roots) {s : List Word} (h : SlotStart c s) :
    s.length = stateWords ∧ (dec s).banks = true ∧ RootInv (dec s).h0 (dec s).h (dec s).k := by
  obtain ⟨p, pr, len, hb, hk, h0, hh⟩ := h
  refine ⟨len, hb, ?_⟩
  rw [hk, h0, hh]
  exact hc p pr

/-! ## Counting the banks of a tree of slot leaves -/

/-- From a chain of banks a Step application can only `begin` a new chain. -/
theorem act_of_banks {s t : PanZk.Solana.Fold.St} (a : Act s t) (hb : s.banks = true) :
    t.banks = true ∧ t.k = 0 ∧ t.h0 = t.h ∧ t.h.length = 32 := by
  cases a with
  | begin _ h hl tb th0 th tk => exact ⟨tb, tk, th0.trans th.symm, th ▸ hl⟩
  | openChange _ _ _ h => rw [hb] at h; cases h
  | chunkPush _ h => rw [hb] at h; cases h
  | chunkRoot _ h => rw [hb] at h; cases h
  | mergePush _ _ _ h => rw [hb] at h; cases h
  | mergeRoot _ _ h => rw [hb] at h; cases h
  | finishOld _ f => have := f.work; rw [hb] at this; cases this
  | finishNew _ f => have := f.work; rw [hb] at this; cases this
  | close h => rw [hb] at h; cases h

/-- From a chain of banks a sequence of Step actions stays put or ends at an empty chain. -/
theorem acts_of_banks {s t : PanZk.Solana.Fold.St} (a : Acts s t) (hb : s.banks = true) :
    t = s ∨ (t.banks = true ∧ t.k = 0 ∧ t.h0 = t.h) := by
  induction a with
  | refl => exact .inl rfl
  | cons a _ ih =>
    obtain ⟨mb, mk, mh, -⟩ := act_of_banks a hb
    rcases ih mb with e | r
    · exact .inr (e ▸ ⟨mb, mk, mh⟩)
    · exact .inr r

/-- A Join of two chains of banks is `chain`: the left ends where the right starts and the
counts add. -/
theorem jact_of_banks {a b c : PanZk.Solana.Fold.St} (j : JAct a b c) (ha : a.banks = true)
    (hb : b.banks = true) : c.banks = true ∧ a.h = b.h0 ∧ c.h0 = a.h0 ∧ c.h = b.h ∧ c.k = a.k + b.k := by
  cases j with
  | concat ha' => rw [ha] at ha'; cases ha'
  | close _ _ _ _ _ hb' => rw [hb] at hb'; cases hb'
  | chain _ _ hab cb ch0 ch ck => exact ⟨cb, hab, ch0, ch, ck⟩

/-- **Leaves count banks.** In a run with no Step and a Join performing `Fold.JAct`, whose
starts are chains of one bank of the fold's width, every state reached is a chain of banks of
the fold's width with one bank per leaf: `log.size + 1`. -/
theorem slots_count {J : List Word → List Word → List Word → List Word → Prop}
    (hJ : ∀ l r x t, l.length = stateWords → J l r x t → JAct (dec l) (dec r) (dec t))
    (lenJ : ∀ l r x t, J l r x t → t.length = stateWords)
    {St : List Word → Prop}
    (hst : ∀ s, St s → s.length = stateWords ∧ (dec s).banks = true ∧ (dec s).k = 1)
    {log : Log} {fin : List Word} (run : Run (fun _ _ _ => False) J St log fin) :
    fin.length = stateWords ∧ (dec fin).banks = true ∧ (dec fin).k = log.size + 1 := by
  induction run with
  | leaf h => exact ⟨(hst _ h).1, (hst _ h).2.1, (hst _ h).2.2⟩
  | step _ rel => exact rel.elim
  | join _ _ rel ihl ihr =>
    obtain ⟨cb, -, -, -, ck⟩ := jact_of_banks (hJ _ _ _ _ ihl.1 rel) ihl.2.1 ihr.2.1
    refine ⟨lenJ _ _ _ _ rel, cb, ?_⟩
    rw [ck, ihl.2.2, ihr.2.2]
    simp only [Log.size]
    omega

/-- **A tree of slot leaves is a chain of as many banks.** A run with no Step relation, a Join
performing `Fold.JAct` on states of the fold's width, and `SlotStart` leaves ends at state words of
the fold's width that decode to a chain of `log.size + 1` banks; from any checkpoint holding its
first bank hash `h0` it is a `Chain.Receipt` of that many blocks to its last bank hash `h`, or a
SHA-256 collision is exhibited. `fold_sound` and `receipt_of` at `St := SlotStart`. Who
discharges `hJ` and `lenJ`: the Join program's soundness and its ports (`chain_of_slots_join` at
`joinCircuit`). -/
theorem chain_of_slots {c : BankCircuit} (hc : c.Whole)
    {J : List Word → List Word → List Word → List Word → Prop}
    (hJ : ∀ l r x t, l.length = stateWords → J l r x t → JAct (dec l) (dec r) (dec t))
    (lenJ : ∀ l r x t, J l r x t → t.length = stateWords)
    {log : Log} {fin : List Word} (run : Run (fun _ _ _ => False) J (SlotStart c) log fin) :
    fin.length = stateWords ∧ (dec fin).banks = true ∧ (dec fin).k = log.size + 1 ∧
      ((∀ cp : Chain.Checkpoint, cp.bank = (dec fin).h0 →
          ∃ bs : List Chain.Block, bs.length = log.size + 1 ∧ Chain.Receipt cp bs (dec fin).h) ∨
        Collision) := by
  obtain ⟨len, hb, hk⟩ := slots_count hJ lenJ
    (fun _ h => slotStart_one h) run
  obtain ⟨-, inv⟩ := FoldChain.fold_sound (R := fun _ _ _ => False) (J := J) (n := stateWords)
    (fun _ _ _ h => h.elim) hJ (fun _ _ _ h => h.elim) lenJ (St := SlotStart c)
    (fun _ h => slotStart_inv hc h) run
  refine ⟨len, hb, hk, inv.imp (fun i cp hcp => ?_) id⟩
  rw [← hk]
  exact FoldChain.receipt_of i hb (by rw [hk]; omega) cp hcp

/-- The registered Join relation ends at state words of the fold's width. -/
theorem join_length {l r x t : List Word}
    (h : JoinRelation PanZk.Solana.FoldJoin.joinCircuit PanZk.Solana.FoldJoin.joinPorts l r x t) :
    t.length = stateWords := by
  obtain ⟨w, -, -, -, -, hout⟩ := h
  rw [← hout]
  simp [PanZk.Solana.FoldJoin.joinPorts]

/-- **`chain_of_slots` at the registered Join program.** Nothing is assumed beyond the run: the
Join's hypothesis is `FoldJoin.joinCircuit_jact`. -/
theorem chain_of_slots_join {c : BankCircuit} (hc : c.Whole) {log : Log} {fin : List Word}
    (run : Run (fun _ _ _ => False)
      (JoinRelation PanZk.Solana.FoldJoin.joinCircuit PanZk.Solana.FoldJoin.joinPorts) (SlotStart c) log fin) :
    fin.length = stateWords ∧ (dec fin).banks = true ∧ (dec fin).k = log.size + 1 ∧
      ((∀ cp : Chain.Checkpoint, cp.bank = (dec fin).h0 →
          ∃ bs : List Chain.Block, bs.length = log.size + 1 ∧ Chain.Receipt cp bs (dec fin).h) ∨
        Collision) :=
  chain_of_slots hc (fun _ _ _ _ hl h => PanZk.Solana.FoldJoin.joinCircuit_jact h hl)
    (fun _ _ _ _ h => join_length h) run

/-- **Any start whose states satisfy `Inv` and are chains of banks reaches a receipt.** For a
run with any Step relation performing `Fold.Acts` and any Join performing `Fold.JAct` (the fold's
own programs, `stepCircuit_acts` and `joinCircuit_jact`), from starts that satisfy `Inv`, a final
state that decodes to a chain of `k ≠ 0` banks is a `Chain.Receipt` of `k` blocks from any
checkpoint at its `h0` to its `h`, or a SHA-256 collision is exhibited. The receiver reads
`banks` and `k` from the final state words. -/
theorem receipt_of_run {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    (hR : ∀ s x t, R s x t → Acts (dec s) (dec t))
    (hJ : ∀ l r x t, l.length = stateWords → J l r x t → JAct (dec l) (dec r) (dec t))
    (lenR : ∀ s x t, R s x t → t.length = stateWords) (lenJ : ∀ l r x t, J l r x t → t.length = stateWords)
    {St : List Word → Prop} (st : ∀ s, St s → Inv (dec s) ∧ s.length = stateWords)
    {log : Log} {fin : List Word} (run : Run R J St log fin)
    (hb : (dec fin).banks = true) (hk : (dec fin).k ≠ 0) (cp : Chain.Checkpoint) (hcp : cp.bank = (dec fin).h0) :
    (∃ bs : List Chain.Block, bs.length = (dec fin).k ∧ Chain.Receipt cp bs (dec fin).h) ∨ Collision := by
  obtain ⟨-, inv⟩ := FoldChain.fold_sound hR hJ lenR lenJ st run
  exact inv.imp (fun i => FoldChain.receipt_of i hb hk cp hcp) id

/-! ## Tree-opened leaves: the invariant over root records -/

theorem root_chain_nil {s t : State} (h : Root.Chain s [] t) : s = t := by
  generalize e : ([] : List Root.Block) = l at h
  cases h with
  | nil => rfl
  | snoc _ _ => simp at e

theorem root_last_opened {s0 s : State} {bs : List Root.Block} (h : Root.Chain s0 bs s) (ne : bs ≠ []) :
    Opened s.hash s.raw := by
  cases h with
  | nil => exact absurd rfl ne
  | @snoc m t bs' b _ st =>
    exact ⟨PanZk.Passkey.sha256 (m.hash ++ PanZk.Solana.BankSlab.le64 b.signatures ++ b.last),
      Chain.sha256_length _, st.hash⟩

/-- Two chains of banks over root records that meet are one, or a SHA-256 collision is
exhibited: `FoldChain.jact_inv`'s `chain` case over root records. -/
theorem rootInv_chain {a0 a b0 b : Bytes} {ka kb : Nat} (ia : RootInv a0 a ka) (ib : RootInv b0 b kb)
    (hab : a = b0) : RootInv a0 b (ka + kb) ∨ Collision := by
  obtain ⟨s0, s, bs, len, h0, chainA, hs, opA⟩ := ia
  obtain ⟨t0, t, bs', len', h0', chainB, ht, opB⟩ := ib
  by_cases kb0 : kb = 0
  · subst kb0
    have bs0 : bs' = [] := List.eq_nil_of_length_eq_zero len'
    subst bs0
    have e := root_chain_nil chainB
    subst e
    exact .inl ⟨s0, s, bs, by simp [len], h0, chainA, by rw [hs, ← ht, h0', hab], fun k => opA k⟩
  · by_cases ka0 : ka = 0
    · subst ka0
      have bs0 : bs = [] := List.eq_nil_of_length_eq_zero len
      subst bs0
      have e := root_chain_nil chainA
      subst e
      exact .inl ⟨t0, t, bs', by simp [len'], by rw [h0', ← hab, ← hs, h0], chainB, ht,
        fun _ => by rw [← h0, hs, hab]; exact opB kb0⟩
    · obtain ⟨x, xl, hx⟩ := root_last_opened chainA (by intro e; rw [e] at len; exact ka0 len.symm)
      obtain ⟨y, yl, hy⟩ := opB kb0
      rcases Chain.open_binds (xl.trans yl.symm) (hx.symm.trans (hs.trans (hab.trans hy))) with
        ⟨_, r⟩ | col
      · have e : s = t0 := FoldChain.state_eq (hs.trans (hab.trans h0'.symm)) r
        subst e
        exact .inl ⟨s0, t, bs ++ bs', by simp [len, len'], h0,
          BankKey.root_chain_append chainA chainB, ht, fun _ => opA ka0⟩
      · exact .inr col

/-- **Every state a run of tree-opened leaves reaches is a chain of banks over root records**, or
a SHA-256 collision is exhibited. Any Step relation performing `Fold.Acts` (from a chain of banks
it can only `begin` an empty chain) and any Join performing `Fold.JAct` (of two chains of banks,
`chain`). -/
theorem open_slots_inv {c : BankCircuit} (hc : c.Roots) {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    (hR : ∀ s x t, R s x t → Acts (dec s) (dec t))
    (hJ : ∀ l r x t, l.length = stateWords → J l r x t → JAct (dec l) (dec r) (dec t))
    (lenR : ∀ s x t, R s x t → t.length = stateWords) (lenJ : ∀ l r x t, J l r x t → t.length = stateWords)
    {log : Log} {fin : List Word} (run : Run R J (SlotStart c) log fin) :
    fin.length = stateWords ∧ (dec fin).banks = true ∧
      (RootInv (dec fin).h0 (dec fin).h (dec fin).k ∨ Collision) := by
  induction run with
  | leaf h => obtain ⟨l, b, i⟩ := slotStart_roots hc h; exact ⟨l, b, .inl i⟩
  | step _ rel ih =>
    obtain ⟨-, hb, inv⟩ := ih
    refine ⟨lenR _ _ _ rel, ?_⟩
    rcases acts_of_banks (hR _ _ _ rel) hb with e | ⟨tb, tk, th⟩
    · rw [e]; exact ⟨hb, inv⟩
    · refine ⟨tb, .inl ⟨⟨_, fun _ => 0⟩, ⟨_, fun _ => 0⟩, [], tk.symm, rfl, .nil _, th, fun k => ?_⟩⟩
      rw [tk] at k; exact absurd rfl k
  | join _ _ rel ihl ihr =>
    obtain ⟨cb, hab, ch0, ch, ck⟩ := jact_of_banks (hJ _ _ _ _ ihl.1 rel) ihl.2.1 ihr.2.1
    refine ⟨lenJ _ _ _ _ rel, cb, ?_⟩
    rcases ihl.2.2 with a | c
    · rcases ihr.2.2 with b | c
      · rw [ch0, ch, ck]; exact rootInv_chain a b hab
      · exact .inr c
    · exact .inr c

/-- **The count and the receipt for tree-opened leaves.** With no Step relation and a Join
performing `Fold.JAct`, a run of tree-opened leaves ends at a chain over root records of
`log.size + 1` banks from a state that opens from any checkpoint at its `h0`, to its `h`, or a
SHA-256 collision is exhibited. -/
theorem open_chain_of_slots {c : BankCircuit} (hc : c.Roots)
    {J : List Word → List Word → List Word → List Word → Prop}
    (hJ : ∀ l r x t, l.length = stateWords → J l r x t → JAct (dec l) (dec r) (dec t))
    (lenJ : ∀ l r x t, J l r x t → t.length = stateWords)
    {log : Log} {fin : List Word} (run : Run (fun _ _ _ => False) J (SlotStart c) log fin) :
    fin.length = stateWords ∧ (dec fin).banks = true ∧ (dec fin).k = log.size + 1 ∧
      ((∀ cp : Chain.Checkpoint, cp.bank = (dec fin).h0 →
          ∃ (s0 s : State) (bs : List Root.Block), bs.length = log.size + 1 ∧ Chain.Opens cp s0 ∧
            Root.Chain s0 bs s ∧ s.hash = (dec fin).h) ∨
        Collision) := by
  obtain ⟨len, hb, hk⟩ := slots_count hJ lenJ
    (fun _ h => slotStart_one h) run
  obtain ⟨-, -, inv⟩ := open_slots_inv hc (R := fun _ _ _ => False) (fun _ _ _ h => h.elim) hJ
    (fun _ _ _ h => h.elim) lenJ run
  refine ⟨len, hb, hk, inv.imp (fun i cp hcp => ?_) id⟩
  obtain ⟨s0, s, bs, l, h0, ch, hs, op⟩ := i
  obtain ⟨x, xl, hx⟩ := op (by rw [hk]; omega)
  exact ⟨s0, s, bs, l.trans hk, ⟨h0.trans hcp.symm, x, xl, hcp.trans hx⟩, ch, hs⟩

/-! ## An accepted cycle receipt of slot leaves -/

section Reached

open PanZk.Zkvm.CycleSound (Residual Decision Failure Experiment Leaf Compress Combine Play Frame Kind reaches)
open PanZk.Zkvm.CycleCounter (Counter value)
open PanZk.Solana.FoldJoin (joinCircuit joinPorts)

variable {ι A : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
  {deg : Nat} {p : Play ι deg} {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind} {count : Counter}
  {coins : List PanZk.Zkvm.LineFold.E}

/-- **An accepted cycle receipt of whole-image slot leaves is a chain of banks.** A registration
whose leaves state `SlotStart c` starts under the anchor `a` (`hst`; for
`CycleBase.registered e kb (SlotStart c) sh` it is `fun _ h => h`), `c` a bank circuit with its
front-end theorem `hc`, with no Step relation and the fold's
Join program: an accepted receipt of size `value count` outside the failure event ends at state
words that decode to a chain of `value count + 1` banks, a `Chain.Receipt` of that many blocks from
any checkpoint at its `h0` to its `h`, or a SHA-256 collision is exhibited. Who discharges the
hypotheses: `res` and `clean` are `CycleSound.reaches`' premises, at any line degree (`res` for
slot leaves under the bank fold's Join keys is `Solana.SlotLeaf.slot_residual`, whose `base` is
`SlotLeaf.slot_base`; `clean`'s failures are counted by `SlotLeaf.slot_failures`); `ok` is the
receiver's acceptance; `hst` the registration's start. -/
theorem slots_reached {c : BankCircuit} (hc : c.Whole)
    (res : Residual (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p κ count coins)
    (hst : ∀ s, e.start a s → SlotStart c s) :
    f.state.length = stateWords ∧ (dec f.state).banks = true ∧ (dec f.state).k = value count + 1 ∧
      ((∀ cp : Chain.Checkpoint, cp.bank = (dec f.state).h0 →
          ∃ bs : List Chain.Block, bs.length = value count + 1 ∧ Chain.Receipt cp bs (dec f.state).h) ∨
        Collision) := by
  obtain ⟨log, size, run, -⟩ := reaches res ok clean
  rw [← size]
  exact chain_of_slots_join hc (run.weaken hst)

/-- **The same for tree-opened slot leaves**: a chain over root records of `value count + 1`
banks from a state that opens from any checkpoint at `h0`, to `h`, or a SHA-256 collision. -/
theorem open_slots_reached {c : BankCircuit} (hc : c.Roots)
    (res : Residual (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p κ count coins)
    (hst : ∀ s, e.start a s → SlotStart c s) :
    f.state.length = stateWords ∧ (dec f.state).banks = true ∧ (dec f.state).k = value count + 1 ∧
      ((∀ cp : Chain.Checkpoint, cp.bank = (dec f.state).h0 →
          ∃ (s0 s : State) (bs : List Root.Block), bs.length = value count + 1 ∧ Chain.Opens cp s0 ∧
            Root.Chain s0 bs s ∧ s.hash = (dec f.state).h) ∨
        Collision) := by
  obtain ⟨log, size, run, -⟩ := reaches res ok clean
  rw [← size]
  exact open_chain_of_slots hc (fun _ _ _ _ hl h => PanZk.Solana.FoldJoin.joinCircuit_jact h hl)
    (fun _ _ _ _ h => join_length h) (run.weaken hst)

end Reached

#assert_std_axioms acts_of_banks open_slots_inv open_chain_of_slots slots_reached open_slots_reached

#assert_std_axioms wholeStep_whole openStep_roots slotStart_inv slotStart_one slotStart_roots act_of_banks jact_of_banks slots_count chain_of_slots
  join_length chain_of_slots_join receipt_of_run root_chain_nil root_last_opened rootInv_chain

end Solana.SlotChain
