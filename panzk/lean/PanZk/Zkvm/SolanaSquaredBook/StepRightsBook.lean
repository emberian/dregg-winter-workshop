-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Sound
import Dsig.Tactics.StdAxioms

/-!
# Signed bearer balances in the step book

A cell lives at a plain VK address. Its whole VK is registered. The first
word names the asset and the rest bind its opening. The other
three words of the initial commitment and the creation number name the
holder. The first word starts at zero. Each update is a zero-flow leg
whose claim fixes both commitments. The receiver reads the difference
as an integer and checks the sum for each asset in that transaction.

The table lists all cells live at any point during the batch, including
those issued and retired within it, with zero before creation. A notes account is one holder. Adding its
individual notes again would double count them.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.StepRightsBook

set_option autoImplicit false

structure Cell where
  owner : Dg
  vk : Dg
  deriving DecidableEq

def Cell.key (c : Cell) (H : Comp) : Key :=
  wide (chain H (homeOf false c.vk Dg.zero ⟨0#64, c.owner.b, c.owner.c, c.owner.d⟩ c.owner.a))

/-- Read the signed word from the very VK account the step book commits. -/
def Cell.read (c : Cell) (H : Comp) (s : L2State) : Int :=
  match SolanaSquared.get (c.key H) s.accounts with
  | some (.vk v) =>
    let cm := nar v.commitment
    if v.vk = wide c.vk ∧ v.floor = none ∧ v.vk ∈ s.registry ∧
        cm.b = c.owner.b ∧ cm.c = c.owner.c ∧ cm.d = c.owner.d then cm.a.toInt else 0
  | _ => 0

def balances (H : Comp) (s : L2State) (cs : List Cell) : Balances :=
  cs.map fun c => (c.vk.a, c.read H s)

def changes (H : Comp) (s t : L2State) (cs : List Cell) : Balances :=
  cs.map fun c => (c.vk.a, c.read H t - c.read H s)

/-- The sign check on the physical commitment of a cell. -/
def valid (cfg : Config) (H : Comp) (t : L2State) (c : Cell) : Bool :=
  let n := c.read H t
  decide (n.natAbs < lim) &&
    (if isHomeSubAsset cfg (wide c.owner) c.vk.a then decide (n ≤ 0) else decide (0 ≤ n))

theorem signed_word : (0xffffffffffffffff#64).toInt = -1 := by decide

theorem net_changes (H : Comp) (s t : L2State) (cs : List Cell) (a : Asset) :
    net (changes H s t cs) a = net (balances H t cs) a - net (balances H s cs) a := by
  induction cs with
  | nil => simp [changes, balances, net]
  | cons c cs ih =>
    simp only [changes, balances, List.map_cons, net] at ih ⊢
    split <;> omega

def heldOutside (H : Comp) (s : L2State) (cs : List Cell) (k : Key) (a : Asset) : Int :=
  net (balances H s (cs.filter fun c => wide c.owner != k)) a

def issuerBalance (H : Comp) (s : L2State) (cs : List Cell) (k : Key) (a : Asset) : Int :=
  net (balances H s (cs.filter fun c => wide c.owner == k)) a

theorem holder_split (H : Comp) (s : L2State) (cs : List Cell) (k : Key) (a : Asset) :
    heldOutside H s cs k a + issuerBalance H s cs k a = net (balances H s cs) a := by
  induction cs with
  | nil => simp [heldOutside, issuerBalance, balances, net]
  | cons c cs ih =>
    unfold heldOutside issuerBalance balances at *
    by_cases h : wide c.owner = k <;>
      simp only [List.filter_cons, bne_iff_ne, beq_iff_eq, h, ne_eq, not_true_eq_false,
        not_false_eq_true, ite_true, ite_false, List.map_cons, net] <;> omega

/-- The zero-flow cell claim and the ordinary claim that authorizes it.
The transaction and slot in the two discharges are the same. -/
structure Movement where
  cell : Cell
  before : Word
  after : Word
  nonce : Word

def Movement.claim (m : Movement) (H : Comp) (tx : Dg) (slot : Word) : Discharge (Option Cell) :=
  let cm := fun n => Dg.mk n m.cell.owner.b m.cell.owner.c m.cell.owner.d
  .leg tx (nar (m.cell.key H)) (cm m.after) 0#64 0#64 0#64 (cm m.before) m.cell.vk m.nonce slot (some m.cell)

def Movement.delta (m : Movement) : Asset × Int :=
  (m.cell.vk.a, m.after.toInt - m.before.toInt)

/-- Project proof payloads to their bearer opening, or none for all
ordinary proofs. The receiver accounts for each marked leg exactly once. -/
def isCell : Discharge (Option Cell) → Bool
  | .leg _ _ _ _ _ _ _ _ _ _ (some _) => true
  | _ => false

def deltaOf : Discharge (Option Cell) → Asset × Int
  | .leg _ _ cm _ _ _ old vk _ _ _ => (vk.a, cm.a.toInt - old.a.toInt)
  | _ => (native, 0)

structure Covered (cfg : Config) (H : Comp) (cs : List Cell) (s : L2State) : Prop where
  signs : cs.all (valid cfg H s) = true
  complete : ∀ c : Cell, c.read H s ≠ 0 → c ∈ cs

/-- Check one transaction's changes against the actual cell words. The
table is the union of all live cells before and after. Unchanged rows
are omitted from the wire. -/
structure Group (H : Comp) (s t : L2State) (cs : List Cell) where
  tx : Dg
  slot : Word
  moves : List Movement
  claims : List (Discharge (Option Cell))
  unique : (moves.map fun m => (m.cell.vk.a, m.cell.owner)).Nodup
  exhaustive : claims.filter isCell = moves.map (fun m => m.claim H tx slot)
  paired : ∀ m ∈ moves, ∃ cm d₀ a d₁ old vk n,
    Discharge.leg tx m.cell.owner cm d₀ a d₁ old vk n slot none ∈ claims
  opened : ∀ m ∈ moves, m.cell.read H s = m.before.toInt ∧ m.cell.read H t = m.after.toInt
  changed : (moves.map Movement.cell).Perm (cs.filter fun c => c.read H s != c.read H t)
  flow : balanced ((claims.filter isCell).map deltaOf) = true

theorem perm_net {x y : Balances} (h : x.Perm y) (a : Asset) : net x a = net y a := by
  induction h with
  | nil => rfl
  | cons p _ ih => cases p; simp only [net, ih]
  | swap p q _ => cases p; cases q; simp only [net]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem changed_net (H : Comp) (s t : L2State) (cs : List Cell) (a : Asset) :
    net (changes H s t (cs.filter fun c => c.read H s != c.read H t)) a = net (changes H s t cs) a := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold changes at *
    by_cases same : c.read H s = c.read H t <;>
      simp only [List.filter_cons, bne_iff_ne, ne_eq, same, not_true_eq_false, not_false_eq_true,
        ite_true, ite_false, List.map_cons, net, ih, Int.sub_self, ite_self, Int.zero_add]

theorem Group.conserves {H : Comp} {s t : L2State} {cs : List Cell} (g : Group H s t cs) (a : Asset) :
    net (balances H t cs) a = net (balances H s cs) a := by
  have eq : changes H s t (g.moves.map Movement.cell) = g.moves.map Movement.delta := by
    rw [changes, List.map_map]
    apply List.map_congr_left
    intro m hm
    obtain ⟨hb, ha⟩ := g.opened m hm
    simp only [Function.comp_apply, hb, ha, Movement.delta]
  have z := balanced_net g.flow a
  rw [g.exhaustive, List.map_map] at z
  change net (g.moves.map Movement.delta) a = 0 at z
  have perm : (changes H s t (g.moves.map Movement.cell)).Perm
      (changes H s t (cs.filter fun c => c.read H s != c.read H t)) := g.changed.map _
  rw [← eq, perm_net perm, changed_net, net_changes] at z
  omega

/-- Every intermediate ledger must be covered, even when its cells
are all empty again by the end of the batch. -/
inductive Checked (cfg : Config) (H : Comp) (cs : List Cell) : L2State → L2State → Prop where
  | nil (s : L2State) (atEnd : Covered cfg H cs s) : Checked cfg H cs s s
  | cons {s m t : L2State} (start : Covered cfg H cs s) (g : Group H s m cs)
      (rest : Checked cfg H cs m t) : Checked cfg H cs s t

theorem Checked.post {cfg : Config} {H : Comp} {cs : List Cell} {s t : L2State}
    (h : Checked cfg H cs s t) : Covered cfg H cs t := by
  induction h with
  | nil _ covered => exact covered
  | cons _ _ _ ih => exact ih

theorem Checked.conserves {cfg : Config} {H : Comp} {cs : List Cell} {s t : L2State}
    (h : Checked cfg H cs s t) (a : Asset) :
    net (balances H t cs) a = net (balances H s cs) a := by
  induction h with
  | nil => rfl
  | cons _ g _ ih => exact ih.trans (g.conserves a)

/-- Conservation for a kernel run obtained by `settles_with_claims` and the
additional receiver checks on its signed cells. Ordinary assets retain the
vault equation. For every registered right starting at net zero, the sum at
all other holders (including pools) cancels the issuer's balance exactly. -/
theorem step_owing_port_conserves_non_home_and_nets_home_rights_to_zero
    {P : Type} {cfg : Config} {be : Backend P} {s t : L2State} {acts : List (Action P)}
    (ran : applyAll cfg be s acts = some t) (good : Good t)
    {H : Comp} {cs : List Cell}
    (unique : (cs.map fun c => (c.vk.a, c.owner)).Nodup)
    (checked : Checked cfg H cs s t) :
    (∀ a, (cfg.counted a = true → supply t a - supply s a = net t.vault a - net s.vault a) ∧
      net (balances H t cs) a = net (balances H s cs) a) ∧
    (∀ k v, SolanaSquared.get k t.accounts = some (.vk v) → ∀ a, 0 ≤ net v.port a) ∧
    (∀ c ∈ cs, isHomeSubAsset cfg (wide c.owner) c.vk.a = false → 0 ≤ c.read H t) ∧
    (∀ c : Cell, isHomeSubAsset cfg (wide c.owner) c.vk.a = true → c.read H t ≤ 0) ∧
    ∀ k a, isHomeSubAsset cfg k a = true → net (balances H s cs) a = 0 →
      (∀ c ∈ cs, c.vk.a = a → wide c.owner ≠ k → 0 ≤ c.read H t) ∧
      heldOutside H t cs k a + issuerBalance H t cs k a = 0 ∧
      ((cs.filter fun c => c.vk.a == a && wide c.owner == k).length ≤ 1) := by
  have same := checked.conserves
  obtain ⟨signs, complete⟩ := checked.post
  have safe (c : Cell) (hc : c ∈ cs) (foreign : isHomeSubAsset cfg (wide c.owner) c.vk.a = false) :
      0 ≤ c.read H t := by
    have ok := List.all_eq_true.1 signs c hc
    simp [valid, foreign] at ok
    exact ok.2
  refine ⟨fun a => ⟨fun k => solanaSquared_zero_inflation a acts ran k, same a⟩, ?_, safe, ?_, ?_⟩
  · intro k v hv a
    cases good.ledger.accounts _ (mem_key_of_get hv) with
    | vk _ g => exact net_nonneg_of_solvent (solvent_of_good g.port)
  · intro c own
    by_cases z : c.read H t = 0
    · omega
    have ok := List.all_eq_true.1 signs c (complete c z)
    simp [valid, own] at ok
    exact ok.2
  · intro k a home start
    refine ⟨?_, by rw [holder_split, same, start], ?_⟩
    · intro c hc ha hk
      apply safe c hc
      rw [ha]
      cases own : isHomeSubAsset cfg (wide c.owner) a with
      | false => rfl
      | true => exact absurd (isHomeSubAsset_unique_home own home) hk
    · let pred := fun c : Cell => c.vk.a == a && wide c.owner == k
      have nd := (List.pairwise_map.mp unique).filter pred
      have all (c : Cell) (hc : c ∈ cs.filter pred) : c.vk.a = a ∧ wide c.owner = k := by
        simpa [pred] using (List.mem_filter.mp hc).2
      generalize cs.filter pred = xs at nd all ⊢
      cases xs with
      | nil => simp
      | cons c xs =>
        cases xs with
        | nil => simp
        | cons d xs =>
          have hc := all c (by simp)
          have hd := all d (by simp)
          have eo : c.owner = d.owner := wide_inj (hc.2.trans hd.2.symm)
          exact absurd (Prod.ext (hc.1.trans hd.1.symm) eo) ((List.pairwise_cons.mp nd).1 d (by simp))

#assert_std_axioms signed_word perm_net Checked.post net_changes holder_split changed_net Group.conserves Checked.conserves step_owing_port_conserves_non_home_and_nets_home_rights_to_zero

end PanZk.Zkvm.SolanaSquared.Book.StepRightsBook
