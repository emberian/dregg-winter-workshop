-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-!
# A venue: an account that orders change one after another

`Venue` is what the pools of this directory have in common: a state with balances of lamports and of one token (`Pool`), an answer to
an order, and what the order's owner gains by it. From that alone follow the path summary (`Venue.spec`), that nothing is made
(`Venue.zero_inflation`), and that a batch proved as one change of the account settles as its orders' transactions one after another
(`Venue.settles_as_transactions`).

`swapped` is the end of a swap whose way through the venue is known: the fees, and whether it is filled.

A `Slip` is an order as a digest of a batch has it: a block, and a second one when bit `1` of the first says so. `flat_inj`: the
blocks of two lists of slips are the same only when the slips are.
-/

namespace PanZk.Zkvm.ProofFission

open PanZk.Bushel (DeltaVec AssetDelta)
open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

/-! ## The end of a swap -/

/-- `n` into `a` for `gross` out of `b`: both sides after, and what is paid, `0` when it is not filled. -/
def settled (into out_of : Rate) (a b : Half) (n gross least : Nat) : Half × Half × Nat :=
  let i := into.of n
  let o := out_of.of gross
  if a.held + n < lim ∧ least ≤ gross - o ∧ gross - o ≠ 0 ∧ gross ≤ b.reserve then
    (⟨a.reserve + (n - i), a.apart + i⟩, ⟨b.reserve - gross, b.apart + o⟩, gross - o)
  else (a, b, 0)

/-- An order of `n` tokens (`sell`) or lamports that the venue answers with `gross` of the other: the balances after, and what its
owner is paid. -/
def swapped (t : Terms) (p : Pool) (sell : Bool) (n gross least : Nat) : Pool × Nat :=
  if sell then
    let r := settled t.transfer t.fee p.token p.sol n gross least
    (.of r.2.1 r.1, r.2.2)
  else
    let r := settled t.fee t.transfer p.sol p.token n gross least
    (.of r.1 r.2.1, r.2.2)

theorem settled_held {into out_of : Rate} (hi : into.num ≤ parts) (ho : out_of.num ≤ parts) (a b : Half) (n gross least : Nat) :
    let r := settled into out_of a b n gross least
    if r.2.2 = 0 then r = (a, b, 0) else r.1.held = a.held + n ∧ r.2.1.held + r.2.2 = b.held ∧ a.held + n < lim ∧ least ≤ r.2.2 := by
  have h₁ := Rate.of_le hi n
  have h₂ := Rate.of_le ho gross
  simp only [settled]
  split
  · rename_i c
    rw [ite_eq_right c.2.2.1]
    simp only [Half.held] at *
    exact ⟨by omega, by omega, c.1, c.2.1⟩
  · simp

/-- What the owner of an order gains by it: lamports and tokens. -/
def gained (sell : Bool) (amount paid : Nat) : Int × Int := gains ⟨sell, amount, 0⟩ paid

theorem swapped_spec {t : Terms} (ht : t.Ok) (p : Pool) (sell : Bool) (n gross least : Nat) :
    let r := swapped t p sell n gross least
    (r.2 = 0 → r.1 = p) ∧ (r.2 ≠ 0 → least ≤ r.2) ∧ (p.Ok → r.1.Ok) ∧
      (r.1.sol.held : Int) = p.sol.held - (gained sell n r.2).1 ∧ (r.1.token.held : Int) = p.token.held - (gained sell n r.2).2 := by
  cases sell with
  | true =>
    have := settled_held ht.transfer ht.fee p.token p.sol n gross least
    simp only [swapped, ite_true, gained, gains]
    generalize settled t.transfer t.fee p.token p.sol n gross least = r at this ⊢
    obtain ⟨a, b, m⟩ := r
    simp only at this ⊢
    by_cases z : m = 0
    · rw [ite_eq_left z] at this
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, _⟩ := this
      refine ⟨fun _ => rfl, fun h => absurd z h, fun h => h, ?_, ?_⟩ <;> simp [z, Pool.of, Pool.sol, Pool.token]
    · rw [ite_eq_right z] at this
      refine ⟨fun h => absurd h z, fun _ => this.2.2.2, fun h => ⟨?_, ?_⟩, ?_, ?_⟩ <;> (try obtain ⟨h₁, h₂⟩ := h) <;>
        simp only [z, ite_false, Pool.of, Pool.sol, Pool.token, Half.held] at * <;> omega
  | false =>
    have := settled_held ht.fee ht.transfer p.sol p.token n gross least
    simp only [swapped, Bool.false_eq_true, ite_false, gained, gains]
    generalize settled t.fee t.transfer p.sol p.token n gross least = r at this ⊢
    obtain ⟨a, b, m⟩ := r
    simp only at this ⊢
    by_cases z : m = 0
    · rw [ite_eq_left z] at this
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, _⟩ := this
      refine ⟨fun _ => rfl, fun h => absurd z h, fun h => h, ?_, ?_⟩ <;> simp [z, Pool.of, Pool.sol, Pool.token]
    · rw [ite_eq_right z] at this
      refine ⟨fun h => absurd h z, fun _ => this.2.2.2, fun h => ⟨?_, ?_⟩, ?_, ?_⟩ <;> (try obtain ⟨h₁, h₂⟩ := h) <;>
        simp only [z, ite_false, Pool.of, Pool.sol, Pool.token, Half.held] at * <;> omega

/-! ## Venues -/

/-- An account that answers orders `I` with results `R`. -/
structure Venue (S I R : Type) where
  Ok : S → Prop
  step : S → I → S × R
  /-- What its account holds. -/
  held : S → Pool
  /-- What the owner of an order gains by its answer: lamports and tokens. -/
  gains : I → R → Int × Int
  held_ok : ∀ {s}, Ok s → (held s).Ok
  step_ok : ∀ {s} i, Ok s → Ok (step s i).1
  /-- An order moves between its owner and the account, and nowhere else. -/
  moves : ∀ {s} i, Ok s → ((held (step s i).1).sol.held : Int) = (held s).sol.held - (gains i (step s i).2).1 ∧
    ((held (step s i).1).token.held : Int) = (held s).token.held - (gains i (step s i).2).2

namespace Venue
variable {S I R : Type} (E : Venue S I R)

/-- The orders of a batch, one after another: the account after them, and each with its answer. -/
def runs : S → List I → S × List (I × R)
  | p, [] => (p, [])
  | p, o :: os => ((runs (E.step p o).1 os).1, (o, (E.step p o).2) :: (runs (E.step p o).1 os).2)

/-- The lanes of a batch, one an order. -/
def rows : S → List I → List (Row S I)
  | _, [] => []
  | p, o :: os => ⟨p, o, (E.step p o).1⟩ :: rows (E.step p o).1 os

/-- **The account's path summary.** -/
def spec (commit : S → Digest) (asset : Asset) (other : asset ≠ native) : FissionedChainSpec S I where
  guard p _ := E.Ok p
  step p o := (E.step p o).1
  commitment := commit
  port p := (E.held p).port asset
  moves p o := movesTo asset (E.held p) (E.held (E.step p o).1)
  port_step _ o h := port_movesTo other (E.held_ok h) (E.held_ok (E.step_ok o h))
  solvent_step p o _ := by simp [solvent, Pool.port]

theorem runs_ok : ∀ (os : List I) {p : S}, E.Ok p → E.Ok (E.runs p os).1
  | [], _, h => h
  | o :: os, _, h => runs_ok os (E.step_ok o h)

theorem rows_chain {commit : S → Digest} {asset : Asset} {other : asset ≠ native} : ∀ (os : List I) {p : S},
    E.Ok p → Chain (E.spec commit asset other) p (E.rows p os) (E.runs p os).1
  | [], _, _ => rfl
  | o :: os, _, hp => ⟨rfl, ⟨hp, rfl⟩, rows_chain os (E.step_ok o hp)⟩

theorem rows_length : ∀ (os : List I) (p : S), (E.rows p os).length = os.length
  | [], _ => rfl
  | _ :: os, _ => by simp only [rows, List.length_cons, rows_length os]

/-- What the owners of the orders gain, as balances. -/
def ownersGain (asset : Asset) (l : List (I × R)) : Balances :=
  l.flatMap fun x => [(native, (E.gains x.1 x.2).1), (asset, (E.gains x.1 x.2).2)]

/-- **Nothing is made**: of every asset, the account and the orders' owners have together after a batch what they had before. -/
theorem zero_inflation (asset a : Asset) : ∀ (os : List I) {p : S}, E.Ok p →
    net ((E.held (E.runs p os).1).port asset) a + net (E.ownersGain asset (E.runs p os).2) a = net ((E.held p).port asset) a
  | [], p, _ => by simp [runs, ownersGain, net]
  | o :: os, p, h => by
    have ih := zero_inflation asset a os (E.step_ok o h)
    obtain ⟨h₁, h₂⟩ := E.moves o h
    simp only [runs, ownersGain, List.flatMap_cons, net_append] at ih ⊢
    simp only [Pool.port, net] at ih ⊢
    split <;> split <;> simp_all <;> omega

/-- **`K` contending orders open the ledger at the account once.** `K` transactions with one order each, given to the kernel one after
another, are the other accounts' legs and one change of the account, to where the orders take it. -/
theorem telescopes {P : Type} {commit : S → Digest} {asset : Asset} {other : asset ≠ native} {cfg : Config} {be : Backend P} {hot : Key}
    {vk : Digest} {floor : Option Digest} {s : L2State} {p : S} {n : Nat} {l : Ledger} {os : List I} {sides : List (Side P)}
    (ok : E.Ok p) (len : sides.length = os.length) (at_ : SolanaSquared.get hot s.accounts = some (hotAccount (E.spec commit asset other) vk floor p n))
    (cold : coldAll be s.slot s.accounts sides = some l)
    (c : Contends (E.spec commit asset other) cfg be hot vk s n ((E.rows p os).zip sides)) (backed : solvent s.vault = true) :
    applyAll cfg be s (((E.rows p os).zip sides).map fun x => .exec (rowExec (E.spec commit asset other) hot x)) = some { s with
      accounts := put hot (hotAccount (E.spec commit asset other) vk floor (E.runs p os).1 (n + os.length)) l
      fees := s.fees + (sides.map (·.fee)).sum
      done := (sides.map (·.tx)).reverse ++ s.done } := by
  have rl := E.rows_length os p
  have m₁ : ((E.rows p os).zip sides).map (·.1) = E.rows p os := List.map_fst_zip (by omega)
  have m₂ : ((E.rows p os).zip sides).map (·.2) = sides := List.map_snd_zip (by omega)
  have comp : ∀ {γ : Type} (g : Side P → γ), ((E.rows p os).zip sides).map (fun x => g x.2) = sides.map g := fun g => by
    have := congrArg (List.map g) m₂
    rwa [List.map_map] at this
  have ch := E.rows_chain (commit := commit) (asset := asset) (other := other) os ok
  have r := fissioned_subchain_telescopes (E.spec commit asset other) (floor := floor) ((E.rows p os).zip sides) at_ (by rw [m₁]; exact ch)
    (by rw [m₂]; exact cold) c backed
  rwa [comp (·.tx), comp (·.fee), List.length_zip, rl, len, Nat.min_self] at r

/-- **A batch settles as its orders' transactions do.** The kernel took one transaction with the account's leg, from `p` to where the
orders take it, and the owners' legs, and is at `u`. Transactions with one order each, `sides` being the owners' parts of them, that
the kernel's other conditions allow (`Contends`) are accepted one after another, and leave the same accounts, but for the count of the
account's legs, the same fees and the same vault. -/
theorem settles_as_transactions {P : Type} {commit : S → Digest} {asset : Asset} {other : asset ≠ native} {cfg : Config} {be : Backend P}
    {hot : Key} {vk : Digest} {floor : Option Digest} {s u : L2State} {p : S} {n : Nat} {l : Ledger} {os : List I} {sides : List (Side P)}
    {tx : Digest} {legs : List (Leg P)} {proof : P} (ok : E.Ok p) (len : sides.length = os.length)
    (at_ : SolanaSquared.get hot s.accounts = some (hotAccount (E.spec commit asset other) vk floor p n))
    (cold : coldAll be s.slot s.accounts sides = some l)
    (c : Contends (E.spec commit asset other) cfg be hot vk s n ((E.rows p os).zip sides)) (backed : solvent s.vault = true)
    (same : legs.map effect = (sides.flatMap (·.cold)).map effect)
    (accepted : SolanaSquared.apply cfg be s (.exec ⟨tx, [], .builtin proof, legs ++ [⟨hot, commit (E.runs p os).1,
      movesTo asset (E.held p) (E.held (E.runs p os).1), proof, 0⟩], [], (sides.map (·.fee)).sum⟩) = some u) :
    u.accounts = put hot (hotAccount (E.spec commit asset other) vk floor (E.runs p os).1 (n + 1)) l ∧
      applyAll cfg be s (((E.rows p os).zip sides).map fun x => .exec (rowExec (E.spec commit asset other) hot x)) = some { u with
        accounts := put hot (hotAccount (E.spec commit asset other) vk floor (E.runs p os).1 (n + os.length)) l
        done := (sides.map (·.tx)).reverse ++ s.done } := by
  have rl := E.rows_length os p
  have m₁ : ((E.rows p os).zip sides).map (·.1) = E.rows p os := List.map_fst_zip (by omega)
  have m₂ : ((E.rows p os).zip sides).map (·.2) = sides := List.map_snd_zip (by omega)
  have comp : ∀ {γ : Type} (g : Side P → γ), ((E.rows p os).zip sides).map (fun x => g x.2) = sides.map g := fun g => by
    have := congrArg (List.map g) m₂
    rwa [List.map_map] at this
  have ch := E.rows_chain (commit := commit) (asset := asset) (other := other) os ok
  have r := fissioned_exec_agrees (E.spec commit asset other) (floor := floor) (tx := tx) (legs := legs) (p := proof)
    (moved := movesTo asset (E.held p) (E.held (E.runs p os).1)) at_ (by rw [m₁]; exact ch) (by rw [m₂]; exact cold) c backed
    (by rw [m₂]; exact same) (port_movesTo other (E.held_ok ok) (E.held_ok (E.runs_ok os ok))) (by rw [comp (·.fee)]; exact accepted)
  rwa [comp (·.tx), List.length_zip, rl, len, Nat.min_self] at r

end Venue

/-! ## Orders in a digest -/

open PanZk.Zkvm.SolanaSquared.Book (Dg Word)

/-- An order with its answer, as the blocks of a batch's digest: bit `1` of the first word says whether there is a second block. -/
@[ext] structure Slip where
  x : Dg
  y : Dg
  deriving DecidableEq

def Slip.two (k : Slip) : Bool := (k.x.a >>> 1).getLsbD 0
/-- A slip of one block has nothing in the second. -/
def Slip.Canon (k : Slip) : Prop := k.two = false → k.y = Dg.zero
def Slip.blocks (k : Slip) : List Dg := if k.two then [k.x, k.y] else [k.x]
def flat (ks : List Slip) : List Dg := ks.flatMap Slip.blocks

theorem flat_cons (k : Slip) (ks : List Slip) : flat (k :: ks) = k.blocks ++ flat ks := rfl

/-- **Lists of slips with the same blocks are the same.** -/
theorem flat_inj : ∀ {ks ls : List Slip}, (∀ k ∈ ks, k.Canon) → (∀ k ∈ ls, k.Canon) → flat ks = flat ls → ks = ls
  | [], [], _, _, _ => rfl
  | [], l :: ls, _, _, h => by rw [flat_cons] at h; unfold Slip.blocks at h; split at h <;> simp [flat] at h
  | k :: ks, [], _, _, h => by rw [flat_cons] at h; unfold Slip.blocks at h; split at h <;> simp [flat] at h
  | k :: ks, l :: ls, hk, hl, h => by
    rw [flat_cons, flat_cons] at h
    have ck := hk k List.mem_cons_self
    have cl := hl l List.mem_cons_self
    have rest := fun h => flat_inj (ks := ks) (ls := ls) (fun k m => hk k (List.mem_cons_of_mem _ m)) (fun k m => hl k (List.mem_cons_of_mem _ m)) h
    have hx : k.x = l.x := by
      unfold Slip.blocks at h
      split at h <;> split at h <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at h <;> exact h.1
    have ht : k.two = l.two := by unfold Slip.two; rw [hx]
    unfold Slip.blocks at h
    rw [ht] at h
    cases e : l.two with
    | true =>
      simp only [e, ite_true, List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [rest h.2.2, Slip.ext h.1 h.2.1]
    | false =>
      simp only [e, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [rest h.2, Slip.ext hx ((ck (ht.trans e)).trans (cl e).symm)]

/-- The orders `ks`, each with its answer, take the account `p` to `q`. -/
def Venue.Took {S I R : Type} (E : Venue S I R) (order : Slip → I) (answer : Slip → R) : S → List Slip → S → Prop
  | p, [], q => p = q
  | p, k :: ks, q => k.Canon ∧ (E.step p (order k)).2 = answer k ∧ Took E order answer (E.step p (order k)).1 ks q

theorem Venue.Took.runs {S I R : Type} {E : Venue S I R} {order : Slip → I} {answer : Slip → R} : ∀ {ks : List Slip} {p q : S},
    E.Took order answer p ks q → E.runs p (ks.map order) = (q, ks.map fun k => (order k, answer k))
  | [], _, _, h => by rw [show _ = _ from h]; rfl
  | k :: ks, p, q, ⟨_, e, h⟩ => by
    have ih := Venue.Took.runs h
    simp only [List.map_cons, Venue.runs, ih, e]

theorem Venue.Took.canon {S I R : Type} {E : Venue S I R} {order : Slip → I} {answer : Slip → R} : ∀ {ks : List Slip} {p q : S},
    E.Took order answer p ks q → ∀ k ∈ ks, k.Canon
  | [], _, _, _ => fun _ m => absurd m List.not_mem_nil
  | _ :: _, _, _, ⟨c, _, h⟩ => List.forall_mem_cons.2 ⟨c, Venue.Took.canon h⟩

/-- Converse of `Venue.Took.runs`: canonical slips whose answers match `E.runs` take `p` to `q`. -/
theorem Venue.took_of_runs {S I R : Type} {E : Venue S I R} {order : Slip → I} {answer : Slip → R} :
    ∀ {ks : List Slip} {p q : S},
      (∀ k ∈ ks, k.Canon) →
      E.runs p (ks.map order) = (q, ks.map fun k => (order k, answer k)) →
      E.Took order answer p ks q
  | [], _, _, _, h => by
    simp only [List.map_nil, Venue.runs, Prod.mk.injEq] at h
    exact h.1
  | k :: ks, p, q, hc, h => by
    simp only [List.map_cons, Venue.runs, Prod.mk.injEq, List.cons.injEq] at h
    obtain ⟨h1, ⟨_, h2⟩, h3⟩ := h
    exact ⟨hc k List.mem_cons_self, h2,
      Venue.took_of_runs (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (Prod.ext h1 h3)⟩

#assert_std_axioms swapped_spec Venue.zero_inflation Venue.telescopes Venue.settles_as_transactions flat_inj Venue.Took.runs Venue.took_of_runs

end PanZk.Zkvm.ProofFission
