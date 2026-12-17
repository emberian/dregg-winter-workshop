import PermissionCircuit
import Dsig.DarkCoord.R1csGadgets

/-!
The prefunded permission book in the published prefix-market replay.
Compile its lane program into Dsig's quadratic rows over Fp61. Earlier legs
of a payer are prerequisites under both clauses, even across different
assets. The branch selector for a particular owner, plane and slot is one
shared input wire across the whole trace. All gates in a round read the
previous round only.

These are statements about the Lean-generated rows given a satisfying
assignment. Authentication of the submitted bits, agreement of emitted bytes
with the Rust implementation, extraction, and transcript privacy are distinct.
-/
namespace Coordination.Circuit
open PermissionCircuit
open Dsig.Piop Dsig.DarkCoord Dsig.DarkCoord.R1csBuilder

set_option autoImplicit false

abbrev Word := R1csLin
abbrev Witness := Nat → Fp61
abbrev Lane := Fin 64
abbrev Owner := Fin 3
abbrev Asset := Fin 2

structure Leg where
  payer : Owner
  payee : Owner
  asset : Asset
  selector : Fin 2
  lo : Option Nat
  hi : Option Nat

abbrev Book (n : Nat) := Fin n → Leg

variable {w : Witness} {α β ι : Type} {n : Nat}

def wireBit (w : Witness) (k : Nat) : Bool := decide (w k = Fp61.ofNat 1)

def selectorWire (g : Leg) (l : Lane) := (g.payer.val * 8 + g.selector.val) * 64 + l.val

def earlier (p : Book n) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun j => decide (j < i) && ((p j).payer == (p i).payer)

def deps (n : Nat) (mask : Option Nat) : Option (List (Fin n)) :=
  mask.map fun m => (List.finRange n).filter fun j => m.testBit j.val

def policies (p : Book n) (w : Witness) (l : Lane) : Gates (Fin n) :=
  fun i =>
    let g := p i
    let arm := if wireBit w (selectorWire g l) then g.hi else g.lo
    (deps n arm).map (· ++ earlier p i)

def outcome (p : Book n) (w : Witness) (l : Lane) :=
  PermissionCircuit.run (policies p w l) n

def gets (g : Leg) (o : Owner) (a : Asset) (paid : Bool) : Bool :=
  (a == g.asset) && (o == if paid then g.payee else g.payer)

def cells (n : Nat) : List (Lane × Fin n) :=
  (List.finRange 64).flatMap fun l => (List.finRange n).map fun i => (l,i)

def amount (p : Book n) (w : Witness) (o : Owner) (a : Asset) : Nat :=
  ((cells n).map fun q => (gets (p q.2) o a (outcome p w q.1 q.2)).toNat).sum

theorem cells_length (n : Nat) : (cells n).length = 64 * n := by
  have aux : ∀ ls : List Lane, (ls.flatMap fun l =>
      (List.finRange n).map fun i => (l,i)).length = ls.length * n := by
    intro ls
    induction ls with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simpa [cells] using aux (List.finRange 64)

theorem amount_le (p : Book n) (w : Witness) (o : Owner) (a : Asset) (small : n ≤ 6) :
    amount p w o a ≤ 384 := by
  have aux : ∀ (f : Lane × Fin n → Bool) (xs : List (Lane × Fin n)), (xs.map fun x => (f x).toNat).sum ≤ xs.length := by
    intro f xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      cases f x <;> simp <;> omega
  refine Nat.le_trans (aux
    (fun q => gets (p q.2) o a (outcome p w q.1 q.2)) (cells n)) ?_
  rw [cells_length]; omega

/-! A tape program always retains the earlier obligations. -/

structure Emit (α : Type) where
  send : TB → α × TB
  keep : ∀ b, Keeps b (send b).2

instance : CoeFun (Emit α) (fun _ => TB → α × TB) := ⟨Emit.send⟩

def Ensures (w : Witness) (p : Emit α) (post : α → Prop) : Prop :=
  ∀ b, Holds w (p b).2 → post (p b).1

def give (a : α) : Emit α := ⟨fun b => (a,b), Keeps.refl⟩

def chain (p : Emit α) (q : α → Emit β) : Emit β :=
  ⟨fun b => (q (p b).1) (p b).2, fun b => (p.keep b).trans ((q (p b).1).keep (p b).2)⟩

theorem yieldOK {a : α} {P : α → Prop} (h : P a) : Ensures w (give a) P :=
  fun _ _ => h

theorem compose {p : Emit α} {q : α → Emit β} {P : α → Prop} {Q : β → Prop}
    (hp : Ensures w p P) (hq : ∀ x, P x → Ensures w (q x) Q) :
    Ensures w (chain p q) Q := fun b h =>
  hq _ (hp b (Holds.of_keeps ((q (p b).1).keep _) h)) _ h

def every [DecidableEq ι] (f : ι → Emit α) (z : α) : List ι → Emit (ι → α)
  | [] => give (fun _ => z)
  | i :: is => chain (f i) fun x =>
      chain (every f z is) fun xs => give (fun j => if j = i then x else xs j)

theorem everyOK [DecidableEq ι] (f : ι → Emit α) (z : α) (P : ι → α → Prop)
    (body : ∀ i, Ensures w (f i) (P i)) (is : List ι) :
    Ensures w (every f z is) (fun xs => ∀ i ∈ is, P i (xs i)) := by
  induction is with
  | nil => exact yieldOK (by simp)
  | cons i is ih =>
    rw [every]
    refine compose (body i) (fun x hx => compose ih (fun xs hxs => yieldOK ?_))
    intro j hj
    by_cases e : j = i
    · simpa [e] using hx
    · simpa [e] using hxs j ((List.mem_cons.mp hj).resolve_left e)

def allFin (f : Fin n → Emit α) (z : α) := every f z (List.finRange n)

theorem allFinOK (f : Fin n → Emit α) (z : α) (P : Fin n → α → Prop)
    (body : ∀ i, Ensures w (f i) (P i)) :
    Ensures w (allFin f z) (fun xs => ∀ i, P i (xs i)) := by
  intro b h i
  exact everyOK f z P body _ b h i (List.mem_finRange i)

def Has (w : Witness) (x : Word) (b : Bool) := evalR1csLin x w = Fp61.ofNat b.toNat
def conj (x y : Word) : Emit Word := ⟨andBit x y, keeps_andBit x y⟩
def mux (f lo hi : Word) : Emit Word := ⟨selectVal f hi lo, keeps_selectVal f hi lo⟩

theorem conjOK {x y : Word} {a b : Bool} (hx : Has w x a) (hy : Has w y b) :
    Ensures w (conj x y) (fun z => Has w z (a && b)) := by
  intro t h
  have ht := mulW_sound (x:=x) (y:=y) (b:=t) (w:=w) h
  change evalR1csLin (mulW x y t).1 w = _
  rw [ht, hx, hy]
  cases a <;> cases b <;> decide

theorem has_bit {x : Word} {a : Bool} (hx : Has w x a) : IsBit w x := by
  cases a
  · exact Or.inl hx
  · exact Or.inr hx

theorem muxOK {f x y : Word} {flag a b : Bool}
    (hf : Has w f flag) (hx : Has w x a) (hy : Has w y b) :
    Ensures w (mux f x y) (fun z => Has w z (if flag then b else a)) := by
  intro t h
  have ht := selectVal_sound (yes:=y) (no:=x) (b:=t) h (has_bit hf)
  change evalR1csLin (selectVal f y x t).1 w = _
  rw [ht,hf,hx,hy]
  cases flag <;> simp [show (Fp61.ofNat 0 = Fp61.ofNat 1) = False by decide]

def reserve (p : Book n) (o : Owner) (a : Asset) : Nat :=
  64 * ((List.finRange n).map fun i => (gets (p i) o a false).toNat).sum

private theorem columns (xs : List α) (f : α → Owner → Nat) (g : α → Nat)
    (step : ∀ i, f i 0 + f i 1 + f i 2 = g i) :
    (xs.map fun i => f i 0).sum + (xs.map fun i => f i 1).sum +
      (xs.map fun i => f i 2).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have := step i
    omega

private theorem partition (g : Leg) (a : Asset) (v : Bool) :
    (gets g 0 a v).toNat + (gets g 1 a v).toNat + (gets g 2 a v).toNat =
    (a == g.asset).toNat := by
  unfold gets
  generalize (a == g.asset) = asset
  generalize (if v then g.payee else g.payer) = o
  have ho := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) o
  rcases ho with rfl | rfl | rfl <;> cases asset <;> decide

theorem conserve (p : Book n) (w : Witness) (a : Asset) :
    amount p w 0 a + amount p w 1 a + amount p w 2 a =
    reserve p 0 a + reserve p 1 a + reserve p 2 a := by
  unfold amount reserve
  rw [← Nat.mul_add, ← Nat.mul_add]
  refine (columns (cells n)
    (fun q o => (gets (p q.2) o a (outcome p w q.1 q.2)).toNat)
    (fun q => (a == (p q.2).asset).toNat) (fun _ => partition ..)).trans ?_
  rw [columns (List.finRange n) (fun i o => (gets (p i) o a false).toNat)
    (fun i => (a == (p i).asset).toNat) (fun _ => partition ..)]
  have aux : ∀ ls : List Lane, (((ls.flatMap fun l =>
      (List.finRange n).map fun i => (l,i))).map fun q => (a == (p q.2).asset).toNat).sum =
      ls.length * ((List.finRange n).map fun i => (a == (p i).asset).toNat).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons, Nat.add_mul]
      simp [Function.comp_def, Nat.add_comm]
  simpa [cells] using aux (List.finRange 64)

/-! Gate lowering, ordered exactly as in Program::plan. -/

def allOf (live : Fin n → Word) : List (Fin n) → Word → Emit Word
  | [], z => give z
  | i :: is, z => chain (conj z (live i)) (allOf live is)

theorem allOfOK {live : Fin n → Word} {x : State (Fin n)}
    (old : ∀ i, Has w (live i) (x i))
    (is : List (Fin n)) {z : Word} {v : Bool} (seed : Has w z v) :
    Ensures w (allOf live is z) (fun y => Has w y (v && is.all x)) := by
  induction is generalizing z v with
  | nil => simp only [List.all_nil, Bool.and_true]; exact yieldOK seed
  | cons i is ih =>
    rw [allOf, List.all_cons, ← Bool.and_assoc]
    exact compose (conjOK seed (old i)) (fun _ hz => ih hz)

def arm (live : Fin n → Word) : Option (List (Fin n)) → Emit Word
  | none => give .zero
  | some is => allOf live is .one

def accepted (x : State (Fin n)) : Option (List (Fin n)) → Bool
  | none => false
  | some is => is.all x

theorem armOK {live : Fin n → Word} {x : State (Fin n)}
    (old : ∀ i, Has w (live i) (x i)) (m : Option (List (Fin n))) :
    Ensures w (arm live m) (fun y => Has w y (accepted x m)) := by
  cases m with
  | none => exact yieldOK (evalR1csLin_zero w)
  | some is =>
    have start : Has w .one true := evalR1csLin_one w
    simpa [arm, accepted] using allOfOK old is start

def cell (p : Book n) (l : Lane) (live : Fin n → Word) (i : Fin n) : Emit Word :=
  let g := p i
  chain (arm live (deps n g.lo)) fun lo =>
  chain (arm live (deps n g.hi)) fun hi =>
  chain (mux (.wire (selectorWire g l)) lo hi) fun chosen =>
  chain (allOf live (earlier p i) chosen) fun keep =>
  conj (live i) keep

def baseWidth := 3 * 8 * 64 + 3 * 2 * 9

-- The native book uses x * (x - 1) rather than x * (1 - x). Use its
-- orientation so the generated row encodings can be compared directly.
def inputBitRow (i : Nat) : R1csQuadRow :=
  ⟨.wire i, (.wire i : Word).sub .one, .zero⟩

theorem inputBitOK {i : Nat} (ok : evalR1csQuadRow (inputBitRow i) w = true) :
    w i = Fp61.ofNat 0 ∨ w i = Fp61.ofNat 1 := by
  unfold evalR1csQuadRow inputBitRow at ok
  rw [beq_iff_eq, evalR1csLin_wire, evalR1csLin_sub, evalR1csLin_wire, evalR1csLin_one,
      evalR1csLin_zero] at ok
  rcases LawfulIntegralDomain.mul_eq_zero (w i) (CommRingOps.sub (w i) (Fp61.ofNat 1)) ok with h | h
  · exact .inl h
  · exact .inr (LawfulCommRing.eq_of_sub_eq_zero h)

def seed (size : Nat) : TB :=
  let ids := List.range size
  ⟨size,ids.reverse,Array.replicate size 0,[],(ids.map inputBitRow).reverse,[]⟩

def base := seed baseWidth

theorem seedBit {size : Nat} (hb : Holds w (seed size)) (i : Nat) (hi : i < size) :
    Has w (.wire i) (wireBit w i) := by
  have mem : inputBitRow i ∈ ((List.range size).map inputBitRow).reverse :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have bit := inputBitOK (hb.1 _ mem)
  unfold Has wireBit
  rw [evalR1csLin_wire]
  rcases bit with h|h <;> rw [h] <;> decide

theorem baseBit (hb : Holds w base) (i : Nat) (hi : i < baseWidth) :
    Has w (.wire i) (wireBit w i) := seedBit (size:=baseWidth) hb i hi

theorem cellOK (hb : Holds w base) (p : Book n) (l : Lane)
    {live : Fin n → Word} {x : State (Fin n)} (old : ∀ i, Has w (live i) (x i)) (i : Fin n) :
    Ensures w (cell p l live i) (fun y => Has w y (PermissionCircuit.round (policies p w l) x i)) := by
  have flag := baseBit hb (selectorWire (p i) l) (by
    unfold selectorWire baseWidth
    omega)
  refine compose (armOK old (deps n (p i).lo)) (fun lo hlo =>
    compose (armOK old (deps n (p i).hi)) (fun hi hhi =>
      compose (muxOK flag hlo hhi) (fun z hz =>
        compose (allOfOK old (earlier p i) hz) (fun keep hk => ?_))))
  suffices ((if wireBit w (selectorWire (p i) l) then accepted x (deps n (p i).hi)
      else accepted x (deps n (p i).lo)) && (earlier p i).all x) =
      permits (policies p w l) x i by
    rw [this] at hk
    exact conjOK (old i) hk
  simp only [permits, policies]
  cases wireBit w (selectorWire (p i) l) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · cases deps n (p i).lo <;> simp [accepted]
  · cases deps n (p i).hi <;> simp [accepted]

def lane (p : Book n) (l : Lane) : Nat → Emit (Fin n → Word)
  | 0 => give (fun _ => .one)
  | t+1 => chain (lane p l t) (fun live => allFin (cell p l live) .zero)

theorem laneOK (hb : Holds w base) (p : Book n) (l : Lane) (t : Nat) :
    Ensures w (lane p l t)
      (fun xs => ∀ i, Has w (xs i) (PermissionCircuit.run (policies p w l) t i)) := by
  induction t with
  | zero => exact yieldOK (fun _ => evalR1csLin_one w)
  | succ t ih =>
    refine compose ih (fun live old => ?_)
    exact allFinOK _ _ (fun i y => Has w y (PermissionCircuit.run (policies p w l) (t+1) i))
      (cellOK hb p l old)

abbrev Plans (n : Nat) := Lane → Fin n → Word
def plans (p : Book n) : Emit (Plans n) :=
  allFin (fun l => lane p l n) (fun _ => .zero)

theorem plansOK (hb : Holds w base) (p : Book n) :
    Ensures w (plans p) (fun xs => ∀ l i, Has w (xs l i) (outcome p w l i)) :=
  allFinOK (fun l => lane p l n) (fun _ => .zero) (fun l ys => ∀ i, Has w (ys i) (outcome p w l i))
    (fun l => laneOK hb p l n)


/-! Output values and the six independent claim lanes. -/

def issued (g : Leg) (o : Owner) (a : Asset) (x : Word) : Word :=
  if a == g.asset then
    if o == g.payer then (if o == g.payee then .one else notBit x)
    else if o == g.payee then x else .zero
  else .zero

theorem complement {x : Word} {v : Bool} (h : Has w x v) : Has w (notBit x) (!v) := by
  unfold Has notBit
  rw [evalR1csLin_linSub,evalR1csLin_one,h]
  cases v <;> decide

theorem issuedOK (g : Leg) (o : Owner) (a : Asset) {x : Word} {v : Bool} (h : Has w x v) :
    Has w (issued g o a x) (gets g o a v) := by
  have hon : Has w .one true := evalR1csLin_one w
  have hoff : Has w .zero false := evalR1csLin_zero w
  have hn := complement h
  unfold issued gets
  cases v <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    cases (a == g.asset) <;> cases (o == g.payer) <;> cases (o == g.payee) <;>
    simp at * <;> assumption

def contributions (p : Book n) (xs : Plans n) (o : Owner) (a : Asset) : List Word :=
  (cells n).map fun q => issued (p q.2) o a (xs q.1 q.2)

theorem dueOK (p : Book n) (xs : Plans n) (o : Owner) (a : Asset)
    (ok : ∀ l i, Has w (xs l i) (outcome p w l i)) :
    evalR1csLin (sumLin (contributions p xs o a)) w = Fp61.ofNat (amount p w o a) := by
  rw [evalR1csLin_sumLin]
  congr 1
  unfold contributions amount
  generalize cells n = qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, sumNat, List.sum_cons, ih]
    rw [issuedOK (p q.2) o a (ok q.1 q.2)]
    exact congrArg (· + _) (ofNat_val_of_lt (by cases gets (p q.2) o a (outcome p w q.1 q.2) <;> decide))

abbrev ClaimBit := Fin 9
abbrev Masked := Owner → Asset → ClaimBit → Bool

def claimedBit (o : Owner) (a : Asset) (j : ClaimBit) :=
  3 * 8 * 64 + (o.val * 2 + a.val) * 9 + j.val

def padBit (o : Owner) (a : Asset) (j : ClaimBit) :=
  (o.val * 8 + 2 + a.val) * 64 + j.val

def claimed (o : Owner) (a : Asset) : List Word :=
  (List.finRange 9).map (fun j => .wire (claimedBit o a j))

theorem claimedBits (hb : Holds w base) (o : Owner) (a : Asset) :
    ∀ x ∈ claimed o a, IsBit w x := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact has_bit (baseBit hb _ (by unfold claimedBit baseWidth; omega))

def checkEq (x y : Word) : Emit Unit :=
  ⟨fun b => ((),linEq x y b), keeps_linEq x y⟩

theorem eqOK (x y : Word) :
    Ensures w (checkEq x y) (fun _ => evalR1csLin x w = evalR1csLin y w) :=
  fun _ h => linEq_sound h

def checkMask (r : Masked) (o : Owner) (a : Asset) (j : ClaimBit) :=
  let pad := R1csLin.wire (padBit o a j)
  checkEq (.wire (claimedBit o a j)) (if r o a j then notBit pad else pad)

def recoverBit (r : Masked) (w : Witness) (o : Owner) (a : Asset) (j : ClaimBit) :=
  r o a j ^^ wireBit w (padBit o a j)

theorem checkMaskOK (hb : Holds w base) (r : Masked) (o : Owner) (a : Asset) (j : ClaimBit) :
    Ensures w (checkMask r o a j) (fun _ =>
      Has w (.wire (claimedBit o a j)) (recoverBit r w o a j)) := by
  intro b h
  have pad := baseBit hb (padBit o a j) (by unfold padBit baseWidth; omega)
  have eq := eqOK (w:=w) (.wire (claimedBit o a j))
    (if r o a j then notBit (.wire (padBit o a j)) else .wire (padBit o a j)) b h
  unfold Has recoverBit
  rw [eq]
  cases r o a j <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    Bool.false_xor, Bool.true_xor]
  · exact pad
  · exact complement pad

def recover (r : Masked) (w : Witness) (o : Owner) (a : Asset) : Nat :=
  (List.finRange 9).foldr (fun j rest => (recoverBit r w o a j).toNat + 2 * rest) 0

theorem recoverOK (r : Masked) (o : Owner) (a : Asset)
    (ok : ∀ j, Has w (.wire (claimedBit o a j)) (recoverBit r w o a j)) :
    recover r w o a = bitsNat w (claimed o a) := by
  unfold recover claimed
  generalize List.finRange 9 = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldr_cons, List.map_cons, bitsNat, ih]
    rw [ok]
    exact congrArg (· + _) (ofNat_val_of_lt (by cases recoverBit r w o a j <;> decide)).symm


/-! Bind nine little-endian bits both to the masked report and to
the sum of unit contributions. Escrow::fund reserves at most 6×64 units
per account. The comparison is in Nat after lifting out of Fp61. -/

def account (p : Book n) (xs : Plans n) (r : Masked) (o : Owner) (a : Asset) : Emit Unit :=
  chain (allFin (checkMask r o a) ()) fun _ =>
    checkEq (packLin (claimed o a)) (sumLin (contributions p xs o a))

theorem accountOK (hb : Holds w base) (p : Book n) (small : n ≤ 6) (xs : Plans n)
    (ok : ∀ l i, Has w (xs l i) (outcome p w l i))
    (r : Masked) (o : Owner) (a : Asset) :
    Ensures w (account p xs r o a) (fun _ => recover r w o a = amount p w o a) := by
  refine compose (allFinOK (checkMask r o a) ()
    (fun j _ => Has w (.wire (claimedBit o a j)) (recoverBit r w o a j))
    (checkMaskOK hb r o a)) (fun _ hm => ?_)
  intro b h
  have eq := eqOK (w:=w) (packLin (claimed o a)) (sumLin (contributions p xs o a)) b h
  rw [evalR1csLin_packLin _ (claimedBits hb o a), dueOK p xs o a ok] at eq
  have hl : bitsNat w (claimed o a) < p61 :=
    Nat.lt_trans (bitsNat_lt _ (claimedBits hb o a))
      (pow_le_p61 (by simp [claimed]))
  have hr : amount p w o a < p61 :=
    Nat.lt_of_le_of_lt (amount_le p w o a small) (by decide)
  rw [recoverOK _ _ _ hm, ← ofNat_val_of_lt hl, eq, ofNat_val_of_lt hr]

/-! The caller supplies the statement constants. Each header is the
domain-specific owner tag derived from the public program, party index
and direction. The claim seal covers two zero-extended amounts and the
128-bit salt from words four and five of this owner's admission. -/

structure Pins where
  header : Owner → Bool → List Nat
  digest : Owner → Bool → List Nat

def inputBody (o : Owner) : List Word :=
  (List.range 512).map (fun j => .wire (o.val * 512 + j))

def outputBody (o : Owner) : List Word :=
  let extended := fun a => claimed o a ++ List.replicate 55 (.zero : Word)
  extended 0 ++ extended 1 ++
    (List.range 128).map (fun j => .wire (o.val * 512 + 4 * 64 + j))

def tag (pins : Pins) (o : Owner) (output : Bool) : R1csSeal :=
  ⟨(pins.header o output).map R1csLin.constNat,
   if output then outputBody o else inputBody o,
   (pins.digest o output).map R1csLin.constNat⟩

def bindSeal (s : R1csSeal) : Emit Unit :=
  ⟨fun b => ((),pushSeal s b), keeps_pushSeal s⟩

theorem bindSealOK (s : R1csSeal) :
    Ensures w (bindSeal s) (fun _ => evalR1csSeal s w = true) :=
  fun _ h => holds_pushSeal h

def ownerRows (p : Book n) (xs : Plans n) (r : Masked) (pins : Pins) (o : Owner) : Emit Unit :=
  chain (allFin (account p xs r o) ()) fun _ =>
  chain (bindSeal (tag pins o false)) fun _ =>
  bindSeal (tag pins o true)

def settlement (p : Book n) (r : Masked) (pins : Pins) : Emit (Plans n) :=
  chain (plans p) fun xs =>
  chain (allFin (ownerRows p xs r pins) ()) fun _ =>
  give xs

def compile (p : Book n) (r : Masked) (pins : Pins) : R1csTape :=
  finish ((settlement p r pins) base).2 64 n

def reflects (p : Book n) (r : Masked) (pins : Pins) (w : Witness) (xs : Plans n) : Prop :=
  (∀ l i, Has w (xs l i) (outcome p w l i)) ∧
  (∀ o, (∀ a, recover r w o a = amount p w o a) ∧
        evalR1csSeal (tag pins o false) w = true ∧ evalR1csSeal (tag pins o true) w = true)

theorem settlementOK (hb : Holds w base) (p : Book n) (r : Masked) (pins : Pins) (small : n ≤ 6) :
    Ensures w (settlement p r pins) (reflects p r pins w) := by
  refine compose (plansOK hb p) (fun xs ok => ?_)
  refine compose (allFinOK (ownerRows p xs r pins) () (fun o _ =>
    (∀ a, recover r w o a = amount p w o a) ∧
    evalR1csSeal (tag pins o false) w = true ∧ evalR1csSeal (tag pins o true) w = true)
    ?_) (fun _ hp => yieldOK ⟨ok,hp⟩)
  intro o
  refine compose (allFinOK (account p xs r o) () (fun a _ => recover r w o a = amount p w o a)
    (accountOK hb p small xs ok r o)) (fun _ acc =>
    compose (bindSealOK (tag pins o false)) (fun _ input => ?_))
  exact fun b h => ⟨acc,input,bindSealOK _ b h⟩

theorem rows (p : Book n) (r : Masked) (pins : Pins) (w : Witness) (small : n ≤ 6)
    (h : evalR1csTape (compile p r pins) w = true) :
    reflects p r pins w ((settlement p r pins) base).1 := by
  have ht := holds_of_finish (b := ((settlement p r pins) base).2) (k:=64) (n:=n) h
  have hb := Holds.of_keeps ((settlement p r pins).keep base) ht
  exact settlementOK hb p r pins small base ht

theorem sound (p : Book n) (r : Masked) (pins : Pins) (w : Witness) (small : n ≤ 6)
    (h : evalR1csTape (compile p r pins) w = true) :
    ∀ o a, recover r w o a = amount p w o a :=
  fun o => ((rows p r pins w small h).2 o).1

theorem seals (p : Book n) (r : Masked) (pins : Pins) (w : Witness) (small : n ≤ 6)
    (h : evalR1csTape (compile p r pins) w = true) :
    ∀ o out, evalR1csSeal (tag pins o out) w = true := by
  intro o out
  have ht := ((rows p r pins w small h).2 o).2
  cases out
  · exact ht.1
  · exact ht.2


def pile (p : Book n) (l : Lane) (w : Witness) (i : Owner) (a : Asset) :=
  ((List.finRange n).map fun j => (gets (p j) i a (outcome p w l j)).toNat).sum

theorem amount_eq (p : Book n) (w : Witness) (i : Owner) (a : Asset) :
    amount p w i a = ((List.finRange 64).map fun l => pile p l w i a).sum := by
  unfold amount cells
  generalize List.finRange 64 = ls
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    simp [pile, Function.comp_def]

theorem maximal (p : Book n) (w : Witness) (l : Lane) :
    closed (policies p w l) (outcome p w l) ∧
    ∀ x, closed (policies p w l) x → ∀ i, x i = true → outcome p w l i = true := by
  simpa only [outcome,List.length_finRange] using
    PermissionCircuit.greatest (List.finRange n) List.mem_finRange (policies p w l)

def trace (p : Book n) (r : Masked) (pins : Pins) (w : Witness) (l : Lane) : State (Fin n) :=
  fun i => decide (evalR1csLin (((settlement p r pins) base).1 l i) w = Fp61.ofNat 1)

theorem greatest (p : Book n) (r : Masked) (pins : Pins) (w : Witness) (small : n ≤ 6)
    (h : evalR1csTape (compile p r pins) w = true) (l : Lane) :
    closed (policies p w l) (trace p r pins w l) ∧
    ∀ x, closed (policies p w l) x → ∀ i, x i = true → trace p r pins w l i = true := by
  have same : trace p r pins w l = outcome p w l := by
    funext i
    unfold trace
    rw [(rows p r pins w small h).1 l i]
    cases outcome p w l i <;> decide
  rw [same]
  exact maximal p w l


/-! Interop fixture. All values are public test constants. Use this fixture
only to compare the native and Lean unexpanded tapes. The live settlement
uses fresh per-wallet private selectors, pads, salts and epoch. -/
namespace Interop
open Dsig.Emit

def book : Book 3 := fun i =>
  match i.val with
  | 0 => ⟨0,2,0,0,some 0,some 4⟩
  | 1 => ⟨0,1,0,0,none,some 4⟩
  | _ => ⟨1,0,1,0,none,some 2⟩

def header (o : Owner) (out : Bool) : List Nat :=
  let bytes := (List.finRange 3).flatMap fun i =>
    let g := book i
    [g.payer.val, g.payee.val, g.asset.val, g.selector.val,
      g.lo.getD 255, g.hi.getD 255].map UInt8.ofNat
  let id := turboShake256List ("prefix-market/v1".toUTF8.data.toList ++ List.replicate 32 7 ++ bytes)
    sealDomainByte 50
  let h := turboShake256List (id ++ [UInt8.ofNat o.val, UInt8.ofNat out.toNat]) sealDomainByte 50
  (digestBytesToLimbs h).take 8

def total (o : Owner) (a : Asset) : Nat :=
  match o.val, a.val with
  | 0, 0 => 64
  | 0, _ => 16
  | 1, 0 => 16
  | 1, _ => 48
  | _, 0 => 48
  | _, _ => 0

def pad (o : Owner) (a : Asset) : Nat := (if a = 0 then 51 else 172) + o.val

def body (o : Owner) (out : Bool) : List Nat :=
  let i := o.val
  let selector := match i with
    | 0 => 0x6666666666666666
    | 1 => 0x4444444444444444
    | _ => 0
  if out then [total o 0,total o 1,i,i+1]
  else [selector,0,pad o 0,pad o 1,i,i+1,i+2,i+3]

def pins : Pins :=
  ⟨header,fun o out =>
    sealWordsNat
      ((List.range 4).map fun j => ((header o out).getD (2*j) 0, (header o out).getD (2*j+1) 0))
      ((body o out).map fun x => (x % 2^32, x / 2^32))⟩

def mask : Masked := fun o a j => (total o a ^^^ pad o a).testBit j.val

def tape := compile book mask pins
def pin := (r1csTapeCborBytesAndPin tape).2

-- The native test prefix_market::circuit::prefix_market_lean_tape checks
-- this same dCBOR pin against the builder used by the replay. This guard
-- is a fixture comparison, separate from the proof of sound above.
#guard pin == "cdd5a535c0710d6753fc9667690851777ba1038aebcf8afd3a330e60dee0fdb6"

end Interop

end Coordination.Circuit


namespace Coordination.Circuit
open Dsig.DarkCoord

/-- Only the 3×8 admitted words have to be pinned, not the derived wires.
    Equality of admission openings is an external binding hypothesis. -/
def sameAdmissions (u v : Witness) : Prop :=
  ∀ k, k < 3 * 8 * 64 → wireBit u k = wireBit v k

theorem fromAdmissions {n : Nat} (p : Book n) (r : Masked) (pins : Pins) (w wallet : Witness)
    (small : n ≤ 6) (h : evalR1csTape (compile p r pins) w = true)
    (same : sameAdmissions w wallet) :
    ∀ o a, recover r wallet o a = amount p wallet o a := by
  have hs : ∀ l, policies p w l = policies p wallet l := by
    intro l
    funext i
    have he := same (selectorWire (p i) l) (by unfold selectorWire; omega)
    simp only [policies, he]
  have ho : outcome p w = outcome p wallet := by
    funext l
    unfold outcome
    rw [hs]
  intro o a
  have hr : recoverBit r w o a = recoverBit r wallet o a := by
    funext j
    have he := same (padBit o a j) (by unfold padBit; omega)
    unfold recoverBit
    rw [he]
  have original := sound p r pins w small h o a
  unfold recover amount at original
  rw [ho,hr] at original
  exact original

end Coordination.Circuit
