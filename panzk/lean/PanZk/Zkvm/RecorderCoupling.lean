import PanZk.Zkvm.BinExtVole
import PanZk.Zkvm.GuestPrivacy

/-!
# The joint prefix of Slab's hiding recorder

`dsig-v2/crates/dsig-slab/src/hidden.rs` interleaves clear sends with
challenges, then emits all masked products, all masked crosses, and only
then draws the common product challenge and emits the opened values.
These equations use the actual characteristic-two field and bank order.
The challenge may be any deterministic function of that prefix. A fixed
public header and commitment are treated as parameters of those functions.

The statement is about the recorder prefix under independent, uniform
pads. Conditioning the pads on their commitment need not preserve that
law. No Merkle, opening, seeded expansion, timing, Rust refinement or
whole Fiat–Shamir privacy claim follows from the prefix result alone.
-/

namespace PanZk.Zkvm.RecorderCoupling

open Dsig.BinField PanZk.Zkvm.GuestPrivacy
set_option autoImplicit false

abbrev E := BinExt320
abbrev Vec (n : Nat) := Fin n → E
variable {s k : Nat}

private theorem cancel (a b : E) : a + (a + b) = b := by
  have h : a + a = 0 := BinExtVole.binExt_add_self a
  grind

/-- Clear sends can use any prior masked sends, including their challenges.
    The two factors of each product may be arbitrary functions of the
    witness and sent vector. This permits nested honest products. A run
    here fixes the number of sends and nonpublic products in advance. -/
structure Program (s k : Nat) where
  message : (i : Fin s) → Vec i.val → E
  left : Vec s → Vec k
  right : Vec s → Vec k

def pastAt (x : Vec s) (i : Fin s) : Vec i.val :=
  fun j => x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

def sent (p : Program s k) (x : Vec s) (i : Fin s) : E :=
  p.message i (fun j => sent p x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) + x i
termination_by i.val
decreasing_by exact j.isLt

def sendPads (p : Program s k) (m : Vec s) : Vec s :=
  fun i => p.message i (pastAt m i) + m i

theorem sendPads_sent (p : Program s k) (x : Vec s) :
    sendPads p (sent p x) = x := by
  funext i
  change p.message i (pastAt (sent p x) i) + sent p x i = x i
  rw [sent]
  exact cancel _ _

theorem sent_sendPads (p : Program s k) (m : Vec s) :
    sent p (sendPads p m) = m := by
  funext i
  induction i using (measure Fin.val).wf.induction with
  | h i ih =>
    have past : pastAt (sent p (sendPads p m)) i = pastAt m i := by
      funext j
      exact ih _ j.isLt
    rw [sent, show (fun j => sent p (sendPads p m)
      ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) = pastAt m i from past]
    exact cancel _ _

/-- Coin block after subtracting the recorder's bank base. -/
structure Pads (s k : Nat) where
  msg : Vec s
  prod : Vec k
  alpha : Vec k
  cross : Vec k

abbrev Bank (s k : Nat) := Vec (s + 3*k)

/-- The contiguous `sends` slots, then the three slots at
    `sends + 3*j`, `sends + 3*j + 1`, `sends + 3*j + 2`. -/
def load (x : Bank s k) : Pads s k where
  msg i := x ⟨i.val, by omega⟩
  prod j := x ⟨s + 3*j.val, by omega⟩
  alpha j := x ⟨s + 3*j.val + 1, by omega⟩
  cross j := x ⟨s + 3*j.val + 2, by omega⟩

def store (x : Pads s k) : Bank s k :=
  fun i => if h : i.val < s then x.msg ⟨i.val,h⟩ else
    let j : Fin k := ⟨(i.val-s)/3, by omega⟩
    if (i.val-s)%3 = 0 then x.prod j else
    if (i.val-s)%3 = 1 then x.alpha j else x.cross j

theorem load_store (x : Pads s k) : load (store x) = x := by
  cases x
  simp only [load,store]
  congr 1 <;> funext i <;> grind

theorem store_load (x : Bank s k) : store (load x) = x := by
  funext i
  simp only [load,store]
  grind

/-- The challenge derives from the common masked history, including
    *all* cross terms, without assuming independence of that history. -/
abbrev Challenge (s k : Nat) := Vec s → Vec k → Vec k → E

structure Wire (s k : Nat) where
  msg : Vec s
  prod : Vec k
  cross : Vec k
  opened : Vec k

def run (p : Program s k) (hash : Challenge s k) (x : Pads s k) : Wire s k :=
  let m := sent p x.msg
  let a := p.left m
  let b := p.right m
  let w := fun j => a j * b j + x.prod j
  let c := fun j => x.alpha j * b j + x.cross j
  let e := hash m w c
  ⟨m, w, c, fun j => e * a j + x.alpha j⟩

/-- Invert in order sends, products, opened values, crosses. The same
    hash is evaluated on the received values before solving for alpha. -/
def explain (p : Program s k) (hash : Challenge s k) (o : Wire s k) : Pads s k :=
  let a := p.left o.msg
  let b := p.right o.msg
  let e := hash o.msg o.prod o.cross
  let alpha := fun j => e * a j + o.opened j
  ⟨sendPads p o.msg, fun j => a j * b j + o.prod j, alpha,
   fun j => alpha j * b j + o.cross j⟩

variable (p q : Program s k) (hash : Challenge s k)

theorem explain_run (x : Pads s k) : explain p hash (run p hash x) = x := by
  simp only [explain,run,sendPads_sent,cancel]

theorem run_explain (o : Wire s k) : run p hash (explain p hash o) = o := by
  simp only [run,explain,sent_sendPads,cancel]

def record (x : Bank s k) : Wire s k := run p hash (load x)

def coins (o : Wire s k) : Bank s k := store (explain p hash o)

theorem coins_record (x : Bank s k) : coins p hash (record p hash x) = x := by
  rw [coins,record,explain_run,store_load]

theorem record_coins (o : Wire s k) : record p hash (coins p hash o) = o := by
  rw [record,coins,load_store,run_explain]

def coupled : Match (record p hash) (record q hash) where
  go x := coins q hash (record p hash x)
  back y := coins p hash (record q hash y)
  left x := by rw [record_coins,coins_record]
  right y := by rw [record_coins,coins_record]
  same x := record_coins q hash _

/-- Any deterministic reread of this prefix, including its challenge
    and an arbitrary list of subsequent projections, preserves the law. -/
theorem exact {V : Type} (observe : Wire s k → V) (xs : List (Bank s k))
    (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    (xs.map (observe ∘ record p hash)).Perm (xs.map (observe ∘ record q hash)) :=
  (coupled p q hash).exact observe xs nd all

/-- Both equations submitted to `Recorder::zero` in `check_products`
    hold for the bank reconstructed from *any* received view. -/
theorem checks (o : Wire s k) (j : Fin k) :
    let x := load (coins p hash o)
    let e := hash o.msg o.prod o.cross
    let a := p.left o.msg j
    let b := p.right o.msg j
    (e * a + x.alpha j = o.opened j) ∧
    (o.opened j * b = e * (o.prod j + x.prod j) + (o.cross j + x.cross j)) := by
  simp only [coins,load_store,explain]
  constructor
  · exact cancel _ _
  · have hw := cancel (o.prod j) (p.left o.msg j * p.right o.msg j)
    have hc := cancel (o.cross j)
      ((hash o.msg o.prod o.cross * p.left o.msg j + o.opened j) * p.right o.msg j)
    have h := BinExtVole.binExt_add_self (hash o.msg o.prod o.cross * p.left o.msg j * p.right o.msg j)
    grind

/-- Replaying one fixed z is harmless postprocessing. Two distinct
    challenges answered with the *same* alpha identify a fixed factor. -/
theorem reuse_alpha {a a' alpha alpha' e e' : E}
    (ne : e ≠ e') (h : e*a + alpha = e*a' + alpha')
    (h' : e'*a + alpha = e'*a' + alpha') : a = a' ∧ alpha = alpha' := by
  have equal : (e - e') * a = (e - e') * a' := by grind
  have nz : e - e' ≠ 0 := by grind
  have same : a = a' := Dsig.Piop.LawfulIntegralDomain.mul_left_cancel nz equal
  grind

#assert_std_axioms sendPads_sent sent_sendPads load_store store_load
#assert_std_axioms explain_run run_explain coins_record record_coins exact checks reuse_alpha

/-! ## The linked batch slot

At a matched prefix, put the witness and the recovered recorder bank
into a table d. Place all remaining free bits x *once* by E. The clear
batch rounds are Q(d + E x), and their direct pads are the projection
P x of those same bits. The observation is therefore
`(V(d + E x), Q(d + E x) XOR P x)`. V must include the other visible
linear and bank observations. Q and V may depend on the matched prefix.
-/

variable {n t m l : Nat}

structure Tail (n t m l : Nat) where
  place : BitVec n → BitVec t
  pads : BitVec n → BitVec l
  opening : BitVec t → BitVec m
  batch : BitVec t → BitVec l
  place_add : ∀ x y, place (x ^^^ y) = place x ^^^ place y
  pads_add : ∀ x y, pads (x ^^^ y) = pads x ^^^ pads y
  opening_add : ∀ x y, opening (x ^^^ y) = opening x ^^^ opening y
  batch_add : ∀ x y, batch (x ^^^ y) = batch x ^^^ batch y

namespace Tail
variable (r : Tail n t m l)

def observe (d : BitVec t) (x : BitVec n) : Offset m l :=
  (r.opening (d ^^^ r.place x), r.batch (d ^^^ r.place x) ^^^ r.pads x)

def maps : Shared n m l where
  first x := r.opening (r.place x)
  second x := r.batch (r.place x) ^^^ r.pads x
  firstXor x y := by rw [r.place_add,r.opening_add]
  secondXor x y := by
    rw [r.place_add,r.batch_add,r.pads_add]
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc (r.batch (r.place y)),
      BitVec.xor_comm (r.batch (r.place y)) (r.pads x)]
    simp only [BitVec.xor_assoc]

def base (d : BitVec t) : Offset m l := (r.opening d,r.batch d)

theorem factor (d : BitVec t) :
    r.observe d = r.maps.view (r.base d) := by
  funext x
  simp only [observe,r.opening_add,r.batch_add,Shared.view,base,maps,BitVec.xor_assoc]

/-- Check the exact two-stage correction used by the joint-view harness
    in dsig-slab/src/zk.rs. The second correction lies in the kernel
    of the opening map and consumes no batch slots. -/
theorem repair (d d' : BitVec t) (delta z : BitVec n)
    (h₁ : r.opening ((d ^^^ d') ^^^ r.place delta) = 0#m)
    (h₂ : r.opening (r.place z) = 0#m)
    (h₃ : r.pads z = 0#l)
    (h₄ : r.batch (r.place z) = r.batch ((d ^^^ d') ^^^ r.place delta) ^^^ r.pads delta) :
    r.maps.Fits (r.base d) (r.base d') := by
  refine ⟨delta ^^^ z, ?_, ?_⟩
  · simp only [maps,base,r.place_add,r.opening_add,h₂,BitVec.xor_zero]
    rw [r.opening_add,r.opening_add] at h₁
    exact (BitVec.xor_eq_zero_iff.mp h₁).symm
  · simp only [maps,base,r.place_add,r.batch_add,r.pads_add,h₃,BitVec.xor_zero]
    rw [r.batch_add,r.batch_add] at h₄
    rw [h₄]
    rw [BitVec.xor_comm (r.batch (r.place delta)), BitVec.xor_assoc,
      BitVec.xor_assoc (r.batch d ^^^ r.batch d') (r.batch (r.place delta)) (r.pads delta),
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end Tail

variable (tail : Wire s k → Tail n t m l)
variable (a b : Bank s k → BitVec t)

/-- The base table depends on *one* bank of recorder slots. Neither
    reconstruction uses an independently sampled copy of these slots. -/
def joint (x : Bank s k × BitVec n) : Wire s k × Offset m l :=
  let o := record p hash x.1
  (o, (tail o).observe (a x.1) x.2)

def Covers : Prop :=
  ∀ o, (tail o).maps.Fits ((tail o).base (a (coins p hash o)))
                           ((tail o).base (b (coins q hash o)))

noncomputable def jointMatch (ok : Covers p q hash tail a b) :
    Match (joint p hash tail a) (joint q hash tail b) := by
  apply Match.append (coupled p q hash)
    (f := fun x => (tail (record p hash x)).observe (a x))
    (g := fun x => (tail (record q hash x)).observe (b x))
  intro x
  have fit := ok (record p hash x)
  rw [coins_record] at fit
  rw [(coupled p q hash).same x, Tail.factor, Tail.factor]
  exact Shared.translate _ _ _ fit

/-- Exact equality with multiplicities for the joint prefix and the
    recorded additive observations, including the *same* batch slot
    in table placement and on the wire. -/
theorem joint_exact_iff (xs : List (Bank s k × BitVec n))
    (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    (xs.map (joint p hash tail a)).Perm (xs.map (joint q hash tail b)) ↔
    Covers p q hash tail a b := by
  constructor
  · intro h o
    have mem := h.mem_iff.mp (List.mem_map.mpr ⟨(coins p hash o,0), all _,rfl⟩)
    obtain ⟨⟨y,v⟩,_,e⟩ := List.mem_map.mp mem
    simp only [joint,record_coins,Prod.mk.injEq] at e
    obtain ⟨head,rest⟩ := e
    rw [head,Tail.factor,Tail.factor] at rest
    have hy : coins q hash o = y := by rw [← head,coins_record]
    unfold Covers at *
    rw [hy]
    exact Shared.of_equal _ _ _ rest.symm
  · intro ok
    exact (jointMatch p q hash tail a b ok).exact id xs nd all

/-- If one bank bit is read with weight one and used as the direct pad
    of that same send, changing the bit cannot move the message. Two
    independent copies would predict a correction where none exists. -/
def overlap : Tail 1 1 1 1 where
  place := id
  pads := id
  batch := id
  opening _ := 0
  place_add _ _ := rfl
  pads_add _ _ := rfl
  batch_add _ _ := rfl
  opening_add _ _ := by decide

theorem shared_slot (x y : BitVec 1) :
    overlap.observe 0 x ≠ overlap.observe 1 y := by
  revert x y
  decide

#assert_std_axioms Tail.factor Tail.repair joint_exact_iff shared_slot
end PanZk.Zkvm.RecorderCoupling

namespace PanZk.Zkvm.RecorderCoupling

open PanZk.Zkvm.GuestPrivacy
set_option autoImplicit false
variable {s k : Nat} {R : Type}

/-- Given fixed other coins, allow the observed commitment root to
    depend arbitrarily on this same bank. The challenged run, including
    clear messages, may depend on the root. -/
structure Rooted (R : Type) (s k : Nat) where
  commit : Bank s k → R
  program : R → Program s k

namespace Rooted
variable (f g : Rooted R s k) (derive : R → Challenge s k)

def showView (x : Bank s k) : R × Wire s k :=
  let r := f.commit x
  (r, record (f.program r) (derive r) x)

def inverse (v : R × Wire s k) : Bank s k :=
  coins (f.program v.1) (derive v.1) v.2

def consistent (v : R × Wire s k) : Prop :=
  f.commit (f.inverse derive v) = v.1

theorem inverse_show (x : Bank s k) :
    f.inverse derive (f.showView derive x) = x :=
  coins_record _ _ _

theorem show_inverse (v : R × Wire s k) (h : f.consistent derive v) :
    f.showView derive (f.inverse derive v) = v := by
  unfold consistent inverse at h
  simp only [showView,h,inverse,record_coins]

theorem support (v : R × Wire s k) :
    (∃ x, f.showView derive x = v) ↔ f.consistent derive v := by
  constructor
  · rintro ⟨x,rfl⟩
    unfold consistent
    rw [inverse_show]
    rfl
  · exact fun h => ⟨_, f.show_inverse derive v h⟩

/-- A deterministic root selects a subset of possible observations.
    The bank is uniquely recoverable from the view and the *chosen*
    witness. Thus equal supports suffice here, with no assumption that
    bank slots are uniform after conditioning on their root. -/
theorem exact_iff (xs : List (Bank s k))
    (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    (xs.map (f.showView derive)).Perm (xs.map (g.showView derive)) ↔
      ∀ v, f.consistent derive v ↔ g.consistent derive v := by
  have mem (a : Rooted R s k) (v : R × Wire s k) :
      v ∈ xs.map (a.showView derive) ↔ a.consistent derive v := by
    rw [List.mem_map, ← a.support]
    exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,all x,h⟩⟩
  have nodup (a : Rooted R s k) : (xs.map (a.showView derive)).Nodup := by
    apply List.Pairwise.map _ _ nd
    intro x y ne eq
    apply ne
    simpa only [inverse_show] using congrArg (a.inverse derive) eq
  rw [List.perm_ext_iff_of_nodup (nodup f) (nodup g)]
  simp only [mem]

#assert_std_axioms inverse_show show_inverse support exact_iff
/-- Negative control for the root condition. A single send can be
    uniform and its pad can be uniform, yet giving both to the receiver
    determines the message. This is a deliberately revealing commitment,
    not a claim about a Merkle digest. -/
def padRoot (message : E) : Rooted E 1 0 where
  commit x := x 0
  program _ := ⟨fun _ _ => message, fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩

theorem padRoot_distinguishes (h : E → Challenge 1 0) (x y : Bank 1 0)
    {a b : E} (ne : a ≠ b) :
    (padRoot a).showView h x ≠ (padRoot b).showView h y := by
  intro eq
  have root : x 0 = y 0 := congrArg Prod.fst eq
  have e := congrArg (fun v => v.2.msg 0) eq
  change sent _ _ _ = sent _ _ _ at e
  rw [sent,sent] at e
  change a + x 0 = b + y 0 at e
  grind

#assert_std_axioms padRoot_distinguishes
end Rooted
end PanZk.Zkvm.RecorderCoupling
