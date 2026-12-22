-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WithdrawalScreen

/-!
# One layer of the screen: the circuit that refutes a false assertion

The screen has two layers: `hiddenLayer` takes a withdrawal to the units, `outputLayer` the units to the verdict
(`verdict_layers`). `stepCircuit m` holds both, each on its own public input and output, so one key serves either
layer: a satisfied circuit says that `b` is the hidden layer of `x` **and** `v` the output layer of `a`. Who refutes layer
`i` proves both and the contract compares the one that is in question with the assertion's commitments; the other pair is
the prover's choice, and true.

The first four public words are a digest that no row reads. The contract puts the challenger's address, the layer and the
two commitments in it, so a proof is of use to no one else and for nothing else.

* `refuteStep_sound`: what a satisfied circuit says;
* `honest_step_not_refuted`: an assertion with the layer's true output has no refutation;
* `first_false_step`: a chain of states that starts right and ends wrong has a layer that starts right and ends wrong,
  which is the one to refute.
-/

namespace PanZk.Zkvm.WithdrawalScreen
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
set_option autoImplicit false

/-! ## The layers -/

/-- Layer 0: the units of a withdrawal. -/
def hiddenLayer (m : Model) (x : Withdrawal) : List Nat := (units m x).map Int.toNat

/-- Layer 1: the verdict of the units. -/
def outputLayer (m : Model) (h : List Nat) : Nat := if 0 < outDot m.out (h.map Int.ofNat) + m.bias then 2 else 1

theorem units_nonneg (m : Model) (x : Withdrawal) : ∀ h ∈ units m x, 0 ≤ h := by
  intro h hh
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hh
  omega

theorem units_toNat (m : Model) (x : Withdrawal) : (hiddenLayer m x).map Int.ofNat = units m x := by
  rw [hiddenLayer, List.map_map]
  conv => rhs; rw [← List.map_id (units m x)]
  refine List.map_congr_left fun h hh => ?_
  exact Int.toNat_of_nonneg (units_nonneg m x h hh)

theorem verdict_layers (m : Model) (x : Withdrawal) : verdict m x = outputLayer m (hiddenLayer m x) := by
  unfold outputLayer; rw [units_toNat]; rfl

theorem hiddenLayer_le {m : Model} (ok : m.Ok) (x : Withdrawal) : ∀ h ∈ hiddenLayer m x, h ≤ 2 ^ 30 := by
  intro h hh
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh
  have := units_le ok x u hu; omega

/-! ## The circuit -/

/-- A new public word and the one row that defines it. -/
def defPubW (row : WWord → SlabAndRow) : SlabM WWord := do
  let x ← allocPubWord
  emitRow (row x)
  return x

theorem defPubW_sound (w : Nat → BitVec 64) (row : WWord → SlabAndRow) : SlabSound w (defPubW row) (fun x => (row x).Sat w) := by
  unfold defPubW
  apply (allocPubWord_sound w).step; intro x _
  apply (emitRow_sound w _).step; intro _ h
  exact .pure w _ h

/-- A unit whose value is public. -/
def unitPubW (ms : List SlabLin) (u : List Int × Int) : SlabM WWord := do
  let s ← dotW u.1 ms (.const (BitVec.ofInt 64 u.2))
  let s ← s.asWord
  defPubW fun p => ⟨s.lin, (signOf s).not, p.lin⟩

/-- The sign of `logit - 1` of given units. -/
def outputW (m : Model) (hs : List WWord) : SlabM WWord := do
  let y ← outW m.out hs (.const (BitVec.ofInt 64 (m.bias - 1 + outNegs m.out (m.hidden.map fun _ => 0))))
  y.asWord

structure StepPub where
  x : Pub
  a : List WWord
  b : List WWord
  v : WWord

def step (m : Model) : SlabM StepPub := do
  let p ← pubW
  let a ← eachW (fun _ => allocPubWord) m.hidden
  let ms ← featuresW m p
  let b ← eachW (unitPubW ms) m.hidden
  let y ← outputW m a
  let v ← verdictW y
  return ⟨p, a, b, v⟩

/-- **The circuit.** Public: a digest, a withdrawal, units `a`, units `b`, a verdict. -/
def stepCircuit (m : Model) : SlabCircuit := SlabM.build (step m)

/-! ## Its public words -/

/-- A program that adds the words it returns to the public ones, in order. -/
def Adds {α : Type} (p : SlabM α) (f : α → List Nat) : Prop := ∀ s : SlabSt, (p.run s).2.pubIoRev = (f (p.run s).1).reverse ++ s.pubIoRev

theorem Adds.bind {α β : Type} {p : SlabM α} {q : α → SlabM β} {f : α → List Nat} {g : α → β → List Nat} {h : β → List Nat} (hp : Adds p f)
    (hq : ∀ a, Adds (q a) (g a)) (e : ∀ s : SlabSt, let r := p.run s; h ((q r.1).run r.2).1 = f r.1 ++ g r.1 ((q r.1).run r.2).1) : Adds (p >>= q) h := by
  intro s
  rw [SlabM.run_bind, hq, hp, e s, List.reverse_append, List.append_assoc]

theorem adds_each {α : Type} (f : α → SlabM WWord) (h : ∀ a, Adds (f a) (fun x => [x.idx])) : ∀ l : List α, Adds (eachW f l) (fun xs => xs.map (·.idx))
  | [] => fun _ => rfl
  | a :: l => by
    unfold eachW
    refine (h a).bind (g := fun x xs => xs.tail.map (·.idx)) (fun x => ?_) fun s => rfl
    intro s
    simp only [SlabM.run_bind, SlabM.run_pure, List.tail_cons]
    exact adds_each f h l s

theorem adds_none {α : Type} {p : SlabM α} (h : ∀ s, (p.run s).2.pubIoRev = s.pubIoRev) : Adds p (fun _ => []) := fun s => by simpa using h s

theorem featuresW_pub (m : Model) (p : Pub) (s : SlabSt) : ((featuresW m p).run s).2.pubIoRev = s.pubIoRev := by
  unfold featuresW
  simp only [SlabM.run_bind, SlabM.run_pure]
  rw [eachW_pub, asWord_pub, hashW_pub]
  · show ((eachW _ _).run _).2.pubIoRev = _
    rw [eachW_pub, eachW_pub]
    · rfl
    · intro ks s; unfold drainW; simp only [SlabM.run_bind]; show ((mulW _ _).run s).2.pubIoRev = _; exact mulW_pub _ _ _
    · intro t s; rfl
  · intro b s; unfold bitW; simp only [SlabM.run_bind, SlabM.run_pure]; exact asWord_pub _ _

theorem unitPubW_adds (ms : List SlabLin) (u : List Int × Int) : Adds (unitPubW ms u) (fun x => [x.idx]) := by
  intro s
  unfold unitPubW
  simp only [SlabM.run_bind]
  show _ :: ((Opd.asWord _).run _).2.pubIoRev = _
  rw [asWord_pub, dotW_pub]; rfl

theorem outputW_pub (m : Model) (hs : List WWord) (s : SlabSt) : ((outputW m hs).run s).2.pubIoRev = s.pubIoRev := by
  unfold outputW
  simp only [SlabM.run_bind]
  rw [asWord_pub, outW_pub]

def StepPub.words (q : StepPub) : List Nat :=
  q.x.digest.indices ++ [q.x.r0.idx, q.x.r1.idx, q.x.r2.idx, q.x.amount.idx, q.x.balance.idx, q.x.isNew.idx] ++ q.a.map (·.idx) ++ q.b.map (·.idx) ++ [q.v.idx]

theorem step_adds (m : Model) : Adds (step m) StepPub.words := by
  intro s
  unfold step
  simp only [SlabM.run_bind, SlabM.run_pure]
  have e : ∀ (y : WWord) (t : SlabSt), ((verdictW y).run t).2.pubIoRev = ((verdictW y).run t).1.idx :: t.pubIoRev := fun _ _ => rfl
  rw [e, outputW_pub, adds_each _ (unitPubW_adds _), featuresW_pub, adds_each _ (fun _ _ => rfl)]
  simp only [StepPub.words, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
  rfl

theorem eachW_length {α β : Type} (f : α → SlabM β) : ∀ (l : List α) (s : SlabSt), ((eachW f l).run s).1.length = l.length
  | [], _ => rfl
  | a :: l, s => by unfold eachW; simp only [SlabM.run_bind, SlabM.run_pure, List.length_cons]; rw [eachW_length f l]

/-! ## What it says -/

theorem outputW_sound {m : Model} (ok : m.Ok) (w : Nat → BitVec 64) (hs : List WWord) (h : List Nat) (hl : h.length = m.hidden.length)
    (hh : hs.map (·.val w) = h.map (BitVec.ofNat 64)) (small : ∀ x ∈ h, x ≤ 2 ^ 30) :
    SlabSound w (outputW m hs) (fun y => (y.val w).getLsbD 63 = decide (outDot m.out (h.map Int.ofNat) + m.bias ≤ 0)) := by
  unfold outputW
  have hh' : hs.map (·.val w) = (h.map Int.ofNat).map (BitVec.ofInt 64) := by
    rw [hh, List.map_map]; exact List.map_congr_left fun x _ => (BitVec.ofInt_natCast 64 x).symm
  apply (outW_sound w m.out hs _ _ _ hh' (Opd.val_const _ _)).step; intro o ho
  refine (asWord_sound w _).weaken fun y hy => ?_
  have e : outDot m.out (h.map Int.ofNat) - outNegs m.out (h.map Int.ofNat) + (m.bias - 1 + outNegs m.out (m.hidden.map fun _ => 0)) =
      outDot m.out (h.map Int.ofNat) + m.bias - 1 := by
    rw [outNegs_eq m.out (h.map Int.ofNat) (m.hidden.map fun _ => 0) (by simp [hl])]; omega
  have b := outDot_abs (2 ^ 30) m.out (h.map Int.ofNat) (by
    intro x hx; obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx; simpa using small n hn)
  have b2 := Nat.mul_le_mul_right (2 ^ 30) (Nat.le_of_lt ok.out)
  have b3 := ok.bias
  rw [hy, ho, e, sign_ofInt (by omega) (by omega)]
  congr 1
  exact propext (by omega)

theorem unitPubW_sound {m : Model} (ok : m.Ok) (w : Nat → BitVec 64) (ms : List SlabLin) (bs : List Bool) (hm : Masks w ms bs)
    (u : List Int × Int) (hu : u ∈ m.hidden) : SlabSound w (unitPubW ms u) (fun p => p.val w = BitVec.ofNat 64 (max 0 (dot u.1 bs + u.2)).toNat) := by
  unfold unitPubW
  apply (dotW_sound w u.1 ms _ _ u.2 hm (Opd.val_const _ _)).step; intro s hs
  apply (asWord_sound w _).step; intro a ha
  have h1 := dot_abs u.1 bs
  have h2 := ok.hidden u hu
  refine (defPubW_sound w _).weaken fun p hp => ?_
  have hp := (PanZk.Keccak.Keccak256Slab.andRow_sat_iff w _ _ _).1 hp
  rw [WWord.eval_lin, WWord.eval_lin, eval_not, eval_signOf, ha, hs, sign_ofInt (by omega) (by omega)] at hp
  rw [hp]
  have cast : ∀ z : Int, 0 ≤ z → BitVec.ofNat 64 z.toNat = BitVec.ofInt 64 z := fun z hz => by
    conv => rhs; rw [← Int.toNat_of_nonneg hz]
    exact (BitVec.ofInt_natCast 64 _).symm
  rw [cast _ (by omega)]
  by_cases q : dot u.1 bs + u.2 < 0
  · rw [Int.max_eq_left (by omega), decide_eq_true q, maskOf, ite_eq_left rfl, BitVec.not_allOnes, BitVec.and_zero]; rfl
  · rw [Int.max_eq_right (by omega), decide_eq_false q, maskOf, ite_eq_right (by decide), BitVec.not_zero, BitVec.and_allOnes]

/-- **What a satisfied step circuit says**, of whatever digest: `b` is the hidden layer of the withdrawal, and the verdict
is the output layer of `a`. -/
theorem refuteStep_sound {m : Model} (ok : m.Ok) {d b : List (BitVec 64)} (hd : d.length = 4) {x : Withdrawal} {a : List Nat} {v : BitVec 64}
    (ha : x.amount.toNat < 2 ^ 56) (hb : x.balance.toNat < 2 ^ 56) (la : a.length = m.hidden.length) (lb : b.length = m.hidden.length)
    (small : ∀ h ∈ a, h ≤ 2 ^ 30) {w : Nat → BitVec 64}
    (h : (stepCircuit m).Sat (d ++ x.words ++ a.map (BitVec.ofNat 64) ++ b ++ [v]) w) :
    b = (hiddenLayer m x).map (BitVec.ofNat 64) ∧ v = BitVec.ofNat 64 (outputLayer m a) := by
  obtain ⟨hio, hand, hmul, -⟩ := (sat_iff_pubIo _ _ w).1 h
  have hrows : ((step m).run SlabSt.empty).2.RowsSat w := (toCircuit_rows_iff w _).1 ⟨hand, hmul⟩
  have hp := step_adds m SlabSt.empty
  have hp : (stepCircuit m).pubIoWords = ((step m).run SlabSt.empty).1.words := by
    show ((step m).run SlabSt.empty).2.pubIoRev.reverse = _
    rw [hp]; simp [SlabSt.empty]
  rw [hp] at hio
  have la' : ((step m).run SlabSt.empty).1.a.length = m.hidden.length := by
    unfold step; simp only [SlabM.run_bind, SlabM.run_pure]; exact eachW_length _ _ _
  have lb' : ((step m).run SlabSt.empty).1.b.length = m.hidden.length := by
    unfold step; simp only [SlabM.run_bind, SlabM.run_pure]; exact eachW_length _ _ _
  have key : SlabSound w (step m) (fun q => q.x.read w = x → q.a.map (·.val w) = a.map (BitVec.ofNat 64) →
      q.b.map (·.val w) = (hiddenLayer m x).map (BitVec.ofNat 64) ∧ q.v.val w = BitVec.ofNat 64 (outputLayer m a)) := by
    unfold step
    apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro p _
    apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro as _
    have skip : (¬ (p.read w = x ∧ as.map (·.val w) = a.map (BitVec.ofNat 64))) ∨ (p.read w = x ∧ as.map (·.val w) = a.map (BitVec.ofNat 64)) := (Classical.em _).symm
    rcases skip with no | ⟨hx, hm⟩
    · refine ⟨fun s hs hx hm => absurd ⟨hx, hm⟩ no⟩
    have ea : p.amount.val w = x.amount := by rw [← hx]; rfl
    have eb : p.balance.val w = x.balance := by rw [← hx]; rfl
    apply (featuresW_sound ok w p (by rw [ea]; exact ha) (by rw [eb]; exact hb)).step; intro ms hms
    apply (eachW_sound w _ (·.val w) (fun u : List Int × Int => BitVec.ofNat 64 (max 0 (dot u.1 (features m (p.read w)) + u.2)).toNat) m.hidden
      fun u hu => unitPubW_sound ok w ms _ hms u hu).step
    intro bs hbs
    apply (outputW_sound ok w as a la hm small).step; intro y hy
    apply (verdictW_sound w y).step; intro v hv
    refine .pure w _ fun _ _ => ⟨?_, ?_⟩
    · rw [hbs, hx, hiddenLayer, units, List.map_map, List.map_map]; rfl
    · rw [hv, hy]
      unfold outputLayer
      by_cases q : 0 < outDot m.out (a.map Int.ofNat) + m.bias
      · simp [q, show ¬ outDot m.out (a.map Int.ofNat) + m.bias ≤ 0 by omega]
      · simp [q, show outDot m.out (a.map Int.ofNat) + m.bias ≤ 0 by omega]
  have key := key.hold SlabSt.empty hrows
  generalize ((step m).run SlabSt.empty).1 = q at *
  have dl : q.x.digest.words.length = 4 := q.x.digest.len_eq
  simp only [StepPub.words, List.map_append, List.map_map] at hio
  obtain ⟨h1, h2⟩ := List.append_inj hio (by simp [hd, la, lb, la', lb', Withdrawal.words, WVec.indices, dl])
  obtain ⟨h1, h3⟩ := List.append_inj h1 (by simp [hd, la, la', Withdrawal.words, WVec.indices, dl])
  obtain ⟨h1, h4⟩ := List.append_inj h1 (by simp [hd, Withdrawal.words, WVec.indices, dl])
  obtain ⟨-, h5⟩ := List.append_inj h1 (by simp [hd, WVec.indices, dl])
  have hx : q.x.read w = x := by
    simp only [Withdrawal.words, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h5
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h5
    cases x
    exact (Withdrawal.mk.injEq ..).mpr ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm⟩
  obtain ⟨k1, k2⟩ := key hx h4.symm
  refine ⟨h3.trans k1, ?_⟩
  have h2 : v = q.v.val w := by simpa [WWord.val] using h2
  rw [h2, k2]

/-! ## Assertions -/

/-- **An honest layer has no refutation**: a satisfied circuit whose input is the asserted one gives the asserted
output, at either layer. -/
theorem honest_step_not_refuted {m : Model} (ok : m.Ok) {d b : List (BitVec 64)} (hd : d.length = 4) {x : Withdrawal} {a : List Nat} {v : BitVec 64}
    (ha : x.amount.toNat < 2 ^ 56) (hb : x.balance.toNat < 2 ^ 56) (la : a.length = m.hidden.length) (lb : b.length = m.hidden.length)
    (small : ∀ h ∈ a, h ≤ 2 ^ 30) (refutes : b ≠ (hiddenLayer m x).map (BitVec.ofNat 64) ∨ v ≠ BitVec.ofNat 64 (outputLayer m a)) :
    ¬ ∃ w, (stepCircuit m).Sat (d ++ x.words ++ a.map (BitVec.ofNat 64) ++ b ++ [v]) w := by
  rintro ⟨w, h⟩
  have := refuteStep_sound ok hd ha hb la lb small h
  rcases refutes with r | r
  · exact r this.1
  · exact r this.2

/-- **Where to refute**: states `s` against the true ones `t`, right at 0 and wrong at `n`. -/
theorem first_false_step {α : Type} (s t : Nat → α) : ∀ n, s 0 = t 0 → s n ≠ t n → ∃ i, i < n ∧ s i = t i ∧ s (i + 1) ≠ t (i + 1)
  | 0, h0, hn => absurd h0 hn
  | n + 1, h0, hn => by
    by_cases h : s n = t n
    · exact ⟨n, by omega, h, hn⟩
    · obtain ⟨i, hi, h1, h2⟩ := first_false_step s t n h0 h
      exact ⟨i, by omega, h1, h2⟩

/-! ## Teeth -/

/-- The layers of the policy on the drain and the ordinary withdrawal. -/
#tooth tooth_layers : outputLayer policy (hiddenLayer policy drainOf) = 2 ∧ outputLayer policy (hiddenLayer policy ordinary) = 1 ∧
    hiddenLayer policy drainOf ≠ hiddenLayer policy ordinary := by decide

/-- **The drain's units called the ordinary one's have no proof**, whatever else is claimed. -/
#tooth tooth_false_units : ∀ (d : List (BitVec 64)) (a : List Nat) (v : BitVec 64), d.length = 4 → a.length = 3 → (∀ h ∈ a, h ≤ 2 ^ 30) →
    ¬ ∃ w, (stepCircuit policy).Sat (d ++ drainOf.words ++ a.map (BitVec.ofNat 64) ++ (hiddenLayer policy ordinary).map (BitVec.ofNat 64) ++ [v]) w :=
  fun _ _ _ hd la small => honest_step_not_refuted policy_ok hd (by decide) (by decide) la (by decide) small (.inl (by decide))

/-- **Nor has "clean" as the verdict of the drain's units.** -/
#tooth tooth_false_output : ∀ (d b : List (BitVec 64)) (x : Withdrawal), d.length = 4 → b.length = 3 → x.amount.toNat < 2 ^ 56 → x.balance.toNat < 2 ^ 56 →
    ¬ ∃ w, (stepCircuit policy).Sat (d ++ x.words ++ (hiddenLayer policy drainOf).map (BitVec.ofNat 64) ++ b ++ [1#64]) w :=
  fun _ _ _ hd lb h1 h2 => honest_step_not_refuted policy_ok hd h1 h2 (by decide) lb (by decide) (.inr (by decide))

#assert_std_axioms refuteStep_sound honest_step_not_refuted first_false_step verdict_layers tooth_layers tooth_false_units tooth_false_output

end PanZk.Zkvm.WithdrawalScreen
