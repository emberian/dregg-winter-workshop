import Dsig.Sidecar.QuadCircuit

/-!
# `Dsig.Sidecar.Eval` — evaluating a circuit on an input array, and witness bytes

The witness generators (`Ed25519Witness`, `Secp256k1Witness`) fill an input array and check it
with `checksVanish`, which evaluates the circuit layer by layer on arrays: every zero check of
every height vanishes. `encodeWitness` is the file format the prover reads: `inSize` field
elements, each `feBytes q` little-endian bytes (the element width of the `QCR1` header).
-/

namespace Dsig.Sidecar

set_option autoImplicit false

variable {q : Nat} [NeZero q]

def sumArr (V : Array (Fin q)) (ts : List (Term q)) : Fin q :=
  ts.foldl (fun acc t => acc + t.coeff * V.getD t.left 0 * V.getD t.right 0) 0

/-- Every zero check of `c` vanishes on `input`, evaluated height by height. -/
def checksVanish (c : QCircuit q) (input : Array (Fin q)) : Bool :=
  (c.layers.foldl (fun (acc : Bool × Array (Fin q)) l =>
    (acc.1 && l.checks.all (fun chk => sumArr acc.2 chk == 0),
      (l.wires.map (sumArr acc.2)).toArray)) (true, input)).1

/-- An input vector as bytes: each element in `feBytes q` little-endian bytes. -/
def encodeWitness (a : Array (Fin q)) : ByteArray :=
  a.foldl (fun b x => putLE b (feBytes q) x.val) ByteArray.empty


/-- Interpret the evaluator's zero-padded array as a circuit input. -/
def readInput (a : Array (Fin q)) (i : Nat) : Fin q := a.getD i 0

theorem sumArr_eq (a : Array (Fin q)) (ts : List (Term q)) :
    sumArr a ts = sumTerms (readInput a) ts := by
  suffices ∀ x : Fin q, ts.foldl (fun acc t => acc + t.coeff * a.getD t.left 0 * a.getD t.right 0) x =
      x + sumTerms (readInput a) ts by simpa [sumArr] using this 0
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro x
    rw [List.foldl_cons, ih, sumTerms_cons]
    unfold readInput
    grind

private def runLayers (ls : List (Layer q)) (ok : Bool) (a : Array (Fin q)) : Bool :=
  (ls.foldl (fun (acc : Bool × Array (Fin q)) l =>
    (acc.1 && l.checks.all (fun chk => sumArr acc.2 chk == 0),
      (l.wires.map (sumArr acc.2)).toArray)) (ok, a)).1

private theorem runLayers_sound (c : QCircuit q) (input : Nat → Fin q)
    (ls : List (Layer q)) (off : Nat) (ok : Bool) (a : Array (Fin q))
    (hl : ∀ j, j < ls.length → c.layerAt (off + j) = ls.getD j ⟨[], []⟩)
    (ha : readInput a = c.val input off) (h : runLayers ls ok a = true) :
    ok = true ∧ ∀ j, j < ls.length → ∀ ts ∈ (c.layerAt (off + j)).checks,
      sumTerms (c.val input (off + j)) ts = 0 := by
  induction ls generalizing off ok a with
  | nil => exact ⟨h, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | cons l ls ih =>
    have he : c.layerAt off = l := by simpa using hl 0 (by simp)
    have hn : readInput (l.wires.map (sumArr a)).toArray = c.val input (off + 1) := by
      funext i
      rw [QCircuit.val, he, ← ha]
      simp only [readInput, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_map, List.getD_eq_getElem?_getD]
      cases l.wires[i]? <;> simp [sumArr_eq]
    have ht : ∀ j, j < ls.length → c.layerAt (off + 1 + j) = ls.getD j ⟨[], []⟩ := by
      intro j hj
      rw [show off + 1 + j = off + (j + 1) by omega, hl _ (by simp [hj])]
      simp [List.getD_eq_getElem?_getD]
    obtain ⟨hb, hs⟩ := ih (off + 1) (ok && l.checks.all (fun ts => sumArr a ts == 0)) _ ht hn h
    obtain ⟨hok, hall⟩ := Bool.and_eq_true_iff.mp hb
    refine ⟨hok, ?_⟩
    intro j hj
    cases j with
    | zero =>
      rw [Nat.add_zero, he, ← ha]
      intro ts hm
      rw [← sumArr_eq]
      exact eq_of_beq (List.all_eq_true.mp hall ts hm)
    | succ j =>
      rw [show off + j.succ = off + 1 + j by omega]
      exact hs j (by simpa using hj)

/-- The wire at index zero is a separate admission check. Vanishing alone
does not establish its value. -/
def checkWitness (c : QCircuit q) (a : Array (Fin q)) : Bool :=
  decide (readInput a 0 = 1) && checksVanish c a

theorem checkWitness_sound {c : QCircuit q} {a : Array (Fin q)} (h : checkWitness c a = true) :
    c.Holds (readInput a) := by
  obtain ⟨ho, hv⟩ := Bool.and_eq_true_iff.mp h
  have ht := runLayers_sound c (readInput a) c.layers 0 true a
    (fun j _ => by simp only [Nat.zero_add, QCircuit.layerAt]) rfl hv
  exact ⟨of_decide_eq_true ho, by simpa only [Nat.zero_add] using ht.2⟩

/-- In a stack each copy has its own constant wire. -/
def checkStack (c : QCircuit q) (n : Nat) (a : Array (Fin q)) : Bool :=
  checkWitness (stack n c c.lgStride) a &&
    (List.range n).all fun i => decide (readInput a (stackIdx (c.lgStride 0) i 0) = 1)

theorem checkStack_sound {c : QCircuit q} {n : Nat} {a : Array (Fin q)}
    (h : checkStack c n a = true) :
    (stack n c c.lgStride).Holds (readInput a) ∧
      ∀ i, i < n → readInput a (stackIdx (c.lgStride 0) i 0) = 1 := by
  simp only [checkStack, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨checkWitness_sound h.1, h.2⟩

end Dsig.Sidecar
