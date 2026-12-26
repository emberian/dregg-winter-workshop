-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ReflectiveSkewRatchet
import PanZk.ZkLean.WordRatchetFloor

/-!
# What a certificate about circuits of words says of the circuits

`WordRatchets` (`PanZk.ZkLean.WordRatchetFloor`) is about two lists of gates over numbers. A receiver writes the lists from two circuits (`SLBC`) that it holds, and `Reads` is what it looks at to do so:
each row is the sum of two words that the list has, and each product is one of words.

`ratchets_same`: then the two circuits take the same public words (`SlabSupercompile.Same`), which is what a list of passes shows by `replay_same`. The statement needs no bound on its numbers: in a circuit that
runs from its given words every word is one of 64 bits (`wrapped`). `lots_same` is the example, for the circuits of `ReflectiveSkewRatchet`.
-/

namespace PanZk.ZkLean.WordRatchet

set_option autoImplicit false

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabSupercompile Dsig.Compiler.SlabGadgets
open PanZk.ZkLean.VaultFloor (add_eq mul_eq)
open PanZk.ZkLean.ParetoRatchetFloor (Le Lt le_iff lt_iff)
open WordRatchetFloor
open Dsig.Compiler.WRegion

/-! ## The lists -/

def gates : WGates → List WGate
  | .nil => []
  | .cons g l => g :: gates l

def places : Pairs → List (Nat × Nat)
  | .nil => []
  | .cons i j l => (i, j) :: places l

/-- The same words, the old circuit's in the place of the new one's. -/
def turned : Pairs → Pairs
  | .nil => .nil
  | .cons i j l => .cons j i (turned l)

private theorem num_b0 (b : VaultFloor.Bits) : VaultFloor.num (.b0 b) = 2 * VaultFloor.num b := (add_eq _ _).trans (Nat.two_mul _).symm
private theorem num_b1 (b : VaultFloor.Bits) : VaultFloor.num (.b1 b) = 2 * VaultFloor.num b + 1 := congrArg Nat.succ (num_b0 b)

theorem modulus_eq : modulus = 2 ^ 64 := by
  simp only [modulus, num_b0, num_b1, show VaultFloor.num .nil = 0 from rfl]

theorem sat_iff (m : Nat) (w : Nat → Nat) : ∀ gs, sat m w gs ↔ ∀ g ∈ gates gs, gateSat m w g
  | .nil => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | .cons g l => by
    rw [show sat m w (.cons g l) = (gateSat m w g ∧ sat m w l) from rfl, sat_iff m w l]
    simp [gates]

theorem agree_iff (w v : Nat → Nat) : ∀ p, agree w v p ↔ ∀ x ∈ places p, w x.1 = v x.2
  | .nil => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | .cons i j l => by
    rw [show agree w v (.cons i j l) = (w i = v j ∧ agree w v l) from rfl, agree_iff w v l]
    simp [places]

theorem add_iff {m : Nat} {w : Nat → Nat} {a b s : Nat} : gateSat m w (.add a b s) ↔ w s < m ∧ ∃ k, w a + w b = w s + m * k := by
  show (Lt (w s) m ∧ ∃ k, VkRefinement.add (w a) (w b) = VkRefinement.add (w s) (VkRefinement.mul m k)) ↔ _
  simp only [lt_iff, add_eq, mul_eq]

theorem mul_iff {m : Nat} {w : Nat → Nat} {a b lo hi : Nat} : gateSat m w (.mul a b lo hi) ↔ w lo < m ∧ w a * w b = w lo + m * w hi := by
  show (Lt (w lo) m ∧ VkRefinement.mul (w a) (w b) = VkRefinement.add (w lo) (VkRefinement.mul m (w hi))) ↔ _
  simp only [lt_iff, add_eq, mul_eq]

theorem isIn_cons {x i : Nat} {f : Nat → Nat} : isIn (cons (x + 1) f) i ↔ x = i ∨ isIn f i := by
  constructor
  · rintro ⟨_ | k, h⟩
    · exact .inl (Nat.succ.inj h)
    · exact .inr ⟨k, h⟩
  · rintro (rfl | ⟨k, h⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, h⟩

theorem isIn_givens {i : Nat} : ∀ {p : Pairs}, isIn (givens p) i ↔ ∃ x ∈ places p, x.2 = i
  | .nil => ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | .cons a b l => by
    rw [show givens (.cons a b l) = cons (b + 1) (givens l) from rfl, isIn_cons, isIn_givens (p := l)]
    simp [places]

/-- **In a circuit that runs from its given words every number is a word**: taking each modulo `m` changes nothing that a gate says. -/
theorem wrapped {m : Nat} (n : Nat) {v : Nat → Nat} : ∀ (gs : WGates) (known : Nat → Nat), runs n gs known → (∀ i, isIn known i → v i < m) → sat m v gs → sat m (fun i => v i % m) gs
  | .nil, _, _, _, _ => trivial
  | .cons (.add a b s) l, known, r, small, h => by
    obtain ⟨ha, hb, r⟩ : isIn known a ∧ isIn known b ∧ runs n l (cons (s + 1) known) := r
    obtain ⟨g, h⟩ : gateSat m v (.add a b s) ∧ sat m v l := h
    have g' := add_iff.1 g
    refine ⟨add_iff.2 ?_, wrapped n l _ r (fun i hi => ?_) h⟩
    · simpa only [Nat.mod_eq_of_lt (small a ha), Nat.mod_eq_of_lt (small b hb), Nat.mod_eq_of_lt g'.1] using g'
    · rcases isIn_cons.1 hi with rfl | hi
      · exact g'.1
      · exact small i hi
  | .cons (.mul a b lo hi) l, known, r, small, h => by
    obtain ⟨ha, hb, r⟩ : isIn known a ∧ isIn known b ∧ runs n l (cons (hi + 1) (cons (lo + 1) known)) := r
    obtain ⟨g, h⟩ : gateSat m v (.mul a b lo hi) ∧ sat m v l := h
    have g' := mul_iff.1 g
    have top : v hi < m := by
      have pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (small a ha)
      have less : v a * v b < m * m := Nat.mul_lt_mul_of_lt_of_le (small a ha) (Nat.le_of_lt (small b hb)) pos
      exact Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
    refine ⟨mul_iff.2 ?_, wrapped n l _ r (fun i hi' => ?_) h⟩
    · simpa only [Nat.mod_eq_of_lt (small a ha), Nat.mod_eq_of_lt (small b hb), Nat.mod_eq_of_lt g'.1, Nat.mod_eq_of_lt top] using g'
    · rcases isIn_cons.1 hi' with rfl | hi'
      · exact top
      · rcases isIn_cons.1 hi' with rfl | hi'
        · exact g'.1
        · exact small i hi'

/-! ## The circuits -/

/-- The list `gs` is what the rows of `c` say: each row is a sum of two words of the list or a product of it, and the other way round. -/
structure Reads (c : SlabCircuit) (gs : WGates) : Prop where
  blocks : c.blocks = []
  reads : c.shoutReads = []
  row : ∀ r ∈ c.andRows, ∃ a b s, .add a b s ∈ gates gs ∧ adds r (.word a) (.word b) false s = true
  sum : ∀ a b s, .add a b s ∈ gates gs → ∃ r ∈ c.andRows, adds r (.word a) (.word b) false s = true
  mul : ∀ r ∈ c.mulRows, ∃ a b lo hi, .mul a b lo hi ∈ gates gs ∧ mulIs r (.word a) (.word b) lo hi = true
  product : ∀ a b lo hi, .mul a b lo hi ∈ gates gs → ∃ r ∈ c.mulRows, mulIs r (.word a) (.word b) lo hi = true

theorem add_word {w : Nat → BitVec 64} {a b s : Nat} : gateSat modulus (fun i => (w i).toNat) (.add a b s) ↔ w s = w a + w b := by
  rw [add_iff, modulus_eq, ← BitVec.toNat_inj, BitVec.toNat_add]
  constructor
  · rintro ⟨h, k, e⟩
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · intro h
    exact ⟨(w s).isLt, _, by rw [h]; exact (Nat.mod_add_div _ _).symm⟩

theorem mul_word {w : Nat → BitVec 64} {a b lo hi : Nat} :
    gateSat modulus (fun i => (w i).toNat) (.mul a b lo hi) ↔ (w a).toNat * (w b).toNat = (w lo).toNat + 2 ^ 64 * (w hi).toNat := by
  rw [mul_iff, modulus_eq]
  exact ⟨And.right, fun h => ⟨(w lo).isLt, h⟩⟩

theorem Reads.sat {c : SlabCircuit} {gs : WGates} (h : Reads c gs) {pub : List (BitVec 64)} {w : Nat → BitVec 64} :
    c.Sat pub w ↔ pub = c.pubIoWords.map w ∧ WordRatchetFloor.sat modulus (fun i => (w i).toNat) gs := by
  rw [sat_iff_pubIo, sat_iff]
  have one : ∀ {r : SlabAndRow} {a b s}, adds r (.word a) (.word b) false s = true → (r.Sat w ↔ gateSat modulus (fun i => (w i).toNat) (.add a b s)) := by
    intro r a b s e
    rw [adds_sat e, add_word, eval_word, eval_word, show Slab.bit false = 0#64 from rfl, BitVec.add_zero]
  have two : ∀ {r : SlabMul64Row} {a b lo hi}, mulIs r (.word a) (.word b) lo hi = true → (r.Sat w ↔ gateSat modulus (fun i => (w i).toNat) (.mul a b lo hi)) := by
    intro r a b lo hi e
    rw [mulIs_sat e, mul_word, eval_word, eval_word]
  constructor
  · rintro ⟨p, rows, muls, _⟩
    refine ⟨p, fun g hg => ?_⟩
    cases g with
    | add a b s =>
      obtain ⟨r, hr, e⟩ := h.sum a b s hg
      exact (one e).1 (rows r (by simpa [SlabCircuit.allAndRows, h.blocks] using hr))
    | mul a b lo hi =>
      obtain ⟨r, hr, e⟩ := h.product a b lo hi hg
      exact (two e).1 (muls r hr)
  · rintro ⟨p, all⟩
    refine ⟨p, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨a, b, s, hg, e⟩ := h.row r (by simpa [SlabCircuit.allAndRows, h.blocks] using hr)
      exact (one e).2 (all _ hg)
    · obtain ⟨a, b, lo, hi, hg, e⟩ := h.mul r hr
      exact (two e).2 (all _ hg)
    · simp [SlabCircuit.allShoutReads, h.blocks, h.reads] at hr

/-- Words from numbers that satisfy the gates of a circuit that runs. -/
theorem words {c : SlabCircuit} {gs : WGates} (h : Reads c gs) {n : Nat} {p : Pairs} (r : runs n gs (givens p)) {v : Nat → Nat} (s : WordRatchetFloor.sat modulus v gs)
    (small : ∀ x ∈ places p, v x.2 < 2 ^ 64) : c.Sat (c.pubIoWords.map fun i => BitVec.ofNat 64 (v i)) fun i => BitVec.ofNat 64 (v i) := by
  refine h.sat.2 ⟨rfl, ?_⟩
  simp only [BitVec.toNat_ofNat]
  rw [modulus_eq] at s ⊢
  exact wrapped n gs _ r (fun i hi => by obtain ⟨x, hx, rfl⟩ := isIn_givens.1 hi; exact small x hx) s

theorem places_turned : ∀ p, places (turned p) = (places p).map Prod.swap
  | .nil => rfl
  | .cons i j l => by simp [turned, places, places_turned l]

/-- **A certificate that a receiver takes is of circuits that take the same public words.** `old` runs from its given words, as every circuit in force does; that `new` does is in the statement. -/
theorem ratchets_same {old new : SlabCircuit} {inputs outputs : Pairs} {before after : WGates} (ho : Reads old before) (hn : Reads new after)
    (po : old.pubIoWords = (places inputs ++ places outputs).map Prod.fst) (pn : new.pubIoWords = (places inputs ++ places outputs).map Prod.snd)
    (direct : runs old.numWords before (givens (turned inputs))) (h : WordRatchets (.mk inputs outputs old.numWords before new.numWords after)) :
    Same ⟨old, []⟩ ⟨new, []⟩ := by
  obtain ⟨⟨there, back⟩, _, _, run⟩ := h
  intro pub
  simp only [Circuit.sat_base]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, s⟩ := ho.sat.1 hw
    obtain ⟨v, sv, i, o⟩ := there _ s
    rw [agree_iff] at i o
    refine ⟨fun i => BitVec.ofNat 64 (v i), ?_⟩
    have := words hn run sv fun x hx => by rw [← i x hx]; exact (w x.1).isLt
    rwa [show new.pubIoWords.map (fun i => BitVec.ofNat 64 (v i)) = pub from ?_] at this
    rw [p, po, pn, List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have e : (w x.1).toNat = v x.2 := (List.mem_append.1 hx).elim (i x) (o x)
    simp [← e]
  · rintro ⟨w, hw⟩
    obtain ⟨p, s⟩ := hn.sat.1 hw
    obtain ⟨v, sv, i, o⟩ := back _ s
    rw [agree_iff] at i o
    refine ⟨fun i => BitVec.ofNat 64 (v i), ?_⟩
    have := words ho direct sv fun x hx => by
      rw [places_turned, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      show v y.1 < _
      rw [i y hy]; exact (w y.2).isLt
    rwa [show old.pubIoWords.map (fun i => BitVec.ofNat 64 (v i)) = pub from ?_] at this
    rw [p, po, pn, List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have e : v x.1 = (w x.2).toNat := (List.mem_append.1 hx).elim (i x) (o x)
    simp [e]

#assert_std_axioms modulus_eq sat_iff agree_iff add_iff mul_iff isIn_cons isIn_givens wrapped add_word mul_word Reads.sat words places_turned ratchets_same

/-! ## Two lots at one price -/

open ReflectiveSkewRatchet (separate combined)

def twoGates : WGates := .cons (.mul 0 2 3 4) (.cons (.mul 1 2 5 6) (.cons (.add 3 5 7) .nil))
def oneGates : WGates := .cons (.add 0 1 3) (.cons (.mul 2 3 5 4) .nil)
def lotsIn : Pairs := .cons 0 0 (.cons 1 1 (.cons 2 2 .nil))
def lotsOut : Pairs := .cons 7 5 .nil

theorem reads_separate : Reads separate.circuit.base twoGates where
  blocks := rfl
  reads := rfl
  row r h := ⟨3, 5, 7, by simp [gates, twoGates], by rw [List.mem_singleton.1 (show r ∈ [ReflectiveSkewRatchet.sum 3 5 7] from h)]; decide +kernel⟩
  sum a b s h := by
    simp only [gates, twoGates, List.mem_cons, reduceCtorEq, WGate.add.injEq, false_or, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, List.mem_singleton_self _, by decide +kernel⟩
  mul r h := by
    rcases List.mem_cons.1 (show r ∈ [ReflectiveSkewRatchet.prod 0 2 3 4, ReflectiveSkewRatchet.prod 1 2 5 6] from h) with rfl | h
    · exact ⟨0, 2, 3, 4, by simp [gates, twoGates], by decide +kernel⟩
    · rw [List.mem_singleton.1 h]; exact ⟨1, 2, 5, 6, by simp [gates, twoGates], by decide +kernel⟩
  product a b lo hi h := by
    simp only [gates, twoGates, List.mem_cons, reduceCtorEq, WGate.mul.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨_, List.mem_cons_self, by decide +kernel⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by decide +kernel⟩

theorem reads_combined : Reads combined.circuit.base oneGates where
  blocks := rfl
  reads := rfl
  row r h := ⟨0, 1, 3, by simp [gates, oneGates], by rw [List.mem_singleton.1 (show r ∈ [ReflectiveSkewRatchet.sum 0 1 3] from h)]; decide +kernel⟩
  sum a b s h := by
    simp only [gates, oneGates, List.mem_cons, reduceCtorEq, WGate.add.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, List.mem_singleton_self _, by decide +kernel⟩
  mul r h := ⟨2, 3, 5, 4, by simp [gates, oneGates], by rw [List.mem_singleton.1 (show r ∈ [ReflectiveSkewRatchet.prod 2 3 5 4] from h)]; decide +kernel⟩
  product a b lo hi h := by
    simp only [gates, oneGates, List.mem_cons, reduceCtorEq, WGate.mul.injEq, false_or, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, List.mem_singleton_self _, by decide +kernel⟩

/-- What the certificate of `Proofs.two_lots` says of the two circuits, without the list of passes that `ReflectiveSkewRatchet.offer` replays. -/
theorem lots_same : Same separate.circuit combined.circuit :=
  ratchets_same (inputs := lotsIn) (outputs := lotsOut) reads_separate reads_combined rfl rfl
    ⟨⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨7, rfl⟩, ⟨6, rfl⟩, ⟨5, rfl⟩, trivial⟩
    (Proofs.two_lots (modulus_eq ▸ ⟨2 ^ 64 - 1, rfl⟩))

#assert_std_axioms reads_separate reads_combined lots_same

end PanZk.ZkLean.WordRatchet
