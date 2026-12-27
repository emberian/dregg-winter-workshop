import PanZk.Zkvm.VoleQs

/-! # `PanZk.Zkvm.ShaOrder` — the XOR-AND builder emits its rows in order

`voleqs_sha256` takes `Ordered shaCircuit.inputs shaCircuit.rows`: every row's output is at
least the number of inputs, every row reads only wires below its output, and outputs increase
along the list. Evaluating the Bool checker `orderedFrom` on the 23,296 rows in the kernel did
not finish under a 24 GB cap. This file proves the order from the builder instead, once per
gadget:

* `Rows lo hi rs`: outputs in `[lo, hi)`, strictly increasing, each row reading only wires below
  its output. `Rows.append` composes two runs, `Rows.ordered` gives `Ordered`.
* `Grows act pre post`: run from any counter `n` with `pre n`, `act`'s rows satisfy
  `Rows n next` and `post next` holds of its result. `Grows.bind` composes it for a monotone
  precondition (the "below the counter" facts are monotone, so the context stays valid while
  the counter grows), and `Grows.emit` starts it: a row whose forms read only wires below the
  counter.
* One lemma per gadget, `andL` to `compressW`, each saying that if its input words read only
  wires below the counter, its rows are ordered and its result reads only wires below the new
  counter. `shaCircuit_ordered` applies `compressW`'s at the 768 input wires.

No kernel evaluation of the circuit is involved.
-/

namespace PanZk.Zkvm.ShaOrder

open PanZk.Zkvm.XorAnd PanZk.Zkvm.Sha256XorAnd PanZk.Zkvm.VoleQs

set_option autoImplicit false

/-! ## Forms below a counter -/

def LinBelow (n : Nat) (l : Lin) : Prop := ∀ i ∈ l.ws, i < n
def WordBelow (n : Nat) (x : Word) : Prop := ∀ (i : Nat) (h : i < 32), LinBelow n x[i]
def ListBelow (n : Nat) (l : List Word) : Prop := ∀ x ∈ l, WordBelow n x
def VecBelow {k : Nat} (n : Nat) (s : Vector Word k) : Prop := ∀ (i : Nat) (h : i < k), WordBelow n s[i]

/-- A predicate on the counter that stays true as the counter grows. -/
def Mono (p : Nat → Prop) : Prop := ∀ n m, n ≤ m → p n → p m

theorem LinBelow.mono {n m : Nat} {l : Lin} (h : n ≤ m) (hl : LinBelow n l) : LinBelow m l :=
  fun i hi => Nat.lt_of_lt_of_le (hl i hi) h
theorem WordBelow.mono {n m : Nat} {x : Word} (h : n ≤ m) (hx : WordBelow n x) : WordBelow m x :=
  fun i hi => (hx i hi).mono h
theorem ListBelow.mono {n m : Nat} {l : List Word} (h : n ≤ m) (hl : ListBelow n l) : ListBelow m l :=
  fun x hx => (hl x hx).mono h
theorem VecBelow.mono {k n m : Nat} {s : Vector Word k} (h : n ≤ m) (hs : VecBelow n s) : VecBelow m s :=
  fun i hi => (hs i hi).mono h

theorem Mono.and {p q : Nat → Prop} (hp : Mono p) (hq : Mono q) : Mono fun n => p n ∧ q n :=
  fun n m h hpq => ⟨hp n m h hpq.1, hq n m h hpq.2⟩
theorem Mono.lin (l : Lin) : Mono fun n => LinBelow n l := fun _ _ h hl => hl.mono h
theorem Mono.word (x : Word) : Mono fun n => WordBelow n x := fun _ _ h hx => hx.mono h
theorem Mono.list (l : List Word) : Mono fun n => ListBelow n l := fun _ _ h hl => hl.mono h
theorem Mono.vec {k : Nat} (s : Vector Word k) : Mono fun n => VecBelow n s := fun _ _ h hs => hs.mono h

theorem LinBelow.const (n : Nat) (b : Bool) : LinBelow n (Lin.const b) := fun i hi => by simp [Lin.const] at hi
theorem LinBelow.wire {n i : Nat} (h : i < n) : LinBelow n (Lin.wire i) := fun j hj => by
  simp [Lin.wire] at hj; omega
theorem LinBelow.add {n : Nat} {l m : Lin} (hl : LinBelow n l) (hm : LinBelow n m) : LinBelow n (l.add m) := by
  intro i hi
  simp only [Lin.add, List.mem_append] at hi
  rcases hi with h | h
  · exact hl i h
  · exact hm i h

theorem WordBelow.xor {n : Nat} {x y : Word} (hx : WordBelow n x) (hy : WordBelow n y) : WordBelow n (xorW x y) := by
  intro i hi; simp only [xorW, Vector.getElem_ofFn]; exact (hx i hi).add (hy i hi)
theorem WordBelow.rotr {n : Nat} {x : Word} (hx : WordBelow n x) (r : Nat) : WordBelow n (rotrW x r) := by
  intro i hi; simp only [rotrW, Vector.getElem_ofFn]; exact hx _ _
theorem WordBelow.shr {n : Nat} {x : Word} (hx : WordBelow n x) (r : Nat) : WordBelow n (shrW x r) := by
  intro i hi; simp only [shrW, Vector.getElem_ofFn]; split
  · exact hx _ _
  · exact LinBelow.const _ _
theorem WordBelow.const (n : Nat) (k : UInt32) : WordBelow n (constW k) := by
  intro i hi; simp only [constW, Vector.getElem_ofFn]; exact LinBelow.const _ _
theorem WordBelow.zero (n : Nat) : WordBelow n zeroW := WordBelow.const n 0
theorem WordBelow.input {n base : Nat} (h : base + 32 ≤ n) : WordBelow n (inputW base) := by
  intro i hi; simp only [inputW, Vector.getElem_ofFn]; exact LinBelow.wire (by omega)
theorem WordBelow.ofList {n : Nat} {l : List Lin} (hl : ∀ o ∈ l, LinBelow n o) : WordBelow n (ofList l) := by
  intro i hi
  rw [ofList_get _ _ hi]
  rcases Nat.lt_or_ge i l.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]; exact LinBelow.const _ _

theorem WordBelow.bigS0 {n : Nat} {x : Word} (hx : WordBelow n x) : WordBelow n (bigS0W x) :=
  ((hx.rotr _).xor (hx.rotr _)).xor (hx.rotr _)
theorem WordBelow.bigS1 {n : Nat} {x : Word} (hx : WordBelow n x) : WordBelow n (bigS1W x) :=
  ((hx.rotr _).xor (hx.rotr _)).xor (hx.rotr _)
theorem WordBelow.smallS0 {n : Nat} {x : Word} (hx : WordBelow n x) : WordBelow n (smallS0W x) :=
  ((hx.rotr _).xor (hx.rotr _)).xor (hx.shr _)
theorem WordBelow.smallS1 {n : Nat} {x : Word} (hx : WordBelow n x) : WordBelow n (smallS1W x) :=
  ((hx.rotr _).xor (hx.rotr _)).xor (hx.shr _)

theorem ListBelow.getD {n : Nat} {l : List Word} (hl : ListBelow n l) (j : Nat) : WordBelow n (l.getD j zeroW) := by
  rcases Nat.lt_or_ge j l.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]; exact WordBelow.zero n

/-! ## Ordered runs -/

/-- Outputs in `[lo, hi)`, strictly increasing, each row reading only wires below its output. -/
def Rows : Nat → Nat → List Row → Prop
  | lo, hi, [] => lo ≤ hi
  | lo, hi, r :: rs => lo ≤ r.out ∧ (∀ i ∈ reads r, i < r.out) ∧ Rows (r.out + 1) hi rs

theorem Rows.le : ∀ {lo hi : Nat} {rs : List Row}, Rows lo hi rs → lo ≤ hi
  | _, _, [], h => h
  | _, _, _ :: _, h => by have := Rows.le h.2.2; have := h.1; omega

theorem Rows.weaken : ∀ {lo lo' hi : Nat} {rs : List Row}, lo ≤ lo' → Rows lo' hi rs → Rows lo hi rs
  | _, _, _, [], hle, h => Nat.le_trans hle h
  | _, _, _, _ :: _, hle, h => ⟨Nat.le_trans hle h.1, h.2.1, h.2.2⟩

theorem Rows.append : ∀ {lo mid hi : Nat} {a b : List Row}, Rows lo mid a → Rows mid hi b → Rows lo hi (a ++ b)
  | _, _, _, [], _, ha, hb => Rows.weaken ha hb
  | _, _, _, _ :: _, _, ha, hb => ⟨ha.1, ha.2.1, Rows.append ha.2.2 hb⟩

theorem Rows.ordered (inputs : Nat) :
    ∀ {lo hi : Nat} {rs : List Row}, inputs ≤ lo → Rows lo hi rs → (∀ r ∈ rs, lo ≤ r.out) ∧ Ordered inputs rs
  | _, _, [], _, _ => ⟨fun _ h => by simp at h, trivial⟩
  | lo, _, r :: rs, hlo, h => by
    obtain ⟨hge, hord⟩ := Rows.ordered inputs (by have := h.1; omega) h.2.2
    refine ⟨fun r' hr' => ?_, by have := h.1; omega, h.2.1, fun r' hr' => by have := hge r' hr'; omega, hord⟩
    rcases List.mem_cons.mp hr' with e | hr'
    · exact e ▸ h.1
    · have := hge r' hr'; have := h.1; omega

/-! ## The program logic -/

/-- From a counter `n` with `pre n`, `act`'s rows are ordered in `[n, next)` and `post next`
holds of its result. -/
def Grows {α : Type} (act : B α) (pre : Nat → Prop) (post : Nat → α → Prop) : Prop :=
  ∀ n, pre n → Rows n (act.run n).next (act.run n).rows ∧ post (act.run n).next (act.run n).val

theorem Grows.pure {α : Type} {a : α} {pre : Nat → Prop} {post : Nat → α → Prop} (h : ∀ n, pre n → post n a) :
    Grows (pure a : B α) pre post := fun n hn => ⟨Nat.le_refl n, h n hn⟩

/-- Composition: the continuation may assume the precondition (still true, as the counter only
grows) and the first action's postcondition. -/
theorem Grows.bind {α β : Type} {m : B α} {f : α → B β} {pre : Nat → Prop} {P : Nat → α → Prop}
    {Q : Nat → β → Prop} (hpre : Mono pre) (hm : Grows m pre P)
    (hf : ∀ a, Grows (f a) (fun n => pre n ∧ P n a) Q) : Grows (m >>= f) pre Q := by
  intro n hn
  rw [bind_run]
  obtain ⟨r1, p1⟩ := hm n hn
  obtain ⟨r2, q2⟩ := hf _ _ ⟨hpre _ _ (Rows.le r1) hn, p1⟩
  exact ⟨Rows.append r1 r2, q2⟩

theorem Grows.mono {α : Type} {m : B α} {pre pre' : Nat → Prop} {post post' : Nat → α → Prop}
    (hm : Grows m pre post) (hpre : ∀ n, pre' n → pre n) (hpost : ∀ n a, post n a → post' n a) :
    Grows m pre' post' := fun n hn => let h := hm n (hpre n hn); ⟨h.1, hpost _ _ h.2⟩

/-- A row whose three forms read only wires below the counter. -/
theorem Grows.emit {a b c : Lin} {pre : Nat → Prop} (ha : ∀ n, pre n → LinBelow n a)
    (hb : ∀ n, pre n → LinBelow n b) (hc : ∀ n, pre n → LinBelow n c) :
    Grows (emit a b c) pre fun n o => LinBelow n o := by
  intro n hn
  refine ⟨⟨Nat.le_refl n, fun i hi => ?_, Nat.le_refl _⟩, LinBelow.wire (Nat.lt_succ_self n)⟩
  simp only [reads, List.mem_append] at hi
  rcases hi with (h | h) | h
  · exact ha n hn i h
  · exact hb n hn i h
  · exact hc n hn i h

/-! ## The gadgets -/

theorem andL_grows (x y : Word) {pre : Nat → Prop} (hpre : Mono pre) (hx : ∀ n, pre n → WordBelow n x)
    (hy : ∀ n, pre n → WordBelow n y) :
    ∀ is : List (Fin 32), Grows (andL x y is) pre fun n l => ∀ o ∈ l, LinBelow n o
  | [] => Grows.pure fun _ _ o ho => by simp at ho
  | i :: is => by
    refine Grows.bind hpre (Grows.emit (fun n h => hx n h i i.2) (fun n h => hy n h i i.2)
      (fun n _ => LinBelow.const n false)) fun o => ?_
    refine Grows.bind (hpre.and (Mono.lin o))
      (andL_grows x y (hpre.and (Mono.lin o)) (fun n h => hx n h.1) (fun n h => hy n h.1) is) fun os => ?_
    refine Grows.pure fun n h o' ho' => ?_
    rcases List.mem_cons.mp ho' with e | ho'
    · exact e ▸ h.1.2
    · exact h.2 o' ho'

theorem andW_grows (x y : Word) {pre : Nat → Prop} (hpre : Mono pre) (hx : ∀ n, pre n → WordBelow n x)
    (hy : ∀ n, pre n → WordBelow n y) : Grows (andW x y) pre fun n z => WordBelow n z :=
  Grows.bind hpre (andL_grows x y hpre hx hy _) fun _ => Grows.pure fun _ h => WordBelow.ofList h.2

theorem addL_grows (x y : Word) {pre : Nat → Prop} (hpre : Mono pre) (hx : ∀ n, pre n → WordBelow n x)
    (hy : ∀ n, pre n → WordBelow n y) (i : Nat) (zi : Lin) (hzi : ∀ n, pre n → LinBelow n zi) :
    Grows (addL x y i zi) pre fun n l => ∀ o ∈ l, LinBelow n o := by
  unfold addL
  split
  · rename_i h
    have hi : i < 32 := by omega
    refine Grows.bind hpre (Grows.emit (fun n hn => ((hy n hn i hi).add (hzi n hn)))
      (fun n hn => ((hx n hn i hi).add (hzi n hn)))
      (fun n hn => (hx n hn (i + 1) h).add ((hy n hn (i + 1) h).add ((hx n hn i hi).add ((hy n hn i hi).add (hzi n hn))))))
      fun z => ?_
    refine Grows.bind (hpre.and (Mono.lin z))
      (addL_grows x y (hpre.and (Mono.lin z)) (fun n h => hx n h.1) (fun n h => hy n h.1) (i + 1) z (fun _ h => h.2))
      fun rest => ?_
    refine Grows.pure fun n hn o ho => ?_
    rcases List.mem_cons.mp ho with e | ho
    · exact e ▸ hzi n hn.1.1
    · exact hn.2 o ho
  · exact Grows.pure fun n hn o ho => by simp at ho; exact ho ▸ hzi n hn
termination_by 32 - i

theorem addW_grows (x y : Word) {pre : Nat → Prop} (hpre : Mono pre) (hx : ∀ n, pre n → WordBelow n x)
    (hy : ∀ n, pre n → WordBelow n y) : Grows (addW x y) pre fun n z => WordBelow n z := by
  refine Grows.bind hpre (Grows.emit (fun n _ => LinBelow.const n false) (fun n _ => LinBelow.const n false)
    (fun n hn => (hx n hn 0 (by decide)).add (hy n hn 0 (by decide)))) fun z0 => ?_
  refine Grows.bind (hpre.and (Mono.lin z0))
    (addL_grows x y (hpre.and (Mono.lin z0)) (fun n h => hx n h.1) (fun n h => hy n h.1) 0 z0 (fun _ h => h.2))
    fun _ => Grows.pure fun _ h => WordBelow.ofList h.2

theorem chW_grows (e f g : Word) {pre : Nat → Prop} (hpre : Mono pre) (he : ∀ n, pre n → WordBelow n e)
    (hf : ∀ n, pre n → WordBelow n f) (hg : ∀ n, pre n → WordBelow n g) : Grows (chW e f g) pre fun n z => WordBelow n z :=
  Grows.bind hpre (andW_grows e (xorW f g) hpre he fun n h => (hf n h).xor (hg n h)) fun _ =>
    Grows.pure fun n h => (hg n h.1).xor h.2

theorem majW_grows (a b c : Word) {pre : Nat → Prop} (hpre : Mono pre) (ha : ∀ n, pre n → WordBelow n a)
    (hb : ∀ n, pre n → WordBelow n b) (hc : ∀ n, pre n → WordBelow n c) : Grows (majW a b c) pre fun n z => WordBelow n z :=
  Grows.bind hpre (andW_grows (xorW a b) (xorW b c) hpre (fun n h => (ha n h).xor (hb n h))
    fun n h => (hb n h).xor (hc n h)) fun _ => Grows.pure fun n h => (hb n h.1).xor h.2

/-- The initial schedule uses the very same wires as the block vector. -/
theorem VecBelow.toList {n k : Nat} {v : Vector Word k} (h : VecBelow n v) :
    ListBelow n v.toList := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [Vector.getElem_toList]
  exact h i (by simpa using hi)

theorem schedW_grows (m : Vector Word 16) {pre : Nat → Prop} (hpre : Mono pre) (hm : ∀ n, pre n → VecBelow n m) :
    ∀ k, Grows (schedW m k) pre fun n l => ListBelow n l
  | 0 => Grows.pure fun n hn => (hm n hn).toList
  | k + 1 => by
    refine Grows.bind hpre (schedW_grows m hpre hm k) fun ws => ?_
    refine Grows.bind (hpre.and (Mono.list ws)) (addW_grows _ _ (hpre.and (Mono.list ws))
      (fun n h => (h.2.getD _).smallS1) (fun n h => h.2.getD _)) fun s1 => ?_
    have p2 := (hpre.and (Mono.list ws)).and (Mono.word s1)
    refine Grows.bind p2 (addW_grows _ _ p2 (fun n h => h.2) (fun n h => (h.1.2.getD _).smallS0)) fun s2 => ?_
    have p3 := p2.and (Mono.word s2)
    refine Grows.bind p3 (addW_grows _ _ p3 (fun n h => h.2) (fun n h => h.1.1.2.getD _)) fun s3 => ?_
    refine Grows.pure fun n h x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact h.1.1.1.2 x hx
    · simp at hx; exact hx ▸ h.2

theorem roundW_grows (s : Vector Word 8) (k : UInt32) (wt : Word) {pre : Nat → Prop} (hpre : Mono pre)
    (hs : ∀ n, pre n → VecBelow n s) (hw : ∀ n, pre n → WordBelow n wt) :
    Grows (roundW s k wt) pre fun n s' => VecBelow n s' := by
  have S : ∀ (q : Nat → Prop), (∀ n, q n → pre n) → ∀ (i : Nat) (h : i < 8), ∀ n, q n → WordBelow n s[i] :=
    fun q hq i h n hn => hs n (hq n hn) i h
  unfold roundW
  refine Grows.bind hpre (addW_grows _ _ hpre (S _ (fun _ h => h) 7 (by decide)) fun n h =>
    (S _ (fun _ h => h) 4 (by decide) n h).bigS1) fun t1a => ?_
  have p1 := hpre.and (Mono.word t1a)
  refine Grows.bind p1 (chW_grows _ _ _ p1 (S _ (fun _ h => h.1) 4 (by decide)) (S _ (fun _ h => h.1) 5 (by decide))
    (S _ (fun _ h => h.1) 6 (by decide))) fun ch => ?_
  have p2 := p1.and (Mono.word ch)
  refine Grows.bind p2 (addW_grows _ _ p2 (fun n h => h.1.2) (fun n h => h.2)) fun t1b => ?_
  have p3 := p2.and (Mono.word t1b)
  refine Grows.bind p3 (addW_grows _ _ p3 (fun n h => h.2) (fun n _ => WordBelow.const n k)) fun t1c => ?_
  have p4 := p3.and (Mono.word t1c)
  refine Grows.bind p4 (addW_grows _ _ p4 (fun n h => h.2) (fun n h => hw n h.1.1.1.1)) fun t1 => ?_
  have p5 := p4.and (Mono.word t1)
  refine Grows.bind p5 (majW_grows _ _ _ p5 (S _ (fun _ h => h.1.1.1.1.1) 0 (by decide))
    (S _ (fun _ h => h.1.1.1.1.1) 1 (by decide)) (S _ (fun _ h => h.1.1.1.1.1) 2 (by decide))) fun maj => ?_
  have p6 := p5.and (Mono.word maj)
  refine Grows.bind p6 (addW_grows _ _ p6 (fun n h => (hs n h.1.1.1.1.1.1 0 (by decide)).bigS0)
    (fun n h => h.2)) fun t2 => ?_
  have p7 := p6.and (Mono.word t2)
  refine Grows.bind p7 (addW_grows _ _ p7 (fun n h => h.1.1.2) (fun n h => h.2)) fun a => ?_
  have p8 := p7.and (Mono.word a)
  refine Grows.bind p8 (addW_grows _ _ p8 (S _ (fun _ h => h.1.1.1.1.1.1.1.1) 3 (by decide))
    (fun n h => h.1.1.1.2)) fun e => ?_
  refine Grows.pure fun n h i hi => ?_
  have hs' := hs n h.1.1.1.1.1.1.1.1.1
  match i, hi with
  | 0, _ => exact h.1.2
  | 1, _ => exact hs' 0 (by decide)
  | 2, _ => exact hs' 1 (by decide)
  | 3, _ => exact hs' 2 (by decide)
  | 4, _ => exact h.2
  | 5, _ => exact hs' 4 (by decide)
  | 6, _ => exact hs' 5 (by decide)
  | 7, _ => exact hs' 6 (by decide)

theorem roundsW_grows (hin : Vector Word 8) (ws : List Word) {pre : Nat → Prop} (hpre : Mono pre)
    (hh : ∀ n, pre n → VecBelow n hin) (hw : ∀ n, pre n → ListBelow n ws) :
    ∀ t, Grows (roundsW hin ws t) pre fun n s => VecBelow n s
  | 0 => Grows.pure hh
  | t + 1 => Grows.bind hpre (roundsW_grows hin ws hpre hh hw t) fun s =>
      roundW_grows s _ _ (hpre.and (Mono.vec s)) (fun n (h : pre n ∧ VecBelow n s) => h.2)
        (fun n (h : pre n ∧ VecBelow n s) => (hw n h.1).getD _)

theorem feedW_grows (hin v : Vector Word 8) {pre : Nat → Prop} (hpre : Mono pre) (hh : ∀ n, pre n → VecBelow n hin)
    (hv : ∀ n, pre n → VecBelow n v) (i : Nat) : Grows (feedW hin v i) pre fun n l => ListBelow n l := by
  unfold feedW
  split
  · rename_i h
    refine Grows.bind hpre (addW_grows _ _ hpre (fun n hn => hh n hn i h) (fun n hn => hv n hn i h)) fun o => ?_
    have p := hpre.and (Mono.word o)
    refine Grows.bind p (feedW_grows hin v p (fun n hn => hh n hn.1) (fun n hn => hv n hn.1) (i + 1)) fun os => ?_
    refine Grows.pure fun n hn x hx => ?_
    rcases List.mem_cons.mp hx with e | hx
    · exact e ▸ hn.1.2
    · exact hn.2 x hx
  · exact Grows.pure fun _ _ x hx => by simp at hx
termination_by 8 - i

theorem compressW_grows (hin : Vector Word 8) (m : Vector Word 16) {pre : Nat → Prop} (hpre : Mono pre)
    (hh : ∀ n, pre n → VecBelow n hin) (hm : ∀ n, pre n → VecBelow n m) :
    Grows (compressW hin m) pre fun n l => ListBelow n l := by
  unfold compressW
  refine Grows.bind hpre (schedW_grows m hpre hm 48) fun ws => ?_
  have p := hpre.and (Mono.list ws)
  refine Grows.bind p (roundsW_grows hin ws p (fun n h => hh n h.1) (fun n h => h.2) 64) fun v => ?_
  exact feedW_grows hin v (p.and (Mono.vec v)) (fun n h => hh n h.1.1) (fun n h => h.2) 0

/-! ## The circuit -/

/-- The 768 input wires are followed by the builder's allocations. Its feed-forward
output uses only wires below the resulting counter. -/
theorem shaRun_bounds : Rows 768 shaRun.next shaRun.rows ∧ ListBelow shaRun.next shaRun.val := by
  have hpre : Mono fun n => 768 ≤ n := fun _ _ h hn => Nat.le_trans hn h
  have hh : ∀ n, 768 ≤ n → VecBelow n hinW := fun n hn i hi => by
    simp only [hinW, Vector.getElem_ofFn]; exact WordBelow.input (by omega)
  have hm : ∀ n, 768 ≤ n → VecBelow n blockW := fun n hn i hi => by
    simp only [blockW, Vector.getElem_ofFn]; exact WordBelow.input (by omega)
  exact compressW_grows hinW blockW hpre hh hm 768 (Nat.le_refl _)

theorem shaRun_output_below (j : Nat) : WordBelow shaRun.next (shaRun.val.getD j zeroW) :=
  shaRun_bounds.2.getD j

/-- **The row order of `shaCircuit`**, from the builder, with no evaluation of its rows. -/
theorem shaCircuit_ordered : Ordered shaCircuit.inputs shaCircuit.rows := by
  have hrows := shaRun_bounds.1
  exact (Rows.ordered 768 (Nat.le_refl _) hrows).2

end PanZk.Zkvm.ShaOrder
