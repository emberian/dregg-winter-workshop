-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabStmt

/-!
# The circuit of a program is the program

`Program.compileSlab_iff_meaning`: for every program, layout and number of rounds that `Program.compileSlab` accepts, the
circuit has a witness on the public words `args ++ pre ++ post` exactly when the program, run on the memory with the
arguments `args` and the state `pre`, accepts and leaves the memory with the same arguments and the state `post`. The
right side is the meaning that `Program.compile_sound` proves the sBPF file to have, so one source has both.

`Program.compileSlab_run`: the witness is the one that the order of definitions computes from `args ++ pre`.
`Program.compileSlab_check`: the compiled Lean check decides the same on the circuit's bytes.
`Program.settles_what_runs` and `Program.runs_what_settles` put the two targets side by side.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.WRegion Dsig.Compiler.WRegion.Slab
open SolanaLift.Asm (Flat)
open ToSlab (noCalls)

set_option autoImplicit false

/-- `G` with the region that the layout, the arguments and the state say. -/
def Layout.guest (L : Layout) (G : GuestMem) (args state : List (BitVec 64)) : GuestMem := upI G (ToSlab.memOf (L.words args state))

theorem Layout.words_length : ∀ (L : Layout) (as ss : List (BitVec 64)), (L.words as ss).length = L.length
  | [], _, _ => rfl
  | .fix _ :: l, as, ss => congrArg (· + 1) (words_length l as ss)
  | .arg :: l, as, ss => congrArg (· + 1) (words_length l as.tail ss)
  | .state :: l, as, ss => congrArg (· + 1) (words_length l as ss.tail)

/-- The state can be read off the words. -/
theorem Layout.words_state : ∀ (L : Layout) {as ss ss' : List (BitVec 64)}, ss.length = L.states → ss'.length = L.states →
    L.words as ss = L.words as ss' → ss = ss'
  | [], _, ss, ss', h, h', _ => by rw [List.eq_nil_of_length_eq_zero h, List.eq_nil_of_length_eq_zero h']
  | .fix _ :: l, _, _, _, h, h', e => words_state l h h' (List.cons.inj e).2
  | .arg :: l, _, _, _, h, h', e => words_state l h h' (List.cons.inj e).2
  | .state :: l, _, [], _, h, _, _ => nomatch h
  | .state :: l, _, _ :: _, [], _, h', _ => nomatch h'
  | .state :: l, _, x :: ss, y :: ss', h, h', e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    have e1 : x = y := e1
    rw [e1, words_state l (Nat.succ.inj h) (Nat.succ.inj h') e2]

namespace ToSlab

theorem memOf_inj {l l' : List (BitVec 64)} (hl : l.length = l'.length) (h : memOf l = memOf l') : l = l' := by
  unfold memOf at h
  rw [hl] at h
  have := bytesOf_inj h
  apply List.ext_getElem hl
  intro i h1 h2
  have := this i h2
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  exact this

theorem upI_inj {G : GuestMem} {b b' : ByteArray} (h : upI G b = upI G b') : b = b' := by
  have := congrArg (fun g : GuestMem => g.input.data) h
  simpa only [dII] using this

/-! ## The region before -/

abbrev wordsAt (i n : Nat) (w : Wit) : List (BitVec 64) := (List.range' i n).map w

theorem wordsAt_succ (i n : Nat) (w : Wit) : wordsAt i (n + 1) w = w i :: wordsAt (i + 1) n w := by simp [wordsAt, List.range'_succ]

theorem cellsOf_eval (w : Wit) : ∀ (L : Layout) (i j : Nat), ((cellsOf L i j).map fun c => c.eval w) = L.words (wordsAt i L.args w) (wordsAt j L.states w)
  | [], _, _ => rfl
  | .fix c :: l, i, j => by
    rw [cellsOf, List.map_cons, cellsOf_eval w l i j]; rfl
  | .arg :: l, i, j => by
    rw [cellsOf, List.map_cons, cellsOf_eval w l (i + 1) j, eval_word, Layout.args, wordsAt_succ]; rfl
  | .state :: l, i, j => by
    rw [cellsOf, List.map_cons, cellsOf_eval w l i (j + 1), eval_word, Layout.states, wordsAt_succ]; rfl

theorem cellsOf_length : ∀ (L : Layout) (i j : Nat), (cellsOf L i j).length = L.length
  | [], _, _ => rfl
  | .fix _ :: l, i, j => congrArg (· + 1) (cellsOf_length l i j)
  | .arg :: l, i, j => congrArg (· + 1) (cellsOf_length l (i + 1) j)
  | .state :: l, i, j => congrArg (· + 1) (cellsOf_length l i (j + 1))

theorem cellsOf_bounded {n : Nat} : ∀ (L : Layout) (i j : Nat), i + L.args ≤ n → j + L.states ≤ n → AllB n (cellsOf L i j)
  | [], _, _, _, _ => fun _ h => nomatch h
  | .fix _ :: l, i, j, h1, h2 => List.forall_mem_cons.mpr ⟨bounded_const _ _, cellsOf_bounded l i j h1 h2⟩
  | .arg :: l, i, j, h1, h2 => by
    simp only [Layout.args] at h1
    exact List.forall_mem_cons.mpr ⟨bounded_word (by omega), cellsOf_bounded l (i + 1) j (by omega) h2⟩
  | .state :: l, i, j, h1, h2 => by
    simp only [Layout.states] at h2
    exact List.forall_mem_cons.mpr ⟨bounded_word (by omega), cellsOf_bounded l i (j + 1) h1 (by omega)⟩

/-! ## The region after -/

variable {s : St}

theorem sameF_ext (hi : s.Inv []) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Ext [] s (sameF x y s) (fun w => x.eval w = y.eval w) (fun w => x.eval w = y.eval w) := by
  unfold sameF
  split
  · rename_i h
    exact Ext.refl hi fun w _ => by rw [h]
  · exact (require_ext hi (r := SlabAndRow.eqLin x y) ⟨bounded_zero _, bounded_zero _, bounded_xor hx hy⟩).weaken
      (fun w _ h => (eqLin_sat_iff w x y).mpr h) fun w _ h => (eqLin_sat_iff w x y).mp h

theorem wordsAt_congr {i n k : Nat} (h : i + n ≤ k) {w w' : Wit} (a : Slab.Agree k w w') : wordsAt i n w' = wordsAt i n w :=
  List.map_congr_left fun j hj => a j (by have := List.mem_range'_1.mp hj; omega)

/-- A place that nothing wrote holds what it held, so asking for that asks nothing. -/
theorem same_at {B : List SlabLin} {O : Over} {k : Nat} {x : SlabLin} (h : B.getD k SlabLin.zero = x) (s : St) :
    O.same k x s = sameF (O.at B k) x s := by
  unfold Over.at Over.same
  cases O.find k with
  | some v => rfl
  | none => rw [h]; exact (ite_eq_left rfl).symm

theorem commit_at {B : List SlabLin} {O : Over} {k j : Nat} (h : B.getD k SlabLin.zero = SlabLin.word j) (s : St) :
    O.word k j s = commit (O.at B k) s := by
  unfold Over.at Over.word
  cases O.find k with
  | some v => rfl
  | none => rw [h]; exact (show commit (SlabLin.word j) s = (j, s) by simp [commit, Dsig.Compiler.SlabCall.bareWord?, SlabLin.word]).symm

/-- The forms of the places from `k` on. -/
abbrev formsAt (B : List SlabLin) (O : Over) (k n : Nat) : List SlabLin := (List.range' k n).map (O.at B)

theorem formsAt_succ (B : List SlabLin) (O : Over) (k n : Nat) : formsAt B O k (n + 1) = O.at B k :: formsAt B O (k + 1) n := by
  simp [formsAt, List.range'_succ]

theorem closeF_ext {B : List SlabLin} {O : Over} : ∀ (L : Layout) (k i j : Nat) {s : St}, s.Inv [] → OverB B s.next O → i + L.args ≤ s.next →
    (∀ m, m < L.length → B.getD (k + m) SlabLin.zero = (cellsOf L i j).getD m SlabLin.zero) →
    Ext [] s (closeF O L k i j s).2 (fun w => ∃ ss, ((formsAt B O k L.length).map fun c => c.eval w) = L.words (wordsAt i L.args w) ss)
        (fun w => ((formsAt B O k L.length).map fun c => c.eval w) = L.words (wordsAt i L.args w) ((closeF O L k i j s).1.map w)) ∧
      (closeF O L k i j s).1.length = L.states ∧ ∀ x ∈ (closeF O L k i j s).1, x < (closeF O L k i j s).2.next
  | [], _, _, _, s, hi, _, _, _ => ⟨Ext.refl hi fun _ _ => rfl, rfl, fun _ h => (nomatch h)⟩
  | c :: l, k, i, j, s, hi, hb, hn, hB => by
    have h0 := hB 0 (Nat.succ_pos _)
    have next : ∀ (i' j' : Nat), (∀ m, (cellsOf (c :: l) i j).getD (m + 1) SlabLin.zero = (cellsOf l i' j').getD m SlabLin.zero) →
        ∀ m, m < l.length → B.getD (k + 1 + m) SlabLin.zero = (cellsOf l i' j').getD m SlabLin.zero := fun i' j' e m h => by
      rw [← e m, ← hB (m + 1) (Nat.succ_lt_succ h)]; congr 1; omega
    have vb : AllB s.next (formsAt B O (k + 1) l.length) := fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hb y
    rw [List.length_cons, formsAt_succ]
    cases c with
    | fix c =>
      unfold closeF
      rw [same_at (B := B) (k := k) (x := SlabLin.const c.toBitVec) h0]
      have h1 := sameF_ext hi (hb k) (bounded_const _ c.toBitVec)
      obtain ⟨h2, h3, h4⟩ := closeF_ext l (k + 1) i j h1.inv (hb.mono h1.le) (Nat.le_trans hn h1.le) (next i j fun _ => rfl)
      refine ⟨h1.seq h2 (fun w _ p => ?_) (fun w w1 a p _ _ => ?_) fun w _ q q2 => ?_, h3, h4⟩
      · obtain ⟨ss, e⟩ := p; exact (List.cons.inj e).1
      · obtain ⟨ss, e⟩ := p
        exact ⟨ss, by rw [AllB.eval vb a, wordsAt_congr (n := Layout.args l) hn a]; exact (List.cons.inj e).2⟩
      · rw [List.map_cons, q, q2]; rfl
    | arg =>
      unfold closeF
      rw [same_at (B := B) (k := k) (x := SlabLin.word i) h0]
      simp only [Layout.args] at hn
      have h1 := sameF_ext hi (hb k) (bounded_word (i := i) (by omega))
      obtain ⟨h2, h3, h4⟩ := closeF_ext l (k + 1) (i + 1) j h1.inv (hb.mono h1.le) (Nat.le_trans (by omega) h1.le) (next (i + 1) j fun _ => rfl)
      refine ⟨h1.seq h2 (fun w _ p => ?_) (fun w w1 a p _ _ => ?_) fun w _ q q2 => ?_, h3, h4⟩
      · obtain ⟨ss, e⟩ := p
        rw [Layout.args, wordsAt_succ] at e
        rw [eval_word]; exact (List.cons.inj e).1
      · obtain ⟨ss, e⟩ := p
        rw [Layout.args, wordsAt_succ] at e
        exact ⟨ss, by rw [AllB.eval vb a, wordsAt_congr (k := s.next) (by omega) a]; exact (List.cons.inj e).2⟩
      · rw [List.map_cons, q, q2, eval_word, Layout.args, wordsAt_succ]; rfl
    | state =>
      unfold closeF
      rw [commit_at (B := B) (k := k) (j := j) h0]
      obtain ⟨h1, h0⟩ := commit_ext noTables hi (hb k)
      obtain ⟨h2, h3, h4⟩ := closeF_ext l (k + 1) i (j + 1) h1.inv (hb.mono h1.le) (Nat.le_trans hn h1.le) (next i (j + 1) fun _ => rfl)
      refine ⟨h1.seq h2 (fun _ _ _ => trivial) (fun w w1 a p _ _ => ?_) fun w _ q q2 => ?_, congrArg (· + 1) h3,
        List.forall_mem_cons.mpr ⟨Nat.lt_of_lt_of_le h0 h2.le, h4⟩⟩
      · obtain ⟨ss, e⟩ := p
        exact ⟨ss.tail, by rw [AllB.eval vb a, wordsAt_congr (n := Layout.args l) (k := s.next) hn a]; exact (List.cons.inj e).2⟩
      · rw [List.map_cons, q2, ← q]; rfl

/-! ## The whole circuit -/

theorem start_inv (n : Nat) : ({ next := n } : St).Inv [] where
  rows := fun _ h => nomatch h
  muls := fun _ h => nomatch h
  reads := fun _ h => nomatch h
  carries := fun _ _ _ _ h => by simp at h
  ands := fun _ _ _ h => by simp at h
  divs := fun _ _ _ h => by simp at h
  words := fun _ _ h => by simp at h

theorem range_wordsAt (a b : Nat) (w : Wit) : (List.range (a + b)).map w = wordsAt 0 a w ++ wordsAt a b w := by
  rw [wordsAt, wordsAt, ← List.map_append, List.range_eq_range']
  congr 1
  rw [show List.range' a b = List.range' (0 + 1 * a) b by simp, List.range'_append]

theorem meaning_ok {p : Program} {N : Nat} {M M' : GuestMem} : p.meaning noCalls N M = .ok M' ↔ p.body.eval noCalls N start M = .done (.ok M') := by
  unfold Program.meaning S.meaning
  cases p.body.eval noCalls N start M with
  | next e m => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | done r => exact ⟨fun h => congrArg End.done h, fun h => by cases h; rfl⟩

theorem no_tables (s : St) (pub : List Nat) : (s.circuit [] pub).shoutTables = [] := by
  unfold St.circuit
  dsimp only
  split <;> rfl

/-- What the circuit says of a witness, of a run and of its own shape. -/
structure Compiles (N : Nat) (L : Layout) (p : Program) (c : SlabCircuit) : Prop where
  /-- A witness is a run on its first words, and its public words are the run's. -/
  sound : ∀ {G : GuestMem}, Flat G → G.input.data.size = 8 * L.length → ∀ {v : List (BitVec 64)} {w : Wit}, c.Sat v w →
    ∃ post, post.length = L.states ∧ v = wordsAt 0 L.args w ++ wordsAt L.args L.states w ++ post ∧
      p.meaning noCalls N (L.guest G (wordsAt 0 L.args w) (wordsAt L.args L.states w)) = .ok (L.guest G (wordsAt 0 L.args w) post)
  complete : ∀ {G : GuestMem}, Flat G → G.input.data.size = 8 * L.length → ∀ {as pre post : List (BitVec 64)}, as.length = L.args →
    pre.length = L.states → post.length = L.states → p.meaning noCalls N (L.guest G as pre) = .ok (L.guest G as post) →
      ∃ w, wordsAt 0 L.args w = as ∧ wordsAt L.args L.states w = pre ∧ c.Sat (as ++ pre ++ post) w
  /-- The program writes nothing but the region. -/
  region : ∀ {G : GuestMem}, Flat G → G.input.data.size = 8 * L.length → ∀ {as pre : List (BitVec 64)} {M : GuestMem}, as.length = L.args →
    pre.length = L.states → p.meaning noCalls N (L.guest G as pre) = .ok M → M = upI G M.input.data
  wf : c.WF
  words : L.args + L.states ≤ c.numWords
  noTables : c.shoutTables = []
  noBlocks : c.blocks = []

/-- What the compiler knows at the start. -/
def startSym (p : Program) (L : Layout) : Sym (cellsOf L 0 L.args) := ⟨(List.range p.vars).map fun x => some (SlabLin.const (start x).toBitVec), []⟩

theorem startSym_env {p : Program} {L : Layout} {x : Var} {v : SlabLin} (h : (startSym p L).env.getD x none = some v) : v = SlabLin.const (start x).toBitVec := by
  rw [startSym, List.getD_eq_getElem?_getD, List.getElem?_map] at h
  cases hx : (List.range p.vars)[x]? with
  | none => rw [hx] at h; cases h
  | some y =>
    rw [hx] at h
    have := (List.getElem?_eq_some_iff.mp hx).2
    rw [List.getElem_range] at this
    rw [this]
    exact (Option.some.inj h).symm

theorem startSym_bounded (p : Program) (L : Layout) : (startSym p L).Bounded (L.args + L.states) :=
  ⟨fun x v h => by rw [startSym_env h]; exact bounded_const _ _, fun i => (cellsOf_bounded L 0 L.args (by omega) (by omega)).getD i⟩

theorem startSym_sees {p : Program} {L : Layout} {G : GuestMem} (hG : G.input.data.size = 8 * L.length) (w : Wit) :
    Sees G (startSym p L) w start (L.guest G (wordsAt 0 L.args w) (wordsAt L.args L.states w)) := by
  refine ⟨fun x v h => by rw [startSym_env h, eval_const], ?_, ?_⟩
  · rw [Sym.list, startSym, list_nil, cellsOf_length]; exact hG
  · rw [Sym.list, startSym, list_nil, cellsOf_eval]; rfl

section
variable {N : Nat} {L : Layout} {p : Program} {o : Out (cellsOf L 0 L.args)} {σ1 : Sym (cellsOf L 0 L.args)} {t : SlabLin} {G : GuestMem}

theorem low_words {w w' : Wit} (a : Slab.Agree (L.args + L.states) w w') : wordsAt 0 L.args w' = wordsAt 0 L.args w ∧ wordsAt L.args L.states w' = wordsAt L.args L.states w :=
  ⟨wordsAt_congr (by omega) a, wordsAt_congr (by omega) a⟩

/-- A witness of the program's rows in which it accepts is a run. -/
theorem run_sound (ho : stepOf _ N p.body 0 (SlabLin.const ones) (startSym p L) { next := L.args + L.states } = .ok o) (e0 : o.1 = some (σ1, t))
    (F : Flat G) (hG : G.input.data.size = 8 * L.length) {w : Wit} (hw : o.2.Sat [] w) (tt : Slab.top (t.eval w) = true) :
    ∃ M, p.meaning noCalls N (L.guest G (wordsAt 0 L.args w) (wordsAt L.args L.states w)) = .ok M ∧ MemIs G σ1.list w M := by
  have k := ((stepOf_execs F N p.body 0 ho (start_inv _) (bounded_const _ _) (startSym_bounded p L)).2 start
    (L.guest G (wordsAt 0 L.args w) (wordsAt L.args L.states w)) _ (Sees.stable (startSym_bounded p L) _ _) fun _ k => k).sound w hw (eval_const _ _) (startSym_sees hG w)
  rw [e0, Post, ite_eq_left tt] at k
  obtain ⟨M, k1, k2⟩ := k
  exact ⟨M, meaning_ok.mpr k1, k2⟩

/-- A run has a witness of the program's rows, in which it accepts. -/
theorem run_complete (ho : stepOf _ N p.body 0 (SlabLin.const ones) (startSym p L) { next := L.args + L.states } = .ok o) (e0 : o.1 = some (σ1, t))
    (F : Flat G) (hG : G.input.data.size = 8 * L.length) {as pre : List (BitVec 64)} {M : GuestMem} (ha : as.length = L.args) (hp : pre.length = L.states)
    (hm : p.meaning noCalls N (L.guest G as pre) = .ok M) :
    ∃ w, wordsAt 0 L.args w = as ∧ wordsAt L.args L.states w = pre ∧ o.2.Sat [] w ∧ Slab.top (t.eval w) = true ∧ MemIs G σ1.list w M := by
  let w0 : Wit := fun i => (as ++ pre).getD i 0#64
  have e : (List.range (L.args + L.states)).map w0 = as ++ pre := by
    apply List.ext_getElem (by simp [ha, hp])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, w0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl
  rw [range_wordsAt] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [ha])
  have hv := meaning_ok.mp hm
  have st : Stable (L.args + L.states) fun w => wordsAt 0 L.args w = as ∧ wordsAt L.args L.states w = pre := fun w w' a k =>
    ⟨(low_words a).1.trans k.1, (low_words a).2.trans k.2⟩
  have r := (stepOf_execs F N p.body 0 ho (start_inv _) (bounded_const _ _) (startSym_bounded p L)).2 start (L.guest G as pre)
    (fun w => wordsAt 0 L.args w = as ∧ wordsAt L.args L.states w = pre) st fun w k => by
      have := startSym_sees (p := p) hG w; rw [k.1, k.2] at this; exact this
  obtain ⟨w1, a1, k1⟩ := r.complete w0 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
    ⟨.inr (eval_const _ _), fun _ => ⟨⟨e1, e2⟩, .inr ⟨M, hv⟩⟩⟩
  have k := st _ _ a1 ⟨e1, e2⟩
  have q := r.sound w1 k1 (eval_const _ _) k
  rw [e0, Post, hv] at q
  refine ⟨w1, k.1, k.2, k1, ?_⟩
  by_cases d : Slab.top (t.eval w1) = true
  · rw [ite_eq_left d] at q
    obtain ⟨M1, q1, q2⟩ := q
    cases q1
    exact ⟨d, q2⟩
  · rw [ite_eq_right d] at q
    obtain ⟨_, _, q1, _⟩ := q
    cases q1

/-- The row that asks for acceptance. -/
theorem accept_ext {s : St} (hi : s.Inv []) (bt : t.Bounded s.next) :
    Ext [] s (disjoint (shiftF (.srl 63) t.not s).1 (SlabLin.const ones) (shiftF (.srl 63) t.not s).2) (fun w => Slab.top (t.eval w) = true)
      (fun w => Slab.top (t.eval w) = true) := by
  obtain ⟨h1, h2⟩ := shiftF_yields noTables hi (.srl 63) (bounded_not bt)
  have h3 := disjoint_ext h1.inv h2 (bounded_const _ ones)
  have val : ∀ w, (SlabShiftOp.srl 63).eval (t.not.eval w) = bit (!Slab.top (t.eval w)) := fun w => by rw [srl63_top, eval_not, top_not]
  refine h1.seq h3 (fun _ _ _ => trivial) (fun w w1 a p _ q => ?_) fun w _ q z => ?_
  · dsimp only at q
    rw [q, val, lin_congr bt a, p]; exact BitVec.zero_and
  · dsimp only at q
    rw [q, val, eval_const] at z
    cases d : Slab.top (t.eval w)
    · rw [d] at z; exact absurd z (by decide)
    · rfl

/-- The rows of the program, the row that asks for acceptance and those of the region after, together. -/
theorem compiles_of {s3 s4 : St} {out : List Nat} (ho : stepOf _ N p.body 0 (SlabLin.const ones) (startSym p L) { next := L.args + L.states } = .ok o)
    (e0 : o.1 = some (σ1, t)) (l0 : L.args + L.states ≤ o.2.next) (bσ : σ1.Bounded o.2.next)
    (h3 : Ext [] o.2 s3 (fun w => Slab.top (t.eval w) = true) (fun w => Slab.top (t.eval w) = true))
    (h4 : Ext [] s3 s4 (fun w => ∃ ss, (σ1.list.map fun c => c.eval w) = L.words (wordsAt 0 L.args w) ss)
      (fun w => (σ1.list.map fun c => c.eval w) = L.words (wordsAt 0 L.args w) (out.map w)))
    (h5 : out.length = L.states) (h6 : ∀ k ∈ out, k < s4.next) : Compiles N L p (s4.circuit [] (List.range (L.args + L.states) ++ out)) := by
  have l4 : L.args + L.states ≤ s4.next := Nat.le_trans l0 (Nat.le_trans h3.le h4.le)
  have hl : σ1.list.length = L.length := list_length.trans (cellsOf_length L 0 L.args)
  have len : ∀ w : Wit, (out.map w).length = L.states := fun w => by rw [List.length_map]; exact h5
  refine ⟨fun {G} F hG {v w} hs => ?_, fun {G} F hG {as pre post} ha hp hq hm => ?_, fun {G} F hG {as pre M} ha hp hm => ?_, ?_, l4, no_tables _ _, rfl⟩
  · obtain ⟨rfl, hw⟩ := (circuit_sat (T := []) v w).mp hs
    have w3 := h4.back hw
    obtain ⟨M, k1, k2⟩ := run_sound ho e0 F hG (h3.back w3) (h3.sound w w3)
    refine ⟨_, len w, by rw [List.map_append, range_wordsAt], ?_⟩
    rw [k1, k2.2, h4.sound w hw, Layout.guest]
  · obtain ⟨w1, r1, r2, k1, tt, q⟩ := run_complete ho e0 F hG ha hp hm
    have cells : (σ1.list.map fun c => c.eval w1) = L.words as post :=
      (memOf_inj (by rw [List.length_map, Layout.words_length, hl]) (upI_inj q.2)).symm
    obtain ⟨w3, a3, k3⟩ := h3.complete w1 k1 tt
    have lo3 := low_words (L := L) fun i hi => a3 i (Nat.lt_of_lt_of_le hi l0)
    obtain ⟨w4, a4, k4⟩ := h4.complete w3 k3 ⟨post, by rw [AllB.eval (cs := σ1.list) bσ.mem.all a3, cells, lo3.1, r1]⟩
    have a14 : Slab.Agree o.2.next w1 w4 := a3.trans h3.le a4
    have lo := low_words (L := L) fun i hi => a14 i (Nat.lt_of_lt_of_le hi l0)
    refine ⟨w4, by rw [lo.1, r1], by rw [lo.2, r2], (circuit_sat (T := []) _ w4).mpr ⟨?_, k4⟩⟩
    have q4 := h4.sound w4 k4
    rw [AllB.eval (cs := σ1.list) bσ.mem.all a14, cells, lo.1, r1] at q4
    rw [List.map_append, range_wordsAt, lo.1, lo.2, r1, r2, ← Layout.words_state L hq (len w4) q4]
  · obtain ⟨w1, _, _, _, _, q⟩ := run_complete ho e0 F hG ha hp hm
    rw [q.2, dII]
  · refine ⟨fun i hi => ?_, fun r hr => ?_, fun r hr => ?_, fun t ht => (by rw [no_tables] at ht; cases ht), fun r hr => ?_⟩
    · rcases List.mem_append.mp hi with hi | hi
      · exact Nat.lt_of_lt_of_le (List.mem_range.mp hi) l4
      · exact h6 i hi
    · exact h4.inv.rows r (by simpa [SlabCircuit.allAndRows, St.circuit] using hr)
    · exact h4.inv.muls r (by simpa [St.circuit] using hr)
    · have hr : r ∈ s4.reads := by simpa [SlabCircuit.allShoutReads, St.circuit] using hr
      exact absurd (h4.inv.reads r hr).1 (Nat.not_lt_zero _)
end

/-- Some flat memory, for the parts that do not depend on one. -/
theorem some_flat : ∃ G : GuestMem, Flat G :=
  ⟨{ rodata := ⟨0, .empty, false⟩, stack := ⟨0x200000000, .empty, true⟩, heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, .empty, true⟩ },
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩⟩

theorem circuitOf_compiles {N : Nat} {L : Layout} {p : Program} {c : SlabCircuit} (h : circuitOf N L p = .ok c) : Compiles N L p c := by
  unfold circuitOf at h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := bind_ok.mp h
  have ho : stepOf _ N p.body 0 (SlabLin.const ones) (startSym p L) { next := L.args + L.states } = .ok o := ho
  obtain ⟨G0, F0⟩ := some_flat
  have x0 := Execs.ext (stepOf_execs F0 N p.body 0) ho (start_inv _) (bounded_const _ _) (startSym_bounded p L)
  have bo := (stepOf_execs F0 N p.body 0 ho (start_inv _) (bounded_const _ _) (startSym_bounded p L)).1
  split at h
  · cases h
  rename_i σ1 t e0
  rw [e0] at bo
  obtain ⟨bσ, bt⟩ := bo
  have l0 : L.args + L.states ≤ o.2.next := x0.le
  have h3 := accept_ext x0.inv bt
  obtain ⟨h4, h5, h6⟩ := closeF_ext (B := cellsOf L 0 L.args) (O := σ1.mem) L 0 0 L.args h3.inv (bσ.mem.mono h3.le) (Nat.le_trans (by omega) (Nat.le_trans l0 h3.le))
    fun m _ => by rw [Nat.zero_add]
  have forms : formsAt (cellsOf L 0 L.args) σ1.mem 0 L.length = σ1.list := by rw [formsAt, Sym.list, Over.list, cellsOf_length, List.range_eq_range']
  rw [forms] at h4
  rw [← Except.ok.inj h]
  exact compiles_of ho e0 l0 bσ h3 h4 h5 h6

/-- **The slimmer circuit is the program's too**: it has a witness on the same public words, and its first words are the
arguments and the state. -/
theorem Compiles.slim {N : Nat} {L : Layout} {p : Program} {c : SlabCircuit} (h : Compiles N L p c) {r : Dsig.Compiler.SlabSlim.Rows}
    (hr : r = Dsig.Compiler.SlabSlim.slim ⟨c.numWords, c.pubIoWords, c.andRows, c.mulRows⟩) (hp : r.pub.take (L.args + L.states) = List.range (L.args + L.states)) :
    Compiles N L p r.circuit.base := by
  open Dsig.Compiler.SlabSlim in
  have reads : c.shoutReads = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun rd hrd => ?_
    have := (h.wf.2.2.2.2 rd (List.mem_append.mpr (.inr hrd))).1
    rw [h.noTables] at this
    exact absurd this (Nat.not_lt_zero _)
  -- the two ways to say satisfaction, before and after
  have before : ∀ v w, c.Sat v w ↔ (⟨c.numWords, c.pubIoWords, c.andRows, c.mulRows⟩ : Rows).Sat v w := fun v w => by
    rw [sat_iff_pubIo]
    simp [Rows.Sat, SlabCircuit.allAndRows, SlabCircuit.allShoutReads, h.noBlocks, reads]
  have after : ∀ v w, r.circuit.base.Sat v w ↔ r.Sat v w := fun v w => by
    rw [← Dsig.Compiler.SlabSlim.circuit_sat, Rows.circuit, Dsig.Compiler.SlabCall.Circuit.sat_base]
  have wf0 : (⟨c.numWords, c.pubIoWords, c.andRows, c.mulRows⟩ : Rows).WF := by
    have lin : ∀ {l : SlabLin}, l.Bounded c.numWords → ∀ i ∈ Dsig.Compiler.SlabCall.linWords l, i < c.numWords := fun h i hi => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi; exact h t ht
    refine ⟨h.wf.1, fun x hx i hi => ?_, fun m hm i hi => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := h.wf.2.1 x (List.mem_append.mpr (.inr hx))
      rcases List.mem_append.mp hi with hi | hi
      · exact (List.mem_append.mp hi).elim (lin b1 i) (lin b2 i)
      · exact lin b3 i hi
    · obtain ⟨b1, b2, b3, b4⟩ := h.wf.2.2.1 m hm
      rcases List.mem_append.mp hi with hi | hi
      · rcases List.mem_append.mp hi with hi | hi
        · exact (List.mem_append.mp hi).elim (lin b1 i) (lin b2 i)
        · exact lin b3 i hi
      · exact lin b4 i hi
  have same : ∀ v, (∃ w, c.Sat v w) ↔ ∃ w, r.circuit.base.Sat v w := fun v => by
    rw [hr] at after ⊢
    exact (exists_congr (before v)).trans ((slim_same wf0 v).trans (exists_congr (after v)).symm)
  have wf : r.WF := by rw [hr]; exact slim_wf wf0
  -- the first words are public, in order
  have first : ∀ {as pre post : List (BitVec 64)} {w : Wit}, as.length = L.args → pre.length = L.states → r.circuit.base.Sat (as ++ pre ++ post) w →
      wordsAt 0 L.args w = as ∧ wordsAt L.args L.states w = pre := fun {as pre post w} ha hb s => by
    have e := congrArg (List.take (L.args + L.states)) ((after _ _).mp s).1
    rw [← List.map_take, hp, range_wordsAt, List.take_append_of_le_length (by simp [ha, hb]), List.take_of_length_le (by simp [ha, hb])] at e
    exact List.append_inj e.symm (by simp [ha])
  refine ⟨fun {G} F hG {v w} hs => ?_, fun {G} F hG {as pre post} ha hb hq hm => ?_, h.region, wf.circuit, ?_, rfl, rfl⟩
  · obtain ⟨w0, h0⟩ := (same v).mpr ⟨w, hs⟩
    obtain ⟨post, l, rfl, m⟩ := h.sound F hG h0
    obtain ⟨e1, e2⟩ := first (by simp) (by simp) hs
    exact ⟨post, l, by rw [e1, e2], by rw [e1, e2]; exact m⟩
  · obtain ⟨w0, _, _, h0⟩ := h.complete F hG ha hb hq hm
    obtain ⟨w, hw⟩ := (same _).mp ⟨w0, h0⟩
    obtain ⟨e1, e2⟩ := first ha hb hw
    exact ⟨w, e1, e2, hw⟩
  · rcases Nat.eq_zero_or_pos (L.args + L.states) with z | z
    · rw [z]; exact Nat.zero_le _
    · have : L.args + L.states - 1 ∈ r.pub := List.mem_of_mem_take (i := L.args + L.states) (by rw [hp]; exact List.mem_range.mpr (by omega))
      have := wf.pub _ this
      show _ ≤ r.words
      omega

end ToSlab
end SolanaLift.Surface
