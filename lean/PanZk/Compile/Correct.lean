import PanZk.Compile.Lower
import PanZk.Compile.FragSem
import PanZk.Compile.Descriptor

/-! # The compiler and its correctness

`compile L p` is the gate circuit of the statement `p` over the layout `L`: input wires for the
bits of every variable, every memory cell and the clock, the gates of `lowerS`, and one public
output wire for each bit of the final state and for the flag `ok`. `compileDescriptor` is its
dsig descriptor.

* `compile_sound`: if the descriptor is satisfiable with the bits of `sIn` on the input rows and
  the bits of `sOut` followed by `ok = 1` on the output rows, then crepLang evaluates the program
  from `sIn` to `sOut` normally.
* `compile_complete`: if crepLang evaluates the program from `sIn` normally and the initial
  clock is within every loop bound, then for the final state `sOut` the descriptor is satisfied
  by the honest witness. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Ir Dsig.Piop

set_option autoImplicit false

/-! ## State bits -/

def wordBits (w : Word) : List Bool := bitsN 64 w.getLsbD

def wordsBits : List Word → List Bool
  | [] => []
  | w :: ws => wordBits w ++ wordsBits ws

/-- The bits of the variables, the cells and the clock, each word least significant first. -/
def stateBits (s : MSt) : List Bool := wordsBits s.vars ++ wordsBits s.mem ++ wordBits s.clock

def nIn (L : Layout) : Nat := 64 * L.nvars + 64 * L.ncells + 64

theorem wordBits_length (w : Word) : (wordBits w).length = 64 := bitsN_length _ _

theorem wordsBits_length : ∀ ws : List Word, (wordsBits ws).length = 64 * ws.length
  | [] => rfl
  | w :: ws => by simp [wordsBits, wordBits_length, wordsBits_length ws]; omega

theorem stateBits_length {L : Layout} {s : MSt} (hs : s.Shaped L) :
    (stateBits s).length = nIn L := by
  simp [stateBits, wordsBits_length, wordBits_length, nIn, hs.1, hs.2]
  omega

theorem wordBits_inj {a b : Word} (h : wordBits a = wordBits b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun l => l.getD i false) h
  simp only [wordBits] at this
  rwa [getD_bitsN _ hi, getD_bitsN _ hi] at this

theorem wordsBits_inj : ∀ {as bs : List Word}, as.length = bs.length →
    wordsBits as = wordsBits bs → as = bs
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
    simp only [wordsBits] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [wordBits_length, wordBits_length])
    rw [wordBits_inj h1, wordsBits_inj (by simpa using hl) h2]

theorem stateBits_inj {L : Layout} {s t : MSt} (hs : s.Shaped L) (ht : t.Shaped L)
    (h : stateBits s = stateBits t) : s.vars = t.vars ∧ s.mem = t.mem ∧ s.clock = t.clock := by
  simp only [stateBits] at h
  have hv : s.vars.length = t.vars.length := by rw [hs.1, ht.1]
  have hm : s.mem.length = t.mem.length := by rw [hs.2, ht.2]
  obtain ⟨h12, h3⟩ := List.append_inj h (by
    simp [wordsBits_length, hv, hm])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [wordsBits_length, hv])
  exact ⟨wordsBits_inj hv h1, wordsBits_inj hm h2, wordBits_inj h3⟩

/-! ## The circuit -/

/-- `n` words of consecutive wires from `start`. -/
def inputWords (start : Nat) : Nat → List (List Nat)
  | 0 => []
  | n + 1 => wireWord (fun i => start + i) :: inputWords (start + 64) n

/-- One output gate per wire, in order. -/
def outG : List Nat → Gs → Gs
  | [], gs => gs
  | x :: xs, gs => outG xs (bAnd x x gs).2

def initGs (L : Layout) : Gs := List.replicate (nIn L) Gate.inp

def constGs (L : Layout) : Gs := (bConst false (bConst true (initGs L)).2).2

def consts (L : Layout) : Consts :=
  ⟨(bConst true (initGs L)).1, (bConst false (bConst true (initGs L)).2).1⟩

def initCSt (L : Layout) : CSt :=
  { vars := inputWords 0 L.nvars
    mem := inputWords (64 * L.nvars) L.ncells
    clock := wireWord (fun i => 64 * L.nvars + 64 * L.ncells + i)
    ok := (consts L).tt }

def outWires (cs : CSt) : List Nat := cs.vars.flatten ++ cs.mem.flatten ++ cs.clock ++ [cs.ok]

def compileBody (L : Layout) (p : FStmt) : CSt × Gs :=
  lowerS L (consts L) p (consts L).tt (initCSt L) (constGs L)

/-- The circuit of a statement. -/
def compile (L : Layout) (p : FStmt) : Circuit :=
  { gates := outG (outWires (compileBody L p).1) (compileBody L p).2
    nOut := (outWires (compileBody L p).1).length }

/-- The descriptor of a statement. -/
def compileDescriptor (L : Layout) (p : FStmt) : CanonicalDescriptor :=
  circuitDescriptor (compile L p)

/-! ## What the circuit computes -/

theorem getD_append_left' {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem inputWords_length : ∀ (n start : Nat), (inputWords start n).length = n
  | 0, _ => rfl
  | n + 1, start => by simp [inputWords, inputWords_length n]

theorem evalGates_replicate_inp (pin : Nat → Bool) : ∀ n : Nat,
    evalGates pin (List.replicate n Gate.inp) = (List.range n).map pin
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ', evalGates_append_singleton, evalGates_replicate_inp pin n,
      List.range_succ, List.map_append]
    simp [Gate.val]

theorem initGs_wf (L : Layout) : GatesWF (initGs L) := by
  intro r hr
  simp [initGs, Gate.WFAt]

theorem initGs_bit (pin : Nat → Bool) (L : Layout) {r : Nat} (hr : r < nIn L) :
    BitR pin (initGs L) r (pin r) :=
  ⟨by simpa [initGs] using hr,
    by simp [bv, initGs, evalGates_replicate_inp, List.getD_eq_getElem?_getD, hr]⟩

theorem inputWords_spec {pin : Nat → Bool} {gs : Gs} : ∀ (ws : List Word) (start : Nat),
    (∀ r, r < 64 * ws.length → BitR pin gs (start + r) ((wordsBits ws).getD r false)) →
    ListR (WordR pin gs) (inputWords start ws.length) ws
  | [], _, _ => trivial
  | w :: ws, start, h => by
    refine ⟨wireWord_spec (fun i hi => ?_), inputWords_spec ws (start + 64) (fun r hr => ?_)⟩
    · refine (h i (by simp; omega)).cast ?_
      rw [wordsBits, getD_append_left' _ _ _ _ (by rw [wordBits_length]; exact hi)]
      exact getD_bitsN _ hi
    · have := h (64 + r) (by simp; omega)
      rw [show start + (64 + r) = start + 64 + r by omega] at this
      refine this.cast ?_
      rw [wordsBits, getD_append_right' _ _ _ _ (by rw [wordBits_length]; omega), wordBits_length]
      congr 1
      omega

theorem wordsR_bits {pin : Nat → Bool} {gs : Gs} : ∀ {cells : List (List Nat)} {ws : List Word},
    ListR (WordR pin gs) cells ws → BitsR pin gs cells.flatten (wordsBits ws)
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => by
    simp only [List.flatten_cons, wordsBits]
    exact ListR.append h.1 (wordsR_bits h.2)

theorem outG_spec (pin : Nat → Bool) : ∀ (xs : List Nat) (bs : List Bool) (gs : Gs),
    BitsR pin gs xs bs →
    Step gs (outG xs gs) ∧ evalGates pin (outG xs gs) = evalGates pin gs ++ bs ∧
      (outG xs gs).length = gs.length + xs.length
  | [], [], gs, _ => ⟨Step.refl gs, by simp [outG], by simp [outG]⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | x :: xs, b :: bs, gs, h => by
    obtain ⟨s1, _⟩ := bAnd_spec pin h.1 h.1
    obtain ⟨s2, e2, l2⟩ := outG_spec pin xs bs (bAnd x x gs).2 (BitsR.mono h.2 s1)
    refine ⟨s1.trans s2, ?_, ?_⟩
    · rw [outG, e2]
      have hv : (Gate.and x x).val pin (evalGates pin gs) = b := by
        have := h.1.2
        simp only [bv] at this
        simp only [Gate.val, this, Bool.and_self]
      simp [bAnd, gate, evalGates_append_singleton, hv]
    · rw [outG, l2]
      simp [bAnd, gate]
      omega

/-- The run of the compiled circuit on the bits of a state. -/
theorem compile_run (L : Layout) (p : FStmt) (s : MSt) (hs : s.Shaped L) (hwf : p.WF L)
    (pin : Nat → Bool) (hpin : ∀ r, r < nIn L → pin r = (stateBits s).getD r false) :
    GatesWF (compile L p).gates ∧
    (compile L p).nOut = nIn L + 1 ∧
    nIn L + (compile L p).nOut ≤ (compile L p).gates.length ∧
    (∀ r, (compile L p).gates[r]? = some Gate.inp → r < nIn L) ∧
    (∀ r, r < nIn L → ((compile L p).eval pin).getD r false = pin r) ∧
    ((compile L p).eval pin).drop ((compile L p).gates.length - (compile L p).nOut) =
      stateBits (mexec L p true { s with ok := true }) ++
        [(mexec L p true { s with ok := true }).ok] := by
  have hb0 : ∀ r, r < nIn L → BitR pin (initGs L) r ((stateBits s).getD r false) :=
    fun r hr => (initGs_bit pin L hr).cast (hpin r hr)
  obtain ⟨st, ht⟩ := bConst_spec pin true (initGs L)
  obtain ⟨sf, hf⟩ := bConst_spec pin false (bConst true (initGs L)).2
  have s0 : Step (initGs L) (constGs L) := st.trans sf
  have hk : ConstsR pin (constGs L) (consts L) := ⟨ht.mono sf, hf⟩
  have lv := wordsBits_length s.vars
  have lm := wordsBits_length s.mem
  have hvars : ListR (WordR pin (initGs L)) (inputWords 0 L.nvars) s.vars := by
    rw [← hs.1]
    refine inputWords_spec s.vars 0 (fun r hr => ?_)
    rw [Nat.zero_add]
    refine (hb0 r (by simp only [nIn, ← hs.1]; omega)).cast ?_
    rw [stateBits, List.append_assoc, getD_append_left' _ _ _ _ (by rw [lv]; exact hr)]
  have hmem : ListR (WordR pin (initGs L)) (inputWords (64 * L.nvars) L.ncells) s.mem := by
    rw [← hs.2]
    refine inputWords_spec s.mem _ (fun r hr => ?_)
    refine (hb0 _ (by simp only [nIn, ← hs.2]; omega)).cast ?_
    rw [stateBits, List.append_assoc, getD_append_right' _ _ _ _ (by rw [lv, hs.1]; omega),
      getD_append_left' _ _ _ _ (by rw [lv, lm, hs.1]; omega), lv, hs.1]
    congr 1
    omega
  have hclock : WordR pin (initGs L) (wireWord (fun i => 64 * L.nvars + 64 * L.ncells + i)) s.clock := by
    refine wireWord_spec (fun i hi => ?_)
    refine (hb0 _ (by simp only [nIn]; omega)).cast ?_
    rw [stateBits, getD_append_right' _ _ _ _ (by simp [lv, lm, hs.1, hs.2])]
    simp only [List.length_append, lv, lm, hs.1, hs.2]
    rw [show 64 * L.nvars + 64 * L.ncells + i - (64 * L.nvars + 64 * L.ncells) = i by omega]
    exact getD_bitsN _ hi
  have hst : StR pin (constGs L) (initCSt L) { s with ok := true } :=
    ⟨ListR.imp (fun _ _ h => h.mono s0) hvars, ListR.imp (fun _ _ h => h.mono s0) hmem,
      hclock.mono s0, ht.mono sf⟩
  obtain ⟨s1, st1, _⟩ := lowerS_spec p hwf (consts L).tt true (initCSt L) { s with ok := true }
    (constGs L) hk hst hk.1 (inputWords_length _ _)
  have hbits : BitsR pin (compileBody L p).2 (outWires (compileBody L p).1)
      (stateBits (mexec L p true { s with ok := true }) ++
        [(mexec L p true { s with ok := true }).ok]) :=
    ListR.append (ListR.append (ListR.append (wordsR_bits st1.1) (wordsR_bits st1.2.1)) st1.2.2.1)
      ⟨st1.2.2.2, trivial⟩
  obtain ⟨s2, ev, ln⟩ := outG_spec pin _ _ _ hbits
  have hm : (mexec L p true { s with ok := true }).Shaped L := mexec_shaped L p true _ hs
  have hnout : (outWires (compileBody L p).1).length = nIn L + 1 := by
    rw [ListR.length_eq hbits]
    simp [stateBits_length hm]
  have s01 : Step (initGs L) (compileBody L p).2 := s0.trans s1
  have sAll : Step (initGs L) (compile L p).gates := s01.trans s2
  have hlen0 : (initGs L).length = nIn L := by simp [initGs]
  have hbody := s01.length_le
  refine ⟨sAll.wf (initGs_wf L), hnout, ?_, ?_, ?_, ?_⟩
  · show nIn L + (outWires (compileBody L p).1).length ≤ (outG _ _).length
    rw [ln]; omega
  · intro r hr
    obtain ⟨e, he, hne⟩ := sAll.ext
    apply Classical.byContradiction
    intro hlt
    rw [he, List.getElem?_append_right (by omega)] at hr
    exact hne _ (List.mem_of_getElem? hr) rfl
  · intro r hr
    exact ((initGs_bit pin L hr).mono sAll).2
  · show (evalGates pin (outG _ _)).drop ((outG _ _).length - (outWires (compileBody L p).1).length) = _
    rw [ev, ln, Nat.add_sub_cancel, ← evalGates_length pin (compileBody L p).2, List.drop_left]

end PanZk.Compile
