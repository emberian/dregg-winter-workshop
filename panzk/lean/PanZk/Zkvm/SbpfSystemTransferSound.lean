-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSystemTransfer
import PanZk.Zkvm.SbpfHostSound

/-!
# What a checked System transfer did

The checker reads the machine's tape, not a copy supplied by the caller.
`check_wp` derives its entire contents and the two balances in natural
numbers. `consumed` finds the call in a run and recovers the actual reads,
charge and writes between the caller's prefix and suffix.
-/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound (heapCells heapCells_succ isRecorded called Stmt)
open PanZk.Zkvm.SbpfHost (unspell spell_unspell digBytes chunk_dig)

set_option autoImplicit false
set_option maxRecDepth 4096

def get (cs : List Word) (i : Nat) := cs.getD i 0#64
def key (cs : List Word) (i : Nat) : Dig :=
  (get cs i, get cs (i+1), get cs (i+2), get cs (i+3))

def dataBytes (amount : Word) : ByteList := [2#8, 0#8, 0#8, 0#8] ++ unspell amount

/-- The C ABI on the copied input. Both wallets have System for owner.
Only the supplied two balances and the two written balances vary besides
the keys, the transfer amount and the position of the call. -/
def record (cs : List Word) (spent : Word) : CallRecord :=
  let zeros := digBytes (0#64, 0#64, 0#64, 0#64)
  { hash := 0xa22b9c85#32
    args := [instruction, infos, 2#64, 0#64, 0#64]
    spent, units := charge
    reads := [
      (instruction, [program, metas, 2#64, dataPtr, 12#64].flatMap unspell),
      (program, zeros),
      (metas, [src, 257#64, dst, 1#64].flatMap unspell),
      (src, digBytes (key cs 0)), (dst, digBytes (key cs 4)),
      (dataPtr, dataBytes (get cs 12)),
      (infos, (info src ++ info dst).flatMap unspell),
      (src + 64#64, unspell (get cs 8)), (src + 32#64, zeros),
      (dst + 64#64, unspell (get cs 9)), (dst + 32#64, zeros)]
    writes := [
      (src + 64#64, unspell (get cs 10)), (src + 32#64, zeros),
      (dst + 64#64, unspell (get cs 11)), (dst + 32#64, zeros)]
    r0 := 0#64 }

theorem small (cs : List Word) (spent : Word) : (record cs spent).Small := by
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [record, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl) <;>
    first | exact (by decide : 8 < 2^62) | exact (by decide : 32 < 2^62) |
      exact (by decide : 12 < 2^62) | exact (by decide : 40 < 2^62) | exact (by decide : 112 < 2^62)

def values (cs : List Word) (spent : Word) : Field → Word
  | .input i => get cs i.val
  | .spent => spent
  | .low => (get cs 12 <<< 32) ||| 2#64
  | .high => get cs 12 >>> 32

def fill (f : Field → Word) (c : Item × Item) : Cell :=
  (c.1.elim id f, c.2.elim id f)

private theorem chunk_word (r : Role) (p w : Word) :
    chunkCells (r, (p, unspell w)) =
      [(p, BitVec.ofNat 64 (8 + r.code * 2^62)), (w, 0#64)] := by
  have pack : packCells 1 (unspell w) = [(spell (unspell w), 0#64)] := rfl
  unfold chunkCells
  dsimp only
  rw [show (unspell w).length = 8 from rfl, show (8+15)/16 = 1 from rfl, pack]
  rw [spell_unspell]

private theorem chunk_data (w : Word) :
    chunkCells (.read, (dataPtr, dataBytes w)) =
      [(dataPtr, 0x400000000000000c#64), ((w <<< 32) ||| 2#64, w >>> 32)] := by
  have hi : spell ((unspell w).drop 4) = w >>> 32 := by
    have h := spell_unspell (w >>> 32)
    simp only [unspell, ← BitVec.shiftRight_add, BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 32+32),
      BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 32+40), BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 32+48),
      BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 32+56)] at h
    exact h
  have lo : spell ((dataBytes w).take 8) = (w <<< 32) ||| 2#64 := by
    have e : spell ((unspell w).take 4) <<< 32 = w <<< 32 := by
      conv => rhs; rw [← spell_unspell w]
      simp only [unspell, List.take_succ_cons, List.take_zero, spell_cons,
        BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, BitVec.shiftLeft_eq_zero (by decide : 64 ≤ 8+(8+(8+(8+32))))]
      simp
    change spell (2#8 :: 0#8 :: 0#8 :: 0#8 :: (unspell w).take 4) = _
    simp only [spell_cons, BitVec.setWidth_zero, BitVec.zero_or]
    rw [← BitVec.shiftLeft_add, ← BitVec.shiftLeft_add, ← BitVec.shiftLeft_add, BitVec.or_comm]
    exact congrArg (· ||| 2#64) e
  have pack : packCells 1 (dataBytes w) =
      [(spell ((dataBytes w).take 8), spell ((unspell w).drop 4))] := by
    rw [packCells, packCells]
    have tail : ((dataBytes w).drop 8).take 8 = (unspell w).drop 4 := rfl
    rw [tail]
  unfold chunkCells
  dsimp only
  rw [show (dataBytes w).length = 12 from rfl, show (12+15)/16 = 1 from rfl, pack, lo, hi]
  rfl

set_option maxHeartbeats 1000000 in
theorem record_cells (cs : List Word) (spent : Word) :
    tapeCells [record cs spent] = layout.map (fill (values cs spent)) := by
  unfold tapeCells CallRecord.cells CallRecord.chunks record
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, chunk_dig, chunk_data, chunk_word, List.append_nil]
  rfl

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem word_wp {f : Field → U} {w : U} (hw : w.id < n) (hf : ∀ i, (f i).id < n) (x : Item) :
    SemBWP mem sponge CallOk V g true n es (checkWord f w x)
      (fun _ _ _ => V w.id = x.elim id (fun i => V (f i).id)) := by
  cases x with
  | inl c =>
    unfold checkWord
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro u _ _ _ ⟨h, hu, _, e⟩
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_trans hw h) hu)).weaken ?_
    exact fun _ _ _ _ a => (a.2.2 rfl).trans e
  | inr i =>
    exact (SemBWP.of_semWP (wp_requireEqW hw (hf i))).weaken fun _ _ _ _ a => a.2.2 rfl

private theorem cells_wp {f : Field → U} : ∀ (l : List (Item × Item)) {p : U} {n : Nat} {es : ESt},
    p.id < n → (∀ i, (f i).id < n) →
    SemBWP mem sponge CallOk V g true n es (checkCells f p l)
      (fun _ _ _ => heapCells mem (V p.id) l.length = l.map (fill fun i => V (f i).id))
  | [], _, _, _, _, _ => SemBWP.pure fun _ _ _ => rfl
  | (x,y)::l, p, _, _, hp, hf => by
    unfold checkCells
    refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
    intro ⟨a,b⟩ _ _ _ ⟨h, ha, hb, hr, _⟩
    refine (word_wp ha (fun i => Nat.lt_trans (hf i) h) x).step ?_
    intro _ _ _ h1 hx
    refine (word_wp (Nat.lt_of_lt_of_le hb h1) (fun i => Nat.lt_of_lt_of_le (Nat.lt_trans (hf i) h) h1) y).step ?_
    intro _ _ _ h2 hy
    refine (SemBWP.of_semWP (wp_addKW (a := p) (by omega))).step ?_
    intro q _ _ _ ⟨hq, hq', _, vq⟩
    refine (cells_wp l hq' (fun i => by have := hf i; omega)).weaken ?_
    intro _ _ _ _ rest
    rw [vq] at rest
    rw [List.length_cons, heapCells_succ, List.map_cons, rest]
    exact congrArg (· :: _) (Prod.ext ((hr rfl).1.symm.trans hx) ((hr rfl).2.symm.trans hy))

/-- The result is the amount of the one positive transfer. No modular
arithmetic appears in the two balance equations. -/
structure Post (mem : Heap) (p cells : Word) (cs : List Word) (out : Word) : Prop where
  arity : cs.length = 13
  amount : out = get cs 12
  positive : 0 < out.toNat
  debit : (get cs 10).toNat + out.toNat = (get cs 8).toNat
  credit : (get cs 11).toNat = (get cs 9).toNat + out.toNat
  budget : (mem p).2.toNat + 1096 ≤ 200000
  count : cells = 52#64
  tape : heapCells mem p cells.toNat = tapeCells [record cs (mem p).2]

private theorem credit_eq {y a b : Word} (e : b = y + a) (h : y.toNat ≤ b.toNat) :
    b.toNat = y.toNat + a.toNat := by
  rw [e, BitVec.toNat_add] at h ⊢
  have := y.isLt
  have := a.isLt
  omega

set_option maxHeartbeats 800000 in
/-- A region contract in the form used by the evidence book. -/
theorem check_wp {p cells : Word} {cs : List Word} (hlen : cs.length = 13)
    (hp : V 0 = p) (hc : V 1 = cells) (hv : ∀ i < 13, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge CallOk V ⟨15⟩ true 16 es check (fun w _ _ => Post mem p cells cs (V w.id)) := by
  unfold check arg0W arg1W carryInW
  iterate 7 rw [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨h1, hl, _, el⟩
  refine (SemBWP.of_semWP (wp_requireEqW (a := (⟨1⟩ : U)) (by dsimp; omega) hl)).step ?_
  intro _ n2 _ _ ⟨h2, _, len⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n3 _ _ ⟨h3, hz, _, ez⟩
  refine (SemBWP.of_semWP (wp_requireLtW (b := (⟨14⟩ : U)) hz (by dsimp; omega))).step ?_
  intro _ n4 _ _ ⟨h4, _, pos⟩
  refine (SemBWP.of_semWP (wp_requireLeW (a := (⟨14⟩ : U)) (b := ⟨10⟩) (by dsimp; omega) (by dsimp; omega))).step ?_
  intro _ n5 _ _ ⟨h5, _, funds⟩
  refine (SemBWP.of_semWP (wp_subW (a := ⟨10⟩) (b := ⟨14⟩) (by dsimp; omega) (by dsimp; omega))).step ?_
  intro deb n6 _ _ ⟨h6, hd, _, ed⟩
  refine (SemBWP.of_semWP (wp_requireEqW (a := (⟨12⟩ : U)) (by dsimp; omega) hd)).step ?_
  intro _ n7 _ _ ⟨h7, _, debit⟩
  refine (SemBWP.of_semWP (wp_addW (a := ⟨11⟩) (b := ⟨14⟩) (by dsimp; omega) (by dsimp; omega))).step ?_
  intro cr n8 _ _ ⟨h8, hcr, _, ecr⟩
  refine (SemBWP.of_semWP (wp_requireEqW (a := (⟨13⟩ : U)) (by dsimp; omega) hcr)).step ?_
  intro _ n9 _ _ ⟨h9, _, credit⟩
  refine (SemBWP.of_semWP (wp_requireLeW (a := (⟨11⟩ : U)) (b := ⟨13⟩) (by dsimp; omega) (by dsimp; omega))).step ?_
  intro _ n10 _ _ ⟨h10, _, fits⟩
  refine (bwp_consReadW (p := ⟨0⟩) (by dsimp; omega)).step ?_
  intro ⟨_,spent⟩ n11 _ _ ⟨h11, _, hs, read, _⟩
  dsimp only at hs read
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro bound n12 _ _ ⟨h12, hb, _, eb⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by exact Nat.lt_trans hs h12) hb)).step ?_
  intro _ n13 _ _ ⟨h13, _, enough⟩
  refine (SemBWP.of_semWP (wp_shlW (a := ⟨14⟩) (by dsimp; omega))).step ?_
  intro shifted n14 _ _ ⟨h14, hsh, _, esh⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro tag n15 _ _ ⟨h15, ht, _, et⟩
  refine (SemBWP.of_semWP (wp_orW (Nat.lt_trans hsh h15) ht)).step ?_
  intro lo n16 _ _ ⟨h16, hlo, _, elo⟩
  refine (SemBWP.of_semWP (wp_shrW (a := ⟨14⟩) (by dsimp; omega))).step ?_
  intro hi n17 _ _ ⟨h17, hhi, _, ehi⟩
  refine (cells_wp (f := fields spent lo hi) layout (p := ⟨0⟩) (by dsimp; omega) ?_).step ?_
  · intro i
    cases i <;> simp only [fields] <;> omega
  intro _ _ _ _ tape
  refine SemBWP.pure fun _ _ _ => ?_
  have amt : V 14 = get cs 12 := hv 12 (by decide)
  have count : cells = 52#64 := hc.symm.trans ((len rfl).trans el)
  have sp : V spent.id = (mem p).2 := by rw [← hp]; exact (read rfl).2
  have good : (fun i => V (fields spent lo hi i).id) = values cs (mem p).2 := by
    funext i
    cases i with
    | input i => exact hv i.val (by omega)
    | spent => exact sp
    | low => change V lo.id = _; rw [elo, esh, et, amt]; rfl
    | high => change V hi.id = _; rw [ehi, amt]; rfl
  refine ⟨hlen, amt, ?_, ?_, ?_, ?_, count, ?_⟩
  · have h := pos rfl
    rw [ez] at h
    exact h
  · have h : V 12 = V 10 - V 14 := (debit rfl).trans ed
    have le : (V 14).toNat ≤ (V 10).toNat := funds rfl
    rw [show get cs 10 = V 12 from (hv 10 (by decide)).symm,
      show get cs 8 = V 10 from (hv 8 (by decide)).symm, h, BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)]
    exact Nat.sub_add_cancel le
  · rw [show get cs 11 = V 13 from (hv 11 (by decide)).symm,
      show get cs 9 = V 11 from (hv 9 (by decide)).symm]
    exact credit_eq ((credit rfl).trans ecr) (fits rfl)
  · have h := enough rfl
    rw [sp, eb] at h
    change (mem p).2.toNat ≤ 198904 at h
    omega
  · change heapCells mem (V 0) _ = _ at tape
    rw [hp, good] at tape
    rw [count, record_cells]
    exact tape

/-- This comparison applies to the exact tape of the sparse statement.
A successful run cannot use a different partition of the cells. -/
theorem Post.identifies {p cells out : Word} {cs : List Word} {st : Stmt}
    (h : Post mem p cells cs out) (size : st.Sized)
    (same : heapCells mem p cells.toNat = tapeCells st.tape) :
    st.tape = [record cs (mem p).2] := by
  have e := same.symm.trans h.tape
  exact tape_inj size.records (by
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact small _ _) (List.append_cancel_right e)

/-- Every instruction before the invocation executed and left the tape alone. -/
inductive Before (cfg : Cfg) (code : Word → Word) (ro : Bytes) (base : Sys) (r : CallRecord) :
    St → St → Prop where
  | here (s) : Before cfg code ro base r s s
  | next {s t u} (stepOk : step cfg code ro (tapeSys cfg ro isRecorded base (some r)) s = some (.cont t))
      (skip : atRecorded cfg code isRecorded s = false)
      (rest : Before cfg code ro base r t u) : Before cfg code ro base r s u

/-- A single call of the actual program, including the running state up to
the call, the return state, and the rest of the run through exit. -/
structure Invoked (cfg : Cfg) (code : Word → Word) (ro : Bytes) (base : Sys)
    (r : CallRecord) (start site back last : St) : Prop where
  reached : Before cfg code ro base r start site
  decoded : decode cfg.ver cfg.numSlots site.pc (code site.pc) (code (site.pc + 1#64)) = some (.callSyscall r.hash)
  ran : step cfg code ro (tapeSys cfg ro isRecorded base (some r)) site = some (.cont back)
  args : argsOf site = r.args
  spent : site.cu + 1#64 = r.spent
  reads : ∀ c ∈ r.reads, readSlice cfg site.mem ro c.1 c.2.length = some c.2
  budget : r.spent.toNat + r.units.toNat ≤ cfg.budget.toNat
  charged : back.cu.toNat = r.spent.toNat + r.units.toNat
  writes : writeAll cfg site.mem r.writes = some back.mem
  result : back.regs 0 = r.r0
  finishes : ∃ fuel, runRec cfg code ro isRecorded base fuel back [] = some last

variable {cfg : Cfg} {code : Word → Word} {ro : Bytes} {base : Sys} {r : CallRecord}

private theorem at_call {s t last : St} {n : Nat}
    (hit : atRecorded cfg code isRecorded s = true)
    (hs : step cfg code ro (tapeSys cfg ro isRecorded base (some r)) s = some (.cont t))
    (rest : runRec cfg code ro isRecorded base n t [] = some last) :
    Invoked cfg code ro base r s s t last := by
  have h := hs
  unfold step at h
  split at h
  case isFalse => cases h
  obtain ⟨i, hd, hi⟩ := Option.bind_eq_some_iff.mp h
  unfold atRecorded at hit
  rw [hd] at hit
  cases i <;> try contradiction
  rename_i k
  change isRecorded k = true at hit
  obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp
    (show (tapeSys cfg ro isRecorded base (some r) k (called s)).map Out.cont = _ from hi)
  cases e
  unfold tapeSys at hu
  rw [ite_eq_left hit] at hu
  change (if r.hash = k then recordSys cfg ro r (called s) else none) = some _ at hu
  split at hu
  case isFalse => cases hu
  rename_i keyEq
  subst k
  unfold recordSys at hu
  split at hu
  case isFalse => cases hu
  rename_i ok
  obtain ⟨c, hc, hw⟩ := Option.bind_eq_some_iff.mp hu
  unfold consume at hc
  split at hc
  case isFalse => cases hc
  rename_i funds
  cases hc
  obtain ⟨m, hm, out⟩ := Option.bind_eq_some_iff.mp hw
  cases out
  rw [ok.2.1] at funds
  refine ⟨.here _, hd, hs, ok.1, ok.2.1, ?_, funds, ?_, hm, rfl, n, rest⟩
  · intro c hmem
    exact eq_of_beq (List.all_eq_true.mp ok.2.2 c hmem)
  · change ((called s).cu + r.units).toNat = _
    rw [ok.2.1, BitVec.toNat_add_of_lt (Nat.lt_of_le_of_lt funds cfg.budget.isLt)]

theorem consumed {last : St} : ∀ {fuel : Nat} {s : St},
    runRec cfg code ro isRecorded base fuel s [r] = some last →
    ∃ site back, Invoked cfg code ro base r s site back last
  | 0, _, h => by cases h
  | n+1, s, h => by
    unfold runRec at h
    cases hs : step cfg code ro (tapeSys cfg ro isRecorded base [r].head?) s with
    | none => rw [hs] at h; cases h
    | some o =>
      rw [hs] at h
      cases o with
      | exit => cases h
      | cont t =>
        cases ha : atRecorded cfg code isRecorded s with
        | true =>
          simp only [ha, ↓reduceIte, List.tail_cons] at h
          exact ⟨s, t, at_call ha hs h⟩
        | false =>
          simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨u, v, h'⟩ := consumed h
          exact ⟨u, v, { h' with reached := .next hs ha h'.reached }⟩

/-- The transfer of the checker was executed on the caller's own memory,
with no other record before or after it. -/
theorem Post.invoked {p cells out : Word} {cs : List Word} {st : Stmt}
    (h : Post mem p cells cs out) (size : st.Sized)
    (same : heapCells mem p cells.toNat = tapeCells st.tape)
    {budget : Word} {fuel : Nat} {s last : St}
    (run : runRec (st.cfg budget) st.codeWord ro isRecorded base fuel s st.tape = some last) :
    ∃ site back, Invoked (st.cfg budget) st.codeWord ro base (record cs (mem p).2) s site back last := by
  rw [h.identifies size same] at run
  exact consumed run

open PanZk.Zkvm.SbpfChipletSound (Touched HasWord wordLen servedSys)

/-- The last touched word is the instruction's amount. The one before
it precedes System. Address order is proved by the sparse dictionary. -/
structure Gap (st : Stmt) : Prop where
  sorted : st.dict.Pairwise (fun a b => a.addr.toNat < b.addr.toNat)
  last : ∃ xs a b, st.dict = xs ++ [a, b] ∧
    a.addr.toNat < 0x400000000 + 8 + 2 * 10336 ∧
    b.addr.toNat = 0x400000000 + 16 + 3 * 10336

theorem Gap.outside {st : Stmt} (g : Gap st) {t : Touched} (h : t ∈ st.dict) :
    t.addr.toNat < 0x400000000 + 8 + 2 * 10336 ∨
    0x400000000 + 16 + 3 * 10336 = t.addr.toNat := by
  have sorted := g.sorted
  obtain ⟨xs, a, b, e, ha, hb⟩ := g.last
  rw [e] at h sorted
  rcases List.mem_append.mp h with hx | hx
  · exact .inl (Nat.lt_trans ((List.pairwise_append.mp sorted).2.2 t hx a List.mem_cons_self) ha)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ha
    · exact .inr hb.symm

/-- In particular the runtime may serialize the native loader as System's
owner in place of the ledger's executable marker. The same statement
proves the run from the runtime serialization, including the same CPI.
This is false in general for programs inspecting the owner. -/
theorem Gap.runtime_input {st : Stmt} (gap : Gap st) (proves : st.Proves)
    {mem : Heap} {p cells out : Word} {cs : List Word} (post : Post mem p cells cs out)
    (size : st.Sized) (same : heapCells mem p cells.toNat = tapeCells st.tape)
    {sc : SysCfg} {ro m native : Bytes} {s : St} (hu : st.cuUsed.toNat ≤ 200000)
    (height : sc.stackHeight = st.height) (aligned : sc.inputHostBase % 4 = 0) (hro : st.RoIs ro)
    (pre : ∀ t ∈ st.dict, HasWord st.inputLen m t.addr t.before)
    (owner : ∀ a : Word, a.toNat < 0x400000000 + 48 + 2 * 10336 ∨
        0x400000000 + 80 + 2 * 10336 ≤ a.toNat → native a = m a)
    (start : st.Starts native s) :
    let cfg := st.cfg 200000#64
    ∃ site back last, Invoked cfg st.codeWord ro (servedSys cfg sc ro) (record cs (mem p).2) s site back last ∧
      last.regs 0 = st.exitCode ∧ last.cu = st.cuUsed ∧
      (∀ t ∈ st.dict, HasWord st.inputLen last.mem t.addr t.after) ∧
      ∀ a, (∀ t ∈ st.dict, t.addr ≠ alignW a) → last.mem a = native a := by
  have agrees : ∀ t ∈ st.dict, HasWord st.inputLen native t.addr t.before := by
    intro t ht i hi
    have small : i < 8 := by unfold wordLen at hi; split at hi <;> omega
    have h := gap.outside ht
    rw [owner, pre t ht i hi]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨fuel, last, ran, hlast⟩ := proves.2 200000#64 sc ro native s hu height aligned hro agrees start
  obtain ⟨site, back, hit⟩ := post.invoked size same ran
  exact ⟨site, back, last, hit, hlast⟩

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi

#assert_std_axioms
  PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi.check_wp
  PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi.Post.invoked
  PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi.Gap.runtime_input
