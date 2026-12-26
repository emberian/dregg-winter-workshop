import SolanaLift.Path.LowerComplete
import SolanaLift.Path.CheckedPath
import Dsig.Compiler.SlabLinElim

/-!
# The lane circuits of a path circuit, and what `solana-lift-path` writes

A path circuit is proved many times over as the lanes of one proof. The link between lanes needs
a word every lane holds at `1` (a port's enable is compared with it), so a lane is the path
circuit with one more public word, last, held to `1` by one row: `withOne c`. Linear witness
elimination (`Dsig.Compiler.SlabLinElim.elimCompact`, keeping the words of the multiplication rows
beyond the public words)
gives the second lane form. `IsLane c L` names both.

* `IsLane.sound`: a satisfying witness of a lane gives one of the path circuit on the public
  words without the last, which is `1`. With `checkedPath_run` that is `checkedLane_run`: a
  satisfied lane of the mainnet TransferChecked circuit is a run of the certified program.
* `lane_run_sat`: for a lane that reads only its own words (`circScopedB`, a computation) and
  definitions `runOk` accepts from its atom words (a computation), the run of those definitions
  from the atoms' values (what `LoadedSlabCircuit::run` does with the `SLRN` bytes) satisfies the
  lane whenever the path's conditions hold (`pathCircuit_complete`, `Circuit.run_eq`).

`laneBytes` is what `solana-lift-path` writes for a lane: `encodeSlabCircuitSlbc` of the lane and
`encodeRun` of its definitions. The Rust loaders (`LoadedSlabCircuit::from_slbc_bytes`, `run`)
read those encodings; that they decode them to these circuits is outside the proof.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile Trjitt.Decompile.Sym
open Trjitt.Decompile.SplToken
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (rowWords mulWords upd row_sat_congr mul_sat_congr encodeRun)

set_option autoImplicit false

/-! ## One more public word, held to one -/

/-- The row holding word `n` to `1`. -/
def oneRow (n : Nat) : SlabAndRow := SlabAndRow.eqLin (SlabLin.word n) (SlabLin.const 1#64)

/-- `c` with one more public word, last, held to `1` by one row. -/
def withOne (c : SlabCircuit) : SlabCircuit where
  numWords := c.numWords + 1
  pubIoWords := c.pubIoWords ++ [c.numWords]
  andRows := c.andRows ++ [oneRow c.numWords]
  mulRows := c.mulRows
  shoutTables := c.shoutTables
  shoutReads := c.shoutReads
  blocks := c.blocks

theorem oneRow_sat (n : Nat) (w : Nat → BitVec 64) : (oneRow n).Sat w ↔ w n = 1#64 := by
  rw [oneRow, eqLin_sat_iff, eval_word, eval_const]

/-- What satisfies `withOne c`: what satisfies `c`, followed by the word `1`. -/
theorem withOne_sat {c : SlabCircuit} {pub : List (BitVec 64)} {v : BitVec 64}
    {w : Nat → BitVec 64} :
    (withOne c).Sat (pub ++ [v]) w ↔ c.Sat pub w ∧ w c.numWords = v ∧ v = 1#64 := by
  simp only [SlabCircuit.Sat, withOne, SlabCircuit.allAndRows, SlabCircuit.allShoutReads,
    List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hlen, hio, hand, hmul, hrd⟩
    have hl : pub.length = c.pubIoWords.length := by omega
    have hlast := hio pub.length (by simp) (by simp [hl])
    rw [List.getElem_append_right (by simp [hl]), List.getElem_append_right (by simp)] at hlast
    simp only [hl, Nat.sub_self, List.getElem_singleton] at hlast
    have hone := (oneRow_sat _ w).1 (hand _ (.inr (.inr rfl)))
    refine ⟨⟨hl, fun k hk hkw => ?_, fun r hr => hand r ?_, hmul, hrd⟩, hlast, hlast ▸ hone⟩
    · have := hio k (by omega) (by omega)
      rwa [List.getElem_append_left hkw, List.getElem_append_left hk] at this
    · rcases hr with h | h
      · exact .inl h
      · exact .inr (.inl h)
  · rintro ⟨⟨hl, hio, hand, hmul, hrd⟩, hv, h1⟩
    refine ⟨by omega, fun k hk hkw => ?_, fun r hr => ?_, hmul, hrd⟩
    · by_cases hk' : k < pub.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk']
        exact hio k hk' (by omega)
      · have hk2 : k = pub.length := by omega
        subst hk2
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [hl, hv]
    · rcases hr with h | h | h
      · exact hand r (.inl h)
      · exact hand r (.inr h)
      · rw [h, oneRow_sat, hv, h1]

/-- Every public word list of `withOne c` ends in the held word. -/
theorem withOne_sound {c : SlabCircuit} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hs : (withOne c).Sat pubIo w) : ∃ pub, pubIo = pub ++ [1#64] ∧ c.Sat pub w := by
  have hne : pubIo ≠ [] := by
    intro h; have := hs.1; simp [h, withOne] at this
  obtain ⟨pub, v, rfl⟩ := List.eq_nil_or_concat pubIo |>.resolve_left hne
  rw [List.concat_eq_append] at hs
  obtain ⟨hc, _, hv⟩ := withOne_sat.1 hs
  exact ⟨pub, by rw [hv, List.concat_eq_append], hc⟩

theorem withOne_scoped {c : SlabCircuit} (h : CircScoped c) : CircScoped (withOne c) := by
  obtain ⟨hp, hr, hm, hb, hs⟩ := h
  refine ⟨fun i hi => ?_, fun r hr' i hi => ?_, fun r hr' i hi => ?_, hb, hs⟩
  · rcases List.mem_append.1 hi with h | h
    · exact Nat.lt_succ_of_lt (hp i h)
    · simp at h; simp [withOne, h]
  · rcases List.mem_append.1 hr' with h | h
    · exact Nat.lt_succ_of_lt (hr r h i hi)
    · simp only [List.mem_singleton] at h
      subst h
      exact eqLin_words (LinLt.word (Nat.lt_succ_self _)) (LinLt.const _ _) i hi
  · exact Nat.lt_succ_of_lt (hm r hr' i hi)

/-! ## The two lanes -/

/-- The lane circuits of `c`: `withOne c`, and its linear witness elimination. -/
inductive IsLane (c : SlabCircuit) : SlabCircuit → Prop
  | plain : IsLane c (withOne c)
  | elim {L : SlabCircuit} {keep : List Nat} {kept : Array Nat} :
      Dsig.Compiler.SlabLinElim.elimCompact keep ⟨withOne c, []⟩ = some (⟨L, []⟩, kept) →
      IsLane c L

/-- **A satisfied lane is a satisfied path circuit.** Its last public word is `1` and the
others are the public words of a satisfying witness of `c`. -/
theorem IsLane.sound {c L : SlabCircuit} (hL : IsLane c L) {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hs : L.Sat pubIo w) :
    ∃ pub w', pubIo = pub ++ [1#64] ∧ c.Sat pub w' := by
  cases hL with
  | plain =>
    obtain ⟨pub, h1, h2⟩ := withOne_sound hs
    exact ⟨pub, w, h1, h2⟩
  | elim h =>
    have := Dsig.Compiler.SlabLinElim.elimCompact_sound h pubIo w
      ((Dsig.Compiler.SlabCall.Circuit.sat_base L pubIo w).2 hs)
    obtain ⟨pub, h1, h2⟩ := withOne_sound
      ((Dsig.Compiler.SlabCall.Circuit.sat_base _ pubIo _).1 this)
    exact ⟨pub, _, h1, h2⟩

/-- A satisfying witness of `c` gives one of each lane, on its public words followed by `1`. -/
theorem IsLane.complete {c L : SlabCircuit} (hL : IsLane c L) (hsc : CircScoped c)
    {pub : List (BitVec 64)} {w : Nat → BitVec 64} (hs : c.Sat pub w) :
    ∃ w', L.Sat (pub ++ [1#64]) w' := by
  have h1 : (withOne c).Sat (pub ++ [1#64]) (upd w c.numWords 1#64) :=
    withOne_sat.2 ⟨sat_congr_scoped hsc hs fun k hk => by simp [upd, Nat.ne_of_lt hk],
      by simp [upd], rfl⟩
  cases hL with
  | plain => exact ⟨_, h1⟩
  | elim h =>
    exact ⟨_, (Dsig.Compiler.SlabCall.Circuit.sat_base L _ _).1
      (Dsig.Compiler.SlabLinElim.elimCompact_complete h _ _
        ((Dsig.Compiler.SlabCall.Circuit.sat_base _ _ _).2 h1))⟩

/-! ## Running a lane -/

/-- `CircScoped` as a computation. -/
def circScopedB (c : SlabCircuit) : Bool :=
  c.pubIoWords.all (· < c.numWords) && c.andRows.all (fun r => (rowWords r).all (· < c.numWords)) &&
    c.mulRows.all (fun r => (mulWords r).all (· < c.numWords)) && c.blocks.isEmpty &&
    c.shoutReads.isEmpty

theorem circScoped_of {c : SlabCircuit} (h : circScopedB c = true) : CircScoped c := by
  simp only [circScopedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hp, hr⟩, hm⟩, hb⟩, hs⟩ := h
  exact ⟨hp, hr, hm, hb, hs⟩

/-- The words a lane's run starts from: the word of each atom (the first public words). -/
def laneInputs (L : SlabCircuit) (atoms : Nat) : List Nat := L.pubIoWords.take atoms

/-- The definitions of a lane, in the order `Circuit.schedule` finds from its atom words. -/
def laneDefs (L : SlabCircuit) (atoms : Nat) : List Dsig.Compiler.SlabCall.Def :=
  (Dsig.Compiler.SlabCall.Circuit.mk L []).schedule (laneInputs L atoms)

/-- What `lane_run_sat` needs of a lane, as a computation. -/
def laneOk (L : SlabCircuit) (atoms : Nat) : Bool :=
  circScopedB L &&
    (Dsig.Compiler.SlabCall.Circuit.mk L []).runOk (fun _ => none) (laneInputs L atoms)
      (laneDefs L atoms)

/-- **Running a lane's definitions proves the path.** For a lane (`hL`) of the circuit the
lowering built of a path (`hc`), that `laneOk` accepts (`hok`; both computations
`solana-lift-path` and `solana-lift-mixed` evaluate), every environment of the path's version
(`hver`) in which its conditions hold (`hconds`), and starting words that hold each atom's value at that
atom's word (`hw0`, what `LoadedSlabCircuit::run` writes from the `SLRN` inputs): the run of the
lane's definitions satisfies the lane, with public words `pathPub P ρ` followed by `1`. -/
theorem lane_run_sat {P : PathSpec} {c L : SlabCircuit} (hc : pathCircuit? P = some c)
    (hL : IsLane c L) (hok : laneOk L P.atoms.length = true) (ρ : Env)
    (hver : ρ.ver = P.ver) (hconds : ∀ cd ∈ P.conds, cd.holds ρ) (w0 : Nat → BitVec 64)
    (hw0 : ∀ k, k < P.atoms.length →
      w0 (L.pubIoWords.getD k 0) = ((P.atoms.getD k (.k 0)).eval ρ).toBitVec) :
    L.Sat (pathPub P ρ ++ [1#64])
      ((Dsig.Compiler.SlabCall.Circuit.mk L []).run (fun _ => none) (laneDefs L P.atoms.length) w0) := by
  simp only [laneOk, Bool.and_eq_true] at hok
  obtain ⟨w, hsat⟩ := pathCircuit_complete hc ρ hver hconds
  have hsc := (pathCircuit_scoped hc).1
  obtain ⟨w', hL'⟩ := hL.complete hsc hsat
  have hfn : Dsig.Compiler.SlabCall.FnOk (Dsig.Compiler.SlabCall.Circuit.mk L []) (fun _ => none) :=
    fun _ _ _ _ h => by cases h
  have hA : P.atoms.length ≤ P.size := by simp [PathSpec.size]; omega
  refine sat_congr_scoped (circScoped_of hok.1) hL' fun k hk =>
    Dsig.Compiler.SlabCall.Circuit.run_eq _ _ hfn _ _ hok.2 _ w' w0
      ((Dsig.Compiler.SlabCall.Circuit.sat_base L _ w').2 hL') (fun i hi => ?_) k hk
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
  simp only [laneInputs, List.length_take] at hj
  have hlen : (pathPub P ρ ++ [1#64]).length = L.pubIoWords.length := hL'.1
  have hjA : j < P.atoms.length := by omega
  have hjw : j < L.pubIoWords.length := by omega
  have h1 := hL'.2.1 j (by rw [hlen]; exact hjw) hjw
  have hg : L.pubIoWords.getD j 0 = L.pubIoWords[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw, Option.getD_some]
  have ha : P.atoms.getD j (.k 0) = P.atoms[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjA, Option.getD_some]
  simp only [laneInputs, List.getElem_take]
  rw [h1, ← hg, hw0 j hjA, ha, List.getElem_append_left (by rw [pathPub_length]; omega)]
  show _ = ((P.atoms ++ published P.outs ++ P.reqs).map fun e => (e.eval ρ).toBitVec)[j]'(by simp; omega)
  rw [List.getElem_map, List.getElem_append_left (by simp; omega), List.getElem_append_left hjA]

/-! ## The mainnet TransferChecked lane -/

/-- **A satisfied TransferChecked lane is a run of the certified program.** For a lane (`hL`)
of the circuit `checkedPath_run` is about (its hypotheses `slots`, `ran`, `hc`: computations
`solana-lift-path` evaluates), every witness satisfying the lane on public words `pub`
followed by `1` (`hsat`, the proof system's verifier) gives the run `checkedPath_run`
describes from `pub`. The coprocessors' proofs discharge `hreq` (`ReqsHold`). The receiver
discharges `hsize`, `hknown`, `hbud` and `hin` from its
input `b`: on the runtime's serialized buffer of an instruction of `checkedShape`, `checked_shape`
(`SolanaLift.Path.ShapeRun`) gives its size and shape bytes; `hin` says the first public words
are the path's atoms read from `b` (`shape_lowerPath_run` is the same statement on that buffer). -/
theorem checkedLane_run {elf : ByteArray} (c : CheckedCertificate elf)
    (slots : c.prog.insns.size = c.prog.numSlots) {final : St} {rest : List Bool}
    {conds : List Cond} (ran : checkedRun c = .ok (.exit final, rest, conds))
    {circ : SlabCircuit} (hc : pathCircuit? (runSpec (checkedCtx c) final conds) = some circ)
    {L : SlabCircuit} (hL : IsLane circ L)
    {pub : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : L.Sat (pub ++ [1#64]) w)
    {b : ByteArray} (cu : Int64) (r2 : UInt64) (hsize : b.size = checkedSize)
    (hknown : ∀ j v, lookup checkedKnown j = some v → b.get! j = v)
    (hbud : (checkedBudget : Int) ≤ cu.toInt)
    (hin : AtomsHold pub (envOf c.prog b r2) (runSpec (checkedCtx c) final conds).atoms)
    (hreq : ReqsHold {} pub (runSpec (checkedCtx c) final conds)) :
    ∃ out k, (∀ F, runFuel c.prog (SvmSyscalls.solanaBuiltinSyscallHandler (.ofProgram c.prog)) (k + F)
        (scenarioVm c.image c.prog b cu r2) = .halt .ok out) ∧
      out.regs[0]!.toBitVec = ((runSpec (checkedCtx c) final conds).outputs pub).getD 0 0#64 ∧
      out.cu.toInt = cu.toInt - final.used ∧
      out.mem.input.data.size = checkedSize ∧
      (∀ k, k < (writes final).length → ∀ i, i < ((writes final).getD k (0, .b1)).2.bytes.toNat →
        ((writes final).getD k (0, .b1)).1 + i < checkedSize →
        (out.mem.input.data.get! (((writes final).getD k (0, .b1)).1 + i)).toBitVec =
          (((runSpec (checkedCtx c) final conds).outputs pub).getD (k + 1) 0#64).extractLsb'
            (8 * i) 8) ∧
      (∀ j, j < checkedSize → (∀ p ∈ writes final, ¬ (p.1 ≤ j ∧ j < p.1 + p.2.bytes.toNat)) →
        out.mem.input.data.get! j = b.get! j) := by
  obtain ⟨pub', w', hp, hs⟩ := hL.sound hsat
  obtain ⟨rfl, -⟩ := List.append_inj' hp rfl
  exact checkedPath_run c slots ran hc hs cu r2 hsize hknown hbud hin hreq

/-! ## What `solana-lift-path` writes -/

/-- The words of `c`'s multiplication rows: elimination keeps them, so each multiplication row of
the eliminated lane is on four bare words, as a lane's multiplier (`IntMulCo::strided`) reads them. -/
def mulKeep (c : SlabCircuit) : List Nat := c.mulRows.flatMap mulWords

/-- The eliminated lane of `c`, when elimination succeeds and leaves no calls. -/
def laneElim (c : SlabCircuit) : Option (SlabCircuit × Array Nat) :=
  match Dsig.Compiler.SlabLinElim.elimCompact (mulKeep c) ⟨withOne c, []⟩ with
  | some (⟨L, []⟩, kept) => some (L, kept)
  | _ => none

theorem laneElim_isLane {c L : SlabCircuit} {kept : Array Nat}
    (h : laneElim c = some (L, kept)) : IsLane c L := by
  unfold laneElim at h
  split at h
  · rename_i L' kept' he
    cases h
    exact IsLane.elim he
  · cases h

/-- The roles `circuit-ir`'s lanes pass gives the words of an eliminated lane `L`
(`SlabLinElim.findRoles`), except that the held word (the last public word, pinned to 1 by
`withOne`) stays a lane word: the lane links compare each record's first word with it, so a
lane form without it would have no links binding its published words. -/
def heldRoles (L : SlabCircuit) : Dsig.Compiler.SlabLinElim.Roles :=
  (Dsig.Compiler.SlabLinElim.findRoles ⟨L, []⟩).set! (L.pubIoWords.getLastD 0) none

/-- The lane form of a path circuit, `circuit-ir`'s recipe on its eliminated lane (`laneElim`):
port positions pinned to a constant and words no row reads stop being words
(`SlabLinElim.lanes` with `heldRoles`), and word `k` of the lane form is word `kept[k]` of
`withOne c`. -/
def laneForm (c : SlabCircuit) :
    Option (Dsig.Compiler.SlabCall.Circuit × List Dsig.Compiler.SlabLinElim.PortForm × Array Nat) :=
  match laneElim c with
  | some (L, kept) =>
    (Dsig.Compiler.SlabLinElim.lanes (heldRoles L) ⟨L, []⟩).map
      fun (c3, forms, k3) => (c3, forms, k3.map fun k => kept.getD k 0)
  | none => none

/-- **A satisfied lane form is a satisfied path circuit.** A witness `w` of the lane form
(`hs`) and free values `f` whose port forms evaluate to the public words `pub` followed by `1`
(`hp`) give a witness of `c` on `pub`. Who discharges `h`: the emitter, which writes the lane
form only when `laneForm` returns it. -/
theorem laneForm_sound {c : SlabCircuit} {c3 : Dsig.Compiler.SlabCall.Circuit}
    {forms : List Dsig.Compiler.SlabLinElim.PortForm} {kept : Array Nat}
    (h : laneForm c = some (c3, forms, kept)) {w f : Nat → BitVec 64} (hs : c3.Sat [] w)
    {pub : List (BitVec 64)} (hp : forms.map (·.eval w f) = pub ++ [1#64]) :
    ∃ w', c.Sat pub w' := by
  unfold laneForm at h
  split at h
  · rename_i L kept0 he
    cases hl : Dsig.Compiler.SlabLinElim.lanes (heldRoles L) ⟨L, []⟩ with
    | none => rw [hl] at h; cases h
    | some q =>
      obtain ⟨c3', forms', k3⟩ := q
      rw [hl] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      have h1 := Dsig.Compiler.SlabLinElim.lanes_sound hl w f hs (pub ++ [1#64]) hp.symm
      have h2 := (Dsig.Compiler.SlabCall.Circuit.sat_base L _ _).1 h1
      obtain ⟨pub', w', hp', hc⟩ := (laneElim_isLane he).sound h2
      obtain ⟨rfl, -⟩ := List.append_inj' hp' rfl
      exact ⟨w', hc⟩
  · cases h

/-- The bytes of a lane: the circuit (`SLBC`) and its definitions from its atom words (`SLRN`,
input `k` the word of atom `k`, taking the `k`-th value the prover is given). -/
def laneBytes (L : SlabCircuit) (atoms : Nat) : ByteArray × ByteArray :=
  (encodeSlabCircuitSlbc L,
    encodeRun ⟨L, []⟩ ((laneInputs L atoms).zip (List.range atoms)) (laneDefs L atoms))

end SolanaLift.Path
