-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Sound

/-!
# From the receiver's lookups to the ordered frames

`dsig_slab::rv_cfg` puts no order on the lanes. Its state link is a lookup in one direction:
the root record and every enabled continuation is the entry tuple of some enabled lane. Its
halt link compares a halting lane with one terminal record. Each port of a lane is a lookup
into a table (text, ROM, the memory history, the private input, the public output), fired by
bit 0 of the port's enable word.

`CfgReceived` states those facts of the enabled lanes as an unordered list. A port's lookup is
asked only of an enable word that is one, so nothing here depends on the other values of an
enable word. `cfgProofValid_of_received` follows the continuations from the root: by
`r_step_sound` and `superblock_compile_sound` every region's rows advance the step word by one
without wrapping and set exactly one of the continuation and halt words, so the walk meets no
lane twice and ends at a lane that halts. Those lanes, in that order, are the frames of
`CfgProofValid`, and `cfgReceived_halts_sound` is the run.

Conversely, `cfgReceived_of_ordered` supplies the lookup obligations for any permutation of
a checked frame sequence, including the exclusive choice of continuation or halt.

Enabled lanes off the walk take no part in the statement. Each of their ports is a lookup into
a table that the walk's lanes are checked against by themselves, and the memory history is one
list whose prefix the walk consumes in order. So neither the receiver's stamp and order tables
nor the private terminal step of its halt record is a premise here.
-/

namespace RvLift.Cfg
open RvLift.Isa RvLift.Run
set_option autoImplicit false

/-- The rows of a lane's region and its five kinds of lookups. `table` is the whole private
input table, whose prefix of the root's length is the input. -/
def LaneLinked (book : CfgBook) (memOps : List Arx.PW) (table output : List UInt8)
    (p : Nat × Array Word) : Prop :=
  ∃ (hIdx : p.1 < book.nets.size),
    let g := book.nets[p.1]'hIdx
    let v := fun i => p.2[i]!
    p.2.size = g.size ∧
    v 0 = 1#64 ∧
    g.circuit.Sat [] v ∧
    TextPortsOk book v g.text.toList ∧
    RomPortsOk book.elf v g.rom.toList ∧
    MemPortsOk memOps v g.mem.toList ∧
    InPortsOk table v g.ins.toList ∧
    OutPortsOk output v g.outs.toList

/-- What the receiver's links establish of the enabled lanes, in no order: one memory history
valid for the image; the root record (entry, stack pointer, zero cursors, the private input
length) is the entry of an enabled lane; a continuation whose enable is one is the entry of an
enabled lane; a lane whose halt word is one has written the whole public output and exits
zero; every lane satisfies its region with its lookups. -/
def CfgReceived (book : CfgBook) (input output : List UInt8)
    (lanes : List (Nat × Array Word)) : Prop :=
  ∃ (memOps : List Arx.PW) (padding : List UInt8),
    Arx.PortValid book.elf memOps ∧
    input.length < 2 ^ 64 ∧
    (∃ p ∈ lanes, ∀ j < 39, p.2[j]! = (initial book.elf input.length)[j]!) ∧
    (∀ p ∈ lanes, p.2[39]! = 1#64 → ∃ q ∈ lanes, ∀ j < 39, q.2[j]! = p.2[39 + j]!) ∧
    (∀ p ∈ lanes, p.2[80]! = 1#64 → (p.2[75]!).toNat = output.length ∧ p.2[79]! = 0#64) ∧
    ∀ p ∈ lanes, LaneLinked book memOps (input ++ padding) output p

/-- An enable word of two asks nothing of the memory history, as the link, which reads bit
zero of the word, asks nothing of it. -/
theorem memPortsOk_of_even_enable : MemPortsOk [] (fun _ => 2#64) [[0, 1, 2, 3, 4]] := by
  intro p hp
  rcases List.mem_singleton.1 hp with rfl
  intro h; exact absurd h (by decide)

private theorem net_cases (e : Elf) {i : Nat} (h : i < (partitionElf e).nets.size) :
    (∃ b ∈ (blocksOf e.entry.toBitVec (textOf e)).toList,
      (partitionElf e).nets[i]'h = b.compile) ∨
    (partitionElf e).nets[i]'h = R_step := by
  have key : ∀ (xs : Array Net) (x : Net) (j : Nat) (h' : j < (xs.push x).size),
      (∃ y ∈ xs.toList, (xs.push x)[j]'h' = y) ∨ (xs.push x)[j]'h' = x := by
    intro xs x j h'
    by_cases hlt : j < xs.size
    · exact .inl ⟨xs[j], Array.mem_toList_iff.mpr (Array.getElem_mem hlt),
        Array.getElem_push_lt hlt⟩
    · have hj : j = xs.size := by
        simp only [Array.size_push] at h'
        omega
      subst hj
      exact .inr Array.getElem_push_eq
  rcases key ((blocksOf e.entry.toBitVec (textOf e)).map Superblock.compile) R_step i h with
    ⟨y, hy, hEq⟩ | hEq
  · rw [Array.toList_map] at hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact .inl ⟨b, hb, hEq⟩
  · exact .inr hEq

private theorem superblock_shape {e : Elf} {b : Superblock} {memOps : List Arx.PW}
    {v : Nat → Word}
    (he : e.imageOk = true)
    (hb : b ∈ (blocksOf e.entry.toBitVec (textOf e)).toList)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps)
    (hsat : b.compile.circuit.Sat [] v)
    (hen : v Gate.en = 1#64)
    (hRom : RomPortsOk e v b.compile.rom.toList)
    (hMem : MemPortsOk memOps v b.compile.mem.toList)
    (hc_le : (v 34).toNat ≤ memOps.length) :
    v 39 = 1#64 ∧ v 80 = 0#64 ∧ (v 72).toNat = (v 33).toNat + 1 ∧
      (v 73).toNat ≤ memOps.length ∧ v 77 = v 38 := by
  let sDummy : State :=
    ⟨v 1, fun r => v (Gate.reg r.val),
     Arx.portMem e.imageByte (memOps.take (v 34).toNat), [], [], .running⟩
  have h := superblock_compile_sound he hb hrun hsat hen hRom hMem hc_le (s := sDummy)
    rfl rfl (fun r hr0 => by simp [sDummy, State.reg, hr0]) rfl
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

/-- An enabled lane whose memory cursor lies within the history either continues or halts,
never both, and its continuation carries the next step, a cursor within the history and the
same input length. -/
private theorem lane_shape {e : Elf} {memOps : List Arx.PW} {input output padding : List UInt8}
    {p : Nat × Array Word}
    (he : e.imageOk = true)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps)
    (hp : LaneLinked (partitionElf e) memOps (input ++ padding) output p)
    (hc : (p.2[34]!).toNat ≤ memOps.length)
    (hn : (p.2[38]!).toNat = input.length) :
    (p.2[72]!).toNat = (p.2[33]!).toNat + 1 ∧
    (p.2[73]!).toNat ≤ memOps.length ∧
    p.2[77]! = p.2[38]! ∧
    ((p.2[39]! = 1#64 ∧ p.2[80]! = 0#64) ∨ (p.2[39]! = 0#64 ∧ p.2[80]! = 1#64)) := by
  obtain ⟨hIdx, _, hen, hsat, hText, hRom, hMem, hIn, hOut⟩ := hp
  rcases net_cases e hIdx with ⟨b, hb, hNet⟩ | hNet
  · rw [hNet] at hsat hRom hMem
    obtain ⟨h39, h80, h72, h73, h77⟩ :=
      superblock_shape (v := fun i => p.2[i]!) he hb hrun hsat hen hRom hMem hc
    exact ⟨h72, h73, h77, .inl ⟨h39, h80⟩⟩
  · rw [hNet] at hsat hText hRom hMem hIn hOut
    obtain ⟨h72, h73, h77, _, _, _, _, hCases⟩ :=
      r_step_sound (v := fun i => p.2[i]!) (book := partitionElf e) (input := input)
        (padding := padding) he ⟨rfl, rfl⟩ hrun hsat hen hText hRom hMem hIn hOut hc hn
    refine ⟨h72, h73, h77, ?_⟩
    rcases hCases with ⟨_, _, h39, h80, _⟩ | ⟨_, _, hEc⟩
    · exact .inl ⟨h39, h80⟩
    · rcases hEc with ⟨_, _, h80, h39, _⟩ | ⟨_, _, h80, h39, _⟩ | ⟨_, _, h80, h39, _⟩ |
        ⟨_, _, h80, h39, _⟩
      · exact .inr ⟨h39, h80⟩
      · exact .inl ⟨h39, h80⟩
      · exact .inl ⟨h39, h80⟩
      · exact .inl ⟨h39, h80⟩

/-- `rest` continues `p`: each lane's continuation is enabled and is the next lane's entry. -/
private def Follows (p : Nat × Array Word) : List (Nat × Array Word) → Prop
  | [] => True
  | q :: rest => (p.2[39]! = 1#64 ∧ ∀ j < 39, q.2[j]! = p.2[39 + j]!) ∧ Follows q rest

private def lastOf (p : Nat × Array Word) : List (Nat × Array Word) → Nat × Array Word
  | [] => p
  | q :: rest => lastOf q rest

private theorem getLast_eq_lastOf (p : Nat × Array Word) (rest : List (Nat × Array Word)) :
    (p :: rest).getLast (List.cons_ne_nil _ _) = lastOf p rest := by
  induction rest generalizing p with
  | nil => rfl
  | cons q rest ih =>
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact ih q

private theorem lastOf_mem (p : Nat × Array Word) (rest : List (Nat × Array Word)) :
    lastOf p rest ∈ p :: rest := by
  induction rest generalizing p with
  | nil => exact List.mem_cons_self
  | cons q rest ih => exact List.mem_cons_of_mem _ (ih q)

private theorem follows_indexed {p : Nat × Array Word} {rest : List (Nat × Array Word)}
    (h : Follows p rest) :
    ∀ (k : Nat) (hk : k + 1 < (p :: rest).length),
      ((p :: rest)[k]'(Nat.lt_of_succ_lt hk)).2[39]! = 1#64 ∧
      ∀ j < 39, ((p :: rest)[k + 1]'hk).2[j]! =
        ((p :: rest)[k]'(Nat.lt_of_succ_lt hk)).2[39 + j]! := by
  induction rest generalizing p with
  | nil =>
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    omega
  | cons q rest ih =>
    intro k hk
    obtain ⟨hl, ht⟩ := h
    cases k with
    | zero => exact hl
    | succ k =>
      exact ih ht k (by simp only [List.length_cons] at hk ⊢; omega)

private theorem follows_of_indexed {p : Nat × Array Word} {rest : List (Nat × Array Word)}
    (h : ∀ (k : Nat) (hk : k + 1 < (p :: rest).length),
      ((p :: rest)[k]'(Nat.lt_of_succ_lt hk)).2[39]! = 1#64 ∧
      ∀ j < 39, ((p :: rest)[k + 1]'hk).2[j]! =
        ((p :: rest)[k]'(Nat.lt_of_succ_lt hk)).2[39 + j]!) :
    Follows p rest := by
  induction rest generalizing p with
  | nil => trivial
  | cons q rest ih =>
    refine ⟨h 0 (by simp), ih (p := q) fun k hk => ?_⟩
    exact h (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)

/-- Propagate the root memory cursor and input length along a checked path.
The row semantics force the two enable words to be complementary. -/
private theorem links_of_follows {e : Elf} {ops : List Arx.PW} {input output padding : List UInt8}
    {p : Nat × Array Word} {rest : List (Nat × Array Word)}
    (he : e.imageOk = true) (hv : Arx.PortRun e.portKey e.imageByte ops)
    (h : Follows p rest)
    (per : ∀ f ∈ p :: rest, LaneLinked (partitionElf e) ops (input ++ padding) output f)
    (hc : (p.2[34]!).toNat ≤ ops.length) (hn : (p.2[38]!).toNat = input.length)
    (ht : (lastOf p rest).2[80]! = 1#64) :
    ∀ f ∈ p :: rest,
      (f.2[39]! = 1#64 ∧ f.2[80]! = 0#64 ∧
        ∃ q ∈ p :: rest, ∀ j < 39, q.2[j]! = f.2[39 + j]!) ∨
      (f.2[39]! = 0#64 ∧ f.2[80]! = 1#64 ∧ f = lastOf p rest) := by
  induction rest generalizing p with
  | nil =>
    intro f hf
    rcases List.mem_singleton.mp hf with rfl
    obtain ⟨_, _, _, shape⟩ := lane_shape he hv (per _ List.mem_cons_self) hc hn
    rcases shape with ⟨_, h80⟩ | ⟨h39, h80⟩
    · exact absurd (h80.symm.trans ht) (by decide)
    · exact .inr ⟨h39, h80, rfl⟩
  | cons q rest ih =>
    obtain ⟨⟨h39, next⟩, tail⟩ := h
    obtain ⟨_, h73, h77, shape⟩ := lane_shape he hv (per _ List.mem_cons_self) hc hn
    have e34 : q.2[34]! = p.2[73]! := next 34 (by decide)
    have e38 : q.2[38]! = p.2[38]! := (next 38 (by decide)).trans h77
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases shape with ⟨_, h80⟩ | ⟨off, _⟩
      · exact .inl ⟨h39, h80, q, List.mem_cons_of_mem _ List.mem_cons_self, next⟩
      · exact absurd (off.symm.trans h39) (by decide)
    · have restLinks := ih (p := q) tail (fun x hx => per _ (List.mem_cons_of_mem _ hx))
        (by rw [e34]; exact h73) (by rw [e38]; exact hn) ht f hf
      rcases restLinks with ⟨on, off, y, hy, link⟩ | stop
      · exact .inl ⟨on, off, y, List.mem_cons_of_mem _ hy, link⟩
      · exact .inr stop

/-- Any permutation of the ordered, checked path meets the receiver's
unordered lookup obligations. Every frame is linked to the same valid
memory and input tables, and exactly one of continuation and halt is set.
No extra check of these two enable words is assumed. -/
theorem cfgReceived_of_ordered {e : Elf} {input output : List UInt8}
    {frames lanes : List (Nat × Array Word)}
    (he : e.imageOk = true) (h : CfgProofValid (partitionElf e) input output frames)
    (hp : lanes.Perm frames) :
    CfgReceived (partitionElf e) input output lanes ∧
      ∃ ops padding, Arx.PortValid e ops ∧ ∀ f ∈ lanes,
        LaneLinked (partitionElf e) ops (input ++ padding) output f ∧
        ((f.2[39]! = 1#64 ∧ f.2[80]! = 0#64) ∨ (f.2[39]! = 0#64 ∧ f.2[80]! = 1#64)) := by
  cases frames with
  | nil => exact False.elim (h.choose rfl)
  | cons p rest =>
    obtain ⟨hne, ops, padding, pv, fit, root, links, halt, out, exitCode, _, rows⟩ := h
    have per : ∀ f ∈ p :: rest, LaneLinked (partitionElf e) ops (input ++ padding) output f := rows
    have h34 : p.2[34]! = 0#64 := (root 34 (by decide)).trans rfl
    have h38 : p.2[38]! = BitVec.ofNat 64 input.length := (root 38 (by decide)).trans rfl
    have hc : (p.2[34]!).toNat ≤ ops.length := by simp [h34]
    have hn : (p.2[38]!).toNat = input.length := by
      rw [h38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    rw [getLast_eq_lastOf] at halt out exitCode
    have walkLinks := links_of_follows he (Arx.portRun_of_valid pv) (follows_of_indexed links)
      per hc hn halt
    refine ⟨⟨ops, padding, pv, fit, ⟨p, hp.mem_iff.mpr List.mem_cons_self, root⟩, ?_, ?_,
      fun f hf => per f (hp.mem_iff.mp hf)⟩, ops, padding, pv, ?_⟩
    · intro f hf on
      rcases walkLinks f (hp.mem_iff.mp hf) with ⟨_, _, q, hq, next⟩ | ⟨off, _⟩
      · exact ⟨q, hp.mem_iff.mpr hq, next⟩
      · exact absurd (off.symm.trans on) (by decide)
    · intro f hf on
      rcases walkLinks f (hp.mem_iff.mp hf) with ⟨_, off, _⟩ | ⟨_, _, last⟩
      · exact absurd (off.symm.trans on) (by decide)
      · rw [last]
        exact ⟨out, exitCode⟩
    · intro f hf
      have mem := hp.mem_iff.mp hf
      refine ⟨per f mem, ?_⟩
      rcases walkLinks f mem with ⟨on, off, _⟩ | ⟨off, on, _⟩
      · exact .inl ⟨on, off⟩
      · exact .inr ⟨off, on⟩

#assert_std_axioms follows_of_indexed links_of_follows cfgReceived_of_ordered

/-- The walk from an enabled lane whose cursor lies within the history: the lanes that follow
it are enabled lanes, the last of them halts, and its step is the first step plus their
number. The fuel is the distance of the step word from `2 ^ 64`. -/
private theorem walk {e : Elf} {memOps : List Arx.PW} {input output padding : List UInt8}
    {lanes : List (Nat × Array Word)}
    (he : e.imageOk = true)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps)
    (hnext : ∀ p ∈ lanes, p.2[39]! = 1#64 → ∃ q ∈ lanes, ∀ j < 39, q.2[j]! = p.2[39 + j]!)
    (hper : ∀ p ∈ lanes, LaneLinked (partitionElf e) memOps (input ++ padding) output p) :
    ∀ (n : Nat) (p : Nat × Array Word), p ∈ lanes →
      (p.2[34]!).toNat ≤ memOps.length → (p.2[38]!).toNat = input.length →
      2 ^ 64 - (p.2[33]!).toNat ≤ n →
      ∃ rest, (∀ f ∈ rest, f ∈ lanes) ∧ Follows p rest ∧
        (lastOf p rest).2[80]! = 1#64 ∧
        ((lastOf p rest).2[33]!).toNat = (p.2[33]!).toNat + rest.length := by
  intro n
  induction n with
  | zero =>
    intro p _ _ _ hfuel
    have hlt := (p.2[33]!).isLt
    omega
  | succ n ih =>
    intro p hp hc hn hfuel
    obtain ⟨h72, h73, h77, hcase⟩ := lane_shape he hrun (hper p hp) hc hn
    rcases hcase with ⟨h39, _⟩ | ⟨_, h80⟩
    · obtain ⟨q, hq, hlink⟩ := hnext p hp h39
      have e33 : q.2[33]! = p.2[72]! := hlink 33 (by decide)
      have e34 : q.2[34]! = p.2[73]! := hlink 34 (by decide)
      have e38 : q.2[38]! = p.2[38]! := (hlink 38 (by decide)).trans h77
      have hq33 : (q.2[33]!).toNat = (p.2[33]!).toNat + 1 := by rw [e33]; exact h72
      have hq34 : (q.2[34]!).toNat ≤ memOps.length := by rw [e34]; exact h73
      have hq38 : (q.2[38]!).toNat = input.length := by rw [e38]; exact hn
      have hqlt := (q.2[33]!).isLt
      obtain ⟨rest, hmem, hfol, hlast, hstep⟩ := ih q hq hq34 hq38 (by omega)
      refine ⟨q :: rest, ?_, ⟨⟨h39, hlink⟩, hfol⟩, hlast, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hq
        · exact hmem f hf
      · show ((lastOf q rest).2[33]!).toNat = (p.2[33]!).toNat + (rest.length + 1)
        omega
    · exact ⟨[], (by intro f hf; cases hf), trivial, h80, rfl⟩

/-- **The receiver's unordered lookups give the ordered frames.** The frames are enabled lanes
of the receiver, the first the root's and each next the lane the state link found for the one
before. -/
theorem cfgProofValid_of_received {e : Elf} {book : CfgBook} {input output : List UInt8}
    {lanes : List (Nat × Array Word)}
    (hOk : book = partitionElf e ∧ e.imageOk = true)
    (h : CfgReceived book input output lanes) :
    ∃ frames, (∀ f ∈ frames, f ∈ lanes) ∧ CfgProofValid book input output frames := by
  obtain ⟨rfl, he⟩ := hOk
  obtain ⟨memOps, padding, hPV, hFit, ⟨p, hp, hroot⟩, hnext, hhalt, hper⟩ := h
  have hrun := Arx.portRun_of_valid hPV
  have h33 : p.2[33]! = 0#64 := (hroot 33 (by decide)).trans rfl
  have h34 : p.2[34]! = 0#64 := (hroot 34 (by decide)).trans rfl
  have h38 : p.2[38]! = BitVec.ofNat 64 input.length := (hroot 38 (by decide)).trans rfl
  have hc : (p.2[34]!).toNat ≤ memOps.length := by simp [h34]
  have hn : (p.2[38]!).toNat = input.length := by
    rw [h38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFit]
  obtain ⟨rest, hmem, hfol, hlast, hstep⟩ :=
    walk he hrun hnext hper (2 ^ 64) p hp hc hn (Nat.sub_le _ _)
  have hin : ∀ f ∈ p :: rest, f ∈ lanes := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hp
    · exact hmem f hf
  obtain ⟨hout, hexit⟩ := hhalt _ (hin _ (lastOf_mem p rest)) hlast
  have hstep0 : ((lastOf p rest).2[33]!).toNat = rest.length := by
    have hz : (p.2[33]!).toNat = 0 := by simp [h33]
    omega
  refine ⟨p :: rest, hin, ?_⟩
  refine ⟨List.cons_ne_nil _ _, memOps, padding, hPV, hFit, hroot, follows_indexed hfol,
    ?_, ?_, ?_, ?_, fun f hf => hper f (hin f hf)⟩
  · rw [getLast_eq_lastOf]; exact hlast
  · rw [getLast_eq_lastOf]; exact hout
  · rw [getLast_eq_lastOf]; exact hexit
  · rw [getLast_eq_lastOf]
    simp only [List.length_cons]
    omega

/-- **Soundness against the receiver.** From what `dsig_slab::rv_cfg` checks of the lanes of a
partitioned image, in no order, the image run on the private input halts with exit code zero
and exactly the public output. -/
theorem cfgReceived_halts_sound {e : Elf} {book : CfgBook} {input output : List UInt8}
    {lanes : List (Nat × Array Word)}
    (hOk : book = partitionElf e ∧ e.imageOk = true)
    (h : CfgReceived book input output lanes) :
    Halts book.elf input output := by
  obtain ⟨frames, _, hv⟩ := cfgProofValid_of_received hOk h
  exact cfgCircuit_halts_sound hOk hv

/-- The same for the book the key command writes: `register` parses the file, which checks
the image, and partitions it. -/
theorem cfgReceived_halts_of_parse {file : ByteArray} {e : Elf} {input output : List UInt8}
    {lanes : List (Nat × Array Word)}
    (hparse : Elf.parse file = .ok e)
    (h : CfgReceived (partitionElf e) input output lanes) :
    Halts e input output :=
  cfgReceived_halts_sound ⟨rfl, Elf.parse_imageOk hparse⟩ h

/-- A lane set with no lane at the root is not received, whatever else holds of it. -/
#tooth cfgReceived_needs_root :
    ∀ (book : CfgBook) (input output : List UInt8), ¬ CfgReceived book input output [] := by
  rintro book input output ⟨_, _, _, _, ⟨p, hp, _⟩, _⟩
  cases hp

#assert_std_axioms
  memPortsOk_of_even_enable
  cfgProofValid_of_received
  cfgReceived_halts_sound
  cfgReceived_halts_of_parse
  cfgReceived_needs_root
end RvLift.Cfg
