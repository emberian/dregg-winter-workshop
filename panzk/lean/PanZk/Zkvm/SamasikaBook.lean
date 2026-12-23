-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.Sound
import PanZk.Zkvm.Samasika.ForkCert
import PanZk.Zkvm.SolanaSquaredBook.BatchSpan

/-!
# Samasika blocks as proofs, and their spans

* `SamasikaBook.Window`, `Clock`, `Threshold`, `Path`: the arithmetic of a step in words, each fragment proved to be the consensus
  specification's function (`Samasika.stepDensity`, `Samasika.thresholdValue`).
* `SamasikaBook.Program`, `Regions`, `Sound`: the book of one block, and what an accepted proof of it says.
* Here: spans. `Span` is a chain of blocks between two header roots, each a `OneBlock` whose two ledger roots are related by `R`: a run
  of the ledger's own book (`Ledgers`), or whatever a node checks of what its headers name. `samasikaSpan_fold_sound`: two spans that meet at a root are one span, of both their blocks, and the last header says
  what replaying all of them says. `Span.ledger`: the ledger between its ends is one run of the ledger's book.
* `Blocks.recorded`, `Blocks.follows`: the boundary records of a span's blocks were hashed onto the first header's, and a span from the
  genesis block ends in a tip that `Samasika.ForkCert`'s theorems are about: where two such tips forked can be shown from their headers.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- What joins the ledger roots of two headers, and what it leaves. -/
abbrev Joins := Dg → Dg → Left → Prop

/-- The runs of the ledger's own book, for the instance `inst`. -/
def Ledgers (H : Comp) (Q : Asked) (inst : Dg) : Joins := fun a b x => BookStep H Q a inst b x

variable (H : Comp) (Q : Asked)

/-- `h'` is the header after `h`, whose root is `pre`, by the block `b`, and `R` joins their ledgers. -/
structure Next (R : Joins) (pre : Dg) (h h' : Head) (b : Block) (x : Left) : Prop where
  later : h.summary.globalSlot < b.slot
  summary : h'.summary = step ssqParams H h.summary b
  parent : b.parentHash = pre
  won : ∃ slot : Word, slot.toNat = b.slot ∧ Won H Q h'.seed h'.stakes slot b.vrfOut
  ledger : R h.ledger h'.ledger x
  filed : Filed H Q pre h b.slot

/-- From the header `h` under `pre` by the blocks `bs` to `h'` under `post`; `x` is what joining the ledgers leaves. -/
inductive Blocks (R : Joins) : Dg → Head → List Block → Left → Dg → Head → Prop where
  | one {pre post : Dg} {h h' : Head} {b : Block} {x : Left} (a : Opens H Q h pre) (c : Opens H Q h' post) (n : Next H Q R pre h h' b x) :
      Blocks R pre h [b] x post h'
  | more {pre mid post : Dg} {h m h' : Head} {b : Block} {bs : List Block} {x y : Left} (a : Opens H Q h pre) (n : Next H Q R pre h m b x)
      (rest : Blocks R mid m bs y post h') : Blocks R pre h (b :: bs) (x.add y) post h'

/-- The blocks `bs` take the header root `pre` to `post`. -/
def Span (R : Joins) (pre : Dg) (bs : List Block) (x : Left) (post : Dg) : Prop := ∃ h h', Blocks H Q R pre h bs x post h'

variable {H Q}

theorem Opens.unique (nb : ¬ Broken H Q) {a b : Head} {r : Dg} (h : Opens H Q a r) (h' : Opens H Q b r) : a = b :=
  Head.blocks_inj (chain_eq nb h.1 h'.1 (h.2.trans h'.2.symm))

/-- **A proof of a block, and what joins the two ledger roots it names, are a span of one block.** -/
theorem OneBlock.span {R : Joins} {pre post : Dg} {outs : List Word} (h : OneBlock H Q pre post outs)
    (run : ∀ before after : Dg, outs.drop 5 = before.words ++ after.words → ∃ x, R before after x) :
    ∃ (b : Block) (x : Left), Span H Q R pre [b] x post := by
  obtain ⟨a, b, slot, stakes, oa, ob, lt, e, won, fl, eo⟩ := h
  obtain ⟨x, step_⟩ := run a.ledger b.ledger (by
    rw [eo]; unfold takenOf
    split <;> rfl)
  exact ⟨⟨slot.toNat, b.vrf, pre, stakes⟩, x, a, b, .one oa ob ⟨lt, e, rfl, ⟨slot, rfl, won⟩, step_, fl⟩⟩

variable {R : Joins} {inst pre mid post : Dg} {h h' m m' : Head} {bs bs' : List Block} {x y : Left}

theorem Blocks.first (s : Blocks H Q R pre h bs x post h') : Opens H Q h pre := by cases s <;> assumption

theorem Blocks.last (s : Blocks H Q R pre h bs x post h') : Opens H Q h' post := by
  induction s with
  | one _ c _ => exact c
  | more _ _ _ ih => exact ih

theorem Blocks.replays (s : Blocks H Q R pre h bs x post h') :
    h'.summary = replay ssqParams H h.summary bs ∧ Ascending h.summary.globalSlot bs := by
  induction s with
  | one _ _ n => exact ⟨n.summary, n.later, trivial⟩
  | more _ n _ ih =>
    refine ⟨?_, n.later, ?_⟩
    · rw [ih.1, n.summary]; rfl
    · have := ih.2; rw [n.summary] at this; exact this

theorem Blocks.append (nb : ¬ Broken H Q) (s : Blocks H Q R pre h bs x mid m) (t : Blocks H Q R mid m' bs' y post h') :
    Blocks H Q R pre h (bs ++ bs') (x.add y) post h' := by
  induction s with
  | one a c n =>
    obtain rfl := c.unique nb t.first
    exact .more a n t
  | more a n _ ih =>
    rw [Left.add_assoc]
    exact .more a n (ih t)

theorem Blocks.runs (nb : ¬ Broken H Q) (s : Blocks H Q (Ledgers H Q inst) pre h bs x post h') : BookStep H Q h.ledger inst h'.ledger x := by
  induction s with
  | one _ _ n => exact n.ledger
  | more _ n _ ih => exact BookStep.trans nb n.ledger ih

/-- **The ledger between a span's ends is one run of its book**, which leaves what the blocks' runs leave. -/
theorem Span.ledger (nb : ¬ Broken H Q) (s : Span H Q (Ledgers H Q inst) pre bs x post) :
    ∃ a b : Head, Opens H Q a pre ∧ Opens H Q b post ∧ BookStep H Q a.ledger inst b.ledger x := by
  obtain ⟨a, b, s⟩ := s
  exact ⟨a, b, s.first, s.last, s.runs nb⟩

/-! ## What replaying keeps -/

theorem replay_length (p : Params) (mix : Dg → Dg → Dg) : ∀ (l : List Block) (s : SamasikaSummary),
    (replay p mix s l).chainLength = s.chainLength + l.length
  | [], _ => rfl
  | b :: l, s => by
    show (replay p mix (step p mix s b) l).chainLength = _
    rw [replay_length p mix l, List.length_cons]
    show s.chainLength + 1 + _ = _
    omega

theorem step_density_le (p : Params) (mix : Dg → Dg → Dg) (s : SamasikaSummary) (b : Block) :
    (step p mix s b).minWindowDensity ≤ s.minWindowDensity := by
  show projectedMin p s _ ≤ _
  unfold projectedMin
  dsimp only
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

theorem replay_density_le (p : Params) (mix : Dg → Dg → Dg) : ∀ (l : List Block) (s : SamasikaSummary),
    (replay p mix s l).minWindowDensity ≤ s.minWindowDensity
  | [], _ => Nat.le_refl _
  | b :: l, s => Nat.le_trans (replay_density_le p mix l (step p mix s b)) (step_density_le p mix s b)

/-- **Two adjacent spans are one.** For spans `pre → mid` and `mid → post`: they are a span `pre → post` of the blocks of both, and with
the headers under the three roots, the last says what replaying every block on the first says. So the chain's length grows by the
number of blocks, and its minimum window density is the one of the whole history and never above the density in the middle. -/
theorem samasikaSpan_fold_sound (nb : ¬ Broken H Q) (s : Span H Q R pre bs x mid) (t : Span H Q R mid bs' y post) :
    Span H Q R pre (bs ++ bs') (x.add y) post ∧
    ∃ a m b : Head, Opens H Q a pre ∧ Opens H Q m mid ∧ Opens H Q b post ∧
      m.summary = replay ssqParams H a.summary bs ∧ b.summary = replay ssqParams H a.summary (bs ++ bs') ∧
      Ascending a.summary.globalSlot (bs ++ bs') ∧
      b.summary.chainLength = a.summary.chainLength + bs.length + bs'.length ∧
      b.summary.minWindowDensity ≤ m.summary.minWindowDensity ∧ m.summary.minWindowDensity ≤ a.summary.minWindowDensity := by
  obtain ⟨a, m, s⟩ := s
  obtain ⟨m', b, t⟩ := t
  have all := s.append nb t
  obtain rfl := s.last.unique nb t.first
  refine ⟨⟨a, b, all⟩, a, m, b, s.first, s.last, t.last, s.replays.1, all.replays.1, all.replays.2, ?_, ?_, ?_⟩
  · rw [all.replays.1, replay_length, List.length_append, Nat.add_assoc]
  · rw [t.replays.1]; exact replay_density_le _ _ _ _
  · rw [s.replays.1]; exact replay_density_le _ _ _ _

/-! ## The boundary records of a span -/

theorem leaf_head (pre : Dg) (h : Head) :
    boundaryLeaf H pre h.summary.chainLength h.summary.globalSlot = H pre ⟨h.clock.a, h.clock.b, 0#64, 0#64⟩ := by
  simp [boundaryLeaf, Head.summary]

/-- What one block adds to the records, and to the header's chain of them. -/
theorem Next.records {b : Block} (n : Next H Q R pre h m b x) (rest : List Block) :
    recordsFrom ssqParams h.summary.chainLength h.summary.globalSlot (b :: rest) =
      (if ssqParams.subWindow h.summary.globalSlot < ssqParams.subWindow b.slot then
        [⟨pre, h.summary.chainLength, h.summary.globalSlot⟩] else []) ++
        recordsFrom ssqParams m.summary.chainLength m.summary.globalSlot rest := by
  have len : m.summary.chainLength = h.summary.chainLength + 1 := by rw [n.summary]; rfl
  have slot : m.summary.globalSlot = b.slot := by rw [n.summary]; rfl
  rw [recordsFrom, len, slot, n.parent]
  split <;> rfl

theorem Next.chained {b : Block} (n : Next H Q R pre h m b x) :
    m.summary.boundaries = chainFrom H h.summary.boundaries
      ((if ssqParams.subWindow h.summary.globalSlot < ssqParams.subWindow b.slot then
        [(⟨pre, h.summary.chainLength, h.summary.globalSlot⟩ : Record)] else []).map (Record.leaf H)) := by
  have e : m.summary.boundaries = if ssqParams.passes h.summary b.slot then
      H h.summary.boundaries (boundaryLeaf H b.parentHash h.summary.chainLength h.summary.globalSlot)
    else h.summary.boundaries := by rw [n.summary]; rfl
  rw [e, n.parent]
  by_cases k : ssqParams.subWindow h.summary.globalSlot < ssqParams.subWindow b.slot
  · simp [k, Params.passes, chainFrom, Record.leaf]
  · simp [k, Params.passes, chainFrom]

theorem Next.asked {b : Block} (n : Next H Q R pre h m b x) :
    ChainIn H Q h.summary.boundaries ((if ssqParams.subWindow h.summary.globalSlot < ssqParams.subWindow b.slot then
        [(⟨pre, h.summary.chainLength, h.summary.globalSlot⟩ : Record)] else []).map (Record.leaf H)) ∧
      ∀ r ∈ (if ssqParams.subWindow h.summary.globalSlot < ssqParams.subWindow b.slot then
        [(⟨pre, h.summary.chainLength, h.summary.globalSlot⟩ : Record)] else []), Q r.name r.block := by
  by_cases k : ssqParams.subWindow h.summary.globalSlot < ssqParams.subWindow b.slot
  · obtain ⟨q₁, q₂⟩ := n.filed k
    have b₁ : (⟨pre, h.summary.chainLength, h.summary.globalSlot⟩ : Record).block = ⟨h.clock.a, h.clock.b, 0#64, 0#64⟩ := by
      simp [Record.block, Head.summary]
    have l₁ : (⟨pre, h.summary.chainLength, h.summary.globalSlot⟩ : Record).leaf H = H pre ⟨h.clock.a, h.clock.b, 0#64, 0#64⟩ :=
      leaf_head pre h
    rw [ite_eq_left k]
    refine ⟨?_, fun r hr => ?_⟩
    · simp only [List.map_cons, List.map_nil, ChainIn, l₁, and_true]; exact q₂
    · rw [List.mem_singleton.mp hr, b₁]; exact q₁
  · rw [ite_eq_right k]
    exact ⟨trivial, fun r hr => by simp at hr⟩

/-- **A span's blocks hashed their records.** The records its blocks add are chained onto the first header's, by blocks that were
asked. -/
theorem Blocks.recorded (s : Blocks H Q R pre h bs x post h') :
    ChainIn H Q h.summary.boundaries
        ((recordsFrom ssqParams h.summary.chainLength h.summary.globalSlot bs).map (Record.leaf H)) ∧
      ∀ r ∈ recordsFrom ssqParams h.summary.chainLength h.summary.globalSlot bs, Q r.name r.block := by
  induction s with
  | one _ _ n =>
    have := n.asked
    rw [n.records []]
    simpa [recordsFrom] using this
  | more _ n _ ih =>
    obtain ⟨c₁, q₁⟩ := n.asked
    obtain ⟨c₂, q₂⟩ := ih
    rw [n.records, List.map_append]
    refine ⟨ChainIn.append.2 ⟨c₁, ?_⟩, fun r hr => (List.mem_append.mp hr).elim (q₁ r) (q₂ r)⟩
    rw [← n.chained]; exact c₂

/-- **A span from the genesis block ends in a tip whose fork from another can be shown.** Its last header's summary, under the
header's root, follows the span's blocks: every theorem of `Samasika.ForkCert` holds of two such tips. -/
theorem Blocks.follows {seed stakes hash : Dg} (s : Blocks H Q R pre h bs x post h')
    (g : h.summary = genesis ssqParams seed stakes hash) : Follows ssqParams H Q seed stakes hash bs ⟨h'.summary, post⟩ := by
  obtain ⟨rep, asc⟩ := s.replays
  obtain ⟨c, q⟩ := s.recorded
  rw [g] at rep asc c q
  exact ⟨rep, asc, Bool.and_eq_true_iff.mpr ⟨decide_eq_true h'.clock.a.isLt, decide_eq_true h'.clock.b.isLt⟩, c, q⟩

/-! ## A chain

Under a compression function small enough to compute with, one producer holds the whole table and makes two blocks: the statements above
are of something. -/

namespace Example

def mixH : Comp := fun a b => ⟨a.a + b.a >>> 8 + 1#64, a.b + b.b, a.c + 3#64 * b.c, a.d + b.d⟩
def all : Asked := fun _ _ => True

theorem asked : ∀ (l : List Dg) (x : Dg), ChainIn mixH all x l
  | [], _ => trivial
  | _ :: l, _ => ⟨trivial, asked l _⟩

def key : Dg := ⟨11#64, 0#64, 0#64, 0#64⟩
/-- The root over a leaf at place `0` among empty places. -/
def over : Nat → Dg → Dg
  | 0, v => v
  | n + 1, v => over n (mixH v Dg.zero)

theorem over_path : ∀ (n : Nat) (v : Dg), Path mixH all (List.replicate n Dg.zero) 0 v (over n v)
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, _ => ⟨trivial, over_path n _⟩

def table : Dg := over stakeDepth (stakeLeaf mixH (vrfPk mixH key) 1#64)
def stakes : Dg := stakesOf mixH table 1#64

theorem draws (seed : Dg) (slot : Word) (h : wins (vrfOut mixH key seed slot) 1 1 = true) :
    Won mixH all seed stakes slot (vrfOut mixH key seed slot) :=
  ⟨_, 0, 1#64, 1#64, ⟨key, trivial, rfl, trivial, trivial, rfl⟩, ⟨table, trivial, ⟨_, by simp, over_path _ _⟩, trivial, rfl⟩, h⟩

def h₀ : Head :=
  ⟨⟨1#64, 0#64, 0#64, 0#64⟩, ⟨1#64, 0#64, 0#64, 163840#64⟩, Dg.zero, Dg.zero, stakes, stakes, Dg.zero, Dg.zero, Dg.zero, Dg.zero, Dg.zero⟩
def r₀ : Dg := chain mixH h₀.blocks
def out₁ : Dg := vrfOut mixH key Dg.zero 1#64
def h₁ : Head :=
  ⟨⟨2#64, 1#64, 0#64, 1#64⟩, ⟨2#64, 0#64, 0#64, 163840#64⟩, Dg.zero, mixH Dg.zero out₁, stakes, stakes, Dg.zero, r₀, out₁, Dg.zero,
    Dg.zero⟩
def r₁ : Dg := chain mixH h₁.blocks
def out₂ : Dg := vrfOut mixH key Dg.zero 16385#64
/-- In the next sub-window, so the counts move, and the header before it is recorded. -/
def h₂ : Head :=
  ⟨⟨3#64, 16385#64, 0#64, 16385#64⟩, ⟨0x20001#64, 0#64, 0#64, 163840#64⟩, Dg.zero, mixH (mixH Dg.zero out₁) out₂, stakes, stakes, Dg.zero, r₁, out₂, Dg.zero,
    mixH Dg.zero (mixH r₁ ⟨2#64, 1#64, 0#64, 0#64⟩)⟩
def r₂ : Dg := chain mixH h₂.blocks

theorem first_block : OneBlock mixH all r₀ r₁ (takenOf h₀ h₁ Dg.zero ++ (h₀.ledger.words ++ h₁.ledger.words)) :=
  ⟨h₀, h₁, 1#64, Dg.zero, ⟨asked _ _, rfl⟩, ⟨asked _ _, rfl⟩, by decide, by decide +kernel, draws _ _ (by decide +kernel),
    fun _ => ⟨trivial, trivial⟩, rfl⟩

theorem second_block : OneBlock mixH all r₁ r₂ (takenOf h₁ h₂ Dg.zero ++ (h₁.ledger.words ++ h₂.ledger.words)) :=
  ⟨h₁, h₂, 16385#64, Dg.zero, ⟨asked _ _, rfl⟩, ⟨asked _ _, rfl⟩, by decide, by decide +kernel, draws _ _ (by decide +kernel),
    fun _ => ⟨trivial, trivial⟩, rfl⟩

/-- Two blocks, as one span. -/
theorem a_span : Span mixH all (fun _ _ _ => True) r₀ [⟨1, out₁, r₀, Dg.zero⟩, ⟨16385, out₂, r₁, Dg.zero⟩] (({} : Left).add {}) r₂ :=
  ⟨h₀, h₂, .more ⟨asked _ _, rfl⟩ ⟨by decide, by decide +kernel, rfl, ⟨1#64, rfl, draws _ _ (by decide +kernel)⟩, trivial,
      fun _ => ⟨trivial, trivial⟩⟩
    (.one ⟨asked _ _, rfl⟩ ⟨asked _ _, rfl⟩ ⟨by decide, by decide +kernel, rfl, ⟨16385#64, rfl, draws _ _ (by decide +kernel)⟩, trivial,
      fun _ => ⟨trivial, trivial⟩⟩)⟩

/-- The span's tip follows its two blocks from the first header, were that the genesis block's: its one record is the first block's. -/
theorem a_record : recordsFrom ssqParams h₀.summary.chainLength h₀.summary.globalSlot
    [⟨1, out₁, r₀, Dg.zero⟩, ⟨16385, out₂, r₁, Dg.zero⟩] = [⟨r₁, 2, 1⟩] := by decide +kernel

end Example

#assert_std_axioms OneBlock.span Span.ledger samasikaSpan_fold_sound Blocks.recorded Blocks.follows Example.first_block
  Example.second_block Example.a_span Example.a_record

end PanZk.Zkvm.Samasika.Book
