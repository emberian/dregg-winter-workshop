-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook
import PanZk.Zkvm.SamasikaBook.SpanSound
import PanZk.Zkvm.Samasika.WindowDensity

/-!
# What a span's proof says of the chain

A reader of a span's proof holds two header roots. Unless the hashed blocks are `Broken`:

* `samasikaSpan_chain`: the header under the root after says what replaying the span's blocks on the header under the root before
  says. So the chain is longer by the number of blocks, every block is later than its parent, and the minimum window density
  is the one of the whole history, never above the one before.
* `samasikaSpans_meet`: two proofs that meet at a root are of one chain, the blocks of the first and then of the second: what
  `samasikaSpan_fold_sound` says of two spans, for proofs of the span's book.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- A run from the header `a` replays its blocks on it. -/
theorem Run.replays (nb : ¬ Broken H Q) : ∀ {k : Nat} {pre t post t' : Dg} {a : Head}, Run H Q k pre t post t' → Opens H Q a pre →
    ∃ (b : Head) (bs : List Block), Opens H Q b post ∧ bs.length = k ∧ b.summary = replay ssqParams H a.summary bs ∧
      Ascending a.summary.globalSlot bs
  | 0, _, _, _, _, a, r, o => by
    obtain ⟨rfl, _⟩ := Run.zero.1 r
    exact ⟨a, [], o, rfl, rfl, trivial⟩
  | k + 1, pre, _, _, _, a, r, o => by
    obtain ⟨mid, h, h', taken, l, _, rest⟩ := Run.succ.1 r
    obtain rfl := Opens.unique nb o l.before
    obtain ⟨b, bs, ob, len, rep, asc⟩ := Run.replays nb rest l.after
    refine ⟨b, ⟨h'.clock.b.toNat, h'.vrf, pre, taken⟩ :: bs, ob, by rw [List.length_cons, len], ?_, l.later, asc⟩
    rw [rep, l.summary]
    rfl

/-- **What a reader of a span's proof knows of the chain.** -/
theorem samasikaSpan_chain (nb : ¬ Broken H Q) {pre post : Dg} {outs : List Word} (s : Spanned H Q pre post outs) :
    ∃ (a b : Head) (bs : List Block), Opens H Q a pre ∧ Opens H Q b post ∧ bs ≠ [] ∧
      b.summary = replay ssqParams H a.summary bs ∧ Ascending a.summary.globalSlot bs ∧
      b.summary.chainLength = a.summary.chainLength + bs.length ∧ b.summary.minWindowDensity ≤ a.summary.minWindowDensity := by
  obtain ⟨k, tape, r, _⟩ := s
  obtain ⟨⟨a, oa⟩, _⟩ := Run.ends r
  obtain ⟨b, bs, ob, len, rep, asc⟩ := Run.replays nb r oa
  refine ⟨a, b, bs, oa, ob, ?_, rep, asc, ?_, ?_⟩
  · intro e
    rw [e] at len
    exact absurd len (by simp)
  · rw [rep, replay_length]
  · rw [rep]; exact replay_density_le _ _ _ _

/-- **Two proofs that meet at a header root are of one chain.** For proofs of spans `pre → mid` and `mid → post`: the header under
`post` says what replaying the blocks of both on the header under `pre` says, the lengths add, and the minimum window density is
never above the one in the middle, nor that above the one before. -/
theorem samasikaSpans_meet (nb : ¬ Broken H Q) {pre mid post : Dg} {o₁ o₂ : List Word} (s : Spanned H Q pre mid o₁)
    (t : Spanned H Q mid post o₂) :
    ∃ (a m b : Head) (bs bs' : List Block), Opens H Q a pre ∧ Opens H Q m mid ∧ Opens H Q b post ∧
      m.summary = replay ssqParams H a.summary bs ∧ b.summary = replay ssqParams H a.summary (bs ++ bs') ∧
      Ascending a.summary.globalSlot (bs ++ bs') ∧
      b.summary.chainLength = a.summary.chainLength + bs.length + bs'.length ∧
      b.summary.minWindowDensity ≤ m.summary.minWindowDensity ∧ m.summary.minWindowDensity ≤ a.summary.minWindowDensity := by
  obtain ⟨k, _, r, _⟩ := s
  obtain ⟨k', _, r', _⟩ := t
  obtain ⟨⟨a, oa⟩, _⟩ := Run.ends r
  obtain ⟨m, bs, om, _, rep, asc⟩ := Run.replays nb r oa
  obtain ⟨b, bs', ob, _, rep', asc'⟩ := Run.replays nb r' om
  refine ⟨a, m, b, bs, bs', oa, om, ob, rep, ?_, ?_, ?_, ?_, ?_⟩
  · rw [replay_append, ← rep]; exact rep'
  · exact (ascending_append (p := ssqParams) (mix := H)).2 ⟨asc, by rw [← rep]; exact asc'⟩
  · rw [rep', replay_length, rep, replay_length]
  · rw [rep']; exact replay_density_le _ _ _ _
  · rw [rep]; exact replay_density_le _ _ _ _

/-! ## A block

Under the small compression function of `Example`, one producer holds the whole table, and a key with a leaf for slot `1` alone. The
statements above are of something. -/

namespace SpanExample

open Example (mixH all asked over over_path)

/-- The secrets of the slot's one-time key, and the key. -/
def xs : List Dg := List.replicate 128 Dg.zero
def w : Dg := keyWots mixH xs wotsChains Dg.zero
/-- The slot's secret. -/
def ρ : Dg := ⟨5#64, 0#64, 0#64, 0#64⟩
/-- The root of a key whose one leaf is at place `1`. -/
def keyRoot : Dg := over 25 (mixH Dg.zero (mixH ρ w))
def table : Dg := over stakeDepth (stakeLeaf mixH (vrfKey mixH keyRoot 0#64) 1#64)
def stakes : Dg := stakesOf mixH table 1#64

def h₀ : Head :=
  ⟨⟨1#64, 0#64, 0#64, 0#64⟩, ⟨1#64, 0#64, 0#64, 163840#64⟩, Dg.zero, Dg.zero, stakes, stakes, Dg.zero, Dg.zero, Dg.zero, Dg.zero, Dg.zero⟩
def r₀ : Dg := chain mixH h₀.blocks
def out : Dg := vrfOut mixH ρ Dg.zero 1#64
def h₁ : Head :=
  ⟨⟨2#64, 1#64, 0#64, 1#64⟩, ⟨2#64, 0#64, 0#64, 163840#64⟩, Dg.zero, mixH Dg.zero out, stakes, stakes, Dg.zero, r₀, out, Dg.zero, Dg.zero⟩
def r₁ : Dg := chain mixH h₁.blocks

/-- A message of 64 digits one and 64 digits two, and the nonce that makes the block's roots hash to it. -/
def msg : Dg := ⟨0x5555555555555555#64, 0x5555555555555555#64, 0xAAAAAAAAAAAAAAAA#64, 0xAAAAAAAAAAAAAAAA#64⟩
def base : Dg := mixH r₀ r₁
def nonce : Dg := ⟨msg.a - (base.a >>> 8) - 1#64, msg.b - base.b, msg.c - 3#64 * base.c, msg.d - base.d⟩

theorem signed_msg : mixH nonce (mixH r₀ r₁) = msg := by decide +kernel

theorem led : Led mixH all Dg.zero stakes 1#64 0#64 1#64 out msg :=
  led_of_secrets (i := 0) xs (by show (List.replicate 128 Dg.zero).length = _; rw [List.length_replicate]; rfl)
    ⟨trivial, ⟨Dg.zero :: List.replicate 25 Dg.zero, by decide, by
      show Path mixH all (Dg.zero :: List.replicate 25 Dg.zero) 1 _ _
      unfold Path
      exact ⟨trivial, over_path 25 _⟩⟩, trivial⟩
    ⟨trivial, ⟨_, by simp, over_path _ _⟩, trivial, rfl⟩ ⟨trivial, trivial⟩ (by decide +kernel) (by decide +kernel)

theorem link : Link mixH all r₀ r₁ h₀ h₁ Dg.zero where
  before := ⟨asked _ _, rfl⟩
  after := ⟨asked _ _, rfl⟩
  later := by decide
  summary := by decide +kernel
  filed := fun _ => ⟨trivial, trivial⟩
  led := ⟨nonce, trivial, trivial, by rw [signed_msg]; exact led⟩

/-- One block, as a span. -/
theorem a_span : Spanned mixH all r₀ r₁ (chainFrom mixH Dg.zero (tapeOf h₀ h₁ Dg.zero)).words :=
  ⟨0, _, Run.succ.2 ⟨r₁, h₀, h₁, Dg.zero, link, asked _ _, rfl, rfl⟩, rfl⟩

end SpanExample

#assert_std_axioms Run.replays samasikaSpan_chain samasikaSpans_meet SpanExample.a_span

end PanZk.Zkvm.Samasika.Book
