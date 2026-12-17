import PanZk.Layerless.ChainSteps

/-!
# `PanZk.Layerless.ChainAccept` — an accepted block call, as numbers of the chain

For a call `x` on a state `s` that encodes a chain `c` (`Encodes`), an accepted `block` step has
passed every guard of the block (`block_checks`), its bound words compute every phase
(`block_facts`), and its hints are the quotients their recipes name (`hints_canonical`): the
ASERT magnitude, `target_work`, the idle work, the governed rate and the trailing burn of `c`.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W G)
open PanZk.Layerless.ChainWords
open PanZk.Layerless.ChainBlock (Chain Params Ticket Block eraOf required)
open PanZk.Layerless.Spine (NecessityState)
open PanZk.Pancake (boolWord)

set_option autoImplicit false

/-- **An accepted block step passed every guard**, and its result is the block arm's. -/
theorem block_checks {x : Call} {s : St} {r : Res} (run : cls.stepOf x s = some r)
    (tag : x.w.getD 0 0 = 1) (acc : r.why = 0) :
    GuardFacts (blockEnv x s) blockOut ∧ r = (armOf blockP).ok x s := by
  rcases stepOf_cases run with ⟨h0, -⟩ | ⟨-, hr⟩
  · rw [tag] at h0; exact absurd h0 (by decide)
  · obtain ⟨all, rfl⟩ := accepted hr acc
    exact ⟨guards_hold _ _ all, rfl⟩

section Enc

variable {P : Params} {D : NecessityState → List W} {s : St} {c : Chain} (x : Call)

/-- The state slots of the block's environment, as the chain's numbers. -/
theorem nvc (j : Nat) (hj : j < Cell.count_ := by decide) :
    nv (blockEnv x s) (ChainProg.c j) = (cw s j).toNat := nv_c x s j hj

theorem nvo (i : Nat) (hi : i < Op.count := by decide) :
    nv (blockEnv x s) (o i) = (opw x i).toNat := nv_o x s i hi

theorem ema_enc (enc : Encodes P D s c) : emaOf (blockEnv x s) = c.burnEma := by
  unfold emaOf
  rw [valL_two, nvc x _, nvc x _, enc.burnEma]

/-- The ranges every phase needs, from the encoding and a block time below `2^62`. -/
theorem range_of (enc : Encodes P D s c) (tr : (opw x Op.time).toNat < 2 ^ 62) :
    BlockRange (blockEnv x s) where
  exp := ⟨by rw [nvo x _]; exact tr, by rw [nvc x _, enc.anchorTime]; exact enc.anchorTimeLt,
    by rw [nvc x _, enc.count]; exact enc.countLt, by rw [nvc x _, enc.spacing]; exact enc.spacingLt,
    by rw [nvc x _, enc.halflife]; exact enc.halflifePos,
    by rw [nvc x _, enc.halflife]; exact enc.halflifeLt⟩
  tgt := ⟨by rw [nvc x _, enc.minTarget]; exact enc.minPos,
    by rw [nvc x _, nvc x _, enc.minTarget, enc.maxTarget]; exact enc.minLeMax⟩
  work := ⟨by rw [nvc x _, nvc x _, enc.gammaNum, enc.gammaDen]; exact enc.gammaLt,
    by rw [nvc x _, enc.gammaDen]; exact enc.gammaDenLt,
    by rw [ema_enc x enc]; exact enc.burnEmaLt,
    by rw [nvc x _, enc.minBurnRef]; exact enc.minBurnRefLt,
    by rw [nvc x _, enc.safetyBps]; exact enc.safetyLe⟩
  w0 := by rw [nvc x _, enc.emaWindow]; exact enc.windowPos
  w := by rw [nvc x _, enc.emaWindow]; exact enc.windowLt
  eraPos := by
    rw [nvc x _, enc.eraPos]
    have := (cw s Cell.eraLength).isLt
    rw [enc.eraLength] at this
    have := Nat.mod_lt c.count (show P.eraLength > 0 by have := enc.eraLengthPos; omega)
    omega
  era := by
    rw [nvc x _, enc.era]
    unfold eraOf
    have := enc.genesisEraLt
    have := Nat.div_le_self c.count P.eraLength
    have := enc.countLt
    omega

/-- **The bound words of an accepted block's environment compute every phase.** -/
theorem block_facts (enc : Encodes P D s c) (tr : (opw x Op.time).toNat < 2 ^ 62) :
    BlockFacts (blockEnv x s) blockOut := by
  unfold blockOut
  exact blockProg_spec _ (range_of x enc tr) letBase (blockEnv_sat x s)

end Enc

/-- A bit that is set is the condition it is the bit of. -/
theorem bit_set {E : List W} {b : BExp} {p : Prop} [Decidable p] (h : b.eval E = boolWord (decide p))
    (hs : nv E b ≠ 0) : p := by
  rw [nv_bit E b _ h] at hs
  by_cases hp : p
  · exact hp
  · simp [hp] at hs

/-- **The hints of an accepted block are their quotients**, and its work is its governed work. -/
structure Canonical (E : List W) : Prop where
  q : opv E Op.hintQ = dOf E * 65536 / nv E (c Cell.halflife)
  w : opv E Op.hintW = 2 ^ 96 / nv E (c Cell.required)
  i : opv E Op.hintI = opv E Op.hintW * nv E (c Cell.gammaNum) / nv E (c Cell.gammaDen)
  pb : opv E Op.hintPB = idleOf E * nv E (c Cell.safetyBps) * 65536 / (refOf E * 10000)
  em : opv E Op.hintEM =
    (emaOf E * (nv E (c Cell.emaWindow) - 1) + feeUOf E * 65536) / nv E (c Cell.emaWindow)

theorem hints_canonical {E : List W} {b : BlockOut} (r : BlockRange E) (f : BlockFacts E b)
    (g : GuardFacts E b) (hreq : 1 ≤ nv E (c Cell.required))
    (hmr : 1 ≤ nv E (c Cell.minBurnRef)) : Canonical E where
  q := (quot_iff _ _ _ (by have := r.exp.hl0; omega)).mp (bit_set f.okQ g.okQ)
  w := (quot_iff (opv E Op.hintW) (nv E (c Cell.required)) (2 ^ 96) (by omega)).mp
    (bit_set f.okW g.okW)
  i := (quot_iff _ _ _ (by have := r.work.gN; omega)).mp (bit_set f.okI g.okI)
  pb := (quot_iff _ _ _ (by
      have : 65536 ≤ refOf E := by
        unfold refOf; exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
      omega)).mp (bit_set f.okPB g.okPB)
  em := (quot_iff _ _ _ (by have := r.w0; omega)).mp (bit_set f.okEM g.okEM)

#assert_std_axioms block_checks range_of block_facts hints_canonical

end PanZk.Layerless.ChainProg
