import PanZk.Zkvm.FpPcs
import PanZk.Zkvm.FpBatchTailAcceptedWP
import PanZk.Zkvm.SemBookWP
import Dsig.Tactics.StdAxioms

/-! Checkpoints in the actual 75-instruction `fp_batch_tail` source for the
48-region q22 book (tail region 47). These facts identify the emitted field
arithmetic before the arena read and comparison. -/

namespace PanZk.Zkvm.FpBatchTailRegionContract

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.FpBatchTailFieldWP PanZk.Zkvm.FpBatchTailAcceptedWP
open Dsig.BinField

set_option autoImplicit false

def source : SemSrc := FpPcs.batchTail 47

-- The emitted instruction list is consulted only through the kernel-decided
-- slices below. Keeping `source` opaque to elaborator reduction stops a
-- projection of a symbolic run from evaluating the whole region builder.
attribute [irreducible] source

theorem source_cost : source.cost = 1 := by decide +kernel
theorem source_carry : source.ncarry = 6 := by decide +kernel

def beforeField (es : ESt) : ESt × List BinExt320 :=
  (source.ops.take 10).foldl estepX (es, [])

def afterField (es : ESt) : ESt × List BinExt320 :=
  (source.ops.take 13).foldl estepX (es, [])

def afterArena (es : ESt) : ESt × List BinExt320 :=
  (source.ops.take 41).foldl estepX (es, [])

theorem emitted_quadratic_slice : (source.ops.drop 10).take 3 = quadraticOps := by
  decide +kernel

theorem emitted_field_prefix : source.ops.take 13 = source.ops.take 10 ++
    (source.ops.drop 10).take 3 := by decide +kernel

theorem emitted_read_prefix : source.ops.take 10 =
    [.const 1#64, .extFromWords [3, 4, 5, 6, 7], .consRead 8 2,
      .const 1#64, .add 2 11, .consRead 8 12,
      .const 2#64, .add 2 15, .consRead 8 16,
      .extFromWords [9, 10, 13, 14, 17]] := by decide +kernel

theorem emitted_tail_trap : source.ops[65]? = some (.trap 84) := by
  decide +kernel

theorem emitted_tail_call : source.ops[74]? =
    some (.call 85 86 88 89 [91, 92, 93, 94, 95, 96] true) := by
  decide +kernel

def arenaOps : List SOp :=
  [.const 0#64, .shift 0 (.srl 1), .consRead 8 20,
   .const 1#64, .add 20 23, .consRead 8 24,
   .const 2#64, .add 20 27, .consRead 8 28,
   .const 3#64, .add 20 31, .consRead 8 32,
   .const 4#64, .add 20 35, .consRead 8 36,
   .const 5#64, .add 20 39, .consRead 8 40,
   .mux 0 22 21, .mux 0 25 22, .mux 0 26 25,
   .mux 0 29 26, .mux 0 30 29, .mux 0 33 30,
   .mux 0 34 33, .mux 0 37 34, .mux 0 38 37,
   .mux 0 41 38]

theorem emitted_arena_slice : (source.ops.drop 13).take 28 = arenaOps := by
  decide +kernel

theorem emitted_arena_prefix : source.ops.take 41 =
    source.ops.take 13 ++ arenaOps := by decide +kernel

def compareOps : List SOp :=
  [.extToWords 0, .extToWords 4, .const 0#64,
   .xor 43 53, .xor 44 54, .xor 45 55, .xor 46 56, .xor 47 57,
   .xor 48 58, .xor 49 59, .xor 50 60, .xor 51 61, .xor 52 62,
   .or 63 64, .or 74 65, .or 75 66, .or 76 67, .or 77 68,
   .or 78 69, .or 79 70, .or 80 71, .or 81 72, .or 82 73,
   .neZero 83, .trap 84]

def recurseOps : List SOp :=
  [.ltu 8 1, .const 47#64, .const 10#64,
   .sub 0 87, .sub 1 8, .const 3#64, .sub 2 90,
   .extToWords 2, .call 85 86 88 89 [91, 92, 93, 94, 95, 96] true]

theorem emitted_compare_slice : (source.ops.drop 41).take 25 = compareOps := by
  decide +kernel

theorem emitted_recurse_slice : source.ops.drop 66 = recurseOps := by
  decide +kernel

/-- The Boolean algebra used by the emitted `neqWords` chain. -/
theorem xor_or_zero_iff (z : BitVec 64) (ps : List (BitVec 64 × BitVec 64)) :
    ps.foldl (fun acc p => acc ||| (p.1 ^^^ p.2)) z = 0#64 ↔
      z = 0#64 ∧ ∀ p ∈ ps, p.1 = p.2 := by
  induction ps generalizing z with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    constructor
    · rintro ⟨hz, hp⟩
      obtain ⟨hz, hxy⟩ := BitVec.or_eq_zero_iff.mp hz
      exact ⟨hz, fun q hq => by
        rcases hq with rfl | hq
        · exact BitVec.xor_eq_zero_iff.mp hxy
        · exact hp q hq⟩
    · rintro ⟨hz, hp⟩
      refine ⟨BitVec.or_eq_zero_iff.mpr ⟨hz, ?_⟩, ?_⟩
      · exact BitVec.xor_eq_zero_iff.mpr (hp p (by simp))
      · exact fun q hq => hp q (by simp [hq])

theorem trap_accepts_iff (es : ESt) (xs : List BinExt320)
    (c : Nat) (hstatus : es.status = 0#64) :
    (estepX (es, xs) (.trap c)).1.status = 0#64 ↔
      (es.v c).getLsbD 0 = false := by
  simp [estepX, estep, trapOp, ESt.runs, hstatus]
  split <;> simp_all

theorem enabled_call_log (es : ESt) (xs : List BinExt320)
    (c k a0 a1 : Nat) (cs : List Nat) (adj : Bool)
    (hstatus : es.status = 0#64) (hen : (es.v c).getLsbD 0 = true) :
    (estepX (es, xs) (.call c k a0 a1 cs adj)).1.log =
      es.log ++ [(.call (es.v k) (es.v a0) (es.v a1) es.fuel (cs.map es.v), es.reply)] := by
  simp [estepX, estep, callOp, ESt.runs, hstatus, hen, ESt.ask, ESt.push, ESt.pushAll]

def rhoFromHeap (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (cell : BitVec 64) : BinExt320 :=
  BinExt320.ofWords (mem cell).1.toNat (mem cell).2.toNat
    (mem (cell + 1#64)).1.toNat (mem (cell + 1#64)).2.toNat
    (mem (cell + 2#64)).1.toNat

def heapReadStart (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (rest : List Reply) : ESt :=
  { vals := [ptr, left, cell, s0, s1, s2, s3, s4],
    status := 0#64, fuel := fuel,
    rs := [[(mem cell).1, (mem cell).2],
      [(mem (cell + 1#64)).1, (mem (cell + 1#64)).2],
      [(mem (cell + 2#64)).1, (mem (cell + 2#64)).2]] ++ rest,
    log := [] }

def readStart (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (r0 r1 r2 : Reply) (rest : List Reply) : ESt :=
  { vals := [ptr, left, cell, s0, s1, s2, s3, s4],
    status := 0#64, fuel := fuel, rs := [r0, r1, r2] ++ rest,
    log := [] }

def canonicalReadState (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (rest : List Reply) : ESt :=
  { vals := [ptr, left, cell, s0, s1, s2, s3, s4,
      1#64, (mem cell).1, (mem cell).2,
      1#64, cell + 1#64,
      (mem (cell + 1#64)).1, (mem (cell + 1#64)).2,
      2#64, cell + 2#64,
      (mem (cell + 2#64)).1, (mem (cell + 2#64)).2],
    status := 0#64, fuel := fuel, rs := rest,
    log := [(.read cell, [(mem cell).1, (mem cell).2]),
      (.read (cell + 1#64), [(mem (cell + 1#64)).1, (mem (cell + 1#64)).2]),
      (.read (cell + 2#64), [(mem (cell + 2#64)).1, (mem (cell + 2#64)).2])] }

def arenaReplies (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr : BitVec 64) : List Reply :=
  (List.range 6).map fun i =>
    let c := mem ((ptr >>> 1) + BitVec.ofNat 64 i)
    [c.1, c.2]

def arenaUntrustedResult
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (r0 r1 r2 r3 r4 r5 : Reply) (rest : List Reply)
    (xs : List BinExt320) : ESt × List BinExt320 :=
  arenaOps.foldl estepX
    (canonicalReadState mem ptr left cell s0 s1 s2 s3 s4 fuel
      ([r0, r1, r2, r3, r4, r5] ++ rest), xs)

theorem arena_untrusted_log
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (r0 r1 r2 r3 r4 r5 : Reply) (rest : List Reply)
    (xs : List BinExt320) :
    (arenaUntrustedResult mem ptr left cell s0 s1 s2 s3 s4 fuel
      r0 r1 r2 r3 r4 r5 rest xs).1.log =
      (canonicalReadState mem ptr left cell s0 s1 s2 s3 s4 fuel
        ([r0, r1, r2, r3, r4, r5] ++ rest)).log ++
      [(.read (ptr >>> 1), r0),
       (.read ((ptr >>> 1) + 1#64), r1),
       (.read ((ptr >>> 1) + 2#64), r2),
       (.read ((ptr >>> 1) + 3#64), r3),
       (.read ((ptr >>> 1) + 4#64), r4),
       (.read ((ptr >>> 1) + 5#64), r5)] := by
  simp [arenaUntrustedResult, arenaOps, canonicalReadState,
    estepX, estep, readOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll,
    ESt.ask, ESt.reply]

def arenaResult (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (rest : List Reply) (xs : List BinExt320) : ESt × List BinExt320 :=
  arenaOps.foldl estepX
    (canonicalReadState mem ptr left cell s0 s1 s2 s3 s4 fuel
      (arenaReplies mem ptr ++ rest), xs)

/-- The six actual `consRead` operations followed by ten parity-selecting
`mux` operations reconstruct exactly the consecutive heap words used by
`arenaWordsDyn one ptr 10`. -/
theorem arena_result_words
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (rest : List Reply) (xs : List BinExt320) :
    (List.range 10).map (fun i => (arenaResult mem ptr left cell s0 s1 s2 s3 s4 fuel rest xs).1.v (43+i)) =
      heapWords mem ptr := by
  have h6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide +kernel
  have h10 : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide +kernel
  cases hp : ptr[0] <;>
    simp [arenaResult, arenaOps, arenaReplies, canonicalReadState, h6, h10,
      heapWords, hp, estepX, estep, readOp, ESt.runs,
      ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply]

/-- The arena block's logged reads, when authenticated, force its ten
selected words to the pinned heap slice. -/
theorem arena_authenticated_words
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (r0 r1 r2 r3 r4 r5 : Reply) (rest : List Reply)
    (xs : List BinExt320)
    (hlog : ∀ qr ∈ (arenaUntrustedResult mem ptr left cell s0 s1 s2 s3 s4 fuel
      r0 r1 r2 r3 r4 r5 rest xs).1.log, ReplyOk mem sponge qr) :
    (List.range 10).map (fun i =>
      (arenaUntrustedResult mem ptr left cell s0 s1 s2 s3 s4 fuel
        r0 r1 r2 r3 r4 r5 rest xs).1.v (43+i)) = heapWords mem ptr := by
  rw [arena_untrusted_log] at hlog
  have h0 : r0 = [(mem (ptr >>> 1)).1, (mem (ptr >>> 1)).2] :=
    hlog (.read (ptr >>> 1), r0) (by simp)
  have h1 : r1 = [(mem ((ptr >>> 1) + 1#64)).1, (mem ((ptr >>> 1) + 1#64)).2] :=
    hlog (.read ((ptr >>> 1) + 1#64), r1) (by simp)
  have h2 : r2 = [(mem ((ptr >>> 1) + 2#64)).1, (mem ((ptr >>> 1) + 2#64)).2] :=
    hlog (.read ((ptr >>> 1) + 2#64), r2) (by simp)
  have h3 : r3 = [(mem ((ptr >>> 1) + 3#64)).1, (mem ((ptr >>> 1) + 3#64)).2] :=
    hlog (.read ((ptr >>> 1) + 3#64), r3) (by simp)
  have h4 : r4 = [(mem ((ptr >>> 1) + 4#64)).1, (mem ((ptr >>> 1) + 4#64)).2] :=
    hlog (.read ((ptr >>> 1) + 4#64), r4) (by simp)
  have h5 : r5 = [(mem ((ptr >>> 1) + 5#64)).1, (mem ((ptr >>> 1) + 5#64)).2] :=
    hlog (.read ((ptr >>> 1) + 5#64), r5) (by simp)
  subst r0; subst r1; subst r2; subst r3; subst r4; subst r5
  have h6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide +kernel
  simpa [arenaUntrustedResult, arenaResult, arenaReplies, h6] using
    arena_result_words mem ptr left cell s0 s1 s2 s3 s4 fuel rest xs

theorem actual_prefix_state (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (rest : List Reply) :
    (beforeField (heapReadStart mem ptr left cell s0 s1 s2 s3 s4 fuel rest)).1 =
      canonicalReadState mem ptr left cell s0 s1 s2 s3 s4 fuel rest := by
  simp [beforeField, emitted_read_prefix, heapReadStart, canonicalReadState,
    estepX, estep, readOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll,
    ESt.ask, ESt.reply]

/-- Link the semantic region entry to the concrete read checkpoint whenever
the caller can pay the source's one-unit cost. -/
theorem init_read_start
    (ptr left cell s0 s1 s2 s3 s4 fuelIn : BitVec 64)
    (r0 r1 r2 : Reply) (rest : List Reply)
    (hfund : 1 ≤ fuelIn.toNat) :
    einit source ptr left fuelIn [cell, s0, s1, s2, s3, s4]
      ([r0, r1, r2] ++ rest) =
    readStart ptr left cell s0 s1 s2 s3 s4 (fuelIn - 1#64)
      r0 r1 r2 rest := by
  simp [einit, readStart, source_cost, Nat.not_lt.mpr hfund]

theorem actual_prefix_log
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (r0 r1 r2 : Reply) (rest : List Reply) :
    (beforeField (readStart ptr left cell s0 s1 s2 s3 s4 fuel r0 r1 r2 rest)).1.log =
      [(.read cell, r0), (.read (cell + 1#64), r1),
        (.read (cell + 2#64), r2)] := by
  simp [beforeField, emitted_read_prefix, readStart, estepX, estep,
    readOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll,
    ESt.ask, ESt.reply]

/-- Three authenticated pair-cell replies supply the row's rho field value;
the five carried words supply its initial scale. -/
theorem actual_prefix_fields (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (rest : List Reply) :
    (beforeField (heapReadStart mem ptr left cell s0 s1 s2 s3 s4 fuel rest)).2 =
      [BinExt320.ofWords s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat,
        rhoFromHeap mem cell] := by
  simp [beforeField, emitted_read_prefix, heapReadStart, rhoFromHeap,
    estepX, estep, readOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll,
    ESt.ask, ESt.reply]

/-- The evaluator's *logged* reads, when authenticated by `ReplyOk`, force
the rho input to be the five heap words at `cell .. cell+2`. -/
theorem actual_prefix_authenticated
    (mem : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (r0 r1 r2 : Reply) (rest : List Reply)
    (hlog : ∀ qr ∈
      (beforeField (readStart ptr left cell s0 s1 s2 s3 s4 fuel r0 r1 r2 rest)).1.log,
      ReplyOk mem sponge qr) :
    (beforeField (readStart ptr left cell s0 s1 s2 s3 s4 fuel r0 r1 r2 rest)).2 =
      [BinExt320.ofWords s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat,
        rhoFromHeap mem cell] := by
  rw [actual_prefix_log] at hlog
  have h0 : r0 = [(mem cell).1, (mem cell).2] := by
    exact hlog (.read cell, r0) (by simp)
  have h1 : r1 = [(mem (cell + 1#64)).1, (mem (cell + 1#64)).2] := by
    exact hlog (.read (cell + 1#64), r1) (by simp)
  have h2 : r2 = [(mem (cell + 2#64)).1, (mem (cell + 2#64)).2] := by
    exact hlog (.read (cell + 2#64), r2) (by simp)
  subst r0; subst r1; subst r2
  simpa only [readStart, heapReadStart] using
    actual_prefix_fields mem ptr left cell s0 s1 s2 s3 s4 fuel rest

/-- Once the authenticated rho reads have established the first two field
values, the *actual source's* instruction 10–12 computes the coefficients
and leaves the word state (including its read log) unchanged. -/
theorem actual_field_checkpoint (es : ESt) (scale rho : BinExt320)
    (hfields : (beforeField es).2 = [scale, rho]) :
    (afterField es).1 = (beforeField es).1 ∧
    (afterField es).2 = [scale, rho, scale * rho,
      (scale * rho) * rho, scale * rho + (scale * rho) * rho] := by
  simp only [afterField, emitted_field_prefix, List.foldl_append, beforeField, emitted_quadratic_slice]
  cases hp : (source.ops.take 10).foldl estepX (es, []) with
  | mk word xs =>
    have hxs : xs = [scale, rho] := by simpa [beforeField, hp] using hfields
    subst xs
    exact quadraticOps_refines word scale rho

theorem actual_arena_checkpoint (es : ESt) :
    afterArena es = arenaOps.foldl estepX (afterField es) := by
  simp only [afterArena, emitted_arena_prefix, List.foldl_append, afterField]

/-- The source's complete `estepX` run factors through the verified field
checkpoint. This is the entry point for proving the arena-read/trap suffix. -/
theorem full_run_from_field (es : ESt) :
    source.ops.foldl estepX (es, []) =
      (source.ops.drop 13).foldl estepX (afterField es) := by
  have hsplit (ops : List SOp) (p : ESt × List BinExt320) :
      ops.foldl estepX p = (ops.drop 13).foldl estepX ((ops.take 13).foldl estepX p) := by
    calc
      ops.foldl estepX p = (ops.take 13 ++ ops.drop 13).foldl estepX p := by
        rw [List.take_append_drop]
      _ = (ops.drop 13).foldl estepX ((ops.take 13).foldl estepX p) := by
        rw [List.foldl_append]
  simpa only [afterField] using hsplit source.ops (es, [])

/-- Every field-aware evaluator step preserves the previous log as a prefix. -/
theorem estepX_log_extends (p : ESt × List BinExt320) (op : SOp) :
    ∃ extra, (estepX p op).1.log = p.1.log ++ extra := by
  by_cases hfield : op.noField = true
  · obtain ⟨extra, he⟩ := SemBookWP.estep_log_extends p.1 op hfield
    refine ⟨extra, ?_⟩
    cases op <;> simp [SOp.noField] at hfield <;> simpa [estepX] using he
  · cases op <;> simp [SOp.noField] at hfield <;>
      exact ⟨[], by simp [estepX, ESt.pushAll]⟩

theorem foldX_log_extends : ∀ (ops : List SOp) (p : ESt × List BinExt320),
    ∃ extra, (ops.foldl estepX p).1.log = p.1.log ++ extra
  | [], p => ⟨[], by simp⟩
  | op :: ops, p => by
    obtain ⟨a, ha⟩ := estepX_log_extends p op
    obtain ⟨b, hb⟩ := foldX_log_extends ops (estepX p op)
    exact ⟨a ++ b, by simp [List.foldl_cons, ha, hb, List.append_assoc]⟩

/-- An authenticated final log authenticates every source prefix. -/
theorem prefix_reply_ok_of_full_at (n : Nat)
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (es : ESt)
    (hfull : ∀ qr ∈ (source.ops.foldl estepX (es, [])).1.log,
      ReplyOk mem sponge qr) :
    ∀ qr ∈ ((source.ops.take n).foldl estepX (es, [])).1.log,
      ReplyOk mem sponge qr := by
  have hs : source.ops = source.ops.take n ++ source.ops.drop n :=
    (List.take_append_drop n source.ops).symm
  obtain ⟨extra, hext⟩ := foldX_log_extends (source.ops.drop n)
    ((source.ops.take n).foldl estepX (es, []))
  rw [hs, List.foldl_append] at hfull
  rw [hext] at hfull
  intro qr hqr
  exact hfull qr (List.mem_append.mpr (Or.inl hqr))

/-- The book's authenticated final log authenticates the three rho reads. -/
theorem prefix_reply_ok_of_full
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (es : ESt)
    (hfull : ∀ qr ∈ (source.ops.foldl estepX (es, [])).1.log,
      ReplyOk mem sponge qr) :
    ∀ qr ∈ (beforeField es).1.log, ReplyOk mem sponge qr := by
  exact prefix_reply_ok_of_full_at 10 mem sponge es hfull

/-- With the three rho reads already pinned, the *full source log* pins the
six arena replies and hence the ten coefficient words. -/
theorem full_source_arena_after_pinned_rho
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (ptr left cell s0 s1 s2 s3 s4 fuel : BitVec 64)
    (r3 r4 r5 r6 r7 r8 : Reply) (rest : List Reply)
    (hfull : ∀ qr ∈
      (source.ops.foldl estepX
        (heapReadStart mem ptr left cell s0 s1 s2 s3 s4 fuel
          ([r3, r4, r5, r6, r7, r8] ++ rest), [])).1.log,
      ReplyOk mem sponge qr) :
    (List.range 10).map (fun i =>
      (afterArena (heapReadStart mem ptr left cell s0 s1 s2 s3 s4 fuel
        ([r3, r4, r5, r6, r7, r8] ++ rest))).1.v (43+i)) =
      heapWords mem ptr := by
  let es := heapReadStart mem ptr left cell s0 s1 s2 s3 s4 fuel
    ([r3, r4, r5, r6, r7, r8] ++ rest)
  let scale := BinExt320.ofWords s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat
  let rho := rhoFromHeap mem cell
  have hfields : (beforeField es).2 = [scale, rho] :=
    actual_prefix_fields mem ptr left cell s0 s1 s2 s3 s4 fuel _
  have hquad := actual_field_checkpoint es scale rho hfields
  have hword : (beforeField es).1 =
      canonicalReadState mem ptr left cell s0 s1 s2 s3 s4 fuel
        ([r3, r4, r5, r6, r7, r8] ++ rest) :=
    actual_prefix_state mem ptr left cell s0 s1 s2 s3 s4 fuel _
  have hpair : afterField es =
      (canonicalReadState mem ptr left cell s0 s1 s2 s3 s4 fuel
        ([r3, r4, r5, r6, r7, r8] ++ rest),
        [scale, rho, scale * rho, (scale * rho) * rho,
          scale * rho + (scale * rho) * rho]) :=
    Prod.ext (hquad.1.trans hword) hquad.2
  have harena : afterArena es =
      arenaUntrustedResult mem ptr left cell s0 s1 s2 s3 s4 fuel
        r3 r4 r5 r6 r7 r8 rest
        [scale, rho, scale * rho, (scale * rho) * rho,
          scale * rho + (scale * rho) * rho] := by
    calc
      afterArena es = arenaOps.foldl estepX (afterField es) := actual_arena_checkpoint es
      _ = arenaUntrustedResult mem ptr left cell s0 s1 s2 s3 s4 fuel
          r3 r4 r5 r6 r7 r8 rest
          [scale, rho, scale * rho, (scale * rho) * rho,
            scale * rho + (scale * rho) * rho] := by rw [hpair]; rfl
  have hlog41 : ∀ qr ∈ (afterArena es).1.log, ReplyOk mem sponge qr :=
    prefix_reply_ok_of_full_at 41 mem sponge es hfull
  have hlogArena : ∀ qr ∈
      (arenaUntrustedResult mem ptr left cell s0 s1 s2 s3 s4 fuel
        r3 r4 r5 r6 r7 r8 rest
        [scale, rho, scale * rho, (scale * rho) * rho,
          scale * rho + (scale * rho) * rho]).1.log,
      ReplyOk mem sponge qr := by
    rw [harena] at hlog41
    exact hlog41
  change (List.range 10).map (fun i => (afterArena es).1.v (43+i)) = heapWords mem ptr
  rw [harena]
  exact arena_authenticated_words mem sponge ptr left cell s0 s1 s2 s3 s4 fuel
      r3 r4 r5 r6 r7 r8 rest
      [scale, rho, scale * rho, (scale * rho) * rho,
        scale * rho + (scale * rho) * rho] hlogArena

/-- Field recurrence extracted from an authenticated execution of the
complete emitted `batchTail` source. The only environmental premise is the
standard `ReplyOk` condition on its full evaluator log. -/
theorem full_source_authenticated_field
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (ptr left cell s0 s1 s2 s3 s4 fuelIn : BitVec 64)
    (r0 r1 r2 : Reply) (rest : List Reply)
    (hfund : 1 ≤ fuelIn.toNat)
    (hlog : ∀ qr ∈
      (evalSrc source ptr left fuelIn [cell, s0, s1, s2, s3, s4]
        ([r0, r1, r2] ++ rest)).log, ReplyOk mem sponge qr) :
    (afterField (einit source ptr left fuelIn [cell, s0, s1, s2, s3, s4]
      ([r0, r1, r2] ++ rest))).2 =
      let scale := BinExt320.ofWords s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat
      let rho := rhoFromHeap mem cell
      [scale, rho, scale * rho, (scale * rho) * rho,
        scale * rho + (scale * rho) * rho] := by
  have hinit := init_read_start ptr left cell s0 s1 s2 s3 s4 fuelIn
    r0 r1 r2 rest hfund
  have hfull : ∀ qr ∈
      (source.ops.foldl estepX
        (readStart ptr left cell s0 s1 s2 s3 s4 (fuelIn - 1#64) r0 r1 r2 rest, [])).1.log,
      ReplyOk mem sponge qr := by
    simpa only [evalSrc, hinit] using hlog
  have hprefix := prefix_reply_ok_of_full mem sponge
    (readStart ptr left cell s0 s1 s2 s3 s4 (fuelIn - 1#64) r0 r1 r2 rest) hfull
  have hfields := actual_prefix_authenticated mem sponge ptr left cell
    s0 s1 s2 s3 s4 (fuelIn - 1#64) r0 r1 r2 rest hprefix
  rw [hinit]
  exact (actual_field_checkpoint _ _ _ hfields).2

/-- The complete emitted source, under the book's ordinary `ReplyOk` log
premise, reads exactly the ten heap words at its dynamic coefficient pointer.
No separately pinned read value is assumed. -/
theorem full_source_authenticated_arena
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (ptr left cell s0 s1 s2 s3 s4 fuelIn : BitVec 64)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 : Reply) (rest : List Reply)
    (hfund : 1 ≤ fuelIn.toNat)
    (hlog : ∀ qr ∈
      (evalSrc source ptr left fuelIn [cell, s0, s1, s2, s3, s4]
        ([r0, r1, r2, r3, r4, r5, r6, r7, r8] ++ rest)).log,
      ReplyOk mem sponge qr) :
    (List.range 10).map (fun i =>
      (afterArena (einit source ptr left fuelIn [cell, s0, s1, s2, s3, s4]
        ([r0, r1, r2, r3, r4, r5, r6, r7, r8] ++ rest))).1.v (43+i)) =
      heapWords mem ptr := by
  have hlist : [r0, r1, r2, r3, r4, r5, r6, r7, r8] ++ rest =
      [r0, r1, r2] ++ ([r3, r4, r5, r6, r7, r8] ++ rest) := rfl
  rw [hlist] at hlog ⊢
  have hinit := init_read_start ptr left cell s0 s1 s2 s3 s4 fuelIn
    r0 r1 r2 ([r3, r4, r5, r6, r7, r8] ++ rest) hfund
  have hfull : ∀ qr ∈
      (source.ops.foldl estepX
        (readStart ptr left cell s0 s1 s2 s3 s4 (fuelIn - 1#64)
          r0 r1 r2 ([r3, r4, r5, r6, r7, r8] ++ rest), [])).1.log,
      ReplyOk mem sponge qr := by
    simpa only [evalSrc, hinit] using hlog
  have hprefix := prefix_reply_ok_of_full mem sponge
    (readStart ptr left cell s0 s1 s2 s3 s4 (fuelIn - 1#64)
      r0 r1 r2 ([r3, r4, r5, r6, r7, r8] ++ rest)) hfull
  rw [actual_prefix_log] at hprefix
  have h0 : r0 = [(mem cell).1, (mem cell).2] :=
    hprefix (.read cell, r0) (by simp)
  have h1 : r1 = [(mem (cell + 1#64)).1, (mem (cell + 1#64)).2] :=
    hprefix (.read (cell + 1#64), r1) (by simp)
  have h2 : r2 = [(mem (cell + 2#64)).1, (mem (cell + 2#64)).2] :=
    hprefix (.read (cell + 2#64), r2) (by simp)
  subst r0; subst r1; subst r2
  have hfullHeap : ∀ qr ∈
      (source.ops.foldl estepX
        (heapReadStart mem ptr left cell s0 s1 s2 s3 s4 (fuelIn - 1#64)
          ([r3, r4, r5, r6, r7, r8] ++ rest), [])).1.log,
      ReplyOk mem sponge qr := by
    simpa only [readStart, heapReadStart] using hfull
  rw [hinit]
  simpa only [readStart, heapReadStart] using
    full_source_arena_after_pinned_rho mem sponge ptr left cell s0 s1 s2 s3 s4
      (fuelIn - 1#64) r3 r4 r5 r6 r7 r8 rest hfullHeap

#assert_std_axioms emitted_quadratic_slice init_read_start actual_prefix_authenticated
  actual_field_checkpoint full_run_from_field prefix_reply_ok_of_full
  full_source_authenticated_field arena_authenticated_words
  full_source_authenticated_arena

end PanZk.Zkvm.FpBatchTailRegionContract
