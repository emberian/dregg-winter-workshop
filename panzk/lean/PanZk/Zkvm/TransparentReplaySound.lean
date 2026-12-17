import PanZk.Zkvm.TransparentReplay
import PanZk.Zkvm.TransparentRunSound
import Dsig.Tactics.StdAxioms

/-! # What the duplex replay chain establishes

`TransparentReplay.replaySrc regionId calls` is a region whose row `k` is duplex
call `k` of the schedule `calls`. This file states what a chain of its rows
means, independently of the region, and proves it for every call table, heap
and pair of stream pointers.

* `Replays sponge calls A Q`: stream `Q` holds, call by call, the rate words of
  the drawn-from calls of the duplex run that starts from the zero state and
  absorbs stream `A` under the schedule `calls`, one permutation call being
  `PermStep sponge` (`padBlock` is the padded block of `dsig_field::duplex::call`).
* `replay_sound`: a record of the region that derives in the book's semantics
  (`SemVmRefine.BookSem`) with status `0`, entered at call `0` with the zero
  state, zero counters and the two stream pointers, states `Replays` on the
  streams the heap holds at the pointers, and returns the number of absorbed
  words.

The proof has four parts. `replaySrc_ops` identifies the region's operation
list with a list given by position (`preOps`, then the adjacent call and the
return mux); the conversion is checked by the kernel. `run_sat` is a general
fact about the evaluator: after a run of word operations that ends with status
`0` and a log the heap and sponge allow, the final values satisfy each
operation's equation (`OpSat`). `row_sound` reads one row's meaning off those
equations. `chain_sound` follows the adjacent calls along a derivation. -/

namespace PanZk.Zkvm.TransparentReplay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.TransparentRun
open Dsig.BinField (BinExt320)

set_option autoImplicit false

/-! ## The relation -/

/-- The 25 words a duplex call permutes: the state with the block's `len` words
xored into words `0 .. len - 1`, the pad byte `0x30` into word `len`, and
`0x80 << 56` into word 16 (`dsig_field::duplex::call`, for `len ≤ 16`). -/
def padBlock (st : List (BitVec 64)) (blk : Nat → BitVec 64) (len : Nat) : List (BitVec 64) :=
  (List.range 25).map fun i =>
    st.getD i 0#64 ^^^ ((if i < len then blk i else 0#64) ^^^ (if i = len then 0x30#64 else 0#64) ^^^
      (if i = 16 then 0x8000000000000000#64 else 0#64))

/-- One permutation call: the sponge relates the input to a reply whose first
25 words are the output state. -/
def PermStep (sponge : List (BitVec 64) → Prop) (inp out : List (BitVec 64)) : Prop :=
  ∃ r, sponge (inp ++ r) ∧ out = (List.range 25).map fun i => r.getD i 0#64

/-- The calls `calls` replayed from state `st`, with `aOff` words of `A`
absorbed and `sCnt` calls drawn from so far; after the last call the 25 words
of `Q` that follow the drawn words are the state. -/
def ReplaysFrom (sponge : List (BitVec 64) → Prop) (A Q : Nat → BitVec 64) :
    List (Nat × Bool) → List (BitVec 64) → Nat → Nat → Prop
  | [], st, _, sCnt => ∀ i < 25, Q (17 * sCnt + i) = st.getD i 0#64
  | (len, sq) :: rest, st, aOff, sCnt =>
    ∃ st', PermStep sponge (padBlock st (fun i => A (aOff + i)) len) st' ∧
      (sq = true → ∀ i < 17, Q (17 * sCnt + i) = st'.getD i 0#64) ∧
      ReplaysFrom sponge A Q rest st' (aOff + len) (sCnt + if sq then 1 else 0)

/-- **The replay relation.** Stream `Q` holds, call by call, the 17 rate words
of the drawn-from calls of the duplex run that starts from the zero state and
absorbs `A` under the schedule `calls` (block length, drawn from): call `k`
absorbs the next `len` words of `A` into the state as `padBlock` does and
permutes it (`PermStep`); if it is drawn from, the next 17 words of `Q` are the
first 17 words of the new state. After the last call, the 25 words of `Q` that
follow the drawn words are the final state, the state a verifier that resumes
the duplex starts from.

When `sponge` is functional (`permStep_unique`) every state of the run is
determined by `A` and `calls`, so `Q` is determined on the words the schedule
draws and on the 25 words after them. -/
def Replays (sponge : List (BitVec 64) → Prop) (calls : List (Nat × Bool)) (A Q : Nat → BitVec 64) : Prop :=
  ReplaysFrom sponge A Q calls (List.replicate 25 0#64) 0 0

/-- Words absorbed by a schedule. -/
def absorbed (calls : List (Nat × Bool)) : Nat := (calls.map (·.1)).sum

/-- Calls of a schedule that are drawn from. -/
def drawn (calls : List (Nat × Bool)) : Nat := (calls.filter (·.2)).length

theorem permStep_unique (sponge : List (BitVec 64) → Prop)
    (hfun : ∀ inp r r', sponge (inp ++ r) → sponge (inp ++ r') → r = r')
    (inp out out' : List (BitVec 64)) (h : PermStep sponge inp out) (h' : PermStep sponge inp out') : out = out' := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨r', hr', rfl⟩ := h'
  rw [hfun inp r r' hr hr']

/-- When the sponge's replies to `inp` have 25 words, the output state is the reply. -/
theorem permStep_sponge (sponge : List (BitVec 64) → Prop) (inp out : List (BitVec 64))
    (hlen : ∀ r, sponge (inp ++ r) → r.length = 25) (h : PermStep sponge inp out) : sponge (inp ++ out) := by
  obtain ⟨r, hr, rfl⟩ := h
  have h25 := hlen r hr
  have : (List.range 25).map (fun i => r.getD i 0#64) = r := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, h25]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
        Option.getD_some]
  rw [this]
  exact hr

/-! ## The region's operations, by position

Values `0` and `1` are the call index and the number of calls, `2 .. 26` the
state, `27` and `28` the absorbed word offset and the drawn-from count, `29`
and `30` the stream pointers. -/

/-- Constants, the table read (`36`), the block length (`38`), the drawn-from
bit (`39`) and its mask (`40`), the absorbed stream's word address (`42`). -/
def headOps (regionId : Nat) (tbl : List (List (BitVec 64))) : List SOp :=
  [.const 1#64, .const 0#64, .const 0x30#64, .const 0x8000000000000000#64, .const (BitVec.ofNat 64 regionId),
    .tread 31 0 tbl (.shift 0) 1, .const 0xFF#64, .and 36 37, .shift 36 (.srl 8), .bit0 39,
    .shift 29 (.sll 1), .add 41 27]

/-- The value id of word `j` of the cells a dynamic read at base `nw` reads. -/
def wordId (nw j : Nat) : Nat := nw + 2 + 4 * (j / 2) + j % 2

def cellOps (en nw i : Nat) : List SOp :=
  [.const (BitVec.ofNat 64 (i + 1)), .add (nw + 1) (nw + 4 + 4 * i), .consRead en (nw + 5 + 4 * i)]

/-- `arenaWordsDyn en wa n` at value base `nw`: nine cells from cell `wa >> 1`,
then `n` words selected by the parity of `wa` (values `nw + 36 ..`). -/
def dynOps (en wa nw n : Nat) : List SOp :=
  [.const 0#64, .shift wa (.srl 1), .consRead en (nw + 1)] ++
    (List.range 8).flatMap (cellOps en nw) ++
    (List.range n).flatMap fun j => [.mux wa (wordId nw (j + 1)) (wordId nw j)]

/-- Word `i < 16` of the padded block (value `102 + 8 i`). -/
def padOps (i : Nat) : List SOp :=
  [.const (BitVec.ofNat 64 i), .ltu (95 + 8 * i) 38, .and (95 + 8 * i + 1) (79 + i), .xor (95 + 8 * i) 38,
    .isZero (95 + 8 * i + 3), .and (95 + 8 * i + 4) 33, .xor (95 + 8 * i + 2) (95 + 8 * i + 5),
    .xor (2 + i) (95 + 8 * i + 6)]

/-- Word 16 of the padded block (value `228`). -/
def pad16Ops : List SOp :=
  [.const 16#64, .xor 223 38, .isZero 224, .and 225 33, .xor 226 34, .xor 18 227]

/-- The permutation's 25 input values. -/
def permIds : List Nat :=
  (List.range 16).map (fun i => 102 + 8 * i) ++ [228] ++ (List.range 8).map (fun i => 19 + i)

/-- The drawn stream's word address (`257`). -/
def squeezeOffOps : List SOp := [.shift 28 (.sll 4), .add 254 28, .shift 30 (.sll 1), .add 256 255]

/-- The comparison of the 17 drawn words with the rate words, and its trap. -/
def neqOps : List SOp :=
  [.const 0#64] ++ ((List.range 17).flatMap fun i => [.xor (294 + i) (229 + i)]) ++ [.or 311 312] ++
    ((List.range 16).flatMap fun i => [.or (329 + i) (313 + i)]) ++ [.neZero 345, .and 40 346, .trap 347]

/-- The next absorbed offset (`348`), call index (`350`), whether a call
follows (`351`) and the next drawn-from count (`353`). -/
def tailOps : List SOp :=
  [.add 27 38, .const 1#64, .add 0 349, .ltu 350 1, .and 39 31, .add 28 352]

/-- The operations before the adjacent call. -/
def preOps (regionId : Nat) (tbl : List (List (BitVec 64))) : List SOp :=
  headOps regionId tbl ++ dynOps 31 42 43 16 ++ (List.range 16).flatMap padOps ++ pad16Ops ++
    [.hashAl permIds 25] ++ squeezeOffOps ++ dynOps 40 257 258 17 ++ neqOps ++ tailOps

/-- The carried inputs of the adjacent call. -/
def nextIds : List Nat := (List.range 25).map (229 + ·) ++ [348, 353, 29, 30]

/-- The carried inputs of the hand-off to `finishSrc`: the new state and the
drawn stream's pointer. -/
def finIds : List Nat := (List.range 25).map (229 + ·) ++ [30]

/-- The hand-off: enabled when no call follows (`354`), to the region after
the chain's (`355`), with the new state (`356` is its reply). -/
def finOps : List SOp := [.not 351, .add 35 31, .call 354 355 350 1 finIds false]

open Lean Elab Tactic Meta in
/-- Close `lhs = rhs` with `Eq.refl lhs`, leaving the conversion check to the kernel. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "kernel_rfl: not an equation"
  g.assign (← mkEqRefl lhs)

/-- An operation list with positions 4 and 5 blanked: the two operations of the
region that mention its id and its table. -/
def blank (ops : List SOp) : List SOp := (ops.set 4 (.const 0#64)).set 5 (.const 0#64)

theorem eq_of_blank (a b : List SOp) (h : blank a = blank b) (h4 : a[4]? = b[4]?) (h5 : a[5]? = b[5]?) :
    a = b := by
  apply List.ext_getElem?
  intro i
  have := congrArg (·[i]?) h
  simp only [blank, List.getElem?_set] at this
  by_cases hi4 : i = 4
  · subst hi4; exact h4
  · by_cases hi5 : i = 5
    · subst hi5; exact h5
    · simpa [Ne.symm hi4, Ne.symm hi5] using this

/-- **The region's operations.** `replaySrc`'s operation list, as its builder
produces it, is `preOps`, the hand-off, the adjacent call and the return mux. -/
theorem replaySrc_ops (regionId : Nat) (calls : List (Nat × Bool)) :
    (replaySrc regionId calls).ops =
      (preOps regionId (calls.map callRow) ++ finOps) ++ [.call 351 35 350 1 nextIds true, .mux 351 357 348] := by
  unfold replaySrc
  rw [regionC_ops]
  apply eq_of_blank
  · apply of_decide_eq_true
    kernel_rfl
  · kernel_rfl
  · kernel_rfl

theorem regionC_ret (regionId : Nat) (name : String) (cost ncarry : Nat) (body : SP Nat) :
    (SP.regionC regionId name cost ncarry body).ret =
      (body.run { nvals := 2 + ncarry, nexts := 0, ops := [] }).1 := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

theorem regionC_cost (regionId : Nat) (name : String) (cost ncarry : Nat) (body : SP Nat) :
    (SP.regionC regionId name cost ncarry body).cost = cost := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

theorem replaySrc_ret (regionId : Nat) (calls : List (Nat × Bool)) : (replaySrc regionId calls).ret = 358 := by
  unfold replaySrc
  rw [regionC_ret]
  kernel_rfl

theorem replaySrc_ncarry (regionId : Nat) (calls : List (Nat × Bool)) : (replaySrc regionId calls).ncarry = 29 :=
  regionC_ncarry ..

theorem replaySrc_regionId (regionId : Nat) (calls : List (Nat × Bool)) :
    (replaySrc regionId calls).regionId = regionId := regionC_regionId ..

/-! ## What a run of word operations establishes -/

/-- The operations whose equations `OpSat` states: the word operations, reads,
traps and calls the replay chain and the driver region use. -/
def simple : SOp → Bool
  | .const _ | .xor .. | .and .. | .or .. | .not _ | .shift .. | .add .. | .ltu .. | .isZero _ | .neZero _
  | .bit0 _ | .mux .. | .trap _ | .consRead .. | .hashAl .. | .tread .. | .call .. | .callRow0 .. => true
  | _ => false

/-- The equation an operation at value id `nw` puts on a valuation `w`, with
`L` a log that extends the run's: its output from its operands; for a trap, a
clear condition bit; for an enabled read, the heap's cell or the table's row;
for a permutation, a sponge reply; for an enabled call, a logged call of the
callee on its arguments whose reply has status `0` and gives the output. -/
def OpSat (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (L : List (Query × Reply)) (w : Nat → BitVec 64) (nw : Nat) : SOp → Prop
  | .const c => w nw = c
  | .xor a b => a < nw → b < nw → w nw = w a ^^^ w b
  | .and a b => a < nw → b < nw → w nw = w a &&& w b
  | .or a b => a < nw → b < nw → w nw = w a ||| w b
  | .not a => a < nw → w nw = ~~~w a
  | .add a b => a < nw → b < nw → w nw = w a + w b
  | .shift a op => a < nw → w nw = op.eval (w a)
  | .ltu a b => a < nw → b < nw → w nw = maskOf (decide ((w a).toNat < (w b).toNat))
  | .isZero a => a < nw → w nw = maskOf (decide (w a = 0#64))
  | .neZero a => a < nw → w nw = maskOf (decide (w a ≠ 0#64))
  | .bit0 a => a < nw → w nw = maskOf ((w a).getLsbD 0)
  | .mux m t f => m < nw → t < nw → f < nw → w nw = if (w m).getLsbD 0 then w t else w f
  | .trap c => c < nw → (w c).getLsbD 0 = false
  | .consRead c p => c < nw → p < nw → (w c).getLsbD 0 = true →
      w nw = (heap (w p)).1 ∧ w (nw + 1) = (heap (w p)).2
  | .hashAl ins nout => (∀ i ∈ ins, i < nw) →
      ∃ r, sponge (ins.map w ++ r) ∧ ∀ i < nout, w (nw + i) = r.getD i 0#64
  | .tread c key tbl _ n => c < nw → key < nw → (w c).getLsbD 0 = true →
      ∃ j < (normTbl n tbl).length, w key = BitVec.ofNat 64 j ∧
        ∀ i < n, w (nw + i) = ((normTbl n tbl).getD j []).getD i 0#64
  | .call c k a0 a1 cs _ => c < nw → k < nw → a0 < nw → a1 < nw → (∀ i ∈ cs, i < nw) →
      (w c).getLsbD 0 = true → ∃ f rep, (Query.call (w k) (w a0) (w a1) f (cs.map w), rep) ∈ L ∧
        rep.getD 2 0#64 = 0#64 ∧ w nw = rep.getD 0 0#64
  | .callRow0 c src a0 a1 cs => c < nw → a0 < nw → a1 < nw → (∀ i ∈ cs, i < nw) →
      (w c).getLsbD 0 = true → ∃ f rep, (Query.call (BitVec.ofNat 64 src) (w a0) (w a1) f (cs.map w), rep) ∈ L ∧
        rep.getD 2 0#64 = 0#64 ∧ w nw = rep.getD 0 0#64
  | _ => True

def outsSum : List SOp → Nat
  | [] => 0
  | op :: rest => op.outs + outsSum rest

/-- Every operation's equation, the first at value id `nw`. -/
def OpsSat (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (L : List (Query × Reply)) (w : Nat → BitVec 64) : Nat → List SOp → Prop
  | _, [] => True
  | nw, op :: rest => OpSat heap sponge L w nw op ∧ OpsSat heap sponge L w (nw + op.outs) rest

theorem pushAll_nil (es : ESt) : es.pushAll [] = es := by
  cases es
  simp only [ESt.pushAll, List.append_nil]

theorem getD_map_range {α : Type} (f : Nat → α) (d : α) (n i : Nat) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- The facts of one step whose effect gives the state `e'`, which is then
extended by the values `V`. -/
theorem push_facts (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (es e' : ESt) (xs : List BinExt320) (p : ESt × List BinExt320) (V : List (BitVec 64)) (n : Nat)
    (P : List (Query × Reply) → (Nat → BitVec 64) → Prop)
    (hp : p = (e'.pushAll V, xs)) (hn : V.length = n) (hv : e'.vals = es.vals) (hl : es.log <+: e'.log)
    (hP : e'.status = 0#64 → (∀ q ∈ e'.log, ReplyOk heap sponge q) →
      es.status = 0#64 ∧ ∀ L, e'.log <+: L → ∀ w : Nat → BitVec 64, (∀ a < es.vals.length, w a = es.v a) →
        (∀ k < V.length, w (es.vals.length + k) = V.getD k 0#64) → P L w) :
    p.2 = xs ∧ p.1.vals.length = es.vals.length + n ∧ (∀ i < es.vals.length, p.1.v i = es.v i) ∧
    es.log <+: p.1.log ∧
    (p.1.status = 0#64 → (∀ q ∈ p.1.log, ReplyOk heap sponge q) →
      es.status = 0#64 ∧ (∀ q ∈ es.log, ReplyOk heap sponge q) ∧
      ∀ L, p.1.log <+: L → ∀ w : Nat → BitVec 64, (∀ i < p.1.vals.length, w i = p.1.v i) → P L w) := by
  subst hp hn
  have hlen : (e'.pushAll V).vals.length = es.vals.length + V.length := by
    rw [pushAll_vals, List.length_append, hv]
  have hold : ∀ i < es.vals.length, (e'.pushAll V).v i = es.v i := fun i hi => by
    rw [v_pushAll_old _ _ _ (hv ▸ hi)]
    simp only [ESt.v, hv]
  refine ⟨rfl, hlen, hold, hl, fun hst hlog => ?_⟩
  obtain ⟨h1, h3⟩ := hP hst hlog
  refine ⟨h1, fun q hq => hlog q (hl.subset hq), fun L hL w hw => h3 L hL w (fun a ha => ?_) (fun k hk => ?_)⟩
  · rw [hw a (by rw [hlen]; omega), hold a ha]
  · rw [hw _ (by rw [hlen]; omega), ← hv]
    exact v_pushAll_new e' V k

theorem runs_status (es : ESt) (c : BitVec 64) (h : es.runs c = true) : es.status = 0#64 := by
  simp only [ESt.runs, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem runs_of_bit (es : ESt) (c : BitVec 64) (hs : es.status = 0#64) (hb : c.getLsbD 0 = true) :
    es.runs c = true := by
  simp only [ESt.runs, hs, decide_true, Bool.true_and, hb]

/-- **One operation.** It appends `op.outs` values, keeps the earlier ones and
the field values, and extends the log; if the status after it is `0` and the
log is allowed, the same held before it, and every valuation that agrees with
the values after it satisfies the operation's equation against every log that
extends the one after it. -/
theorem step_sat (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (op : SOp) (hs : simple op = true) (es : ESt) (xs : List BinExt320) :
    (estepX (es, xs) op).2 = xs ∧
    (estepX (es, xs) op).1.vals.length = es.vals.length + op.outs ∧
    (∀ i < es.vals.length, (estepX (es, xs) op).1.v i = es.v i) ∧
    es.log <+: (estepX (es, xs) op).1.log ∧
    ((estepX (es, xs) op).1.status = 0#64 → (∀ q ∈ (estepX (es, xs) op).1.log, ReplyOk heap sponge q) →
      es.status = 0#64 ∧ (∀ q ∈ es.log, ReplyOk heap sponge q) ∧
      ∀ L, (estepX (es, xs) op).1.log <+: L → ∀ w : Nat → BitVec 64,
        (∀ i < (estepX (es, xs) op).1.vals.length, w i = (estepX (es, xs) op).1.v i) →
        OpSat heap sponge L w es.vals.length op) := by
  cases op with
  | const c =>
    exact push_facts heap sponge es es xs _ [c] 1 (fun L w => OpSat heap sponge L w es.vals.length (.const c))
      rfl rfl rfl (List.prefix_refl _) (fun hst _ => ⟨hst, fun _ _ w _ hnew => hnew 0 Nat.zero_lt_one⟩)
  | xor a b =>
    exact push_facts heap sponge es es xs _ [es.v a ^^^ es.v b] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.xor a b)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha hb => by
        rw [hold a ha, hold b hb]; exact hnew 0 Nat.zero_lt_one⟩)
  | and a b =>
    exact push_facts heap sponge es es xs _ [es.v a &&& es.v b] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.and a b)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha hb => by
        rw [hold a ha, hold b hb]; exact hnew 0 Nat.zero_lt_one⟩)
  | or a b =>
    exact push_facts heap sponge es es xs _ [es.v a ||| es.v b] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.or a b)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha hb => by
        rw [hold a ha, hold b hb]; exact hnew 0 Nat.zero_lt_one⟩)
  | not a =>
    exact push_facts heap sponge es es xs _ [~~~es.v a] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.not a)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha => by
        rw [hold a ha]; exact hnew 0 Nat.zero_lt_one⟩)
  | add a b =>
    exact push_facts heap sponge es es xs _ [es.v a + es.v b] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.add a b)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha hb => by
        rw [hold a ha, hold b hb]; exact hnew 0 Nat.zero_lt_one⟩)
  | shift a sop =>
    exact push_facts heap sponge es es xs _ [sop.eval (es.v a)] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.shift a sop)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha => by
        rw [hold a ha]; exact hnew 0 Nat.zero_lt_one⟩)
  | ltu a b =>
    exact push_facts heap sponge es es xs _ [maskOf (decide ((es.v a).toNat < (es.v b).toNat))] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.ltu a b)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha hb => by
        rw [hold a ha, hold b hb]; exact hnew 0 Nat.zero_lt_one⟩)
  | isZero a =>
    exact push_facts heap sponge es es xs _ [maskOf (decide (es.v a = 0#64))] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.isZero a)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha => by
        rw [hold a ha]; exact hnew 0 Nat.zero_lt_one⟩)
  | neZero a =>
    exact push_facts heap sponge es es xs _ [maskOf (decide (es.v a ≠ 0#64))] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.neZero a)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha => by
        rw [hold a ha]; exact hnew 0 Nat.zero_lt_one⟩)
  | bit0 a =>
    exact push_facts heap sponge es es xs _ [maskOf ((es.v a).getLsbD 0)] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.bit0 a)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew ha => by
        rw [hold a ha]; exact hnew 0 Nat.zero_lt_one⟩)
  | mux m t f =>
    exact push_facts heap sponge es es xs _ [if (es.v m).getLsbD 0 then es.v t else es.v f] 1
      (fun L w => OpSat heap sponge L w es.vals.length (.mux m t f)) rfl rfl rfl (List.prefix_refl _)
      (fun hst _ => ⟨hst, fun _ _ w hold hnew hm ht hf => by
        rw [hold m hm, hold t ht, hold f hf]; exact hnew 0 Nat.zero_lt_one⟩)
  | trap c =>
    refine push_facts heap sponge es (trapOp (es.runs (es.v c)) es) xs _ [] 0
      (fun L w => OpSat heap sponge L w es.vals.length (.trap c)) ?_ rfl (trapOp_vals _ _)
      (by rw [trapOp_log]; exact List.prefix_refl _) (fun hst _ => ?_)
    · rw [pushAll_nil]; rfl
    · obtain ⟨hen, hst0⟩ := trapOp_status_zero _ _ hst
      refine ⟨hst0, fun _ _ w hold _ hc => ?_⟩
      rw [hold c hc]
      simpa only [ESt.runs, hst0, decide_true, Bool.true_and] using hen
  | consRead c p =>
    by_cases hen : es.runs (es.v c) = true
    · refine push_facts heap sponge es (es.ask (.read (es.v p))) xs _
        [es.reply.getD 0 0#64, es.reply.getD 1 0#64] 2
        (fun L w => OpSat heap sponge L w es.vals.length (.consRead c p)) ?_ rfl rfl (List.prefix_append _ _)
        (fun hst hlog => ?_)
      · show (readOp (es.runs (es.v c)) (es.v p) es, xs) = _
        rw [hen]; rfl
      · have hr : es.reply = [(heap (es.v p)).1, (heap (es.v p)).2] :=
          hlog (.read (es.v p), es.reply) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        refine ⟨hst, fun _ _ w hold hnew _ hp _ => ?_⟩
        have h0 := hnew 0 Nat.zero_lt_two
        have h1 := hnew 1 Nat.one_lt_two
        rw [hr] at h0 h1
        rw [hold p hp]
        exact ⟨h0, h1⟩
    · refine push_facts heap sponge es es xs _ [0#64, 0#64] 2
        (fun L w => OpSat heap sponge L w es.vals.length (.consRead c p)) ?_ rfl rfl (List.prefix_refl _)
        (fun hst _ => ⟨hst, fun _ _ w hold _ hc _ hbit => ?_⟩)
      · show (readOp (es.runs (es.v c)) (es.v p) es, xs) = _
        rw [Bool.not_eq_true] at hen
        rw [hen]; rfl
      · rw [hold c hc] at hbit
        exact absurd (runs_of_bit es _ hst hbit) hen
  | hashAl ins nout =>
    refine push_facts heap sponge es (es.ask (.hash (ins.map es.v) nout)) xs _
      ((List.range nout).map fun i => es.reply.getD i 0#64) nout
      (fun L w => OpSat heap sponge L w es.vals.length (.hashAl ins nout)) rfl
      (by rw [List.length_map, List.length_range]) rfl (List.prefix_append _ _) (fun hst hlog => ?_)
    have hr : sponge (ins.map es.v ++ es.reply) :=
      (hlog (.hash (ins.map es.v) nout, es.reply) (List.mem_append_right _ (List.mem_singleton.mpr rfl))).2
    refine ⟨hst, fun _ _ w hold hnew hins => ⟨es.reply, ?_, ?_⟩⟩
    · rw [List.map_congr_left (fun i hi => hold i (hins i hi))]
      exact hr
    · intro i hi
      rw [hnew i (by rw [List.length_map, List.length_range]; exact hi), getD_map_range _ _ _ _ hi]
  | tread c key tbl pos n =>
    by_cases hen : es.runs (es.v c) = true
    · refine push_facts heap sponge es (es.ask (.table (normTbl n tbl) (es.v key))) xs _
        ((List.range n).map fun i => es.reply.getD i 0#64) n
        (fun L w => OpSat heap sponge L w es.vals.length (.tread c key tbl pos n)) ?_
        (by rw [List.length_map, List.length_range]) rfl (List.prefix_append _ _) (fun hst hlog => ?_)
      · show (treadOp (es.runs (es.v c)) (normTbl n tbl) (es.v key) n es, xs) = _
        rw [hen]; rfl
      · obtain ⟨j, hj, hkey, hr⟩ : ∃ j < (normTbl n tbl).length, es.v key = BitVec.ofNat 64 j ∧
            es.reply = (normTbl n tbl).getD j [] :=
          hlog (.table (normTbl n tbl) (es.v key), es.reply)
            (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        refine ⟨hst, fun _ _ w hold hnew _ hk _ => ⟨j, hj, by rw [hold key hk]; exact hkey, fun i hi => ?_⟩⟩
        rw [hnew i (by rw [List.length_map, List.length_range]; exact hi), getD_map_range _ _ _ _ hi, hr]
    · refine push_facts heap sponge es es xs _ ((List.range n).map fun _ => 0#64) n
        (fun L w => OpSat heap sponge L w es.vals.length (.tread c key tbl pos n)) ?_
        (by rw [List.length_map, List.length_range]) rfl (List.prefix_refl _)
        (fun hst _ => ⟨hst, fun _ _ w hold _ hc _ hbit => ?_⟩)
      · show (treadOp (es.runs (es.v c)) (normTbl n tbl) (es.v key) n es, xs) = _
        rw [Bool.not_eq_true] at hen
        rw [hen]; rfl
      · rw [hold c hc] at hbit
        exact absurd (runs_of_bit es _ hst hbit) hen
  | call c k a0 a1 cs adj =>
    by_cases hen : es.runs (es.v c) = true
    · refine push_facts heap sponge es
        ({ es.ask (.call (es.v k) (es.v a0) (es.v a1) es.fuel (cs.map es.v)) with
          fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt) xs _ [es.reply.getD 0 0#64] 1
        (fun L w => OpSat heap sponge L w es.vals.length (.call c k a0 a1 cs adj)) ?_ rfl rfl
        (List.prefix_append _ _) (fun hst _ => ⟨runs_status es _ hen, fun L hL w hold hnew _ hk ha0 ha1 hcs _ =>
          ⟨es.fuel, es.reply, ?_, hst, hnew 0 Nat.zero_lt_one⟩⟩)
      · show (callOp (es.runs (es.v c)) (es.v k) (es.v a0) (es.v a1) (cs.map es.v) es, xs) = _
        rw [hen]; rfl
      · rw [hold k hk, hold a0 ha0, hold a1 ha1, List.map_congr_left (fun i hi => hold i (hcs i hi))]
        exact hL.subset (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    · refine push_facts heap sponge es es xs _ [0#64] 1
        (fun L w => OpSat heap sponge L w es.vals.length (.call c k a0 a1 cs adj)) ?_ rfl rfl (List.prefix_refl _)
        (fun hst _ => ⟨hst, fun _ _ w hold _ hc _ _ _ _ hbit => ?_⟩)
      · show (callOp (es.runs (es.v c)) (es.v k) (es.v a0) (es.v a1) (cs.map es.v) es, xs) = _
        rw [Bool.not_eq_true] at hen
        rw [hen]; rfl
      · rw [hold c hc] at hbit
        exact absurd (runs_of_bit es _ hst hbit) hen
  | callRow0 c src a0 a1 cs =>
    by_cases hen : es.runs (es.v c) = true
    · refine push_facts heap sponge es
        ({ es.ask (.call (BitVec.ofNat 64 src) (es.v a0) (es.v a1) es.fuel (cs.map es.v)) with
          fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt) xs _ [es.reply.getD 0 0#64] 1
        (fun L w => OpSat heap sponge L w es.vals.length (.callRow0 c src a0 a1 cs)) ?_ rfl rfl
        (List.prefix_append _ _) (fun hst _ => ⟨runs_status es _ hen, fun L hL w hold hnew _ ha0 ha1 hcs _ =>
          ⟨es.fuel, es.reply, ?_, hst, hnew 0 Nat.zero_lt_one⟩⟩)
      · show (callOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es, xs) = _
        rw [hen]; rfl
      · rw [hold a0 ha0, hold a1 ha1, List.map_congr_left (fun i hi => hold i (hcs i hi))]
        exact hL.subset (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    · refine push_facts heap sponge es es xs _ [0#64] 1
        (fun L w => OpSat heap sponge L w es.vals.length (.callRow0 c src a0 a1 cs)) ?_ rfl rfl
        (List.prefix_refl _) (fun hst _ => ⟨hst, fun _ _ w hold _ hc _ _ _ hbit => ?_⟩)
      · show (callOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es, xs) = _
        rw [Bool.not_eq_true] at hen
        rw [hen]; rfl
      · rw [hold c hc] at hbit
        exact absurd (runs_of_bit es _ hst hbit) hen
  | _ => exact absurd hs Bool.false_ne_true

/-- **A run of operations.** The structural facts of `step_sat` for the whole
list; and if the status after the run is `0` and the log is allowed, the same
held before it and the final values satisfy every operation's equation against
the final log. -/
theorem run_sat (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) :
    ∀ (ops : List SOp), ops.all simple = true → ∀ (es : ESt) (xs : List BinExt320),
      (ops.foldl estepX (es, xs)).2 = xs ∧
      (ops.foldl estepX (es, xs)).1.vals.length = es.vals.length + outsSum ops ∧
      (∀ i < es.vals.length, (ops.foldl estepX (es, xs)).1.v i = es.v i) ∧
      es.log <+: (ops.foldl estepX (es, xs)).1.log ∧
      ((ops.foldl estepX (es, xs)).1.status = 0#64 →
        (∀ q ∈ (ops.foldl estepX (es, xs)).1.log, ReplyOk heap sponge q) →
        es.status = 0#64 ∧ (∀ q ∈ es.log, ReplyOk heap sponge q) ∧
        OpsSat heap sponge (ops.foldl estepX (es, xs)).1.log (ops.foldl estepX (es, xs)).1.v es.vals.length ops)
  | [], _, es, xs => ⟨rfl, rfl, fun _ _ => rfl, List.prefix_refl _, fun hst hlog => ⟨hst, hlog, trivial⟩⟩
  | op :: rest, hall, es, xs => by
    rw [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨h2, hlen, hold, hpre, hcond⟩ := step_sat heap sponge op hall.1 es xs
    obtain ⟨e1, he1⟩ : ∃ e1, estepX (es, xs) op = (e1, xs) := ⟨_, Prod.ext rfl h2⟩
    simp only [he1] at hlen hold hpre hcond
    obtain ⟨i2, ilen, iold, ipre, icond⟩ := run_sat heap sponge rest hall.2 e1 xs
    rw [List.foldl_cons, he1]
    refine ⟨i2, ?_, fun i hi => ?_, hpre.trans ipre, fun hst hlog => ?_⟩
    · rw [ilen, hlen]
      show _ = es.vals.length + (op.outs + outsSum rest)
      omega
    · rw [iold i (by rw [hlen]; omega)]
      exact hold i hi
    · obtain ⟨s1, l1, sat1⟩ := icond hst hlog
      obtain ⟨s0, l0, sat0⟩ := hcond s1 l1
      rw [hlen] at sat1
      exact ⟨s0, l0, sat0 _ ipre _ iold, sat1⟩

/-! ## Reading the equations of a row -/

theorem outs_const (c : BitVec 64) : (SOp.const c).outs = 1 := rfl
theorem outs_xor (a b : Nat) : (SOp.xor a b).outs = 1 := rfl
theorem outs_and (a b : Nat) : (SOp.and a b).outs = 1 := rfl
theorem outs_or (a b : Nat) : (SOp.or a b).outs = 1 := rfl
theorem outs_add (a b : Nat) : (SOp.add a b).outs = 1 := rfl
theorem outs_shift (a : Nat) (o : PanZk.Zkvm.WordCompile.ShiftOp) : (SOp.shift a o).outs = 1 := rfl
theorem outs_ltu (a b : Nat) : (SOp.ltu a b).outs = 1 := rfl
theorem outs_isZero (a : Nat) : (SOp.isZero a).outs = 1 := rfl
theorem outs_neZero (a : Nat) : (SOp.neZero a).outs = 1 := rfl
theorem outs_bit0 (a : Nat) : (SOp.bit0 a).outs = 1 := rfl
theorem outs_mux (m t f : Nat) : (SOp.mux m t f).outs = 1 := rfl
theorem outs_trap (c : Nat) : (SOp.trap c).outs = 0 := rfl
theorem outs_consRead (c p : Nat) : (SOp.consRead c p).outs = 2 := rfl
theorem outs_hashAl (ins : List Nat) (n : Nat) : (SOp.hashAl ins n).outs = n := rfl
theorem outs_tread (c key : Nat) (tbl : List (List (BitVec 64))) (pos : StaticAt) (n : Nat) :
    (SOp.tread c key tbl pos n).outs = n := rfl

theorem outsSum_append (a b : List SOp) : outsSum (a ++ b) = outsSum a + outsSum b := by
  induction a with
  | nil => simp only [List.nil_append, outsSum, Nat.zero_add]
  | cons op a ih => simp only [List.cons_append, outsSum, ih, Nat.add_assoc]

theorem outsSum_flatMap (f : Nat → List SOp) (m : Nat) (hm : ∀ i, outsSum (f i) = m) :
    ∀ n, outsSum ((List.range n).flatMap f) = m * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, outsSum_append, outsSum_flatMap f m hm n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hm, Nat.mul_succ]

section Sat

variable (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (L : List (Query × Reply))
  (w : Nat → BitVec 64)

theorem opsSat_append (a b : List SOp) : ∀ nw, OpsSat heap sponge L w nw (a ++ b) ↔
    OpsSat heap sponge L w nw a ∧ OpsSat heap sponge L w (nw + outsSum a) b := by
  induction a with
  | nil => intro nw; simp only [List.nil_append, OpsSat, outsSum, Nat.add_zero, true_and]
  | cons op a ih =>
    intro nw
    simp only [List.cons_append, OpsSat, outsSum, ih, Nat.add_assoc, and_assoc]

theorem opsSat_flatMap (f : Nat → List SOp) (m : Nat) (hm : ∀ i, outsSum (f i) = m) :
    ∀ n nw, OpsSat heap sponge L w nw ((List.range n).flatMap f) ↔
      ∀ i < n, OpsSat heap sponge L w (nw + m * i) (f i)
  | 0, nw => by
    simp only [List.range_zero, List.flatMap_nil, OpsSat, true_iff]
    intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | n + 1, nw => by
    rw [List.range_succ, List.flatMap_append, opsSat_append, opsSat_flatMap f m hm n, outsSum_flatMap f m hm n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem eval_srl1 (x : BitVec 64) : (PanZk.Zkvm.WordCompile.ShiftOp.srl 1).eval x = x >>> 1 := rfl
theorem eval_srl8 (x : BitVec 64) : (PanZk.Zkvm.WordCompile.ShiftOp.srl 8).eval x = x >>> 8 := rfl
theorem eval_sll1 (x : BitVec 64) : (PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval x = x <<< 1 := rfl
theorem eval_sll4 (x : BitVec 64) : (PanZk.Zkvm.WordCompile.ShiftOp.sll 4).eval x = x <<< 4 := rfl

/-- Word `m` of the cells from `ca`: half `m % 2` of cell `ca + m / 2`. -/
def cellWord (ca : BitVec 64) (m : Nat) : BitVec 64 :=
  if m % 2 = 0 then (heap (ca + BitVec.ofNat 64 (m / 2))).1 else (heap (ca + BitVec.ofNat 64 (m / 2))).2

/-- **A dynamic stream read.** Under an enabled reader, the `n` selected
words are the words from the parity of the address on, in the cells from the
address shifted right by one. -/
theorem dyn_sat (en wa nw n : Nat) (hn : n ≤ 17) (hen : en < nw) (hwa : wa < nw)
    (hbit : (w en).getLsbD 0 = true) (h : OpsSat heap sponge L w nw (dynOps en wa nw n)) :
    ∀ j < n, w (nw + 36 + j) = cellWord heap (w wa >>> 1) ((if (w wa).getLsbD 0 then 1 else 0) + j) := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have hcell : ∀ i, outsSum (cellOps en nw i) = 4 := fun i => rfl
  have hmux : ∀ j, outsSum [SOp.mux wa (wordId nw (j + 1)) (wordId nw j)] = 1 := fun j => rfl
  have h4 : outsSum [SOp.const 0#64, SOp.shift wa (.srl 1), SOp.consRead en (nw + 1)] = 4 := rfl
  unfold dynOps at h
  rw [opsSat_append, opsSat_append, opsSat_flatMap heap sponge L w _ 4 hcell,
    opsSat_flatMap heap sponge L w _ 1 hmux, outsSum_append, outsSum_flatMap _ 4 hcell, h4] at h
  obtain ⟨⟨h0, hcells⟩, hmuxes⟩ := h
  simp only [OpsSat, OpSat, outs_const, outs_shift] at h0
  obtain ⟨_, hca, hc0, -⟩ := h0
  have hca' : w (nw + 1) = w wa >>> 1 := by rw [hca (by omega), eval_srl1]
  have hc0' := hc0 (by omega) (by omega) hbit
  have hword : ∀ m < 18, w (wordId nw m) = cellWord heap (w (nw + 1)) m := by
    intro m hm
    by_cases hm0 : m / 2 = 0
    · unfold cellWord
      rw [hm0, BitVec.add_zero]
      rcases Nat.mod_two_eq_zero_or_one m with hp | hp
      · rw [ite_eq_left hp, wc (show wordId nw m = nw + 1 + 1 by unfold wordId; omega)]; exact hc0'.1
      · rw [ite_eq_right (by omega), wc (show wordId nw m = nw + 1 + 1 + 1 by unfold wordId; omega)]; exact hc0'.2
    · obtain ⟨i, hi⟩ : ∃ i, m / 2 = i + 1 := ⟨m / 2 - 1, by omega⟩
      have hi8 : i < 8 := by omega
      have hc := hcells i hi8
      simp only [cellOps, OpsSat, OpSat, outs_const, outs_add] at hc
      obtain ⟨hk, hadd, hrd, -⟩ := hc
      have hptr : w (nw + 5 + 4 * i) = w (nw + 1) + BitVec.ofNat 64 (i + 1) := by
        rw [wc (show nw + 5 + 4 * i = nw + 4 + 4 * i + 1 by omega), hadd (by omega) (by omega), hk]
      have hrd' := hrd (by omega) (by omega) hbit
      rw [hptr] at hrd'
      unfold cellWord
      rw [hi]
      rcases Nat.mod_two_eq_zero_or_one m with hp | hp
      · rw [ite_eq_left hp, wc (show wordId nw m = nw + 4 + 4 * i + 1 + 1 by unfold wordId; omega)]; exact hrd'.1
      · rw [ite_eq_right (by omega), wc (show wordId nw m = nw + 4 + 4 * i + 1 + 1 + 1 by unfold wordId; omega)]
        exact hrd'.2
  intro j hj
  have hm := hmuxes j hj
  simp only [OpsSat, OpSat] at hm
  have hm' := hm.1 (by omega) (by unfold wordId; omega) (by unfold wordId; omega)
  rw [wc (show nw + 36 + j = nw + (4 + 4 * 8) + 1 * j by omega), hm', ← hca']
  cases (w wa).getLsbD 0
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.zero_add]
    exact hword j (by omega)
  · rw [ite_eq_left rfl, ite_eq_left rfl, Nat.add_comm 1 j]
    exact hword (j + 1) (by omega)

/-- **Stream addresses.** The word address `2 p + a` of a stream at cell
pointer `p`, without overflow, selects word `a + j` of the stream. -/
theorem stream_addr (p : BitVec 64) (a j : Nat) (h : 2 * p.toNat + a < 2 ^ 64) :
    cellWord heap ((p <<< 1 + BitVec.ofNat 64 a) >>> 1)
        ((if (p <<< 1 + BitVec.ofNat 64 a).getLsbD 0 then 1 else 0) + j) = heapStream heap p (a + j) := by
  have hp := p.isLt
  have ht : (p <<< 1 + BitVec.ofNat 64 a).toNat = 2 * p.toNat + a := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hbit : (p <<< 1 + BitVec.ofNat 64 a).getLsbD 0 = decide (a % 2 = 1) := by
    rw [← BitVec.testBit_toNat, ht, Nat.testBit_zero]
    congr 1
    apply propext
    omega
  have hca : (p <<< 1 + BitVec.ofNat 64 a) >>> 1 = p + BitVec.ofNat 64 (a / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, ht, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hbit, hca]
  unfold cellWord heapStream
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases ha : a % 2 = 1
  · rw [decide_eq_true ha, ite_eq_left rfl]
    rw [show a / 2 + (1 + j) / 2 = (a + j) / 2 by omega]
    by_cases hj : (1 + j) % 2 = 0
    · rw [ite_eq_left hj, ite_eq_left (show (a + j) % 2 = 0 by omega)]
    · rw [ite_eq_right hj, ite_eq_right (show ¬ (a + j) % 2 = 0 by omega)]
  · rw [decide_eq_false ha, ite_eq_right Bool.false_ne_true, Nat.zero_add]
    rw [show a / 2 + j / 2 = (a + j) / 2 by omega]
    by_cases hj : j % 2 = 0
    · rw [ite_eq_left hj, ite_eq_left (show (a + j) % 2 = 0 by omega)]
    · rw [ite_eq_right hj, ite_eq_right (show ¬ (a + j) % 2 = 0 by omega)]

theorem maskOf_and (b : Bool) (x : BitVec 64) : maskOf b &&& x = if b then x else 0#64 := by
  cases b
  · simp only [maskOf, Bool.false_eq_true, ite_false, BitVec.zero_and]
  · simp only [maskOf, ite_true, BitVec.allOnes_and]

theorem maskOf_bit (b : Bool) : (maskOf b).getLsbD 0 = b := by
  cases b <;> decide

theorem toNat_small (i : Nat) (h : i < 2 ^ 64) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_xor_eq_zero (i j : Nat) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    (BitVec.ofNat 64 i ^^^ BitVec.ofNat 64 j = 0#64) = (i = j) := by
  apply propext
  rw [BitVec.xor_eq_zero_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_small i hi, toNat_small j hj] at this
  · rintro rfl; rfl

/-- **A padded word below 16.** -/
theorem pad_sat (i len : Nat) (hi : i < 16) (hlen : len ≤ 16) (h38 : w 38 = BitVec.ofNat 64 len)
    (h33 : w 33 = 0x30#64) (h : OpsSat heap sponge L w (95 + 8 * i) (padOps i)) :
    w (102 + 8 * i) = w (2 + i) ^^^ ((if i < len then w (79 + i) else 0#64) ^^^
      (if i = len then 0x30#64 else 0#64)) := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  simp only [padOps, OpsSat, OpSat, outs_const, outs_ltu, outs_and, outs_xor, outs_isZero] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  have e1 : w (95 + 8 * i + 1) = maskOf (decide (i < len)) := by
    rw [h1 (by omega) (by omega), h0, h38, toNat_small i (by omega), toNat_small len (by omega)]
  have e2 : w (95 + 8 * i + 2) = if i < len then w (79 + i) else 0#64 := by
    rw [wc (show 95 + 8 * i + 2 = 95 + 8 * i + 1 + 1 by omega), h2 (by omega) (by omega), e1, maskOf_and]
    simp only [decide_eq_true_eq]
  have e3 : w (95 + 8 * i + 3) = BitVec.ofNat 64 i ^^^ BitVec.ofNat 64 len := by
    rw [wc (show 95 + 8 * i + 3 = 95 + 8 * i + 1 + 1 + 1 by omega), h3 (by omega) (by omega), h0, h38]
  have e4 : w (95 + 8 * i + 4) = maskOf (decide (i = len)) := by
    rw [wc (show 95 + 8 * i + 4 = 95 + 8 * i + 1 + 1 + 1 + 1 by omega), h4 (by omega), e3]
    simp only [ofNat_xor_eq_zero i len (by omega) (by omega)]
  have e5 : w (95 + 8 * i + 5) = if i = len then 0x30#64 else 0#64 := by
    rw [wc (show 95 + 8 * i + 5 = 95 + 8 * i + 1 + 1 + 1 + 1 + 1 by omega), h5 (by omega) (by omega), e4, h33,
      maskOf_and]
    simp only [decide_eq_true_eq]
  have e6 : w (95 + 8 * i + 6) = w (95 + 8 * i + 2) ^^^ w (95 + 8 * i + 5) := by
    rw [wc (show 95 + 8 * i + 6 = 95 + 8 * i + 1 + 1 + 1 + 1 + 1 + 1 by omega), h6 (by omega) (by omega)]
  rw [wc (show 102 + 8 * i = 95 + 8 * i + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega), h7 (by omega) (by omega),
    wc (show 95 + 8 * i + 1 + 1 + 1 + 1 + 1 + 1 = 95 + 8 * i + 6 by omega), e6, e2, e5]

/-- **Word 16 of the padded block.** -/
theorem pad16_sat (len : Nat) (hlen : len ≤ 16) (h38 : w 38 = BitVec.ofNat 64 len)
    (h33 : w 33 = 0x30#64) (h : OpsSat heap sponge L w 223 pad16Ops) :
    w 228 = w 18 ^^^ ((if 16 = len then 0x30#64 else 0#64) ^^^ w 34) := by
  simp only [pad16Ops, OpsSat, OpSat, outs_const, outs_and, outs_xor, outs_isZero, Nat.reduceAdd,
    Nat.reduceLT, true_implies] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h
  rw [h5, h4, h3, h2, h1, h0, h38, h33, maskOf_and]
  simp only [ofNat_xor_eq_zero 16 len (by decide) (by omega), decide_eq_true_eq]

/-- **The comparison of the drawn words.** -/
theorem neq_sat (hen : (w 40).getLsbD 0 = true) (h : OpsSat heap sponge L w 311 neqOps) :
    ∀ i < 17, w (294 + i) = w (229 + i) := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have hx : ∀ i, outsSum [SOp.xor (294 + i) (229 + i)] = 1 := fun _ => rfl
  have ho : ∀ i, outsSum [SOp.or (329 + i) (313 + i)] = 1 := fun _ => rfl
  unfold neqOps at h
  simp only [opsSat_append, outsSum_append, opsSat_flatMap heap sponge L w _ 1 hx,
    opsSat_flatMap heap sponge L w _ 1 ho, outsSum_flatMap _ 1 hx, outsSum_flatMap _ 1 ho] at h
  obtain ⟨⟨⟨⟨-, hxs⟩, h329⟩, hors⟩, htail⟩ := h
  simp only [outsSum, outs_const, outs_or, Nat.reduceAdd, OpsSat, OpSat,
    outs_neZero, outs_and, Nat.reduceLT, true_implies, Nat.one_mul] at hxs h329 hors htail
  obtain ⟨h346, h347, htrap, -⟩ := htail
  have h345 : w 345 = 0#64 := by
    have := htrap
    rw [h347, BitVec.getLsbD_and, hen, Bool.true_and, h346, maskOf_bit, decide_eq_false_iff_not,
      Decidable.not_not] at this
    exact this
  have hx' : ∀ i < 17, w (312 + i) = w (294 + i) ^^^ w (229 + i) := fun i hi => by
    have := (hxs i hi).1 (by omega) (by omega)
    rwa [wc (show 311 + 1 + i = 312 + i by omega)] at this
  have hor' : ∀ i < 16, w (330 + i) = w (329 + i) ||| w (313 + i) := fun i hi => by
    have := (hors i hi).1 (by omega) (by omega)
    rwa [wc (show 329 + 1 + i = 330 + i by omega)] at this
  have h329' : w 329 = w 311 ||| w 312 := h329.1
  have chain : ∀ m ≤ 16, w (329 + m) = 0#64 → ∀ i ≤ m, w (312 + i) = 0#64 := by
    intro m
    induction m with
    | zero =>
      intro _ h0 i hi
      rw [show i = 0 by omega]
      rw [h329'] at h0
      exact (BitVec.or_eq_zero_iff.mp h0).2
    | succ m ih =>
      intro hm h0 i hi
      rw [wc (show 329 + (m + 1) = 330 + m by omega), hor' m (by omega)] at h0
      obtain ⟨ha, hb⟩ := BitVec.or_eq_zero_iff.mp h0
      rcases Nat.lt_or_ge i (m + 1) with hi' | hi'
      · exact ih (by omega) ha i (by omega)
      · rw [show i = m + 1 by omega, show 312 + (m + 1) = 313 + m by omega]
        exact hb
  intro i hi
  have := chain 16 (Nat.le_refl _) h345 i (by omega)
  rw [hx' i hi] at this
  exact BitVec.xor_eq_zero_iff.mp this

theorem desc_bits : ∀ len, len < 17 → ∀ sq : Bool,
    BitVec.ofNat 64 (len + if sq then 256 else 0) &&& 0xFF#64 = BitVec.ofNat 64 len ∧
    BitVec.ofNat 64 (len + if sq then 256 else 0) >>> 8 = (if sq then 1#64 else 0#64) := by
  decide +kernel

theorem sq_bits (sq : Bool) : maskOf ((if sq then 1#64 else 0#64).getLsbD 0) = maskOf sq ∧
    (if sq then 1#64 else 0#64) &&& 1#64 = BitVec.ofNat 64 (if sq then 1 else 0) := by
  cases sq <;> decide

/-- **The head of a row**: the constants, the call's block length and
drawn-from bit read from the table at the row's call index, and the absorbed
stream's word address. -/
theorem head_sat (regionId : Nat) (calls : List (Nat × Bool)) (k : Nat) (hk : k < calls.length)
    (hn : calls.length < 2 ^ 64) (h16 : calls[k].1 ≤ 16) (h0 : w 0 = BitVec.ofNat 64 k)
    (h : OpsSat heap sponge L w 31 (headOps regionId (calls.map callRow))) :
    w 31 = 1#64 ∧ w 33 = 0x30#64 ∧ w 34 = 0x8000000000000000#64 ∧ w 35 = BitVec.ofNat 64 regionId ∧
      w 38 = BitVec.ofNat 64 calls[k].1 ∧ w 39 = (if calls[k].2 then 1#64 else 0#64) ∧
      w 40 = maskOf calls[k].2 ∧ w 42 = w 29 <<< 1 + w 27 := by
  simp only [headOps, OpsSat, OpSat, outs_const, outs_tread, outs_and, outs_shift, outs_bit0,
    Nat.reduceAdd, Nat.reduceLT, true_implies] at h
  obtain ⟨h31, -, h33, h34, h35, htr, h37, h38, h39, h40, h41, h42, -⟩ := h
  obtain ⟨j, hj, hkey, hrow⟩ := htr (by rw [h31]; decide)
  have hjl : j < calls.length := by simpa only [normTbl, List.length_map] using hj
  have hjk : j = k := by
    have := congrArg BitVec.toNat (hkey.symm.trans h0)
    rwa [toNat_small j (by omega), toNat_small k (by omega)] at this
  subst hjk
  have h36 : w 36 = BitVec.ofNat 64 (calls[j].1 + if calls[j].2 then 256 else 0) := by
    have := hrow 0 (by decide)
    simp only [Nat.add_zero] at this
    rw [this]
    simp only [normTbl, normRow, callRow, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some, List.range_succ, List.range_zero,
      List.nil_append, List.map_cons, List.map_nil, List.getElem?_cons_zero]
  obtain ⟨hand, hshr⟩ := desc_bits calls[j].1 (by omega) calls[j].2
  refine ⟨h31, h33, h34, h35, ?_, ?_, ?_, ?_⟩
  · rw [h38, h37, h36, hand]
  · rw [h39, eval_srl8, h36, hshr]
  · rw [h40, h39, eval_srl8, h36, hshr, (sq_bits _).1]
  · rw [h42, h41, eval_sll1]

/-- **The tail of a row**: the next absorbed offset, call index, whether a
call follows and the next drawn-from count. -/
theorem tail_sat (h : OpsSat heap sponge L w 348 tailOps) :
    w 348 = w 27 + w 38 ∧ w 350 = w 0 + 1#64 ∧
      w 351 = maskOf (decide ((w 350).toNat < (w 1).toNat)) ∧ w 353 = w 28 + (w 39 &&& w 31) := by
  simp only [tailOps, OpsSat, OpSat, outs_const, outs_and, outs_add, outs_ltu, Nat.reduceAdd, Nat.reduceLT,
    true_implies] at h
  obtain ⟨h348, h349, h350, h351, h352, h353, -⟩ := h
  exact ⟨h348, by rw [h350, h349], h351, by rw [h353, h352]⟩

theorem squeeze_sat (h : OpsSat heap sponge L w 254 squeezeOffOps) :
    w 257 = w 30 <<< 1 + (w 28 <<< 4 + w 28) := by
  simp only [squeezeOffOps, OpsSat, OpSat, outs_add, outs_shift, Nat.reduceAdd, Nat.reduceLT, true_implies] at h
  obtain ⟨h254, h255, h256, h257, -⟩ := h
  rw [h257, h256, h255, h254, eval_sll1, eval_sll4]

/-- The permutation's input ids, by position. -/
def permId (i : Nat) : Nat := if i < 16 then 102 + 8 * i else if i = 16 then 228 else 2 + i

theorem permIds_eq : permIds = (List.range 25).map permId := by decide

theorem hash_sat (h : OpsSat heap sponge L w 229 [.hashAl permIds 25]) :
    ∃ r, sponge (permIds.map w ++ r) ∧ ∀ i < 25, w (229 + i) = r.getD i 0#64 := by
  simp only [OpsSat, OpSat] at h
  exact h.1 (by decide)

theorem outsSum_preOps (regionId : Nat) (tbl : List (List (BitVec 64))) :
    outsSum (headOps regionId tbl) = 12 ∧ outsSum (dynOps 31 42 43 16) = 52 ∧
      outsSum ((List.range 16).flatMap padOps) = 128 ∧ outsSum pad16Ops = 6 ∧
      outsSum [SOp.hashAl permIds 25] = 25 ∧ outsSum squeezeOffOps = 4 ∧ outsSum (dynOps 40 257 258 17) = 53 ∧
      outsSum neqOps = 37 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- The equations of `preOps`, by segment. -/
theorem pre_split (regionId : Nat) (tbl : List (List (BitVec 64)))
    (h : OpsSat heap sponge L w 31 (preOps regionId tbl)) :
    OpsSat heap sponge L w 31 (headOps regionId tbl) ∧ OpsSat heap sponge L w 43 (dynOps 31 42 43 16) ∧
      (∀ i < 16, OpsSat heap sponge L w (95 + 8 * i) (padOps i)) ∧ OpsSat heap sponge L w 223 pad16Ops ∧
      OpsSat heap sponge L w 229 [.hashAl permIds 25] ∧ OpsSat heap sponge L w 254 squeezeOffOps ∧
      OpsSat heap sponge L w 258 (dynOps 40 257 258 17) ∧ OpsSat heap sponge L w 311 neqOps ∧
      OpsSat heap sponge L w 348 tailOps := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := outsSum_preOps regionId tbl
  have hpad : ∀ i, outsSum (padOps i) = 8 := fun _ => rfl
  unfold preOps at h
  simp only [opsSat_append, outsSum_append, o1, o2, o3, o4, o5, o6, o7, o8,
    opsSat_flatMap heap sponge L w _ 8 hpad, Nat.reduceAdd] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
  exact ⟨a1, a2, fun i hi => by rw [show 95 + 8 * i = 43 + 52 + 8 * i by omega]; exact a3 i hi,
    a4, a5, a6, a7, a8, a9⟩

theorem sOff_eq (s : Nat) : BitVec.ofNat 64 s <<< 4 + BitVec.ofNat 64 s = BitVec.ofNat 64 (17 * s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The values of a row.** From the equations of `preOps` on a valuation
holding the row's inputs: the permutation step of the call, the drawn words
when it is drawn from, and the words the adjacent call and the return read. -/
theorem row_values (regionId : Nat) (calls : List (Nat × Bool)) (k aOff sCnt : Nat) (st : List (BitVec 64))
    (pAbs pSq : BitVec 64) (hk : k < calls.length) (hn : calls.length < 2 ^ 64) (h16 : calls[k].1 ≤ 16)
    (habs : 2 * pAbs.toNat + aOff < 2 ^ 64) (hsq : calls[k].2 = true → 2 * pSq.toNat + 17 * sCnt < 2 ^ 64)
    (h0 : w 0 = BitVec.ofNat 64 k) (h1 : w 1 = BitVec.ofNat 64 calls.length)
    (hst : ∀ i < 25, w (2 + i) = st.getD i 0#64) (h27 : w 27 = BitVec.ofNat 64 aOff)
    (h28 : w 28 = BitVec.ofNat 64 sCnt) (h29 : w 29 = pAbs) (h30 : w 30 = pSq)
    (h : OpsSat heap sponge L w 31 (preOps regionId (calls.map callRow))) :
    PermStep sponge (padBlock st (fun i => heapStream heap pAbs (aOff + i)) calls[k].1)
        ((List.range 25).map fun i => w (229 + i)) ∧
      (calls[k].2 = true → ∀ i < 17, heapStream heap pSq (17 * sCnt + i) = w (229 + i)) ∧
      w 35 = BitVec.ofNat 64 regionId ∧ w 350 = BitVec.ofNat 64 (k + 1) ∧
      w 351 = maskOf (decide (k + 1 < calls.length)) ∧
      w 348 = BitVec.ofNat 64 (aOff + calls[k].1) ∧
      nextIds.map w = (List.range 25).map (fun i => w (229 + i)) ++
        [BitVec.ofNat 64 (aOff + calls[k].1), BitVec.ofNat 64 (sCnt + if calls[k].2 then 1 else 0), pAbs, pSq] ∧
      w 31 = 1#64 := by
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8, S9⟩ := pre_split heap sponge L w regionId _ h
  obtain ⟨h31, h33, h34, h35, h38, h39, h40, h42⟩ := head_sat heap sponge L w regionId calls k hk hn h16 h0 S1
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have hmsg : ∀ j < 16, w (79 + j) = heapStream heap pAbs (aOff + j) := by
    intro j hj
    have := dyn_sat heap sponge L w 31 42 43 16 (by decide) (by decide) (by decide) (by rw [h31]; decide) S2 j hj
    rw [h42, h29, h27, stream_addr heap pAbs aOff j habs] at this
    rw [wc (show 79 + j = 43 + 36 + j by omega)]
    exact this
  have hpad : ∀ i < 16, w (102 + 8 * i) = w (2 + i) ^^^ ((if i < calls[k].1 then w (79 + i) else 0#64) ^^^
      (if i = calls[k].1 then 0x30#64 else 0#64)) := fun i hi =>
    pad_sat heap sponge L w i calls[k].1 hi h16 h38 h33 (S3 i hi)
  have h228 := pad16_sat heap sponge L w calls[k].1 h16 h38 h33 S4
  obtain ⟨rr, hsp, hout⟩ := hash_sat heap sponge L w S5
  have h257 := squeeze_sat heap sponge L w S6
  obtain ⟨t348, t350, t351, t353⟩ := tail_sat heap sponge L w S9
  have hperm : permIds.map w = padBlock st (fun i => heapStream heap pAbs (aOff + i)) calls[k].1 := by
    rw [permIds_eq, List.map_map]
    unfold padBlock
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_def]
    unfold permId
    by_cases hi16 : i < 16
    · rw [ite_eq_left hi16, hpad i hi16, hst i (by omega), hmsg i hi16, ite_eq_right (by omega : ¬ i = 16), BitVec.xor_zero]
    · by_cases he : i = 16
      · subst he
        rw [ite_eq_right (by decide), ite_eq_left rfl, h228, h34, hst 16 (by decide), ite_eq_right (by omega : ¬ 16 < calls[k].1),
          BitVec.zero_xor, ite_eq_left rfl]
      · rw [ite_eq_right hi16, ite_eq_right he, hst i (by omega), ite_eq_right (by omega : ¬ i < calls[k].1),
          ite_eq_right (by omega : ¬ i = calls[k].1), ite_eq_right he, BitVec.xor_zero, BitVec.xor_zero, BitVec.xor_zero]
  refine ⟨⟨rr, hperm ▸ hsp, List.map_congr_left fun i hi => hout i (List.mem_range.mp hi)⟩, ?_, h35, ?_, ?_, ?_, ?_, h31⟩
  · intro hsq1 i hi
    have hen : (w 40).getLsbD 0 = true := by rw [h40, hsq1, maskOf_bit]
    have hd := dyn_sat heap sponge L w 40 257 258 17 (by decide) (by decide) (by decide) hen S7 i hi
    rw [h257, h30, h28, sOff_eq, stream_addr heap pSq (17 * sCnt) i (hsq hsq1)] at hd
    rw [← hd, wc (show 258 + 36 + i = 294 + i by omega)]
    exact neq_sat heap sponge L w hen S8 i hi
  · rw [t350, h0, ← BitVec.ofNat_add]
  · rw [t351, t350, h0, h1, ← BitVec.ofNat_add, toNat_small (k + 1) (by omega), toNat_small _ hn]
  · rw [t348, h27, h38, ← BitVec.ofNat_add]
  · unfold nextIds
    rw [List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, Function.comp_def]
    rw [t348, t353, h27, h38, h28, h39, h31, (sq_bits _).2, h29, h30, ← BitVec.ofNat_add, ← BitVec.ofNat_add]

end Sat


/-! ## A row of the chain -/

theorem preOps_simple (regionId : Nat) (tbl : List (List (BitVec 64))) : (preOps regionId tbl).all simple = true := by
  kernel_rfl

theorem outsSum_preOps_total (regionId : Nat) (tbl : List (List (BitVec 64))) :
    outsSum (preOps regionId tbl) = 323 := by
  kernel_rfl

theorem preFin_simple (regionId : Nat) (tbl : List (List (BitVec 64))) :
    (preOps regionId tbl ++ finOps).all simple = true := by
  rw [List.all_append, preOps_simple]
  rfl

theorem outsSum_preFin (regionId : Nat) (tbl : List (List (BitVec 64))) :
    outsSum (preOps regionId tbl ++ finOps) = 326 := by
  rw [outsSum_append, outsSum_preOps_total]
  rfl

theorem outs_not' (a : Nat) : (SOp.not a).outs = 1 := rfl
theorem outs_call (c k a0 a1 : Nat) (cs : List Nat) (adj : Bool) : (SOp.call c k a0 a1 cs adj).outs = 1 := rfl

/-- **The hand-off's equations.** On the last row (`351` clear) the log holds a
call of the region after the chain's on the new state and the drawn stream's
pointer, whose reply has status `0`. -/
theorem fin_sat (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (L : List (Query × Reply)) (w : Nat → BitVec 64) (h : OpsSat heap sponge L w 354 finOps)
    (h351 : (w 351).getLsbD 0 = false) :
    ∃ f rep, (Query.call (w 35 + w 31) (w 350) (w 1) f
      ((List.range 25).map (fun i => w (229 + i)) ++ [w 30]), rep) ∈ L ∧ rep.getD 2 0#64 = 0#64 := by
  simp only [finOps, OpsSat, OpSat, outs_not', outs_add, Nat.reduceAdd, Nat.reduceLT, true_implies] at h
  obtain ⟨h354, h355, h356, -⟩ := h
  have hb : (w 354).getLsbD 0 = true := by
    rw [h354, BitVec.getLsbD_not, h351]
    rfl
  obtain ⟨f, rep, hmem, hst, -⟩ := h356 (fun i hi => by
    simp only [finIds, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hi
    omega) hb
  refine ⟨f, rep, ?_, hst⟩
  rw [h355] at hmem
  simpa only [finIds, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def] using hmem

theorem callOp_false (k a0 a1 : BitVec 64) (cs : List (BitVec 64)) (es : ESt) :
    callOp false k a0 a1 cs es = es.pushAll [0#64] := rfl

theorem callOp_true (k a0 a1 : BitVec 64) (cs : List (BitVec 64)) (es : ESt) :
    callOp true k a0 a1 cs es =
      ({ es.ask (.call k a0 a1 es.fuel cs) with fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } :
        ESt).pushAll [es.reply.getD 0 0#64] := rfl

theorem append_getD_lt (st tl : List (BitVec 64)) (i : Nat) (h : i < st.length) :
    (st ++ tl).getD i 0#64 = st.getD i 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem append_getD_ge (st tl : List (BitVec 64)) (i : Nat) :
    (st ++ tl).getD (st.length + i) 0#64 = tl.getD i 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A region whose operations end in the adjacent call and the return mux:
its outcome from the state after the other operations. -/
theorem evalSrc_callMux (src : SemSrc) (pre : List SOp)
    (hops : src.ops = pre ++ [.call 351 35 350 1 nextIds true, .mux 351 357 348]) (hret : src.ret = 358)
    (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply) :
    (evalSrc src a0 a1 fuelIn cs rs).status =
        (callOp ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.runs
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 351))
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 35)
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 350)
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 1)
          (nextIds.map (pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v)
          (pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1).status ∧
      (evalSrc src a0 a1 fuelIn cs rs).log =
        (callOp ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.runs
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 351))
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 35)
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 350)
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 1)
          (nextIds.map (pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v)
          (pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1).log ∧
      (evalSrc src a0 a1 fuelIn cs rs).ret =
        (let e2 := callOp ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.runs
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 351))
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 35)
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 350)
          ((pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v 1)
          (nextIds.map (pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1.v)
          (pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1
        if e2.status = 0#64 then
          (e2.pushAll [if (e2.v 351).getLsbD 0 then e2.v 357 else e2.v 348]).v 358 else 0#64) := by
  unfold evalSrc
  rw [hops, hret, List.foldl_append]
  exact ⟨rfl, rfl, rfl⟩

theorem ret_of_push (E0 : ESt) (x : BitVec 64) (hl : E0.vals.length = 357) (hb : (E0.v 351).getLsbD 0 = true) :
    ((E0.pushAll [x]).pushAll [if ((E0.pushAll [x]).v 351).getLsbD 0 then (E0.pushAll [x]).v 357
      else (E0.pushAll [x]).v 348]).v 358 = x := by
  have hl' : (E0.pushAll [x]).vals.length = 358 := by rw [pushAll_vals, List.length_append, hl]; rfl
  rw [← hl', v_pushAll_len, v_pushAll_old E0 [x] 351 (by rw [hl]; decide), hb, ite_eq_left rfl, ← hl, v_pushAll_len]
  rfl

/-- **One row.** A record of the replay region with status `0`, at call index
`k` with state `st`, absorbed offset `aOff` and drawn-from count `sCnt`,
permutes the padded block of call `k`; if the call is drawn from, the drawn
stream's next 17 words are the new rate words; if a call follows, the row's
adjacent call is a record of the region at index `k + 1` with the new state
and counters, status `0` and the row's return value; otherwise the row returns
the absorbed offset after the call and its hand-off is a record of the region
`regionId + 1` on the new state and the drawn stream's pointer, with status
`0`. -/
theorem row_sound (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (regionId : Nat) (calls : List (Nat × Bool))
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 regionId → src = replaySrc regionId calls)
    (hn : calls.length < 2 ^ 64) (pAbs pSq : BitVec 64) (k aOff sCnt : Nat) (st : List (BitVec 64))
    (hst : st.length = 25) (hk : k < calls.length) (h16 : calls[k].1 ≤ 16)
    (habs : 2 * pAbs.toNat + aOff < 2 ^ 64) (hsq : calls[k].2 = true → 2 * pSq.toNat + 17 * sCnt < 2 ^ 64)
    (r : SRec) (rcalls : List SRec) (hruns : Runs b heap sponge r rcalls)
    (hreg : r.region = BitVec.ofNat 64 regionId) (harg0 : r.arg0 = BitVec.ofNat 64 k)
    (harg1 : r.arg1 = BitVec.ofNat 64 calls.length)
    (hcarry : r.carry = st ++ [BitVec.ofNat 64 aOff, BitVec.ofNat 64 sCnt, pAbs, pSq]) (hstatus : r.status = 0#64) :
    ∃ st' : List (BitVec 64), st'.length = 25 ∧
      PermStep sponge (padBlock st (fun i => heapStream heap pAbs (aOff + i)) calls[k].1) st' ∧
      (calls[k].2 = true → ∀ i < 17, heapStream heap pSq (17 * sCnt + i) = st'.getD i 0#64) ∧
      (k + 1 < calls.length → ∃ r' ∈ rcalls, r'.region = BitVec.ofNat 64 regionId ∧
          r'.arg0 = BitVec.ofNat 64 (k + 1) ∧ r'.arg1 = BitVec.ofNat 64 calls.length ∧
          r'.carry = st' ++ [BitVec.ofNat 64 (aOff + calls[k].1),
            BitVec.ofNat 64 (sCnt + if calls[k].2 then 1 else 0), pAbs, pSq] ∧
          r'.status = 0#64 ∧ r'.ret = r.ret) ∧
      (¬ k + 1 < calls.length → r.ret = BitVec.ofNat 64 (aOff + calls[k].1) ∧
        ∃ r' ∈ rcalls, r'.region = BitVec.ofNat 64 (regionId + 1) ∧ r'.carry = st' ++ [pSq] ∧
          r'.status = 0#64) := by
  obtain ⟨src, hmem, hid, hcl, rs, hret, -, hst0, hcalls, hlog⟩ := hruns
  have hsrc' := hsrc src hmem (hid.trans hreg)
  have hops : src.ops = (preOps regionId (calls.map callRow) ++ finOps) ++
      [.call 351 35 350 1 nextIds true, .mux 351 357 348] := by
    rw [hsrc', replaySrc_ops]
  have hret358 : src.ret = 358 := by rw [hsrc', replaySrc_ret]
  rw [hsrc', replaySrc_ncarry] at hcl
  obtain ⟨eS, eL, eR⟩ := evalSrc_callMux src _ hops hret358 r.arg0 r.arg1 r.fuelIn r.carry rs
  rw [eS] at hst0
  rw [eL] at hcalls hlog
  rw [eR] at hret
  obtain ⟨R2, Rlen, Rold, -, Rcond⟩ :=
    run_sat heap sponge (preOps regionId (calls.map callRow) ++ finOps) (preFin_simple _ _)
      (einit src r.arg0 r.arg1 r.fuelIn r.carry rs) []
  have hl0 : (einit src r.arg0 r.arg1 r.fuelIn r.carry rs).vals.length = 31 := by
    show ([r.arg0, r.arg1] ++ r.carry).length = 31
    rw [List.length_append, hcl]; rfl
  have hv0 : ∀ i, (einit src r.arg0 r.arg1 r.fuelIn r.carry rs).v i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64 :=
    fun _ => rfl
  generalize (preOps regionId (calls.map callRow) ++ finOps).foldl estepX
      (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, []) = p1
    at R2 Rlen Rold Rcond hret hst0 hcalls hlog
  obtain ⟨e1, xs1⟩ := p1
  dsimp only at R2 Rlen Rold Rcond hret hst0 hcalls hlog
  have hlen1 : e1.vals.length = 357 := by rw [Rlen, hl0, outsSum_preFin]
  have hv : ∀ i < 31, e1.v i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64 := fun i hi => by
    rw [Rold i (by rw [hl0]; exact hi), hv0]
  have hw0 : e1.v 0 = BitVec.ofNat 64 k := by rw [hv 0 (by decide), ← harg0]; rfl
  have hw1 : e1.v 1 = BitVec.ofNat 64 calls.length := by rw [hv 1 (by decide), ← harg1]; rfl
  have hwc : ∀ i < 29, e1.v (2 + i) = r.carry.getD i 0#64 := fun i hi => by
    rw [hv (2 + i) (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, show 2 + i = i + 1 + 1 by omega,
      List.getElem?_cons_succ]
  have hwst : ∀ i < 25, e1.v (2 + i) = st.getD i 0#64 := fun i hi => by
    rw [hwc i (by omega), hcarry, append_getD_lt _ _ i (by omega)]
  have htl : ∀ j < 4, e1.v (27 + j) = [BitVec.ofNat 64 aOff, BitVec.ofNat 64 sCnt, pAbs, pSq].getD j 0#64 :=
    fun j hj => by
      rw [show 27 + j = 2 + (st.length + j) by omega, hwc _ (by omega), hcarry, append_getD_ge]
  have w27 : e1.v 27 = BitVec.ofNat 64 aOff := htl 0 (by decide)
  have w28 : e1.v 28 = BitVec.ofNat 64 sCnt := htl 1 (by decide)
  have w29 : e1.v 29 = pAbs := htl 2 (by decide)
  have w30 : e1.v 30 = pSq := htl 3 (by decide)
  have sat_of := fun (hs : e1.status = 0#64) (hl : ∀ q ∈ e1.log, ReplyOk heap sponge q) => by
    have h := (Rcond hs hl).2.2
    rw [hl0, opsSat_append, outsSum_preOps_total] at h
    exact h
  have vals_of := fun (hs : e1.status = 0#64) (hl : ∀ q ∈ e1.log, ReplyOk heap sponge q) =>
    row_values heap sponge e1.log e1.v regionId calls k aOff sCnt st pAbs pSq hk hn h16 habs hsq hw0 hw1 hwst w27 w28 w29
      w30 (sat_of hs hl).1
  have hst'len : ((List.range 25).map fun i => e1.v (229 + i)).length = 25 := by
    rw [List.length_map, List.length_range]
  have hst'get : ∀ i < 25, ((List.range 25).map fun i => e1.v (229 + i)).getD i 0#64 = e1.v (229 + i) :=
    fun i hi => getD_map_range _ _ _ _ hi
  have hmore : e1.status = 0#64 → e1.v 351 = maskOf (decide (k + 1 < calls.length)) →
      e1.runs (e1.v 351) = decide (k + 1 < calls.length) := fun hs h351 => by
    rw [ESt.runs, hs, h351, maskOf_bit]
    simp only [decide_true, Bool.true_and]
  cases hen : e1.runs (e1.v 351)
  · rw [hen, callOp_false] at hst0 hcalls hlog hret
    rw [pushAll_status] at hst0 hret
    rw [pushAll_log] at hlog hcalls
    have hs : e1.status = 0#64 := hst0.trans hstatus
    obtain ⟨hP, hD, h35, -, h351, h348, -, h31⟩ := vals_of hs hlog
    have hb : ¬ k + 1 < calls.length := by
      intro hlt
      rw [hmore hs h351, decide_eq_true hlt] at hen
      exact Bool.noConfusion hen
    have hbit : (e1.v 351).getLsbD 0 = false := by
      rw [h351, maskOf_bit, decide_eq_false hb]
    refine ⟨_, hst'len, hP, fun hq i hi => by rw [hst'get i (by omega)]; exact hD hq i hi,
      fun h => absurd h hb, fun _ => ⟨?_, ?_⟩⟩
    · have hE : (e1.pushAll [0#64]).vals.length = 358 := by
        rw [pushAll_vals, List.length_append, hlen1]; rfl
      rw [← hret, ite_eq_left hs, ← hE, v_pushAll_len, v_pushAll_old e1 [0#64] 351 (by rw [hlen1]; decide),
        v_pushAll_old e1 [0#64] 348 (by rw [hlen1]; decide)]
      rw [hbit]
      exact h348
    · obtain ⟨f, rep, hmem', hst2⟩ := fin_sat heap sponge e1.log e1.v (sat_of hs hlog).2 hbit
      refine ⟨⟨e1.v 35 + e1.v 31, e1.v 350, e1.v 1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64,
        (List.range 25).map (fun i => e1.v (229 + i)) ++ [e1.v 30]⟩, ?_, ?_, ?_, hst2⟩
      · rw [← hcalls]
        exact List.mem_filterMap.mpr ⟨_, hmem', rfl⟩
      · show e1.v 35 + e1.v 31 = _
        rw [h35, h31, BitVec.ofNat_add]
      · show _ ++ [e1.v 30] = _
        rw [w30]
  · rw [hen, callOp_true] at hst0 hcalls hlog hret
    rw [ESt.runs, Bool.and_eq_true, decide_eq_true_eq] at hen
    obtain ⟨hs, hbit⟩ := hen
    have hlog1 : ∀ q ∈ e1.log, ReplyOk heap sponge q := fun q hq => hlog q (List.mem_append_left _ hq)
    obtain ⟨hP, hD, h35, h350, h351, -, hnext, -⟩ := vals_of hs hlog1
    have hlt : k + 1 < calls.length := by
      rw [h351, maskOf_bit, decide_eq_true_eq] at hbit
      exact hbit
    refine ⟨_, hst'len, hP, fun hq i hi => by rw [hst'get i (by omega)]; exact hD hq i hi,
      fun _ => ?_, fun h => absurd hlt h⟩
    have hrc : (⟨e1.v 35, e1.v 350, e1.v 1, e1.fuel, e1.reply.getD 0 0#64, e1.reply.getD 1 0#64,
        e1.reply.getD 2 0#64, nextIds.map e1.v⟩ : SRec) ∈ rcalls := by
      rw [← hcalls]
      exact List.mem_filterMap.mpr ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
    have hst2 : e1.reply.getD 2 0#64 = 0#64 := hst0.trans hstatus
    refine ⟨_, hrc, h35, h350, hw1, hnext, hst2, ?_⟩
    rw [← hret]
    show e1.reply.getD 0 0#64 = if e1.reply.getD 2 0#64 = 0#64 then _ else _
    rw [ite_eq_left hst2]
    exact (ret_of_push _ _ hlen1 hbit).symm

/-! ## The hand-off region -/

theorem finishSrc_ops (regionId off : Nat) : (finishSrc regionId off).ops = finishOps off := by
  unfold finishSrc
  rw [regionC_ops]
  show ((finishOps off).reverse ++ []).reverse = _
  rw [List.append_nil, List.reverse_reverse]

theorem finishSrc_ncarry (regionId off : Nat) : (finishSrc regionId off).ncarry = 26 := regionC_ncarry ..

theorem finishSrc_regionId (regionId off : Nat) : (finishSrc regionId off).regionId = regionId :=
  regionC_regionId ..

theorem finishOps_simple (off : Nat) : (finishOps off).all simple = true := by
  simp [finishOps, simple, List.all_flatMap]

section Sat

variable (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (L : List (Query × Reply))
  (w : Nat → BitVec 64)

/-- **The hand-off's check.** From the equations of `finishOps off`: carried
word `j` is word `off + j` of the stream at the cell pointer in value `27`. -/
theorem finish_sat (off : Nat) (h : OpsSat heap sponge L w 28 (finishOps off)) :
    ∀ j < 25, w (2 + j) = if (off + j) % 2 = 0 then (heap (w 27 + BitVec.ofNat 64 ((off + j) / 2))).1
      else (heap (w 27 + BitVec.ofNat 64 ((off + j) / 2))).2 := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have hc4 : ∀ i, outsSum ([.const (BitVec.ofNat 64 (off / 2 + i)), .add 27 (29 + 4 * i), .consRead 28 (30 + 4 * i)] :
      List SOp) = 4 := fun _ => rfl
  have hx1 : ∀ j, outsSum [SOp.xor (finWord (off % 2 + j)) (2 + j)] = 1 := fun _ => rfl
  have ho1 : ∀ j, outsSum [SOp.or (106 + j) (81 + j)] = 1 := fun _ => rfl
  unfold finishOps at h
  simp only [opsSat_append, outsSum_append, opsSat_flatMap heap sponge L w _ 4 hc4,
    opsSat_flatMap heap sponge L w _ 1 hx1, opsSat_flatMap heap sponge L w _ 1 ho1, outsSum_flatMap _ 4 hc4,
    outsSum_flatMap _ 1 hx1, outsSum_flatMap _ 1 ho1, outsSum, outs_const, Nat.reduceAdd, Nat.reduceMul] at h
  obtain ⟨⟨⟨⟨⟨h28, hcells⟩, hxs⟩, h106⟩, hors⟩, htail⟩ := h
  simp only [OpsSat, OpSat, outsSum, outs_const, outs_or, outs_xor, outs_neZero, outs_trap, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceLT, true_implies, Nat.one_mul] at h28 hxs h106 hors htail
  obtain ⟨h132, htrap, -⟩ := htail
  have h131 : w 131 = 0#64 := by
    have := htrap
    rw [h132, maskOf_bit, decide_eq_false_iff_not, Decidable.not_not] at this
    exact this
  have hor' : ∀ j < 25, w (107 + j) = w (106 + j) ||| w (81 + j) := fun j hj => by
    have := (hors j hj).1 (by omega) (by omega)
    rwa [wc (show 107 + j = 106 + 1 + j by omega)]
  have chain : ∀ m < 25, w (107 + m) = 0#64 → ∀ i ≤ m, w (81 + i) = 0#64 := by
    intro m
    induction m with
    | zero =>
      intro _ h0 i hi
      rw [show i = 0 by omega]
      rw [hor' 0 (by decide)] at h0
      exact (BitVec.or_eq_zero_iff.mp h0).2
    | succ m ih =>
      intro hm h0 i hi
      rw [hor' (m + 1) hm, wc (show 106 + (m + 1) = 107 + m by omega)] at h0
      obtain ⟨ha, hb⟩ := BitVec.or_eq_zero_iff.mp h0
      rcases Nat.lt_or_ge i (m + 1) with hi' | hi'
      · exact ih (by omega) ha i (by omega)
      · rw [show i = m + 1 by omega, show 81 + (m + 1) = 81 + (m + 1) by omega]
        exact hb
  have hcell : ∀ m < 26, w (finWord m) = if m % 2 = 0 then (heap (w 27 + BitVec.ofNat 64 (off / 2 + m / 2))).1
      else (heap (w 27 + BitVec.ofNat 64 (off / 2 + m / 2))).2 := by
    intro m hm
    have hc := hcells (m / 2) (by omega)
    simp only [OpsSat, OpSat, outs_const, outs_add] at hc
    obtain ⟨hk, hadd, hrd, -⟩ := hc
    have hptr : w (30 + 4 * (m / 2)) = w 27 + BitVec.ofNat 64 (off / 2 + m / 2) := by
      rw [wc (show 30 + 4 * (m / 2) = 29 + 4 * (m / 2) + 1 by omega), hadd (by omega) (by omega), hk]
    have hrd' := hrd (by omega) (by omega) (by rw [h28.1]; decide)
    rw [hptr] at hrd'
    unfold finWord
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · rw [ite_eq_left hp, hp, Nat.add_zero, wc (show 31 + 4 * (m / 2) = 29 + 4 * (m / 2) + 1 + 1 by omega)]
      exact hrd'.1
    · rw [ite_eq_right (by omega), hp, wc (show 31 + 4 * (m / 2) + 1 = 29 + 4 * (m / 2) + 1 + 1 + 1 by omega)]
      exact hrd'.2
  intro j hj
  have hz := chain 24 (by decide) (by rw [wc (show 107 + 24 = 131 by rfl)]; exact h131) j (by omega)
  have hx := (hxs j hj).1 (by unfold finWord; omega) (by omega)
  rw [wc (show 81 + j = 81 + j by rfl)] at hx
  rw [hx] at hz
  have heq := BitVec.xor_eq_zero_iff.mp hz
  rw [← heq, hcell (off % 2 + j) (by omega), show (off + j) / 2 = off / 2 + (off % 2 + j) / 2 by omega]
  rcases Nat.mod_two_eq_zero_or_one (off % 2 + j) with hp | hp
  · rw [ite_eq_left hp, ite_eq_left (show (off + j) % 2 = 0 by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (show ¬ (off + j) % 2 = 0 by omega)]

end Sat

/-- **The hand-off.** A record of `finishSrc fid off` that runs with status
`0`, carrying a 25-word state and a cell pointer `pSq`, states that words
`off .. off + 24` of the stream at `pSq` are the state. -/
theorem finish_sound (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (fid off : Nat)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 fid → src = finishSrc fid off)
    (r : SRec) (rcalls : List SRec) (hruns : Runs b heap sponge r rcalls) (hreg : r.region = BitVec.ofNat 64 fid)
    (st : List (BitVec 64)) (hst : st.length = 25) (pSq : BitVec 64) (hcarry : r.carry = st ++ [pSq])
    (hstatus : r.status = 0#64) :
    ∀ j < 25, heapStream heap pSq (off + j) = st.getD j 0#64 := by
  obtain ⟨src, hmem, hid, hcl, rs, -, -, hst0, -, hlog⟩ := hruns
  have hsrc' := hsrc src hmem (hid.trans hreg)
  have hops : src.ops = finishOps off := by rw [hsrc', finishSrc_ops]
  rw [hsrc', finishSrc_ncarry] at hcl
  have eS : (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).status =
      (src.ops.foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1.status := rfl
  have eL : (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log =
      (src.ops.foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1.log := rfl
  rw [eS, hops] at hst0
  rw [eL, hops] at hlog
  obtain ⟨-, -, Rold, -, Rcond⟩ := run_sat heap sponge (finishOps off) (finishOps_simple off)
    (einit src r.arg0 r.arg1 r.fuelIn r.carry rs) []
  have hl0 : (einit src r.arg0 r.arg1 r.fuelIn r.carry rs).vals.length = 28 := by
    show ([r.arg0, r.arg1] ++ r.carry).length = 28
    rw [List.length_append, hcl]; rfl
  generalize (finishOps off).foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, []) = p
    at Rold Rcond hst0 hlog
  obtain ⟨e, xs⟩ := p
  dsimp only at Rold Rcond hst0 hlog
  have hsat := (Rcond (hst0.trans hstatus) hlog).2.2
  rw [hl0] at hsat
  have hv : ∀ i < 28, e.v i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64 := fun i hi => by
    rw [Rold i (by rw [hl0]; exact hi)]; rfl
  have hwst : ∀ j < 25, e.v (2 + j) = st.getD j 0#64 := fun j hj => by
    rw [hv (2 + j) (by omega), hcarry]
    simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, show 2 + j = j + 1 + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_left (show j < st.length by omega)]
  have h27 : e.v 27 = pSq := by
    rw [hv 27 (by decide), hcarry]
    simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, show 27 = 25 + 1 + 1 by rfl,
      List.getElem?_cons_succ, List.getElem?_append_right (show st.length ≤ 25 by omega), hst, Nat.sub_self]
    rfl
  intro j hj
  have := finish_sat heap sponge e.log e.v off hsat j hj
  rw [hwst j hj, h27] at this
  rw [this]
  rfl

/-! ## The chain -/

theorem absorbed_cons (c : Nat × Bool) (rest : List (Nat × Bool)) : absorbed (c :: rest) = c.1 + absorbed rest := by
  simp only [absorbed, List.map_cons, List.sum_cons]

theorem drawn_cons (c : Nat × Bool) (rest : List (Nat × Bool)) :
    drawn (c :: rest) = (if c.2 then 1 else 0) + drawn rest := by
  unfold drawn
  cases h : c.2 <;> simp [h, Nat.add_comm]

theorem drop_cons_facts (calls rest : List (Nat × Bool)) (k : Nat) (c : Nat × Bool)
    (h : calls.drop k = c :: rest) : ∃ hk : k < calls.length, calls[k] = c ∧ calls.drop (k + 1) = rest := by
  have hk : k < calls.length := by
    rcases Nat.lt_or_ge k calls.length with hk | hk
    · exact hk
    · rw [List.drop_of_length_le hk] at h
      exact absurd h.symm (List.cons_ne_nil _ _)
  rw [List.drop_eq_getElem_cons hk] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact ⟨hk, h1, h2⟩

/-- **The chain from row `k`.** A record of the replay region that derives in
the book's semantics with status `0`, at call index `k` with state `st`,
absorbed offset `aOff` and drawn-from count `sCnt`, replays the calls from `k`
on, hands the final state to the region after the chain's, and returns the
absorbed offset after the last call. -/
theorem chain_sound (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (regionId : Nat) (calls : List (Nat × Bool))
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 regionId → src = replaySrc regionId calls)
    (hfin : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (regionId + 1) →
      src = finishSrc (regionId + 1) (17 * drawn calls))
    (hlen16 : ∀ c ∈ calls, c.1 ≤ 16) (hn : calls.length < 2 ^ 64) (pAbs pSq : BitVec 64)
    (habs : 2 * pAbs.toNat + absorbed calls < 2 ^ 64) (hsq : 2 * pSq.toNat + 17 * drawn calls < 2 ^ 64) :
    ∀ (rest : List (Nat × Bool)) (k aOff sCnt : Nat) (c : Nat × Bool) (st : List (BitVec 64)) (r : SRec),
      calls.drop k = c :: rest → aOff + absorbed (c :: rest) = absorbed calls →
      sCnt + drawn (c :: rest) = drawn calls → st.length = 25 → PanZk.Zkvm.ExecLookup.Derives (Runs b heap sponge) r →
      r.region = BitVec.ofNat 64 regionId → r.arg0 = BitVec.ofNat 64 k →
      r.arg1 = BitVec.ofNat 64 calls.length →
      r.carry = st ++ [BitVec.ofNat 64 aOff, BitVec.ofNat 64 sCnt, pAbs, pSq] → r.status = 0#64 →
      ReplaysFrom sponge (heapStream heap pAbs) (heapStream heap pSq) (c :: rest) st aOff sCnt ∧
        r.ret = BitVec.ofNat 64 (aOff + absorbed (c :: rest)) := by
  intro rest
  induction rest with
  | nil =>
    intro k aOff sCnt c st r hdrop haOff hsCnt hst hder hreg harg0 harg1 hcarry hstatus
    obtain ⟨hk, hc, hrest⟩ := drop_cons_facts calls [] k c hdrop
    subst hc
    cases hder with
    | mk _ rc hruns hall =>
      have hd := drawn_cons calls[k] []
      have ha := absorbed_cons calls[k] []
      obtain ⟨st', hst', hP, hD, -, hlast⟩ := row_sound b heap sponge regionId calls hsrc hn pAbs pSq k aOff sCnt st
        hst hk (hlen16 _ (List.getElem_mem hk)) (by omega)
        (fun h1 => by rw [h1, ite_eq_left rfl] at hd; omega) r rc hruns hreg harg0 harg1 hcarry hstatus
      have hnot : ¬ k + 1 < calls.length := by
        intro hlt
        rw [List.drop_eq_getElem_cons hlt] at hrest
        exact List.cons_ne_nil _ _ hrest
      obtain ⟨hret, r', hr', hreg', hcarry', hstatus'⟩ := hlast hnot
      have hQ : ∀ j < 25, heapStream heap pSq (17 * drawn calls + j) = st'.getD j 0#64 := by
        cases hall r' hr' with
        | mk _ rc' hruns' _ =>
          exact finish_sound b heap sponge (regionId + 1) (17 * drawn calls) hfin r' rc' hruns' hreg' st' hst'
            pSq hcarry' hstatus'
      have h0 : drawn ([] : List (Nat × Bool)) = 0 := rfl
      rw [hd, h0, Nat.add_zero] at hsCnt
      refine ⟨⟨st', hP, hD, fun i hi => ?_⟩, ?_⟩
      · have e2 : (sCnt + if (calls.get ⟨k, hk⟩).snd = true then 1 else 0) = drawn calls := hsCnt
        rw [e2]
        exact hQ i hi
      · rw [hret, ha]
        simp only [absorbed, List.map_nil, List.sum_nil, Nat.add_zero]
  | cons c' rest ih =>
    intro k aOff sCnt c st r hdrop haOff hsCnt hst hder hreg harg0 harg1 hcarry hstatus
    obtain ⟨hk, hc, hrest⟩ := drop_cons_facts calls (c' :: rest) k c hdrop
    subst hc
    cases hder with
    | mk _ rc hruns hall =>
      have hd := drawn_cons calls[k] (c' :: rest)
      have ha := absorbed_cons calls[k] (c' :: rest)
      obtain ⟨st', hst', hP, hD, hnext, -⟩ := row_sound b heap sponge regionId calls hsrc hn pAbs pSq k aOff sCnt
        st hst hk (hlen16 _ (List.getElem_mem hk)) (by omega)
        (fun h1 => by rw [h1, ite_eq_left rfl] at hd; omega) r rc hruns hreg harg0 harg1 hcarry hstatus
      have hlt : k + 1 < calls.length := by
        rcases Nat.lt_or_ge (k + 1) calls.length with hlt | hge
        · exact hlt
        · rw [List.drop_of_length_le hge] at hrest
          exact absurd hrest.symm (List.cons_ne_nil _ _)
      obtain ⟨r', hr', hreg', harg0', harg1', hcarry', hstatus', hret'⟩ := hnext hlt
      obtain ⟨hrep, hret⟩ := ih (k + 1) (aOff + calls[k].1) (sCnt + if calls[k].2 then 1 else 0) c' st' r'
        hrest (by omega) (by omega) hst' (hall r' hr') hreg' harg0' harg1' hcarry' hstatus'
      refine ⟨⟨st', hP, hD, hrep⟩, ?_⟩
      rw [← hret', hret, ha, Nat.add_assoc]

/-- **What the duplex replay chain establishes.** In a book whose sources with
the region id `regionId` are all `replaySrc regionId calls` and whose sources
with the id after it are all `finishSrc (regionId + 1) (17 * drawn calls)`, a
record of the chain's region that derives in the book's semantics (`BookSem`),
entered at call `0` with `arg1` the number of calls, the zero state, zero
counters and the stream pointers `pAbs` and `pSq`, and ending with status `0`,
states that the streams the heap holds at `pAbs` and `pSq` replay the duplex
schedule `calls` (`Replays`: the drawn words, then the final state), and
returns the number of absorbed words.

Who discharges each hypothesis: `hsrc` and `hfin` are decided on the book the
emitter builds (its region ids are distinct); `hne`, `hlen16` and `hn` are
decided by the emitter on the call table; `habs` and `hsq` bound the stream
pointers and are established by the driver region for the pointers it passes
(or decided on the heap layout); `harg0`, `harg1` and `hcarry` are the entry
values of the driver's call to row 0; `hder` and `hstatus` are what
`SemVmRefine.book_sound` gives for the driver's call record. -/
theorem replay_sound (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (regionId : Nat) (calls : List (Nat × Bool))
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 regionId → src = replaySrc regionId calls)
    (hfin : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (regionId + 1) →
      src = finishSrc (regionId + 1) (17 * drawn calls))
    (hne : calls ≠ []) (hlen16 : ∀ c ∈ calls, c.1 ≤ 16) (hn : calls.length < 2 ^ 64) (pAbs pSq : BitVec 64)
    (habs : 2 * pAbs.toNat + absorbed calls < 2 ^ 64) (hsq : 2 * pSq.toNat + 17 * drawn calls < 2 ^ 64)
    (r : SRec) (hder : BookSem b heap sponge r) (hreg : r.region = BitVec.ofNat 64 regionId)
    (harg0 : r.arg0 = 0#64) (harg1 : r.arg1 = BitVec.ofNat 64 calls.length)
    (hcarry : r.carry = List.replicate 27 0#64 ++ [pAbs, pSq]) (hstatus : r.status = 0#64) :
    Replays sponge calls (heapStream heap pAbs) (heapStream heap pSq) ∧
      r.ret = BitVec.ofNat 64 (absorbed calls) := by
  obtain ⟨c, rest, hcr⟩ := List.exists_cons_of_ne_nil hne
  have h := chain_sound b heap sponge regionId calls hsrc hfin hlen16 hn pAbs pSq habs hsq rest 0 0 0 c
    (List.replicate 25 0#64) r (by rw [List.drop_zero, hcr]) (by rw [hcr, Nat.zero_add])
    (by rw [hcr, Nat.zero_add]) List.length_replicate hder hreg harg0 harg1
    (by rw [hcarry]; rfl) hstatus
  rw [← hcr, Nat.zero_add] at h
  exact h

/-! ## Runs of `replaySrc` on a one-call schedule

A drawn-from call absorbing two words: status `0` when the drawn stream holds
the permutation's first 17 output words, status `2` when one differs, and the
reads name the expected cells. -/

private def outWords : List (BitVec 64) := (List.range 25).map fun i => BitVec.ofNat 64 (1000 + i)

private def drawnCells (d : BitVec 64) : List Reply :=
  (List.range 9).map fun c => [(outWords.set 16 d).getD (2 * c) 0#64, (outWords.set 16 d).getD (2 * c + 1) 0#64]

private def oneCallReplies (d : BitVec 64) : List Reply :=
  [[258#64]] ++ (List.range 9).map (fun _ => [7#64, 8#64]) ++ [outWords] ++ drawnCells d ++ [[1#64, 5#64, 0#64]]

#guard (evalSrc (replaySrc 3 [(2, true)]) 0#64 1#64 5#64 (List.replicate 27 0#64 ++ [100#64, 500#64])
  (oneCallReplies 1016#64)).status == 0#64
#guard (evalSrc (replaySrc 3 [(2, true)]) 0#64 1#64 5#64 (List.replicate 27 0#64 ++ [100#64, 500#64])
  (oneCallReplies 1016#64)).ret == 2#64
#guard (evalSrc (replaySrc 3 [(2, true)]) 0#64 1#64 5#64 (List.replicate 27 0#64 ++ [100#64, 500#64])
  (oneCallReplies 9#64)).status == 2#64
#guard ((evalSrc (replaySrc 3 [(2, true)]) 0#64 1#64 5#64 (List.replicate 27 0#64 ++ [100#64, 500#64])
  (oneCallReplies 1016#64)).log.map (·.1)).take 3 ==
  [.table [[258#64]] 0#64, .read 100#64, .read 101#64]

/- The last row hands its state to region 4 with the drawn stream's pointer. -/
#guard match ((evalSrc (replaySrc 3 [(2, true)]) 0#64 1#64 5#64 (List.replicate 27 0#64 ++ [100#64, 500#64])
    (oneCallReplies 1016#64)).log.map (·.1)).getLast? with
  | some (Query.call k a0 a1 _ cs) => k == 4#64 && a0 == 1#64 && a1 == 1#64 && cs == outWords ++ [500#64]
  | _ => false

/- `finishSrc` at word offset 35: cells from `pSq + 17`, the state starting at
the second word of the first cell. -/
private def finCells (d : BitVec 64) : List Reply :=
  let ws := (0#64 :: outWords).set 25 d
  (List.range 13).map fun c => [ws.getD (2 * c) 0#64, ws.getD (2 * c + 1) 0#64]

#guard (evalSrc (finishSrc 4 35) 1#64 1#64 5#64 (outWords ++ [500#64]) (finCells 1024#64)).status == 0#64
#guard (evalSrc (finishSrc 4 35) 1#64 1#64 5#64 (outWords ++ [500#64]) (finCells 9#64)).status == 2#64
#guard ((evalSrc (finishSrc 4 35) 1#64 1#64 5#64 (outWords ++ [500#64]) (finCells 1024#64)).log.map (·.1)).take 2 ==
  [.read 517#64, .read 518#64]

#assert_std_axioms replaySrc_ops replaySrc_ret run_sat dyn_sat stream_addr row_values row_sound chain_sound
  replay_sound permStep_unique permStep_sponge finishSrc_ops finish_sat finish_sound fin_sat

end PanZk.Zkvm.TransparentReplay
