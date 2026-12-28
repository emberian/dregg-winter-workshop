-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OracleHash
import SolanaLift.LastProof.ProofInput
import SolanaLift.LastProof.StepsStraight
import SolanaLift.LastProof.Sim
import Dsig.Tooth
import SolanaLift.LastProof.QuerySampling
import SolanaLift.LastProof.RomFiatShamir

/-!
# Transcript calls of the generated verifier

Project the instructions of the value interpreter onto their updates of the
digest. Each call consumes the current digest and a slice of the input.
The query draws share successive digests, eight places per digest. The
schedule counts calls even when two of their inputs coincide. Merkle checks
use the same oracle but do not update this digest.
-/

namespace SolanaLift.LastProof.ProgramRom

open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext
open OpeningRun OpenSpec Sections
open OracleView (readH drawH absorbH Words)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 300
attribute [local irreducible] List.finRange List.range mainSteps envOf circuitName

inductive Cmd where
  | set (ws : List UInt64)
  | ask (a n : Nat)

def Cmd.payload (I : Bytes) (a n : Nat) := bytesAt I (adr a) n

def evalCmd (H : ByteHash) (I : Bytes) (d : List UInt8) : Cmd → List UInt8
  | .set ws => wordsBytes ws
  | .ask a n => H (d ++ Cmd.payload I a n)

def play (H : ByteHash) (I : Bytes) (cs : List Cmd) (d : List UInt8) :=
  cs.foldl (evalCmd H I) d

theorem play_append (H : ByteHash) (I : Bytes) (a b : List Cmd) (d : List UInt8) :
    play H I (a ++ b) d = play H I b (play H I a d) := List.foldl_append

def stream (n : Nat) : List Cmd := List.replicate n (.ask 0 0)

theorem play_stream (H : ByteHash) (I : Bytes) (d : List UInt8) (n : Nat) :
    play H I (stream n) d = shaNH H n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [stream, List.replicate_succ, shaNH]
    change play H I (stream n) (H (d ++ Cmd.payload I 0 0)) = _
    have hempty : Cmd.payload I 0 0 = [] := List.eq_nil_of_length_eq_zero (bytesAt_length _ _ _)
    rw [hempty, List.append_nil, ih]

def one (p : Plan) : Step → List Cmd
  | .name ws => [.set ws]
  | .take a n => [.ask a n]
  | .next => stream 1
  | .queries _ i _ _ _ _ _ => stream (((p.rounds[i]!).t + 7) / 8)
  | _ => []

def cmds (p : Plan) : Step → List Cmd
  | .part _ body => body.flatMap (one p)
  | st => one p st

def program (p : Plan) (ss : List Step) := ss.flatMap (cmds p)

private theorem one_spec (H : ByteHash) (E : Env) (I : Bytes) (s : Step) (σ : VSt) :
    (Step.val1H H E I s σ).dig = play H I (one E.p s) σ.dig ∧
    ((Step.val1H H E I s σ).facts → σ.facts) := by
  cases s <;> simp only [one, play_stream] <;> constructor
  all_goals first | rfl | exact fun h => h | exact fun h => h.1

private theorem fold_spec (H : ByteHash) (I : Bytes)
    (f : Step → VSt → VSt) (c : Step → List Cmd)
    (spec : ∀ s σ, (f s σ).dig = play H I (c s) σ.dig ∧ ((f s σ).facts → σ.facts))
    (ss : List Step) (σ : VSt) :
    let v := ss.foldl (fun t s => f s t) σ
    v.dig = play H I (ss.flatMap c) σ.dig ∧ (v.facts → σ.facts) := by
  induction ss generalizing σ with
  | nil => exact ⟨rfl, id⟩
  | cons a ss ih =>
    simp only [List.foldl_cons, List.flatMap_cons, play_append]
    exact ⟨(ih (f a σ)).1.trans (congrArg _ (spec a σ).1), fun h => (spec a σ).2 ((ih _).2 h)⟩

theorem run_spec (H : ByteHash) (E : Env) (I : Bytes) (ss : List Step) (σ : VSt) :
    (runVH H E I ss σ).dig = play H I (program E.p ss) σ.dig ∧
    ((runVH H E I ss σ).facts → σ.facts) := by
  apply fold_spec H I (Step.valH H E I) (cmds E.p) _ ss σ
  intro s τ
  cases s
  case part _ body => exact fold_spec H I (Step.val1H H E I) (one E.p) (one_spec H E I) body τ
  all_goals exact one_spec H E I _ τ

def phase (p : Plan) : Opening.Phase → List Cmd
  | .fold i j => [.ask (proofAt + p.roundAt i + 48 * j) 48]
  | .ood i => [.ask (rNext p proofAt i) (32 <<< (p.rounds[i+1]!).cap)]
  | .query i =>
    let msg : Cmd := match p.rounds[i + 1]? with
      | some _ => .ask (rValue p proofAt i) 24
      | none => .ask (rNext p proofAt i) (24 <<< p.fin)
    msg :: .ask (rNonce p proofAt i) 8 :: stream (((p.rounds[i]!).t + 7) / 8)
  | .gam _ => stream 1
  | .fin j => (if j = 0 then stream 1 else []) ++
      [.ask (proofAt + p.roundAt p.rounds.length + 48 * j) 48]

theorem query_calls (p : Plan) (i : Nat) :
    (phase p (.query i)).length = 2 + ((p.rounds[i]!).t + 7) / 8 := by
  simp only [phase, List.length_cons, stream, List.length_replicate]
  omega

/-- The strings sent to the transcript oracle, including repeated inputs. -/
def requests (H : ByteHash) (I : Bytes) : List Cmd → (List UInt8) → List (List UInt8)
  | [], _ => []
  | .set ws :: cs, _ => requests H I cs (wordsBytes ws)
  | .ask a m :: cs, d =>
    let x := d ++ Cmd.payload I a m
    x :: requests H I cs (H x)

private def walk (H : ByteHash) : Nat → (List UInt8) → List (List UInt8)
  | 0, x => [x]
  | n+1, x => x :: walk H n (H x)

private theorem walk_map (H : ByteHash) (n : Nat) (x : List UInt8) :
    walk H n (H x) = (walk H n x).map H := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [walk, List.map_cons, ih (H x)]

private theorem walk_mem (H : ByteHash) (n : Nat) (x y : List UInt8)
    (hy : y ∈ walk H n x) : y ∈ walk H (n+1) x := by
  induction n generalizing x with
  | zero =>
    have h : y = x := List.mem_singleton.mp hy
    subst y
    exact List.mem_cons_self
  | succ n ih =>
    rw [walk] at hy ⊢
    exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (ih _))

private theorem walk_unique (H : ByteHash) (width : ∀ b, (H b).length = 32)
    (n : Nat) (x : List UInt8) (hx : x.length = 40)
    (inj : ∀ a ∈ walk H n x, ∀ b ∈ walk H n x, H a = H b → a = b) :
    (walk H n x).Nodup := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have small := fun a ha b hb => inj a (walk_mem H n x a ha) b (walk_mem H n x b hb)
    rw [walk, walk_map, List.nodup_cons]
    constructor
    · intro he
      obtain ⟨b, _, e⟩ := List.mem_map.mp he
      rw [← e, width] at hx
      cases hx
    · rw [List.Nodup, List.pairwise_map]
      exact (ih small).imp_of_mem (fun {a b} ha hb ne he => ne (small a ha b hb he))

private theorem requests_stream (H : ByteHash) (I : Bytes) (x : List UInt8) (n : Nat) :
    x :: requests H I (stream n) (H x) = walk H n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have emp : Cmd.payload I 0 0 = [] := List.eq_nil_of_length_eq_zero (bytesAt_length _ _ _)
    rw [stream, List.replicate_succ, requests, emp, List.append_nil, walk]
    exact congrArg (x :: ·) (ih (H x))

private theorem requests_nonce (H : ByteHash) (width : ∀ b, (H b).length = 32)
    (I : Bytes) (d : List UInt8) (hd : d.length = 32) (a m nonce n : Nat) (hm : 8 < m) :
    let xs := requests H I (.ask a m :: .ask nonce 8 :: stream n) d
    xs.length = 2 + n ∧ ((∀ x ∈ xs, ∀ y ∈ xs, H x = H y → x = y) → xs.Nodup) := by
  intro xs
  let x := d ++ Cmd.payload I a m
  let y := H x ++ Cmd.payload I nonce 8
  have hx : 40 < x.length := by unfold x; rw [List.length_append, Cmd.payload, bytesAt_length, hd]; omega
  have hy : y.length = 40 := by unfold y; rw [List.length_append, width, Cmd.payload, bytesAt_length]
  have eq : xs = x :: walk H n y := congrArg (x :: ·) (requests_stream H I y n)
  rw [eq]
  have len : ∀ (k : Nat) (z : List UInt8), (walk H k z).length = k + 1 := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [walk, List.length_cons, ih]
  refine ⟨by rw [List.length_cons, len]; omega, ?_⟩
  intro inj
  refine List.nodup_cons.mpr ⟨?_, walk_unique H width n y hy
    (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
  intro h
  cases n with
  | zero =>
    have e : x = y := List.mem_singleton.mp h
    rw [e, hy] at hx
    omega
  | succ n =>
    rw [walk, walk_map] at h
    rcases List.mem_cons.mp h with e | he
    · rw [e, hy] at hx
      omega
    obtain ⟨b,_,e⟩ := List.mem_map.mp he
    rw [← e, width] at hx
    omega


/-- Within a query, a repeated request implies a collision on this
trace. This conclusion concerns only the calls in this phase. -/
theorem query_requests (H : ByteHash) (width : ∀ b, (H b).length = 32)
    (p : Plan) (I : Bytes) (i : Nat) (d : List UInt8) (hd : d.length = 32) :
    let xs := requests H I (phase p (.query i)) d
    xs.length = 2 + ((p.rounds[i]!).t + 7) / 8 ∧
      ((∀ x ∈ xs, ∀ y ∈ xs, H x = H y → x = y) → xs.Nodup) := by
  simp only [phase]
  cases p.rounds[i + 1]? with
  | some _ => exact requests_nonce H width I d hd _ 24 _ _ (by decide)
  | none =>
    apply requests_nonce H width I d hd
    rw [Nat.shiftLeft_eq]
    have := Nat.two_pow_pos p.fin
    omega

#assert_std_axioms query_requests

theorem read_digest (H : ByteHash) (p : Plan) (I : Bytes) (ws : Words) (d : List UInt8)
    (ph : Opening.Phase) : (readH H p I ws d ph).2 = play H I (phase p ph) d := by
  cases ph with
  | fold => rfl
  | ood => rfl
  | gam => rw [phase, play_stream]; rfl
  | fin j => by_cases h : j = 0 <;> simp only [readH, phase, h, ↓reduceIte, play_append, play_stream] <;> rfl
  | query i =>
    simp only [readH, phase]
    cases p.rounds[i + 1]? <;>
      simp only [drawH, play, List.foldl_cons, evalCmd, Cmd.payload, absorbH] <;>
      exact (play_stream H I _ _).symm

/-- The digest blocks in their draw order. A proof row names a draw by its
index, so the table below can be consulted in any order. -/
def drawBlocks (H : ByteHash) (d : List UInt8) (t : Nat) : List (List UInt8) :=
  (List.range ((t + 7) / 8)).map (fun j => shaNH H (j + 1) d)

theorem block_place (H : ByteHash) (p : Plan) (i : Nat) (d : List UInt8) (hd : d.length = 32)
    (q : Nat) (hq : q < (p.rounds[i]!).t) :
    placeOfH H p i (memOfDigest d) q =
      w32 ((drawBlocks H d (p.rounds[i]!).t).getD (q / 8) []) (4 * (q % 8)) % 2 ^ (p.rounds[i]!).D := by
  have hb : q / 8 < ((p.rounds[i]!).t + 7) / 8 := by omega
  rw [placeOfH, digestAt_memOf d hd, drawBlocks, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hb]
  rfl

/-- For valid row indices all the places come from the counted blocks.
No freshness or independence of the oracle inputs is assumed. -/
theorem draw_positions (H : ByteHash) (width : ∀ x, (H x).length = 32) (p : Plan)
    (I : Bytes) (i : Nat) (d : List UInt8)
    (ok : ∀ q, q < (p.rounds[i]!).t → numOf (rNonce p proofAt i + 8) I q < (p.rounds[i]!).t) :
    let nonce := absorbH H I d (rNonce p proofAt i) 8
    let blocks := drawBlocks H nonce (p.rounds[i]!).t
    let work := (get64 (memOfDigest nonce) (adr state) &&& adr (2 ^ p.grind - 1)).toNat
    (drawH H p I i d).1 = .q work ((List.range (p.rounds[i]!).t).map fun q =>
      let j := numOf (rNonce p proofAt i + 8) I q
      w32 (blocks.getD (j / 8) []) (4 * (j % 8)) % 2 ^ (p.rounds[i]!).D) := by
  intro nonce blocks work
  unfold drawH
  apply congrArg (Opening.Coin.q work)
  apply List.map_congr_left
  intro q hq
  exact block_place H p i nonce (width _) _ (ok q (List.mem_range.mp hq))

section
open Classical
/-- An adversary can sort the proof rows after seeing the draws. Cover
every possible permutation of the draws, preserving multiplicities. -/
noncomputable def reordered (bad : Opening.Coin Ext → Bool) : Opening.Coin Ext → Bool
  | .fe _ => false
  | .q w drawn => decide (∃ xs, xs.Perm drawn ∧ bad (.q w xs) = true)

theorem reordered_bound {p : Plan} {i : Nat} {bad : Opening.Coin Ext → Bool}
    (hb : Opening.PhaseBound p Opening.alphabet (Opening.msOf p) (.query i) bad) :
    Opening.PhaseBound p Opening.alphabet (Opening.msOf p) (.query i) (reordered bad) := by
  obtain ⟨good,a,ha,hj,hit⟩ := hb
  refine ⟨good,a,ha,hj,?_⟩
  intro w drawn h
  rw [reordered, decide_eq_true_eq] at h
  obtain ⟨xs,perm,hxs⟩ := h
  obtain ⟨work, all⟩ := hit w xs hxs
  exact ⟨work, List.all_eq_true.mpr fun q hq => List.all_eq_true.mp all q (perm.mem_iff.mpr hq)⟩

/-- A bad query in proof order implies a hit in the covered set on the
original draws. The order is certified by the successful multiproof. -/
theorem bad_draw (H : ByteHash) (p : Plan) (i cap final : Nat) (I : Bytes)
    (d : List UInt8) (σ : VSt) (w : Places) (second : Option Second)
    (hd : σ.dig = absorbH H I d (rNonce p proofAt i) 8)
    (ok : (queriesValH H p i cap (rNonce p proofAt i + 8) final w second I σ).ok)
    (facts : (queriesValH H p i cap (rNonce p proofAt i + 8) final w second I σ).facts)
    (bad : Opening.Coin Ext → Bool) (hit : bad (drawH H p I i d).1 = true) :
    reordered bad (.q ((get64 (memOfDigest σ.dig) (adr state) &&& adr (2^p.grind-1)).toNat)
      ((List.range (p.rounds[i]!).t).map (placeOfH H p i (viewMem I σ)))) = true := by
  let a := rNonce p proofAt i + 8
  have hn : QueriesNeed p i cap a final w second I σ := ok.2
  have hm : MerkleAtH H p i cap a second (viewMem I σ)
      (usedOfH H p i cap a second (viewMem I σ)) := merkle_of_facts facts
  rw [reordered, decide_eq_true_eq]
  refine ⟨_, merkle_places H hm, ?_⟩
  have eq : ((List.range (p.rounds[i]!).t).map fun q =>
      placeOfH H p i (viewMem I σ) (numOf a (viewMem I σ) q)) =
      (List.range (p.rounds[i]!).t).map (positionH H p i a I σ.dig) :=
    List.map_congr_left fun q hq => position_eqH (H := H) hn q (List.mem_range.mp hq)
  rw [eq, hd]
  exact hit

/-- Mass of the set in `bad_draw` for independent answers, expressed in
terms of the actual number of transcript calls. No one-digest extractor
is used here. -/
theorem bad_draw_count (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : .query i ∈ Opening.phases p)
    (hg : p.grind ≤ 256) (hd : (p.rounds[i]!).D ≤ 32) (bad : Opening.Coin Ext → Bool)
    (hb : Opening.PhaseBound p Opening.alphabet (Opening.msOf p) (.query i) bad) :
    let r := p.rounds[i]!
    let draws := QuerySampling.sample p.grind r.D (QuerySampling.padLanes r.t) r.t
    2 ^ 128 * (2 ^ 256 * draws.countP (reordered bad)) ≤
      (2 ^ 256) ^ (phase p (.query i)).length := by
  rw [query_calls]
  exact QuerySampling.query_answers p hp i hi hg hd _ (reordered_bound hb)

#assert_std_axioms reordered_bound bad_draw bad_draw_count

end

/-- The entire initial transcript, including the instructions nested inside
functions, followed by the combination and the first round up to the nonce. -/
def preNonce (p : Plan) (cap : ByteArray) : List Step :=
  Sections.steps p (circuitName p cap) ++ claimSteps p ++ throughFolds p (layoutOf p) Front.claim 0 ++
    match p.rounds[1]? with
    | some s => [.take (rNext p proofAt 0) (32 <<< s.cap), .challenge (oodAt p (layoutOf p) 0),
       .canon (rNext p proofAt 0 + (32 <<< s.cap)) 1, .take (rNext p proofAt 0 + (32 <<< s.cap)) 24]
    | none => [.canon (rNext p proofAt 0) (2 ^ p.fin), .take (rNext p proofAt 0) (24 <<< p.fin)]

theorem grind_prefix (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) (hr : 0 < p.rounds.length) :
    ∃ rest, mainSteps p cap false = preNonce p cap ++
      .take (rNonce p proofAt 0) 8 :: .grind p.grind :: rest := by
  obtain ⟨tail, ht⟩ := opening_prefix p cap hk
  obtain ⟨extra, he⟩ := query_prefix p (layoutOf p) Front.claim 0 hr
  change openingSteps p = _ at he
  rw [ht, he]
  refine ⟨queryStep p (layoutOf p) 0 :: (extra ++ tail), ?_⟩
  simp only [preNonce, throughQuery, earlier, List.range_zero, List.flatMap_nil, List.nil_append,
    beforeDraw, List.append_assoc, List.cons_append, Nat.zero_add]
  cases p.rounds[1]? <;> rfl

attribute [local irreducible] Sections.steps claimSteps throughFolds

def nonceInput (H : ByteHash) (p : Plan) (cap : ByteArray) (I : Bytes) : List UInt8 :=
  play H I (program p (preNonce p cap)) (initV I).dig ++ Cmd.payload I (rNonce p proofAt 0) 8

theorem grind_of_run (H : ByteHash) (p : Plan) (cap : ByteArray) (I : Bytes)
    (hk : p.nch ≤ 12) (hr : 0 < p.rounds.length)
    (ok : (runVH H (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    get64 (memOfDigest (H (nonceInput H p cap I))) (adr state) &&& adr (2 ^ p.grind - 1) = 0 := by
  obtain ⟨rest, he⟩ := grind_prefix p cap hk hr
  let E := envOf p cap false
  let σ := runVH H E I (preNonce p cap) (initV I)
  rw [he, runVH, List.foldl_append, List.foldl_cons, List.foldl_cons] at ok
  have hf := (run_spec H E I rest
    (Step.valH H E I (.grind p.grind) (Step.valH H E I (.take (rNonce p proofAt 0) 8) σ))).2 ok
  have hσ : σ.dig = play H I (program p (preNonce p cap)) (initV I).dig :=
    by
      have ep : E.p = p := by unfold E envOf; rfl
      have hx := (run_spec H E I (preNonce p cap) (initV I)).1
      rw [ep] at hx
      exact hx
  unfold nonceInput
  rw [← hσ]
  exact hf.2

#tooth tooth_nonce_counts : (phase plan6 (.query 0)).length ≠ ((plan6.rounds[0]!).t + 7) / 8 := by
  rw [query_calls]
  omega

#assert_std_axioms run_spec query_calls read_digest block_place draw_positions grind_prefix grind_of_run tooth_nonce_counts

open RomFiatShamir Dsig.ConcreteSecurity

/-- Little endian, with the low 64 bits at the start of the state. -/
def encode (y : Digest) : List UInt8 :=
  wordsBytes [adr y.val, adr (y.val / 2^64), adr (y.val / 2^128), adr (y.val / 2^192)]

theorem encode_len (y : Digest) : (encode y).length = 32 := by
  simp only [encode, wordsBytes, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_map, List.length_range, List.length_nil]

private theorem first_word (a : UInt64) (ws : List UInt64) :
    get64 (memOfDigest (wordsBytes (a :: ws))) (adr state) = a := by
  refine Eq.trans (b := get64 (put64 (fun _ => 0) (adr state) (a)) (adr state))
    (get64_congr ?_) (get64_put64 _ _ _)
  intro i hi
  have hi' : i.toNat < 8 := by simpa [UInt64.lt_iff_toNat_lt] using hi
  generalize hx : i.toNat = k at hi'
  have eq : i = UInt64.ofNat k := by rw [← hx, UInt64.ofNat_toNat]
  rw [eq, put64_hit _ _ _ k hi']
  change memOfDigest (wordsBytes (a :: ws)) (0x300000000 + UInt64.ofNat k) = _
  rw [memOfDigest_at _ (by omega)]
  unfold wordsBytes
  rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi'),
    List.getElem?_map, List.getElem?_range hi']
  rfl

theorem low_word (y : Digest) :
    get64 (memOfDigest (encode y)) (adr state) = adr y.val := first_word _ _

private theorem words_inj {xs ys : List UInt64} (hl : xs.length = ys.length)
    (h : wordsBytes xs = wordsBytes ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have eq := congrArg (fun d => get64 (memOfDigest d) (adr state)) h
      simp only [first_word] at eq
      subst b
      simp only [wordsBytes, List.flatMap_cons, List.append_cancel_left_eq] at h
      exact congrArg (a :: ·) (ih (Nat.succ.inj hl) h)

/-- The byte oracle retains all 256 answer bits. -/
theorem encode_injective {x y : Digest} (h : encode x = encode y) : x = y := by
  unfold encode at h
  have hw := words_inj (xs := [adr x.val, adr (x.val / 2^64), adr (x.val / 2^128), adr (x.val / 2^192)])
    (ys := [adr y.val, adr (y.val / 2^64), adr (y.val / 2^128), adr (y.val / 2^192)]) rfl h
  simp only [List.cons.injEq, and_true] at hw
  obtain ⟨h0,h1,h2,h3⟩ := hw
  have lo := congrArg UInt64.toNat h0
  have mid := congrArg UInt64.toNat h1
  have high := congrArg UInt64.toNat h2
  have top := congrArg UInt64.toNat h3
  simp only [adr, UInt64.toNat_ofNat'] at lo mid high top
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  omega

theorem low_zero (g : Nat) (hg : g < 64) (y : Digest)
    (h : get64 (memOfDigest (encode y)) (adr state) &&& adr (2 ^ g - 1) = 0) :
    y.val % 2^g = 0 := by
  rw [low_word] at h
  have hsmall := Nat.pow_lt_pow_right (a := 2) (by decide) hg
  have hval := congrArg UInt64.toNat h
  unfold adr at hval
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (a := 2 ^ g - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt hg))] at hval
  exact hval

def byteOracle (h : List UInt8 → Digest) : ByteHash := fun x => encode (h x)

/-- The transcript portion of the verifier as an adaptive sequence of
requests. Merkle paths use the same oracle separately. -/
def transcriptGame (I : Bytes) : List Cmd → List UInt8 → RomStrategy (List UInt8)
  | [], d => .done d
  | .set ws :: cs, _ => transcriptGame I cs (wordsBytes ws)
  | .ask a n :: cs, d =>
      .query (d ++ Cmd.payload I a n) fun y => transcriptGame I cs (encode y)

theorem transcript_run (h : List UInt8 → Digest) (I : Bytes) :
    ∀ cs d, (transcriptGame I cs d).run h =
      (play (byteOracle h) I cs d,
       (requests (byteOracle h) I cs d).map fun x => (x, h x))
  | [], _ => rfl
  | .set _ :: cs, _ => transcript_run h I cs _
  | .ask a n :: cs, d => by
    rw [transcriptGame, RomStrategy.run, transcript_run h I cs]
    rfl

/-- From the initial digest through the last instruction of the installed
schedule, including the front challenges and the query blocks. -/
theorem main_transcript (h : List UInt8 → Digest) (p : Plan) (cap : ByteArray) (I : Bytes) :
    let ss := mainSteps p cap false
    let cs := program p ss
    let d := (initV I).dig
    (transcriptGame I cs d).run h =
      ((runVH (byteOracle h) (envOf p cap false) I ss (initV I)).dig,
        (requests (byteOracle h) I cs d).map fun x => (x, h x)) := by
  intro ss cs d
  have ep : (envOf p cap false).p = p := by unfold envOf; rfl
  rw [transcript_run, (run_spec (byteOracle h) (envOf p cap false) I ss (initV I)).1, ep]

theorem query_transcript (h : List UInt8 → Digest) (p : Plan) (I : Bytes)
    (i : Nat) (d : List UInt8) (hd : d.length = 32) :
    let log := ((transcriptGame I (phase p (.query i)) d).run h).2
    log.length = 2 + ((p.rounds[i]!).t + 7) / 8 ∧
      ((∀ a ∈ log, ∀ b ∈ log, a.2 = b.2 → a.1 = b.1) → (log.map Prod.fst).Nodup) := by
  simp only [transcript_run, List.length_map, List.map_map, Function.comp_def]
  rw [show (fun x : List UInt8 => x) = id from rfl, List.map_id]
  have result := query_requests (byteOracle h) (fun _ => encode_len _) p I i d hd
  refine ⟨result.1, fun inj => result.2 ?_⟩
  intro x hx y hy eq
  exact inj (x,h x) (List.mem_map.mpr ⟨x,hx,rfl⟩) (y,h y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
    (encode_injective eq)

#assert_std_axioms transcript_run main_transcript query_transcript

/-- Each query occurs as a contiguous interval of the actual transcript.
The last absorb before that interval is the out-of-domain request, or
the last fold in the final round. -/
theorem query_scheduled (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) (i : Nat)
    (hi : i < p.rounds.length) (hf : 0 < (p.rounds[i]!).k) :
    ∃ left a m right, program p (mainSteps p cap false) =
      (program p (Front.steps p (circuitName p cap)) ++ left ++ [.ask a m]) ++
        phase p (.query i) ++ right := by
  obtain ⟨tail, ht⟩ := opening_prefix p cap hk
  obtain ⟨extra, he⟩ := query_prefix p (layoutOf p) Front.claim i hi
  change openingSteps p = _ at he
  rw [ht, he]
  have split : List.range (p.rounds[i]!).k =
      List.range ((p.rounds[i]!).k - 1) ++ [(p.rounds[i]!).k - 1] := by
    rw [← List.range_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hf]
  let base := program p (publicSteps p ++ claimSteps p ++ earlier p (layoutOf p) Front.claim i)
  let fs := program p (throughFolds p (layoutOf p) Front.claim i)
  cases h : p.rounds[i + 1]? with
  | some s =>
    refine ⟨base ++ fs, rNext p proofAt i, 32 <<< s.cap, program p (extra ++ tail), ?_⟩
    simp only [base, fs, program, steps, throughQuery, beforeDraw, phase, rValue, h, queryStep,
      List.flatMap_append, List.flatMap_cons, cmds, one, List.append_assoc,
      List.cons_append, List.nil_append]
  | none =>
    refine ⟨base ++ program p (foldCode p (layoutOf p) Front.claim i ((p.rounds[i]!).k - 1)),
      proofAt + p.roundAt i + 48 * ((p.rounds[i]!).k - 1), 48, program p (extra ++ tail), ?_⟩
    simp only [base, program, steps, throughQuery, throughFolds, foldCode, split, beforeDraw,
      phase, h, queryStep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, cmds, one,
      List.append_assoc, List.cons_append, List.nil_append]

theorem requests_append (H : ByteHash) (I : Bytes) (cs rest : List Cmd) (d : List UInt8) :
    requests H I (cs ++ rest) d = requests H I cs d ++ requests H I rest (play H I cs d) := by
  induction cs generalizing d with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [List.cons_append, requests, ih, play, List.foldl_cons, evalCmd]

/-- The query strings occur in the main transcript in order, with repetitions
retained. Injectivity here concerns just the strings in this interval. -/
theorem main_query_log (H : ByteHash) (width : ∀ b, (H b).length = 32)
    (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) (I : Bytes)
    (i : Nat) (hi : i < p.rounds.length) (hf : 0 < (p.rounds[i]!).k) :
    ∃ pre d post, let qs := requests H I (phase p (.query i)) d
                  requests H I (program p (mainSteps p cap false)) (initV I).dig = pre ++ qs ++ post ∧
                  qs.length = 2 + ((p.rounds[i]!).t + 7) / 8 ∧
                  ((∀ x ∈ qs, ∀ y ∈ qs, H x = H y → x = y) → qs.Nodup) := by
  obtain ⟨left, a, m, right, eq⟩ := query_scheduled p cap hk i hi hf
  let before := program p (Front.steps p (circuitName p cap)) ++ left ++ [.ask a m]
  let d := play H I before (initV I).dig
  have hd : d.length = 32 := by
    unfold d before
    rw [play_append]
    exact width _
  refine ⟨requests H I before (initV I).dig, d,
    requests H I right (play H I (before ++ phase p (.query i)) (initV I).dig), ?_,
    query_requests H width p I i d hd⟩
  rw [eq, requests_append, requests_append H I before]

#assert_std_axioms query_scheduled requests_append main_query_log

theorem nonce_len (h : List UInt8 → Digest) (p : Plan) (cap : ByteArray) (I : Bytes) :
    (nonceInput (byteOracle h) p cap I).length = 40 := by
  unfold nonceInput
  rw [List.length_append, Cmd.payload, bytesAt_length]
  unfold preNonce program
  cases p.rounds[1]? <;>
    simp only [List.flatMap_append, List.foldl_append, List.flatMap_cons, List.flatMap_nil, cmds, one,
      List.cons_append, List.nil_append, play, List.foldl_cons, List.foldl_nil, evalCmd, byteOracle, encode_len]

/-- Use a one-step instance of the adaptive counting lemma. Only the initial
frame is executed. The zero padding gives an injective extension to other
starts and has length zero at the actual start. -/
abbrev Nonce := {x : List UInt8 // x.length = 40}

def frame (d : Digest) (m : Nonce) := List.replicate d.val (0 : UInt8) ++ m.val
def unframeD (x : List UInt8) : Option Digest :=
  if h : x.length - 40 < 2^256 then some ⟨x.length - 40,h⟩ else none
def unframeM (x : List UInt8) : Option Nonce :=
  if h : (x.drop (x.length - 40)).length = 40 then some ⟨x.drop (x.length - 40),h⟩ else none

theorem frame_d (d : Digest) (m : Nonce) : unframeD (frame d m) = some d := by
  simp [unframeD, frame, m.property, d.isLt]

theorem frame_m (d : Digest) (m : Nonce) : unframeM (frame d m) = some m := by
  have hd : (frame d m).drop ((frame d m).length - 40) = m.val := by
    simp only [frame, List.length_append, m.property, Nat.add_sub_cancel]
    exact List.drop_left
  simp [unframeM, hd, m.property]

theorem grind_count (g : Nat) (hg : g < 64) :
    ((List.finRange (2^256)).countP (fun y => decide (y.val % 2^g = 0))) * 2^g = 2^256 := by
  rw [countP_finRange_eq_range _ (fun n => decide (n % 2^g = 0))]
  have he : 2^256 = 2^(256-g) * 2^g := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [he, countP_mod_mul _ 0 (Nat.two_pow_pos g)]

open Classical in
noncomputable def nonceGame (g : Nat) (hg : g < 64) : HashChainProtocol Nonce where
  d0 := ⟨0, Nat.two_pow_pos 256⟩
  rounds := 1
  frame := frame
  framePrefix := unframeD
  frameMsg := unframeM
  frame_prefix := frame_d
  frame_msg := frame_m
  Live := fun tr => match tr with
    | [(_,y)] => y.val % 2^g = 0
    | _ => False
  eps := Frac.twoNeg g
  doomed_init := id
  flip_bound := by
    intro pre m hpre _
    cases pre with
    | nil =>
      have he := grind_count g hg
      refine Nat.le_trans (Nat.mul_le_mul_right (2^g) (List.countP_mono_left fun y _ hy => ?_))
        (Nat.le_of_eq (he.trans (Nat.one_mul _).symm))
      exact decide_eq_true (@of_decide_eq_true _ (Classical.propDecidable _) hy)
    | cons => simp at hpre

def outputNonce (p : Plan) (I : Bytes) (d : List UInt8) :=
  d ++ Cmd.payload I (rNonce p proofAt 0) 8

def finish (p : Plan) (I : Bytes) : List Cmd → List UInt8 → RomStrategy (List Nonce)
  | [], d =>
    let x := outputNonce p I d
    .query x fun _ => .done (if h : x.length = 40 then [⟨x,h⟩] else [])
  | .set ws :: cs, _ => finish p I cs (wordsBytes ws)
  | .ask a n :: cs, d => .query (d ++ Cmd.payload I a n) fun y => finish p I cs (encode y)

def cost : List Cmd → Nat
  | [] => 1
  | .set _ :: cs => cost cs
  | .ask .. :: cs => cost cs + 1

def schedule (p : Plan) (cap : ByteArray) := program p (preNonce p cap)

def complete (p : Plan) (cap : ByteArray) : RomStrategy Bytes → RomStrategy (List Nonce)
  | .done I => finish p I (schedule p cap) (initV I).dig
  | .query x k => .query x fun y => complete p cap (k y)

theorem finish_within (p : Plan) (I : Bytes) : ∀ cs d, (finish p I cs d).Within (cost cs)
  | [], _ => fun _ => trivial
  | .set _ :: cs, _ => finish_within p I cs _
  | .ask .. :: cs, _ => fun _ => finish_within p I cs _

attribute [local irreducible] preNonce

theorem complete_within (p : Plan) (cap : ByteArray) :
    ∀ Q (A : RomStrategy Bytes), A.Within Q → (complete p cap A).Within (Q + cost (schedule p cap))
  | Q, .done I, _ => by
    rw [complete]
    exact HashChainProtocol.within_mono (cost (schedule p cap)) (Q + cost (schedule p cap))
      (finish p I (schedule p cap) (initV I).dig) (Nat.le_add_left _ _)
      (finish_within p I (schedule p cap) (initV I).dig)
  | 0, .query _ _, h => absurd h id
  | Q+1, .query x k, h => by
    rw [Nat.succ_add]
    exact fun y => complete_within p cap Q (k y) (h y)

def Logged (h : List UInt8 → Digest) (s : RomStrategy (List Nonce)) (x : List UInt8) :=
  ∀ hx : x.length = 40, (s.run h).1 = [⟨x,hx⟩] ∧ (x,h x) ∈ (s.run h).2

theorem finish_logged (p : Plan) (I : Bytes) (h : List UInt8 → Digest) :
    ∀ cs d, Logged h (finish p I cs d) (outputNonce p I (play (byteOracle h) I cs d))
  | [], d => by
    intro hx
    change (outputNonce p I d).length = 40 at hx
    simp only [finish, RomStrategy.run, hx, ↓reduceDIte, play, List.foldl_nil]
    exact ⟨trivial, List.mem_cons_self⟩
  | .set ws :: cs, _ => finish_logged p I h cs (wordsBytes ws)
  | .ask a n :: cs, d => by
    intro hx
    have ht := finish_logged p I h cs (encode (h (d ++ Cmd.payload I a n))) hx
    exact ⟨ht.1, List.mem_cons_of_mem _ ht.2⟩

theorem complete_logged (p : Plan) (cap : ByteArray) (h : List UInt8 → Digest) :
    ∀ (A : RomStrategy Bytes), Logged h (complete p cap A) (nonceInput (byteOracle h) p cap (A.run h).1)
  | .done I => finish_logged p I h (schedule p cap) _
  | .query x k => by
    intro hx
    have ht := complete_logged p cap h (k (h x)) hx
    exact ⟨ht.1, List.mem_cons_of_mem _ ht.2⟩

/-- The input, the commitment, the weights and the claim all use the same
oracle that answered the strategy. -/
def FalseRun (p : Plan) (cap : ByteArray) (I : Bytes) (H : ByteHash) : Prop :=
  let σ := runVH H (envOf p cap false) I (mainSteps p cap false) (initV I)
  let name := circuitName p cap
  σ.ok ∧ σ.facts ∧ ¬ collisionAtH H p cap I ∧
    ¬ ∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracleH H p I 0) T ∧
      Dsig.LastProof.wsum (OracleView.weightH H p name I) T (2 ^ p.n) = OracleView.valueH H p name I

theorem falseRun_sha (p : Plan) (cap : ByteArray) (I : Bytes) :
    FalseRun p cap I Dsig.Sha256.sha256 ↔
    let σ := runV (envOf p cap false) I (mainSteps p cap false) (initV I)
    let name := circuitName p cap
    σ.ok ∧ σ.facts ∧ ¬ collisionAt p cap I ∧
      ¬ ∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T ∧
        Dsig.LastProof.wsum (OracleView.weight p name I) T (2 ^ p.n) = OracleView.value p name I := by
  unfold FalseRun
  rw [runVH_sha, collisionAtH_sha, oracleH_sha, OracleView.weightH_sha, OracleView.valueH_sha]

#assert_std_axioms falseRun_sha

/-- A necessary condition for this event is that the first nonce clears
the verifier's work mask. This gives only the grinding bound. -/
theorem program_grind_bound (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12)
    (hr : 0 < p.rounds.length) (hg : p.grind < 64) (Dom : List (List UInt8)) (nd : Dom.Nodup)
    (Q : Nat) (A : RomStrategy Bytes) (budget : A.Within Q)
    (domain : (complete p cap A).InDom Dom) :
    let q := Q + cost (schedule p cap)
    romFrac Dom (fun h => FalseRun p cap (A.run h).1 (byteOracle h)) ≤
      ⟨q, 1, Nat.one_pos⟩ * Frac.twoNeg p.grind + ⟨q * (q+1), 2^257, Nat.two_pow_pos 257⟩ := by
  intro q
  have bound := (nonceGame p.grind hg).rom_fiat_shamir_sound_inLog Dom nd q
    (complete p cap A) (complete_within p cap Q A budget) domain
  refine Frac.le_trans ?_ bound
  unfold romFrac Frac.ofDiv
  have pos : 0 < (2 ^ 256) ^ Dom.length := Nat.pow_pos (Nat.two_pow_pos 256)
  rw [dite_eq_left pos, dite_eq_left pos]
  apply Nat.mul_le_mul_right
  apply countTables_mono
  intro h hruns
  let I := (A.run h).1
  have hm := low_zero p.grind hg (h (nonceInput (byteOracle h) p cap I))
    (grind_of_run (byteOracle h) p cap I hk hr hruns.2.1)
  have hl := complete_logged p cap h A (nonce_len h p cap I)
  dsimp only
  rw [hl.1]
  exact ⟨rfl, ⟨hl.2, trivial⟩, hm⟩

/-- Every listed verifier has a nonempty prefix through a positive work
test. The probability is over the finite table on `Dom`, with the usual
default outside it. Only the strategy and this prefix need to lie in it. -/
theorem plans_grind_bound (p : Plan) (hp : p ∈ plans) (cap : ByteArray)
    (Dom : List (List UInt8)) (nd : Dom.Nodup)
    (Q : Nat) (A : RomStrategy Bytes) (budget : A.Within Q)
    (domain : (complete p cap A).InDom Dom) :
    let q := Q + cost (schedule p cap)
    0 < p.grind ∧ romFrac Dom (fun h => FalseRun p cap (A.run h).1 (byteOracle h)) ≤
      ⟨q, 1, Nat.one_pos⟩ * Frac.twoNeg p.grind + ⟨q * (q+1), 2^257, Nat.two_pow_pos 257⟩ := by
  have all : plans.all (fun r =>
      decide (r.nch ≤ 12 ∧ 0 < r.rounds.length ∧ 0 < r.grind ∧ r.grind < 64)) = true := by
    decide +kernel
  obtain ⟨hk, hr, pos, hg⟩ := of_decide_eq_true (List.all_eq_true.mp all p hp)
  exact ⟨pos, program_grind_bound p cap hk hr hg Dom nd Q A budget domain⟩

#assert_std_axioms encode_len encode_injective low_word low_zero nonce_len frame_d frame_m grind_count
  complete_within complete_logged program_grind_bound plans_grind_bound

end SolanaLift.LastProof.ProgramRom
