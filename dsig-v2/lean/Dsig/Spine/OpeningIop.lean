import Dsig.Spine.FiatShamir
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.OpeningIop` — the opening as an oracle protocol

The bound opening (`BinPcsVerify.verifyBound`) reads committed codewords through Merkle openings
and draws its coins from a duplex. The protocol it compiles is an interactive oracle proof: the
prover sends messages and oracles, the verifier draws public coins and reads the oracles at the
positions it queries. This module states that protocol as a function on transcripts, so that a
round-by-round state function (`Dsig.Spine.OpeningFs`) has a definite object to be about.

* A transcript is `List (OpMsg × OpCoin)`, one entry per round: round `0` draws `(η, α)`, rounds
  `1 .. wordVars` draw the sum-check's pairs (a fold round's `(α_j, β_j)`, a tail round's
  `(r_j, 0)`), and round `wordVars + 1` draws the grinding word and the stage-`0` query indices
  (`openRounds r = wordVars + 2` rounds).
* `OpMsg` is a proof (`BinPcsVerify.Proof`) and the later-stage oracles `oracle s pos`. Each round
  reads its own part of its own message (`mergedProof`, `mergedOracles`): the lanes from round
  `0`, the sum-check message of round `i` from round `1 + i`, the final polynomial from round
  `1 + totalFolds`, the grinding nonce from the query round, and stage `s`'s oracle from round
  `stageRound r s`, the first round after stage `s - 1`'s folds, where the Rust absorbs the stage's
  root. A prover message may change from round to round; what a round has read stays read.
* `iopQuery r x0 o rFold fin q0`: one query. It folds stage-`0` fiber `q0` read from the committed
  word `x0`; for each later stage of fold width `k` at position `pos` it checks `o s pos` against
  the value folded so far, then folds fiber `pos >>> k` of `o s`; at the end it checks the final
  codeword at the last position (`rebuildGo` and the final check of `queryPhase`, one query at a
  time).
* `iopAccepts r x0 claims tx`: the checks of `verifyBound` other than the Merkle openings (claims
  and shape, the column checks, the sum-check's last claim, the grinding nonce and word) at the
  transcript's coins, and `iopQuery` at every query index.
* `fsTxOf pf o c`: the transcript a proof `pf` with oracles `o` makes at the coins `c` (every
  round's message is `(pf, o)`); `fsTx p r out o` at the coins the bound verifier over the
  permutation `p` draws.

`iopAccepts_fsTxOf`: when the bound verifier accepts (`verifyBound`, over any `[Permutation]`) and
the leaves its Merkle checks hash are the oracles' values (`BindsTo`: the stage-`0` fibers it opens
are `x0` at their positions, and every later fiber it rebuilds is `o s` at its positions), the
transcript has `openRounds r` rounds and `iopAccepts` holds of it. `accepts_iopAccepts` is the
same for `FiatShamir.Accepts`. `BindsTo` is the statement a Merkle extraction gives: the
opened data are the committed oracles unless two hash calls collide.
-/

namespace Dsig.Spine.OpeningIop

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Emit Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir
open Dsig.Emit.Duplex (Permutation)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

abbrev E := BinExt320

/-! ## Messages, coins, transcripts -/

/-- The later-stage oracles: `oracle s pos` is position `pos` of stage `s`'s codeword. -/
abbrev Oracles := Nat → Nat → E

def emptyProof : Proof := ⟨[], [], [], [], [], [], 0, []⟩

/-- A prover message: a proof, each round reading its part, and the later-stage oracles. -/
abbrev OpMsg := Proof × Oracles

def noOpMsg : OpMsg := (emptyProof, fun _ _ => zero)

/-- A round's coins: a pair (`(η, α)`, a fold round's `(α_j, β_j)`, a tail round's `(r_j, 0)`) or
the query round's grinding word and stage-`0` query indices. -/
inductive OpCoin where
  | pair (c : E × E)
  | query (powWord : Nat) (qIdx : List Nat)

def OpCoin.toPair : OpCoin → E × E
  | .pair c => c
  | .query _ _ => (zero, zero)

def OpCoin.powWord : OpCoin → Nat
  | .pair _ => 0
  | .query w _ => w

def OpCoin.qIdx : OpCoin → List Nat
  | .pair _ => []
  | .query _ qs => qs

abbrev OpTx := List (OpMsg × OpCoin)

def noEntry : OpMsg × OpCoin := (noOpMsg, .pair (zero, zero))

def msgAt (tx : OpTx) (i : Nat) : OpMsg := (tx.getD i noEntry).1

def coinAt (tx : OpTx) (i : Nat) : OpCoin := (tx.getD i noEntry).2

/-- `(η, α)`, the `wordVars` sum-check rounds, and the query round. -/
def openRounds (r : Row) : Nat := wordVars r + 2

/-- The round whose message carries stage `s`'s oracle: the first after stage `s - 1`'s folds. -/
def stageRound (r : Row) (s : Nat) : Nat := 1 + (r.folds.take s).sum

/-- The proof the rounds have read: the lanes (round `0`), round `i`'s sum-check message and fold
terms (round `1 + i`), the final polynomial (round `1 + totalFolds`), the nonce (the query round). -/
def mergedProof (r : Row) (tx : OpTx) : Proof :=
  { (msgAt tx 0).1 with
    sumcheck := (List.range (wordVars r)).map fun i => (msgAt tx (1 + i)).1.sumcheck.getD i (zero, zero)
    terms := (List.range (totalFolds r)).map fun i => (msgAt tx (1 + i)).1.terms.getD i (zero, zero)
    final := (msgAt tx (1 + totalFolds r)).1.final
    nonce := (msgAt tx (1 + wordVars r)).1.nonce }

/-- Stage `s`'s oracle, read from the round that commits it. -/
def mergedOracles (r : Row) (tx : OpTx) : Oracles := fun s => (msgAt tx (stageRound r s)).2 s

/-- The coins of a transcript, as `BinPcsVerify.Coins`. -/
def coinsOf (r : Row) (tx : OpTx) : Coins :=
  ⟨(coinAt tx 0).toPair.1, (coinAt tx 0).toPair.2,
    (List.range (wordVars r)).map fun i => (coinAt tx (1 + i)).toPair,
    (coinAt tx (1 + wordVars r)).powWord, (coinAt tx (1 + wordVars r)).qIdx⟩

/-! ## The query check, one query at a time -/

/-- The positions of fiber `q` of width `2^k`. -/
abbrev block (k q : Nat) : List Nat := (List.range (2 ^ k)).map (q * 2 ^ k + ·)

/-- The stages after `0` along one query at position `pos` with folded value `v`: check the stage's
oracle there, fold the fiber of `pos >>> k`, and at the end check the final codeword. -/
def iopQueryGo (tws : Subspaces) (fc : Array (E × E)) (o : Oracles) (fcw : Array E) :
    List Nat → Nat → Nat → Nat → E → Bool
  | [], _, _, pos, v => fcw.getD pos zero == v
  | k :: ks, s, step, pos, v =>
    o s pos == v &&
      iopQueryGo tws fc o fcw ks (s + 1) (step + k) (pos >>> k)
        (foldFiber tws fc (pos >>> k) k step ((block k (pos >>> k)).map (o s)))

/-- **One query** at stage-`0` fiber `q0`: fold `x0`'s fiber, then the stages after `0`. -/
def iopQuery (r : Row) (x0 : Nat → GF2_64) (o : Oracles) (rFold : List (E × E)) (fin : List E)
    (q0 : Nat) : Bool :=
  let tws := twBases (d0 r) (wordVars r + 1)
  let f0 := r.folds.headD 0
  iopQueryGo tws rFold.toArray o (finalCodeword r tws fin) r.folds.tail 1 f0 q0
    (foldFiber tws rFold.toArray q0 f0 0 ((block f0 q0).map fun i => ofLimb0 (x0 i)))

def iopQueries (r : Row) (x0 : Nat → GF2_64) (o : Oracles) (rFold : List (E × E)) (fin : List E)
    (qIdx : List Nat) : Bool :=
  qIdx.all (iopQuery r x0 o rFold fin)

/-- **The oracle verifier**: the checks of `verifyBound` other than the Merkle openings, on the
proof and coins the transcript's rounds read, and every query against `x0` and the oracles. -/
def iopAccepts (r : Row) (x0 : Nat → GF2_64) (claims : List (Claim E)) (tx : OpTx) : Bool :=
  let pf := mergedProof r tx
  let c := coinsOf r tx
  !claimsBad r claims && pf.lanes.length == claims.length &&
    pf.final.length == 2 ^ r.finalVars + 1 && colsOk claims pf && sumcheckOk r claims pf c &&
    (r.powBits != 0 || pf.nonce == 0) && c.powWord % 2 ^ r.powBits == 0 &&
    iopQueries r x0 (mergedOracles r tx) (c.rs.take (totalFolds r)) pf.final c.qIdx

/-! ## The transcript of a proof -/

/-- The transcript of the proof `pf` with oracles `o` at the coins `c`. -/
def fsTxOf (pf : Proof) (o : Oracles) (c : Coins) : OpTx :=
  ((pf, o), .pair (c.eta, c.alpha)) ::
    (c.rs.map (fun x => ((pf, o), OpCoin.pair x)) ++ [((pf, o), .query c.powWord c.qIdx)])

/-- The transcript of a strategy's output at the coins the bound verifier over `p` draws. -/
def fsTx (p : KeccakState → KeccakState) (r : Row) (out : Output) (o : Oracles) : OpTx :=
  fsTxOf out.pf o (coinsBoundP p (.turboShake r.target.digestBytes) r out.pf (@stmtTranscript (Permutation.of p) r out))

/-- **The Merkle openings are the oracles' values**: the stage-`0` fibers the query phase opens are
`x0` at their positions, and every later-stage fiber it rebuilds (and hashes) is `o s` at its
positions. -/
def StagesAre (o : Oracles) : List Nat → Nat → List (List Nat × List E) → Prop
  | k :: ks, s, (qs, fibers) :: rest =>
    fibers = (qs.flatMap (block k)).map (o s) ∧ StagesAre o ks (s + 1) rest
  | _, _, _ => True

def BindsTo (r : Row) (pf : Proof) (x0 : Nat → GF2_64) (o : Oracles) (rFold : List (E × E))
    (qIdx : List Nat) : Prop :=
  let tws := twBases (d0 r) (wordVars r + 1)
  let fc := rFold.toArray
  let qs := dedupSorted (qIdx.mergeSort (· ≤ ·))
  let f0 := r.folds.headD 0
  let op0 := pf.openings.headD default
  op0.base = (qs.flatMap (block f0)).map x0 ∧
  ∀ stages lastQ lastFolds,
    rebuildGo tws fc pf r.folds.tail 1 f0 qs
        ((qs.zip (chunks (2 ^ f0) op0.base)).map fun (q, f) => foldFiber tws fc q f0 0 (f.map ofLimb0)) =
      .ok (stages, lastQ, lastFolds) →
    StagesAre o r.folds.tail 1 stages

/-! ## List facts -/

theorem mem_dedupSorted : ∀ (l : List Nat) (x : Nat), x ∈ dedupSorted l ↔ x ∈ l
  | [], _ => by simp [dedupSorted]
  | [_], _ => by simp [dedupSorted]
  | a :: b :: tl, x => by
    have ih := mem_dedupSorted (b :: tl) x
    rw [dedupSorted]
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · exact fun h => Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact h
    · simp only [beq_iff_eq, hab, ↓reduceIte, List.mem_cons, ih]

theorem dedupSorted_pairwise : ∀ l : List Nat, l.Pairwise (· ≤ ·) → (dedupSorted l).Pairwise (· < ·)
  | [], _ => by simp [dedupSorted]
  | [_], _ => by simp [dedupSorted]
  | a :: b :: tl, h => by
    have ih := dedupSorted_pairwise (b :: tl) (List.Pairwise.of_cons h)
    rw [dedupSorted]
    by_cases hab : a = b
    · simp only [hab, beq_self_eq_true, ↓reduceIte]
      exact ih
    · simp only [beq_iff_eq, hab, ↓reduceIte]
      refine List.Pairwise.cons (fun y hy => ?_) ih
      have hab' : a ≤ b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
      have hy' : y ∈ b :: tl := (mem_dedupSorted (b :: tl) y).mp hy
      rcases List.mem_cons.mp hy' with rfl | hyt
      · omega
      · have := (List.pairwise_cons.mp (List.Pairwise.of_cons h)).1 y hyt
        omega

theorem sorted_queries (qIdx : List Nat) :
    (dedupSorted (qIdx.mergeSort (· ≤ ·))).Pairwise (· < ·) := by
  apply dedupSorted_pairwise
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) qIdx
  exact h.imp fun hab => by simpa using hab

theorem mem_queries (qIdx : List Nat) (q : Nat) (h : q ∈ qIdx) :
    q ∈ dedupSorted (qIdx.mergeSort (· ≤ ·)) :=
  (mem_dedupSorted _ q).mpr (List.mem_mergeSort.mpr h)

theorem shift_pairwise (k : Nat) (l : List Nat) (h : l.Pairwise (· < ·)) :
    (l.map (· >>> k)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact h.imp fun hab => by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.le_of_lt hab)

theorem mem_block_shift (k pos : Nat) : pos ∈ block k (pos >>> k) := by
  simp only [block, List.mem_map, List.mem_range]
  refine ⟨pos % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k), ?_⟩
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  exact Nat.div_add_mod pos (2 ^ k)

theorem blocks_pairwise (k : Nat) (qs : List Nat) (h : qs.Pairwise (· < ·)) :
    (qs.flatMap (block k)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun q _ => ?_, h.imp fun {a b} hab => ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun hij => by omega
  · intro x hx y hy
    simp only [block, List.mem_map, List.mem_range] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, _, rfl⟩ := hy
    have : (a + 1) * 2 ^ k ≤ b * 2 ^ k := Nat.mul_le_mul_right _ hab
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem chunks_go_flatMap {α : Type} (k : Nat) (hk : 0 < k) (B : Nat → List α)
    (hB : ∀ q, (B q).length = k) :
    ∀ (qs : List Nat) (fuel : Nat), (qs.flatMap B).length ≤ fuel →
      chunks.go k fuel (qs.flatMap B) = qs.map B
  | [], fuel, _ => by cases fuel <;> rfl
  | q :: qs, fuel, h => by
    rw [List.flatMap_cons] at h ⊢
    rw [List.length_append, hB] at h
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨a, t, hat⟩ : ∃ a t, B q = a :: t := by
      cases hq : B q with
      | nil => have := hB q; rw [hq] at this; simp at this; omega
      | cons a t => exact ⟨a, t, rfl⟩
    have hgo : chunks.go k (n + 1) (B q ++ qs.flatMap B) =
        (B q ++ qs.flatMap B).take k :: chunks.go k n ((B q ++ qs.flatMap B).drop k) := by
      rw [hat]; rfl
    rw [hgo, List.take_left' (hB q), List.drop_left' (hB q),
      chunks_go_flatMap k hk B hB qs n (by omega), List.map_cons]

theorem chunks_flatMap {α : Type} (k : Nat) (hk : 0 < k) (B : Nat → List α)
    (hB : ∀ q, (B q).length = k) (qs : List Nat) :
    chunks k (qs.flatMap B) = qs.map B :=
  chunks_go_flatMap k hk B hB qs _ (Nat.le_refl _)

theorem zip_map_self {α β : Type} (g : α → β) : ∀ l : List α, l.zip (l.map g) = l.map fun x => (x, g x)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self g l]

/-! ## `fill` puts the folded values at their positions -/

theorem dropWhile_head_false {α : Type} (P : α → Bool) :
    ∀ (l : List α) (a : α) (t : List α), l.dropWhile P = a :: t → P a = false
  | [], _, _, h => by simp at h
  | b :: l, a, t, h => by
    rw [List.dropWhile_cons] at h
    cases hb : P b with
    | true => rw [hb] at h; exact dropWhile_head_false P l a t h
    | false =>
      rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      rw [← h.1]; exact hb

theorem mem_dropWhile_of {α : Type} (P : α → Bool) (x : α) (hx : P x = false) :
    ∀ l : List α, x ∈ l → x ∈ l.dropWhile P
  | [], h => h
  | b :: l, h => by
    rw [List.dropWhile_cons]
    cases hb : P b with
    | true =>
      simp only [↓reduceIte]
      rcases List.mem_cons.mp h with rfl | h'
      · rw [hx] at hb; cases hb
      · exact mem_dropWhile_of P x hx l h'
    | false => simpa using h

theorem dropWhile_keys_pairwise (P : Nat × E → Bool) :
    ∀ l : List (Nat × E), (l.map Prod.fst).Pairwise (· < ·) →
      ((l.dropWhile P).map Prod.fst).Pairwise (· < ·)
  | [], h => h
  | b :: l, h => by
    rw [List.dropWhile_cons]
    cases P b with
    | true => exact dropWhile_keys_pairwise P l (List.Pairwise.of_cons (by simpa using h))
    | false => exact h

theorem fill_spec : ∀ (ps : List Nat) (known : List (Nat × E)) (sent : List E) (h : Nat → E),
    ps.Pairwise (· ≤ ·) → (known.map Prod.fst).Pairwise (· < ·) → fill ps known sent = ps.map h →
    ∀ p f, (p, f) ∈ known → p ∈ ps → h p = f
  | [], _, _, _, _, _, _, _, _, _, hp => by simp at hp
  | p' :: ps, known, sent, h, hps, hkn, hfill, p, f, hpf, hp => by
    have hkn' : ((known.dropWhile fun x => decide (x.1 < p')).map Prod.fst).Pairwise (· < ·) :=
      dropWhile_keys_pairwise _ known hkn
    have key : ∃ x sent', fill (p' :: ps) known sent =
        x :: fill ps (known.dropWhile fun x => decide (x.1 < p')) sent' ∧
        ∀ f, (p', f) ∈ known → x = f := by
      have hmem : ∀ f, (p', f) ∈ known → (p', f) ∈ known.dropWhile fun x => decide (x.1 < p') :=
        fun f hf => mem_dropWhile_of _ (p', f) (by simp) known hf
      have hhead := dropWhile_head_false (fun x : Nat × E => decide (x.1 < p')) known
      simp only [fill]
      generalize hk : known.dropWhile (fun x => decide (x.1 < p')) = known' at hmem hkn' hhead ⊢
      cases known' with
      | nil =>
        refine ⟨_, _, rfl, fun f hf => ?_⟩
        have := hmem f hf
        simp at this
      | cons e rest =>
        obtain ⟨q, f'⟩ := e
        have hq : ¬ q < p' := by
          have := hhead (q, f') rest rfl
          simpa using this
        have hpair : ((q :: rest.map Prod.fst)).Pairwise (· < ·) := by simpa using hkn'
        by_cases hqp : q = p'
        · subst hqp
          refine ⟨f', sent, by simp, fun f hf => ?_⟩
          rcases List.mem_cons.mp (hmem f hf) with he | hr
          · exact (Prod.mk.inj he).2.symm
          · have := (List.pairwise_cons.mp hpair).1 q (List.mem_map.mpr ⟨(q, f), hr, rfl⟩)
            omega
        · refine ⟨sent.headD zero, sent.tail, by simp [hqp], fun f hf => ?_⟩
          rcases List.mem_cons.mp (hmem f hf) with he | hr
          · exact absurd (Prod.mk.inj he).1.symm hqp
          · have := (List.pairwise_cons.mp hpair).1 p' (List.mem_map.mpr ⟨(p', f), hr, rfl⟩)
            omega
    obtain ⟨x, sent', hx, hxf⟩ := key
    rw [hx, List.map_cons] at hfill
    obtain ⟨hx1, hrest⟩ := List.cons.inj hfill
    by_cases hpp : p = p'
    · subst hpp; rw [← hx1]; exact hxf f hpf
    · have hpin : p ∈ ps := by
        rcases List.mem_cons.mp hp with h' | h'
        · exact absurd h' hpp
        · exact h'
      have hle : p' ≤ p := (List.pairwise_cons.mp hps).1 p hpin
      exact fill_spec ps _ sent' h (List.Pairwise.of_cons hps) hkn' hrest p f
        (mem_dropWhile_of _ (p, f) (by simp; omega) known hpf) hpin

/-! ## The batched query phase answers every query -/

theorem rebuildGo_queries (tws : Subspaces) (fc : Array (E × E)) (o : Oracles) (fcw : Array E)
    (pf : Proof) :
    ∀ (ks : List Nat) (s step : Nat) (prev : List Nat) (g : Nat → E)
      (stages : List (List Nat × List E)) (lastQ : List Nat) (lastFolds : List E),
      prev.Pairwise (· < ·) →
      rebuildGo tws fc pf ks s step prev (prev.map g) = .ok (stages, lastQ, lastFolds) →
      StagesAre o ks s stages →
      ((lastQ.zip lastFolds).all fun (pos, f) => fcw.getD pos zero == f) = true →
      ∀ pos ∈ prev, iopQueryGo tws fc o fcw ks s step pos (g pos) = true
  | [], s, step, prev, g, stages, lastQ, lastFolds, _, h, _, hfin, pos, hpos => by
    simp only [rebuildGo, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rw [zip_map_self, List.all_map, List.all_eq_true] at hfin
    exact hfin pos hpos
  | k :: ks, s, step, prev, g, stages, lastQ, lastFolds, hprev, h, hst, hfin, pos, hpos => by
    rw [rebuildGo] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st lq lf hinner
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hfib, hst'⟩ := hst
        let nextQ := dedupSorted (prev.map (· >>> k))
        have hnext : nextQ.Pairwise (· < ·) := dedupSorted_pairwise _ (shift_pairwise k prev hprev)
        have hposQ : pos >>> k ∈ nextQ :=
          (mem_dedupSorted _ _).mpr (List.mem_map.mpr ⟨pos, hpos, rfl⟩)
        have hps : (nextQ.flatMap (block k)).Pairwise (· ≤ ·) := blocks_pairwise k nextQ hnext
        have hkeys : ((prev.zip (prev.map g)).map Prod.fst).Pairwise (· < ·) := by
          have : (prev.map fun x => (x, g x)).map Prod.fst = prev := by simp [Function.comp_def]
          rw [zip_map_self, this]; exact hprev
        -- The stage's oracle holds the value folded so far.
        have hcheck : o s pos = g pos :=
          fill_spec _ _ _ (o s) hps hkeys hfib pos (g pos)
            (by rw [zip_map_self]; exact List.mem_map.mpr ⟨pos, hpos, rfl⟩)
            (List.mem_flatMap.mpr ⟨pos >>> k, hposQ, mem_block_shift k pos⟩)
        -- The next stage's folds are a function of position.
        let g' : Nat → E := fun q => foldFiber tws fc q k step ((block k q).map (o s))
        have hfolds : (nextQ.zip (chunks (2 ^ k) ((nextQ.flatMap (block k)).map (o s)))).map
            (fun (x : Nat × List E) => foldFiber tws fc x.1 k step x.2) = nextQ.map g' := by
          rw [List.map_flatMap, chunks_flatMap (2 ^ k) (Nat.two_pow_pos k) _
            (fun q => by simp [block]), zip_map_self, List.map_map]
          rfl
        rw [hfib, hfolds] at hinner
        have ih := rebuildGo_queries tws fc o fcw pf ks (s + 1) (step + k) nextQ g' st lq lf hnext
          hinner hst' hfin (pos >>> k) hposQ
        simp only [iopQueryGo, hcheck, beq_self_eq_true, Bool.true_and]
        exact ih

/-- **An accepted query phase answers every query of the oracle protocol**, when the opened data
are the oracles' values. -/
theorem iopQueries_of_queryPhase [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof)
    (rFold : List (E × E)) (fin : List E) (qIdx : List Nat) (x0 : Nat → GF2_64) (o : Oracles)
    (hq : queryPhase ms r root pf rFold fin qIdx = .ok ()) (hbind : BindsTo r pf x0 o rFold qIdx) :
    iopQueries r x0 o rFold fin qIdx = true := by
  obtain ⟨hbase, hstages⟩ := hbind
  unfold queryPhase at hq
  dsimp only at hq
  split at hq
  · cases hq
  split at hq
  · cases hq
  split at hq
  · cases hq
  rename_i stages lastQ lastFolds hreb
  split at hq
  · cases hq
  split at hq
  · cases hq
  rename_i hmerkle
  split at hq
  · rename_i hfin
    let tws := twBases (d0 r) (wordVars r + 1)
    let f0 := r.folds.headD 0
    let qs := dedupSorted (qIdx.mergeSort (· ≤ ·))
    let g0 : Nat → E := fun q =>
      foldFiber tws rFold.toArray q f0 0 ((block f0 q).map fun i => ofLimb0 (x0 i))
    have hfolds0 : (qs.zip (chunks (2 ^ f0) (pf.openings.headD default).base)).map
        (fun (x : Nat × List GF2_64) => foldFiber tws rFold.toArray x.1 f0 0 (x.2.map ofLimb0)) =
        qs.map g0 := by
      rw [hbase, List.map_flatMap, chunks_flatMap (2 ^ f0) (Nat.two_pow_pos f0) _
        (fun q => by simp only [block, List.length_map, List.length_range] <;> rfl), zip_map_self, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [g0, Function.comp_def, List.map_map]
      rfl
    have hst := hstages stages lastQ lastFolds hreb
    rw [hfolds0] at hreb
    unfold iopQueries
    rw [List.all_eq_true]
    intro q0 hq0
    exact rebuildGo_queries tws rFold.toArray o (finalCodeword r tws fin) pf r.folds.tail 1 f0 qs g0
      stages lastQ lastFolds (sorted_queries qIdx) hreb hst hfin q0 (mem_queries qIdx q0 hq0)
  · cases hq

/-! ## The transcript of an accepted proof is accepted -/

theorem length_runRounds [Permutation] (f : Nat → Transcript → (E × E) × Transcript) :
    ∀ (n i : Nat) (t : Transcript), (runRounds f i n t).1.length = n
  | 0, _, _ => rfl
  | n + 1, i, t => by
    simp only [runRounds]
    have ih := length_runRounds f n (i + 1) (f i t).2
    revert ih
    generalize runRounds f (i + 1) n (f i t).2 = rr
    intro ih
    simp [ih]

theorem length_foldStages [Permutation] (db : Nat) (pf : Proof) (nStages : Nat) :
    ∀ (ks : List Nat) (s i : Nat) (t : Transcript), (foldStages db pf nStages ks s i t).1.length = ks.sum
  | [], _, _, _ => rfl
  | k :: ks, s, i, t => by
    simp only [foldStages]
    have h1 := length_runRounds (foldRound pf) k i t
    generalize runRounds (foldRound pf) i k t = rr at h1 ⊢
    obtain ⟨xs, t'⟩ := rr
    have h2 := length_foldStages db pf nStages ks (s + 1) (i + k)
      (if s + 1 < nStages then t'.absorbDigest db (pf.roots.getD s []) else t')
    generalize foldStages db pf nStages ks (s + 1) (i + k)
      (if s + 1 < nStages then t'.absorbDigest db (pf.roots.getD s []) else t') = ff at h2 ⊢
    obtain ⟨ys, t''⟩ := ff
    simp only [List.length_append, List.sum_cons] at h1 h2 ⊢
    omega

theorem length_coinsBound_rs [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (t : Transcript) :
    (coinsBound ms r pf t).rs.length = r.folds.sum + r.finalVars := by
  unfold coinsBound coinsFrom
  try dsimp only
  generalize (pf.lanes.foldl (fun t s => t.absorbExts s) (bindBound t)).challengeExt = a
  obtain ⟨eta, t1⟩ := a
  try dsimp only
  generalize t1.challengeExt = b
  obtain ⟨alpha, t2⟩ := b
  try dsimp only
  have h1 := length_foldStages ms.db pf r.folds.length r.folds 0 0 t2
  generalize foldStages ms.db pf r.folds.length r.folds 0 0 t2 = ff at h1 ⊢
  obtain ⟨fs, t3⟩ := ff
  try dsimp only
  have h2 := length_runRounds (tailRound pf) r.finalVars (totalFolds r) (t3.absorbExts pf.final)
  generalize runRounds (tailRound pf) (totalFolds r) r.finalVars (t3.absorbExts pf.final) = tt at h2 ⊢
  obtain ⟨ts, t4⟩ := tt
  try dsimp only
  generalize (t4.absorbWord pf.nonce).drawWord = w
  obtain ⟨wv, t5⟩ := w
  try dsimp only
  generalize sampleQueries (d0 r - r.folds.headD 0) r.queries t5 = sq
  obtain ⟨qs, t6⟩ := sq
  simp only [List.length_append, h1, h2]

theorem map_range_getD {α : Type} (d : α) (l : List α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem msgAt_fsTxOf (pf : Proof) (o : Oracles) (c : Coins) (i : Nat)
    (hi : i < (fsTxOf pf o c).length) : msgAt (fsTxOf pf o c) i = (pf, o) := by
  unfold msgAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hall : ∀ e ∈ fsTxOf pf o c, e.1 = (pf, o) := by
    intro e he
    simp only [fsTxOf, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨x, _, rfl⟩ | rfl | h
    · rfl
    · rfl
    · rfl
    · simp at h
  exact hall _ (List.getElem_mem hi)

theorem length_fsTxOf (pf : Proof) (o : Oracles) (c : Coins) :
    (fsTxOf pf o c).length = c.rs.length + 2 := by
  simp [fsTxOf]

theorem coinAt_fsTxOf_succ (pf : Proof) (o : Oracles) (c : Coins) (i : Nat) (hi : i < c.rs.length) :
    coinAt (fsTxOf pf o c) (1 + i) = .pair (c.rs[i]'hi) := by
  unfold coinAt fsTxOf
  rw [Nat.add_comm, List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hi)]
  simp [List.getElem?_eq_getElem hi]

theorem coinAt_fsTxOf_last (pf : Proof) (o : Oracles) (c : Coins) :
    coinAt (fsTxOf pf o c) (1 + c.rs.length) = .query c.powWord c.qIdx := by
  unfold coinAt fsTxOf
  rw [Nat.add_comm, List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

theorem coinsOf_fsTxOf (r : Row) (pf : Proof) (o : Oracles) (c : Coins)
    (hlen : c.rs.length = wordVars r) : coinsOf r (fsTxOf pf o c) = c := by
  obtain ⟨eta, alpha, rs, w, qs⟩ := c
  simp only at hlen
  unfold coinsOf
  rw [← hlen, coinAt_fsTxOf_last]
  have hrs : ((List.range rs.length).map fun i => (coinAt (fsTxOf pf o ⟨eta, alpha, rs, w, qs⟩) (1 + i)).toPair) = rs := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [coinAt_fsTxOf_succ pf o _ i h2]
    rfl
  rw [hrs]
  rfl

theorem mergedProof_fsTxOf (r : Row) (pf : Proof) (o : Oracles) (c : Coins)
    (hlen : c.rs.length = wordVars r) (hsc : pf.sumcheck.length = wordVars r)
    (htm : pf.terms.length = totalFolds r) (htf : totalFolds r ≤ wordVars r) :
    mergedProof r (fsTxOf pf o c) = pf := by
  have hL : (fsTxOf pf o c).length = wordVars r + 2 := by rw [length_fsTxOf, hlen]
  have hm : ∀ i, i ≤ wordVars r + 1 → msgAt (fsTxOf pf o c) i = (pf, o) := fun i hi =>
    msgAt_fsTxOf pf o c i (by omega)
  unfold mergedProof
  rw [hm 0 (by omega), hm (1 + totalFolds r) (by omega), hm (1 + wordVars r) (by omega)]
  have hs : ((List.range (wordVars r)).map fun i => (msgAt (fsTxOf pf o c) (1 + i)).1.sumcheck.getD i (zero, zero)) =
      pf.sumcheck := by
    rw [List.map_congr_left (g := fun i => pf.sumcheck.getD i (zero, zero)) fun i hi => by
      rw [hm (1 + i) (by simp at hi; omega)], ← hsc, map_range_getD]
  have ht : ((List.range (totalFolds r)).map fun i => (msgAt (fsTxOf pf o c) (1 + i)).1.terms.getD i (zero, zero)) =
      pf.terms := by
    rw [List.map_congr_left (g := fun i => pf.terms.getD i (zero, zero)) fun i hi => by
      rw [hm (1 + i) (by simp at hi; omega)], ← htm, map_range_getD]
  rw [hs, ht]

theorem mergedOracles_fsTxOf (r : Row) (pf : Proof) (o : Oracles) (c : Coins)
    (hlen : c.rs.length = wordVars r) (hsum : r.folds.sum ≤ wordVars r) :
    mergedOracles r (fsTxOf pf o c) = o := by
  funext s
  unfold mergedOracles stageRound
  have htake : (r.folds.take s).sum ≤ r.folds.sum := by
    have h := List.take_append_drop s r.folds
    have : (r.folds.take s).sum + (r.folds.drop s).sum = r.folds.sum := by
      rw [← List.sum_append, h]
    omega
  rw [msgAt_fsTxOf pf o c _ (by rw [length_fsTxOf, hlen]; omega)]

/-- **The transcript of an accepted proof is an accepted transcript of the oracle protocol.** If the
bound verifier (over any permutation) accepts a proof at a row whose fold schedule and final
polynomial cover the word's variables, and the leaves its Merkle checks hash are `x0` and the
oracles `o` at their positions (`BindsTo`), then the proof's transcript at the coins the verifier
drew has `openRounds r` rounds and `iopAccepts` holds of it. -/
theorem iopAccepts_fsTxOf [Permutation] (ms : MerkleSuite) (r : Row) (hfv : r.folds.sum + r.finalVars = wordVars r)
    (root : Bytes) (claims : List (Claim E)) (pf : Proof) (t : Transcript)
    (x0 : Nat → GF2_64) (o : Oracles)
    (hacc : verifyBound ms r root claims pf t = .ok ())
    (hbind : BindsTo r pf x0 o ((coinsBound ms r pf t).rs.take (totalFolds r)) (coinsBound ms r pf t).qIdx) :
    (fsTxOf pf o (coinsBound ms r pf t)).length = openRounds r ∧
      iopAccepts r x0 claims (fsTxOf pf o (coinsBound ms r pf t)) = true := by
  have hlen : (coinsBound ms r pf t).rs.length = wordVars r := by rw [length_coinsBound_rs, hfv]
  obtain ⟨hcl, hsh, hcols, hsc, hnz, hpow, _, hq⟩ := (verifyBound_ok_iff ms r root claims pf t).mp hacc
  have hshape : pf.lanes.length = claims.length ∧ pf.sumcheck.length = wordVars r ∧
      pf.terms.length = totalFolds r ∧ pf.final.length = 2 ^ r.finalVars + 1 := by
    simp only [shapeBad, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hsh
    exact ⟨hsh.1.1.1.1.1, hsh.1.1.1.1.2, hsh.1.1.2, hsh.1.2⟩
  have htf : totalFolds r ≤ wordVars r := by
    show r.shape.wordVars - r.shape.finalVars ≤ r.shape.wordVars
    omega
  refine ⟨by rw [length_fsTxOf, hlen]; rfl, ?_⟩
  unfold iopAccepts
  rw [mergedProof_fsTxOf r pf o _ hlen hshape.2.1 hshape.2.2.1 htf, coinsOf_fsTxOf r pf o _ hlen,
    mergedOracles_fsTxOf r pf o _ hlen (by omega)]
  have hiq := iopQueries_of_queryPhase ms r root pf _ pf.final _ x0 o hq hbind
  simp only [hcl, hshape.1, hshape.2.2.2, hcols, hsc, hiq, Bool.not_false, beq_self_eq_true,
    Bool.true_and, Bool.and_true, hpow]
  by_cases h0 : r.powBits = 0
  · simp [h0, hnz h0]
  · simp [h0]

/-- `iopAccepts_fsTxOf` for the verifier over the permutation `p` (`FiatShamir.Accepts`). -/
theorem accepts_iopAccepts (p : KeccakState → KeccakState) (r : Row)
    (hfv : r.folds.sum + r.finalVars = wordVars r) (out : Output) (x0 : Nat → GF2_64) (o : Oracles)
    (hacc : Accepts p r out)
    (hbind : BindsTo r out.pf x0 o
      ((coinsBoundP p (.turboShake r.target.digestBytes) r out.pf (@stmtTranscript (Permutation.of p) r out)).rs.take
        (totalFolds r))
      (coinsBoundP p (.turboShake r.target.digestBytes) r out.pf (@stmtTranscript (Permutation.of p) r out)).qIdx) :
    (fsTx p r out o).length = openRounds r ∧ iopAccepts r x0 out.claims (fsTx p r out o) = true :=
  @iopAccepts_fsTxOf (Permutation.of p) (.turboShake r.target.digestBytes) r hfv out.root out.claims out.pf _ x0 o hacc hbind

#assert_std_axioms fill_spec rebuildGo_queries iopQueries_of_queryPhase length_coinsBound_rs
  iopAccepts_fsTxOf accepts_iopAccepts

end Dsig.Spine.OpeningIop
