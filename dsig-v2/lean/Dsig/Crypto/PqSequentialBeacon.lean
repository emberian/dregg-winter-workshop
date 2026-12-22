-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.MlDsa.Spec
import Dsig.Emit.TurboShake
import Dsig.Tactics.KernelDecide
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# A sequential beacon: iterated TurboSHAKE256, its checkpoints and its gates

What `dsig_dark_coord::pq_vdf` computes and checks, as functions of the hash: `T` steps `s ↦ H (s ‖ tag)`
from an input, `K + 1` checkpoints of them under a Merkle root, the receiver that replays the chunks
(`verify`, Rust `verify_parallel_with_limit`), the opening of one chunk (`openingOk`, Rust
`verify_checkpoint_opening`), and the gates built over it.

* `verify_output`, `beacon_unique`: an accepted proof's output is the `T`-fold step of its input, whatever the
  hash; two accepted proofs for one input, domain and count have one output. `verify_honest`: the honest proof is accepted;
* `opening_sound`: a chunk opened against an accepted proof's root is that proof's, or two strings hashed collide;
* `sequential`: whoever asks the hash in fewer than `T` rounds, however many strings a round, and still has the output
  used some step's answer before asking for it (`Guess`, with the step);
* `temporal_gate_output`: the condition `TemporalEpoch` of `sec_gated_release` opens on one output;
* `clock_output`, `clock_rounds`: a ledger's clock runs `rate` steps a slot, each batch's from a seed made of the last
  output and the state it starts from, so the slots of many batches together take that many rounds one after another.

`sequential` has no probability in it: that a 256-bit answer of a random function is used before it is asked for with
probability at most (strings used) / 2^256 is the reader's step. How long a round takes is a fact about hardware.
-/

namespace Dsig.Crypto.PqSequentialBeacon

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- `u64`, little-endian. -/
def le8 (n : Nat) : Bytes := (List.range 8).map fun i => UInt8.ofNat (n / 256 ^ i % 256)

/-- The hash of everything here: 32 bytes of TurboSHAKE256 with domain byte `0x1F`. -/
def turbo (b : Bytes) : Bytes := Dsig.Emit.turboShake256List b 0x1F 32

def str (s : String) : Bytes := s.toUTF8.data.toList

section
variable (H : Bytes → Bytes)

/-- `derive_vdf_domain_tag`: the domain's length is hashed before it. -/
def domainTag (domain : Bytes) : Bytes := H (str "DRG/PQVDF/DOM/v1" ++ le8 domain.length ++ domain)

def step (tag s : Bytes) : Bytes := H (s ++ tag)

/-- `n` steps from `s`. -/
def run (tag s : Bytes) : Nat → Bytes
  | 0 => s
  | n + 1 => step H tag (run tag s n)

theorem run_add (tag s : Bytes) (a : Nat) : ∀ b, run H tag (run H tag s a) b = run H tag s (a + b)
  | 0 => rfl
  | b + 1 => by rw [run, run_add tag s a b]; rfl

/-! ## Checkpoints -/

def leafBytes (tag : Bytes) (len j : Nat) (a b : Bytes) : Bytes :=
  str "DRG/PQVDF/LEAF/v1" ++ tag ++ le8 len ++ le8 j ++ a ++ b

def nodeBytes (a b : Bytes) : Bytes := str "DRG/PQVDF/NODE/v1" ++ a ++ b

/-- The strings of the leaves: chunk `j` goes from checkpoint `j` to the next. -/
def leaves (tag : Bytes) (len : Nat) : Nat → List Bytes → List Bytes
  | j, a :: b :: cs => leafBytes tag len j a b :: leaves tag len (j + 1) (b :: cs)
  | _, _ => []

def pairs : List Bytes → List Bytes
  | a :: b :: l => nodeBytes a b :: pairs l
  | _ => []

/-- The root over `2 ^ depth` nodes. -/
def rootOf : Nat → List Bytes → Bytes
  | 0, l => l.headD []
  | d + 1, l => rootOf d ((pairs l).map H)

/-- What it hashes. -/
def rootAsks : Nat → List Bytes → List Bytes
  | 0, _ => []
  | d + 1, l => pairs l ++ rootAsks d ((pairs l).map H)

/-- The least depth that holds `k` leaves. -/
def depthOf (k : Nat) : Nat := if k ≤ 1 then 0 else Nat.log2 (k - 1) + 1

def zero : Bytes := List.replicate 32 0

/-- Leaves, filled up with zeros to a power of two. -/
def layer (tag : Bytes) (len : Nat) (cs : List Bytes) : List Bytes :=
  let l := (leaves tag len 0 cs).map H
  l ++ List.replicate (2 ^ depthOf l.length - l.length) zero

structure Proof where
  input : Bytes
  output : Bytes
  tag : Bytes
  steps : Nat
  chunks : Nat
  checkpoints : List Bytes
  root : Bytes

def treeRoot (tag : Bytes) (len : Nat) (cs : List Bytes) : Bytes := rootOf H (depthOf (cs.length - 1)) (layer H tag len cs)

/-- Each chunk of `len` steps goes from one checkpoint to the next. -/
def chunksOk (tag : Bytes) (len : Nat) : List Bytes → Bool
  | a :: b :: cs => decide (run H tag a len = b) && chunksOk tag len (b :: cs)
  | _ => true

/-- `MAX_CHUNKS`. -/
def maxChunks : Nat := 2 ^ 20

/-- `verify_parallel_with_limit`. -/
def verify (p : Proof) (domain : Bytes) (limit : Nat) : Bool :=
  decide (p.steps ≤ limit ∧ p.steps ≠ 0 ∧ p.chunks ≠ 0 ∧ p.chunks ≤ maxChunks ∧ p.steps % p.chunks = 0 ∧
    p.tag = domainTag H domain ∧ p.checkpoints.length = p.chunks + 1 ∧ p.checkpoints.head? = some p.input ∧
    p.checkpoints.getLast? = some p.output ∧ p.root = treeRoot H p.tag (p.steps / p.chunks) p.checkpoints) &&
    chunksOk H p.tag (p.steps / p.chunks) p.checkpoints

theorem chunksOk_last (tag : Bytes) (len : Nat) : ∀ (cs : List Bytes) (a z : Bytes), chunksOk H tag len (a :: cs) = true →
    (a :: cs).getLast? = some z → z = run H tag a (len * cs.length)
  | [], a, z, _, h => by simp at h; rw [← h]; rfl
  | b :: cs, a, z, hk, h => by
    simp only [chunksOk, Bool.and_eq_true, decide_eq_true_eq] at hk
    rw [List.getLast?_cons_cons] at h
    rw [chunksOk_last tag len cs b z hk.2 h, ← hk.1, run_add, List.length_cons, Nat.mul_succ, Nat.add_comm len]

variable {H}

theorem verify_parts {p : Proof} {domain : Bytes} {limit : Nat} (h : verify H p domain limit = true) :
    p.steps ≤ limit ∧ p.chunks ≠ 0 ∧ p.steps % p.chunks = 0 ∧ p.tag = domainTag H domain ∧
      p.checkpoints.length = p.chunks + 1 ∧ p.root = treeRoot H p.tag (p.steps / p.chunks) p.checkpoints ∧
      p.checkpoints.head? = some p.input ∧ p.checkpoints.getLast? = some p.output ∧
      chunksOk H p.tag (p.steps / p.chunks) p.checkpoints = true := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, -, b, -, c, d, e, f, g, i⟩, k⟩ := h
  exact ⟨a, b, c, d, e, i, f, g, k⟩

/-- **An accepted output is the input taken so many steps.** No assumption on the hash. -/
theorem verify_output {p : Proof} {domain : Bytes} {limit : Nat} (h : verify H p domain limit = true) :
    p.output = run H (domainTag H domain) p.input p.steps := by
  obtain ⟨-, -, hm, ht, hl, -, hi, ho, hk⟩ := verify_parts h
  cases hc : p.checkpoints with
  | nil => rw [hc] at hi; cases hi
  | cons a cs =>
    rw [hc] at hl hi ho hk
    obtain rfl : a = p.input := Option.some.inj hi
    have hn : cs.length = p.chunks := by simpa using hl
    rw [chunksOk_last H _ _ cs _ _ hk ho, hn, ht, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)]

/-- **One output** for an input, a domain and a count. -/
theorem beacon_unique {p q : Proof} {domain : Bytes} {l l' : Nat} (hp : verify H p domain l = true)
    (hq : verify H q domain l' = true) (input : p.input = q.input) (steps : p.steps = q.steps) : p.output = q.output := by
  rw [verify_output hp, verify_output hq, input, steps]

variable (H)

/-- `k + 1` checkpoints, `len` steps apart. -/
def marks (tag s : Bytes) (len : Nat) : Nat → List Bytes
  | 0 => [s]
  | k + 1 => s :: marks tag (run H tag s len) len k

/-- `prove_streaming_checkpoints`. -/
def prove (input domain : Bytes) (steps chunks : Nat) : Proof :=
  let tag := domainTag H domain
  let cs := marks H tag input (steps / chunks) chunks
  ⟨input, run H tag input steps, tag, steps, chunks, cs, treeRoot H tag (steps / chunks) cs⟩

theorem marks_shape (tag : Bytes) (len : Nat) : ∀ (k : Nat) (s : Bytes), (marks H tag s len k).length = k + 1 ∧
    (marks H tag s len k).head? = some s ∧ (marks H tag s len k).getLast? = some (run H tag s (len * k)) ∧
    chunksOk H tag len (marks H tag s len k) = true
  | 0, s => ⟨rfl, rfl, rfl, rfl⟩
  | k + 1, s => by
    obtain ⟨a, b, c, d⟩ := marks_shape tag len k (run H tag s len)
    cases hm : marks H tag (run H tag s len) len k with
    | nil => rw [hm] at a; simp at a
    | cons x xs =>
      rw [hm] at a b c d
      obtain rfl : x = run H tag s len := Option.some.inj b
      simp only [marks, hm]
      refine ⟨by simpa using a, rfl, ?_, ?_⟩
      · rw [List.getLast?_cons_cons, c, run_add, Nat.mul_succ, Nat.add_comm len]
      · simp only [chunksOk, decide_true, Bool.true_and]; exact d

/-- The honest proof is accepted. -/
theorem verify_honest (input domain : Bytes) {steps chunks limit : Nat} (h0 : steps ≠ 0) (hc : chunks ≠ 0)
    (hm : chunks ≤ maxChunks) (hd : steps % chunks = 0) (hl : steps ≤ limit) :
    verify H (prove H input domain steps chunks) domain limit = true := by
  obtain ⟨a, b, c, d⟩ := marks_shape H (domainTag H domain) (steps / chunks) chunks input
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)] at c
  simp only [verify, prove, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hl, h0, hc, hm, hd, trivial, a, b, c, trivial⟩, d⟩

/-! ## One chunk opened -/

structure Opening where
  chunk : Nat
  start : Bytes
  stop : Bytes
  siblings : List Bytes

def join (i : Nat) (h o : Bytes) : Bytes := if i % 2 = 0 then nodeBytes h o else nodeBytes o h

def climb : List Bytes → Nat → Bytes → Bytes
  | [], _, h => h
  | o :: os, i, h => climb os (i / 2) (H (join i h o))

def climbed : List Bytes → Nat → Bytes → List Bytes
  | [], _, _ => []
  | o :: os, i, h => join i h o :: climbed os (i / 2) (H (join i h o))

/-- `verify_checkpoint_opening`, against the root of a proof of `chunks` chunks of `len` steps. -/
def openingOk (root tag : Bytes) (len chunks : Nat) (o : Opening) : Bool :=
  decide (o.chunk < chunks ∧ o.siblings.length = depthOf chunks ∧ o.start.length = 32 ∧ (∀ s ∈ o.siblings, s.length = 32) ∧
    climb H o.siblings o.chunk (H (leafBytes tag len o.chunk o.start o.stop)) = root)

def Broken (Q : List Bytes) : Prop := ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ H x = H y

variable {H}

theorem Broken.mono {Q R : List Bytes} (h : Broken H Q) (s : ∀ x ∈ Q, x ∈ R) : Broken H R :=
  let ⟨x, hx, y, hy, r⟩ := h
  ⟨x, s x hx, y, s y hy, r⟩

theorem same_or_broken {Q : List Bytes} {x y : Bytes} (hx : x ∈ Q) (hy : y ∈ Q) (h : H x = H y) : x = y ∨ Broken H Q :=
  if e : x = y then .inl e else .inr ⟨x, hx, y, hy, e, h⟩

theorem nodeBytes_inj {a b c d : Bytes} (h : a.length = c.length) (e : nodeBytes a b = nodeBytes c d) : a = c ∧ b = d := by
  simp only [nodeBytes, List.append_assoc] at e
  exact List.append_inj (List.append_cancel_left e) h

theorem pairs_get : ∀ (l : List Bytes) (k : Nat) (x : Bytes), (pairs l)[k]? = some x →
    ∃ a b, l[2 * k]? = some a ∧ l[2 * k + 1]? = some b ∧ x = nodeBytes a b
  | [], _, _, h => by simp [pairs] at h
  | [_], _, _, h => by simp [pairs] at h
  | a :: b :: l, 0, x, h => by simp only [pairs, List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨a, b, rfl, rfl, h.symm⟩
  | a :: b :: l, k + 1, x, h => by simp only [pairs, List.getElem?_cons_succ] at h; exact pairs_get l k x h

theorem pairs_length : ∀ l : List Bytes, (pairs l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [pairs]
  | a :: b :: l => by simp only [pairs, List.length_cons, pairs_length l]; omega

theorem climb_sound (hH : ∀ b, (H b).length = 32) : ∀ (os l : List Bytes) (i : Nat) (h : Bytes), l.length = 2 ^ os.length →
    i < l.length → (∀ x ∈ l, x.length = 32) → h.length = 32 → (∀ x ∈ os, x.length = 32) →
    climb H os i h = rootOf H os.length l → l[i]? = some h ∨ Broken H (climbed H os i h ++ rootAsks H os.length l)
  | [], l, i, h, hl, hi, _, _, _, e => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
    obtain rfl : i = 0 := by simpa using hi
    simp only [climb, List.length_nil, rootOf, List.headD_cons] at e
    exact .inl (by simp [e])
  | o :: os, l, i, h, hl, hi, hs, hh, ho, e => by
    simp only [List.length_cons, Nat.pow_succ] at hl
    have hn : ((pairs l).map H).length = 2 ^ os.length := by rw [List.length_map, pairs_length, hl]; omega
    have lo : o.length = 32 := ho o List.mem_cons_self
    rcases climb_sound hH os ((pairs l).map H) (i / 2) (H (join i h o)) hn (by omega)
      (fun x hx => by obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; exact hH b) (hH _)
      (fun x hx => ho x (List.mem_cons_of_mem _ hx)) e with g | bad
    · rw [List.getElem?_map] at g
      cases hp : (pairs l)[i / 2]? with
      | none => rw [hp] at g; cases g
      | some x =>
        rw [hp] at g
        have g : H x = H (join i h o) := Option.some.inj g
        rcases same_or_broken (Q := climbed H (o :: os) i h ++ rootAsks H (o :: os).length l)
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? hp)))
          (List.mem_append_left _ List.mem_cons_self) g with g | bad
        · obtain ⟨a, b, ha, hb, rfl⟩ := pairs_get l _ x hp
          have la := hs a (List.mem_of_getElem? ha)
          unfold join at g
          split at g
          · obtain ⟨rfl, -⟩ := nodeBytes_inj (la.trans hh.symm) g
            rw [show 2 * (i / 2) = i by omega] at ha
            exact .inl ha
          · obtain ⟨-, rfl⟩ := nodeBytes_inj (la.trans lo.symm) g
            rw [show 2 * (i / 2) + 1 = i by omega] at hb
            exact .inl hb
        · exact .inr bad
    · refine .inr (bad.mono fun x hx => ?_)
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
      · exact List.mem_append_right _ (List.mem_append_right _ hx)

theorem leaves_length (tag : Bytes) (len : Nat) : ∀ (cs : List Bytes) (j : Nat), (leaves tag len j cs).length = cs.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: cs, j => by simp only [leaves, List.length_cons, leaves_length tag len (b :: cs)]; omega

theorem leaves_get (tag : Bytes) (len : Nat) : ∀ (cs : List Bytes) (j k : Nat) (x : Bytes), (leaves tag len j cs)[k]? = some x →
    ∃ a b, cs[k]? = some a ∧ cs[k + 1]? = some b ∧ x = leafBytes tag len (j + k) a b
  | [], _, _, _, h => by simp [leaves] at h
  | [_], _, _, _, h => by simp [leaves] at h
  | a :: b :: cs, j, 0, x, h => by simp only [leaves, List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨a, b, rfl, rfl, h.symm⟩
  | a :: b :: cs, j, k + 1, x, h => by
    simp only [leaves, List.getElem?_cons_succ] at h
    obtain ⟨c, d, hc, hd, e⟩ := leaves_get tag len (b :: cs) (j + 1) k x h
    exact ⟨c, d, hc, hd, by rw [e, Nat.add_right_comm, Nat.add_assoc]⟩

theorem le_pow_depthOf (k : Nat) : k ≤ 2 ^ depthOf k := by
  unfold depthOf
  split
  · simpa
  · have := @Nat.lt_log2_self (k - 1)
    omega

theorem layer_length (tag : Bytes) (len : Nat) (cs : List Bytes) : (layer H tag len cs).length = 2 ^ depthOf (cs.length - 1) := by
  have := le_pow_depthOf (cs.length - 1)
  simp only [layer, List.length_append, List.length_map, List.length_replicate, leaves_length]
  omega

/-- **An opened chunk is the proof's own**, or two of the strings the receiver and the prover hash collide. -/
theorem opening_sound (hH : ∀ b, (H b).length = 32) {tag : Bytes} {len chunks : Nat} {cs : List Bytes} {o : Opening}
    (hc : cs.length = chunks + 1) (h32 : ∀ c ∈ cs, c.length = 32)
    (h : openingOk H (treeRoot H tag len cs) tag len chunks o = true) :
    (cs[o.chunk]? = some o.start ∧ cs[o.chunk + 1]? = some o.stop) ∨
      Broken H (leafBytes tag len o.chunk o.start o.stop ::
        (climbed H o.siblings o.chunk (H (leafBytes tag len o.chunk o.start o.stop)) ++
          (leaves tag len 0 cs ++ rootAsks H (depthOf chunks) (layer H tag len cs)))) := by
  simp only [openingOk, decide_eq_true_eq] at h
  obtain ⟨hj, hs, hst, h32s, e⟩ := h
  have hk : cs.length - 1 = chunks := by omega
  simp only [treeRoot, hk] at e
  rw [← hs] at e
  have hl := layer_length (H := H) tag len cs
  rw [hk, ← hs] at hl
  have hle := le_pow_depthOf chunks
  rw [← hs] at hle
  rcases climb_sound hH o.siblings _ o.chunk _ hl (by omega)
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; exact hH b
      · rw [(List.mem_replicate.1 hx).2]; rfl) (hH _) h32s e with g | bad
  · unfold layer at g
    rw [List.getElem?_append_left (by rw [List.length_map, leaves_length]; omega), List.getElem?_map] at g
    cases hp : (leaves tag len 0 cs)[o.chunk]? with
    | none => rw [hp] at g; cases g
    | some x =>
      rw [hp] at g
      have g : H x = H (leafBytes tag len o.chunk o.start o.stop) := Option.some.inj g
      rcases same_or_broken (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? hp))))
        List.mem_cons_self g with g | bad
      · obtain ⟨a, b, ha, hb, rfl⟩ := leaves_get tag len cs 0 _ x hp
        rw [Nat.zero_add] at g
        simp only [leafBytes, List.append_assoc] at g
        obtain ⟨rfl, rfl⟩ := List.append_inj (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left
          (List.append_cancel_left g)))) ((h32 a (List.mem_of_getElem? ha)).trans hst.symm)
        exact .inl ⟨ha, hb⟩
      · exact .inr bad
  · refine .inr (bad.mono fun x hx => ?_)
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (by rw [← hs]; exact hx)))

/-! ## Rounds -/

/-- The first round that asks `x`; the number of rounds when none does. -/
def firstAsked (rounds : List (List Bytes)) (x : Bytes) : Nat := rounds.findIdx fun q => q.contains x

/-- The string step `i` hashes. -/
def asks (H : Bytes → Bytes) (tag s : Bytes) (i : Nat) : Bytes := run H tag s i ++ tag

/-- The answer to string `i` of `q` was used without having been asked for in an earlier round: in the next string, or,
for the last one, as the result. -/
def GuessOf (rounds : List (List Bytes)) (q : Nat → Bytes) (T i : Nat) : Prop :=
  (i + 1 < T ∧ firstAsked rounds (q (i + 1)) < rounds.length ∧ firstAsked rounds (q (i + 1)) ≤ firstAsked rounds (q i)) ∨
    (i + 1 = T ∧ rounds.length ≤ firstAsked rounds (q i))

/-- Of `T` strings, fewer rounds leave one whose answer was used too early. -/
theorem rounds_or_guess (rounds : List (List Bytes)) (q : Nat → Bytes) {T : Nat} (few : rounds.length < T) :
    ∃ i < T, GuessOf rounds q T i := by
  refine Classical.byContradiction fun none => ?_
  have no : ∀ i < T, ¬ GuessOf rounds q T i := fun i hi g => none ⟨i, hi, g⟩
  have asked : ∀ k i, i + 1 + k = T → firstAsked rounds (q i) + k < rounds.length := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have := no i (by omega)
      simp only [GuessOf, not_or, not_and, Nat.not_le] at this
      exact this.2 hi
    | succ k ih =>
      intro i hi
      have next := ih (i + 1) (by omega)
      have := no i (by omega)
      simp only [GuessOf, not_or, not_and, Nat.not_le] at this
      have := this.1 (by omega) (by omega)
      omega
  have := asked (T - 1) 0 (by omega)
  omega

/-- The answer of a step was used before it was asked for. -/
def Guess (H : Bytes → Bytes) (rounds : List (List Bytes)) (tag s : Bytes) (T i : Nat) : Prop :=
  GuessOf rounds (asks H tag s) T i

/-- **`T` steps take `T` rounds.** Whoever has the output after fewer rounds of questions, each of any number of strings,
used an answer before asking for it. -/
theorem sequential (rounds : List (List Bytes)) (tag s : Bytes) {T : Nat} (few : rounds.length < T) :
    ∃ i < T, Guess H rounds tag s T i := rounds_or_guess rounds _ few

/-- Every string of the list starts with the answer to the one before. -/
def Links (H : Bytes → Bytes) : Bytes → List Bytes → Prop
  | _, [] => True
  | p, x :: l => H p <+: x ∧ Links H x l

theorem links_append {p : Bytes} : ∀ {l m : List Bytes}, Links H p l → Links H ((p :: l).getLast (by simp)) m → Links H p (l ++ m)
  | [], _, _, h => h
  | x :: l, m, h, k => ⟨h.1, links_append (p := x) h.2 (by simpa [List.getLast_cons] using k)⟩

theorem links_run (tag s : Bytes) (k : Nat) : ∀ n, Links H (asks H tag s k) ((List.range' (k + 1) n).map (asks H tag s))
  | 0 => trivial
  | n + 1 => ⟨⟨tag, rfl⟩, links_run tag s (k + 1) n⟩

/-! ## Gates over it -/

variable (H)

def gateDomain : Bytes := str "DRG/GATE/TEMPORAL-VDF/v1"

/-- `GateCondition::TemporalEpoch { beacon_scope, epoch }` against a `TemporalVdfProof`. -/
def temporalGate (scope : Bytes) (epoch limit : Nat) (p : Proof) : Bool :=
  decide (0 < epoch ∧ epoch ≤ limit ∧ p.input = scope ∧ p.steps = epoch) && verify H p gateDomain limit

/-- What opens the gate of a scope and an epoch has the one output of `epoch` steps from the scope. -/
theorem temporal_gate_output {scope : Bytes} {epoch limit : Nat} {p : Proof} (h : temporalGate H scope epoch limit p = true) :
    p.output = run H (domainTag H gateDomain) scope epoch := by
  simp only [temporalGate, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, -, rfl, rfl⟩, v⟩ := h
  exact verify_output v

def clockDomain : Bytes := str "solana-squared.clock/v1"

/-- One batch of a ledger: the commitment it starts from and the slots it goes on. -/
structure Span where
  commitment : Bytes
  slots : Nat

/-- What the seed of a span hashes: the clock's last output and the state it starts from. -/
def seedBytes (last : Bytes) (c : Bytes) : Bytes := last ++ c

/-- `solana_squared::clock::Clock::advance`: the clock's output after one span; a span of no slots leaves it. -/
def advance (rate limit : Nat) (last : Bytes) (s : Span) (p : Proof) : Option Bytes :=
  if s.slots = 0 then some last
  else if p.input = H (seedBytes last s.commitment) ∧ p.chunks = s.slots ∧ p.steps = s.slots * rate ∧
      verify H p clockDomain limit = true then some p.output
  else none

/-- Where the clock stands after spans, by its definition. -/
def clockAt (rate : Nat) : Bytes → List Span → Bytes
  | last, [] => last
  | last, s :: l =>
    clockAt rate (if s.slots = 0 then last
      else run H (domainTag H clockDomain) (H (seedBytes last s.commitment)) (s.slots * rate)) l

def advanceAll (rate limit : Nat) : Bytes → List (Span × Proof) → Option Bytes
  | last, [] => some last
  | last, (s, p) :: l =>
    match advance H rate limit last s p with
    | none => none
    | some b => advanceAll rate limit b l

/-- **An accepted clock stands where its spans put it.** -/
theorem clock_output {rate limit : Nat} : ∀ (l : List (Span × Proof)) {a b : Bytes}, advanceAll H rate limit a l = some b →
    b = clockAt H rate a (l.map (·.1))
  | [], a, b, h => (Option.some.inj h).symm
  | (s, p) :: l, a, b, h => by
    simp only [advanceAll] at h
    split at h
    · cases h
    rename_i c e
    rw [clock_output l h]
    simp only [List.map_cons, clockAt]
    congr 1
    unfold advance at e
    split at e
    · rename_i z; rw [ite_eq_left z]; exact (Option.some.inj e).symm
    · rename_i z
      rw [ite_eq_right z]
      split at e
      · rename_i q
        rw [← Option.some.inj e, verify_output q.2.2.2, q.1, q.2.2.1]
      · cases e

/-- The strings the clock hashes, in order. -/
def clockAsks (rate : Nat) : Bytes → List Span → List Bytes
  | _, [] => []
  | last, s :: l =>
    if s.slots = 0 then clockAsks rate last l
    else
      let seed := H (seedBytes last s.commitment)
      let tag := domainTag H clockDomain
      seedBytes last s.commitment :: ((List.range' 0 (s.slots * rate)).map (asks H tag seed) ++
        clockAsks rate (run H tag seed (s.slots * rate)) l)

theorem clockAsks_length (rate : Nat) : ∀ (l : List Span) (last : Bytes),
    (l.map (·.slots)).sum * rate ≤ (clockAsks H rate last l).length
  | [], _ => by simp [clockAsks]
  | s :: l, last => by
    simp only [clockAsks, List.map_cons, List.sum_cons, Nat.add_mul]
    split
    · rename_i z; rw [z, Nat.zero_mul, Nat.zero_add]; exact clockAsks_length rate l _
    · have := clockAsks_length rate l (run H (domainTag H clockDomain) (H (seedBytes last s.commitment)) (s.slots * rate))
      simp only [List.length_cons, List.length_append, List.length_map, List.length_range']
      omega

/-- Each of them starts with the answer to the one before, across batches too. -/
theorem clock_links (rate : Nat) : ∀ (l : List Span) (p : Bytes), Links H p (clockAsks H rate (H p) l)
  | [], _ => trivial
  | s :: l, p => by
    simp only [clockAsks]
    split
    · exact clock_links rate l p
    · refine ⟨⟨s.commitment, rfl⟩, ?_⟩
      generalize seedBytes (H p) s.commitment = x
      cases hn : s.slots * rate with
      | zero => exact clock_links rate l x
      | succ n =>
        refine links_append (p := x) ⟨⟨domainTag H clockDomain, rfl⟩, links_run _ _ 0 n⟩ ?_
        have e : (x :: (List.range' 0 (n + 1)).map (asks H (domainTag H clockDomain) (H x))).getLast (by simp) =
            asks H (domainTag H clockDomain) (H x) n := by
          rw [List.getLast_cons (by simp), List.getLast_map, List.getLast_range']
          simp
        rw [e]
        exact clock_links rate l _

/-- **Slots take time, over any number of batches.** Whoever ran the clock through `l` in fewer rounds than its slots times
the rate used some answer before asking for it. The strings are linked (`clock_links`), so that is to use 32 bytes of the
hash before asking. -/
theorem clock_rounds (rate : Nat) (last : Bytes) (l : List Span) (rounds : List (List Bytes))
    (few : rounds.length < (l.map (·.slots)).sum * rate) :
    let q := clockAsks H rate last l
    ∃ i < q.length, GuessOf rounds (fun i => q.getD i []) q.length i :=
  rounds_or_guess rounds _ (Nat.lt_of_lt_of_le few (clockAsks_length H rate l last))

end

/-! ## The bytes of Rust

`pq_vdf::tests::beacon_is_leans` has these strings: six steps from `7…7` in three chunks, under the domain `lean`. -/

section Vectors
open Dsig.Emit.MlDsa (hexBytes)

private def rust : Proof := prove turbo (List.replicate 32 7) (str "lean") 6 3

#guard rust.tag == hexBytes "55b152bb3336739f13b6923c414a776a79dd90122e0be89b59619c087fe7399e"
#guard rust.output == hexBytes "51fb1d5e8b99a40cb9e15e7eea2410d0aafcdbc9eb3296537ba37dda345c1114"
#guard rust.root == hexBytes "78c4768d6fd4ff211eda8b98bc399f98362c09e00f40f2ca68e33fdaef0f70be"
#guard verify turbo rust (str "lean") 6

end Vectors

/-! ## Teeth -/

/-- A hash without security. -/
def toy (b : Bytes) : Bytes := [b.foldl (fun a x => 3 * a + x + 1) 0]

/-- A checkpoint out of place, a wrong count or another domain is refused. -/
#tooth tooth_checkpoint :
    let p := prove toy [7] [1] 6 3
    verify toy p [1] 6 = true ∧ verify toy p [2] 6 = false ∧ verify toy p [1] 5 = false ∧
      verify toy { p with checkpoints := p.checkpoints.set 1 [0] } [1] 6 = false ∧
      verify toy { p with output := [0] } [1] 6 = false := by kernel_decide

/-- One round is not enough for two steps: its second string has the first one's answer. -/
#tooth tooth_one_round : ∃ i < 2, Guess toy [[asks toy [1] [7] 0, asks toy [1] [7] 1]] [1] [7] 2 i :=
  sequential _ _ _ (by decide)

#assert_std_axioms verify_output beacon_unique verify_honest climb_sound opening_sound sequential temporal_gate_output
  clock_output clock_links clock_rounds tooth_checkpoint tooth_one_round

end Dsig.Crypto.PqSequentialBeacon
