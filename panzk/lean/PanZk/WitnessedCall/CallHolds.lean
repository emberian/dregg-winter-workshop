import Dsig.Prelude.CollisionIn
import PanZk.WitnessedCall.CallSound
import PanZk.WitnessedCall.KeccakAgree
import PanZk.WitnessedCall.Run

/-! # `PanZk.WitnessedCall.CallHolds` — a verified call book proof is a witnessed call

`call_holds`: from what a verifier checks of one witnessed call (the notary's statement parsed by
pqtlsn's `PqTlsn.Spec.Wire.parse`, the server's identity, the records' commitments equal to the
statement's, the call template's layout, the revealed values) and an accepted proof of the call
book whose settled root is the one the verifier recomputes (`callRootWords`), some witness
satisfies the relation `Holds realPrimitives`, or two of the inputs hashed by the execution and
the verifier collide (or one hashes to four zero words) (`CallBreak`).

The root pins what the proof's heap holds: the hash chains the book computes (the records' chain
digests, the layout's digest, the root itself) are folds of the one-block sponge, and two folds
with one value have the same inputs unless the sponge breaks among the inputs those folds hash
(`fold_pins`). The records' chain digest pins the records (`chainDigest_pins`), the layout digest
the layout (`layout_pins`), and the value commitments of the shown values pin those values
(`shown_pins`). -/

namespace PanZk.WitnessedCall.Call

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text
open PanZk.WitnessedCall.RecordBook
open PanZk.WitnessedCall.Resp (StreamIds entryC pathModel pathStop pathText)

set_option autoImplicit false

abbrev W := BitVec 64

/-! ## 1. Located hash breaks -/

/-- Four zero words: where the book's chains start. -/
def zero4 : List W := List.replicate 4 0#64

/-- **A located break of the book's one-block sponge** (`Keccak-p[1600, 12]`, domain byte `0x1F`,
eight words in, four out) among `qs`: two different inputs in `qs` with one output, or an input
in `qs` whose output is four zero words. -/
def SpongeBreakIn (qs : List (List W)) : Prop :=
  Dsig.CollisionIn Hr qs ∨ ∃ x ∈ qs, Hr x = zero4

/-- **A located collision of the value commitment's hash** among `qs`: two different messages in
`qs` with one 32-byte `TurboSHAKE256` output under the domain byte `0x2A`. -/
abbrev VcCollisionIn (qs : List (List UInt8)) : Prop :=
  Dsig.CollisionIn (fun x => Dsig.Emit.turboShake256List x 0x2A 32) qs

/-- Two different inputs among `qs` with one output break the sponge among `qs`. -/
theorem SpongeBreakIn.of_collision {qs : List (List W)} {x y : List W} (hx : x ∈ qs) (hy : y ∈ qs)
    (ne : x ≠ y) (eq : Hr x = Hr y) : SpongeBreakIn qs :=
  .inl ⟨x, hx, y, hy, ne, eq⟩

/-- An input among `qs` whose output is four zero words breaks the sponge among `qs`. -/
theorem SpongeBreakIn.of_zero {qs : List (List W)} {x : List W} (hx : x ∈ qs) (eq : Hr x = zero4) :
    SpongeBreakIn qs :=
  .inr ⟨x, hx, eq⟩

theorem SpongeBreakIn.mono {qs rs : List (List W)} (h : SpongeBreakIn qs)
    (s : ∀ x ∈ qs, x ∈ rs) : SpongeBreakIn rs :=
  h.imp (fun c => c.mono s) fun ⟨x, hx, he⟩ => ⟨x, s x hx, he⟩

theorem SpongeBreakIn.append_left {qs : List (List W)} (h : SpongeBreakIn qs) (rs : List (List W)) :
    SpongeBreakIn (qs ++ rs) :=
  h.mono fun _ hx => List.mem_append_left _ hx

theorem SpongeBreakIn.append_right (qs : List (List W)) {rs : List (List W)} (h : SpongeBreakIn rs) :
    SpongeBreakIn (qs ++ rs) :=
  h.mono fun _ hx => List.mem_append_right _ hx

theorem Hr_length (x : List W) : (Hr x).length = 4 := by
  simp [Hr, PanZk.Zkvm.SemVmLinks.spongeOutOf]

theorem hr_inj_in {qs : List (List W)} (hno : ¬ SpongeBreakIn qs) {x y : List W}
    (hx : x ∈ qs) (hy : y ∈ qs) (h : Hr x = Hr y) : x = y :=
  Classical.byContradiction fun hne => hno (.of_collision hx hy hne h)

theorem hr_nz_in {qs : List (List W)} (hno : ¬ SpongeBreakIn qs) {x : List W}
    (hx : x ∈ qs) : Hr x ≠ zero4 :=
  fun h => hno (.of_zero hx h)

/-- One sponge step pins its two four-word halves among `qs`. -/
theorem hr_pair_in {qs : List (List W)} (hno : ¬ SpongeBreakIn qs) {a b a' b' : List W}
    (hab : a ++ b ∈ qs) (hab' : a' ++ b' ∈ qs) (ha : a.length = 4) (ha' : a'.length = 4)
    (h : Hr (a ++ b) = Hr (a' ++ b')) : a = a' ∧ b = b' :=
  List.append_inj (hr_inj_in hno hab hab' h) (ha.trans ha'.symm)

/-! ## 2. Folds of the sponge pin their inputs -/

theorem foldl_append_one {α : Type} (step : List W → α → List W) (d : List W) (l : List α) (a : α) :
    (l ++ [a]).foldl step d = step (l.foldl step d) a := by
  simp [List.foldl_append]

theorem fold_length {α : Type} (g : List W → α → List W) :
    ∀ (l : List α) (d : List W), d.length = 4 → (l.foldl (fun d a => Hr (g d a)) d).length = 4
  | [], _, h => h
  | a :: l, d, _ => fold_length g l _ (Hr_length _)

/-- The eight-word blocks hashed while folding `g` with `Hr` from `d` over `l`. -/
def foldInputs {α : Type} (g : List W → α → List W) : List W → List α → List (List W)
  | _, [] => []
  | d, a :: rest => g d a :: foldInputs g (Hr (g d a)) rest

theorem foldInputs_append_one {α : Type} (g : List W → α → List W) :
    ∀ (d : List W) (l : List α) (a : α),
      foldInputs g d (l ++ [a]) = foldInputs g d l ++ [g (l.foldl (fun d x => Hr (g d x)) d) a]
  | _, [], _ => rfl
  | d, x :: l, a => by
    simp only [List.cons_append, foldInputs, List.foldl_cons]
    rw [foldInputs_append_one g (Hr (g d x)) l a]

/-- **Two folds of the sponge with one value fold the same inputs.** For a step `Hr (g d a)` whose
eight words `g d a` pin the digest before it and the input (`hg`, on inputs with `P`), two folds
from four zero words with one value have the same inputs, or `Hr` breaks among the blocks those
folds hash. -/
theorem fold_pins {α : Type} (g : List W → α → List W) (P : α → Prop)
    (hg : ∀ d d' a a', d.length = 4 → d'.length = 4 → P a → P a' → g d a = g d' a' → d = d' ∧ a = a') :
    ∀ (L L' : List α), (∀ a ∈ L, P a) → (∀ a ∈ L', P a) →
      L.reverse.foldl (fun d a => Hr (g d a)) zero4 = L'.reverse.foldl (fun d a => Hr (g d a)) zero4 →
      L = L' ∨ SpongeBreakIn (foldInputs g zero4 L.reverse ++ foldInputs g zero4 L'.reverse)
  | [], [], _, _, _ => .inl rfl
  | [], a' :: L', _, _, h => by
    rw [List.reverse_cons, foldl_append_one] at h
    exact .inr (.inr ⟨_, List.mem_append_right _ (by rw [List.reverse_cons, foldInputs_append_one]; simp), h.symm⟩)
  | a :: L, [], _, _, h => by
    rw [List.reverse_cons, foldl_append_one] at h
    exact .inr (.inr ⟨_, List.mem_append_left _ (by rw [List.reverse_cons, foldInputs_append_one]; simp), h⟩)
  | a :: L, a' :: L', hP, hP', h => by
    rw [List.reverse_cons, List.reverse_cons, foldl_append_one, foldl_append_one] at h
    have hd := fold_length g L.reverse zero4 rfl
    have hd' := fold_length g L'.reverse zero4 rfl
    have hpa := hP a List.mem_cons_self
    have hpa' := hP' a' List.mem_cons_self
    by_cases hge : g (L.reverse.foldl (fun d x => Hr (g d x)) zero4) a =
        g (L'.reverse.foldl (fun d x => Hr (g d x)) zero4) a'
    · obtain ⟨he, ha⟩ := hg _ _ _ _ hd hd' hpa hpa' hge
      rcases fold_pins g P hg L L' (fun x hx => hP x (List.mem_cons_of_mem _ hx))
        (fun x hx => hP' x (List.mem_cons_of_mem _ hx)) he with rfl | hc
      · exact .inl (by rw [ha])
      · exact .inr (hc.mono fun z hz => by
          rw [List.reverse_cons, List.reverse_cons, foldInputs_append_one, foldInputs_append_one]
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_left _ (List.mem_append_left _ hz)
          · exact List.mem_append_right _ (List.mem_append_left _ hz))
    · exact .inr (.inl ⟨_, List.mem_append_left _ (by rw [List.reverse_cons, foldInputs_append_one]; simp),
        _, List.mem_append_right _ (by rw [List.reverse_cons, foldInputs_append_one]; simp), hge, h⟩)

/-- `fold_pins` on folds in order. -/
theorem fold_pins' {α : Type} (g : List W → α → List W) (P : α → Prop)
    (hg : ∀ d d' a a', d.length = 4 → d'.length = 4 → P a → P a' → g d a = g d' a' → d = d' ∧ a = a')
    (L L' : List α) (hP : ∀ a ∈ L, P a) (hP' : ∀ a ∈ L', P a)
    (h : L.foldl (fun d a => Hr (g d a)) zero4 = L'.foldl (fun d a => Hr (g d a)) zero4) :
    L = L' ∨ SpongeBreakIn (foldInputs g zero4 L ++ foldInputs g zero4 L') := by
  have hrev := fold_pins g P hg L.reverse L'.reverse (fun a ha => hP a (List.mem_reverse.mp ha))
    (fun a ha => hP' a (List.mem_reverse.mp ha)) (by rw [List.reverse_reverse, List.reverse_reverse]; exact h)
  rw [List.reverse_reverse, List.reverse_reverse] at hrev
  exact hrev.imp List.reverse_inj.mp id

/-! ## 3. Bytes and words -/

theorem leNat_take8_lt (b : Bytes) (hb : ByteRange b) : leNat (b.take 8) < 2 ^ 64 := by
  have h := leNat_lt_of_len (b.take 8) (fun x hx => hb x (List.mem_of_mem_take hx)) 8 (List.length_take_le 8 b)
  exact Nat.lt_of_lt_of_eq h (by decide)

/-- **Words pin bytes.** Two byte strings of `8 n` bytes with the same `n` little-endian words are
equal. -/
theorem leWords_inj : ∀ (n : Nat) (a b : Bytes), a.length = 8 * n → b.length = 8 * n → ByteRange a →
    ByteRange b → leWords n a = leWords n b → a = b
  | 0, a, b, ha, hb, _, _, _ => by
    rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]
  | n + 1, a, b, ha, hb, hra, hrb, h => by
    simp only [leWords, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : leNat (a.take 8) = leNat (b.take 8) := by
      have := congrArg BitVec.toNat h1
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (leNat_take8_lt a hra),
        Nat.mod_eq_of_lt (leNat_take8_lt b hrb)] at this
    have hta : (a.take 8).length = 8 := by simp; omega
    have htb : (b.take 8).length = 8 := by simp; omega
    have et : a.take 8 = b.take 8 := by
      have ea := Text.leBytes_leNat (a.take 8) (fun x hx => hra x (List.mem_of_mem_take hx))
      have eb := Text.leBytes_leNat (b.take 8) (fun x hx => hrb x (List.mem_of_mem_take hx))
      rw [hta] at ea
      rw [htb] at eb
      rw [← ea, ← eb, e1]
    have ed := leWords_inj n (a.drop 8) (b.drop 8) (by simp; omega) (by simp; omega)
      (fun x hx => hra x (List.mem_of_mem_drop hx)) (fun x hx => hrb x (List.mem_of_mem_drop hx)) h2
    rw [← List.take_append_drop 8 a, ← List.take_append_drop 8 b, et, ed]

/-! ## 4. The records' chain digest pins the records -/

/-- What the verifier checks of each record (`witnessed_call::split_record`): longer than a header,
a type byte and a tag, a ciphertext shorter than `2^16 - 16`, bytes. -/
def RecOk (r : Bytes) : Prop := 21 < r.length ∧ ctLenOf r < 2 ^ 16 - 16 ∧ ByteRange r

theorem recordsAt_ok (mem : Heap) : ∀ (p : BitVec 64) (recs : List Bytes), RecordsAt mem p recs → ∀ r ∈ recs, RecOk r
  | _, [], _, r, hr => by simp at hr
  | p, r0 :: rest, ⟨h0, hrest⟩, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
    · exact recordsAt_ok mem _ rest hrest r hr

theorem chainChunks_succ (H : Hash8) (d : List W) (pad : Bytes) (k : Nat) :
    chainChunks H d pad (k + 1) =
      H (H (chainChunks H d pad k ++ (chunkWords (slice pad (64 * k) 64)).take 4) ++
        (chunkWords (slice pad (64 * k) 64)).drop 4) := by
  simp only [chainChunks, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem chainChunks_length (d : List W) (hd : d.length = 4) (pad : Bytes) :
    ∀ k, (chainChunks Hr d pad k).length = 4
  | 0 => hd
  | k + 1 => by rw [chainChunks_succ]; exact Hr_length _

theorem chunkWords_length (b : Bytes) : (chunkWords b).length = 8 := leWords_length 8 b

/-- The eight-word blocks `chainChunks Hr d pad k` hashes. -/
def chunkInputs (d : List W) (pad : Bytes) : Nat → List (List W)
  | 0 => []
  | k + 1 =>
    let prev := chainChunks Hr d pad k
    let ws := chunkWords (slice pad (64 * k) 64)
    (Hr (prev ++ ws.take 4) ++ ws.drop 4) :: (prev ++ ws.take 4) :: chunkInputs d pad k

/-- The chunk chain pins its start and every chunk's words, or `Hr` collides among the chunk
blocks hashed. -/
theorem chainChunks_pins (pad pad' : Bytes) :
    ∀ (k : Nat) (d d' : List W), d.length = 4 → d'.length = 4 →
      chainChunks Hr d pad k = chainChunks Hr d' pad' k →
      (d = d' ∧ ∀ j < k, chunkWords (slice pad (64 * j) 64) = chunkWords (slice pad' (64 * j) 64)) ∨
        SpongeBreakIn (chunkInputs d pad k ++ chunkInputs d' pad' k)
  | 0, d, d', _, _, h => .inl ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, d, d', hd, hd', h => by
    by_cases hno : SpongeBreakIn (chunkInputs d pad (k + 1) ++ chunkInputs d' pad' (k + 1))
    · exact .inr hno
    rw [chainChunks_succ, chainChunks_succ] at h
    have hmemL1 : Hr (chainChunks Hr d pad k ++ (chunkWords (slice pad (64 * k) 64)).take 4) ++
        (chunkWords (slice pad (64 * k) 64)).drop 4 ∈
        chunkInputs d pad (k + 1) ++ chunkInputs d' pad' (k + 1) :=
      List.mem_append_left _ List.mem_cons_self
    have hmemR1 : Hr (chainChunks Hr d' pad' k ++ (chunkWords (slice pad' (64 * k) 64)).take 4) ++
        (chunkWords (slice pad' (64 * k) 64)).drop 4 ∈
        chunkInputs d pad (k + 1) ++ chunkInputs d' pad' (k + 1) :=
      List.mem_append_right _ List.mem_cons_self
    have hmemL2 : chainChunks Hr d pad k ++ (chunkWords (slice pad (64 * k) 64)).take 4 ∈
        chunkInputs d pad (k + 1) ++ chunkInputs d' pad' (k + 1) :=
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmemR2 : chainChunks Hr d' pad' k ++ (chunkWords (slice pad' (64 * k) 64)).take 4 ∈
        chunkInputs d pad (k + 1) ++ chunkInputs d' pad' (k + 1) :=
      List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨h1, h2⟩ := hr_pair_in hno hmemL1 hmemR1 (Hr_length _) (Hr_length _) h
    obtain ⟨h3, h4⟩ := hr_pair_in hno hmemL2 hmemR2 (chainChunks_length d hd pad k)
      (chainChunks_length d' hd' pad' k) h1
    rcases chainChunks_pins pad pad' k d d' hd hd' h3 with ⟨hdd, hj⟩ | hc
    · refine .inl ⟨hdd, fun j hjk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · exact hj j hlt
      · rw [← List.take_append_drop 4 (chunkWords (slice pad (64 * j) 64)), h4, h2, List.take_append_drop]
    · exact absurd (hc.mono fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) hno

/-- Lists of `64 k` bytes with the same 64-byte slices are equal. -/
theorem eq_of_slices : ∀ (k : Nat) (a b : Bytes), a.length = 64 * k → b.length = 64 * k →
    (∀ j < k, slice a (64 * j) 64 = slice b (64 * j) 64) → a = b
  | 0, a, b, ha, hb, _ => by
    rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]
  | k + 1, a, b, ha, hb, h => by
    have h0 := h 0 (by omega)
    simp only [slice, Nat.mul_zero, List.drop_zero] at h0
    have hr := eq_of_slices k (a.drop 64) (b.drop 64) (by simp; omega) (by simp; omega) (fun j hj => by
      have := h (j + 1) (by omega)
      simp only [slice, List.drop_drop] at this ⊢
      rwa [show 64 + 64 * j = 64 * (j + 1) by omega])
    rw [← List.take_append_drop 64 a, ← List.take_append_drop 64 b, h0, hr]

theorem byteRange_ctPadded (r : Bytes) (hr : ByteRange r) : ByteRange (ctPadded r) := by
  intro x hx
  simp only [ctPadded, List.mem_append, List.mem_replicate] at hx
  rcases hx with hx | ⟨_, rfl⟩
  · exact hr x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · decide

theorem ctPadded_length (r : Bytes) (hr : RecOk r) :
    (ctPadded r).length = 64 * (ctCells (ctLenOf r) / 4) := by
  obtain ⟨hl, _, _⟩ := hr
  simp only [ctPadded, ctCells, ctLenOf, slice, List.length_append, List.length_take, List.length_drop,
    List.length_replicate]
  omega

theorem slice_ctPadded (r : Bytes) (hr : RecOk r) : (ctPadded r).take (ctLenOf r) = slice r 5 (ctLenOf r) := by
  obtain ⟨hl, _, _⟩ := hr
  have hs : (slice r 5 (ctLenOf r)).length = ctLenOf r := by simp [slice, ctLenOf]; omega
  simp only [ctPadded]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- A record is its header, its ciphertext and its tag. -/
theorem rec_split (r : Bytes) (hr : RecOk r) :
    r = r.take 5 ++ slice r 5 (ctLenOf r) ++ r.drop (r.length - 16) := by
  obtain ⟨hl, _, _⟩ := hr
  simp only [slice, ctLenOf]
  have e : r.drop (r.length - 16) = (r.drop 5).drop (r.length - 21) := by
    simp only [List.drop_drop]; congr 1; omega
  rw [e, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- The eight words one record adds to the chain digest after `d`. -/
def recIn (d : List W) (r : Bytes) : List W :=
  chainChunks Hr d (ctPadded r) (ctCells (ctLenOf r) / 4) ++ [hdrWord r, BitVec.ofNat 64 (ctLenOf r)] ++
    leWords 2 (r.drop (r.length - 16))

theorem recChain_eq (d : List W) (r : Bytes) : recChain Hr d r = Hr (recIn d r) := rfl

theorem recIn_length (d : List W) (hd : d.length = 4) (r : Bytes) : (recIn d r).length = 8 := by
  simp [recIn, chainChunks_length d hd, leWords_length]

/-- All eight-word blocks hashed by one record step `recChain Hr d r`. -/
def recInputs (d : List W) (r : Bytes) : List (List W) :=
  recIn d r :: chunkInputs d (ctPadded r) (ctCells (ctLenOf r) / 4)

/-- **One record step pins the digest before it and the record**, or `Hr` collides among the chunk
blocks of the two records. -/
theorem recIn_pins (d d' : List W) (r r' : Bytes) (hd : d.length = 4)
    (hd' : d'.length = 4) (hr : RecOk r) (hr' : RecOk r') (h : recIn d r = recIn d' r') :
    (d = d' ∧ r = r') ∨
      SpongeBreakIn (chunkInputs d (ctPadded r) (ctCells (ctLenOf r) / 4) ++
        chunkInputs d' (ctPadded r') (ctCells (ctLenOf r') / 4)) := by
  unfold recIn at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hc, hrest⟩ := List.append_inj h
    ((chainChunks_length d hd _ _).trans (chainChunks_length d' hd' _ _).symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
  obtain ⟨hh, hn, ht⟩ := hrest
  obtain ⟨hl, hc16, hb⟩ := hr
  obtain ⟨hl', hc16', hb'⟩ := hr'
  -- the ciphertext length
  have hn' : ctLenOf r = ctLenOf r' := by
    have := congrArg BitVec.toNat hn
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hlen : r.length = r'.length := by simp only [ctLenOf] at hn'; omega
  rw [hn'] at hc
  rcases chainChunks_pins _ _ _ d d' hd hd' hc with ⟨hdd, hchunks⟩ | hcol
  · refine .inl ⟨hdd, ?_⟩
    -- the padded ciphertext, then the ciphertext
    have hpad : ctPadded r = ctPadded r' := by
      apply eq_of_slices (ctCells (ctLenOf r') / 4) _ _
        (by rw [ctPadded_length r ⟨hl, hc16, hb⟩, hn']) (ctPadded_length r' ⟨hl', hc16', hb'⟩)
      intro j hj
      have hpl := ctPadded_length r ⟨hl, hc16, hb⟩
      have hpl' := ctPadded_length r' ⟨hl', hc16', hb'⟩
      rw [hn'] at hpl
      exact leWords_inj 8 _ _ (by simp only [slice, List.length_take, List.length_drop, hpl]; omega)
        (by simp only [slice, List.length_take, List.length_drop, hpl']; omega)
        (fun x hx => byteRange_ctPadded r hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        (fun x hx => byteRange_ctPadded r' hb' x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        (hchunks j hj)
    have hct : slice r 5 (ctLenOf r) = slice r' 5 (ctLenOf r') := by
      rw [← slice_ctPadded r ⟨hl, hc16, hb⟩, ← slice_ctPadded r' ⟨hl', hc16', hb'⟩, hpad, hn']
    -- the header
    have hhd : r.take 5 = r'.take 5 := by
      have e := congrArg BitVec.toNat hh
      simp only [hdrWord] at e
      have hl5 : (r.take 5).length = 5 := by simp; omega
      have hl5' : (r'.take 5).length = 5 := by simp; omega
      have hb5 : ByteRange (r.take 5) := fun x hx => hb x (List.mem_of_mem_take hx)
      have hb5' : ByteRange (r'.take 5) := fun x hx => hb' x (List.mem_of_mem_take hx)
      have lt := leNat_lt_of_len _ hb5 5 (by omega)
      have lt' := leNat_lt_of_len _ hb5' 5 (by omega)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      have ea := Text.leBytes_leNat _ hb5
      have eb := Text.leBytes_leNat _ hb5'
      rw [hl5] at ea
      rw [hl5'] at eb
      rw [← ea, ← eb, e]
    -- the tag
    have htg : r.drop (r.length - 16) = r'.drop (r'.length - 16) :=
      leWords_inj 2 _ _ (by simp; omega) (by simp; omega) (fun x hx => hb x (List.mem_of_mem_drop hx))
        (fun x hx => hb' x (List.mem_of_mem_drop hx)) ht
    rw [rec_split r ⟨hl, hc16, hb⟩, rec_split r' ⟨hl', hc16', hb'⟩, hhd, hct, htg]
  · exact .inr (by rw [hn']; exact hcol)

/-- All eight-word blocks hashed while computing `chainDigest Hr d recs`. -/
def chainDigestInputs : List W → List Bytes → List (List W)
  | _, [] => []
  | d, r :: rest => recInputs d r ++ chainDigestInputs (recChain Hr d r) rest

theorem chainDigestInputs_append_one :
    ∀ (d : List W) (recs : List Bytes) (r : Bytes),
      chainDigestInputs d (recs ++ [r]) =
        chainDigestInputs d recs ++ recInputs (RecordBook.chainDigest Hr d recs) r
  | _, [], _ => by simp [chainDigestInputs, RecordBook.chainDigest]
  | d, x :: recs, r => by
    simp only [List.cons_append, chainDigestInputs, RecordBook.chainDigest, List.foldl_cons, List.append_assoc]
    rw [chainDigestInputs_append_one (recChain Hr d x) recs r]
    rfl

private theorem chainDigest_pins_rev :
    ∀ (L L' : List Bytes), (∀ r ∈ L, RecOk r) → (∀ r ∈ L', RecOk r) →
      RecordBook.chainDigest Hr zero4 L.reverse = RecordBook.chainDigest Hr zero4 L'.reverse →
      L = L' ∨ SpongeBreakIn (chainDigestInputs zero4 L.reverse ++ chainDigestInputs zero4 L'.reverse)
  | [], [], _, _, _ => .inl rfl
  | [], r' :: L', _, _, h => by
    simp only [RecordBook.chainDigest, List.reverse_nil, List.foldl_nil, List.reverse_cons,
      foldl_append_one, recChain_eq] at h
    exact .inr (.inr ⟨_, List.mem_append_right _ (by
      rw [List.reverse_cons, chainDigestInputs_append_one]; exact List.mem_append_right _ List.mem_cons_self), h.symm⟩)
  | r :: L, [], _, _, h => by
    simp only [RecordBook.chainDigest, List.reverse_nil, List.foldl_nil, List.reverse_cons,
      foldl_append_one, recChain_eq] at h
    exact .inr (.inr ⟨_, List.mem_append_left _ (by
      rw [List.reverse_cons, chainDigestInputs_append_one]; exact List.mem_append_right _ List.mem_cons_self), h⟩)
  | r :: L, r' :: L', hL, hL', h => by
    by_cases hno : SpongeBreakIn (chainDigestInputs zero4 (r :: L).reverse ++
        chainDigestInputs zero4 (r' :: L').reverse)
    · exact .inr hno
    simp only [RecordBook.chainDigest, List.reverse_cons, foldl_append_one, recChain_eq] at h
    have hd : (RecordBook.chainDigest Hr zero4 L.reverse).length = 4 := fold_length recIn L.reverse zero4 rfl
    have hd' : (RecordBook.chainDigest Hr zero4 L'.reverse).length = 4 := fold_length recIn L'.reverse zero4 rfl
    have hmemL : recIn (RecordBook.chainDigest Hr zero4 L.reverse) r ∈
        chainDigestInputs zero4 (r :: L).reverse ++ chainDigestInputs zero4 (r' :: L').reverse :=
      List.mem_append_left _ (by rw [List.reverse_cons, chainDigestInputs_append_one]; exact List.mem_append_right _ List.mem_cons_self)
    have hmemR : recIn (RecordBook.chainDigest Hr zero4 L'.reverse) r' ∈
        chainDigestInputs zero4 (r :: L).reverse ++ chainDigestInputs zero4 (r' :: L').reverse :=
      List.mem_append_right _ (by rw [List.reverse_cons, chainDigestInputs_append_one]; exact List.mem_append_right _ List.mem_cons_self)
    have hrin : recIn (RecordBook.chainDigest Hr zero4 L.reverse) r = recIn (RecordBook.chainDigest Hr zero4 L'.reverse) r' :=
      hr_inj_in hno hmemL hmemR h
    rcases recIn_pins _ _ r r' hd hd' (hL r List.mem_cons_self) (hL' r' List.mem_cons_self) hrin with
      ⟨he, hr⟩ | hc
    · rcases chainDigest_pins_rev L L' (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        (fun x hx => hL' x (List.mem_cons_of_mem _ hx)) he with rfl | hcol
      · exact .inl (by rw [hr])
      · exact absurd (hcol.mono fun z hz => by
          rw [List.reverse_cons, List.reverse_cons, chainDigestInputs_append_one, chainDigestInputs_append_one]
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_left _ (List.mem_append_left _ hz)
          · exact List.mem_append_right _ (List.mem_append_left _ hz)) hno
    · exact absurd (hc.mono fun z hz => by
        rw [List.reverse_cons, List.reverse_cons, chainDigestInputs_append_one, chainDigestInputs_append_one]
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hz))) hno

/-- **The records' chain digest pins the records**, or `Hr` breaks among the blocks hashed for the
two record lists. -/
theorem chainDigest_pins (recs recs' : List Bytes) (h : ∀ r ∈ recs, RecOk r)
    (h' : ∀ r ∈ recs', RecOk r) (he : chainDigest Hr zero4 recs = chainDigest Hr zero4 recs') :
    recs = recs' ∨ SpongeBreakIn (chainDigestInputs zero4 recs ++ chainDigestInputs zero4 recs') := by
  have hrev := chainDigest_pins_rev recs.reverse recs'.reverse
    (fun r hr => h r (List.mem_reverse.mp hr)) (fun r hr => h' r (List.mem_reverse.mp hr))
    (by rw [List.reverse_reverse, List.reverse_reverse]; exact he)
  rw [List.reverse_reverse, List.reverse_reverse] at hrev
  exact hrev.imp List.reverse_inj.mp id

/-! ## 5. The layout's digest pins the layout -/

/-- The eight-word blocks hashed by `Text.chainDigest d bs`. -/
def layoutInputs (d : List W) (bs : List (List W)) : List (List W) :=
  foldInputs (fun d b => d ++ b) d bs

theorem textChain_eq : ∀ (h : List W) (bs : List (List W)),
    Text.chainDigest h bs = bs.foldl (fun d b => Hr (d ++ b)) h
  | _, [] => rfl
  | h, b :: bs => textChain_eq _ bs

theorem layoutBlocks_lengths (views : Nat → HoleView) (ps : List RPiece) :
    ∀ b ∈ layoutBlocks views ps, b.length = 4 := by
  have hc : ∀ i, (commitOf views i).length = 4 := by
    intro i; unfold commitOf; split <;> simp [leWords4]
  intro b hb
  simp only [layoutBlocks, List.mem_cons, List.mem_append] at hb
  rcases hb with rfl | hb | hb
  · rfl
  · simp only [litBlocks, List.mem_map] at hb
    obtain ⟨c, _, rfl⟩ := hb
    rfl
  · simp only [List.mem_flatMap] at hb
    obtain ⟨pr, hpr, hb⟩ := hb
    simp only [runPairs, List.mem_filterMap] at hpr
    obtain ⟨⟨o, p⟩, _, hq⟩ := hpr
    simp only [pairBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    cases p with
    | body i l =>
      simp only [Option.some.injEq] at hq; subst hq
      rcases hb with rfl | rfl
      · rfl
      · exact hc i
    | cred i l =>
      simp only [Option.some.injEq] at hq; subst hq
      rcases hb with rfl | rfl <;> rfl
    | lit x => simp at hq

theorem layout_pins (bs bs' : List (List W)) (hb : ∀ b ∈ bs, b.length = 4)
    (hb' : ∀ b ∈ bs', b.length = 4) (h : Text.chainDigest zero4 bs = Text.chainDigest zero4 bs') :
    bs = bs' ∨ SpongeBreakIn (layoutInputs zero4 bs ++ layoutInputs zero4 bs') := by
  rw [textChain_eq, textChain_eq] at h
  exact fold_pins' (fun d b => d ++ b) (fun b => b.length = 4)
    (fun d d' b b' hd hd' _ _ e => List.append_inj e (hd.trans hd'.symm)) bs bs' hb hb' h

/-! ## 6. The root a verifier recomputes -/

/-- Thirty-two zero bytes: the salt of the shown values' commitments. -/
def zeroSalt : Bytes := List.replicate 32 0

/-- A direction's root: the sponge hash of the four words of its secret's commitment (from the
statement) and the chain digest of its records. -/
def dirRootWords (commit : Bytes) (recs : List Bytes) : List W := Hr (leWords4 commit ++ chainDigest Hr zero4 recs)

/-- **What a call's response is**, as a verifier holds it: the form its body is read in and what
of it is revealed, in the call book's terms (the shape region `call_body` runs). -/
inductive RespShape where
  /-- A model API's streamed messages response (an event stream): the `model` of the first event
  that has `message.model` and the `stop_reason` of the first that has `delta.stop_reason` shown as
  `vm` and `vs`, the concatenated `delta.text` committed to `c` (`shape_model`). -/
  | modelApi (vm vs : JVal) (c : Bytes)
  /-- A response whose body is one JSON document, as a tool answers, with the reveals the template
  declares: each `.shown path v` or `.committed path c` (`shape_json`, `shape_json_cl`). -/
  | json (revs : List Reveal)

/-- The form the shape reads the body in. -/
def RespShape.form : RespShape → ResponseForm
  | .modelApi .. => .eventStream
  | .json _ => .json

/-- The reveals the shape checks, in the relation's terms. -/
def RespShape.reveals : RespShape → List Reveal
  | .modelApi vm vs c => [.shownFirst [] pathModel vm, .shownFirst [] pathStop vs, .committedText [] pathText c]
  | .json revs => revs

/-- What the verifier checks of a reveal of a JSON document: a shown or committed value at a path
whose keys are bytes and whose indices fit a word; a shown value with RFC 8259 numbers and a byte
serialization, a commitment of 32 bytes. -/
def JsonRevealOk : Reveal → Prop
  | .shown p v => Resp.PathOk p ∧ v.NumsOk ∧ ByteRange (ser v)
  | .committed p c => Resp.PathOk p ∧ c.length = 32 ∧ ByteRange c
  | _ => False

/-- Executable check for `JsonRevealOk`. -/
def checkJsonRevealOk : Reveal → Bool
  | .shown p v => Resp.checkPathOk p && checkJValNumsOk v && (ser v).all (fun b => decide (b < 256))
  | .committed p c => Resp.checkPathOk p && decide (c.length = 32) && c.all (fun b => decide (b < 256))
  | _ => false

theorem checkJsonRevealOk_ok {r : Reveal} (h : checkJsonRevealOk r = true) : JsonRevealOk r := by
  cases r with
  | shown p v =>
    simp only [checkJsonRevealOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨Resp.checkPathOk_ok h.1.1, checkJValNumsOk_ok v h.1.2, fun b hb => h.2 b hb⟩
  | committed p c =>
    simp only [checkJsonRevealOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨Resp.checkPathOk_ok h.1.1, h.1.2, fun b hb => h.2 b hb⟩
  | shownFirst _ _ _ | committedText _ _ _ => simp [checkJsonRevealOk] at h

/-- What the verifier checks of the shape's revealed values: RFC 8259 numbers, byte
serializations, a 32-byte commitment. -/
def RespShape.Ok : RespShape → Prop
  | .modelApi vm vs c => vm.NumsOk ∧ vs.NumsOk ∧ ByteRange (ser vm) ∧ ByteRange (ser vs) ∧ c.length = 32 ∧
      ByteRange c
  | .json revs => ∀ r ∈ revs, JsonRevealOk r

/-- Executable check for `RespShape.Ok`. -/
def checkRespShapeOk : RespShape → Bool
  | .modelApi vm vs c =>
    checkJValNumsOk vm && checkJValNumsOk vs &&
    (ser vm).all (fun b => decide (b < 256)) && (ser vs).all (fun b => decide (b < 256)) &&
    decide (c.length = 32) && c.all (fun b => decide (b < 256))
  | .json revs => revs.all checkJsonRevealOk

theorem checkRespShapeOk_ok {s : RespShape} (h : checkRespShapeOk s = true) : s.Ok := by
  cases s with
  | modelApi vm vs c =>
    simp only [checkRespShapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨checkJValNumsOk_ok vm h.1.1.1.1.1, checkJValNumsOk_ok vs h.1.1.1.1.2,
      fun b hb => h.1.1.1.2 b hb, fun b hb => h.1.1.2 b hb, h.1.2, fun b hb => h.2 b hb⟩
  | json revs =>
    simp only [checkRespShapeOk, List.all_eq_true] at h
    exact fun r hr => checkJsonRevealOk_ok (h r hr)

/-- A reveal's part of a JSON document's chain, as the verifier recomputes it: the path's digest
and the value's commitment (a shown value's under the zero salt). -/
def jsonRevDigest : Reveal → List W
  | .shown p v => Hr (Resp.pathDigest Hr zeroSalt p ++ leWords4 (valueCommitBytes zeroSalt (ser v)))
  | .committed p c => Hr (Resp.pathDigest Hr zeroSalt p ++ leWords4 c)
  | _ => zero4

/-- The chain of a JSON document's reveals (`Resp.revChain` of what the book reveals). -/
def jsonRevChain : List Reveal → List W
  | [] => zero4
  | r :: rest => Hr (jsonRevDigest r ++ jsonRevChain rest)

/-- **The shape's part of the settled root**: for a model API the hash of the shown values'
commitments under the zero salt and the answer's commitment, `H(H(vModel ‖ vStop) ‖ c)`; for a
JSON document `H(0⁴ ‖ H([1, 0, 0, 0] ‖ R))`, `R` the chain of its reveals (`jsonRootOf`; with
nothing revealed `jsonShapeWords`, `H(0⁴ ‖ H([1, 0, 0, 0] ‖ 0⁴))`). -/
def RespShape.root : RespShape → List W
  | .modelApi vm vs c =>
    Hr (Hr (leWords4 (valueCommitBytes zeroSalt (ser vm)) ++ leWords4 (valueCommitBytes zeroSalt (ser vs))) ++
      leWords4 c)
  | .json revs => jsonRootOf (jsonRevChain revs)

/-- **The settled root of a witnessed call**, as a verifier recomputes it from the statement's
`sats_commit` and `cats_commit`, the response and request records, the layout blocks of the call
template (`layoutBlocks`) and the response's shape with its revealed values
(`witnessed_call::call_settled_root`). -/
def callRootWords (sats cats : Bytes) (respRecs reqRecs : List Bytes) (blocks : List (List W))
    (shape : RespShape) : List W :=
  Hr (Hr (Hr (dirRootWords sats respRecs ++ dirRootWords cats reqRecs) ++ Text.chainDigest zero4 blocks) ++
    shape.root)

/-- **A model API's root is the one it was before shapes**: for every statement commitments,
records, layout and revealed values, the root of a `modelApi` shape is
`H(H(H(respRoot ‖ reqRoot) ‖ layoutDigest) ‖ H(H(vModel ‖ vStop) ‖ c))`, the formula
`witnessed_call::call_settled_root` computed for every model-API call. -/
theorem callRootWords_modelApi (sats cats : Bytes) (respRecs reqRecs : List Bytes) (blocks : List (List W))
    (vm vs : JVal) (c : Bytes) :
    callRootWords sats cats respRecs reqRecs blocks (.modelApi vm vs c) =
      Hr (Hr (Hr (dirRootWords sats respRecs ++ dirRootWords cats reqRecs) ++ Text.chainDigest zero4 blocks) ++
        Hr (Hr (leWords4 (valueCommitBytes zeroSalt (ser vm)) ++ leWords4 (valueCommitBytes zeroSalt (ser vs))) ++
          leWords4 c)) := rfl

theorem leWords4_length (b : Bytes) : (leWords4 b).length = 4 := by simp [leWords4]

theorem list4 (l : List W) (h : l.length = 4) : [l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64] = l := by
  match l, h with
  | [_, _, _, _], _ => rfl

/-- What `dir_root`'s contract says, unfolded: a secret, the records at the advice's pointer, the
stream they open to, and the returned record. -/
theorem dir_facts (mem : Heap) (adv dir r : BitVec 64) (h : rootC Hr mem adv dir [] r) :
    ∃ s recs, Secret32 s ∧ RecordsAt mem (adviceWord mem adv 14) recs ∧
      appStream realPrimitives (!dir.getLsbD 0) s 0 recs =
        some (streamBytes mem (adviceWord mem adv 15) 0 (adviceWord mem adv 16).toNat) ∧
      digestAt mem r = Hr (PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix dir ++ s)) ++
        chainDigest Hr zero4 recs) := by
  obtain ⟨s, hs, _, ⟨_, recs, hat, hdx, happ⟩, hm0, hm1⟩ := h
  refine ⟨s, recs, hs, hat, by simpa using happ, ?_⟩
  show [(mem r).1, (mem r).2, (mem (r ^^^ 1#64)).1, (mem (r ^^^ 1#64)).2] = _
  rw [hm0, hm1, list4 _ (Hr_length _)]
  congr 2
  exact hdx.symm

theorem textChain_length (bs : List (List W)) : (Text.chainDigest zero4 bs).length = 4 := by
  rw [textChain_eq]; exact fold_length (fun d b => d ++ b) bs zero4 rfl

theorem chainDigest_length (recs : List Bytes) : (chainDigest Hr zero4 recs).length = 4 :=
  fold_length recIn recs zero4 rfl

theorem toU8_ofU8 (l : List UInt8) : toU8 (ofU8 l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [toU8, ofU8, List.map_cons] at ih ⊢
    rw [ih, UInt8.ofNat_toNat]

/-- The words of a secret's commitment pin the statement's field. -/
theorem commit_of_words (name : String) (s : Bytes) (C : List UInt8) (hC : C.length = 32)
    (h : PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (ascii name ++ s)) = leWords4 (ofU8 C)) :
    toU8 (keccak256Bytes (ascii name ++ s)) = C := by
  unfold keccak256Bytes
  rw [h]
  have := leWords4_bytes (ofU8 C) (by simp [ofU8, hC]) (Run.byteRange_ofU8 C)
  exact (congrArg toU8 this).trans (toU8_ofU8 C)

/-- A shown value's commitment under the zero salt pins the value, or these two messages collide
under `TurboSHAKE256`. -/
theorem shown_pins (salt v x : Bytes) (hsl : salt.length = 32) (hsb : ByteRange salt)
    (hv : ByteRange v) (hx : ByteRange x)
    (h : leWords4 (valueCommitBytes salt v) = leWords4 (valueCommitBytes zeroSalt x)) :
    (salt = zeroSalt ∧ v = x) ∨ VcCollisionIn [toU8 (salt ++ v), toU8 (zeroSalt ++ x)] := by
  have e := leWords4_inj _ _ (valueCommitBytes_length _ _) (valueCommitBytes_length _ _)
    (valueCommitBytes_range _ _) (valueCommitBytes_range _ _) h
  unfold valueCommitBytes at e
  have e2 := Run.ofU8_inj e
  by_cases hne : toU8 (salt ++ v) = toU8 (zeroSalt ++ x)
  · have hz : ByteRange zeroSalt := by intro y hy; simp [zeroSalt, List.mem_replicate] at hy; omega
    have e4 := Run.toU8_inj (Run.byteRange_append hsb hv) (Run.byteRange_append hz hx) hne
    exact .inl (List.append_inj e4 (by rw [hsl]; rfl))
  · exact .inr ⟨toU8 (salt ++ v), List.mem_cons_self, toU8 (zeroSalt ++ x),
      List.mem_cons_of_mem _ List.mem_cons_self, hne, e2⟩

theorem digestAt_length (mem : Heap) (p : BitVec 64) : (digestAt mem p).length = 4 := rfl

theorem shape_root_length : ∀ shape : RespShape, shape.root.length = 4
  | .modelApi .. => Hr_length _
  | .json _ => Hr_length _

/-! ## 7. The reveals of a JSON document -/

theorem pathDigest_length (z : Bytes) : ∀ p : List PathSeg, (Resp.pathDigest Hr z p).length = 4
  | [] => rfl
  | _ :: _ => Hr_length _

theorem segWords_length (z : Bytes) : ∀ s : PathSeg, (Resp.segWords z s).length = 8
  | .key _ => by simp [Resp.segWords, leWords4_length]
  | .idx _ => rfl

/-- The value-commitment message hashed for one path step, if it is a key. -/
def segVcInputs (z : Bytes) : PathSeg → List (List UInt8)
  | .key k => [toU8 (z ++ esc k)]
  | .idx _ => []

/-- One step's words under a salt `z` and under the zero salt pin the step, or those two key
messages collide under `TurboSHAKE256`. -/
theorem segWords_pins (z : Bytes) (hzl : z.length = 32) (hzb : ByteRange z)
    (s s' : PathSeg) (hs : Resp.PathOk [s]) (hs' : Resp.PathOk [s'])
    (h : Resp.segWords z s = Resp.segWords zeroSalt s') :
    s = s' ∨ VcCollisionIn (segVcInputs z s ++ segVcInputs zeroSalt s') := by
  cases s with
  | key k =>
    cases s' with
    | key k' =>
      have h4 : leWords4 (valueCommitBytes z (esc k)) = leWords4 (valueCommitBytes zeroSalt (esc k')) :=
        List.append_cancel_left h
      rcases shown_pins z _ _ hzl hzb hs.1 hs'.1 h4 with ⟨_, he⟩ | hc
      · exact .inl (by rw [esc_injective he])
      · exact .inr hc
    | idx i =>
      have e := congrArg List.head? h
      exact absurd e (by show (some 1#64 : Option (BitVec 64)) ≠ some 2#64; decide)
  | idx i =>
    cases s' with
    | key k' =>
      have e := congrArg List.head? h
      exact absurd e (by show (some 2#64 : Option (BitVec 64)) ≠ some 1#64; decide)
    | idx i' =>
      have e : BitVec.ofNat 64 i = BitVec.ofNat 64 i' := by
        have e1 := congrArg (fun l => l[1]?) h
        exact Option.some.inj e1
      have e2 := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt hs'.1] at e2
      exact .inl (by rw [e2])

/-- The eight-word blocks `Resp.pathDigest Hr z p` hashes. -/
def pathHrInputs (z : Bytes) : List PathSeg → List (List W)
  | [] => []
  | s :: r =>
    (Hr (Resp.segWords z s) ++ Resp.pathDigest Hr z r) :: Resp.segWords z s :: pathHrInputs z r

/-- The value-commitment messages `Resp.pathDigest Hr z p` hashes. -/
def pathVcInputs (z : Bytes) : List PathSeg → List (List UInt8)
  | [] => []
  | s :: r => segVcInputs z s ++ pathVcInputs z r

/-- **A path's digest pins the path**, or `Hr` breaks among the path blocks or `TurboSHAKE256`
collides among the path's key messages. -/
theorem pathDigest_pins (z : Bytes) (hzl : z.length = 32) (hzb : ByteRange z) :
    ∀ (p p' : List PathSeg), Resp.PathOk p → Resp.PathOk p' →
      Resp.pathDigest Hr z p = Resp.pathDigest Hr zeroSalt p' →
      p = p' ∨ SpongeBreakIn (pathHrInputs z p ++ pathHrInputs zeroSalt p') ∨
        VcCollisionIn (pathVcInputs z p ++ pathVcInputs zeroSalt p')
  | [], [], _, _, _ => .inl rfl
  | [], _ :: _, _, _, h =>
    .inr (.inl (.inr ⟨_, List.mem_append_right _ List.mem_cons_self, h.symm⟩))
  | _ :: _, [], _, _, h =>
    .inr (.inl (.inr ⟨_, List.mem_append_left _ List.mem_cons_self, h⟩))
  | s :: r, s' :: r', hp, hp', h => by
    by_cases hno : SpongeBreakIn (pathHrInputs z (s :: r) ++ pathHrInputs zeroSalt (s' :: r'))
    · exact .inr (.inl hno)
    by_cases hvc : VcCollisionIn (pathVcInputs z (s :: r) ++ pathVcInputs zeroSalt (s' :: r'))
    · exact .inr (.inr hvc)
    simp only [Resp.pathDigest] at h
    have hmemL1 : Hr (Resp.segWords z s) ++ Resp.pathDigest Hr z r ∈
        pathHrInputs z (s :: r) ++ pathHrInputs zeroSalt (s' :: r') :=
      List.mem_append_left _ List.mem_cons_self
    have hmemR1 : Hr (Resp.segWords zeroSalt s') ++ Resp.pathDigest Hr zeroSalt r' ∈
        pathHrInputs z (s :: r) ++ pathHrInputs zeroSalt (s' :: r') :=
      List.mem_append_right _ List.mem_cons_self
    have hmemL2 : Resp.segWords z s ∈
        pathHrInputs z (s :: r) ++ pathHrInputs zeroSalt (s' :: r') :=
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmemR2 : Resp.segWords zeroSalt s' ∈
        pathHrInputs z (s :: r) ++ pathHrInputs zeroSalt (s' :: r') :=
      List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨h1, h2⟩ := hr_pair_in hno hmemL1 hmemR1 (Hr_length _) (Hr_length _) h
    have hseg := hr_inj_in hno hmemL2 hmemR2 h1
    have hok : ∀ (s : PathSeg) (r : List PathSeg), Resp.PathOk (s :: r) → Resp.PathOk [s] ∧ Resp.PathOk r := by
      intro s r h
      cases s with
      | key k => exact ⟨⟨h.1, trivial⟩, h.2⟩
      | idx i => exact ⟨⟨h.1, trivial⟩, h.2⟩
    obtain ⟨hs, hr⟩ := hok s r hp
    obtain ⟨hs', hr'⟩ := hok s' r' hp'
    have hss : s = s' := by
      rcases segWords_pins z hzl hzb s s' hs hs' hseg with heq | hc
      · exact heq
      · exact absurd (hc.mono fun m hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_append_left _ (List.mem_append_left _ hm)
          · exact List.mem_append_right _ (List.mem_append_left _ hm)) hvc
    rcases pathDigest_pins z hzl hzb r r' hr hr' h2 with hrr | hc | hc
    · exact .inl (by rw [hss, hrr])
    · exact absurd (hc.mono fun m hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hno
    · exact absurd (hc.mono fun m hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_left _ (List.mem_append_right _ hm)
        · exact List.mem_append_right _ (List.mem_append_right _ hm)) hvc

theorem jsonRevDigest_length : ∀ r : Reveal, (jsonRevDigest r).length = 4
  | .shown _ _ => Hr_length _
  | .committed _ _ => Hr_length _
  | .shownFirst _ _ _ => rfl
  | .committedText _ _ _ => rfl

theorem revChain_length (z : Bytes) : ∀ items : List (List PathSeg × JVal × Bytes),
    (Resp.revChain Hr z items).length = 4
  | [] => rfl
  | _ :: _ => Hr_length _

theorem jsonRevChain_length : ∀ revs : List Reveal, (jsonRevChain revs).length = 4
  | [] => rfl
  | _ :: _ => Hr_length _

/-- The eight-word blocks hashed by `Resp.revChain Hr z items`. -/
def revChainHrInputs (z : Bytes) : List (List PathSeg × JVal × Bytes) → List (List W)
  | [] => []
  | (p, w, salt) :: rest =>
    let itemBlock := Resp.pathDigest Hr z p ++ leWords4 (valueCommitBytes salt (ser w))
    (Hr itemBlock ++ Resp.revChain Hr z rest) :: itemBlock ::
      (pathHrInputs z p ++ revChainHrInputs z rest)

/-- The value-commitment messages hashed by `Resp.revChain Hr z items`. -/
def revChainVcInputs (z : Bytes) : List (List PathSeg × JVal × Bytes) → List (List UInt8)
  | [] => []
  | (p, w, salt) :: rest =>
    toU8 (salt ++ ser w) :: (pathVcInputs z p ++ revChainVcInputs z rest)

/-- The eight-word blocks hashed by `jsonRevDigest r`. -/
def jsonRevHrInputs : Reveal → List (List W)
  | .shown p v =>
    (Resp.pathDigest Hr zeroSalt p ++ leWords4 (valueCommitBytes zeroSalt (ser v))) ::
      pathHrInputs zeroSalt p
  | .committed p c =>
    (Resp.pathDigest Hr zeroSalt p ++ leWords4 c) :: pathHrInputs zeroSalt p
  | _ => []

/-- The value-commitment messages hashed by `jsonRevDigest r`. -/
def jsonRevVcInputs : Reveal → List (List UInt8)
  | .shown p v => toU8 (zeroSalt ++ ser v) :: pathVcInputs zeroSalt p
  | .committed p _ => pathVcInputs zeroSalt p
  | _ => []

/-- The eight-word blocks hashed by `jsonRevChain revs`. -/
def jsonRevChainHrInputs : List Reveal → List (List W)
  | [] => []
  | r :: rest => (jsonRevDigest r ++ jsonRevChain rest) :: (jsonRevHrInputs r ++ jsonRevChainHrInputs rest)

/-- The value-commitment messages hashed by `jsonRevChain revs`. -/
def jsonRevChainVcInputs : List Reveal → List (List UInt8)
  | [] => []
  | r :: rest => jsonRevVcInputs r ++ jsonRevChainVcInputs rest

/-- A salt for each reveal that has one, as a function of the reveal's position. -/
theorem salts_of {revs : List Reveal} (doc : JVal)
    (h : ∀ k (hk : k < revs.length), ∃ salt, RevealHolds realPrimitives doc salt (revs.get ⟨k, hk⟩)) :
    ∃ salts : Nat → Bytes, ∀ k (hk : k < revs.length), RevealHolds realPrimitives doc (salts k) (revs.get ⟨k, hk⟩) :=
  ⟨fun k => if hk : k < revs.length then Classical.choose (h k hk) else [], fun k hk => by
    simp only [hk, ↓reduceDIte]
    exact Classical.choose_spec (h k hk)⟩

/-- **The chain of a JSON document's reveals pins them**: when the book's chain of the items it
revealed of the document `doc` equals the verifier's chain of the public reveals, each public
reveal holds of `doc` with the salt of the item at its position, or `Hr` breaks among the chains'
blocks or `TurboSHAKE256` collides among their value commitments. -/
theorem jsonReveals_hold (doc : JVal) (hdoc : doc.NumsOk)
    (z : Bytes) (hzl : z.length = 32) (hzb : ByteRange z) :
    ∀ (revs : List Reveal) (items : List (List PathSeg × JVal × Bytes)), (∀ r ∈ revs, JsonRevealOk r) →
      (∀ it ∈ items, Resp.ItemOk doc it) → Resp.revChain Hr z items = jsonRevChain revs →
      (∀ k (hk : k < revs.length), ∃ salt, RevealHolds realPrimitives doc salt (revs.get ⟨k, hk⟩)) ∨
        SpongeBreakIn (revChainHrInputs z items ++ jsonRevChainHrInputs revs) ∨
        VcCollisionIn (revChainVcInputs z items ++ jsonRevChainVcInputs revs)
  | [], _, _, _, _ => .inl fun _ hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h =>
    .inr (.inl (.inr ⟨_, List.mem_append_right _ List.mem_cons_self, h.symm⟩))
  | r :: revs, (p, w, salt) :: items, hrevs, hitems, h => by
    by_cases hno : SpongeBreakIn (revChainHrInputs z ((p, w, salt) :: items) ++ jsonRevChainHrInputs (r :: revs))
    · exact .inr (.inl hno)
    by_cases hvc : VcCollisionIn (revChainVcInputs z ((p, w, salt) :: items) ++ jsonRevChainVcInputs (r :: revs))
    · exact .inr (.inr hvc)
    simp only [Resp.revChain, jsonRevChain] at h
    have hmemL1 : Hr (Resp.pathDigest Hr z p ++ leWords4 (valueCommitBytes salt (ser w))) ++
        Resp.revChain Hr z items ∈
        revChainHrInputs z ((p, w, salt) :: items) ++ jsonRevChainHrInputs (r :: revs) :=
      List.mem_append_left _ List.mem_cons_self
    have hmemR1 : jsonRevDigest r ++ jsonRevChain revs ∈
        revChainHrInputs z ((p, w, salt) :: items) ++ jsonRevChainHrInputs (r :: revs) :=
      List.mem_append_right _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := hr_pair_in hno hmemL1 hmemR1 (Hr_length _) (jsonRevDigest_length _) h
    have htail : ∀ k (hk : k < revs.length), ∃ salt, RevealHolds realPrimitives doc salt (revs.get ⟨k, hk⟩) := by
      rcases jsonReveals_hold doc hdoc z hzl hzb revs items (fun r' hr' => hrevs r' (by simp [hr']))
        (fun it hit => hitems it (by simp [hit])) h2 with hok | hc | hc
      · exact hok
      · exact absurd (hc.mono fun m hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm)))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) hno
      · exact absurd (hc.mono fun m hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
          · exact List.mem_append_right _ (List.mem_append_right _ hm)) hvc
    have hhead : ∃ salt, RevealHolds realPrimitives doc salt r := by
      obtain ⟨hat, hsl, hsb, hwb, hpok⟩ := hitems (p, w, salt) (by simp)
      have hw : w.NumsOk := Resp.at_numsOk p doc w hdoc hat
      have hr := hrevs r (by simp)
      have hmemL2 : Resp.pathDigest Hr z p ++ leWords4 (valueCommitBytes salt (ser w)) ∈
          revChainHrInputs z ((p, w, salt) :: items) ++ jsonRevChainHrInputs (r :: revs) :=
        List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      cases r with
      | shown p' v =>
        obtain ⟨hpok', hv, hvb⟩ := hr
        have hmemR2 : Resp.pathDigest Hr zeroSalt p' ++ leWords4 (valueCommitBytes zeroSalt (ser v)) ∈
            revChainHrInputs z ((p, w, salt) :: items) ++ jsonRevChainHrInputs (.shown p' v :: revs) :=
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
        obtain ⟨hpd, hvw⟩ := hr_pair_in hno hmemL2 hmemR2 (pathDigest_length _ _) (pathDigest_length _ _) h1
        have hpp : p = p' := by
          rcases pathDigest_pins z hzl hzb p p' hpok hpok' hpd with heq | hc | hc
          · exact heq
          · exact absurd (hc.mono fun m hm => by
              rcases List.mem_append.mp hm with hm | hm
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ hm)))) hno
          · exact absurd (hc.mono fun m hm => by
              rcases List.mem_append.mp hm with hm | hm
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
              · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ hm))) hvc
        have hser : ser w = ser v := by
          rcases shown_pins salt _ _ hsl hsb hwb hvb hvw with ⟨_, hser⟩ | hc
          · exact hser
          · exact absurd (hc.mono fun m hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact List.mem_append_left _ List.mem_cons_self
              · exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)) hvc
        have hwv := Resp.ser_injective hw hv hser
        refine ⟨salt, ?_⟩
        show doc.at? p' = some v
        rw [← hpp, hat, hwv]
      | committed p' c =>
        obtain ⟨hpok', hcl, hcb⟩ := hr
        have hmemR2 : Resp.pathDigest Hr zeroSalt p' ++ leWords4 c ∈
            revChainHrInputs z ((p, w, salt) :: items) ++ jsonRevChainHrInputs (.committed p' c :: revs) :=
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
        obtain ⟨hpd, hvw⟩ := hr_pair_in hno hmemL2 hmemR2 (pathDigest_length _ _) (pathDigest_length _ _) h1
        have hpp : p = p' := by
          rcases pathDigest_pins z hzl hzb p p' hpok hpok' hpd with heq | hc | hc
          · exact heq
          · exact absurd (hc.mono fun m hm => by
              rcases List.mem_append.mp hm with hm | hm
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ hm)))) hno
          · exact absurd (hc.mono fun m hm => by
              rcases List.mem_append.mp hm with hm | hm
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
              · exact List.mem_append_right _ (List.mem_append_left _ hm)) hvc
        have hc := leWords4_inj _ _ (valueCommitBytes_length _ _) hcl (valueCommitBytes_range _ _) hcb hvw
        exact ⟨salt, w, by rw [← hpp]; exact hat, hsl, hc⟩
      | shownFirst _ _ _ => exact hr.elim
      | committedText _ _ _ => exact hr.elim
    refine .inl fun k hk => ?_
    match k, hk with
    | 0, _ => exact hhead
    | k + 1, hk => exact htail k (by simpa using hk)

/-! ## 8. The theorem -/

/-- **What a verifier holds of one witnessed call** beside the proof: the response's shape with its
revealed values, the public lengths of the template's hidden holes and credentials, the parsed
statement and the response commitment it signs, the server certificate's key hash, the records. -/
structure CallCheck where
  shape : RespShape
  bodyLens : Nat → Nat
  credLens : Nat → Nat
  sh : PqTlsn.Spec.Wire.Shared
  respCommit : List UInt8
  spki : Bytes
  reqRecs : List Bytes
  respRecs : List Bytes

/-- The request layout of the instance's template with the check's lengths. -/
def CallCheck.pieces (inst : CallInstance) (d : CallCheck) : List RPiece :=
  requestPieces inst.template.method inst.template.target inst.serverName inst.template.headers
    inst.template.body.skel inst.template.holes d.bodyLens d.credLens

/-- The settled root the verifier recomputes (`callRootWords`). -/
def CallCheck.root (inst : CallInstance) (d : CallCheck) : List W :=
  callRootWords (ofU8 d.sh.core.satsCommit) (ofU8 d.sh.core.catsCommit) d.respRecs d.reqRecs
    (layoutBlocks inst.template.holes (d.pieces inst)) d.shape

/-- **What the verifier checks on public data**, beside the settled root.
* The template and the reveals: the response's form and reveals are the shape's (`RespShape.form`,
  `RespShape.reveals`: for a model API an event stream with `model` shown as `vm`, `stop_reason`
  shown as `vs` and the answer committed to `c`; for a JSON document its declared reveals, each
  shown or committed at a path); the shape's values
  pass `RespShape.Ok`; the template's layout with the public lengths passes
  `RequestRegions.LayoutOk` and `ViewOk`; the body template's numbers and keys are canonical.
* The statement, with pqtlsn's functions: `PqTlsn.Spec.Wire.parse` of the signed bytes (whose
  signatures `verify_signed_statement` checks natively) is a shared statement with a relayed
  release over `TLS_CHACHA20_POLY1305_SHA256`, 32-byte secret commitments, and the server's
  identity for the certificate key hash the verifier read off the chain it validated.
* The records: pqtlsn's record commitments equal the statement's, and each record is in the
  bounds `witnessed_call::split_record` checks. -/
def CallCheck.Ok (inst : CallInstance) (d : CallCheck) : Prop :=
  inst.form = d.shape.form ∧ inst.reveals = d.shape.reveals ∧ d.shape.Ok ∧
  LayoutOk (d.pieces inst) ∧ (∀ i ∈ skelHoles inst.template.body.skel, ViewOk inst.template.holes i) ∧
  inst.template.body.NumsOk ∧ inst.template.body.KeysDistinct ∧
  PqTlsn.Spec.Wire.parse (toU8 inst.statement) = some (.shared d.sh) ∧
  d.sh.release = .relayed d.respCommit ∧ d.sh.core.suite = 0x1303 ∧
  d.sh.core.satsCommit.length = 32 ∧ d.sh.core.catsCommit.length = 32 ∧ ByteRange d.spki ∧
  PqTlsn.Spec.Wire.serverId (toU8 inst.serverName) (toU8 d.spki) = some d.sh.core.serverId ∧
  ByteRange inst.statement ∧ ByteRange inst.serverName ∧
  PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.requestDomain d.sh.core.sid (d.reqRecs.map toU8) =
    some d.sh.core.reqCommit ∧
  PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.responseDomain d.sh.core.sid (d.respRecs.map toU8) =
    some d.respCommit ∧
  (∀ r ∈ d.reqRecs, RecOk r) ∧ ∀ r ∈ d.respRecs, RecOk r

/-- The eight-word blocks hashed by a response shape's root. -/
def RespShape.hrInputs : RespShape → List (List W)
  | .modelApi vm vs c =>
    let vmW := leWords4 (valueCommitBytes zeroSalt (ser vm))
    let vsW := leWords4 (valueCommitBytes zeroSalt (ser vs))
    [Hr (vmW ++ vsW) ++ leWords4 c, vmW ++ vsW]
  | .json revs =>
    let R := jsonRevChain revs
    (zeroW4 ++ Hr ([1#64, 0#64, 0#64, 0#64] ++ R)) ::
      ([1#64, 0#64, 0#64, 0#64] ++ R) :: jsonRevChainHrInputs revs

/-- The value-commitment messages hashed by a response shape's root. -/
def RespShape.vcInputs : RespShape → List (List UInt8)
  | .modelApi vm vs _ => [toU8 (zeroSalt ++ ser vm), toU8 (zeroSalt ++ ser vs)]
  | .json revs => jsonRevChainVcInputs revs

/-- The eight-word blocks hashed by a direction root `Hr (kW ++ chainDigest Hr zero4 recs)`. -/
def dirRootHrInputsW (kW : List W) (recs : List Bytes) : List (List W) :=
  (kW ++ chainDigest Hr zero4 recs) :: chainDigestInputs zero4 recs

/-- All eight-word `Hr` blocks hashed by `d.root inst`. -/
def callCheckHrInputs (inst : CallInstance) (d : CallCheck) : List (List W) :=
  let sats := ofU8 d.sh.core.satsCommit
  let cats := ofU8 d.sh.core.catsCommit
  let blocks := layoutBlocks inst.template.holes (d.pieces inst)
  let dR := dirRootWords sats d.respRecs
  let dQ := dirRootWords cats d.reqRecs
  let layD := Text.chainDigest zero4 blocks
  [Hr (Hr (dR ++ dQ) ++ layD) ++ d.shape.root, Hr (dR ++ dQ) ++ layD, dR ++ dQ] ++
    dirRootHrInputsW (leWords4 sats) d.respRecs ++
    dirRootHrInputsW (leWords4 cats) d.reqRecs ++
    layoutInputs zero4 blocks ++
    d.shape.hrInputs

/-- All value-commitment messages hashed by `d.root inst`. -/
def callCheckVcInputs (d : CallCheck) : List (List UInt8) := d.shape.vcInputs

/-- The prover-side witness data of one `call_body` execution on `(mem, a, ret)`: the three sub-call
return records, both directions' traffic secrets and record lists, and (for JSON shapes) the list
of revealed document items. Every hash input evaluated on the prover's side is computed directly
from `(mem, a, ex)`. -/
structure CallExec where
  rr : BitVec 64
  rq : BitVec 64
  sp : BitVec 64
  sr : Bytes
  recsR : List Bytes
  sq : Bytes
  recsQ : List Bytes
  jsonItems : Option (List (List PathSeg × JVal × Bytes))

/-- `ex` witnesses a valid `call_body` execution on `(mem, a, ret)`. -/
def CallFactsAt (mem : Heap) (a ret : BitVec 64) (ex : CallExec) : Prop :=
  Secret32 ex.sr ∧ RecordsAt mem (adviceWord mem (mem a).1 14) ex.recsR ∧
  appStream realPrimitives true ex.sr 0 ex.recsR =
    some (streamBytes mem (adviceWord mem (mem a).1 15) 0 (adviceWord mem (mem a).1 16).toNat) ∧
  digestAt mem ex.rr =
    Hr (PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix 0#64 ++ ex.sr)) ++
      chainDigest Hr zero4 ex.recsR) ∧
  Secret32 ex.sq ∧ RecordsAt mem (adviceWord mem (mem a).2 14) ex.recsQ ∧
  appStream realPrimitives false ex.sq 0 ex.recsQ =
    some (streamBytes mem (adviceWord mem (mem a).2 15) 0 (adviceWord mem (mem a).2 16).toNat) ∧
  digestAt mem ex.rq =
    Hr (PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix 1#64 ++ ex.sq)) ++
      chainDigest Hr zero4 ex.recsQ) ∧
  ReqChecked realSponge mem (adviceWord mem (mem a).2 15) (mem (a + 1#64)).1 ∧
  adviceWord mem (mem a).2 16 = (mem (mem (a + 1#64)).1).2 ∧
  mem (mem (a + 1#64)).2 = (adviceWord mem (mem a).1 15, adviceWord mem (mem a).1 16) ∧
  (match ex.jsonItems with
   | none => ModelFacts mem a ex.sp
   | some items =>
     Resp.entryFormC Resp.jsonP mem (mem (a + 1#64)).2 (mem (a + 2#64)).1 [] 0#64 ∧
     ∃ doc, Resp.Tree mem (docStream mem a) doc (docNode mem a) ∧
       (∀ it ∈ items, Resp.ItemOk doc it) ∧
       digestAt mem ex.sp = jsonRootOf (Resp.revChain Hr (streamBytes mem (mem (a + 2#64)).2 0 32) items)) ∧
  digestAt mem ret =
    Hr (Hr (Hr (digestAt mem ex.rr ++ digestAt mem ex.rq) ++ digestAt mem ((mem (a + 1#64)).1 + 4#64)) ++
      digestAt mem ex.sp)

/-- All eight-word `Hr` blocks hashed by the execution witness `ex` on `(mem, a)`. -/
def callExecHrInputs (mem : Heap) (a : BitVec 64) (ex : CallExec) : List (List W) :=
  let lay := (mem (a + 1#64)).1
  let pub := (mem (a + 2#64)).1
  let zs := (mem (a + 2#64)).2
  let z := streamBytes mem zs 0 32
  let rrD := digestAt mem ex.rr
  let rqD := digestAt mem ex.rq
  let layD := digestAt mem (lay + 4#64)
  let spD := digestAt mem ex.sp
  let kR := PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix 0#64 ++ ex.sr))
  let kQ := PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix 1#64 ++ ex.sq))
  let shapeHr := match ex.jsonItems with
    | none =>
      let sw0 := shownWords mem zs (mem pub)
      let sw1 := shownWords mem zs (mem (pub + 1#64))
      [Hr (sw0 ++ sw1) ++ textWords mem pub, sw0 ++ sw1]
    | some items =>
      let R := Resp.revChain Hr z items
      (zeroW4 ++ Hr ([1#64, 0#64, 0#64, 0#64] ++ R)) ::
        ([1#64, 0#64, 0#64, 0#64] ++ R) :: revChainHrInputs z items
  [Hr (Hr (rrD ++ rqD) ++ layD) ++ spD, Hr (rrD ++ rqD) ++ layD, rrD ++ rqD] ++
    dirRootHrInputsW kR ex.recsR ++
    dirRootHrInputsW kQ ex.recsQ ++
    layoutInputs zero4 (layoutBlocksAt mem lay) ++
    shapeHr

/-- All value-commitment messages hashed by the execution witness `ex` on `(mem, a)`. -/
def callExecVcInputs (mem : Heap) (a : BitVec 64) (ex : CallExec) : List (List UInt8) :=
  let pub := (mem (a + 2#64)).1
  let zs := (mem (a + 2#64)).2
  let z := streamBytes mem zs 0 32
  match ex.jsonItems with
  | none =>
    [toU8 (z ++ streamBytes mem (mem pub).1 0 (mem pub).2.toNat),
     toU8 (z ++ streamBytes mem (mem (pub + 1#64)).1 0 (mem (pub + 1#64)).2.toNat)]
  | some items => revChainVcInputs z items

/-- **A located hash break for one call**: some valid execution witness `ex` of `(mem, a, ret)`
whose hashed `Hr` blocks or value-commitment messages break against the verifier's recomputed
inputs for `(inst, d)`. -/
def CallBreak (inst : CallInstance) (d : CallCheck) (mem : Heap) (a ret : BitVec 64) : Prop :=
  ∃ ex : CallExec, CallFactsAt mem a ret ex ∧
    (SpongeBreakIn (callExecHrInputs mem a ex ++ callCheckHrInputs inst d) ∨
     VcCollisionIn (callExecVcInputs mem a ex ++ callCheckVcInputs d))

/-- **What `call_body` establishes, with the root the verifier recomputes, is a witnessed call**,
for every shape: the shape region whose facts the run gives (`ModelFacts` or `JsonFacts`) is the
verifier's, since the two roots differ unless the sponge has a preimage of zero among those
blocks. For every instance and every verifier-side data `d` that passes the verifier's checks
(`CallCheck.Ok`), a heap on which the tables hold and `call_body`'s facts hold of the advice `a`
and the returned record `ret` (`CallFacts`, from `callBook_sound` or, in a run, from each call of
`RunSound`), whose record holds the root the verifier recomputes, has a witness of
`Holds realPrimitives`, or a located hash break between the execution's inputs and the verifier's
inputs (`CallBreak`). -/
theorem holds_of_facts (inst : CallInstance) (d : CallCheck) (hd : d.Ok inst) (mem : Heap) (a ret : BitVec 64)
    (hcall : Tables mem ∧ CallFacts mem a ret) (hroot : digestAt mem ret = d.root inst) :
    (∃ w, Holds realPrimitives inst w) ∨ CallBreak inst d mem a ret := by
  obtain ⟨shape, bodyLens, credLens, sh, respCommit, spki, reqRecs, respRecs⟩ := d
  obtain ⟨hform, hrev, hshOk, hok, hviews, hnums, hkeys, hparse, hrel, hsuite, hlen1,
    hlen2, hspki, hsrv, hst, hsn, hreqC, hrespC, hrecs1, hrecs2⟩ := hd
  have hlen : sh.core.satsCommit.length = 32 ∧ sh.core.catsCommit.length = 32 := ⟨hlen1, hlen2⟩
  have hrecs : (∀ r ∈ reqRecs, RecOk r) ∧ ∀ r ∈ respRecs, RecOk r := ⟨hrecs1, hrecs2⟩
  let dCheck : CallCheck := ⟨shape, bodyLens, credLens, sh, respCommit, spki, reqRecs, respRecs⟩
  simp only [CallCheck.root, CallCheck.pieces] at hroot
  simp only [CallCheck.pieces] at hok
  obtain ⟨⟨htab, htab2⟩, rr, rq, sp, hrr, hrq, hchk, hslen, hra, hshape, hret⟩ := hcall
  obtain ⟨sr, recsR, hsr, hatR, happR, hdR⟩ := dir_facts mem _ _ _ hrr
  obtain ⟨sq, recsQ, hsq, hatQ, happQ, hdQ⟩ := dir_facts mem _ _ _ hrq
  have happR' : appStream realPrimitives true sr 0 recsR =
      some (streamBytes mem (adviceWord mem (mem a).1 15) 0 (adviceWord mem (mem a).1 16).toNat) := by
    simpa using happR
  have happQ' : appStream realPrimitives false sq 0 recsQ =
      some (streamBytes mem (adviceWord mem (mem a).2 15) 0 (adviceWord mem (mem a).2 16).toNat) := by
    simpa using happQ
  -- Build the concrete execution witness `ex : CallExec`
  have hExec : ∃ ex : CallExec, ex.rr = rr ∧ ex.rq = rq ∧ ex.sp = sp ∧
      ex.sr = sr ∧ ex.recsR = recsR ∧ ex.sq = sq ∧ ex.recsQ = recsQ ∧
      CallFactsAt mem a ret ex ∧
      ((ex.jsonItems = none ∧ ModelFacts mem a sp) ∨
       (∃ resp doc items, ex.jsonItems = some items ∧
          readResponse (streamBytes mem (mem (mem (a + 1#64)).2).1 0 (mem (mem (a + 1#64)).2).2.toNat) = some resp ∧
          resp.status = 200 ∧ doc.NumsOk ∧ responseView .json resp.body = some doc ∧
          (∀ it ∈ items, Resp.ItemOk doc it) ∧
          digestAt mem sp = jsonRootOf (Resp.revChain Hr (streamBytes mem (mem (a + 2#64)).2 0 32) items))) := by
    rcases hshape with hm | hj
    · refine ⟨⟨rr, rq, sp, sr, recsR, sq, recsQ, none⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨hsr, hatR, happR', hdR, hsq, hatQ, happQ', hdQ, hchk, hslen, hra, hm, hret⟩, .inl ⟨rfl, hm⟩⟩
    · obtain ⟨hent, hrevF⟩ := hj
      obtain ⟨resp, hread, hst200, doc, hnum, hview, htree⟩ := hent htab htab2
      obtain ⟨items, hitems, hsw⟩ := hrevF doc htree
      refine ⟨⟨rr, rq, sp, sr, recsR, sq, recsQ, some items⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨hsr, hatR, happR', hdR, hsq, hatQ, happQ', hdQ, hchk, hslen, hra, ⟨hent, doc, htree, hitems, hsw⟩, hret⟩,
        .inr ⟨resp, doc, items, rfl, hread, hst200, hnum, hview, hitems, hsw⟩⟩
  obtain ⟨ex, herr, herq, hesp, hesr, herecsR, hesq, herecsQ, hex, hshEx⟩ := hExec
  by_cases hno : SpongeBreakIn (callExecHrInputs mem a ex ++ callCheckHrInputs inst dCheck)
  · exact Or.inr ⟨ex, hex, Or.inl hno⟩
  by_cases hvc : VcCollisionIn (callExecVcInputs mem a ex ++ callCheckVcInputs dCheck)
  · exact Or.inr ⟨ex, hex, Or.inr hvc⟩
  refine Or.inl ?_
  -- Shortcuts for membership in the combined query lists
  let qsHr := callExecHrInputs mem a ex ++ callCheckHrInputs inst dCheck
  let qsVc := callExecVcInputs mem a ex ++ callCheckVcInputs dCheck
  have hno' : ¬ SpongeBreakIn qsHr := hno
  have hvc' : ¬ VcCollisionIn qsVc := hvc
  -- the root pins the directions' roots, the layout's digest and the shape's root
  rw [hret] at hroot
  unfold callRootWords at hroot
  have hExecUnfold : callExecHrInputs mem a ex =
      [Hr (Hr (digestAt mem rr ++ digestAt mem rq) ++ digestAt mem ((mem (a + 1#64)).1 + 4#64)) ++ digestAt mem sp,
       Hr (digestAt mem rr ++ digestAt mem rq) ++ digestAt mem ((mem (a + 1#64)).1 + 4#64),
       digestAt mem rr ++ digestAt mem rq] ++
      dirRootHrInputsW (PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix 0#64 ++ sr))) recsR ++
      dirRootHrInputsW (PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix 1#64 ++ sq))) recsQ ++
      layoutInputs zero4 (layoutBlocksAt mem (mem (a + 1#64)).1) ++
      (match ex.jsonItems with
       | none =>
         let sw0 := shownWords mem (mem (a + 2#64)).2 (mem (mem (a + 2#64)).1)
         let sw1 := shownWords mem (mem (a + 2#64)).2 (mem ((mem (a + 2#64)).1 + 1#64))
         [Hr (sw0 ++ sw1) ++ textWords mem (mem (a + 2#64)).1, sw0 ++ sw1]
       | some items =>
         let R := Resp.revChain Hr (streamBytes mem (mem (a + 2#64)).2 0 32) items
         (zeroW4 ++ Hr ([1#64, 0#64, 0#64, 0#64] ++ R)) ::
           ([1#64, 0#64, 0#64, 0#64] ++ R) :: revChainHrInputs (streamBytes mem (mem (a + 2#64)).2 0 32) items) := by
    simp only [callExecHrInputs, herr, herq, hesp, hesr, herecsR, hesq, herecsQ]
  have hCheckUnfold : callCheckHrInputs inst dCheck =
      [Hr (Hr (dirRootWords (ofU8 sh.core.satsCommit) respRecs ++ dirRootWords (ofU8 sh.core.catsCommit) reqRecs) ++
          Text.chainDigest zero4 (layoutBlocks inst.template.holes (requestPieces inst.template.method
            inst.template.target inst.serverName inst.template.headers inst.template.body.skel
            inst.template.holes bodyLens credLens))) ++ shape.root,
       Hr (dirRootWords (ofU8 sh.core.satsCommit) respRecs ++ dirRootWords (ofU8 sh.core.catsCommit) reqRecs) ++
          Text.chainDigest zero4 (layoutBlocks inst.template.holes (requestPieces inst.template.method
            inst.template.target inst.serverName inst.template.headers inst.template.body.skel
            inst.template.holes bodyLens credLens)),
       dirRootWords (ofU8 sh.core.satsCommit) respRecs ++ dirRootWords (ofU8 sh.core.catsCommit) reqRecs] ++
      dirRootHrInputsW (leWords4 (ofU8 sh.core.satsCommit)) respRecs ++
      dirRootHrInputsW (leWords4 (ofU8 sh.core.catsCommit)) reqRecs ++
      layoutInputs zero4 (layoutBlocks inst.template.holes (requestPieces inst.template.method
        inst.template.target inst.serverName inst.template.headers inst.template.body.skel
        inst.template.holes bodyLens credLens)) ++
      shape.hrInputs := rfl
  have hInE : ∀ x ∈ callExecHrInputs mem a ex, x ∈ qsHr := fun _ hx => List.mem_append_left _ hx
  have hInC : ∀ x ∈ callCheckHrInputs inst dCheck, x ∈ qsHr := fun _ hx => List.mem_append_right _ hx
  obtain ⟨h1, hRW⟩ := hr_pair_in hno'
    (hInE _ (by rw [hExecUnfold]; simp))
    (hInC _ (by rw [hCheckUnfold]; simp))
    (Hr_length _) (Hr_length _) hroot
  obtain ⟨hD, hLay⟩ := hr_pair_in hno'
    (hInE _ (by rw [hExecUnfold]; simp))
    (hInC _ (by rw [hCheckUnfold]; simp))
    (Hr_length _) (Hr_length _) h1
  obtain ⟨hDr, hDq⟩ := hr_pair_in hno'
    (hInE _ (by rw [hExecUnfold]; simp))
    (hInC _ (by rw [hCheckUnfold]; simp [dirRootWords]))
    rfl (Hr_length _) hD
  -- the response direction
  rw [hdR] at hDr
  obtain ⟨hKr, hCDr⟩ := hr_pair_in hno'
    (hInE _ (by rw [hExecUnfold]; simp [dirRootHrInputsW]))
    (hInC _ (by rw [hCheckUnfold]; simp [dirRootHrInputsW]))
    (by simp) (leWords4_length _) hDr
  have hRecsR : recsR = respRecs := by
    rcases chainDigest_pins _ _ (recordsAt_ok mem _ _ hatR) hrecs.2 hCDr with heq | hc
    · exact heq
    · exact absurd (hc.mono fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact hInE z (by rw [hExecUnfold]; simp [dirRootHrInputsW, hz])
        · exact hInC z (by rw [hCheckUnfold]; simp [dirRootHrInputsW, hz])) hno'
  have hsatsEq : sh.core.satsCommit = PqTlsn.Spec.Wire.satsCommitment (toU8 sr) := by
    rw [satsCommitment_eq sr hsr.1]
    exact (commit_of_words "pqtlsn/sats" sr _ hlen.1 hKr).symm
  -- the request direction
  rw [hdQ] at hDq
  obtain ⟨hKq, hCDq⟩ := hr_pair_in hno'
    (hInE _ (by rw [hExecUnfold]; simp [dirRootHrInputsW]))
    (hInC _ (by rw [hCheckUnfold]; simp [dirRootHrInputsW]))
    (by simp) (leWords4_length _) hDq
  have hRecsQ : recsQ = reqRecs := by
    rcases chainDigest_pins _ _ (recordsAt_ok mem _ _ hatQ) hrecs.1 hCDq with heq | hc
    · exact heq
    · exact absurd (hc.mono fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact hInE z (by rw [hExecUnfold]; simp [dirRootHrInputsW, hz])
        · exact hInC z (by rw [hCheckUnfold]; simp [dirRootHrInputsW, hz])) hno'
  have hcatsEq : sh.core.catsCommit = PqTlsn.Spec.Wire.catsCommitment (toU8 sq) := by
    rw [catsCommitment_eq sq hsq.1]
    exact (commit_of_words "pqtlsn/cats" sq _ hlen.2 hKq).symm
  -- the layout, and the request it checked
  have hdl := hashChain_real _ _ _ rfl (layoutBlocksAt_lengths mem _) hchk.2.2.2.2.2
  have hlay : layoutBlocksAt mem (mem (a + 1#64)).1 = layoutBlocks inst.template.holes
      (requestPieces inst.template.method inst.template.target inst.serverName inst.template.headers
        inst.template.body.skel inst.template.holes bodyLens credLens) := by
    rcases layout_pins _ _ (layoutBlocksAt_lengths mem _) (layoutBlocks_lengths _ _) (hdl.symm.trans hLay) with heq | hc
    · exact heq
    · exact absurd (hc.mono fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact hInE z (by rw [hExecUnfold]; simp [hz])
        · exact hInC z (by rw [hCheckUnfold]; simp [hz])) hno'
  obtain ⟨σ, cred, salt, hreq, hholes, hcred⟩ := request_of_checked inst.template.method inst.template.target
    inst.serverName inst.template.headers inst.template.body.skel inst.template.holes bodyLens credLens hok hviews
    realSponge mem _ _ hchk hlay
  have hN : (mem (mem (a + 1#64)).1).2.toNat = piecesLen (requestPieces inst.template.method
      inst.template.target inst.serverName inst.template.headers inst.template.body.skel inst.template.holes
      bodyLens credLens) := by
    have hq := congrArg List.head? hlay
    simp only [layoutBlocksAt, layoutBlocks, List.head?_cons, Option.some.injEq, quad, List.cons.injEq] at hq
    rw [hq.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hok.2.1; omega)]
  -- the response and its reveals, by the shape
  have hresp : ∃ (salts : Nat → Bytes) (resp : HttpResponse) (doc : JVal),
      readResponse (streamBytes mem (mem (mem (a + 1#64)).2).1 0 (mem (mem (a + 1#64)).2).2.toNat) = some resp ∧
      resp.status = 200 ∧ responseView inst.form resp.body = some doc ∧
      ∀ k (h : k < inst.reveals.length), RevealHolds realPrimitives doc (salts k) (inst.reveals.get ⟨k, h⟩) := by
    rcases hshEx with ⟨hnone, hent, _, _, hsw⟩ | ⟨resp, doc, items, hsome, hread, hst200, hnum, hview, hitems, hsw⟩
    · rw [hsw] at hRW
      cases shape with
      | json revs =>
        exfalso
        simp only [RespShape.root] at hRW
        unfold jsonRootOf revealWords at hRW
        obtain ⟨h0, _⟩ := hr_pair_in hno'
          (hInE _ (by rw [hExecUnfold, hnone]; simp))
          (hInC _ (by rw [hCheckUnfold]; simp [RespShape.hrInputs]))
          (Hr_length _) rfl hRW
        exact hr_nz_in hno' (hInE _ (by rw [hExecUnfold, hnone]; simp)) h0
      | modelApi vm vs c =>
        obtain ⟨hvm, hvs, hvmb, hvsb, hc, hcr⟩ := hshOk
        simp only [RespShape.root] at hRW
        unfold revealWords at hRW
        obtain ⟨hR1, hR2⟩ := hr_pair_in hno'
          (hInE _ (by rw [hExecUnfold, hnone]; simp))
          (hInC _ (by rw [hCheckUnfold]; simp [RespShape.hrInputs]))
          (Hr_length _) (Hr_length _) hRW
        unfold shownWords at hR1
        obtain ⟨hS1, hS2⟩ := hr_pair_in hno'
          (hInE _ (by rw [hExecUnfold, hnone]; simp [shownWords]))
          (hInC _ (by rw [hCheckUnfold]; simp [RespShape.hrInputs]))
          (leWords4_length _) (leWords4_length _) hR1
        have hsm : streamBytes mem (mem (mem (a + 2#64)).1).1 0 (mem (mem (a + 2#64)).1).2.toNat = ser vm := by
          rcases shown_pins _ _ _ (streamBytes_length _ _ _ _) (streamBytes_byteRange _ _ _ _)
            (streamBytes_byteRange _ _ _ _) hvmb hS1 with ⟨_, hsm⟩ | hcol
          · exact hsm
          · exact absurd (hcol.mono fun m hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact List.mem_append_left _ (by simp [callExecVcInputs, hnone])
              · exact List.mem_append_right _ (by simp [callCheckVcInputs, dCheck, RespShape.vcInputs])) hvc'
        have hss : streamBytes mem (mem ((mem (a + 2#64)).1 + 1#64)).1 0 (mem ((mem (a + 2#64)).1 + 1#64)).2.toNat =
            ser vs := by
          rcases shown_pins _ _ _ (streamBytes_length _ _ _ _) (streamBytes_byteRange _ _ _ _)
            (streamBytes_byteRange _ _ _ _) hvsb hS2 with ⟨_, hss⟩ | hcol
          · exact hss
          · exact absurd (hcol.mono fun m hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact List.mem_append_left _ (by simp [callExecVcInputs, hnone])
              · exact List.mem_append_right _ (by simp [callCheckVcInputs, dCheck, RespShape.vcInputs])) hvc'
        obtain ⟨resp, doc, hread, hst200, hview, hreveals⟩ := Resp.reveals_of_entry callStreamIds mem _ _ 0#64 hent
          htab htab2 vm vs hvm hvs c hc hcr hsm.symm hss.symm hR2
        refine ⟨fun _ => streamBytes mem (mem ((mem ((mem (a + 1#64)).2 + 2#64)).2 + BitVec.ofNat 64 (2 + 2))).2 0 32,
          resp, doc, hread, hst200, by rw [hform]; exact hview, ?_⟩
        intro k hk
        have hk3 : k < 3 := by rw [hrev] at hk; exact hk
        obtain ⟨hM, hS, hT⟩ := hreveals (streamBytes mem (mem ((mem ((mem (a + 1#64)).2 + 2#64)).2 +
            BitVec.ofNat 64 (2 + 2))).2 0 32)
        rw [List.get_eq_getElem]
        simp only [hrev, RespShape.reveals]
        match k, hk3 with
        | 0, _ => exact hM
        | 1, _ => exact hS
        | 2, _ => exact hT
    · rw [hsw] at hRW
      cases shape with
      | modelApi vm vs c =>
        exfalso
        simp only [RespShape.root] at hRW
        unfold jsonRootOf at hRW
        obtain ⟨h0, _⟩ := hr_pair_in hno'
          (hInE _ (by rw [hExecUnfold, hsome]; simp))
          (hInC _ (by rw [hCheckUnfold]; simp [RespShape.hrInputs]))
          rfl (Hr_length _) hRW
        exact hr_nz_in hno' (hInC _ (by rw [hCheckUnfold]; simp [RespShape.hrInputs])) h0.symm
      | json revs =>
        simp only [RespShape.root] at hRW
        unfold jsonRootOf at hRW
        obtain ⟨_, hR1⟩ := hr_pair_in hno'
          (hInE _ (by rw [hExecUnfold, hsome]; simp))
          (hInC _ (by rw [hCheckUnfold]; simp [RespShape.hrInputs]))
          rfl rfl hRW
        obtain ⟨_, hR2⟩ := hr_pair_in hno'
          (hInE _ (by rw [hExecUnfold, hsome]; simp))
          (hInC _ (by rw [hCheckUnfold]; simp [RespShape.hrInputs]))
          rfl rfl hR1
        have hholds : ∀ k (hk : k < revs.length), ∃ salt, RevealHolds realPrimitives doc salt (revs.get ⟨k, hk⟩) := by
          rcases jsonReveals_hold doc hnum _ (streamBytes_length _ _ _ _)
            (streamBytes_byteRange _ _ _ _) revs items hshOk hitems hR2 with hok | hc | hc
          · exact hok
          · exact absurd (hc.mono fun m hm => by
              rcases List.mem_append.mp hm with hm | hm
              · exact hInE m (by rw [hExecUnfold, hsome]; simp [hm])
              · exact hInC m (by rw [hCheckUnfold]; simp [RespShape.hrInputs, hm])) hno'
          · exact absurd (hc.mono fun m hm => by
              rcases List.mem_append.mp hm with hm | hm
              · exact List.mem_append_left _ (by simp [callExecVcInputs, hsome, hm])
              · exact List.mem_append_right _ (by simp [callCheckVcInputs, dCheck, RespShape.vcInputs, hm])) hvc'
        obtain ⟨salts, hsalts⟩ := salts_of doc hholds
        refine ⟨salts, resp, doc, hread, hst200, by rw [hform]; exact hview, ?_⟩
        simp only [RespShape.reveals] at hrev
        rw [hrev]
        exact hsalts
  obtain ⟨salts, resp, doc, hread, hst200, hview, hreveals⟩ := hresp
  rw [hra] at hread
  -- the witness
  refine ⟨CallWitness.mk spki reqRecs respRecs sq sr σ salt cred salts,
    sh, respCommit, hst, hsn, ⟨hspki, hsq.2, hsr.2, fun r hr => (hrecs.1 r hr).2.2, fun r hr => (hrecs.2 r hr).2.2⟩,
    hparse, hrel, hsuite, hsrv, hreqC, hcatsEq, fun i hi => hholes i ((mem_skelHoles i _).mpr hi), hcred, hnums,
    hkeys, ⟨_, hRecsQ ▸ happQ, ?_⟩, hrespC, hsatsEq, _, resp, doc, hRecsR ▸ happR, hread, hst200, hview,
    hreveals⟩
  show streamBytes mem _ 0 _ = _
  rw [hslen, hN]
  exact hreq

/-- **A verified proof of the call book is a witnessed call.** For every instance and verifier-side
data that pass the verifier's checks (`CallCheck.Ok`), and every accepted proof of `callBook` whose
statement names `call_root`, an empty carry, outcome `Ok` and the settled root the verifier
recomputes (`CallCheck.root`, `witnessed_call::check_call_statement`), some witness satisfies the
witnessed-call relation `Holds realPrimitives`; or a located hash break occurs between the
execution's inputs and the verifier's inputs (`CallBreak`).

Who discharges the hypotheses (the anchor gate is the theorem `callBook_anchors`): `hd`, the
verifier on public data (`CallCheck.Ok` lists them); `hsem` over `realSponge`,
`SemVmLinkChecks.trace_sound_real` for an accepted proof of `callBook`; `hentry`, `hcarry`, `hok0`,
`hroot`, the statement's entry region, carry, outcome and settled root (the record the root call
returned, `rootMode := .arenaHashPtr`), compared by `witnessed_call::check_call_statement`. -/
theorem call_holds (inst : CallInstance) (d : CallCheck) (hd : d.Ok inst) (mem : Heap) (rec : SRec)
    (hsem : BookSem callBook mem realSponge rec) (hentry : rec.region = BitVec.ofNat 64 ridCall)
    (hcarry : rec.carry = []) (hok0 : rec.status = 0#64) (hroot : digestAt mem rec.ret = d.root inst) :
    (∃ w, Holds realPrimitives inst w) ∨ CallBreak inst d mem rec.arg0 rec.ret :=
  holds_of_facts inst d hd mem rec.arg0 rec.ret (callBook_sound mem rec hsem hentry hcarry hok0) hroot

/-- Executable check for `RecOk`. -/
def checkRecOk (r : Bytes) : Bool :=
  decide (21 < r.length) && decide (ctLenOf r < 2 ^ 16 - 16) && r.all (fun b => decide (b < 256))

theorem checkRecOk_ok {r : Bytes} (h : checkRecOk r = true) : RecOk r := by
  simp only [checkRecOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, fun b hb => h.2 b hb⟩

/-- Executable verifier check for `CallCheck.Ok`. -/
def checkCallCheckOk (inst : CallInstance) (d : CallCheck) : Bool :=
  responseFormEqb inst.form d.shape.form &&
  listEqb revealEqb inst.reveals d.shape.reveals &&
  checkRespShapeOk d.shape &&
  decide (LayoutOk (d.pieces inst)) &&
  (skelHoles inst.template.body.skel).all (checkViewOk inst.template.holes) &&
  checkTValNumsOk inst.template.body &&
  checkTValKeysDistinct inst.template.body &&
  decide (PqTlsn.Spec.Wire.parse (toU8 inst.statement) = some (.shared d.sh)) &&
  decide (d.sh.release = .relayed d.respCommit) &&
  decide (d.sh.core.suite = 0x1303) &&
  decide (d.sh.core.satsCommit.length = 32) &&
  decide (d.sh.core.catsCommit.length = 32) &&
  d.spki.all (fun b => decide (b < 256)) &&
  decide (PqTlsn.Spec.Wire.serverId (toU8 inst.serverName) (toU8 d.spki) = some d.sh.core.serverId) &&
  inst.statement.all (fun b => decide (b < 256)) &&
  inst.serverName.all (fun b => decide (b < 256)) &&
  decide (PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.requestDomain d.sh.core.sid (d.reqRecs.map toU8) =
    some d.sh.core.reqCommit) &&
  decide (PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.responseDomain d.sh.core.sid (d.respRecs.map toU8) =
    some d.respCommit) &&
  d.reqRecs.all checkRecOk &&
  d.respRecs.all checkRecOk

theorem checkCallCheckOk_ok {inst : CallInstance} {d : CallCheck}
    (h : checkCallCheckOk inst d = true) : d.Ok inst := by
  unfold checkCallCheckOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩ := h
  exact ⟨responseFormEqb_eq h1, listEqb_eq revealEqb_eq h2, checkRespShapeOk_ok h3, h4,
    fun i hi => checkViewOk_ok (h5 i hi), checkTValNumsOk_ok _ h6, checkTValKeysDistinct_ok _ h7,
    h8, h9, h10, h11, h12, fun b hb => h13 b hb, h14, fun b hb => h15 b hb, fun b hb => h16 b hb,
    h17, h18, fun r hr => checkRecOk_ok (h19 r hr), fun r hr => checkRecOk_ok (h20 r hr)⟩

theorem call_holds_of_check (inst : CallInstance) (d : CallCheck) (hd : checkCallCheckOk inst d = true)
    (mem : Heap) (rec : SRec)
    (hsem : BookSem callBook mem realSponge rec) (hentry : rec.region = BitVec.ofNat 64 ridCall)
    (hcarry : rec.carry = []) (hok0 : rec.status = 0#64) (hroot : digestAt mem rec.ret = d.root inst) :
    (∃ w, Holds realPrimitives inst w) ∨ CallBreak inst d mem rec.arg0 rec.ret :=
  call_holds inst d (checkCallCheckOk_ok hd) mem rec hsem hentry hcarry hok0 hroot

end PanZk.WitnessedCall.Call


#assert_std_axioms PanZk.WitnessedCall.Call.call_holds PanZk.WitnessedCall.Call.holds_of_facts PanZk.WitnessedCall.Call.chainDigest_pins
  PanZk.WitnessedCall.Call.callRootWords_modelApi
  PanZk.WitnessedCall.Call.layout_pins PanZk.WitnessedCall.Call.fold_pins
  PanZk.WitnessedCall.Call.pathDigest_pins PanZk.WitnessedCall.Call.jsonReveals_hold
  PanZk.WitnessedCall.Call.checkJsonRevealOk_ok PanZk.WitnessedCall.Call.checkRespShapeOk_ok
  PanZk.WitnessedCall.Call.checkCallCheckOk_ok PanZk.WitnessedCall.Call.call_holds_of_check
