import PanZk.WitnessedCall.CallSound
import PanZk.WitnessedCall.KeccakAgree
import PanZk.WitnessedCall.Run

/-! # `PanZk.WitnessedCall.CallHolds` — a verified call book proof is a witnessed call

`call_holds`: from what a verifier checks of one witnessed call (the notary's statement parsed by
pqtlsn's `PqTlsn.Spec.Wire.parse`, the server's identity, the records' commitments equal to the
statement's, the call template's layout, the revealed values) and an accepted proof of the call
book whose settled root is the one the verifier recomputes (`callRootWords`), some witness
satisfies the relation `Holds realPrimitives`, or the book's one-block sponge has a collision or a
preimage of zero (`SpongeBreak`), or TurboSHAKE256 has a collision (`VcCollision`).

The root pins what the proof's heap holds: the hash chains the book computes (the records' chain
digests, the layout's digest, the root itself) are folds of the one-block sponge, and two folds
with one value have the same inputs unless the sponge breaks (`fold_pins`). The records' chain
digest pins the records (`recChain_pins`), the layout digest the layout, the value commitments
of the shown values pin those values. -/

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

/-! ## 1. What is assumed of the hashes -/

/-- Four zero words: where the book's chains start. -/
def zero4 : List W := List.replicate 4 0#64

/-- **A break of the book's one-block sponge** (`Keccak-p[1600, 12]`, domain byte `0x1F`, eight
words in, four out): two different inputs with one output, or an input whose output is four zero
words. -/
def SpongeBreak : Prop :=
  (∃ x y : List W, x.length = 8 ∧ y.length = 8 ∧ x ≠ y ∧ Hr x = Hr y) ∨
    (∃ x : List W, x.length = 8 ∧ Hr x = zero4)

/-- **A collision of the value commitment's hash**: two different messages with one 32-byte
`TurboSHAKE256` output under the domain byte `0x2A`. -/
def VcCollision : Prop :=
  ∃ x y : List UInt8, x ≠ y ∧ Dsig.Emit.turboShake256List x 0x2A 32 = Dsig.Emit.turboShake256List y 0x2A 32

theorem Hr_length (x : List W) : (Hr x).length = 4 := by
  simp [Hr, PanZk.Zkvm.SemVmLinks.spongeOutOf]

theorem hr_inj (hno : ¬ SpongeBreak) {x y : List W} (hx : x.length = 8) (hy : y.length = 8)
    (h : Hr x = Hr y) : x = y :=
  Classical.byContradiction fun hne => hno (Or.inl ⟨x, y, hx, hy, hne, h⟩)

theorem hr_nz (hno : ¬ SpongeBreak) {x : List W} (hx : x.length = 8) : Hr x ≠ zero4 :=
  fun h => hno (Or.inr ⟨x, hx, h⟩)

/-- One sponge step pins its two four-word halves. -/
theorem hr_pair (hno : ¬ SpongeBreak) {a b a' b' : List W} (ha : a.length = 4) (hb : b.length = 4)
    (ha' : a'.length = 4) (hb' : b'.length = 4) (h : Hr (a ++ b) = Hr (a' ++ b')) : a = a' ∧ b = b' :=
  List.append_inj (hr_inj hno (by simp [ha, hb]) (by simp [ha', hb']) h) (ha.trans ha'.symm)

/-! ## 2. Folds of the sponge pin their inputs -/

theorem foldl_append_one {α : Type} (step : List W → α → List W) (d : List W) (l : List α) (a : α) :
    (l ++ [a]).foldl step d = step (l.foldl step d) a := by
  simp [List.foldl_append]

theorem fold_length {α : Type} (g : List W → α → List W) :
    ∀ (l : List α) (d : List W), d.length = 4 → (l.foldl (fun d a => Hr (g d a)) d).length = 4
  | [], _, h => h
  | a :: l, d, _ => fold_length g l _ (Hr_length _)

/-- **Two folds of the sponge with one value fold the same inputs.** For a step `Hr (g d a)` whose
eight words `g d a` pin the digest before it and the input (`hg`, on inputs with `P`), two folds
from four zero words with one value have the same inputs, unless the sponge breaks. -/
theorem fold_pins {α : Type} (g : List W → α → List W) (P : α → Prop) (hno : ¬ SpongeBreak)
    (hlen : ∀ d a, d.length = 4 → P a → (g d a).length = 8)
    (hg : ∀ d d' a a', d.length = 4 → d'.length = 4 → P a → P a' → g d a = g d' a' → d = d' ∧ a = a') :
    ∀ (L L' : List α), (∀ a ∈ L, P a) → (∀ a ∈ L', P a) →
      L.reverse.foldl (fun d a => Hr (g d a)) zero4 = L'.reverse.foldl (fun d a => Hr (g d a)) zero4 →
      L = L'
  | [], [], _, _, _ => rfl
  | [], a' :: L', _, hP', h => by
    rw [List.reverse_cons, foldl_append_one] at h
    exact absurd h.symm (hr_nz hno (hlen _ _ (fold_length g _ _ rfl) (hP' a' List.mem_cons_self)))
  | a :: L, [], hP, _, h => by
    rw [List.reverse_cons, foldl_append_one] at h
    exact absurd h (hr_nz hno (hlen _ _ (fold_length g _ _ rfl) (hP a List.mem_cons_self)))
  | a :: L, a' :: L', hP, hP', h => by
    rw [List.reverse_cons, List.reverse_cons, foldl_append_one, foldl_append_one] at h
    have hd := fold_length g L.reverse zero4 rfl
    have hd' := fold_length g L'.reverse zero4 rfl
    have hpa := hP a List.mem_cons_self
    have hpa' := hP' a' List.mem_cons_self
    obtain ⟨he, ha⟩ := hg _ _ _ _ hd hd' hpa hpa' (hr_inj hno (hlen _ _ hd hpa) (hlen _ _ hd' hpa') h)
    rw [ha, fold_pins g P hno hlen hg L L' (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      (fun x hx => hP' x (List.mem_cons_of_mem _ hx)) he]

/-- `fold_pins` on folds in order. -/
theorem fold_pins' {α : Type} (g : List W → α → List W) (P : α → Prop) (hno : ¬ SpongeBreak)
    (hlen : ∀ d a, d.length = 4 → P a → (g d a).length = 8)
    (hg : ∀ d d' a a', d.length = 4 → d'.length = 4 → P a → P a' → g d a = g d' a' → d = d' ∧ a = a')
    (L L' : List α) (hP : ∀ a ∈ L, P a) (hP' : ∀ a ∈ L', P a)
    (h : L.foldl (fun d a => Hr (g d a)) zero4 = L'.foldl (fun d a => Hr (g d a)) zero4) : L = L' := by
  have := fold_pins g P hno hlen hg L.reverse L'.reverse (fun a ha => hP a (List.mem_reverse.mp ha))
    (fun a ha => hP' a (List.mem_reverse.mp ha)) (by rw [List.reverse_reverse, List.reverse_reverse]; exact h)
  exact List.reverse_inj.mp this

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

/-- The chunk chain pins its start and every chunk's words. -/
theorem chainChunks_pins (hno : ¬ SpongeBreak) (pad pad' : Bytes) :
    ∀ (k : Nat) (d d' : List W), d.length = 4 → d'.length = 4 →
      chainChunks Hr d pad k = chainChunks Hr d' pad' k →
      d = d' ∧ ∀ j < k, chunkWords (slice pad (64 * j) 64) = chunkWords (slice pad' (64 * j) 64)
  | 0, d, d', _, _, h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, d, d', hd, hd', h => by
    rw [chainChunks_succ, chainChunks_succ] at h
    have hw := chunkWords_length (slice pad (64 * k) 64)
    have hw' := chunkWords_length (slice pad' (64 * k) 64)
    obtain ⟨h1, h2⟩ := hr_pair hno (Hr_length _) (by simp [hw]) (Hr_length _) (by simp [hw']) h
    obtain ⟨h3, h4⟩ := hr_pair hno (chainChunks_length d hd pad k) (by simp [hw])
      (chainChunks_length d' hd' pad' k) (by simp [hw']) h1
    obtain ⟨hdd, hj⟩ := chainChunks_pins hno pad pad' k d d' hd hd' h3
    refine ⟨hdd, fun j hjk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
    · exact hj j hlt
    · rw [← List.take_append_drop 4 (chunkWords (slice pad (64 * j) 64)), h4, h2, List.take_append_drop]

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

/-- **One record step pins the digest before it and the record.** -/
theorem recIn_pins (hno : ¬ SpongeBreak) (d d' : List W) (r r' : Bytes) (hd : d.length = 4)
    (hd' : d'.length = 4) (hr : RecOk r) (hr' : RecOk r') (h : recIn d r = recIn d' r') : d = d' ∧ r = r' := by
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
  obtain ⟨hdd, hchunks⟩ := chainChunks_pins hno _ _ _ d d' hd hd' hc
  refine ⟨hdd, ?_⟩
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

/-- **The records' chain digest pins the records**, unless the sponge breaks. -/
theorem chainDigest_pins (hno : ¬ SpongeBreak) (recs recs' : List Bytes) (h : ∀ r ∈ recs, RecOk r)
    (h' : ∀ r ∈ recs', RecOk r) (he : chainDigest Hr zero4 recs = chainDigest Hr zero4 recs') : recs = recs' :=
  fold_pins' recIn RecOk hno (fun d r hd _ => recIn_length d hd r)
    (fun d d' r r' hd hd' hr hr' e => recIn_pins hno d d' r r' hd hd' hr hr' e) recs recs' h h' he

/-! ## 5. The layout's digest pins the layout -/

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

theorem layout_pins (hno : ¬ SpongeBreak) (bs bs' : List (List W)) (hb : ∀ b ∈ bs, b.length = 4)
    (hb' : ∀ b ∈ bs', b.length = 4) (h : Text.chainDigest zero4 bs = Text.chainDigest zero4 bs') : bs = bs' := by
  rw [textChain_eq, textChain_eq] at h
  exact fold_pins' (fun d b => d ++ b) (fun b => b.length = 4) hno (fun d b hd hb => by simp [hd, hb])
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

/-- What the verifier checks of the shape's revealed values: RFC 8259 numbers, byte
serializations, a 32-byte commitment. -/
def RespShape.Ok : RespShape → Prop
  | .modelApi vm vs c => vm.NumsOk ∧ vs.NumsOk ∧ ByteRange (ser vm) ∧ ByteRange (ser vs) ∧ c.length = 32 ∧
      ByteRange c
  | .json revs => ∀ r ∈ revs, JsonRevealOk r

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

/-- A shown value's commitment under the zero salt pins the value, unless TurboSHAKE256 collides. -/
theorem shown_pins (hvc : ¬ VcCollision) (salt v x : Bytes) (hsl : salt.length = 32) (hsb : ByteRange salt)
    (hv : ByteRange v) (hx : ByteRange x)
    (h : leWords4 (valueCommitBytes salt v) = leWords4 (valueCommitBytes zeroSalt x)) : salt = zeroSalt ∧ v = x := by
  have e := leWords4_inj _ _ (valueCommitBytes_length _ _) (valueCommitBytes_length _ _)
    (valueCommitBytes_range _ _) (valueCommitBytes_range _ _) h
  unfold valueCommitBytes at e
  have e2 := Run.ofU8_inj e
  have e3 : toU8 (salt ++ v) = toU8 (zeroSalt ++ x) :=
    Classical.byContradiction fun hne => hvc ⟨_, _, hne, e2⟩
  have hz : ByteRange zeroSalt := by intro y hy; simp [zeroSalt, List.mem_replicate] at hy; omega
  have e4 := Run.toU8_inj (Run.byteRange_append hsb hv) (Run.byteRange_append hz hx) e3
  exact List.append_inj e4 (by rw [hsl]; rfl)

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

/-- One step's words under a salt `z` and under the zero salt pin the step, unless TurboSHAKE256
collides. -/
theorem segWords_pins (hvc : ¬ VcCollision) (z : Bytes) (hzl : z.length = 32) (hzb : ByteRange z)
    (s s' : PathSeg) (hs : Resp.PathOk [s]) (hs' : Resp.PathOk [s'])
    (h : Resp.segWords z s = Resp.segWords zeroSalt s') : s = s' := by
  cases s with
  | key k =>
    cases s' with
    | key k' =>
      have h4 : leWords4 (valueCommitBytes z (esc k)) = leWords4 (valueCommitBytes zeroSalt (esc k')) :=
        List.append_cancel_left h
      obtain ⟨_, he⟩ := shown_pins hvc z _ _ hzl hzb hs.1 hs'.1 h4
      rw [esc_injective he]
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
      rw [e2]

/-- **A path's digest pins the path**, unless the sponge breaks or TurboSHAKE256 collides. -/
theorem pathDigest_pins (hno : ¬ SpongeBreak) (hvc : ¬ VcCollision) (z : Bytes) (hzl : z.length = 32)
    (hzb : ByteRange z) :
    ∀ (p p' : List PathSeg), Resp.PathOk p → Resp.PathOk p' →
      Resp.pathDigest Hr z p = Resp.pathDigest Hr zeroSalt p' → p = p'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h.symm (hr_nz hno (by simp [Hr_length, pathDigest_length]))
  | _ :: _, [], _, _, h => absurd h (hr_nz hno (by simp [Hr_length, pathDigest_length]))
  | s :: r, s' :: r', hp, hp', h => by
    simp only [Resp.pathDigest] at h
    obtain ⟨h1, h2⟩ := hr_pair hno (Hr_length _) (pathDigest_length _ _) (Hr_length _) (pathDigest_length _ _) h
    have hseg := hr_inj hno (segWords_length _ _) (segWords_length _ _) h1
    have hok : ∀ (s : PathSeg) (r : List PathSeg), Resp.PathOk (s :: r) → Resp.PathOk [s] ∧ Resp.PathOk r := by
      intro s r h
      cases s with
      | key k => exact ⟨⟨h.1, trivial⟩, h.2⟩
      | idx i => exact ⟨⟨h.1, trivial⟩, h.2⟩
    obtain ⟨hs, hr⟩ := hok s r hp
    obtain ⟨hs', hr'⟩ := hok s' r' hp'
    rw [segWords_pins hvc z hzl hzb s s' hs hs' hseg, pathDigest_pins hno hvc z hzl hzb r r' hr hr' h2]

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

/-- A salt for each reveal that has one, as a function of the reveal's position. -/
theorem salts_of {revs : List Reveal} (doc : JVal)
    (h : ∀ k (hk : k < revs.length), ∃ salt, RevealHolds realPrimitives doc salt (revs.get ⟨k, hk⟩)) :
    ∃ salts : Nat → Bytes, ∀ k (hk : k < revs.length), RevealHolds realPrimitives doc (salts k) (revs.get ⟨k, hk⟩) :=
  ⟨fun k => if hk : k < revs.length then Classical.choose (h k hk) else [], fun k hk => by
    simp only [hk, ↓reduceDIte]
    exact Classical.choose_spec (h k hk)⟩

/-- **The chain of a JSON document's reveals pins them**: when the book's chain of the items it
revealed of the document `doc` equals the verifier's chain of the public reveals, each public
reveal holds of `doc` with the salt of the item at its position, unless the sponge breaks or
TurboSHAKE256 collides. -/
theorem jsonReveals_hold (hno : ¬ SpongeBreak) (hvc : ¬ VcCollision) (doc : JVal) (hdoc : doc.NumsOk)
    (z : Bytes) (hzl : z.length = 32) (hzb : ByteRange z) :
    ∀ (revs : List Reveal) (items : List (List PathSeg × JVal × Bytes)), (∀ r ∈ revs, JsonRevealOk r) →
      (∀ it ∈ items, Resp.ItemOk doc it) → Resp.revChain Hr z items = jsonRevChain revs →
      ∀ k (hk : k < revs.length), ∃ salt, RevealHolds realPrimitives doc salt (revs.get ⟨k, hk⟩)
  | [], _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h, _, _ => absurd h (hr_nz hno (by simp [jsonRevDigest_length, jsonRevChain_length])).symm
  | r :: revs, (p, w, salt) :: items, hrevs, hitems, h, k, hk => by
    simp only [Resp.revChain, jsonRevChain] at h
    obtain ⟨h1, h2⟩ := hr_pair hno (Hr_length _) (revChain_length _ _) (jsonRevDigest_length _)
      (jsonRevChain_length _) h
    match k, hk with
    | k + 1, hk =>
      exact jsonReveals_hold hno hvc doc hdoc z hzl hzb revs items (fun r' hr' => hrevs r' (by simp [hr']))
        (fun it hit => hitems it (by simp [hit])) h2 k (by simpa using hk)
    | 0, _ =>
      obtain ⟨hat, hsl, hsb, hwb, hpok⟩ := hitems (p, w, salt) (by simp)
      have hw : w.NumsOk := Resp.at_numsOk p doc w hdoc hat
      have hr := hrevs r (by simp)
      show ∃ salt, RevealHolds realPrimitives doc salt r
      cases r with
      | shown p' v =>
        obtain ⟨hpok', hv, hvb⟩ := hr
        obtain ⟨hpd, hvw⟩ := hr_pair hno (pathDigest_length _ _) (leWords4_length _) (pathDigest_length _ _)
          (leWords4_length _) h1
        have hpp := pathDigest_pins hno hvc z hzl hzb p p' hpok hpok' hpd
        obtain ⟨_, hser⟩ := shown_pins hvc salt _ _ hsl hsb hwb hvb hvw
        have hwv := Resp.ser_injective hw hv hser
        refine ⟨salt, ?_⟩
        show doc.at? p' = some v
        rw [← hpp, hat, hwv]
      | committed p' c =>
        obtain ⟨hpok', hcl, hcb⟩ := hr
        obtain ⟨hpd, hvw⟩ := hr_pair hno (pathDigest_length _ _) (leWords4_length _) (pathDigest_length _ _)
          (leWords4_length _) h1
        have hpp := pathDigest_pins hno hvc z hzl hzb p p' hpok hpok' hpd
        have hc := leWords4_inj _ _ (valueCommitBytes_length _ _) hcl (valueCommitBytes_range _ _) hcb hvw
        exact ⟨salt, w, by rw [← hpp]; exact hat, hsl, hc⟩
      | shownFirst _ _ _ => exact hr.elim
      | committedText _ _ _ => exact hr.elim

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

/-- **What `call_body` establishes, with the root the verifier recomputes, is a witnessed call**,
for every shape: the shape region whose facts the run gives (`ModelFacts` or `JsonFacts`) is the
verifier's, since the two roots differ unless the sponge has a preimage of zero.
For every instance and every verifier-side data `d` that passes the verifier's checks
(`CallCheck.Ok`), a heap on which the tables hold and `call_body`'s facts hold of the advice `a`
and the returned record `ret` (`CallFacts`, from `callBook_sound` or, in a run, from each call of
`RunSound`), whose record holds the root the verifier recomputes, has a witness of
`Holds realPrimitives`, or the book's one-block sponge breaks, or TurboSHAKE256 collides. -/
theorem holds_of_facts (inst : CallInstance) (d : CallCheck) (hd : d.Ok inst) (mem : Heap) (a ret : BitVec 64)
    (hcall : Tables mem ∧ CallFacts mem a ret) (hroot : digestAt mem ret = d.root inst) :
    (∃ w, Holds realPrimitives inst w) ∨ SpongeBreak ∨ VcCollision := by
  obtain ⟨shape, bodyLens, credLens, sh, respCommit, spki, reqRecs, respRecs⟩ := d
  obtain ⟨hform, hrev, hshOk, hok, hviews, hnums, hkeys, hparse, hrel, hsuite, hlen1,
    hlen2, hspki, hsrv, hst, hsn, hreqC, hrespC, hrecs1, hrecs2⟩ := hd
  have hlen : sh.core.satsCommit.length = 32 ∧ sh.core.catsCommit.length = 32 := ⟨hlen1, hlen2⟩
  have hrecs : (∀ r ∈ reqRecs, RecOk r) ∧ ∀ r ∈ respRecs, RecOk r := ⟨hrecs1, hrecs2⟩
  simp only [CallCheck.root, CallCheck.pieces] at hroot
  simp only [CallCheck.pieces] at hok
  by_cases hno : SpongeBreak
  · exact Or.inr (Or.inl hno)
  by_cases hvc : VcCollision
  · exact Or.inr (Or.inr hvc)
  refine Or.inl ?_
  obtain ⟨⟨htab, htab2⟩, rr, rq, sp, hrr, hrq, hchk, hslen, hra, hshape, hret⟩ := hcall
  -- the root pins the directions' roots, the layout's digest and the shape's root
  rw [hret] at hroot
  unfold callRootWords at hroot
  obtain ⟨h1, hRW⟩ := hr_pair hno (Hr_length _) (digestAt_length _ _) (Hr_length _) (shape_root_length _) hroot
  obtain ⟨hD, hLay⟩ := hr_pair hno (Hr_length _) rfl (Hr_length _) (textChain_length _) h1
  obtain ⟨hDr, hDq⟩ := hr_pair hno rfl rfl (Hr_length _) (Hr_length _) hD
  -- the response direction
  obtain ⟨sr, recsR, hsr, hatR, happR, hdR⟩ := dir_facts mem _ _ _ hrr
  rw [hdR] at hDr
  obtain ⟨hKr, hCDr⟩ := hr_pair hno (by simp) (chainDigest_length _) (leWords4_length _)
    (chainDigest_length _) hDr
  have hRecsR : recsR = respRecs := chainDigest_pins hno _ _ (recordsAt_ok mem _ _ hatR) hrecs.2 hCDr
  have hsatsEq : sh.core.satsCommit = PqTlsn.Spec.Wire.satsCommitment (toU8 sr) := by
    rw [satsCommitment_eq sr hsr.1]
    exact (commit_of_words "pqtlsn/sats" sr _ hlen.1 hKr).symm
  -- the request direction
  obtain ⟨sq, recsQ, hsq, hatQ, happQ, hdQ⟩ := dir_facts mem _ _ _ hrq
  rw [hdQ] at hDq
  obtain ⟨hKq, hCDq⟩ := hr_pair hno (by simp) (chainDigest_length _) (leWords4_length _)
    (chainDigest_length _) hDq
  have hRecsQ : recsQ = reqRecs := chainDigest_pins hno _ _ (recordsAt_ok mem _ _ hatQ) hrecs.1 hCDq
  have hcatsEq : sh.core.catsCommit = PqTlsn.Spec.Wire.catsCommitment (toU8 sq) := by
    rw [catsCommitment_eq sq hsq.1]
    exact (commit_of_words "pqtlsn/cats" sq _ hlen.2 hKq).symm
  -- the layout, and the request it checked
  have hdl := hashChain_real _ _ _ rfl (layoutBlocksAt_lengths mem _) hchk.2.2.2.2.2
  have hlay := layout_pins hno _ _ (layoutBlocksAt_lengths mem _) (layoutBlocks_lengths _ _) (hdl.symm.trans hLay)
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
    rcases hshape with hm | hj
    · obtain ⟨hent, _, _, hsw⟩ := hm
      rw [hsw] at hRW
      cases shape with
      | json revs =>
        exfalso
        simp only [RespShape.root] at hRW
        unfold jsonRootOf revealWords at hRW
        obtain ⟨h0, _⟩ := hr_pair hno (Hr_length _) rfl rfl (Hr_length _) hRW
        exact hr_nz hno (by simp [shownWords, leWords4_length]) h0
      | modelApi vm vs c =>
        obtain ⟨hvm, hvs, hvmb, hvsb, hc, hcr⟩ := hshOk
        simp only [RespShape.root] at hRW
        unfold revealWords at hRW
        obtain ⟨hR1, hR2⟩ := hr_pair hno (Hr_length _) rfl (Hr_length _) (leWords4_length _) hRW
        unfold shownWords at hR1
        obtain ⟨hS1, hS2⟩ := hr_pair hno (leWords4_length _) (leWords4_length _) (leWords4_length _)
          (leWords4_length _) hR1
        obtain ⟨_, hsm⟩ := shown_pins hvc _ _ _ (streamBytes_length _ _ _ _) (streamBytes_byteRange _ _ _ _)
          (streamBytes_byteRange _ _ _ _) hvmb hS1
        obtain ⟨_, hss⟩ := shown_pins hvc _ _ _ (streamBytes_length _ _ _ _) (streamBytes_byteRange _ _ _ _)
          (streamBytes_byteRange _ _ _ _) hvsb hS2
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
    · obtain ⟨hent, hrevF⟩ := hj
      obtain ⟨resp, hread, hst200, doc, hnum, hview, htree⟩ := hent htab htab2
      obtain ⟨items, hitems, hsw⟩ := hrevF doc htree
      rw [hsw] at hRW
      cases shape with
      | modelApi vm vs c =>
        exfalso
        simp only [RespShape.root] at hRW
        unfold jsonRootOf at hRW
        obtain ⟨h0, _⟩ := hr_pair hno rfl (Hr_length _) (Hr_length _) (leWords4_length _) hRW
        exact hr_nz hno (by simp [leWords4_length]) h0.symm
      | json revs =>
        simp only [RespShape.root] at hRW
        unfold jsonRootOf at hRW
        obtain ⟨_, hR1⟩ := hr_pair hno rfl (Hr_length _) rfl (Hr_length _) hRW
        obtain ⟨_, hR2⟩ := hr_pair hno rfl (revChain_length _ _) rfl (jsonRevChain_length _) hR1
        have hholds := jsonReveals_hold hno hvc doc hnum _ (streamBytes_length _ _ _ _)
          (streamBytes_byteRange _ _ _ _) revs items hshOk hitems hR2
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
witnessed-call relation `Holds realPrimitives`; or the book's one-block sponge breaks, or
TurboSHAKE256 collides.

Who discharges the hypotheses (the anchor gate is the theorem `callBook_anchors`): `hd`, the
verifier on public data
(`CallCheck.Ok` lists them);
`hsem` over `realSponge`, `SemVmLinkChecks.trace_sound_real` for an accepted proof of `callBook`;
`hentry`, `hcarry`, `hok0`, `hroot`, the statement's entry region, carry, outcome and settled root
(the record the root call returned, `rootMode := .arenaHashPtr`), compared by
`witnessed_call::check_call_statement`. -/
theorem call_holds (inst : CallInstance) (d : CallCheck) (hd : d.Ok inst) (mem : Heap) (rec : SRec)
    (hsem : BookSem callBook mem realSponge rec) (hentry : rec.region = BitVec.ofNat 64 ridCall)
    (hcarry : rec.carry = []) (hok0 : rec.status = 0#64) (hroot : digestAt mem rec.ret = d.root inst) :
    (∃ w, Holds realPrimitives inst w) ∨ SpongeBreak ∨ VcCollision :=
  holds_of_facts inst d hd mem rec.arg0 rec.ret (callBook_sound mem rec hsem hentry hcarry hok0) hroot

end PanZk.WitnessedCall.Call


#assert_std_axioms PanZk.WitnessedCall.Call.call_holds PanZk.WitnessedCall.Call.holds_of_facts PanZk.WitnessedCall.Call.chainDigest_pins
  PanZk.WitnessedCall.Call.callRootWords_modelApi
  PanZk.WitnessedCall.Call.layout_pins PanZk.WitnessedCall.Call.fold_pins
  PanZk.WitnessedCall.Call.pathDigest_pins PanZk.WitnessedCall.Call.jsonReveals_hold
