import PanZk.Zkvm.CyclePayment
import PanZk.Solana.Account

/-!
# SPL Token Transfer as word rows

The rows a recursive cycle registers for one Transfer of the SPL Token
program, and what every satisfying trace says. This module does not import
trjitt, so the emitter that writes the rows needs nothing from the sBPF
semantics. `SolanaLift.Transfer` joins these rows to trjitt's lifted relation
and so to `Sbpf.runFuel` on the mainnet program.

An account image is 31 words: lamports, 21 data words (165 bytes, the last
word holding five), the executable flag, the owning program, the address.
The words of a step:

* 0 to 30 and 31 to 61: the source and destination images before;
* 62: the amount; 63 to 66: the authority's address; 67: its data length;
* 68 to 71: the constant one and three solved helpers;
* 72 to 102 and 103 to 133: the two images after;
* 134 and 135: solved helpers for the lamport bounds.

`tokenRows_sound` gives `Token` for every satisfying trace. `relation_moves`
and `relation_effect` state the step in terms of its ports: the arithmetic
on the balances, and the transaction's `PanZk.Solana.Effect`, which is the
statement the block level consumes.
-/

namespace SolanaLift

abbrev Word := BitVec 64

namespace Transfer
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Solana
open PanZk.Zkvm.CyclePayment (addRows addRows_iff)

set_option autoImplicit false
set_option maxRecDepth 48000

scoped notation "srcW" => (0 : Nat)
scoped notation "dstW" => (31 : Nat)
scoped notation "amountW" => (62 : Nat)
scoped notation "authW" => (63 : Nat)
scoped notation "authLenW" => (67 : Nat)
scoped notation "oneW" => (68 : Nat)
scoped notation "srcOutW" => (72 : Nat)
scoped notation "dstOutW" => (103 : Nat)

private def wd (i : Nat) : WordLin := WordLin.word i
private def sl (i : Nat) : WordLin := WordLin.shift i (.sll 1)

private theorem eval_sll (v : Word) : (ShiftOp.sll 1).eval v = v <<< 1 := rfl
private theorem eval_srl32 (v : Word) : (ShiftOp.srl 32).eval v = v >>> 32 := rfl

private theorem shl_xor (a b : Word) : (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
  cases decide (i < 64) <;> cases decide (i < 1) <;> simp

/-- `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, base58-decoded. -/
def programId : Bytes :=
  [0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac,
   0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9]

/-- Little-endian word `i` of a byte string. -/
def leWord (b : Bytes) (i : Nat) : Word :=
  BitVec.ofNat 64 ((List.range 8).foldr (fun k acc => acc * 256 + (b.getD (8 * i + k) 0).toNat) 0)

def programWord (i : Nat) : Word := leWord programId i

/-- `s = x + y` modulo 2^64: the one-row addition of the region compiler. The
    binary's credit is this addition, with no overflow branch on this path. -/
def wrapAdd (x y s : Nat) : WordAndRow :=
  ⟨(sl y).xor (sl s), (sl x).xor (sl s),
    (((sl x).xor (sl y)).xor (sl s)).xor (((wd x).xor (wd y)).xor (wd s))⟩

theorem wrapAdd_sound {x y s : Nat} {w : Nat → Word} (h : (wrapAdd x y s).Sat w) :
    w s = w x + w y := by
  apply add64_sound
  simp only [wrapAdd, WordAndRow.Sat, sl, wd, WordLin.eval_xor, WordLin.eval_shift,
    WordLin.eval_word, eval_sll] at h
  unfold Add64Eq
  simpa only [shl_xor, BitVec.xor_assoc] using h

/-- Every image word except the balance is carried over. -/
def frameRows (out pre : Nat) : List WordAndRow :=
  ((List.range 31).filter (· ≠ 9)).map fun j => WordAndRow.eqLin (wd (out + j)) (wd (pre + j))

/-- Image `o` is a live, non-executable data account of 165 bytes owned by the
    token program, whose last data word holds only five bytes. `one` is the
    word holding the constant one and `helper` a solved word for the lamport
    bound. -/
def imageRows (one o helper : Nat) : List WordAndRow :=
  addRows helper one o ++
  [WordAndRow.eqLin (wd (o + 22)) (WordLin.const 0#64),
   ⟨wd (o + 21), WordLin.const 0xffffff0000000000#64, WordLin.const 0#64⟩] ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (o + 23 + i)) (WordLin.const (programWord i)))

def tokenRows : List WordAndRow :=
  [WordAndRow.eqLin (wd oneW) (WordLin.const 1#64)] ++
  addRows 69 oneW amountW ++
  [WordAndRow.eqLin (wd 70) ((wd authLenW).xor (WordLin.const 355#64))] ++
  addRows 71 oneW 70 ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (srcW + 1 + i)) (wd (dstW + 1 + i))) ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (srcW + 5 + i)) (wd (authW + i))) ++
  [⟨WordLin.shift (srcW + 14) (.srl 32), WordLin.const 0xffff#64, WordLin.const 1#64⟩,
   ⟨WordLin.shift (dstW + 14) (.srl 32), WordLin.const 0xff#64, WordLin.const 1#64⟩,
   ⟨wd (srcW + 10), WordLin.const 0xff#64, WordLin.const 0#64⟩] ++
  imageRows oneW srcW 134 ++ imageRows oneW dstW 135 ++
  addRows (srcOutW + 9) amountW (srcW + 9) ++
  [wrapAdd (dstW + 9) amountW (dstOutW + 9)] ++
  frameRows srcOutW srcW ++ frameRows dstOutW dstW

/-- What the rows say of image `o`. -/
structure Image (w : Nat → Word) (o : Nat) : Prop where
  live : 1 ≤ (w o).toNat
  data : w (o + 22) = 0#64
  tail : w (o + 21) &&& 0xffffff0000000000#64 = 0#64
  program : ∀ i, i < 4 → w (o + 23 + i) = programWord i

/-- What a satisfying trace says about the two token accounts and the
    instruction, as equations between words and unsigned integers. -/
structure Token (w : Nat → Word) : Prop where
  /-- The amount is not zero. -/
  positive : 1 ≤ (w amountW).toNat
  /-- The authority is not a 355-byte multisignature account. -/
  ordinary : w authLenW ≠ 355#64
  /-- Both accounts hold the same mint. -/
  mint : ∀ i, i < 4 → w (srcW + 1 + i) = w (dstW + 1 + i)
  /-- The source's owner field is the authority's address. -/
  owner : ∀ i, i < 4 → w (srcW + 5 + i) = w (authW + i)
  /-- Source state byte 1 (initialized, not frozen) and native tag byte 0. -/
  srcState : (w (srcW + 14) >>> 32) &&& 0xffff#64 = 1#64
  /-- Destination state byte 1. -/
  dstState : (w (dstW + 14) >>> 32) &&& 0xff#64 = 1#64
  /-- Source delegate tag byte 0. -/
  noDelegate : w (srcW + 10) &&& 0xff#64 = 0#64
  /-- Both are live data accounts of the token program. The program never
      reads these words. The runtime requires the owner of any account whose
      data a program changes to be that program. -/
  srcImage : Image w srcW
  dstImage : Image w dstW
  /-- The debit, with sufficient funds. -/
  debit : (w (srcOutW + 9)).toNat + (w amountW).toNat = (w (srcW + 9)).toNat
  /-- The credit, modulo 2^64 as the binary computes it. -/
  credit : w (dstOutW + 9) = w (dstW + 9) + w amountW
  srcFrame : ∀ j, j < 31 → j ≠ 9 → w (srcOutW + j) = w (srcW + j)
  dstFrame : ∀ j, j < 31 → j ≠ 9 → w (dstOutW + j) = w (dstW + j)

theorem forall_range_map {n : Nat} {f : Nat → WordAndRow} {w : Nat → Word} :
    (∀ r ∈ (List.range n).map f, r.Sat w) ↔ ∀ i, i < n → (f i).Sat w := by
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem frameRows_iff {out pre : Nat} {w : Nat → Word} :
    (∀ r ∈ frameRows out pre, r.Sat w) ↔ ∀ j, j < 31 → j ≠ 9 → w (out + j) = w (pre + j) := by
  unfold frameRows
  constructor
  · intro h j lt ne
    have := h _ (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 lt, by simpa using ne⟩, rfl⟩)
    simpa only [WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word] using this
  · intro h r mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mem
    obtain ⟨lt, ne⟩ := List.mem_filter.1 hj
    simp only [WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word]
    exact h j (List.mem_range.1 lt) (by simpa using ne)

theorem imageRows_sound {one o helper : Nat} {w : Nat → Word} (unit : w one = 1#64)
    (h : ∀ r ∈ imageRows one o helper, r.Sat w) : Image w o := by
  simp only [imageRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, forall_range_map, addRows_iff,
    WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word, WordLin.eval_const] at h
  obtain ⟨⟨live, exec, tail⟩, program⟩ := h
  rw [WordAndRow.sat_iff] at tail
  simp only [WordLin.eval_const, WordLin.eval_word] at tail
  have u : (w one).toNat = 1 := by rw [unit]; rfl
  exact ⟨by omega, exec, tail, program⟩

/-- **Every satisfying trace is a Token transfer.** -/
theorem tokenRows_sound {w : Nat → Word} (h : ∀ r ∈ tokenRows, r.Sat w) : Token w := by
  simp only [tokenRows, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, forall_range_map, frameRows_iff,
    addRows_iff, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_xor] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨one, pos⟩, z⟩, nz⟩, mint⟩, owner⟩, ⟨s, d, del⟩⟩, si⟩, di⟩, debit⟩,
    credit⟩, sf⟩, df⟩ := h
  rw [WordAndRow.sat_iff] at s d del
  simp only [WordLin.eval_shift, WordLin.eval_const, WordLin.eval_word, eval_srl32] at s d del
  have unit : (w oneW).toNat = 1 := by rw [one]; rfl
  refine ⟨by omega, ?_, mint, owner, s, d, del, imageRows_sound one si, imageRows_sound one di,
    by omega, wrapAdd_sound credit, sf, df⟩
  intro eq
  rw [eq] at z
  have zero : (w 70).toNat = 0 := by rw [z]; rfl
  omega

#assert_std_axioms wrapAdd_sound tokenRows_sound

/-! ## The registered step -/

/-- The registered Transfer step. Inputs: 62 state words and 6 published
    words. Outputs: the 62 state words after the transfer. -/
def transferStep : WordCircuit :=
  { numWords := 136, inputWords := 68, outputOffset := 72, outputWords := 62,
    andRows := tokenRows, mulRows := [] }

/-- The ports `Program::from_lean_wprg` derives from the header. -/
def ports : Ports :=
  ⟨List.range 62, (List.range 62).map (· + 72), [62, 63, 64, 65, 66, 67], []⟩

/-- Word `i` of a list of state words. -/
def at! (s : List Word) (i : Nat) : Word := s.getD i 0

theorem getD_range_map (w : Nat → Word) (f : Nat → Nat) (m i : Nat) (hi : i < m) :
    (((List.range m).map f).map w).getD i 0 = w (f i) := by
  simp [List.getD, hi]

theorem stateIn_at (w : Nat → Word) (i : Nat) (hi : i < 62) :
    at! (ports.stateIn.map w) i = w i := by
  simpa [ports, at!] using getD_range_map w id 62 i hi

theorem stateOut_at (w : Nat → Word) (i : Nat) (hi : i < 62) :
    at! (ports.stateOut.map w) i = w (72 + i) := by
  rw [at!, show ports.stateOut = (List.range 62).map (· + 72) from rfl,
    getD_range_map w (· + 72) 62 i hi, Nat.add_comm]

theorem pub_at (w : Nat → Word) (i : Nat) (hi : i < 6) :
    at! (ports.pub.map w) i = w (62 + i) := by
  unfold at! ports
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Source balance (data word 8 of image 0) and destination balance (image 31). -/
def sourceBalance (s : List Word) : Nat := (at! s 9).toNat
def destinationBalance (s : List Word) : Word := at! s 40

/-- The arithmetic of a step on its ports alone: the source loses the
    published amount without wrapping, the destination gains it modulo 2^64,
    and every other state word is unchanged. -/
theorem relation_moves {s x t : List Word} (rel : Relation transferStep ports s x t) :
    sourceBalance t + (at! x 0).toNat = sourceBalance s ∧
    destinationBalance t = destinationBalance s + at! x 0 ∧
    1 ≤ (at! x 0).toNat ∧
    ∀ j, j < 62 → j ≠ 9 → j ≠ 40 → at! t j = at! s j := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := tokenRows_sound sat.1
  have amount : at! (ports.pub.map w) 0 = w 62 := pub_at w 0 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sourceBalance
    rw [stateIn_at w 9 (by decide), stateOut_at w 9 (by decide), amount]
    exact tok.debit
  · unfold destinationBalance
    rw [stateIn_at w 40 (by decide), stateOut_at w 40 (by decide), amount]
    exact tok.credit
  · rw [amount]
    exact tok.positive
  · intro j lt ns nd
    rw [stateIn_at w j lt, stateOut_at w j lt]
    by_cases low : j < 31
    · have := tok.srcFrame j low ns
      rwa [Nat.zero_add] at this
    · have := tok.dstFrame (j - 31) (by omega) (by omega)
      rw [show 103 + (j - 31) = 72 + j by omega, show 31 + (j - 31) = j by omega] at this
      exact this

/-! ## The step as account changes

The bytes of an image are the little-endian bytes of its words, in the order
Agave serializes them: this is what `PanZk.Solana.image` hashes into the
lattice. -/

def wordBytes (x : Word) : Bytes := leBytes 8 x.toNat

/-- The little-endian bytes of `n` words from `a`. -/
def wordsBytes (w : Nat → Word) (a n : Nat) : Bytes :=
  (List.range n).flatMap fun i => wordBytes (w (a + i))

theorem wordsBytes_length (w : Nat → Word) (a n : Nat) : (wordsBytes w a n).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordsBytes, List.range_succ, List.flatMap_append, List.length_append, ← wordsBytes, ih]
    simp [wordBytes]
    omega

theorem wordsBytes_congr {w v : Nat → Word} {a b n : Nat} (h : ∀ i, i < n → w (a + i) = v (b + i)) :
    wordsBytes w a n = wordsBytes v b n := by
  unfold wordsBytes List.flatMap
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.1 hi)]

def imageKey (w : Nat → Word) (o : Nat) : Bytes := wordsBytes w (o + 27) 4

/-- The 165 data bytes: eight words, the balance word, twelve words, five bytes. -/
def imageData (w : Nat → Word) (o : Nat) : Bytes :=
  wordsBytes w (o + 1) 8 ++ wordBytes (w (o + 9)) ++ wordsBytes w (o + 10) 11 ++
    leBytes 5 (w (o + 21)).toNat

def imageAccount (w : Nat → Word) (o : Nat) : Account where
  lamports := ⟨w o⟩
  data := imageData w o
  executable := w (o + 22) != 0#64
  owner := wordsBytes w (o + 23) 4

theorem imageData_length (w : Nat → Word) (o : Nat) : (imageData w o).length = 165 := by
  simp [imageData, wordsBytes_length, wordBytes]

/-- Equal data means equal balance words. -/
theorem balance_of_data {w v : Nat → Word} {o p : Nat} (h : imageData w o = imageData v p) :
    w (o + 9) = v (p + 9) := by
  unfold imageData at h
  have l8 := wordsBytes_length w (o + 1) 8
  have l8' := wordsBytes_length v (p + 1) 8
  simp only [List.append_assoc] at h
  obtain ⟨_, rest⟩ := List.append_inj h (l8.trans l8'.symm)
  obtain ⟨bal, _⟩ := List.append_inj rest (by simp [wordBytes])
  apply BitVec.eq_of_toNat_eq
  exact leBytes_injective 8 _ _ (w (o + 9)).isLt (v (p + 9)).isLt bal

/-- The change a step makes at image `o`: the address of the account before,
    and the account before and after. -/
def change (s t : List Word) (o : Nat) : Change :=
  ⟨imageKey (at! s) o, some (imageAccount (at! s) o), some (imageAccount (at! t) o)⟩

/-- **The statement a Transfer leaf gives the block level**: the source
    change, then the destination change. -/
def effect (s t : List Word) : Effect := ⟨[change s t srcW, change s t dstW]⟩

theorem Image.wf {w : Nat → Word} {o : Nat} (img : Image w o) : (imageAccount w o).WF where
  live := img.live
  owner := by simp [imageAccount, wordsBytes_length]
  data := by rw [show (imageAccount w o).data = imageData w o from rfl, imageData_length]; decide

/-- An image's address and every field but the balance are those of the
    image it was carried from. -/
theorem carried {w : Nat → Word} {o p : Nat} (frame : ∀ j, j < 31 → j ≠ 9 → w (p + j) = w (o + j)) :
    imageKey w p = imageKey w o ∧ (imageAccount w p).owner = (imageAccount w o).owner ∧
      (imageAccount w p).lamports = (imageAccount w o).lamports ∧
      (imageAccount w p).executable = (imageAccount w o).executable := by
  have words : ∀ a n, a + n ≤ 31 → 9 < a →
      wordsBytes w (p + a) n = wordsBytes w (o + a) n := fun a n hn ha =>
    wordsBytes_congr fun i hi => by
      have := frame (a + i) (by omega) (by omega)
      rw [show p + a + i = p + (a + i) by omega, show o + a + i = o + (a + i) by omega, this]
  refine ⟨words 27 4 (by decide) (by decide), words 23 4 (by decide) (by decide), ?_, ?_⟩
  · show (⟨w p⟩ : UInt64) = ⟨w o⟩
    have := frame 0 (by decide) (by decide)
    simp only [Nat.add_zero] at this
    rw [this]
  · show (w (p + 22) != 0#64) = (w (o + 22) != 0#64)
    rw [frame 22 (by decide) (by decide)]

/-- **Every step of the registered relation is this effect**: two changes,
    each a well-formed change of one address (the account before and after
    are live and differ), the account after keeping the address, owner,
    lamports and executable flag. -/
theorem relation_effect {s x t : List Word} (rel : Relation transferStep ports s x t) :
    (∀ c ∈ (effect s t).changes, c.WF) ∧
    imageKey (at! t) srcW = imageKey (at! s) srcW ∧ imageKey (at! t) dstW = imageKey (at! s) dstW := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := tokenRows_sound sat.1
  -- The step's lists are the trace at shifted positions.
  have pre : ∀ i, i < 62 → at! (ports.stateIn.map w) i = w i := stateIn_at w
  have post : ∀ i, i < 62 → at! (ports.stateOut.map w) i = w (72 + i) := stateOut_at w
  let S := at! (ports.stateIn.map w)
  let T := at! (ports.stateOut.map w)
  have srcImg : Image S 0 := ⟨by rw [show S 0 = w 0 from pre 0 (by decide)]; exact tok.srcImage.live,
    by rw [show S (0 + 22) = w 22 from pre 22 (by decide)]; exact tok.srcImage.data,
    by rw [show S (0 + 21) = w 21 from pre 21 (by decide)]; exact tok.srcImage.tail,
    fun i hi => by rw [show S (0 + 23 + i) = w (23 + i) from pre _ (by omega)]
                   simpa using tok.srcImage.program i hi⟩
  have dstImg : Image S 31 := ⟨by rw [show S 31 = w 31 from pre 31 (by decide)]; exact tok.dstImage.live,
    by rw [show S (31 + 22) = w 53 from pre 53 (by decide)]; exact tok.dstImage.data,
    by rw [show S (31 + 21) = w 52 from pre 52 (by decide)]; exact tok.dstImage.tail,
    fun i hi => by rw [show S (31 + 23 + i) = w (31 + 23 + i) from pre _ (by omega)]
                   exact tok.dstImage.program i hi⟩
  have srcFrame : ∀ j, j < 31 → j ≠ 9 → T (0 + j) = S (0 + j) := fun j hj ne => by
    show at! _ _ = at! _ _
    rw [post _ (by omega), pre _ (by omega)]
    have := tok.srcFrame j hj ne
    simpa only [Nat.zero_add] using this
  have dstFrame : ∀ j, j < 31 → j ≠ 9 → T (31 + j) = S (31 + j) := fun j hj ne => by
    show at! _ _ = at! _ _
    rw [post _ (by omega), pre _ (by omega), show 72 + (31 + j) = 103 + j by omega]
    exact tok.dstFrame j hj ne
  -- The images after are carried from the images before, except the balance.
  have carry : ∀ {o : Nat}, Image S o → (∀ j, j < 31 → j ≠ 9 → T (o + j) = S (o + j)) →
      Image T o := fun {o} img fr => ⟨by rw [show T o = S o by simpa using fr 0 (by decide) (by decide)]; exact img.live,
    by rw [fr 22 (by decide) (by decide)]; exact img.data,
    by rw [fr 21 (by decide) (by decide)]; exact img.tail,
    fun i hi => by
      rw [show o + 23 + i = o + (23 + i) by omega, fr (23 + i) (by omega) (by omega),
        show o + (23 + i) = o + 23 + i by omega]
      exact img.program i hi⟩
  -- Merging the two statements of `carried` into the key equations.
  have keys : ∀ {o : Nat}, (∀ j, j < 31 → j ≠ 9 → T (o + j) = S (o + j)) →
      imageKey T o = imageKey S o := fun {o} fr =>
    wordsBytes_congr fun i hi => by
      have := fr (27 + i) (by omega) (by omega)
      rw [show o + 27 + i = o + (27 + i) by omega, this]
  -- The balances differ.
  have srcMoved : T (0 + 9) ≠ S (0 + 9) := by
    show at! _ _ ≠ at! _ _
    rw [post 9 (by decide), pre 9 (by decide)]
    intro eq
    have d : (w 81).toNat + (w 62).toNat = (w 9).toNat := tok.debit
    have pos : 1 ≤ (w 62).toNat := tok.positive
    have e : w 81 = w 9 := eq
    rw [e] at d
    omega
  have dstMoved : T (31 + 9) ≠ S (31 + 9) := by
    show at! _ _ ≠ at! _ _
    rw [post 40 (by decide), pre 40 (by decide)]
    intro eq
    have credit := tok.credit
    have pos := tok.positive
    have lt := (w amountW).isLt
    rw [show dstOutW + 9 = 72 + 40 from rfl, eq] at credit
    have := congrArg BitVec.toNat credit
    rw [BitVec.toNat_add] at this
    have lw := (w (dstW + 9)).isLt
    change (w 40).toNat = ((w 40).toNat + (w 62).toNat) % 18446744073709551616 at this
    change 1 ≤ (w 62).toNat at pos
    change (w 62).toNat < 18446744073709551616 at lt
    change (w 40).toNat < 18446744073709551616 at lw
    omega
  have wf : ∀ {o : Nat}, Image S o → (∀ j, j < 31 → j ≠ 9 → T (o + j) = S (o + j)) →
      T (o + 9) ≠ S (o + 9) → (change (ports.stateIn.map w) (ports.stateOut.map w) o).WF :=
    fun {o} img fr moved => {
      key := by simp [change, imageKey, wordsBytes_length]
      changed := by
        intro eq
        simp only [change, Option.some.injEq] at eq
        exact moved (balance_of_data (congrArg Account.data eq)).symm
      old := fun a ha => by
        simp only [change, Option.some.injEq] at ha
        exact ha ▸ img.wf
      new := fun a ha => by
        simp only [change, Option.some.injEq] at ha
        exact ha ▸ (carry img fr).wf }
  refine ⟨?_, keys srcFrame, keys dstFrame⟩
  intro c hc
  simp only [effect, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact wf srcImg srcFrame srcMoved
  · exact wf dstImg dstFrame dstMoved

#assert_std_axioms relation_moves relation_effect

/-! ## Every transfer the program makes is a step of the rows -/

theorem wrapAdd_complete {x y s : Nat} {w : Nat → Word} (h : w s = w x + w y) :
    (wrapAdd x y s).Sat w := by
  have c := add64_complete (w x) (w y)
  rw [← h] at c
  unfold Add64Eq at c
  simp only [wrapAdd, WordAndRow.Sat, sl, wd, WordLin.eval_xor, WordLin.eval_shift,
    WordLin.eval_word, eval_sll]
  simpa only [shl_xor, BitVec.xor_assoc] using c

theorem imageRows_complete {one o helper : Nat} {w : Nat → Word} (unit : w one = 1#64)
    (img : Image w o) (bound : (w o).toNat = (w helper).toNat + 1) :
    ∀ r ∈ imageRows one o helper, r.Sat w := by
  simp only [imageRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, forall_range_map, addRows_iff,
    WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word, WordLin.eval_const]
  have u : (w one).toNat = 1 := by rw [unit]; rfl
  refine ⟨⟨by omega, img.data, ?_⟩, img.program⟩
  rw [WordAndRow.sat_iff]
  simp only [WordLin.eval_const, WordLin.eval_word]
  exact img.tail

/-- **Every Token transfer is a satisfying trace**, with the solved words:
    the constant one, the amount less one, the authority's length XOR 355 and
    that less one, and each image's lamports less one. The converse of
    `tokenRows_sound`. -/
theorem tokenRows_complete {w : Nat → Word} (tok : Token w) (one : w oneW = 1#64)
    (h69 : (w amountW).toNat = (w 69).toNat + 1) (h70 : w 70 = w authLenW ^^^ 355#64)
    (h71 : (w 70).toNat = (w 71).toNat + 1) (h134 : (w srcW).toNat = (w 134).toNat + 1)
    (h135 : (w dstW).toNat = (w 135).toNat + 1) : ∀ r ∈ tokenRows, r.Sat w := by
  simp only [tokenRows, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, forall_range_map, frameRows_iff,
    addRows_iff, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_xor]
  have u : (w oneW).toNat = 1 := by rw [one]; rfl
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨one, by omega⟩, h70⟩, by omega⟩, tok.mint⟩, tok.owner⟩, ⟨?_, ?_, ?_⟩⟩,
    imageRows_complete one tok.srcImage h134⟩, imageRows_complete one tok.dstImage h135⟩,
    by have := tok.debit; omega⟩, wrapAdd_complete tok.credit⟩, tok.srcFrame⟩, tok.dstFrame⟩
  · rw [WordAndRow.sat_iff]
    simp only [WordLin.eval_shift, WordLin.eval_const, eval_srl32]
    rw [tok.srcState]
  · rw [WordAndRow.sat_iff]
    simp only [WordLin.eval_shift, WordLin.eval_const, eval_srl32]
    rw [tok.dstState]
  · rw [WordAndRow.sat_iff]
    simp only [WordLin.eval_const, WordLin.eval_word]
    rw [tok.noDelegate]

/-- What the Transfer path asks of a step's given words `v` (the 62 state
    words, then the six published ones): a positive amount the source holds,
    an authority that is not a multisignature account, both accounts of one
    mint and initialized, the source owned by the authority with no
    delegate and not native, and both images live data accounts of the token
    program. -/
structure Accepts (v : Nat → Word) : Prop where
  positive : 1 ≤ (v amountW).toNat
  ordinary : v authLenW ≠ 355#64
  mint : ∀ i, i < 4 → v (srcW + 1 + i) = v (dstW + 1 + i)
  owner : ∀ i, i < 4 → v (srcW + 5 + i) = v (authW + i)
  srcState : (v (srcW + 14) >>> 32) &&& 0xffff#64 = 1#64
  dstState : (v (dstW + 14) >>> 32) &&& 0xff#64 = 1#64
  noDelegate : v (srcW + 10) &&& 0xff#64 = 0#64
  srcImage : Image v srcW
  dstImage : Image v dstW
  funds : (v amountW).toNat ≤ (v (srcW + 9)).toNat

/-- The given words of a step: the state, then the published words. -/
def given (s x : List Word) (i : Nat) : Word := if i < 62 then at! s i else at! x (i - 62)

/-- The state after the step: the source debited, the destination credited
    modulo 2^64, every other word kept. -/
def stepOut (s x : List Word) (j : Nat) : Word :=
  if j = 9 then at! s 9 - at! x 0 else if j = 40 then at! s 40 + at! x 0 else at! s j

/-- The trace of a step: the given words, the solved words, the state after. -/
def trace (s x : List Word) (i : Nat) : Word :=
  if i < 68 then given s x i
  else if i = 68 then 1#64
  else if i = 69 then at! x 0 - 1#64
  else if i = 70 then at! x 5 ^^^ 355#64
  else if i = 71 then (at! x 5 ^^^ 355#64) - 1#64
  else if i < 134 then stepOut s x (i - 72)
  else if i = 134 then at! s 0 - 1#64
  else at! s 31 - 1#64

theorem sub_one_toNat {a : Word} (h : 1 ≤ a.toNat) : a.toNat = (a - 1#64).toNat + 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  show a.toNat = a.toNat - 1 + 1
  omega

theorem range_map_at (l : List Word) : (List.range l.length).map (at! l) = l := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [at!, List.getD, List.getElem?_eq_getElem h₂]

set_option maxHeartbeats 1000000 in
/-- **The rows accept every transfer the program makes.** For state words
    `s` and published words `x` of the right lengths whose given words the
    Transfer path accepts, the registered relation holds from `s` with `x` to
    the state with the source debited and the destination credited. -/
theorem relation_of_accepts {s x : List Word} (hs : s.length = 62) (hx : x.length = 6)
    (acc : Accepts (given s x)) :
    Relation transferStep ports s x ((List.range 62).map (stepOut s x)) := by
  have g : ∀ i, i < 68 → trace s x i = given s x i := fun i hi => by
    unfold trace; rw [ite_eq_left hi]
  have gs : ∀ i, i < 62 → given s x i = at! s i := fun i hi => by unfold given; rw [ite_eq_left hi]
  have gx : ∀ i, i < 6 → given s x (62 + i) = at! x i := fun i hi => by
    unfold given; rw [ite_eq_right (by omega)]; congr 1; omega
  have out : ∀ j, j < 62 → trace s x (72 + j) = stepOut s x j := fun j hj => by
    unfold trace
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    congr 1; omega
  have amt : given s x amountW = at! x 0 := gx 0 (by decide)
  have len : given s x authLenW = at! x 5 := gx 5 (by decide)
  have b9 : given s x (srcW + 9) = at! s 9 := gs 9 (by decide)
  have b40 : given s x (dstW + 9) = at! s 40 := gs 40 (by decide)
  have tok : Token (trace s x) := {
    positive := by rw [g _ (by decide)]; exact acc.positive
    ordinary := by rw [g _ (by decide)]; exact acc.ordinary
    mint := fun i hi => by rw [g _ (by omega), g _ (by omega)]; exact acc.mint i hi
    owner := fun i hi => by rw [g _ (by omega), g _ (by omega)]; exact acc.owner i hi
    srcState := by rw [g _ (by decide)]; exact acc.srcState
    dstState := by rw [g _ (by decide)]; exact acc.dstState
    noDelegate := by rw [g _ (by decide)]; exact acc.noDelegate
    srcImage := ⟨by rw [g _ (by decide)]; exact acc.srcImage.live,
      by rw [g _ (by decide)]; exact acc.srcImage.data, by rw [g _ (by decide)]; exact acc.srcImage.tail,
      fun i hi => by rw [g _ (by omega)]; exact acc.srcImage.program i hi⟩
    dstImage := ⟨by rw [g _ (by decide)]; exact acc.dstImage.live,
      by rw [g _ (by decide)]; exact acc.dstImage.data, by rw [g _ (by decide)]; exact acc.dstImage.tail,
      fun i hi => by rw [g _ (by omega)]; exact acc.dstImage.program i hi⟩
    debit := by
      rw [show srcOutW + 9 = 72 + 9 from rfl, out 9 (by decide), g _ (by decide), g _ (by decide), amt, b9]
      have f := acc.funds
      rw [amt, b9] at f
      show (at! s 9 - at! x 0).toNat + (at! x 0).toNat = (at! s 9).toNat
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact f)]
      omega
    credit := by
      rw [show dstOutW + 9 = 72 + 40 from rfl, out 40 (by decide), g _ (by decide), g _ (by decide), amt,
        b40]
      rfl
    srcFrame := fun j hj ne => by
      rw [show srcOutW + j = 72 + j from rfl, out j (by omega), g _ (by omega), gs _ (by omega)]
      unfold stepOut
      rw [ite_eq_right ne, ite_eq_right (by omega), Nat.zero_add]
    dstFrame := fun j hj ne => by
      rw [show dstOutW + j = 72 + (31 + j) by omega, out _ (by omega), g _ (by omega), gs _ (by omega)]
      unfold stepOut
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] }
  refine ⟨trace s x, ⟨tokenRows_complete tok rfl ?_ rfl ?_ ?_ ?_, fun r h => by simp [transferStep] at h⟩,
    fun q h => by simp [ports] at h, ?_, ?_, ?_⟩
  · rw [g _ (by decide), amt]
    show (at! x 0).toNat = (at! x 0 - 1#64).toNat + 1
    have p := acc.positive
    rw [amt] at p
    exact sub_one_toNat p
  · show (at! x 5 ^^^ 355#64).toNat = ((at! x 5 ^^^ 355#64) - 1#64).toNat + 1
    apply sub_one_toNat
    have o := acc.ordinary
    rw [len] at o
    have ne : at! x 5 ^^^ 355#64 ≠ 0#64 := fun e => o (by
      have := congrArg (· ^^^ 355#64) e
      simpa [BitVec.xor_assoc] using this)
    have := BitVec.toNat_ne_iff_ne.mpr ne
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  · rw [g _ (by decide)]
    show (given s x srcW).toNat = (at! s 0 - 1#64).toNat + 1
    rw [← gs 0 (by decide)]
    exact sub_one_toNat acc.srcImage.live
  · rw [g _ (by decide)]
    show (given s x dstW).toNat = (at! s 31 - 1#64).toNat + 1
    rw [← gs 31 (by decide)]
    exact sub_one_toNat acc.dstImage.live
  · show (List.range 62).map (trace s x) = s
    have e : (List.range 62).map (at! s) = s := by have := range_map_at s; rwa [hs] at this
    refine Eq.trans (List.map_congr_left ?_) e
    intro i hi
    rw [g i (by have := List.mem_range.1 hi; omega), gs i (List.mem_range.1 hi)]
  · show ((List.range 6).map (62 + ·)).map (trace s x) = x
    rw [List.map_map]
    have e : (List.range 6).map (at! x) = x := by have := range_map_at x; rwa [hx] at this
    refine Eq.trans (List.map_congr_left ?_) e
    intro i hi
    have := List.mem_range.1 hi
    show trace s x (62 + i) = at! x i
    rw [g _ (by omega), gx i this]
  · rw [show ports.stateOut = (List.range 62).map (· + 72) from rfl, List.map_map]
    apply List.map_congr_left
    intro i hi
    show trace s x (i + 72) = stepOut s x i
    rw [show i + 72 = 72 + i by omega, out i (List.mem_range.1 hi)]

#assert_std_axioms tokenRows_complete relation_of_accepts

/-- Instance check, not a theorem about the construction: the emitted bytes
    of the step decode back to it. -/
theorem transferStep_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg transferStep) = .ok transferStep := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

end Transfer
end SolanaLift
