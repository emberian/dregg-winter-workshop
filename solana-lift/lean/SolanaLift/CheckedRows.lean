import SolanaLift.Rows

/-!
# SPL Token TransferChecked as word rows

The rows a recursive cycle registers for one TransferChecked (tag 12) of the
SPL Token program with a single owner, and what every satisfying trace says.
Like `SolanaLift.Rows`, this module does not import trjitt;
`SolanaLift.CheckedTransfer` joins the rows to trjitt's lifted path.

A token account image is the 31-word `Transfer.Image` layout. The mint image
is 21 words: lamports, 11 data words (82 bytes, the last word holding two),
the executable flag, the owning program, the address. The mint is read and
never written, so its image after the step equals its image before, word for
word. The words of a step:

* 0 to 30, 31 to 51 and 52 to 82: the source, mint and destination images before;
* 83: the amount; 84: the decimals; 85 to 88: the authority's address;
  89: its data length;
* 90 to 93: the constant one and three solved helpers;
* 94 to 124, 125 to 145 and 146 to 176: the three images after;
* 177 to 179: solved helpers for the lamport bounds.

`checkedRows_sound` gives `CheckedToken` for every satisfying trace.
`checked_relation_effect` states the step as three account changes in record
order: the source, the mint (unchanged) and the destination.
-/

namespace SolanaLift
namespace Checked
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Solana
open PanZk.Zkvm.CyclePayment (addRows addRows_iff)

set_option autoImplicit false
set_option maxRecDepth 48000

scoped notation "srcW" => (0 : Nat)
scoped notation "mintW" => (31 : Nat)
scoped notation "dstW" => (52 : Nat)
scoped notation "amountW" => (83 : Nat)
scoped notation "decimalsW" => (84 : Nat)
scoped notation "authW" => (85 : Nat)
scoped notation "authLenW" => (89 : Nat)
scoped notation "oneW" => (90 : Nat)
scoped notation "srcOutW" => (94 : Nat)
scoped notation "mintOutW" => (125 : Nat)
scoped notation "dstOutW" => (146 : Nat)

private def wd (i : Nat) : WordLin := WordLin.word i

private theorem eval_srl32 (v : Word) : (ShiftOp.srl 32).eval v = v >>> 32 := rfl
private theorem eval_srl40 (v : Word) : (ShiftOp.srl 40).eval v = v >>> 40 := rfl

/-- What the rows say of the mint image at `o`: live, not executable, its last
    data word holding two bytes, owned by the token program. -/
structure MintImage (w : Nat → Word) (o : Nat) : Prop where
  live : 1 ≤ (w o).toNat
  data : w (o + 12) = 0#64
  tail : w (o + 11) &&& 0xffffffffffff0000#64 = 0#64
  program : ∀ i, i < 4 → w (o + 13 + i) = Transfer.programWord i

/-- A mint image at `o`, `MintImage`, with the constant one at `one`. -/
def mintImageRows (one o helper : Nat) : List WordAndRow :=
  addRows helper one o ++
  [WordAndRow.eqLin (wd (o + 12)) (WordLin.const 0#64),
   ⟨wd (o + 11), WordLin.const 0xffffffffffff0000#64, WordLin.const 0#64⟩] ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (o + 13 + i)) (WordLin.const (Transfer.programWord i)))

/-- Every word of the mint image is carried over. -/
def mintFrameRows (out pre : Nat) : List WordAndRow :=
  (List.range 21).map fun j => WordAndRow.eqLin (wd (out + j)) (wd (pre + j))

def checkedRows : List WordAndRow :=
  [WordAndRow.eqLin (wd oneW) (WordLin.const 1#64)] ++
  addRows 91 oneW amountW ++
  [WordAndRow.eqLin (wd 92) ((wd authLenW).xor (WordLin.const 355#64))] ++
  addRows 93 oneW 92 ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (srcW + 1 + i)) (wd (dstW + 1 + i))) ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (srcW + 5 + i)) (wd (authW + i))) ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (mintW + 17 + i)) (wd (srcW + 1 + i))) ++
  [⟨WordLin.shift (srcW + 14) (.srl 32), WordLin.const 0xffff#64, WordLin.const 1#64⟩,
   ⟨WordLin.shift (dstW + 14) (.srl 32), WordLin.const 0xff#64, WordLin.const 1#64⟩,
   ⟨wd (srcW + 10), WordLin.const 0xff#64, WordLin.const 0#64⟩,
   ⟨WordLin.shift (mintW + 6) (.srl 32), WordLin.const 0xff#64, wd decimalsW⟩,
   ⟨WordLin.shift (mintW + 6) (.srl 40), WordLin.const 0xff#64, WordLin.const 1#64⟩] ++
  Transfer.imageRows oneW srcW 177 ++ mintImageRows oneW mintW 178 ++
  Transfer.imageRows oneW dstW 179 ++
  addRows (srcOutW + 9) amountW (srcW + 9) ++
  [Transfer.wrapAdd (dstW + 9) amountW (dstOutW + 9)] ++
  Transfer.frameRows srcOutW srcW ++ mintFrameRows mintOutW mintW ++
  Transfer.frameRows dstOutW dstW

/-- What a satisfying trace says about the three accounts and the
    instruction, as equations between words and unsigned integers. -/
structure CheckedToken (w : Nat → Word) : Prop where
  /-- The amount is not zero. -/
  positive : 1 ≤ (w amountW).toNat
  /-- The authority is not a 355-byte multisignature account. -/
  ordinary : w authLenW ≠ 355#64
  /-- Both token accounts hold the same mint. -/
  mint : ∀ i, i < 4 → w (srcW + 1 + i) = w (dstW + 1 + i)
  /-- The source's owner field is the authority's address. -/
  owner : ∀ i, i < 4 → w (srcW + 5 + i) = w (authW + i)
  /-- The mint account's address is the source's mint field. -/
  mintKey : ∀ i, i < 4 → w (mintW + 17 + i) = w (srcW + 1 + i)
  /-- Source state byte 1 (initialized, not frozen) and native tag byte 0. -/
  srcState : (w (srcW + 14) >>> 32) &&& 0xffff#64 = 1#64
  /-- Destination state byte 1. -/
  dstState : (w (dstW + 14) >>> 32) &&& 0xff#64 = 1#64
  /-- Source delegate tag byte 0. -/
  noDelegate : w (srcW + 10) &&& 0xff#64 = 0#64
  /-- The published decimals are the mint's decimals byte (data byte 44). -/
  decimals : (w (mintW + 6) >>> 32) &&& 0xff#64 = w decimalsW
  /-- The mint's initialized byte (data byte 45) is 1. -/
  mintInitialized : (w (mintW + 6) >>> 40) &&& 0xff#64 = 1#64
  /-- All three are live accounts of the token program. -/
  srcImage : Transfer.Image w srcW
  mintImage : MintImage w mintW
  dstImage : Transfer.Image w dstW
  /-- The debit, with sufficient funds. -/
  debit : (w (srcOutW + 9)).toNat + (w amountW).toNat = (w (srcW + 9)).toNat
  /-- The credit, modulo 2^64 as the binary computes it. -/
  credit : w (dstOutW + 9) = w (dstW + 9) + w amountW
  srcFrame : ∀ j, j < 31 → j ≠ 9 → w (srcOutW + j) = w (srcW + j)
  /-- The mint is read only. -/
  mintFrame : ∀ j, j < 21 → w (mintOutW + j) = w (mintW + j)
  dstFrame : ∀ j, j < 31 → j ≠ 9 → w (dstOutW + j) = w (dstW + j)

private theorem mintImageRows_sound {one o helper : Nat} {w : Nat → Word} (unit : w one = 1#64)
    (h : ∀ r ∈ mintImageRows one o helper, r.Sat w) : MintImage w o := by
  simp only [mintImageRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Transfer.forall_range_map, addRows_iff,
    WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word, WordLin.eval_const] at h
  obtain ⟨⟨live, exec, tail⟩, program⟩ := h
  rw [WordAndRow.sat_iff] at tail
  simp only [WordLin.eval_const, WordLin.eval_word] at tail
  have u : (w one).toNat = 1 := by rw [unit]; rfl
  exact ⟨by omega, exec, tail, program⟩

/-- **Every satisfying trace is a TransferChecked.** -/
theorem checkedRows_sound {w : Nat → Word} (h : ∀ r ∈ checkedRows, r.Sat w) : CheckedToken w := by
  simp only [checkedRows, mintFrameRows, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, Transfer.forall_range_map,
    Transfer.frameRows_iff,
    addRows_iff, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_xor] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨one, pos⟩, z⟩, nz⟩, mint⟩, owner⟩, mintKey⟩, ⟨s, d, del, dec, ini⟩⟩,
    si⟩, mi⟩, di⟩, debit⟩, credit⟩, sf⟩, mf⟩, df⟩ := h
  rw [WordAndRow.sat_iff] at s d del dec ini
  simp only [WordLin.eval_shift, WordLin.eval_const, WordLin.eval_word, eval_srl32,
    eval_srl40] at s d del dec ini
  have unit : (w oneW).toNat = 1 := by rw [one]; rfl
  refine ⟨by omega, ?_, mint, owner, mintKey, s, d, del, dec, ini, Transfer.imageRows_sound one si,
    mintImageRows_sound one mi, Transfer.imageRows_sound one di, by omega,
    Transfer.wrapAdd_sound credit, sf, mf, df⟩
  intro eq
  rw [eq] at z
  have zero : (w 92).toNat = 0 := by rw [z]; rfl
  omega

#assert_std_axioms checkedRows_sound

/-! ## The registered step -/

/-- The registered TransferChecked step. Inputs: 83 state words and 7
    published words. Outputs: the 83 state words after the transfer. -/
def checkedStep : WordCircuit :=
  { numWords := 180, inputWords := 90, outputOffset := 94, outputWords := 83,
    andRows := checkedRows, mulRows := [] }

/-- The ports `Program::from_lean_wprg` derives from the header. -/
def checkedPorts : Ports :=
  ⟨List.range 83, (List.range 83).map (· + 94), [83, 84, 85, 86, 87, 88, 89], []⟩

open Transfer (at!)

theorem stateIn_at (w : Nat → Word) (i : Nat) (hi : i < 83) :
    at! (checkedPorts.stateIn.map w) i = w i := by
  simpa [checkedPorts, at!] using Transfer.getD_range_map w id 83 i hi

theorem stateOut_at (w : Nat → Word) (i : Nat) (hi : i < 83) :
    at! (checkedPorts.stateOut.map w) i = w (94 + i) := by
  rw [at!, show checkedPorts.stateOut = (List.range 83).map (· + 94) from rfl,
    Transfer.getD_range_map w (· + 94) 83 i hi, Nat.add_comm]

theorem pub_at (w : Nat → Word) (i : Nat) (hi : i < 7) :
    at! (checkedPorts.pub.map w) i = w (83 + i) := by
  unfold at! checkedPorts
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## The step as account changes -/

open Transfer (wordsBytes wordsBytes_length wordsBytes_congr imageKey imageAccount change Image)

def mintAddress (w : Nat → Word) (o : Nat) : Bytes := wordsBytes w (o + 17) 4

/-- The 82 data bytes: ten words and two bytes. -/
def mintData (w : Nat → Word) (o : Nat) : Bytes :=
  wordsBytes w (o + 1) 10 ++ leBytes 2 (w (o + 11)).toNat

def mintAccount (w : Nat → Word) (o : Nat) : Account where
  lamports := ⟨w o⟩
  data := mintData w o
  executable := w (o + 12) != 0#64
  owner := wordsBytes w (o + 13) 4

theorem mintData_length (w : Nat → Word) (o : Nat) : (mintData w o).length = 82 := by
  simp [mintData, wordsBytes_length]

theorem MintImage.wf {w : Nat → Word} {o : Nat} (img : MintImage w o) : (mintAccount w o).WF where
  live := img.live
  owner := by simp [mintAccount, wordsBytes_length]
  data := by rw [show (mintAccount w o).data = mintData w o from rfl, mintData_length]; decide

/-- The change a step makes at the mint image `o`: the address, and the
    account before and after. -/
def mintChange (s t : List Word) (o : Nat) : Change :=
  ⟨mintAddress (at! s) o, some (mintAccount (at! s) o), some (mintAccount (at! t) o)⟩

/-- **The statement a TransferChecked leaf gives the block level**: the
    source change, the mint (read, not written), then the destination change. -/
def checkedEffect (s t : List Word) : Effect :=
  ⟨[change s t srcW, mintChange s t mintW, change s t dstW]⟩

theorem image_congr {w v : Nat → Word} {o p : Nat} (same : ∀ j, j < 31 → v (p + j) = w (o + j))
    (img : Image w o) : Image v p where
  live := by rw [show p = p + 0 from rfl, same 0 (by decide)]; exact img.live
  data := by rw [same 22 (by decide)]; exact img.data
  tail := by rw [same 21 (by decide)]; exact img.tail
  program i hi := by
    rw [show p + 23 + i = p + (23 + i) by omega, same (23 + i) (by omega),
      show o + (23 + i) = o + 23 + i by omega]
    exact img.program i hi

theorem MintImage.congr {w v : Nat → Word} {o p : Nat} (same : ∀ j, j < 21 → v (p + j) = w (o + j))
    (img : MintImage w o) : MintImage v p where
  live := by rw [show p = p + 0 from rfl, same 0 (by decide)]; exact img.live
  data := by rw [same 12 (by decide)]; exact img.data
  tail := by rw [same 11 (by decide)]; exact img.tail
  program i hi := by
    rw [show p + 13 + i = p + (13 + i) by omega, same (13 + i) (by omega),
      show o + (13 + i) = o + 13 + i by omega]
    exact img.program i hi

/-- A token account change whose balance word moved and whose other words
    were carried is well formed and keeps its address. -/
theorem change_wf {s t : List Word} {o : Nat} (img : Image (at! s) o)
    (fr : ∀ j, j < 31 → j ≠ 9 → at! t (o + j) = at! s (o + j))
    (moved : at! t (o + 9) ≠ at! s (o + 9)) :
    (change s t o).WF ∧ imageKey (at! t) o = imageKey (at! s) o := by
  have carry : Image (at! t) o := {
    live := by rw [show at! t o = at! s o by simpa using fr 0 (by decide) (by decide)]; exact img.live
    data := by rw [fr 22 (by decide) (by decide)]; exact img.data
    tail := by rw [fr 21 (by decide) (by decide)]; exact img.tail
    program := fun i hi => by
      rw [show o + 23 + i = o + (23 + i) by omega, fr (23 + i) (by omega) (by omega),
        show o + (23 + i) = o + 23 + i by omega]
      exact img.program i hi }
  refine ⟨{
    key := by simp [change, imageKey, wordsBytes_length]
    changed := by
      intro eq
      simp only [change, Option.some.injEq] at eq
      exact moved (Transfer.balance_of_data (congrArg Account.data eq)).symm
    old := fun a ha => by
      simp only [change, Option.some.injEq] at ha
      exact ha ▸ img.wf
    new := fun a ha => by
      simp only [change, Option.some.injEq] at ha
      exact ha ▸ carry.wf }, ?_⟩
  exact wordsBytes_congr fun i hi => by
    have := fr (27 + i) (by omega) (by omega)
    rw [show o + 27 + i = o + (27 + i) by omega, this]

/-- **Every step of the registered relation is this effect**: the source and
    destination changes are well-formed changes of one address each (live
    before and after, different, the address kept); the mint change has the
    same live account before and after at the same address. -/
theorem checked_relation_effect {s x t : List Word} (rel : Relation checkedStep checkedPorts s x t) :
    (change s t srcW).WF ∧ (change s t dstW).WF ∧
    (mintChange s t mintW).key.length = 32 ∧
    (mintChange s t mintW).old = (mintChange s t mintW).new ∧
    (∀ a, (mintChange s t mintW).old = some a → a.WF) ∧
    imageKey (at! t) srcW = imageKey (at! s) srcW ∧
    mintAddress (at! t) mintW = mintAddress (at! s) mintW ∧
    imageKey (at! t) dstW = imageKey (at! s) dstW := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have tok := checkedRows_sound sat.1
  have pre : ∀ i, i < 83 → at! (checkedPorts.stateIn.map w) i = w i := stateIn_at w
  have post : ∀ i, i < 83 → at! (checkedPorts.stateOut.map w) i = w (94 + i) := stateOut_at w
  let S := at! (checkedPorts.stateIn.map w)
  let T := at! (checkedPorts.stateOut.map w)
  have srcImg : Image S srcW := image_congr (fun j hj => pre _ (by omega)) tok.srcImage
  have dstImg : Image S dstW := image_congr (fun j hj => pre _ (by omega)) tok.dstImage
  have mintImg : MintImage S mintW := tok.mintImage.congr fun j hj => pre _ (by omega)
  have srcFrame : ∀ j, j < 31 → j ≠ 9 → T (srcW + j) = S (srcW + j) := fun j hj ne => by
    show at! _ _ = at! _ _
    rw [post _ (by omega), pre _ (by omega)]
    simpa only [Nat.zero_add] using tok.srcFrame j hj ne
  have dstFrame : ∀ j, j < 31 → j ≠ 9 → T (dstW + j) = S (dstW + j) := fun j hj ne => by
    show at! _ _ = at! _ _
    rw [post _ (by omega), pre _ (by omega), show 94 + (52 + j) = 146 + j by omega]
    exact tok.dstFrame j hj ne
  have mintFrame : ∀ j, j < 21 → T (mintW + j) = S (mintW + j) := fun j hj => by
    show at! _ _ = at! _ _
    rw [post _ (by omega), pre _ (by omega), show 94 + (31 + j) = 125 + j by omega]
    exact tok.mintFrame j hj
  have srcMoved : T (srcW + 9) ≠ S (srcW + 9) := by
    show at! _ _ ≠ at! _ _
    rw [post 9 (by decide), pre 9 (by decide)]
    intro eq
    have d : (w 103).toNat + (w 83).toNat = (w 9).toNat := tok.debit
    have pos : 1 ≤ (w 83).toNat := tok.positive
    have e : w 103 = w 9 := eq
    rw [e] at d
    omega
  have dstMoved : T (dstW + 9) ≠ S (dstW + 9) := by
    show at! _ _ ≠ at! _ _
    rw [post 61 (by decide), pre 61 (by decide)]
    intro eq
    have credit := tok.credit
    have pos := tok.positive
    have lt := (w amountW).isLt
    rw [show dstOutW + 9 = 94 + 61 from rfl, eq] at credit
    have := congrArg BitVec.toNat credit
    rw [BitVec.toNat_add] at this
    have lw := (w (dstW + 9)).isLt
    change (w 61).toNat = ((w 61).toNat + (w 83).toNat) % 18446744073709551616 at this
    change 1 ≤ (w 83).toNat at pos
    change (w 83).toNat < 18446744073709551616 at lt
    change (w 61).toNat < 18446744073709551616 at lw
    omega
  obtain ⟨srcWf, srcKey⟩ := change_wf srcImg srcFrame srcMoved
  obtain ⟨dstWf, dstKey⟩ := change_wf dstImg dstFrame dstMoved
  have same : ∀ {a n : Nat}, a + n ≤ 21 → wordsBytes T (mintW + a) n = wordsBytes S (mintW + a) n :=
    fun {a n} h => wordsBytes_congr fun i hi => by
      rw [show mintW + a + i = mintW + (a + i) by omega]
      exact mintFrame (a + i) (by omega)
  have account : mintAccount T mintW = mintAccount S mintW := by
    have l : T mintW = S mintW := mintFrame 0 (by decide)
    have e : T (mintW + 12) = S (mintW + 12) := mintFrame 12 (by decide)
    have t : T (mintW + 11) = S (mintW + 11) := mintFrame 11 (by decide)
    simp only [mintAccount, mintData, same (a := 1) (n := 10) (by decide),
      same (a := 13) (n := 4) (by decide), l, e, t]
  refine ⟨srcWf, dstWf, by simp [mintChange, mintAddress, wordsBytes_length], ?_, ?_, srcKey,
    same (a := 17) (n := 4) (by decide), dstKey⟩
  · simp only [mintChange]
    exact congrArg some account.symm
  · intro a ha
    simp only [mintChange, Option.some.injEq] at ha
    exact ha ▸ mintImg.wf

#assert_std_axioms checked_relation_effect

/-! ## Every TransferChecked the program makes is a step of the rows -/

private theorem mintImageRows_complete {one o helper : Nat} {w : Nat → Word} (unit : w one = 1#64)
    (img : MintImage w o) (bound : (w o).toNat = (w helper).toNat + 1) :
    ∀ r ∈ mintImageRows one o helper, r.Sat w := by
  simp only [mintImageRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Transfer.forall_range_map, addRows_iff,
    WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word, WordLin.eval_const]
  have u : (w one).toNat = 1 := by rw [unit]; rfl
  refine ⟨⟨by omega, img.data, ?_⟩, img.program⟩
  rw [WordAndRow.sat_iff]
  simp only [WordLin.eval_const, WordLin.eval_word]
  exact img.tail

/-- **Every TransferChecked is a satisfying trace**, with the solved words:
    the constant one, the amount less one, the authority's length XOR 355 and
    that less one, and each image's lamports less one. The converse of
    `checkedRows_sound`. -/
theorem checkedRows_complete {w : Nat → Word} (tok : CheckedToken w) (one : w oneW = 1#64)
    (h91 : (w amountW).toNat = (w 91).toNat + 1) (h92 : w 92 = w authLenW ^^^ 355#64)
    (h93 : (w 92).toNat = (w 93).toNat + 1) (h177 : (w srcW).toNat = (w 177).toNat + 1)
    (h178 : (w mintW).toNat = (w 178).toNat + 1) (h179 : (w dstW).toNat = (w 179).toNat + 1) :
    ∀ r ∈ checkedRows, r.Sat w := by
  simp only [checkedRows, mintFrameRows, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, Transfer.forall_range_map,
    Transfer.frameRows_iff,
    addRows_iff, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_xor]
  have u : (w oneW).toNat = 1 := by rw [one]; rfl
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨one, by omega⟩, h92⟩, by omega⟩, tok.mint⟩, tok.owner⟩, tok.mintKey⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩, Transfer.imageRows_complete one tok.srcImage h177⟩,
    mintImageRows_complete one tok.mintImage h178⟩, Transfer.imageRows_complete one tok.dstImage h179⟩,
    by have := tok.debit; omega⟩, Transfer.wrapAdd_complete tok.credit⟩, tok.srcFrame⟩, tok.mintFrame⟩,
    tok.dstFrame⟩
  all_goals rw [WordAndRow.sat_iff]
  all_goals simp only [WordLin.eval_shift, WordLin.eval_const, WordLin.eval_word, eval_srl32,
    eval_srl40]
  · rw [tok.srcState]
  · rw [tok.dstState]
  · rw [tok.noDelegate]
  · rw [tok.decimals]
  · rw [tok.mintInitialized]

/-- What the TransferChecked path asks of a step's given words `v` (the 83
    state words, then the seven published ones): `Transfer.Accepts`'s checks
    on the source and the destination, the mint account at the source's mint
    address, initialized, a live data account of the token program, and the
    published decimals its decimals byte. -/
structure Accepts (v : Nat → Word) : Prop where
  positive : 1 ≤ (v amountW).toNat
  ordinary : v authLenW ≠ 355#64
  mint : ∀ i, i < 4 → v (srcW + 1 + i) = v (dstW + 1 + i)
  owner : ∀ i, i < 4 → v (srcW + 5 + i) = v (authW + i)
  mintKey : ∀ i, i < 4 → v (mintW + 17 + i) = v (srcW + 1 + i)
  srcState : (v (srcW + 14) >>> 32) &&& 0xffff#64 = 1#64
  dstState : (v (dstW + 14) >>> 32) &&& 0xff#64 = 1#64
  noDelegate : v (srcW + 10) &&& 0xff#64 = 0#64
  decimals : (v (mintW + 6) >>> 32) &&& 0xff#64 = v decimalsW
  mintInitialized : (v (mintW + 6) >>> 40) &&& 0xff#64 = 1#64
  srcImage : Transfer.Image v srcW
  mintImage : MintImage v mintW
  dstImage : Transfer.Image v dstW
  funds : (v amountW).toNat ≤ (v (srcW + 9)).toNat

/-- The given words of a step: the state, then the published words. -/
def given (s x : List Word) (i : Nat) : Word := if i < 83 then at! s i else at! x (i - 83)

/-- The state after the step: the source debited, the destination credited
    modulo 2^64, every other word (the mint's included) kept. -/
def stepOut (s x : List Word) (j : Nat) : Word :=
  if j = 9 then at! s 9 - at! x 0 else if j = 61 then at! s 61 + at! x 0 else at! s j

/-- The trace of a step: the given words, the solved words, the state after. -/
def trace (s x : List Word) (i : Nat) : Word :=
  if i < 90 then given s x i
  else if i = 90 then 1#64
  else if i = 91 then at! x 0 - 1#64
  else if i = 92 then at! x 6 ^^^ 355#64
  else if i = 93 then (at! x 6 ^^^ 355#64) - 1#64
  else if i < 177 then stepOut s x (i - 94)
  else if i = 177 then at! s 0 - 1#64
  else if i = 178 then at! s 31 - 1#64
  else at! s 52 - 1#64

set_option maxHeartbeats 1000000 in
/-- **The rows accept every TransferChecked the program makes.** For state
    words `s` and published words `x` of the right lengths whose given words
    the TransferChecked path accepts, the registered relation holds from `s`
    with `x` to the state with the source debited, the destination credited
    and the mint kept. -/
theorem relation_of_accepts {s x : List Word} (hs : s.length = 83) (hx : x.length = 7)
    (acc : Accepts (given s x)) :
    Relation checkedStep checkedPorts s x ((List.range 83).map (stepOut s x)) := by
  have g : ∀ i, i < 90 → trace s x i = given s x i := fun i hi => by
    unfold trace; rw [ite_eq_left hi]
  have gs : ∀ i, i < 83 → given s x i = at! s i := fun i hi => by unfold given; rw [ite_eq_left hi]
  have gx : ∀ i, i < 7 → given s x (83 + i) = at! x i := fun i hi => by
    unfold given; rw [ite_eq_right (by omega)]; congr 1; omega
  have out : ∀ j, j < 83 → trace s x (94 + j) = stepOut s x j := fun j hj => by
    unfold trace
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  have amt : given s x amountW = at! x 0 := gx 0 (by decide)
  have len : given s x authLenW = at! x 6 := gx 6 (by decide)
  have b9 : given s x (srcW + 9) = at! s 9 := gs 9 (by decide)
  have b61 : given s x (dstW + 9) = at! s 61 := gs 61 (by decide)
  have tok : CheckedToken (trace s x) := {
    positive := by rw [g _ (by decide)]; exact acc.positive
    ordinary := by rw [g _ (by decide)]; exact acc.ordinary
    mint := fun i hi => by rw [g _ (by omega), g _ (by omega)]; exact acc.mint i hi
    owner := fun i hi => by rw [g _ (by omega), g _ (by omega)]; exact acc.owner i hi
    mintKey := fun i hi => by rw [g _ (by omega), g _ (by omega)]; exact acc.mintKey i hi
    srcState := by rw [g _ (by decide)]; exact acc.srcState
    dstState := by rw [g _ (by decide)]; exact acc.dstState
    noDelegate := by rw [g _ (by decide)]; exact acc.noDelegate
    decimals := by rw [g _ (by decide), g _ (by decide)]; exact acc.decimals
    mintInitialized := by rw [g _ (by decide)]; exact acc.mintInitialized
    srcImage := ⟨by rw [g _ (by decide)]; exact acc.srcImage.live,
      by rw [g _ (by decide)]; exact acc.srcImage.data, by rw [g _ (by decide)]; exact acc.srcImage.tail,
      fun i hi => by rw [g _ (by omega)]; exact acc.srcImage.program i hi⟩
    mintImage := ⟨by rw [g _ (by decide)]; exact acc.mintImage.live,
      by rw [g _ (by decide)]; exact acc.mintImage.data, by rw [g _ (by decide)]; exact acc.mintImage.tail,
      fun i hi => by rw [g _ (by omega)]; exact acc.mintImage.program i hi⟩
    dstImage := ⟨by rw [g _ (by decide)]; exact acc.dstImage.live,
      by rw [g _ (by decide)]; exact acc.dstImage.data, by rw [g _ (by decide)]; exact acc.dstImage.tail,
      fun i hi => by rw [g _ (by omega)]; exact acc.dstImage.program i hi⟩
    debit := by
      rw [show srcOutW + 9 = 94 + 9 from rfl, out 9 (by decide), g _ (by decide), g _ (by decide), amt, b9]
      have f := acc.funds
      rw [amt, b9] at f
      show (at! s 9 - at! x 0).toNat + (at! x 0).toNat = (at! s 9).toNat
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact f)]
      omega
    credit := by
      rw [show dstOutW + 9 = 94 + 61 from rfl, out 61 (by decide), g _ (by decide), g _ (by decide), amt,
        b61]
      rfl
    srcFrame := fun j hj ne => by
      rw [show srcOutW + j = 94 + j from rfl, out j (by omega), g _ (by omega), gs _ (by omega)]
      unfold stepOut
      rw [ite_eq_right ne, ite_eq_right (by omega), Nat.zero_add]
    mintFrame := fun j hj => by
      rw [show mintOutW + j = 94 + (31 + j) by omega, out _ (by omega), g _ (by omega), gs _ (by omega)]
      unfold stepOut
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    dstFrame := fun j hj ne => by
      rw [show dstOutW + j = 94 + (52 + j) by omega, out _ (by omega), g _ (by omega), gs _ (by omega)]
      unfold stepOut
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] }
  refine ⟨trace s x, ⟨checkedRows_complete tok rfl ?_ rfl ?_ ?_ ?_ ?_,
    fun r h => by simp [checkedStep] at h⟩, fun q h => by simp [checkedPorts] at h, ?_, ?_, ?_⟩
  · rw [g _ (by decide), amt]
    show (at! x 0).toNat = (at! x 0 - 1#64).toNat + 1
    have p := acc.positive
    rw [amt] at p
    exact Transfer.sub_one_toNat p
  · show (at! x 6 ^^^ 355#64).toNat = ((at! x 6 ^^^ 355#64) - 1#64).toNat + 1
    apply Transfer.sub_one_toNat
    have o := acc.ordinary
    rw [len] at o
    have ne : at! x 6 ^^^ 355#64 ≠ 0#64 := fun e => o (by
      have := congrArg (· ^^^ 355#64) e
      simpa [BitVec.xor_assoc] using this)
    have := BitVec.toNat_ne_iff_ne.mpr ne
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  · rw [g _ (by decide)]
    show (given s x srcW).toNat = (at! s 0 - 1#64).toNat + 1
    rw [← gs 0 (by decide)]
    exact Transfer.sub_one_toNat acc.srcImage.live
  · rw [g _ (by decide)]
    show (given s x mintW).toNat = (at! s 31 - 1#64).toNat + 1
    rw [← gs 31 (by decide)]
    exact Transfer.sub_one_toNat acc.mintImage.live
  · rw [g _ (by decide)]
    show (given s x dstW).toNat = (at! s 52 - 1#64).toNat + 1
    rw [← gs 52 (by decide)]
    exact Transfer.sub_one_toNat acc.dstImage.live
  · show (List.range 83).map (trace s x) = s
    have e : (List.range 83).map (at! s) = s := by
      have := Transfer.range_map_at s; rwa [hs] at this
    refine Eq.trans (List.map_congr_left ?_) e
    intro i hi
    rw [g i (by have := List.mem_range.1 hi; omega), gs i (List.mem_range.1 hi)]
  · show ((List.range 7).map (83 + ·)).map (trace s x) = x
    rw [List.map_map]
    have e : (List.range 7).map (at! x) = x := by
      have := Transfer.range_map_at x; rwa [hx] at this
    refine Eq.trans (List.map_congr_left ?_) e
    intro i hi
    have := List.mem_range.1 hi
    show trace s x (83 + i) = at! x i
    rw [g _ (by omega), gx i this]
  · rw [show checkedPorts.stateOut = (List.range 83).map (· + 94) from rfl, List.map_map]
    apply List.map_congr_left
    intro i hi
    show trace s x (i + 94) = stepOut s x i
    rw [show i + 94 = 94 + i by omega, out i (List.mem_range.1 hi)]

#assert_std_axioms checkedRows_complete relation_of_accepts

/-- Instance check, not a theorem about the construction: the emitted bytes
    of the step decode back to it. -/
theorem checkedStep_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg checkedStep) = .ok checkedStep := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

end Checked
end SolanaLift
