import SolanaLift.Pack
import PanZk.Solana.Blake3Slab

/-!
# A Transfer step that carries the accounts lattice hash

`latticeStep` is the Transfer step with the lattice hash of its account
changes proved inside it. Its state is the two account images (62 words) and
a 1024-word accumulator whose low 16 bits per coordinate are a vector of the
Accounts Lattice Hash (SIMD-0215). Each step subtracts the lattice hash of
both accounts before the transfer and adds that of both accounts after, so a
chain of steps carries the sum, over its transactions, of the lattice
contributions of their account changes. That sum is what the block level
needs: with `PanZk.Solana.run_net` and `SignedDifference` it is the bank's
lattice delta, without reopening any transaction.

The token rows are those of `SolanaLift.Transfer.tokenRows`, renamed (`ρ`)
into this layout; the four lattice terms are `PanZk.Solana.LatticeSlab.termRows`
over images packed by `packRows`. A word circuit has no add-rotate-xor block,
so each term's 35 BLAKE3 compressions (`LatticeSlab.termInsts`) are computed
by rows, `Blake3Slab.instRows`, 816 per compression.

Words: 0 to 61 the images before, 62 to 1085 the accumulator before, 1086 to
1091 the published words, 1092 to 1153 the images after, 1154 to 2177 the
accumulator after, 2178 to 2183 the token rows' helpers, then the four
lattice terms (`termStride` words each: the term's own words, then 800 per
compression).
-/

namespace SolanaLift.Transfer
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Solana

set_option autoImplicit false

/-- Token words into the lattice step's layout. -/
def ρ (i : Nat) : Nat :=
  if i < 62 then i else if i < 68 then 1024 + i else if i < 72 then 2110 + i
  else if i < 134 then 1020 + i else 2048 + i

/-- Compressions of one 238-byte term: three chained blocks and 32 root blocks. -/
def termComps : Nat := 35

def termStride : Nat := LatticeSlab.termWords 238 + 800 * termComps

def termBase (k : Nat) : Nat := 2184 + k * termStride

/-- The fresh words of term `k`'s compression `j`. -/
def compBase (k j : Nat) : Nat := termBase k + LatticeSlab.termWords 238 + 800 * j

/-- The IV words among term `k`'s constants. -/
def ivAt (k : Nat) (i : Fin 4) : Nat := LatticeSlab.ivCv (termBase k) ⟨i.val, by omega⟩

#guard (List.range 4).all fun k => (LatticeSlab.termInsts 238 (termBase k)).length == termComps

/-- The rows computing term `k`'s compressions, compression `j` at `compBase k j`. -/
def compRows (k : Nat) : List Dsig.Compiler.SlabCircuit.SlabAndRow :=
  (List.range (LatticeSlab.termInsts 238 (termBase k)).length).flatMap fun j =>
    Blake3Slab.instRows ((LatticeSlab.termInsts 238 (termBase k)).getD j ([], [])) (ivAt k) (compBase k j)

/-- Where the image of term `k` is: source and destination before, then after. -/
def termImage (k : Nat) : Nat := if k = 0 then 0 else if k = 1 then 31 else if k = 2 then 1092 else 1123

/-- The accumulator word term `k` reads for coordinate `c`. -/
def termAcc (k : Nat) (c : Fin 1024) : Nat :=
  if k = 0 then 62 + c.val else LatticeSlab.sumLoc 238 (termBase (k - 1)) c.val

/-- The same accumulator as a base word and a stride (`LatticeSlab.accAt`). -/
def termAccA (k : Nat) : Nat × Nat := if k = 0 then (62, 1) else LatticeSlab.sumAcc 238 (termBase (k - 1))

theorem accAt_termAccA (k : Nat) (c : Fin 1024) : LatticeSlab.accAt (termAccA k) c = termAcc k c := by
  unfold termAccA termAcc
  split
  · simp [LatticeSlab.accAt]
  · exact LatticeSlab.accAt_sumAcc _ _ c

def termRowsAt (k : Nat) : List WordAndRow :=
  packRows (termBase k) (termImage k) ++
    (LatticeSlab.termRows 238 (2 ≤ k) (termAccA k) (termBase k) ++ compRows k).map slabRowToWord

def outRows : List WordAndRow :=
  (List.range 1024).map fun c =>
    WordAndRow.eqLin (WordLin.word (1154 + c)) (WordLin.word (LatticeSlab.sumLoc 238 (termBase 3) c))

def latticeRows : List WordAndRow :=
  tokenRows.map (WordAndRow.rename ρ) ++ termRowsAt 0 ++ termRowsAt 1 ++ termRowsAt 2 ++
    termRowsAt 3 ++ outRows

def latticeStep : WordCircuit :=
  { numWords := termBase 4, inputWords := 1092, outputOffset := 1092, outputWords := 1086,
    andRows := latticeRows, mulRows := [] }

def latticePorts : Ports :=
  ⟨List.range 1086, (List.range 1086).map (· + 1092), (List.range 6).map (· + 1086), []⟩

/-- Lattice coordinate `c` of an optional image, zero when absent. -/
def coord (x : Option Bytes) (c : Fin 1024) : Int :=
  match x with
  | some img => (Blake3.lattice img c).val
  | none => 0

/-- **The lattice contribution of an effect**: coordinate `c` of the sum of
    the lattice hashes of the accounts after, less those before. -/
def contribution (e : Effect) (c : Fin 1024) : Int :=
  (e.changes.map fun ch => coord ch.post c - coord ch.pre c).sum

/-! ## Soundness of the rows -/

private theorem mem_term {k : Nat} {r : WordAndRow} {w : Nat → Word} (hk : k < 4)
    (h : ∀ r ∈ latticeRows, r.Sat w) (hr : r ∈ termRowsAt k) : r.Sat w := by
  apply h
  unfold latticeRows
  simp only [List.mem_append]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp [hr]

private theorem term_parts {k : Nat} {w : Nat → Word} (hk : k < 4) (h : ∀ r ∈ latticeRows, r.Sat w) :
    (∀ r ∈ packRows (termBase k) (termImage k), r.Sat w) ∧
    (∀ r ∈ LatticeSlab.termRows 238 (2 ≤ k) (termAccA k) (termBase k), r.Sat w) ∧
    ∀ r ∈ compRows k, r.Sat w := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact mem_term hk h (List.mem_append_left _ hr)
  · intro r hr
    have := mem_term hk h (List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_append_left _ hr, rfl⟩))
    exact (slabRowToWord_sat_iff r w).1 this
  · intro r hr
    have := mem_term hk h (List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_append_right _ hr, rfl⟩))
    exact (slabRowToWord_sat_iff r w).1 this

private theorem mask_of {k : Nat} {w : Nat → Word}
    (h : ∀ r ∈ LatticeSlab.termRows 238 (2 ≤ k) (termAccA k) (termBase k), r.Sat w) :
    ∀ r ∈ LatticeSlab.maskRows (LatticeSlab.imageBase (termBase k)) 238, r.Sat w := by
  intro r hr
  apply h
  unfold LatticeSlab.termRows LatticeSlab.termFixed
  simp only [List.mem_append]
  exact .inl (.inl (.inr hr))

/-- The token words of a lattice trace satisfy the Transfer rows. -/
theorem token_of {w : Nat → Word} (h : ∀ r ∈ latticeRows, r.Sat w) : ∀ r ∈ tokenRows, r.Sat (w ∘ ρ) := by
  intro r hr
  have := h _ (by
    unfold latticeRows
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (List.mem_map.2 ⟨r, hr, rfl⟩))))))
  exact (WordAndRow.sat_rename ρ r w).1 this

/-- What one lattice term says, for the image it reads. -/
private theorem term_sound {k : Nat} {w : Nat → Word} (hk : k < 4) (h : ∀ r ∈ latticeRows, r.Sat w)
    (exec : w (termImage k + 22) = 0#64)
    (tail : w (termImage k + 21) &&& 0xffffff0000000000#64 = 0#64) (c : Fin 1024) :
    ((w (LatticeSlab.sumLoc 238 (termBase k) c.val)).toNat % 65536 : Int) =
      (((w (termAcc k c)).toNat % 65536 : Int) + (if 2 ≤ k then 1 else -1) *
        ((Blake3.lattice (image (imageKey w (termImage k)) (imageAccount w (termImage k))) c).val : Int))
        % 65536 := by
  obtain ⟨pack, term, comp⟩ := term_parts hk h
  have consts := LatticeSlab.consts_of (termBase k) w (fun r hr => term r (by
    unfold LatticeSlab.termRows LatticeSlab.termFixed
    simp only [List.mem_append]
    exact .inl (.inl (.inl hr))))
  have hb : ∀ x ∈ LatticeSlab.termInsts 238 (termBase k), Blake3Arx.InstSat w x := by
    intro x hx
    have shape := (LatticeSlab.termInsts_isInst 238 (termBase k) x hx).shape
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hx
    apply Blake3Slab.instRows_sound x (ivAt k) (compBase k j) w shape.1 shape.2
    · intro r hr
      apply comp
      refine List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ?_⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, e]
    · intro i
      have := consts.ivFull ⟨i.val, by omega⟩
      simpa [ivAt, LatticeSlab.ivCv] using this
  have s := LatticeSlab.termRows_sound 238 (by decide) (by decide) (2 ≤ k) (termAccA k) (termBase k) w
    term hb c
  rw [accAt_termAccA] at s
  rw [pack_image w (termBase k) (termImage k) pack (mask_of term) exec tail] at s
  simpa using s

theorem imageKey_congr {v w : Nat → Word} {p o : Nat} (h : ∀ j, j < 31 → v (p + j) = w (o + j)) :
    imageKey v p = imageKey w o :=
  wordsBytes_congr fun i hi => by
    rw [show p + 27 + i = p + (27 + i) by omega, h _ (by omega), show o + (27 + i) = o + 27 + i by omega]

theorem imageAccount_congr {v w : Nat → Word} {p o : Nat} (h : ∀ j, j < 31 → v (p + j) = w (o + j)) :
    imageAccount v p = imageAccount w o := by
  have e : ∀ a n, a + n ≤ 31 → wordsBytes v (p + a) n = wordsBytes w (o + a) n := fun a n hn =>
    wordsBytes_congr fun i hi => by
      rw [show p + a + i = p + (a + i) by omega, h _ (by omega), show o + (a + i) = o + a + i by omega]
  have at_ : ∀ j, j < 31 → v (p + j) = w (o + j) := h
  unfold imageAccount imageData
  rw [e 1 8 (by decide), e 10 11 (by decide), at_ 9 (by decide), at_ 21 (by decide),
    at_ 22 (by decide), e 23 4 (by decide), show p = p + 0 from rfl, at_ 0 (by decide)]
  rfl

/-- **Every satisfying trace of the lattice step** is a Token transfer on its
    image words and moves the accumulator by the lattice hashes of the four
    images: minus the two before, plus the two after. -/
theorem latticeRows_sound {w : Nat → Word} (h : ∀ r ∈ latticeRows, r.Sat w) :
    Token (w ∘ ρ) ∧ ∀ c : Fin 1024,
      ((w (1154 + c.val)).toNat % 65536 : Int) =
        (((w (62 + c.val)).toNat % 65536 : Int)
          - (Blake3.lattice (image (imageKey w 0) (imageAccount w 0)) c).val
          - (Blake3.lattice (image (imageKey w 31) (imageAccount w 31)) c).val
          + (Blake3.lattice (image (imageKey w 1092) (imageAccount w 1092)) c).val
          + (Blake3.lattice (image (imageKey w 1123) (imageAccount w 1123)) c).val) % 65536 := by
  have tok := tokenRows_sound (token_of h)
  refine ⟨tok, fun c => ?_⟩
  -- The executable and tail facts at the four images, in the lattice layout.
  have exec : ∀ k, k < 4 → w (termImage k + 22) = 0#64 := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact tok.srcImage.data
    · exact tok.dstImage.data
    · have := tok.srcFrame 22 (by decide) (by decide)
      simp only [Function.comp] at this
      rw [show termImage 2 + 22 = ρ (72 + 22) from rfl, this]; exact tok.srcImage.data
    · have := tok.dstFrame 22 (by decide) (by decide)
      simp only [Function.comp] at this
      rw [show termImage 3 + 22 = ρ (103 + 22) from rfl, this]; exact tok.dstImage.data
  have tail : ∀ k, k < 4 → w (termImage k + 21) &&& 0xffffff0000000000#64 = 0#64 := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact tok.srcImage.tail
    · exact tok.dstImage.tail
    · have := tok.srcFrame 21 (by decide) (by decide)
      simp only [Function.comp] at this
      rw [show termImage 2 + 21 = ρ (72 + 21) from rfl, this]; exact tok.srcImage.tail
    · have := tok.dstFrame 21 (by decide) (by decide)
      simp only [Function.comp] at this
      rw [show termImage 3 + 21 = ρ (103 + 21) from rfl, this]; exact tok.dstImage.tail
  have t0 := term_sound (k := 0) (by decide) h (exec 0 (by decide)) (tail 0 (by decide)) c
  have t1 := term_sound (k := 1) (by decide) h (exec 1 (by decide)) (tail 1 (by decide)) c
  have t2 := term_sound (k := 2) (by decide) h (exec 2 (by decide)) (tail 2 (by decide)) c
  have t3 := term_sound (k := 3) (by decide) h (exec 3 (by decide)) (tail 3 (by decide)) c
  have out : w (1154 + c.val) = w (LatticeSlab.sumLoc 238 (termBase 3) c.val) := by
    have := h _ (by
      unfold latticeRows
      simp only [List.mem_append]
      exact .inr (List.mem_map.2 ⟨c.val, List.mem_range.2 c.isLt, rfl⟩))
    simpa only [WordLin.eval_word] using (WordAndRow.sat_eqLin_iff _ _ _).1 this
  simp only [termAcc, termImage, show ¬(2 ≤ 0) by decide, show ¬(2 ≤ 1) by decide,
    show (2 ≤ 2) by decide, show (2 ≤ 3) by decide, ↓reduceIte, Nat.reduceSub,
    show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide] at t0 t1 t2 t3
  rw [out, t3, t2, t1, t0]
  omega

/-! ## The registered relation -/

/-- The images of a lattice-step state. -/
def images (s : List Word) : List Word := s.take 62

/-- Coordinate `c` of a lattice-step state's accumulator, modulo 2^16. -/
def accumulator (s : List Word) (c : Fin 1024) : Int := ((at! s (62 + c.val)).toNat % 65536 : Int)

private theorem at_map_range (w : Nat → Word) (f : Nat → Nat) (n i : Nat) (hi : i < n) :
    at! (((List.range n).map f).map w) i = w (f i) := by
  simp [at!, List.getD, hi]

private theorem pub_eq (w : Nat → Word) : latticePorts.pub.map w = ports.pub.map (w ∘ ρ) := by
  show ((List.range 6).map (· + 1086)).map w = [62, 63, 64, 65, 66, 67].map (w ∘ ρ)
  rfl

attribute [local irreducible] List.range

private theorem at_range (w : Nat → Word) (n i : Nat) (hi : i < n) :
    at! ((List.range n).map w) i = w i := by
  simp [at!, List.getD, hi]

private theorem take_range_map (w : Nat → Word) (f : Nat → Nat) (n m : Nat) (h : m ≤ n) :
    (((List.range n).map f).map w).take m = ((List.range m).map f).map w := by
  rw [← List.map_take, ← List.map_take, List.take_range, Nat.min_eq_left h]

private theorem stateIn_take (w : Nat → Word) :
    (latticePorts.stateIn.map w).take 62 = ports.stateIn.map (w ∘ ρ) := by
  show ((List.range 1086).map w).take 62 = (List.range 62).map (w ∘ ρ)
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by decide)]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.1 hi
  simp [ρ, this]

private theorem stateOut_take (w : Nat → Word) :
    (latticePorts.stateOut.map w).take 62 = ports.stateOut.map (w ∘ ρ) := by
  rw [show latticePorts.stateOut = (List.range 1086).map (· + 1092) from rfl,
    take_range_map w _ 1086 62 (by decide)]
  show ((List.range 62).map (· + 1092)).map w = ((List.range 62).map (· + 72)).map (w ∘ ρ)
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.1 hi
  simp only [Function.comp, ρ]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  congr 1
  omega

/-- **A lattice step is a Transfer step that carries its lattice
    contribution.** Every step of the registered relation is, on its image
    words, a step of the Transfer relation (so `relation_executes` and
    `relation_effect` apply to it), and moves the accumulator by the lattice
    contribution of that step's effect, modulo 2^16 per coordinate. -/
theorem lattice_relation {s x t : List Word} (rel : Relation latticeStep latticePorts s x t) :
    Relation transferStep ports (images s) x (images t) ∧
    ∀ c, accumulator t c = (accumulator s c + contribution (effect (images s) (images t)) c) % 65536 := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  obtain ⟨tok, moves⟩ := latticeRows_sound sat.1
  refine ⟨⟨w ∘ ρ, ⟨token_of sat.1, fun r hr => by simp [transferStep] at hr⟩,
    fun q hq => by simp [ports] at hq, (stateIn_take w).symm, (pub_eq w).symm,
    (stateOut_take w).symm⟩, ?_⟩
  intro c
  have pre : ∀ i, i < 62 → at! (images (latticePorts.stateIn.map w)) i = w i := fun i hi => by
    rw [images, stateIn_take]
    show at! ((List.range 62).map (w ∘ ρ)) i = w i
    rw [at_range _ 62 i hi]
    simp [ρ, hi]
  have post : ∀ i, i < 62 → at! (images (latticePorts.stateOut.map w)) i = w (1092 + i) :=
    fun i hi => by
      rw [images, stateOut_take]
      show at! (((List.range 62).map (· + 72)).map (w ∘ ρ)) i = _
      rw [at_map_range _ _ 62 i hi]
      simp only [Function.comp, ρ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      congr 1
      omega
  have accIn : at! (latticePorts.stateIn.map w) (62 + c.val) = w (62 + c.val) := by
    show at! ((List.range 1086).map w) (62 + c.val) = _
    exact at_range w 1086 _ (by omega)
  have accOut : at! (latticePorts.stateOut.map w) (62 + c.val) = w (1154 + c.val) := by
    rw [show latticePorts.stateOut = (List.range 1086).map (· + 1092) from rfl,
      at_map_range w _ 1086 _ (by omega)]
    congr 1
    omega
  have m := moves c
  unfold accumulator contribution effect change
  rw [accIn, accOut]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Change.pre, Change.post,
    Option.map_some, coord]
  rw [imageKey_congr (v := at! (images (latticePorts.stateIn.map w))) (w := w) (p := 0) (o := 0)
      (fun j hj => by simpa using pre j (by omega)),
    imageKey_congr (v := at! (images (latticePorts.stateIn.map w))) (w := w) (p := 31) (o := 31)
      (fun j hj => pre (31 + j) (by omega)),
    imageAccount_congr (v := at! (images (latticePorts.stateIn.map w))) (w := w) (p := 0) (o := 0)
      (fun j hj => by simpa using pre j (by omega)),
    imageAccount_congr (v := at! (images (latticePorts.stateIn.map w))) (w := w) (p := 31) (o := 31)
      (fun j hj => pre (31 + j) (by omega)),
    imageAccount_congr (v := at! (images (latticePorts.stateOut.map w))) (w := w) (p := 0) (o := 1092)
      (fun j hj => by rw [Nat.zero_add]; exact post j (by omega)),
    imageAccount_congr (v := at! (images (latticePorts.stateOut.map w))) (w := w) (p := 31) (o := 1123)
      (fun j hj => by rw [post _ (by omega)]; congr 1; omega)]
  -- The images after keep the addresses of the images before.
  have toρ : ∀ (q a : Nat), q + 31 ≤ 62 → (∀ j, j < 31 → ρ (72 + q + j) = a + j) →
      imageKey (w ∘ ρ) (72 + q) = imageKey w a := fun q a _ hρ =>
    imageKey_congr fun j hj => by simp only [Function.comp]; rw [hρ j hj]
  have kS : imageKey w 1092 = imageKey w 0 := by
    have c1 := (carried (w := w ∘ ρ) (o := 0) (p := 72) tok.srcFrame).1
    rw [← toρ 0 1092 (by decide) (fun j hj => by
        simp only [ρ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]; omega), c1]
    exact imageKey_congr fun j hj => by simp only [Function.comp, ρ]; rw [ite_eq_left (by omega)]
  have kD : imageKey w 1123 = imageKey w 31 := by
    have c1 := (carried (w := w ∘ ρ) (o := 31) (p := 103) tok.dstFrame).1
    rw [← toρ 31 1123 (by decide) (fun j hj => by
        simp only [ρ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]; omega), c1]
    exact imageKey_congr fun j hj => by simp only [Function.comp, ρ]; rw [ite_eq_left (by omega)]
  rw [kS, kD] at m
  rw [m]
  omega

#assert_std_axioms latticeRows_sound lattice_relation

end SolanaLift.Transfer
