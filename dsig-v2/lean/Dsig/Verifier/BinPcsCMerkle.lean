import Dsig.Verifier.BinPcsCClimb

/-! # The compiled Merkle check of a stage is `rootFromOpening` of the model's leaves

At the model instance (`BinPcsCModel.instModel`):

* `leaves_model`: the compiled `leaves` pushes, per queried fiber index `q_i` on the word list,
  the pair (`q_i`, a handle of its leaf digest `leafDig … q_i i`): the digest of the `2^k` base
  symbols of opening `0` from `i 2^k` at tree `0`, else of the `2^k` scratch entries from
  `fb + i 2^k` (`leafsAt`, `Rep`);
* `leaves_eq_model`, `leaves_eq_model_ext`: those are the leaves `BinPcsVerify.queryPhase` and
  `merkleGo` build from `chunks (2^k)` of the stage's symbols;
* `merkleStage_model`: the compiled Merkle check of a stage keeps the evaluation's verdict
  exactly when `rootFromOpening` of those leaves, over the opening's siblings, is the digest the
  handle `eh` names. `BinPcsC.queryStages` runs it for stage `0` against the commitment root and
  for every later stage against its inner root (`merkleGo`). -/

namespace Dsig.Verifier.BinPcsCMerkle

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCClimb
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

/-! ## `chunks` -/

theorem chunksGo_fuel {α : Type} (k : Nat) (hk : 0 < k) :
    ∀ (f₁ f₂ : Nat) (xs : List α), xs.length ≤ f₁ → xs.length ≤ f₂ →
      chunks.go k f₁ xs = chunks.go k f₂ xs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, xs, h, _ => by
    cases xs with
    | nil => simp [chunks.go]
    | cons _ _ => simp at h
  | _ + 1, 0, xs, _, h => by
    cases xs with
    | nil => simp [chunks.go]
    | cons _ _ => simp at h
  | f₁ + 1, f₂ + 1, xs, h₁, h₂ => by
    cases xs with
    | nil => simp [chunks.go]
    | cons x xs =>
      simp only [chunks.go]
      rw [chunksGo_fuel k hk f₁ f₂ _ (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega)]

/-- A list of at least `k` entries splits into its first `k` and the chunks of the rest. -/
theorem chunks_cons {α : Type} (k : Nat) (hk : 0 < k) (xs : List α) (h : k ≤ xs.length) :
    chunks k xs = xs.take k :: chunks k (xs.drop k) := by
  unfold chunks
  cases xs with
  | nil => simp at h; omega
  | cons x xs' =>
    simp only [List.length_cons, chunks.go]
    rw [chunksGo_fuel k hk xs'.length _ ((x :: xs').drop k) (by simp; omega) (Nat.le_refl _)]

/-- The leaves of the fiber indices `qs` from query `i`: per index its value and `dig q i`. -/
def leafsAt (dig : Nat → Nat → Bytes) : List UInt64 → Nat → List (Nat × Bytes)
  | [], _ => []
  | q :: qs, i => (q.toNat, dig q.toNat i) :: leafsAt dig qs (i + 1)

theorem length_leafsAt (dig : Nat → Nat → Bytes) : ∀ (qs : List UInt64) (i : Nat),
    (leafsAt dig qs i).length = qs.length
  | [], _ => rfl
  | _ :: qs, i => by simp [leafsAt, length_leafsAt dig qs (i + 1)]

theorem leafsAt_lt (dig : Nat → Nat → Bytes) : ∀ (qs : List UInt64) (i : Nat),
    ∀ e ∈ leafsAt dig qs i, e.1 < 2 ^ 64
  | [], _, _, h => absurd h (by simp [leafsAt])
  | q :: qs, i, e, h => by
    simp only [leafsAt, List.mem_cons] at h
    rcases h with rfl | h
    · exact q.toNat_lt
    · exact leafsAt_lt dig qs (i + 1) e h

/-- **The model's leaves are `leafsAt`**: zipping the indices `qs` with the `n`-chunks of `xs`
(`|xs| = |qs| n`) gives, per index `q` at position `j`, the block `blk (i + j)` when that block is
`xs`'s `j`-th. -/
theorem zip_chunks_eq {α : Type} (n : Nat) (hn : 0 < n) (G : Nat → List α → Bytes) (blk : Nat → List α) :
    ∀ (qs : List Nat) (xs : List α) (i : Nat), xs.length = qs.length * n → (∀ q ∈ qs, q < 2 ^ 64) →
      (∀ j < qs.length, blk (i + j) = (xs.drop (j * n)).take n) →
      (qs.zip (chunks n xs)).map (fun p => (p.1, G p.1 p.2)) =
        leafsAt (fun q j => G q (blk j)) (qs.map UInt64.ofNat) i
  | [], _, _, _, _, _ => by simp [leafsAt]
  | q :: qs, xs, i, hl, hq, hb => by
    simp only [List.length_cons] at hl
    rw [chunks_cons n hn xs (by rw [hl, Nat.add_mul]; omega), List.zip_cons_cons, List.map_cons, List.map_cons,
      leafsAt, toNat_small (hq q (by simp))]
    have h0 := hb 0 (by simp)
    simp only [Nat.add_zero, Nat.zero_mul, List.drop_zero] at h0
    rw [h0, zip_chunks_eq n hn G blk qs (xs.drop n) (i + 1) (by simp only [List.length_drop, hl, Nat.add_mul, Nat.one_mul]; omega)
      (fun x hx => hq x (List.mem_cons_of_mem _ hx))
      (fun j hj => by
        have := hb (j + 1) (by simp; omega)
        rw [show i + (j + 1) = i + 1 + j by omega] at this
        rw [this, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm n])]

/-- The leaf digest of query `i` (fiber index `q`) of a stage of `2^k` symbols a fiber: the base
symbols of opening `0` from `i 2^k` at tree `0`, else the scratch entries `S` from `fb + i 2^k`. -/
def leafDig [Permutation] (ms : MerkleSuite) (pf : Proof) (S : List E) (tree fb k q i : Nat) : Bytes :=
  if tree = 0 then hashLeafGf ms 0 q (((pf.openings.getD 0 default).base.drop (i * 2 ^ k)).take (2 ^ k))
  else hashLeafExt ms tree q ((S.drop (fb + i * 2 ^ k)).take (2 ^ k))

/-- **Stage `0`'s leaves**: `queryPhase`'s `leaves0` on the base symbols (`|base| = |qs| 2^k`). -/
theorem leaves_eq_model [Permutation] (ms : MerkleSuite) (pf : Proof) (S : List E) (fb k : Nat) (qs : List Nat)
    (hq : ∀ q ∈ qs, q < 2 ^ 64)
    (hbase : (pf.openings.headD default).base.length = qs.length * 2 ^ k) :
    (qs.zip (chunks (2 ^ k) (pf.openings.headD default).base)).map (fun p => (p.1, hashLeafGf ms 0 p.1 p.2)) =
      leafsAt (leafDig ms pf S 0 fb k) (qs.map UInt64.ofNat) 0 := by
  have hh : (pf.openings.headD default) = pf.openings.getD 0 default := by cases pf.openings <;> rfl
  rw [zip_chunks_eq (2 ^ k) (Nat.two_pow_pos k) (fun q f => hashLeafGf ms 0 q f)
    (fun j => ((pf.openings.getD 0 default).base.drop (j * 2 ^ k)).take (2 ^ k)) qs _ 0 hbase hq
    (fun j _ => by rw [hh, Nat.zero_add])]
  rfl

/-- **A later stage's leaves**: `merkleGo`'s leaves on the symbols `fibers` (`|fibers| = |qs| 2^k`)
that the scratch list `S` holds from `fb`. -/
theorem leaves_eq_model_ext [Permutation] (ms : MerkleSuite) (pf : Proof) (P fibers R : List E) (tree k : Nat)
    (htree : tree ≠ 0) (qs : List Nat) (hq : ∀ q ∈ qs, q < 2 ^ 64) (hf : fibers.length = qs.length * 2 ^ k) :
    (qs.zip (chunks (2 ^ k) fibers)).map (fun p => (p.1, hashLeafExt ms tree p.1 p.2)) =
      leafsAt (leafDig ms pf (P ++ fibers ++ R) tree P.length k) (qs.map UInt64.ofNat) 0 := by
  rw [zip_chunks_eq (2 ^ k) (Nat.two_pow_pos k) (fun q f => hashLeafExt ms tree q f)
    (fun j => (((P ++ fibers ++ R).drop (P.length + j * 2 ^ k)).take (2 ^ k))) qs fibers 0 hf hq
    (fun j hj => by
      rw [Nat.zero_add, List.append_assoc, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length
        (by rw [hf]; exact Nat.mul_le_mul_right _ (by omega)), List.take_append_of_le_length
        (by rw [List.length_drop, hf]; have := Nat.mul_le_mul_right (2 ^ k) (show j + 1 ≤ qs.length by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega)])]
  unfold leafDig
  simp only [htree, ↓reduceIte]

section model

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

theorem m_leafGf (tk : Tok) (tree idx i n : UInt64) : Ops.leafGf (H := W) tk tree idx i n =
    { tk with ds := tk.ds ++ [hashLeafGf (suiteW words) tree.toNat idx.toNat
      (((pf.openings.getD tree.toNat default).base.drop i.toNat).take n.toNat)] } := rfl

theorem m_leafExt (tk : Tok) (tree idx b n : UInt64) : Ops.leafExt (H := W) tk tree idx b n =
    { tk with ds := tk.ds ++ [hashLeafExt (suiteW words) tree.toNat idx.toNat ((tk.s.drop b.toNat).take n.toNat)] } :=
  rfl

theorem m_iroot (tk : Tok) (i : UInt64) : Ops.iroot (H := W) tk i = { tk with ds := tk.ds ++ [pf.roots.getD i.toNat []] } :=
  rfl

omit [Permutation] in
theorem shl_ofNat' {i k : Nat} (hk : k < 64) (h : i * 2 ^ k < 2 ^ 64) :
    UInt64.ofNat i <<< UInt64.ofNat k = UInt64.ofNat (i * 2 ^ k) := by
  have hi : i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)) h
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftLeft, toNat_small (n := k) (by omega), toNat_small hi, Nat.mod_eq_of_lt hk, toNat_small h,
    Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt h

/-- The token after a leaf's step: its digest pushed, then the index and the digest's handle. -/
def leafTok (tk : Tok) (dv : Bytes) (q : UInt64) : Tok :=
  { tk with ds := tk.ds ++ [dv], ws := tk.ws ++ [q, UInt64.ofNat tk.ds.length] }

/-- **The compiled leaves, from query `A.length`**: per queried fiber index `q` (the words `qs`
after `pre ++ A` on `t0`'s word list) the pair (`q`, a handle of `leafDig … q i`). -/
theorem leaves_go (t0 : Tok) (tree fb k : Nat) (pre X : List UInt64) (htree : tree < 2 ^ 64) (hk : k < 64)
    (ht0 : t0.ws.length < 2 ^ 40) :
    ∀ (qs A : List UInt64) (tk : Tok), t0.ws = pre ++ A ++ qs ++ X →
      fb + (A.length + qs.length) * 2 ^ k < 2 ^ 64 → tk.ds.length + qs.length < 2 ^ 40 →
      ∃ ws' ds', leaves (H := W) t0 (UInt64.ofNat tree) (UInt64.ofNat pre.length) (UInt64.ofNat fb)
          (UInt64.ofNat k) (UInt64.ofNat A.length) (UInt64.ofNat qs.length) tk =
          { tk with ws := tk.ws ++ ws', ds := tk.ds ++ ds' } ∧
        Rep (tk.ds ++ ds') (leafsAt (leafDig (suiteW words) pf tk.s tree fb k) qs A.length) ws' ∧
        ds'.length = qs.length
  | [], A, tk, _, _, _ => ⟨[], [], by rw [leaves]; simp [not_lt_zero'], rfl, rfl⟩
  | q :: qs, A, tk, hws, hb, hd => by
    simp only [List.length_cons] at hb hd
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := qs.length) (by omega)
    have g := getW_at words pf claims t0 (pre ++ A) (q :: qs) X (by rw [hws]) 0 (by simp) ht0
    rw [Nat.add_zero, List.length_append] at g
    have hiK : A.length * 2 ^ k < 2 ^ 64 := by
      have := Nat.mul_le_mul_right (2 ^ k) (show A.length ≤ A.length + (qs.length + 1) by omega); omega
    have hK : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    rw [leaves]
    simp only [List.length_cons, hp, ↓reduceDIte]
    rw [ofNat_add, g, hsub, ofNat_p1, shl_ofNat hk, shl_ofNat' hk hiK, beq0_ofNat htree]
    simp only [List.getD_cons_zero]
    generalize hdv : leafDig (suiteW words) pf tk.s tree fb k q.toNat A.length = dv
    have hstep : Ops.pushW (H := W) (Ops.pushW (H := W)
        (if (tree == 0) = true then Ops.leafGf (H := W) tk 0 q (UInt64.ofNat (A.length * 2 ^ k)) (UInt64.ofNat (2 ^ k))
         else Ops.leafExt (H := W) tk (UInt64.ofNat tree) q (UInt64.ofNat fb + UInt64.ofNat (A.length * 2 ^ k))
           (UInt64.ofNat (2 ^ k))) q) (Ops.lenD (H := W) tk) = leafTok tk dv q := by
      rw [← hdv]
      unfold leafDig
      by_cases h0 : tree = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, m_leafGf, m_pushW, m_lenD, leafTok]
        simp [toNat_small hiK, toNat_small hK, Nat.mod_eq_of_lt hiK, Nat.mod_eq_of_lt hK, List.append_assoc]
      · have h0' : (tree == 0) = false := by simpa using h0
        have hfb : fb + A.length * 2 ^ k < 2 ^ 64 := by
          have := Nat.mul_le_mul_right (2 ^ k) (show A.length ≤ A.length + (qs.length + 1) by omega); omega
        simp only [h0', h0, Bool.false_eq_true, ↓reduceIte, m_leafExt, m_pushW, m_lenD, leafTok]
        simp [ofNat_add, toNat_small hfb, toNat_small hK, toNat_small htree, Nat.mod_eq_of_lt hfb, Nat.mod_eq_of_lt hK,
          Nat.mod_eq_of_lt htree, List.append_assoc]
    rw [hstep]
    obtain ⟨ws', ds', he, hrep, hl⟩ := leaves_go t0 tree fb k pre X htree hk ht0 qs (A ++ [q]) (leafTok tk dv q)
      (by rw [hws]; simp)
      (by simp only [List.length_append, List.length_singleton]
          rw [show A.length + 1 + qs.length = A.length + (qs.length + 1) by omega]; exact hb)
      (by simp [leafTok]; omega)
    simp only [List.length_append, List.length_singleton] at he hrep
    refine ⟨[q, UInt64.ofNat tk.ds.length] ++ ws', [dv] ++ ds', by rw [he]; simp [leafTok], ?_, by simp [hl]⟩
    refine ⟨UInt64.ofNat tk.ds.length, ws', by rw [UInt64.ofNat_toNat]; rfl, ?_, ?_, ?_⟩
    · rw [toNat_small (by omega)]; simp
    · rw [toNat_small (by omega)]; simp [hdv]
    · simpa [leafTok, List.append_assoc] using hrep

/-- **`leaves` from query `0`** (`merkleStage`'s call): the pairs of `leafsAt … qs 0`. -/
theorem leaves_model (tree fb k : Nat) (pre qs X : List UInt64) (tk : Tok) (hws : tk.ws = pre ++ qs ++ X)
    (htree : tree < 2 ^ 64) (hk : k < 64) (hl : tk.ws.length < 2 ^ 40) (hfb : fb + qs.length * 2 ^ k < 2 ^ 64)
    (hd : tk.ds.length + qs.length < 2 ^ 40) :
    ∃ ws' ds', leaves (H := W) tk (UInt64.ofNat tree) (UInt64.ofNat pre.length) (UInt64.ofNat fb) (UInt64.ofNat k)
        0 (UInt64.ofNat qs.length) tk = { tk with ws := tk.ws ++ ws', ds := tk.ds ++ ds' } ∧
      Rep (tk.ds ++ ds') (leafsAt (leafDig (suiteW words) pf tk.s tree fb k) qs 0) ws' ∧ ds'.length = qs.length := by
  have h := leaves_go words pf claims tk tree fb k pre X htree hk hl qs [] tk (by simpa using hws) (by simpa using hfb) hd
  simpa using h

/-- A stage's Merkle verdict at the model: `rootFromOpening` of tree `tree` at height `hh` of the
leaves of the fiber indices `qs` (`leafsAt (leafDig …)`, symbols from `S` at `fb`), over opening
`tree`'s siblings, is the digest `d`. -/
abbrev stageRootOk (tree hh fb k : Nat) (qs : List UInt64) (S : List E) (d : Bytes) : Prop :=
  rootFromOpening (suiteW words) tree hh (leafsAt (leafDig (suiteW words) pf S tree fb k) qs 0) (sibsOf pf tree) = some d

/-- **The compiled Merkle check of a stage is `rootFromOpening` of its leaves**: on the queried
fiber indices `qs` the word list holds after `pre`, the evaluation keeps its verdict exactly when
`rootFromOpening` of tree `tree` at height `hh` of `leafsAt (leafDig …) qs 0`, over opening
`tree`'s siblings, is the digest `eh` names; it only appends to both lists. -/
theorem merkleStage_model (tree hh k fb : Nat) (htree : tree < 2 ^ 64) (hh32 : hh < 2 ^ 32) (hk : k < 64)
    (hns : (sibsOf pf tree).length < 2 ^ 32) (pre qs X : List UInt64) (tk : Tok) (hws : tk.ws = pre ++ qs ++ X)
    (hq24 : qs.length < 2 ^ 24) (hfb : fb + qs.length * 2 ^ k < 2 ^ 64)
    (hb : tk.ws.length + tk.ds.length + 70 * 2 ^ 26 < 2 ^ 39) (eh : UInt64) (heh : eh.toNat < tk.ds.length) :
    ∃ ws' ds', merkleStage (H := W) (UInt64.ofNat tree) (UInt64.ofNat hh) (UInt64.ofNat pre.length)
        (UInt64.ofNat qs.length) (UInt64.ofNat fb) (UInt64.ofNat k) eh tk =
      { tk with ok := tk.ok && decide (stageRootOk words pf tree hh fb k qs tk.s (tk.ds.getD eh.toNat [])), ws := tk.ws ++ ws', ds := tk.ds ++ ds' } ∧
      ws'.length + ds'.length < 2 ^ 35 := by
  obtain ⟨ws1, ds1, he, hrep, hl⟩ := leaves_model words pf claims tree fb k pre qs X tk hws htree hk (by omega) hfb (by omega)
  have hw1 := hrep.length
  rw [length_leafsAt] at hw1
  unfold merkleStage
  rw [m_lenW, he]
  have hrc := rootCheck_model words pf claims tree hh htree hh32 hns _ tk.ws ws1 []
    { tk with ws := tk.ws ++ ws1, ds := tk.ds ++ ds1 } (by simp) hrep (leafsAt_lt _ _ _) (by rw [length_leafsAt]; exact hq24)
    (by simp; omega) eh (by simp; omega)
  rw [length_leafsAt] at hrc
  obtain ⟨ws', ds', hrc, hb'⟩ := hrc
  rw [hrc]
  refine ⟨ws1 ++ ws', ds1 ++ ds', ?_, by simp only [List.length_append]; omega⟩
  simp only [getD_append_left _ _ _ _ heh, List.append_assoc]

end model

#assert_std_axioms chunks_cons zip_chunks_eq leaves_eq_model leaves_eq_model_ext leaves_go leaves_model
  merkleStage_model

end Dsig.Verifier.BinPcsCMerkle
