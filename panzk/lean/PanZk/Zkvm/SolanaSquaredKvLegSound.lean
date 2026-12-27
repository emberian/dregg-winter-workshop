-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredKvLeg
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.FrozenProgram
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-!
# Soundness of the RV64IMC Merkle-KV verifier book (`ssq_rvcfg_kv_leg_v1`)

Proves what an accepted `BookSem` run of the emitted `ssq_rvcfg_kv_leg_v1` SemVM book
establishes directly from its compiled entry (`RvCfgLeg.entryProg` + `KvLeg.check`) and
Merkle (`RvCfgLeg.merkleProg`) regions:

1. `rvcfg_merkle_sound`: any accepted call to region `RvCfgLeg.merkleId` establishes
   `RvCfgLeg.PathIn` and `RvCfgLeg.climbPath = root` against the heap siblings at `arg0`.
2. `kvBook_sound`: an accepted entry run pins `terms = vkOf pk`, enforces `StateAbi ⟨4, 17⟩`
   outputs with `Small` gains (`asset = 0 → amount = 0`), proves `TxBound` (caller and
   account are unique adjacent neighbours in `FrozenProgram.txOf`, action commits to
   `(asset, cash, amount, arg)` and all touched slot keys), enforces strictly increasing
   `< 2^32` keys echoed on output, and chains `RowsStep` across all `slots` depth-32 Merkle
   openings/updates.
3. `kvBook_updates_store` & `kvBook_other_caller_refused`: under `¬ Book.Broken H Q` and a
   pre-state sparse tree `TreeIn H Q 32 f` with `pre = treeRoot H 32 f`, every old row
   matches `f` under `caller`, `post = treeRoot H 32 (applyRows H caller f rows)`,
   every untouched slot is unchanged, and no caller can open or overwrite another caller's
   nonempty slot.
-/

namespace PanZk.Zkvm.SolanaSquared.KvLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp)
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire commitGo packOuts packOutsGo mosaicStateRoot)
open PanZk.Zkvm.SolanaSquared.RvCfgLeg (ParsedKey merkleId entryId readWords merkleProg entryProg
  buildBook readSibling_bwp PathIn climbPath)
open PanZk.Zkvm.FrozenProgram (txOf TxOfIn)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Concrete specification definitions -/

/-- The exact 6-region `SemBook` emitted by `--rvcfg-kv-leg`. -/
abbrev kvBook (pk : ParsedKey) (slots : Nat) (asset : UInt64) : SemBook :=
  buildBook pk (5 * slots) (some asset) (some (check slots asset))

/-- Packed 64-bit word `j` starting at cell `base` (2 words per cons cell). -/
def wordAt (mem : Heap) (base : Word) (j : Nat) : Word :=
  let c := mem (base + BitVec.ofNat 64 (j / 2))
  if j % 2 = 0 then c.1 else c.2

/-- Four consecutive packed words starting at word offset `j` from cell `base`. -/
def dgWordAt (mem : Heap) (base : Word) (j : Nat) : Dg :=
  ⟨wordAt mem base j, wordAt mem base (j + 1), wordAt mem base (j + 2), wordAt mem base (j + 3)⟩

/-- `d` consecutive sibling digests laid out at 2 cells per sibling starting at `p`. -/
def siblingsAt (mem : Heap) (p : Word) : Nat → List Dg
  | 0 => []
  | d + 1 =>
    ⟨(mem p).1, (mem p).2, (mem (p + 1#64)).1, (mem (p + 1#64)).2⟩ ::
      siblingsAt mem (p + 2#64) d

theorem siblingsAt_length (mem : Heap) (p : Word) (d : Nat) :
    (siblingsAt mem p d).length = d := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih => simp [siblingsAt, ih]

/-- 32-byte `SSQMOSVK1` digest packed as 4 little-endian 64-bit words. -/
def vkOf (pk : ParsedKey) : Dg :=
  ⟨MosaicVkRegistry.packWord64LE ((pk.vk.drop 0).take 8),
   MosaicVkRegistry.packWord64LE ((pk.vk.drop 8).take 8),
   MosaicVkRegistry.packWord64LE ((pk.vk.drop 16).take 8),
   MosaicVkRegistry.packWord64LE ((pk.vk.drop 24).take 8)⟩

/-- Domain-separated caller-scoped leaf encoding (`0` encodes absence). -/
def kvLeaf (H : Comp) (caller value : Dg) : Dg :=
  if value = Dg.zero then Dg.zero else H (H ⟨leafTag, 0#64, 0#64, 0#64⟩ caller) value

/-- Domain tag of the KV transaction manifest (`"SSQKVTX1"`). -/
def txManifestTag : Word := 0x5353514b56545831#64

/-- Manifest salt digest folded over `(tag, count, 0, 0)`, `salt`, and every active pair. -/
def txManifestDigest (H : Comp) (salt : Dg) (triples : List (Dg × Dg × Dg)) : Dg :=
  chain H (⟨txManifestTag, w64 triples.length, 0#64, 0#64⟩ :: salt ::
    triples.map fun (w, a, act) => H (H w a) act)

/-- One authenticated KV row touched by a guest call. -/
structure KvRow where
  key : Word
  oldVal : Dg
  newVal : Dg
  sibs : List Dg

/-- Sequential sparse-tree update across all touched KV rows under `caller`. -/
def applyRows (H : Comp) (caller : Dg) (f : Nat → Dg) : List KvRow → (Nat → Dg)
  | [] => f
  | r :: rs => applyRows H caller (set f r.key.toNat (kvLeaf H caller r.newVal)) rs

/-- Manifest data checked by `checkTx` at a concrete `(salt, triples, idx)`. -/
structure TxBoundAt (H : Comp) (Q : Asked) (tx caller account action : Dg)
    (salt : Dg) (triples : List (Dg × Dg × Dg)) (idx : Nat) : Prop where
  len_pos : 1 ≤ triples.length
  len_le : triples.length ≤ 3
  idx_lt : idx < triples.length
  at_idx : triples[idx]? = some (caller, account, action)
  caller_ne_account : caller ≠ account
  unique_roles : ∀ j, j < triples.length →
    ∀ w a act, triples[j]? = some (w, a, act) →
      w ≠ a ∧ w ≠ account ∧ a ≠ caller ∧
      (w = caller ↔ j = idx) ∧ (a = account ↔ j = idx)
  tx_eq : tx = txOf H (txManifestDigest H salt triples) []
    (triples.flatMap fun (w, a, _) => [w, a])
  tx_in : TxOfIn H Q (txManifestDigest H salt triples) []
    (triples.flatMap fun (w, a, _) => [w, a])
  manifest_in : ChainIn H Q Dg.zero
    (⟨txManifestTag, w64 triples.length, 0#64, 0#64⟩ :: salt ::
      triples.map fun (w, a, act) => H (H w a) act)

/-- Existential transaction binding established by `checkTx`. -/
def TxBound (H : Comp) (Q : Asked) (tx caller account action : Dg) : Prop :=
  ∃ salt triples idx, TxBoundAt H Q tx caller account action salt triples idx

/-- In `tx`'s account list, `caller` and `account` appear as unique adjacent neighbours at
positions `2 * idx` and `2 * idx + 1`. -/
theorem TxBoundAt.neighbours {H : Comp} {Q : Asked} {tx caller account action salt : Dg}
    {triples : List (Dg × Dg × Dg)} {idx : Nat}
    (tb : TxBoundAt H Q tx caller account action salt triples idx) :
    let accounts := triples.flatMap fun (w, a, _) => [w, a]
    accounts[2 * idx]? = some caller ∧
    accounts[2 * idx + 1]? = some account ∧
    (∀ k, k < accounts.length →
      (accounts[k]? = some caller ↔ k = 2 * idx) ∧
      (accounts[k]? = some account ↔ k = 2 * idx + 1)) := by
  have hflat : ∀ (ts : List (Dg × Dg × Dg)),
      (ts.flatMap fun (w, a, _) => [w, a]).length = 2 * ts.length := by
    intro ts; induction ts with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
  have hget : ∀ (ts : List (Dg × Dg × Dg)) (k : Nat),
      (ts.flatMap fun (w, a, _) => [w, a])[k]? =
        match ts[k / 2]? with
        | none => none
        | some (w, a, _) => some (if k % 2 = 0 then w else a) := by
    intro ts; induction ts with
    | nil => intro k; simp
    | cons p rest ih =>
      intro k
      rcases p with ⟨w, a, act⟩
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ]
          rw [ih k]
          have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
          have hmod : (k + 2) % 2 = k % 2 := by omega
          rw [hdiv, hmod, List.getElem?_cons_succ]
  dsimp only
  have h0 := hget triples (2 * idx)
  have h1 := hget triples (2 * idx + 1)
  have heven : 2 * idx / 2 = idx := by omega
  have hodd : (2 * idx + 1) / 2 = idx := by omega
  have hm0 : (2 * idx) % 2 = 0 := by omega
  have hm1 : (2 * idx + 1) % 2 = 1 := by omega
  rw [heven, hm0, tb.at_idx] at h0
  rw [hodd, hm1, tb.at_idx] at h1
  refine ⟨h0, h1, fun k hk => ?_⟩
  rw [hflat] at hk
  have hj : k / 2 < triples.length := by omega
  obtain ⟨⟨w, a, act⟩, hts⟩ : ∃ x, triples[k / 2]? = some x :=
    ⟨triples[k / 2]'hj, List.getElem?_eq_getElem hj⟩
  have hk_get := hget triples k
  rw [hts] at hk_get
  have hur := tb.unique_roles (k / 2) hj w a act hts
  by_cases hpar : k % 2 = 0
  · simp only [hk_get, hpar, ↓reduceIte, Option.some.injEq]
    constructor
    · rw [hur.2.2.2.1]; omega
    · constructor
      · intro h; exact absurd h hur.2.1
      · intro h; omega
  · simp only [hk_get, hpar, ↓reduceIte, Option.some.injEq]
    constructor
    · constructor
      · intro h; exact absurd h hur.2.2.1
      · intro h; omega
    · rw [hur.2.2.2.2]; omega

/-- Rolling chain of depth-32 sparse Merkle openings and updates across all touched rows. -/
inductive RowsStep (H : Comp) (Q : Asked) (caller : Dg) : Dg → Dg → List KvRow → Prop
  | nil {r : Dg} : RowsStep H Q caller r r []
  | cons {r mid post : Dg} {row : KvRow} {rest : List KvRow} :
      row.sibs.length = 32 →
      row.key.toNat < 2 ^ 32 →
      Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ caller) row.oldVal →
      Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ caller) row.newVal →
      PathIn H Q (kvLeaf H caller row.oldVal) row.key.toNat row.sibs →
      climbPath H (kvLeaf H caller row.oldVal) row.key.toNat row.sibs = r →
      PathIn H Q (kvLeaf H caller row.newVal) row.key.toNat row.sibs →
      climbPath H (kvLeaf H caller row.newVal) row.key.toNat row.sibs = mid →
      RowsStep H Q caller mid post rest →
      RowsStep H Q caller r post (row :: rest)

/-- Concrete data extracted from an accepted run of `kvBook pk slots asset`. -/
structure KvLegData where
  post : Dg
  cash : Word
  amount : Word
  tx : Dg
  nonce : Word
  slot : Word
  account : Dg
  inst : Dg
  caller : Dg
  arg : Word
  rows : List KvRow

/-- Properties proved of `KvLegData` by an accepted entry run of `kvBook pk slots asset`. -/
structure KvLegValid (H : Comp) (Q : Asked) (mem : Heap)
    (pk : ParsedKey) (slots : Nat) (asset : UInt64)
    (pre terms : Dg) (ret : Word) (d : KvLegData) : Prop where
  terms_eq : terms = vkOf pk
  post_eq : recAt mem (mem ret).1 = d.post
  cash_small : Small d.cash
  amount_small : Small d.amount
  native_zero : asset = 0 → d.amount = 0#64
  outs_eq : (List.range 17).map (spineWord mem (mem ret).2) =
    [0#64, d.cash, d.amount] ++ d.tx.words ++ [d.nonce, d.slot] ++ d.account.words ++ d.inst.words
  rows_len : d.rows.length = slots
  params_asked : Q ⟨asset.toBitVec, d.cash, d.amount, d.arg⟩ (mosaicStateRoot H (d.rows.map (·.key)))
  tx_bound : TxBound H Q d.tx d.caller d.account
    (H ⟨asset.toBitVec, d.cash, d.amount, d.arg⟩ (mosaicStateRoot H (d.rows.map (·.key))))
  domain_asked : Q ⟨leafTag, 0#64, 0#64, 0#64⟩ d.caller
  keys_lt : ∀ r ∈ d.rows, r.key.toNat < 2 ^ 32
  keys_strict : ∀ i j, i < j → (hi : i < d.rows.length) → (hj : j < d.rows.length) →
    (d.rows[i]'hi).key.toNat < (d.rows[j]'hj).key.toNat
  rows_chain : RowsStep H Q d.caller pre d.post d.rows
  inLen_eq : (mem 3#64).1 = w64 (8 * (5 * slots + 22))
  outLen_eq : (mem 4#64).1 = w64 (8 * (5 * slots + 2))
  rows_match_io : ∀ i (hi : i < d.rows.length),
    let inPtr := (mem 3#64).2
    let outPtr := (mem 4#64).2
    let r := d.rows[i]'hi
    r.key = wordAt mem inPtr (5 * i) ∧
    r.key = wordAt mem outPtr (5 * i) ∧
    r.oldVal = dgWordAt mem inPtr (5 * i + 1) ∧
    r.newVal = dgWordAt mem outPtr (5 * i + 1)
  caller_match_io : d.caller = dgWordAt mem (mem 3#64).2 (5 * slots + 14)
  arg_match_io : d.arg = wordAt mem (mem 3#64).2 (5 * slots + 21)

/-- Existential statement proved by an accepted entry run of `kvBook pk slots asset`. -/
def KvLegRun (H : Comp) (Q : Asked) (mem : Heap)
    (pk : ParsedKey) (slots : Nat) (asset : UInt64)
    (pre terms : Dg) (ret : Word) : Prop :=
  ∃ d : KvLegData, KvLegValid H Q mem pk slots asset pre terms ret d

/-! ## Tree-level consequences of `RowsStep` -/

private theorem applyRows_else {H : Comp} {caller : Dg} {f : Nat → Dg} :
    ∀ {rows : List KvRow} {k : Nat},
      (∀ r ∈ rows, r.key.toNat ≠ k) → applyRows H caller f rows k = f k
  | [], _, _ => rfl
  | r :: rs, k, hne => by
    simp only [applyRows]
    rw [applyRows_else (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
    exact set_else (Ne.symm (hne r List.mem_cons_self))

private theorem rowsStep_updates {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {caller : Dg} :
    ∀ {rows : List KvRow} {pre post : Dg} {f : Nat → Dg},
      TreeIn H Q 32 f →
      pre = treeRoot H 32 f →
      (∀ i j, i < j → (hi : i < rows.length) → (hj : j < rows.length) →
        (rows[i]'hi).key.toNat < (rows[j]'hj).key.toNat) →
      RowsStep H Q caller pre post rows →
      (∀ i (hi : i < rows.length), kvLeaf H caller (rows[i]'hi).oldVal = f (rows[i]'hi).key.toNat) ∧
      post = treeRoot H 32 (applyRows H caller f rows) ∧
      TreeIn H Q 32 (applyRows H caller f rows) ∧
      (∀ i (hi : i < rows.length),
        applyRows H caller f rows (rows[i]'hi).key.toNat = kvLeaf H caller (rows[i]'hi).newVal) ∧
      (∀ k, (∀ r ∈ rows, r.key.toNat ≠ k) → applyRows H caller f rows k = f k) := by
  intro rows
  induction rows with
  | nil =>
    intro pre post f ht hpre _ hstep
    cases hstep
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), hpre, ht,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
  | cons row rest ih =>
    intro pre post f ht hpre hstrict hstep
    cases hstep with
    | cons hsib hlt _ _ hold hc_old hnew hc_new hrest =>
      have hupd := KvLeg.update nb hsib hlt ht hold hnew (hc_old.trans hpre)
      obtain ⟨hv_eq, hmid_eq, ht', _⟩ := hupd
      have hstrict' : ∀ i j, i < j → (hi : i < rest.length) → (hj : j < rest.length) →
          (rest[i]'hi).key.toNat < (rest[j]'hj).key.toNat := by
        intro i j hij hi hj
        exact hstrict (i + 1) (j + 1) (Nat.add_lt_add_right hij 1)
          (Nat.add_lt_add_right hi 1) (Nat.add_lt_add_right hj 1)
      have hrest_gt : ∀ r ∈ rest, row.key.toNat < r.key.toNat := by
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
        exact hstrict 0 (j + 1) (Nat.zero_lt_succ j) (Nat.zero_lt_succ _) (Nat.add_lt_add_right hj 1)
      obtain ⟨h_old_rest, hpost, ht_post, h_new_rest, h_frame_rest⟩ :=
        ih ht' (hc_new.symm.trans hmid_eq) hstrict' hrest
      refine ⟨?_, hpost, ht_post, ?_, fun k hne => applyRows_else hne⟩
      · intro i hi
        cases i with
        | zero => exact hv_eq
        | succ i =>
          have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
          have h0 := h_old_rest i hi'
          have hne : (rest[i]'hi').key.toNat ≠ row.key.toNat :=
            Nat.ne_of_gt (hrest_gt _ (List.getElem_mem hi'))
          simpa [set_else hne] using h0
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, applyRows]
          rw [h_frame_rest row.key.toNat (fun r hr => Nat.ne_of_gt (hrest_gt r hr))]
          exact set_self
        | succ i =>
          have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
          exact h_new_rest i hi'

/-! ## Generic `SemBWP` helpers -/

section BwpHelpers
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem chainIn_append {H : Comp} {Q : Asked} :
    ∀ {l₁ l₂ : List Dg} {x : Dg},
      ChainIn H Q x l₁ → ChainIn H Q (chainFrom H x l₁) l₂ → ChainIn H Q x (l₁ ++ l₂)
  | [], _, _, _, h2 => h2
  | _ :: _, _, _, ⟨hq, h1⟩, h2 => ⟨hq, chainIn_append h1 h2⟩

private theorem bwp_forIn_range' {α : Type} (a k : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I a init n)
    (hbody : ∀ i acc n' es', a ≤ i → i < a + k → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn (List.range' a k 1) init f)
      (fun acc' n' _ => n ≤ n' ∧ I (a + k) acc' n') := by
  induction k generalizing a init n es with
  | zero =>
    rw [List.range'_zero, List.forIn_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by simpa using hinit⟩
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    refine (hbody a init n es (Nat.le_refl _) (by omega) hinit).step ?_
    intro s n₁ es₁ l₁ ⟨_, hs⟩
    cases s with
    | done _ => exact False.elim hs
    | yield acc₁ =>
      dsimp only
      refine (ih (a + 1) acc₁ hs (fun i acc n' es' h1 h2 hI =>
        hbody i acc n' es' (by omega) (by omega) hI)).weaken ?_
      intro acc' n₂ _ _ ⟨l₂, hI'⟩
      exact ⟨Nat.le_trans l₁ l₂, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hI'⟩

private theorem bwp_forIn_range {α : Type} (a b : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I a init n)
    (hbody : ∀ i acc n' es', a ≤ i → i < b → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn ([a:b] : Std.Legacy.Range) init f)
      (fun acc' n' _ => n ≤ n' ∧ I (max a b) acc' n') := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hst : ([a:b] : Std.Legacy.Range).start = a := rfl
  have hsp : ([a:b] : Std.Legacy.Range).step = 1 := rfl
  have hsz : ([a:b] : Std.Legacy.Range).size = b - a := by simp [Std.Legacy.Range.size]
  rw [hst, hsp, hsz]
  refine (bwp_forIn_range' a (b - a) init f I hinit
    (fun i acc n' es' h1 h2 hI => hbody i acc n' es' h1 (by omega) hI)).weaken ?_
  intro acc' n' _ _ ⟨l, hI⟩
  have hmax : a + (b - a) = max a b := by omega
  rw [hmax] at hI
  exact ⟨l, hI⟩

private theorem bwp_forIn_range0 {α : Type} (b : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I 0 init n)
    (hbody : ∀ i acc n' es', i < b → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn ([:b] : Std.Legacy.Range) init f)
      (fun acc' n' _ => n ≤ n' ∧ I b acc' n') := by
  refine (bwp_forIn_range 0 b init f I hinit (fun i acc n' es' _ hilt hI => hbody i acc n' es' hilt hI)).weaken ?_
  intro acc' n' _ _ ⟨l, hI⟩
  simpa using ⟨l, hI⟩

private theorem bwp_forIn_list {α β : Type} (l : List α) (f : α → β → SemM (ForInStep β))
    (I : List α → β → Nat → Prop) (done : List α) (init : β)
    (hinit : I done init n)
    (hbody : ∀ pre x post acc n' es', done ++ l = pre ++ x :: post → I pre acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f x acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (pre ++ [x]) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn l init f)
      (fun acc' n' _ => n ≤ n' ∧ I (done ++ l) acc' n') := by
  induction l generalizing done init n es with
  | nil =>
    rw [List.forIn_nil, List.append_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hinit⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (hbody done x xs init n es rfl hinit).step ?_
    intro s n₁ es₁ l₁ ⟨_, hs⟩
    cases s with
    | done _ => exact False.elim hs
    | yield acc₁ =>
      dsimp only
      refine (ih (done ++ [x]) acc₁ hs (fun pre y post acc n' es' heq hI =>
        hbody pre y post acc n' es' (by simpa [List.append_assoc] using heq) hI)).weaken ?_
      intro acc' n₂ _ _ ⟨l₂, hI'⟩
      exact ⟨Nat.le_trans l₁ l₂, by simpa [List.append_assoc] using hI'⟩

private theorem array_push_two {α : Type} (arr : Array α) (x y : α) {t : Nat}
    (ht : t < ((arr.push x).push y).size) :
    ((arr.push x).push y)[t]'ht =
      if h1 : t < arr.size then arr[t]'h1
      else if t = arr.size then x else y := by
  by_cases h1 : t < arr.size
  · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt h1, dite_eq_left h1]
  · by_cases h2 : t = arr.size
    · subst h2
      rw [Array.getElem_push_lt (by simp), Array.getElem_push_eq, dite_eq_right h1, ite_eq_left rfl]
    · simp only [Array.size_push] at ht
      have h3 : t = arr.size + 1 := by omega
      subst h3
      simp only [dite_eq_right h1, ite_eq_right h2]
      have h := Array.getElem_push_eq (xs := arr.push x) (x := y)
      simpa only [Array.size_push] using h

private theorem array_push_one {α : Type} (arr : Array α) (x : α) {t : Nat}
    (ht : t < (arr.push x).size) :
    (arr.push x)[t]'ht = if h1 : t < arr.size then arr[t]'h1 else x := by
  by_cases h1 : t < arr.size
  · simp [Array.getElem_push, h1]
  · simp only [Array.size_push] at ht
    have h2 : t = arr.size := by omega
    subst h2; simp [Array.getElem_push]

private theorem bwp_readWords_loop {ptr : Wire} (count : Nat) (hptr : ptr.id < n) :
    SemBWP mem sponge CallOk V g true n es (readWords ptr count) (fun ws n' _ =>
      n ≤ n' ∧ ws.length = count ∧
      (∀ w ∈ ws, w.id < n') ∧
      (∀ j (hj : j < ws.length), V (ws[j]'hj).id = wordAt mem (V ptr.id) j)) := by
  unfold readWords
  let m := (count + 1) / 2
  let I : Nat → Array Wire → Nat → Prop := fun i arr k =>
    n ≤ k ∧
    arr.size = min (2 * i) count ∧
    (∀ t (ht : t < arr.size), (arr[t]'ht).id < k ∧ V (arr[t]'ht).id = wordAt mem (V ptr.id) t)
  have hinit : I 0 #[] n := ⟨Nat.le_refl _, by simp, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  refine (bwp_forIn_range 0 m (#[] : Array Wire) _ I hinit ?_).step ?_
  · intro i arr n₁ es₁ _ hilt ⟨hn₁, hsz, harr⟩
    have h2i : 2 * i < count := by omega
    have hsz_eq : arr.size = 2 * i := by omega
    dsimp only
    bstep p hp
    bstep lh hlh
    by_cases hodd : 2 * i + 1 < count
    · simp only [hodd, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨by omega, by omega, ?_, ?_⟩
      · simp [Array.size_push, hsz_eq]; omega
      · intro t ht
        rw [array_push_two arr lh.1 lh.2 ht]
        by_cases ht1 : t < arr.size
        · rw [dite_eq_left ht1]
          exact ⟨Nat.lt_of_lt_of_le (harr t ht1).1 (by omega), (harr t ht1).2⟩
        · by_cases ht2 : t = arr.size
          · rw [dite_eq_right ht1, ite_eq_left ht2]
            refine ⟨by wlt, ?_⟩
            simp only [wordAt, ht2, hsz_eq, show (2 * i) % 2 = 0 by omega,
              show (2 * i) / 2 = i by omega, ↓reduceIte, hlh.1, W.toConsPtr, hp]
          · rw [dite_eq_right ht1, ite_eq_right ht2]
            have ht3 : t = 2 * i + 1 := by simp [Array.size_push, hsz_eq] at ht; omega
            refine ⟨by wlt, ?_⟩
            simp only [wordAt, ht3, show (2 * i + 1) % 2 = 1 by omega,
              show (2 * i + 1) / 2 = i by omega, show (1 = 0) ↔ False by decide,
              ↓reduceIte, hlh.2, W.toConsPtr, hp]
    · simp only [hodd, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨by omega, by omega, ?_, ?_⟩
      · simp [Array.size_push, hsz_eq]; omega
      · intro t ht
        rw [array_push_one arr lh.1 ht]
        by_cases ht1 : t < arr.size
        · rw [dite_eq_left ht1]
          exact ⟨Nat.lt_of_lt_of_le (harr t ht1).1 (by omega), (harr t ht1).2⟩
        · rw [dite_eq_right ht1]
          have ht2 : t = 2 * i := by simp [Array.size_push, hsz_eq] at ht; omega
          refine ⟨by wlt, ?_⟩
          simp only [wordAt, ht2, show (2 * i) % 2 = 0 by omega,
            show (2 * i) / 2 = i by omega, ↓reduceIte, hlh.1, W.toConsPtr, hp]
  · intro arr n₁ _ l₁ ⟨_, hn₁, hsz, harr⟩
    have hm : min (2 * max 0 m) count = count := by omega
    rw [hm] at hsz
    refine .pure fun _ _ _ => ⟨l₁, ?_, ?_, ?_⟩
    · simp [List.length_take, hsz]
    · intro w hw
      have hw' : w ∈ arr.toList := List.mem_of_mem_take hw
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hw'
      exact (harr t (by simpa using ht)).1
    · intro j hj
      have hj' : j < arr.size := by simp [List.length_take, hsz] at hj; omega
      have heq : (arr.toList.take count)[j]'hj = arr[j]'hj' := by
        simp [List.getElem_take]
      rw [heq]
      exact (harr j hj').2

private theorem commitGo_bwp (hs : IsComp H Q sponge) {w : Nat → Wire}
    (hw : ∀ j, (w j).id < n) :
    ∀ (is : List Nat) {d : DW} {n' : Nat} {es' : ESt}, n ≤ n' → d.Lt n' →
      SemBWP mem sponge CallOk V g true n' es' (commitGo w d is) (fun o m _ =>
        n' ≤ m ∧ o.Lt m ∧
        o.v V = chainFrom H (d.v V) (is.map fun i =>
          ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id, V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩) ∧
        ChainIn H Q (d.v V) (is.map fun i =>
          ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id, V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩))
  | [], d, n', es', _, hd =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hd, rfl, trivial⟩
  | i :: is, d, n', es', hle, hd => by
    unfold commitGo
    have hblk : (⟨w (4 * i), w (4 * i + 1), w (4 * i + 2), w (4 * i + 3)⟩ : DW).Lt n' :=
      ⟨Nat.lt_of_lt_of_le (hw _) hle, Nat.lt_of_lt_of_le (hw _) hle,
       Nat.lt_of_lt_of_le (hw _) hle, Nat.lt_of_lt_of_le (hw _) hle⟩
    bfrag hashD_bwp hs hd hblk with d' hd'
    refine (commitGo_bwp hs hw is (by omega) (by dlt)).weaken ?_
    intro o m _ _ ⟨l₂, ho, heq, hin⟩
    have hstep_eq : H (d.v V) ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id,
        V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩ = d'.v V := hd'.1.symm
    refine ⟨by omega, ho, ?_, ?_⟩
    · simp only [List.map_cons, chainFrom, List.foldl_cons] at heq ⊢
      rw [hstep_eq]; exact heq
    · simp only [List.map_cons, ChainIn] at hin ⊢
      exact ⟨hd'.2, by rw [hstep_eq]; exact hin⟩

private theorem commit_bwp (hs : IsComp H Q sponge) {words : List Wire} {zero : Wire}
    (hw : ∀ x ∈ words, x.id < n) (hz : zero.id < n) (hz0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (MosaicLeg.commit words zero) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.v V = mosaicStateRoot H (words.map fun x => V x.id) ∧
      ChainIn H Q ⟨w64 words.length, 0#64, 0#64, 0#64⟩
        ((List.range ((words.length + 3) / 4)).map fun i =>
          let f := fun k => (words.map fun x => V x.id).getD k 0#64
          ⟨f (4 * i), f (4 * i + 1), f (4 * i + 2), f (4 * i + 3)⟩)) := by
  unfold MosaicLeg.commit
  bstep len hlen
  let a := words.toArray
  let wf : Nat → Wire := fun i => a[i]?.getD zero
  have ha_get : ∀ j : Nat, a[j]? = words[j]? := fun j => by simp [a]
  have hwf_lt : ∀ j, (wf j).id < n := by
    intro j
    dsimp only [wf]
    rw [ha_get]
    cases h : words[j]? with
    | none => exact hz
    | some x => exact hw x (List.mem_of_getElem? h)
  have hwf_val : ∀ j, V (wf j).id = (words.map fun x => V x.id).getD j 0#64 := by
    intro j
    dsimp only [wf]
    rw [ha_get, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases words[j]? with
    | none => exact hz0
    | some x => rfl
  refine (commitGo_bwp hs hwf_lt (List.range ((words.length + 3) / 4))
    (d := ⟨len, zero, zero, zero⟩) (by omega) ⟨by wlt, by wlt, by wlt, by wlt⟩).weaken ?_
  intro o m _ _ ⟨l₂, ho, heq, hin⟩
  have hd_eq : DW.v V ⟨len, zero, zero, zero⟩ = ⟨w64 words.length, 0#64, 0#64, 0#64⟩ := by
    simp [DW.v, hlen, hz0, w64]
  have hmap : ((List.range ((words.length + 3) / 4)).map fun i =>
      (⟨V (wf (4 * i)).id, V (wf (4 * i + 1)).id, V (wf (4 * i + 2)).id, V (wf (4 * i + 3)).id⟩ : Dg)) =
      ((List.range ((words.length + 3) / 4)).map fun i =>
        let f := fun k => (words.map fun x => V x.id).getD k 0#64
        ⟨f (4 * i), f (4 * i + 1), f (4 * i + 2), f (4 * i + 3)⟩) := by
    apply List.map_congr_left
    intro i _; simp only [hwf_val]
  rw [hd_eq, hmap] at heq hin
  refine ⟨by omega, ho, ?_, hin⟩
  simpa [mosaicStateRoot, List.length_map] using heq

private theorem packOutsGo_bwp : ∀ (xs : List Wire) (acc : List Word) {tail : Wire} {n' : Nat} {es' : ESt},
    tail.id < n' → (∀ x ∈ xs, x.id < n') →
    (List.range acc.length).map (spineWord mem (V tail.id)) = acc →
    SemBWP mem sponge CallOk V g true n' es' (packOutsGo tail xs) (fun o m _ =>
      n' ≤ m ∧ o.id < m ∧
      (List.range (xs.length + acc.length)).map (spineWord mem (V o.id)) =
        xs.reverse.map (fun x => V x.id) ++ acc)
  | [], acc, tail, n', es', ht, _, hacc =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, ht, by simpa using hacc⟩
  | x :: xs, acc, tail, n', es', ht, hxs, hacc => by
    unfold packOutsGo
    refine (bwp_consAllocW (hxs x List.mem_cons_self) ht).step ?_
    intro c _ _ _ ⟨_, _, hc, _⟩; replace hc := hc rfl
    have hacc' : (List.range (V x.id :: acc).length).map (spineWord mem (V c.fromConsPtr.id)) =
        V x.id :: acc := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [spineWord, spinePtr, W.fromConsPtr, hc]
      · rw [← hacc]
        simp only [List.length_map, List.length_range]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, spineWord]
        have hstep : spinePtr mem (V c.fromConsPtr.id) (j + 1) = spinePtr mem (V tail.id) j := by
          have : ∀ k p, spinePtr mem p (k + 1) = spinePtr mem (mem p).2 k := by
            intro k; induction k with
            | zero => intro p; rfl
            | succ k ih => intro p; exact congrArg (fun q => (mem q).2) (ih p)
          rw [this, W.fromConsPtr, hc]
        rw [hstep]
    refine (packOutsGo_bwp xs (V x.id :: acc) (by wlt)
      (fun y hy => Nat.lt_of_lt_of_le (hxs y (List.mem_cons_of_mem _ hy)) (by omega)) hacc').weaken ?_
    intro o m _ _ ⟨l₂, ho, hmap⟩
    refine ⟨by omega, ho, ?_⟩
    have hlen : xs.length + (V x.id :: acc).length = (x :: xs).length + acc.length := by simp; omega
    rw [hlen] at hmap
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hmap

private theorem packOuts_bwp {post : DW} {outs : List Wire} {zero : Wire}
    (hp : post.Lt n) (ho : ∀ x ∈ outs, x.id < n) (hz : zero.id < n) :
    SemBWP mem sponge CallOk V g true n es (packOuts post outs zero) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧
      recAt mem (mem (V r.id)).1 = post.v V ∧
      (List.range outs.length).map (spineWord mem (mem (V r.id)).2) = outs.map (fun x => V x.id)) := by
  unfold packOuts
  bfrag allocD_bwp hp with root hroot
  have hrev : ∀ x ∈ outs.reverse, x.id < _ := fun x hx =>
    Nat.lt_of_lt_of_le (ho x (List.mem_reverse.mp hx)) (by omega)
  refine (packOutsGo_bwp outs.reverse [] (tail := zero) (by omega) hrev rfl).step ?_
  intro tail n₂ _ _ ⟨_, htail, hmap⟩
  bstep ret hret
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_, ?_⟩
  · simp only [W.fromConsPtr, hret, W.fromHashPtr]
    exact hroot
  · simp only [W.fromConsPtr, hret]
    simpa [List.length_reverse, List.reverse_reverse] using hmap

end BwpHelpers

/-! ## Region 4 (`RvCfgLeg.merkleProg`) soundness -/

section MerkleSound
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem merkleProg_bwp (hs : IsComp H Q sponge)
    (a0 a1 : Word) (cs : List Word) (_hcs : cs.length = 9)
    (h0 : V 0 = a0) (h1 : V 1 = a1) (hvc : ∀ i < 9, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge CallOk V ⟨11⟩ true 12 es merkleProg (fun _ _ _ =>
      let cur := dgAt cs 0
      let idx := cs.getD 4 0#64
      let root := dgAt cs 5
      (a1 = 0#64 → cur = root) ∧
      (a1 ≠ 0#64 →
        let sib : Dg := ⟨(mem a0).1, (mem a0).2, (mem (a0 + 1#64)).1, (mem (a0 + 1#64)).2⟩
        let left := if idx.getLsbD 0 then sib else cur
        let right := if idx.getLsbD 0 then cur else sib
        Q left right ∧
        ∃ f f' r, CallOk ⟨BitVec.ofNat 64 merkleId, a0 + 2#64, a1 - 1#64, f, r, f', 0#64,
          (H left right).words ++ [idx >>> 1] ++ root.words⟩)) := by
  have hcur : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hroot : (dwAt 7).v V = dgAt cs 5 :=
    Dg.ext (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide)) (hvc 8 (by decide))
  unfold merkleProg
  bstep proofPtr hp
  refine (SemBWP.of_semWP (wp_arg1W .u64 (by omega))).step ?_
  intro depth _ _ _ ⟨_, _, _, _, hd⟩
  refine (SemBWP.of_semWP (wp_carryInW 4 .u64 (by omega))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, hidx⟩
  bstep one h_one
  bstep self h_self
  bstep more h_more
  bstep done h_done
  refine bwp_whenW_bind (by wlt) (fun g₁ n₁ es₁ _ _ => ?_)
  refine (sameD_bwp (x := dwAt 2) (y := dwAt 7) (by dlt) (by dlt)).weaken ?_
  intro _ n₂ es₂ _ ⟨_, hsame⟩
  refine bwp_withGuard_bind (by wlt) (fun g₂ n₃ es₃ _ _ => ?_)
  refine (readSibling_bwp (by wlt)).step ?_
  intro sib _ _ _ ⟨_, h_sib_lt, hsib⟩
  bstep side h_side
  refine (muxD_bwp (by wlt) (h_sib_lt.mono (by omega)) (by dlt)).step ?_
  intro left _ _ _ ⟨_, h_left_lt, h_left⟩
  refine (muxD_bwp (by wlt) (by dlt) (h_sib_lt.mono (by omega))).step ?_
  intro right _ _ _ ⟨_, h_right_lt, h_right⟩
  refine (hashD_bwp hs (h_left_lt.mono (by omega)) h_right_lt).step ?_
  intro next _ _ _ ⟨_, h_next_lt, hnext⟩
  bstep p' hp'
  bstep d' hd'
  bstep idx' hidx'
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt)
    (carry := next.wires ++ [idx'] ++ (dwAt 7).wires) (by
      intro w hw
      simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.lt_of_lt_of_le h_next_lt.a (by omega)
      · exact Nat.lt_of_lt_of_le h_next_lt.b (by omega)
      · exact Nat.lt_of_lt_of_le h_next_lt.c (by omega)
      · exact Nat.lt_of_lt_of_le h_next_lt.d (by omega)
      · wlt
      · wlt
      · wlt
      · wlt
      · wlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  refine .pure fun _ _ _ => ?_
  have hidx_eq : V idx.id = cs.getD 4 0#64 := hidx.trans (hvc 4 (by decide))
  have hm_bit : (V more.id).getLsbD 0 = decide (a1 ≠ 0#64) := by
    rw [h_more, hd, h1]; simp [maskOf_bit]
  have hd_bit : (V done.id).getLsbD 0 = decide (a1 = 0#64) := by
    rw [h_done, BitVec.getLsbD_not, hm_bit]; cases h : decide (a1 = 0#64) <;> simp_all
  constructor
  · intro hz
    have ht : (true && (V done.id).getLsbD 0) = true := by simp [hd_bit, hz]
    simpa only [hcur, hroot] using hsame ht
  · intro hnz
    have ht : (true && (V more.id).getLsbD 0) = true := by simp [hm_bit, hnz]
    have hsib' := hsib ht
    have hnext' := hnext ht
    have hcall' := hcall ht
    have hside_bit : (V side.id).getLsbD 0 = (cs.getD 4 0#64).getLsbD 0 := by
      rw [h_side, hidx_eq]; simp
    rw [hp.2, h0] at hsib'
    have hleft_eq : left.v V = if (cs.getD 4 0#64).getLsbD 0 then
        ⟨(mem a0).1, (mem a0).2, (mem (a0 + 1#64)).1, (mem (a0 + 1#64)).2⟩ else dgAt cs 0 := by
      rw [h_left, hside_bit, hsib', hcur]
    have hright_eq : right.v V = if (cs.getD 4 0#64).getLsbD 0 then
        dgAt cs 0 else ⟨(mem a0).1, (mem a0).2, (mem (a0 + 1#64)).1, (mem (a0 + 1#64)).2⟩ := by
      rw [h_right, hside_bit, hsib', hcur]
    rw [hleft_eq, hright_eq] at hnext'
    have hcarry_eq : (next.wires ++ [idx'] ++ (dwAt 7).wires).map (fun w => V w.id) =
        (H (if (cs.getD 4 0#64).getLsbD 0 then
              ⟨(mem a0).1, (mem a0).2, (mem (a0 + 1#64)).1, (mem (a0 + 1#64)).2⟩ else dgAt cs 0)
           (if (cs.getD 4 0#64).getLsbD 0 then
              dgAt cs 0 else ⟨(mem a0).1, (mem a0).2, (mem (a0 + 1#64)).1, (mem (a0 + 1#64)).2⟩)).words ++
        [cs.getD 4 0#64 >>> 1] ++ (dgAt cs 5).words := by
      have hn : next.wires.map (fun w => V w.id) = (next.v V).words := rfl
      have hr : (dwAt 7).wires.map (fun w => V w.id) = ((dwAt 7).v V).words := rfl
      simp only [List.map_append, List.map_cons, List.map_nil, hn, hr, hnext'.1, hroot, hidx', hidx_eq]
      rfl
    rw [h_self, hp', hp.2, h0, hd', hd, h1, h_one, hcarry_eq] at hcall'
    exact ⟨hnext'.2, _, _, _, hcall'⟩

private theorem buildBook_src_unique (pk : ParsedKey) (states : Nat) (asset : Option UInt64)
    (chk : Option RvCfgLeg.StateCheck) (id : Nat) (hid : id < 6) {src : SemSrc}
    (hsrc : src ∈ (buildBook pk states asset chk).srcs)
    (hreg : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 id) :
    src = (buildBook pk states asset chk).srcs[id]'(by simp [buildBook]; omega) := by
  have hrid : ∀ (k : Nat) (nm : String) (c nc : Nat) (p : SemM (W .u64)),
      (SemM.regionC k nm c nc p).regionId = k :=
    fun k nm c nc p => by rw [(semRegionC_no_slots k nm c nc p).1]
  have hid_eq : ∀ k < 6, BitVec.ofNat 64 k = BitVec.ofNat 64 id → k = id := by
    intro k hk h
    have e := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at e
    omega
  simp only [buildBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : 0 = id := hid_eq 0 (by decide) (by simpa [hrid, entryId] using hreg); subst h; rfl
  · have h : 1 = id := hid_eq 1 (by decide) (by simpa [hrid, RvCfgLeg.frameLoopId] using hreg); subst h; rfl
  · have h : 2 = id := hid_eq 2 (by decide) (by simpa [hrid, RvCfgLeg.memPermId] using hreg); subst h; rfl
  · have h : 3 = id := hid_eq 3 (by decide) (by simpa [hrid, RvCfgLeg.memSortedId] using hreg); subst h; rfl
  · have h : 4 = id := hid_eq 4 (by decide) (by simpa [hrid, merkleId] using hreg); subst h; rfl
  · have h : 5 = id := hid_eq 5 (by decide) (by simpa [hrid, RvCfgLeg.rstepId] using hreg); subst h; rfl

/-- Any accepted call to region `RvCfgLeg.merkleId` (`4`) in ANY `RvCfgLeg.buildBook`
establishes `PathIn` and `climbPath = root` against the heap siblings at `arg0`. -/
theorem rvcfg_merkle_sound (hs : IsComp H Q sponge) (pk : ParsedKey) (states : Nat)
    (asset : Option UInt64) (chk : Option RvCfgLeg.StateCheck) :
    ∀ (d : Nat) (r : SRec),
      BookSem (buildBook pk states asset chk) mem sponge r →
      r.region = BitVec.ofNat 64 merkleId →
      r.status = 0#64 →
      r.arg1.toNat = d →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 d) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 d) =
        dgAt r.carry 5 := by
  intro d
  induction d with
  | zero =>
    intro r hrun hreg hst hd
    cases hrun with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hid, hclen, rs, _, _, hstatus, hfilt, hlogOk⟩ := hruns
      have hsrc' := buildBook_src_unique pk states asset chk merkleId (by decide) hsrc (hid.trans hreg)
      change src = SemM.regionC merkleId "rvcfg_merkle" 1 9 merkleProg at hsrc'
      subst hsrc'
      have hlog : ∀ qr ∈ (evalSrc (SemM.regionC merkleId "rvcfg_merkle" 1 9 merkleProg)
          r.arg0 r.arg1 r.fuelIn r.carry rs).log,
          EnvLogOk mem sponge (BookSem (buildBook pk states asset chk) mem sponge) qr :=
        fun qr hqr => ⟨hlogOk qr hqr, fun c hc =>
          hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
      have hres := meets_of_bwp
        (P := fun a0 a1 cs _ =>
          let cur := dgAt cs 0
          let idx := cs.getD 4 0#64
          let root := dgAt cs 5
          (a1 = 0#64 → cur = root) ∧
          (a1 ≠ 0#64 →
            let sib : Dg := ⟨(mem a0).1, (mem a0).2, (mem (a0 + 1#64)).1, (mem (a0 + 1#64)).2⟩
            let left := if idx.getLsbD 0 then sib else cur
            let right := if idx.getLsbD 0 then cur else sib
            Q left right ∧
            ∃ f f' r, BookSem (buildBook pk states asset chk) mem sponge
              ⟨BitVec.ofNat 64 merkleId, a0 + 2#64, a1 - 1#64, f, r, f', 0#64,
                (H left right).words ++ [idx >>> 1] ++ root.words⟩))
        merkleId "rvcfg_merkle" 1 9 merkleProg
        (fun a0 a1 cs hlen V es₁ h0 h1 hvc => merkleProg_bwp hs a0 a1 cs hlen h0 h1 hvc)
        r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
      have ha1 : r.arg1 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hd)
      exact ⟨trivial, hres.1 ha1⟩
  | succ d ih =>
    intro r hrun hreg hst hd
    cases hrun with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hid, hclen, rs, _, _, hstatus, hfilt, hlogOk⟩ := hruns
      have hsrc' := buildBook_src_unique pk states asset chk merkleId (by decide) hsrc (hid.trans hreg)
      change src = SemM.regionC merkleId "rvcfg_merkle" 1 9 merkleProg at hsrc'
      subst hsrc'
      have hlog : ∀ qr ∈ (evalSrc (SemM.regionC merkleId "rvcfg_merkle" 1 9 merkleProg)
          r.arg0 r.arg1 r.fuelIn r.carry rs).log,
          EnvLogOk mem sponge (BookSem (buildBook pk states asset chk) mem sponge) qr :=
        fun qr hqr => ⟨hlogOk qr hqr, fun c hc =>
          hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
      have hres := meets_of_bwp
        (P := fun a0 a1 cs _ =>
          let cur := dgAt cs 0
          let idx := cs.getD 4 0#64
          let root := dgAt cs 5
          (a1 = 0#64 → cur = root) ∧
          (a1 ≠ 0#64 →
            let sib : Dg := ⟨(mem a0).1, (mem a0).2, (mem (a0 + 1#64)).1, (mem (a0 + 1#64)).2⟩
            let left := if idx.getLsbD 0 then sib else cur
            let right := if idx.getLsbD 0 then cur else sib
            Q left right ∧
            ∃ f f' r, BookSem (buildBook pk states asset chk) mem sponge
              ⟨BitVec.ofNat 64 merkleId, a0 + 2#64, a1 - 1#64, f, r, f', 0#64,
                (H left right).words ++ [idx >>> 1] ++ root.words⟩))
        merkleId "rvcfg_merkle" 1 9 merkleProg
        (fun a0 a1 cs hlen V es₁ h0 h1 hvc => merkleProg_bwp hs a0 a1 cs hlen h0 h1 hvc)
        r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
      have ha1 : r.arg1 ≠ 0#64 := fun hz => by rw [hz] at hd; simp at hd
      obtain ⟨hq, f, f', ret', hc_run⟩ := hres.2 ha1
      have hd' : (r.arg1 - 1#64).toNat = d := by
        rw [BitVec.toNat_sub_of_le (by show 1 ≤ r.arg1.toNat; omega)]
        simp [hd]
      have hsub := ih _ hc_run rfl rfl hd'
      have hdg0 : dgAt ((H (if (r.carry.getD 4 0#64).getLsbD 0 then
          ⟨(mem r.arg0).1, (mem r.arg0).2, (mem (r.arg0 + 1#64)).1, (mem (r.arg0 + 1#64)).2⟩
          else dgAt r.carry 0)
        (if (r.carry.getD 4 0#64).getLsbD 0 then dgAt r.carry 0
          else ⟨(mem r.arg0).1, (mem r.arg0).2, (mem (r.arg0 + 1#64)).1, (mem (r.arg0 + 1#64)).2⟩)).words ++
        [r.carry.getD 4 0#64 >>> 1] ++ (dgAt r.carry 5).words) 0 =
        H (if (r.carry.getD 4 0#64).getLsbD 0 then
            ⟨(mem r.arg0).1, (mem r.arg0).2, (mem (r.arg0 + 1#64)).1, (mem (r.arg0 + 1#64)).2⟩
            else dgAt r.carry 0)
          (if (r.carry.getD 4 0#64).getLsbD 0 then dgAt r.carry 0
            else ⟨(mem r.arg0).1, (mem r.arg0).2, (mem (r.arg0 + 1#64)).1, (mem (r.arg0 + 1#64)).2⟩) := by
        simp [dgAt, Dg.words]
      have hdg5 : dgAt ((H (if (r.carry.getD 4 0#64).getLsbD 0 then
          ⟨(mem r.arg0).1, (mem r.arg0).2, (mem (r.arg0 + 1#64)).1, (mem (r.arg0 + 1#64)).2⟩
          else dgAt r.carry 0)
        (if (r.carry.getD 4 0#64).getLsbD 0 then dgAt r.carry 0
          else ⟨(mem r.arg0).1, (mem r.arg0).2, (mem (r.arg0 + 1#64)).1, (mem (r.arg0 + 1#64)).2⟩)).words ++
        [r.carry.getD 4 0#64 >>> 1] ++ (dgAt r.carry 5).words) 5 = dgAt r.carry 5 := by
        simp [dgAt, Dg.words]
      have hidx4 : (((H (if (r.carry.getD 4 0#64).getLsbD 0 then
          ⟨(mem r.arg0).1, (mem r.arg0).2, (mem (r.arg0 + 1#64)).1, (mem (r.arg0 + 1#64)).2⟩
          else dgAt r.carry 0)
        (if (r.carry.getD 4 0#64).getLsbD 0 then dgAt r.carry 0
          else ⟨(mem r.arg0).1, (mem r.arg0).2, (mem (r.arg0 + 1#64)).1, (mem (r.arg0 + 1#64)).2⟩)).words ++
        [r.carry.getD 4 0#64 >>> 1] ++ (dgAt r.carry 5).words).getD 4 0#64).toNat =
          (r.carry.getD 4 0#64).toNat / 2 := by
        simp [Dg.words, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [hdg0, hdg5, hidx4] at hsub
      have hbit : (r.carry.getD 4 0#64).getLsbD 0 = decide ((r.carry.getD 4 0#64).toNat % 2 = 1) := by
        simp [BitVec.getLsbD, Nat.testBit_zero]
      by_cases hodd : (r.carry.getD 4 0#64).toNat % 2 = 1
      · have hb : (r.carry.getD 4 0#64).getLsbD 0 = true := by rw [hbit]; exact decide_eq_true hodd
        simp only [hb, ↓reduceIte] at hq hsub
        simp only [siblingsAt, PathIn, climbPath, hodd, ↓reduceIte]
        exact ⟨⟨hq, hsub.1⟩, hsub.2⟩
      · have hb : (r.carry.getD 4 0#64).getLsbD 0 = false := by rw [hbit]; exact decide_eq_false hodd
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hq hsub
        simp only [siblingsAt, PathIn, climbPath, hodd, ↓reduceIte]
        exact ⟨⟨hq, hsub.1⟩, hsub.2⟩

end MerkleSound

/-! ## `KvLeg.equal`, `KvLeg.leaf`, `KvLeg.checkTx`, and `KvLeg.check` -/

section KvBwp
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem equal_bwp {a b : DW} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (equal a b) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧ V o.id = maskOf (decide (a.v V = b.v V))) := by
  obtain ⟨_, _, _, _⟩ := ha
  obtain ⟨_, _, _, _⟩ := hb
  unfold equal
  bstep e0 h0
  bstep e1 h1
  bstep ab hab
  bstep e2 h2
  bstep e3 h3
  bstep cd hcd
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro o m _ _ ⟨_, ho, _, hv⟩
  refine ⟨by omega, ho, ?_⟩
  rw [hv, hab, hcd, h0, h1, h2, h3]
  have hand : ∀ p q : Bool, maskOf p &&& maskOf q = maskOf (p && q) := by
    intro p q; cases p <;> cases q <;> rfl
  have hdec : ∀ (p q : Prop) [Decidable p] [Decidable q], (decide p && decide q) = decide (p ∧ q) := by
    intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [hand, hand, hand, hdec, hdec, hdec]
  congr 1
  simp only [DW.v, Dg.mk.injEq, and_assoc]

private theorem leaf_bwp (hs : IsComp H Q sponge) {domain value z : DW} {caller : Dg}
    (hd : domain.Lt n) (hv : value.Lt n) (hz : z.Lt n)
    (hdom : domain.v V = H ⟨leafTag, 0#64, 0#64, 0#64⟩ caller) (hz0 : z.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g true n es (leaf domain value z) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.v V = kvLeaf H caller (value.v V) ∧
      Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ caller) (value.v V)) := by
  unfold leaf
  bfrag equal_bwp hz hv with eq heq
  bfrag hashD_bwp hs (hd.mono (by omega)) (hv.mono (by omega)) with h hh
  refine (muxD_bwp (by wlt) (hz.mono (by omega)) (by dlt)).weaken ?_
  intro o m _ _ ⟨_, ho, hmux⟩
  refine ⟨by omega, ho, ?_, by rw [← hdom]; exact hh.2⟩
  rw [hmux, heq, maskOf_getLsbD_zero, hz0, hh.1, hdom]
  unfold kvLeaf
  by_cases hvz : value.v V = Dg.zero
  · simp [hvz]
  · simp [hvz, Ne.symm hvz]

private def entryAt (mem : Heap) (m : Word) (i : Nat) : Dg × Dg × Dg :=
  let b := m + BitVec.ofNat 64 (4 + 6 * i)
  (recAt mem b, recAt mem (b + 2#64), recAt mem (b + 4#64))

private theorem checkTx_bwp (hs : IsComp H Q sponge)
    {manifest : Wire} {tx caller account action z : DW}
    (hm : manifest.id < n) (htx : tx.Lt n) (hcal : caller.Lt n)
    (hacc : account.Lt n) (hact : action.Lt n) (hz : z.Lt n) (hz0 : z.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g true n es (checkTx manifest tx caller account action z)
      (fun _ m _ => n ≤ m ∧ TxBound H Q (tx.v V) (caller.v V) (account.v V) (action.v V)) := by
  unfold checkTx
  bstep ci hci
  bstep u_ic hlt_ic
  bstep four h4
  bstep u_c4 hlt_c4
  bstep tag htag
  bstep psalt hpsalt
  refine (readD_bwp (by wlt)).step ?_
  intro salt _ _ _ ⟨_, hsalt_lt, hsalt⟩; replace hsalt := hsalt rfl
  refine (chainM_bwp hs [⟨tag, ci.1, z.a, z.a⟩, salt] (x := z) (hz.mono (by omega)) (by
    refine List.forall_mem_cons.2 ⟨⟨by wlt, by wlt, Nat.lt_of_lt_of_le hz.a (by omega), Nat.lt_of_lt_of_le hz.a (by omega)⟩,
      List.forall_mem_cons.2 ⟨hsalt_lt, fun _ h => absurd h List.not_mem_nil⟩⟩)).step ?_
  intro d0 n_d0 _ _ ⟨_, hd0_lt, hd0⟩
  obtain ⟨hd0_eq, hd0_in⟩ := hd0 rfl
  let mBase := V manifest.id
  let cnt := (V ci.1.id).toNat
  let idx := (V ci.2.id).toNat
  let e := entryAt mem mBase
  let ITx : Nat → DW × Array (DW × DW × W .mask) → Nat → Prop := fun i st k =>
    n_d0 ≤ k ∧ st.1.Lt k ∧ st.2.size = i ∧
    (∀ t (ht : t < st.2.size),
      let p := st.2[t]'ht
      p.1.Lt k ∧ p.2.1.Lt k ∧ p.2.2.id < k ∧
      p.1.v V = (e t).1 ∧ p.2.1.v V = (e t).2.1 ∧
      V p.2.2.id = maskOf (decide (t < cnt))) ∧
    st.1.v V = chainFrom H (d0.v V) (((List.range (min i cnt)).map e).map fun (w, a, r) => H (H w a) r) ∧
    ChainIn H Q (d0.v V) (((List.range (min i cnt)).map e).map fun (w, a, r) => H (H w a) r) ∧
    (∀ j < i, j < cnt →
      (e j).1 ≠ (e j).2.1 ∧ (e j).1 ≠ account.v V ∧ (e j).2.1 ≠ caller.v V ∧
      ((e j).2.1 = account.v V ↔ j = idx) ∧ ((e j).1 = caller.v V ↔ j = idx)) ∧
    (∀ j < i, j = idx → (e j).2.2 = action.v V)
  have hITx0 : ITx 0 (d0, #[]) n_d0 :=
    ⟨Nat.le_refl _, hd0_lt, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
     rfl, trivial, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine (bwp_forIn_range0 3 (d0, (#[] : Array (DW × DW × W .mask))) _ ITx hITx0 ?_).step ?_
  · intro i st n₁ es₁ hilt ⟨hn₁, hdig_lt, hsz, hpairs, hdig_eq, hdig_in, hroles, hact_eq⟩
    rcases st with ⟨dig, pairs⟩
    dsimp only at hdig_lt hsz hpairs hdig_eq hdig_in ⊢
    bstep j hj
    bstep active hact_v
    bstep chosen hcho_v
    bstep p hp
    refine (readD_bwp (by wlt)).step ?_
    intro who _ _ _ ⟨_, hwho_lt, hwho⟩; replace hwho := hwho rfl
    bstep p2 hp2
    refine (readD_bwp (by wlt)).step ?_
    intro acct _ _ _ ⟨_, hacct_lt, hacct⟩; replace hacct := hacct rfl
    bstep p4 hp4
    refine (readD_bwp (by wlt)).step ?_
    intro args _ _ _ ⟨_, hargs_lt, hargs⟩; replace hargs := hargs rfl
    refine bwp_whenW_bind (by wlt) (fun _ _ _ _ _ => ?_)
    refine (equal_bwp (hwho_lt.mono (by omega)) (hacct_lt.mono (by omega))).step ?_
    intro e1 _ _ _ ⟨_, _, he1⟩
    bstep ne1 hne1
    bstep r1 hr1
    refine (equal_bwp (hwho_lt.mono (by omega)) (hacc.mono (by omega))).step ?_
    intro e2 _ _ _ ⟨_, _, he2⟩
    bstep ne2 hne2
    bstep r2 hr2
    refine (equal_bwp (hacct_lt.mono (by omega)) (hcal.mono (by omega))).step ?_
    intro e3 _ _ _ ⟨_, _, he3⟩
    bstep ne3 hne3
    bstep r3 hr3
    refine (equal_bwp (hacct_lt.mono (by omega)) (hacc.mono (by omega))).step ?_
    intro e4 _ _ _ ⟨_, _, he4⟩
    bstep r4 hr4
    refine (equal_bwp (hwho_lt.mono (by omega)) (hcal.mono (by omega))).step ?_
    intro e5 _ _ _ ⟨_, _, he5⟩
    refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
    intro _ _ _ _ ⟨_, _, hr5⟩
    refine bwp_whenW_bind (by wlt) (fun _ _ _ _ _ => ?_)
    refine (sameD_bwp (hargs_lt.mono (by omega)) (hact.mono (by omega))).weaken ?_
    intro _ _ _ _ ⟨_, hsame⟩
    refine (hashD_bwp hs (hwho_lt.mono (by omega)) (hacct_lt.mono (by omega))).step ?_
    intro hwa _ _ _ ⟨_, hhwa_lt, hhwa⟩; replace hhwa := hhwa rfl
    refine (hashD_bwp hs hhwa_lt (hargs_lt.mono (by omega))).step ?_
    intro item _ _ _ ⟨_, hitem_lt, hitem⟩; replace hitem := hitem rfl
    refine (hashD_bwp hs (hdig_lt.mono (by omega)) hitem_lt).step ?_
    intro dh _ _ _ ⟨_, hdh_lt, hdh⟩; replace hdh := hdh rfl
    refine (muxD_bwp (by wlt) hdh_lt (hdig_lt.mono (by omega))).step ?_
    intro dig' _ _ _ ⟨_, hdig'_lt, hdig'⟩
    refine .pure fun _ _ _ => ?_
    have hj_nat : (V j.id).toNat = i := by rw [hj, BitVec.toNat_ofNat]; omega
    have hact_m : V active.id = maskOf (decide (i < cnt)) := by rw [hact_v, hj_nat]
    have hcho_m : V chosen.id = maskOf (decide (i = idx)) := by
      rw [hcho_v, hj]; congr 1
      by_cases h : i = idx
      · have hb : BitVec.ofNat 64 i = V ci.2.id := BitVec.eq_of_toNat_eq (by simp; omega)
        rw [hb, h]; simp
      · have hb : BitVec.ofNat 64 i ≠ V ci.2.id := fun e => h (by
          have := congrArg BitVec.toNat e; simp at this; omega)
        simp [h, hb]
    have hwho_e : who.v V = (e i).1 := by simpa [e, entryAt, mBase, hp] using hwho
    have hacct_e : acct.v V = (e i).2.1 := by simpa [e, entryAt, mBase, hp2, hp] using hacct
    have hargs_e : args.v V = (e i).2.2 := by simpa [e, entryAt, mBase, hp4, hp] using hargs
    have hmask_inj : ∀ p q : Bool, maskOf p = maskOf q → p = q := by
      intro p q h; cases p <;> cases q <;> first | rfl | exact absurd h (by decide)
    refine ⟨by omega, by omega, hdig'_lt, by simp [Array.size_push, hsz], ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [array_push_one pairs (who, acct, active) ht]
      by_cases ht1 : t < pairs.size
      · rw [dite_eq_left ht1]
        have hp_t := hpairs t ht1
        exact ⟨hp_t.1.mono (by omega), hp_t.2.1.mono (by omega),
          Nat.lt_of_lt_of_le hp_t.2.2.1 (by omega), hp_t.2.2.2⟩
      · rw [dite_eq_right ht1]
        have hti : t = i := by simp [Array.size_push, hsz] at ht; omega
        subst hti
        exact ⟨hwho_lt.mono (by omega), hacct_lt.mono (by omega), by wlt, hwho_e, hacct_e, hact_m⟩
    · rw [hdig', hact_m, maskOf_getLsbD_zero, hdh.1, hitem.1, hhwa.1, hwho_e, hacct_e, hargs_e, hdig_eq]
      by_cases hic : i < cnt
      · have hmin : min (i + 1) cnt = min i cnt + 1 := by omega
        have hmin_i : min i cnt = i := by omega
        rw [ite_eq_left (decide_eq_true hic), hmin, List.range_succ, List.map_append, List.map_append,
          List.map_singleton, List.map_singleton, chainFrom_append, hmin_i]
        rfl
      · have hmin : min (i + 1) cnt = min i cnt := by omega
        rw [ite_eq_right (by simp [hic]), hmin]
    · by_cases hic : i < cnt
      · have hmin : min (i + 1) cnt = min i cnt + 1 := by omega
        have hmin_i : min i cnt = i := by omega
        rw [hmin, List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
        refine chainIn_append hdig_in ?_
        rw [← hdig_eq, hmin_i]
        exact ⟨by simpa [hitem.1, hhwa.1, hwho_e, hacct_e, hargs_e] using hdh.2, trivial⟩
      · have hmin : min (i + 1) cnt = min i cnt := by omega
        rw [hmin]; exact hdig_in
    · intro j hj hjc
      by_cases hji : j < i
      · exact hroles j hji hjc
      · have hjeq : j = i := by omega
        subst hjeq
        have hgt : (true && (V active.id).getLsbD 0) = true := by simp [hact_m, hjc]
        have h1 := hr1 hgt; rw [hne1, he1, BitVec.getLsbD_not, maskOf_getLsbD_zero, hwho_e, hacct_e] at h1
        have h2 := hr2 hgt; rw [hne2, he2, BitVec.getLsbD_not, maskOf_getLsbD_zero, hwho_e] at h2
        have h3 := hr3 hgt; rw [hne3, he3, BitVec.getLsbD_not, maskOf_getLsbD_zero, hacct_e] at h3
        have h4 := hmask_inj _ _ (he4.symm.trans ((hr4 hgt).trans hcho_m))
        have h5 := hmask_inj _ _ (he5.symm.trans ((hr5 hgt).trans hcho_m))
        rw [hacct_e] at h4; rw [hwho_e] at h5
        refine ⟨fun q => by simp [q] at h1, fun q => by simp [q] at h2, fun q => by simp [q] at h3,
          by simpa [decide_eq_decide] using h4, by simpa [decide_eq_decide] using h5⟩
    · intro j hj hjeq
      by_cases hji : j < i
      · exact hact_eq j hji hjeq
      · have hji' : j = i := by omega
        subst hji'
        have hgt : (true && (V chosen.id).getLsbD 0) = true := by simp [hcho_m, hjeq]
        exact hargs_e.symm.trans (hsame hgt)
  -- Loop 1 done; compute `name0 = H z (H digest z)` and run Loop 2 over `pairs`.
  intro st1 n_l1 _ _ ⟨_, hn_l1, hdig_lt, hsz, hpairs, hdig_eq, hdig_in, hroles, hact_eq⟩
  rcases st1 with ⟨dig, pairs⟩
  dsimp only at hdig_lt hsz hpairs hdig_eq hdig_in ⊢
  refine (hashD_bwp hs hdig_lt (hz.mono (by omega))).step ?_
  intro hdz _ _ _ ⟨_, hhdz_lt, hhdz⟩; replace hhdz := hhdz rfl
  refine (hashD_bwp hs (hz.mono (by omega)) hhdz_lt).step ?_
  intro name0 n_nm0 _ _ ⟨_, hname0_lt, hname0⟩; replace hname0 := hname0 rfl
  rw [← Array.forIn_toList]
  let IName : List (DW × DW × W .mask) → DW → Nat → Prop := fun done nm k =>
    n_nm0 ≤ k ∧ nm.Lt k ∧
    let accs := (done.filter fun p => (V p.2.2.id).getLsbD 0).flatMap fun p => [p.1.v V, p.2.1.v V]
    nm.v V = chainFrom H (name0.v V) accs ∧ ChainIn H Q (name0.v V) accs
  have hIName0 : IName [] name0 n_nm0 := ⟨Nat.le_refl _, hname0_lt, rfl, trivial⟩
  refine (bwp_forIn_list pairs.toList _ IName [] name0 hIName0 ?_).step ?_
  · intro pre x post nm n₂ es₂ heq ⟨hn₂, hnm_lt, hnm_v, hnm_in⟩
    rcases x with ⟨who, acct, active⟩
    have hx_mem : (who, acct, active) ∈ pairs.toList := by
      have : (who, acct, active) ∈ [] ++ pairs.toList := by rw [heq]; simp
      simpa using this
    obtain ⟨t, ht, hxt⟩ := List.mem_iff_getElem.mp hx_mem
    have hp_t := hpairs t (by simpa using ht)
    have hpx : pairs[t]'(by simpa using ht) = (who, acct, active) := by simpa using hxt
    rw [hpx] at hp_t
    dsimp only
    refine (chainM_bwp hs [who, acct] hnm_lt
      (List.forall_mem_cons.2 ⟨hp_t.1.mono (by omega),
        List.forall_mem_cons.2 ⟨hp_t.2.1.mono (by omega), fun _ h => absurd h List.not_mem_nil⟩⟩)).step ?_
    intro nmc _ _ _ ⟨_, hnmc_lt, hnmc⟩; replace hnmc := hnmc rfl
    refine (muxD_bwp (Nat.lt_of_lt_of_le hp_t.2.2.1 (by omega)) hnmc_lt (hnm_lt.mono (by omega))).step ?_
    intro nm' _ _ _ ⟨_, hnm'_lt, hnm'⟩
    refine .pure fun _ _ _ => ⟨by omega, by omega, hnm'_lt, ?_, ?_⟩
    · rw [hnm']
      by_cases ha : (V active.id).getLsbD 0 = true
      · simp only [ha, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, chainFrom_append]
        simpa [hnm_v] using hnmc.1
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.filter_cons,
          List.filter_nil, List.append_nil]
        exact hnm_v
    · by_cases ha : (V active.id).getLsbD 0 = true
      · simp only [ha, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine chainIn_append hnm_in ?_
        rw [← hnm_v]
        exact hnmc.2
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.filter_cons,
          List.filter_nil, List.append_nil]
        exact hnm_in
  intro nameF _ _ _ ⟨_, _, hnmF_lt, hnmF_v, hnmF_in⟩
  refine (sameD_bwp (htx.mono (by omega)) hnmF_lt).weaken ?_
  intro _ m _ _ ⟨_, hsame⟩
  have htx_eq_nmF := hsame rfl
  rw [h4] at hlt_c4
  have hcnt_lt4 : cnt < 4 := by simpa [cnt] using hlt_c4
  have hidx_lt : idx < cnt := hlt_ic
  have hmin3 : min 3 cnt = cnt := by omega
  let ts : List (Dg × Dg × Dg) := (List.range cnt).map e
  have hza : V z.a.id = 0#64 := congrArg Dg.a hz0
  have hci1 : V ci.1.id = w64 cnt := by simp [cnt, w64]
  have hblk0 : DW.v V ⟨tag, ci.1, z.a, z.a⟩ = ⟨txManifestTag, w64 cnt, 0#64, 0#64⟩ :=
    Dg.ext htag hci1 hza hza
  have hsalt' : salt.v V = recAt mem (mBase + 2#64) := by simpa [mBase, hpsalt] using hsalt
  have hd0_val : d0.v V = H (H Dg.zero ⟨txManifestTag, w64 cnt, 0#64, 0#64⟩)
      (recAt mem (mBase + 2#64)) := by
    simp only [List.map_cons, List.map_nil, chainFrom, List.foldl_cons, List.foldl_nil,
      hz0, hblk0, hsalt'] at hd0_eq
    exact hd0_eq
  have hd0_in' : Q Dg.zero ⟨txManifestTag, w64 cnt, 0#64, 0#64⟩ ∧
      Q (H Dg.zero ⟨txManifestTag, w64 cnt, 0#64, 0#64⟩) (recAt mem (mBase + 2#64)) := by
    simp only [List.map_cons, List.map_nil, ChainIn, hz0, hblk0, hsalt'] at hd0_in
    exact ⟨hd0_in.1, hd0_in.2.1⟩
  have hdig_ts : dig.v V = txManifestDigest H (recAt mem (mBase + 2#64)) ts := by
    rw [hdig_eq, hmin3, hd0_val]
    simp [txManifestDigest, chain, chainFrom, ts, List.length_map, List.length_range]
  have hfilt_eq : (([] ++ pairs.toList).filter fun (p : DW × DW × W .mask) => (V p.2.2.id).getLsbD 0).flatMap
      (fun (p : DW × DW × W .mask) => [p.1.v V, p.2.1.v V]) = ts.flatMap (fun (w, a, _) => [w, a]) := by
    have hp_list : pairs.toList = [pairs[0]'(by omega), pairs[1]'(by omega), pairs[2]'(by omega)] := by
      apply List.ext_getElem
      · simp [hsz]
      · intro t ht1 _
        have : t = 0 ∨ t = 1 ∨ t = 2 := by simp [hsz] at ht1; omega
        rcases this with rfl | rfl | rfl <;> rfl
    have h0 := (hpairs 0 (by omega)).2.2.2
    have h1 := (hpairs 1 (by omega)).2.2.2
    have h2 := (hpairs 2 (by omega)).2.2.2
    have hcnt_cases : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 := by omega
    rw [List.nil_append, hp_list]
    rcases hcnt_cases with hc | hc | hc <;>
      simp [ts, hc, List.range_succ, h0, h1, h2]
  refine ⟨by omega, recAt mem (mBase + 2#64), ts, idx, {
    len_pos := by simp [ts]; omega
    len_le := by simp [ts]; omega
    idx_lt := by simp [ts]; omega
    at_idx := by
      have hr := hroles idx (by omega) hidx_lt
      have ha := hact_eq idx (by omega) rfl
      have hw : (e idx).1 = caller.v V := hr.2.2.2.2.mpr rfl
      have hacc_i : (e idx).2.1 = account.v V := hr.2.2.2.1.mpr rfl
      simp only [ts, List.getElem?_map, List.getElem?_range hidx_lt, Option.map_some]
      congr 1
      exact Prod.ext hw (Prod.ext hacc_i ha)
    caller_ne_account := by
      have hr := hroles idx (by omega) hidx_lt
      rw [← hr.2.2.2.2.mpr rfl, ← hr.2.2.2.1.mpr rfl]
      exact hr.1
    unique_roles := by
      intro j hj w a act hget
      simp only [ts, List.length_map, List.length_range] at hj
      simp only [ts, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hget
      have hr := hroles j (by omega) hj
      rw [hget] at hr
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2, hr.2.2.2.1⟩
    tx_eq := by
      rw [htx_eq_nmF, hnmF_v, hfilt_eq, hname0.1, hhdz.1, hz0, hdig_ts]
      rfl
    tx_in := by
      have hq0 : Q (txManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero := by
        rw [← hdig_ts, ← hz0]; exact hhdz.2
      have hq1 : Q Dg.zero (H (txManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero) := by
        rw [← hdig_ts, ← hz0, ← hhdz.1]; exact hname0.2
      have hq2 : ChainIn H Q (H Dg.zero (H (txManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero))
          (ts.flatMap fun (w, a, _) => [w, a]) := by
        rw [← hfilt_eq, ← hdig_ts, ← hz0, ← hhdz.1, ← hname0.1]
        exact hnmF_in
      exact ⟨trivial, hq0, hq1, hq2⟩
    manifest_in := by
      rw [hmin3] at hdig_in
      have hlen_ts : ts.length = cnt := by simp [ts]
      rw [hlen_ts]
      exact ⟨hd0_in'.1, hd0_in'.2, by simpa [hd0_val, ts] using hdig_in⟩
  }⟩

/-- Helper: `RowsStep` snoc (append one row at the end). -/
private theorem rowsStep_snoc {H : Comp} {Q : Asked} {caller r mid post : Dg}
    {rows : List KvRow} {row : KvRow}
    (h1 : RowsStep H Q caller r mid rows)
    (hsib : row.sibs.length = 32) (hlt : row.key.toNat < 2 ^ 32)
    (hqo : Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ caller) row.oldVal)
    (hqn : Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ caller) row.newVal)
    (ho : PathIn H Q (kvLeaf H caller row.oldVal) row.key.toNat row.sibs)
    (hco : climbPath H (kvLeaf H caller row.oldVal) row.key.toNat row.sibs = mid)
    (hn : PathIn H Q (kvLeaf H caller row.newVal) row.key.toNat row.sibs)
    (hcn : climbPath H (kvLeaf H caller row.newVal) row.key.toNat row.sibs = post) :
    RowsStep H Q caller r post (rows ++ [row]) := by
  induction h1 with
  | nil =>
    exact RowsStep.cons hsib hlt hqo hqn ho hco hn hcn RowsStep.nil
  | cons a b c d e f g h _ ih =>
    exact RowsStep.cons a b c d e f g h (ih hco)

/-- `SemBWP` contract for `KvLeg.check`, assuming `CallOk` implies `merkleId` soundness. -/
private theorem check_bwp (hs : IsComp H Q sponge)
    (hmerkle : ∀ r, CallOk r → r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
        dgAt r.carry 5)
    (slots : Nat) (asset : UInt64)
    {ptr len : Wire} {input output : List Wire}
    (hn11 : 11 ≤ n)
    (hptr : ptr.id < n) (hlen : len.id < n)
    (hin_len : input.length = 5 * slots + 14)
    (hout_len : output.length = 5 * slots + 2)
    (hin_lt : ∀ w ∈ input, w.id < n)
    (hout_lt : ∀ w ∈ output, w.id < n)
    (hin_val : ∀ j (hj : j < input.length), V (input[j]'hj).id = wordAt mem (V ptr.id) j)
    {outBase : Word}
    (hout_val : ∀ j (hj : j < output.length), V (output[j]'hj).id = wordAt mem outBase j) :
    SemBWP mem sponge CallOk V g true n es (check slots asset ptr len input output) (fun post m _ =>
      n ≤ m ∧ post.Lt m ∧
      V len.id = w64 (8 * (5 * slots + 22)) ∧
      let inBase := V ptr.id
      let cash := wordAt mem outBase (5 * slots)
      let amount := wordAt mem outBase (5 * slots + 1)
      let tx := dgWordAt mem inBase (5 * slots)
      let account := dgWordAt mem inBase (5 * slots + 6)
      let caller := dgWordAt mem inBase (5 * slots + 14)
      let arg := wordAt mem inBase (5 * slots + 21)
      ∃ rows : List KvRow,
        rows.length = slots ∧
        Q ⟨asset.toBitVec, cash, amount, arg⟩ (mosaicStateRoot H (rows.map (·.key))) ∧
        TxBound H Q tx caller account
          (H ⟨asset.toBitVec, cash, amount, arg⟩ (mosaicStateRoot H (rows.map (·.key)))) ∧
        Q ⟨leafTag, 0#64, 0#64, 0#64⟩ caller ∧
        (∀ r ∈ rows, r.key.toNat < 2 ^ 32) ∧
        (∀ i j, i < j → (hi : i < rows.length) → (hj : j < rows.length) →
          (rows[i]'hi).key.toNat < (rows[j]'hj).key.toNat) ∧
        RowsStep H Q caller ((dwAt 2).v V) (post.v V) rows ∧
        (∀ i (hi : i < rows.length),
          let r := rows[i]'hi
          r.key = wordAt mem inBase (5 * i) ∧
          r.key = wordAt mem outBase (5 * i) ∧
          r.oldVal = dgWordAt mem inBase (5 * i + 1) ∧
          r.newVal = dgWordAt mem outBase (5 * i + 1))) := by
  unfold check
  bstep zero hz0
  bstep wantLen hwant
  bstep u_len hlen_eq
  let offset := 5 * slots + RvCfgLeg.placeWords
  let loIdx := offset / 2
  let hiIdx := (offset + 9) / 2
  let Isuf : Nat → Array Wire → Nat → Prop := fun i arr k =>
    n ≤ k ∧ zero.id < k ∧ arr.size = 2 * (i - loIdx) ∧
    (∀ t (ht : t < arr.size), (arr[t]'ht).id < k ∧
      V (arr[t]'ht).id = wordAt mem (V ptr.id) (2 * loIdx + t))
  refine (bwp_forIn_range loIdx hiIdx (#[] : Array Wire) _ Isuf
    ⟨by omega, by omega, by simp, fun t ht => absurd ht (Nat.not_lt_zero _)⟩ ?_).step ?_
  · intro i arr n₁ es₁ hge hlt ⟨hn₁, hzz₁, hsz, harr⟩
    bstep p hp
    bstep lh hlh
    refine .pure fun _ _ _ => ⟨by omega, by omega, by omega, ?_, ?_⟩
    · simp only [Array.size_push, hsz]; omega
    · intro t ht
      rw [array_push_two arr lh.1 lh.2 ht]
      by_cases ht1 : t < arr.size
      · rw [dite_eq_left ht1]
        exact ⟨Nat.lt_of_lt_of_le (harr t ht1).1 (by omega), (harr t ht1).2⟩
      · by_cases ht2 : t = arr.size
        · rw [dite_eq_right ht1, ite_eq_left ht2]
          refine ⟨by wlt, ?_⟩
          simp only [wordAt, ht2, hsz, show (2 * loIdx + 2 * (i - loIdx)) % 2 = 0 by omega,
            show (2 * loIdx + 2 * (i - loIdx)) / 2 = i by omega, ↓reduceIte, hlh.1, W.toConsPtr, hp]
        · rw [dite_eq_right ht1, ite_eq_right ht2]
          have ht3 : t = 2 * (i - loIdx) + 1 := by simp [Array.size_push, hsz] at ht; omega
          refine ⟨by wlt, ?_⟩
          simp only [wordAt, ht3, show (2 * loIdx + (2 * (i - loIdx) + 1)) % 2 = 1 by omega,
            show (2 * loIdx + (2 * (i - loIdx) + 1)) / 2 = i by omega,
            show (1 = 0) ↔ False by decide, ↓reduceIte, hlh.2, W.toConsPtr, hp]
  intro suffix n_suf _ _ ⟨_, hn_suf, hzz_suf, hsuf_sz, hsuf_get⟩
  have hmax_suf : max loIdx hiIdx = hiIdx := by omega
  rw [hmax_suf] at hsuf_sz
  have htail_lt : ∀ j < 8, (suffix.getD (j + offset % 2) zero).id < n_suf := by
    intro j hj
    have hidx : j + offset % 2 < suffix.size := by omega
    simp only [Array.getD, hidx, ↓reduceDIte]
    exact (hsuf_get _ hidx).1
  have htail_val : ∀ j < 8,
      V (suffix.getD (j + offset % 2) zero).id = wordAt mem (V ptr.id) (offset + j) := by
    intro j hj
    have hidx : j + offset % 2 < suffix.size := by omega
    simp only [Array.getD, hidx, ↓reduceDIte]
    simpa [show 2 * loIdx + (j + offset % 2) = offset + j by omega] using (hsuf_get _ hidx).2
  have hatW_lt : ∀ j, (input.getD j zero).id < n_suf := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : input[j]? with
    | none => exact hzz_suf
    | some x => exact Nat.lt_of_lt_of_le (hin_lt x (List.mem_of_getElem? h)) hn_suf
  have houtW_lt : ∀ j, (output.getD j zero).id < n_suf := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : output[j]? with
    | none => exact hzz_suf
    | some x => exact Nat.lt_of_lt_of_le (hout_lt x (List.mem_of_getElem? h)) hn_suf
  have hatW_val : ∀ j < 5 * slots + 14, V (input.getD j zero).id = wordAt mem (V ptr.id) j := by
    intro j hj
    have hj' : j < input.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    exact hin_val j hj'
  have houtW_val : ∀ j < 5 * slots + 2, V (output.getD j zero).id = wordAt mem outBase j := by
    intro j hj
    have hj' : j < output.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    exact hout_val j hj'
  bstep assetW hassetW
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (htail_lt 4 (by decide)) (by omega)) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hpa⟩; replace hpa := hpa rfl
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (htail_lt 5 (by decide)) (by omega)) (Nat.lt_of_lt_of_le (houtW_lt (5 * slots)) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hpb⟩; replace hpb := hpb rfl
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (htail_lt 6 (by decide)) (by omega)) (Nat.lt_of_lt_of_le (houtW_lt (5 * slots + 1)) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hpc⟩; replace hpc := hpc rfl
  bstep six h6
  bstep pm hpm
  refine (commit_bwp hs (words := (List.range slots).map fun i => input.getD (5 * i) zero)
    (fun w hw => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact Nat.lt_of_lt_of_le (hatW_lt (5 * i)) (by omega))
    (by wlt) hz0).step ?_
  intro keysC _ _ _ ⟨_, hkeysC_lt, hkeysC⟩
  refine (hashD_bwp hs (x := ⟨suffix.getD (4 + offset % 2) zero, suffix.getD (5 + offset % 2) zero,
      suffix.getD (6 + offset % 2) zero, suffix.getD (7 + offset % 2) zero⟩)
    ⟨Nat.lt_of_lt_of_le (htail_lt 4 (by decide)) (by omega),
     Nat.lt_of_lt_of_le (htail_lt 5 (by decide)) (by omega),
     Nat.lt_of_lt_of_le (htail_lt 6 (by decide)) (by omega),
     Nat.lt_of_lt_of_le (htail_lt 7 (by decide)) (by omega)⟩
    hkeysC_lt).step ?_
  intro action n_act _ _ ⟨_, haction_lt, haction⟩; replace haction := haction rfl
  have hcaller_lt : (⟨suffix.getD (0 + offset % 2) zero, suffix.getD (1 + offset % 2) zero,
      suffix.getD (2 + offset % 2) zero, suffix.getD (3 + offset % 2) zero⟩ : DW).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (htail_lt 0 (by decide)) (by omega),
     Nat.lt_of_lt_of_le (htail_lt 1 (by decide)) (by omega),
     Nat.lt_of_lt_of_le (htail_lt 2 (by decide)) (by omega),
     Nat.lt_of_lt_of_le (htail_lt 3 (by decide)) (by omega)⟩
  have htx_lt : (⟨input.getD (5 * slots) zero, input.getD (5 * slots + 1) zero,
      input.getD (5 * slots + 2) zero, input.getD (5 * slots + 3) zero⟩ : DW).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
     Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
  have haccount_lt : (⟨input.getD (5 * slots + 6) zero, input.getD (5 * slots + 7) zero,
      input.getD (5 * slots + 8) zero, input.getD (5 * slots + 9) zero⟩ : DW).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
     Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
  refine (checkTx_bwp hs (z := ⟨zero, zero, zero, zero⟩) (by wlt) htx_lt hcaller_lt haccount_lt haction_lt
    ⟨by wlt, by wlt, by wlt, by wlt⟩ (Dg.ext hz0 hz0 hz0 hz0)).step ?_
  intro _ _ _ _ ⟨_, htx_bound⟩
  bstep ltag hltag
  refine (hashD_bwp hs ⟨by wlt, by wlt, by wlt, by wlt⟩ (hcaller_lt.mono (by omega))).step ?_
  intro domain _ _ _ ⟨_, hdomain_lt, hdomain⟩; replace hdomain := hdomain rfl
  bstep regionW hregW
  bstep depthW hdepW
  have hcaller_eq : DW.v V ⟨suffix.getD (0 + offset % 2) zero, suffix.getD (1 + offset % 2) zero,
      suffix.getD (2 + offset % 2) zero, suffix.getD (3 + offset % 2) zero⟩ =
      dgWordAt mem (V ptr.id) (5 * slots + 14) :=
    Dg.ext (htail_val 0 (by decide)) (htail_val 1 (by decide))
           (htail_val 2 (by decide)) (htail_val 3 (by decide))
  have hltag_dg : DW.v V ⟨ltag, zero, zero, zero⟩ = ⟨leafTag, 0#64, 0#64, 0#64⟩ :=
    Dg.ext hltag hz0 hz0 hz0
  have hdom_eq : domain.v V = H ⟨leafTag, 0#64, 0#64, 0#64⟩ (dgWordAt mem (V ptr.id) (5 * slots + 14)) := by
    rw [hdomain.1, hltag_dg, hcaller_eq]
  have hdom_asked : Q ⟨leafTag, 0#64, 0#64, 0#64⟩ (dgWordAt mem (V ptr.id) (5 * slots + 14)) := by
    rw [← hltag_dg, ← hcaller_eq]; exact hdomain.2
  let Irow : Nat → DW → Nat → Prop := fun i root k =>
    n_suf ≤ k ∧ root.Lt k ∧ domain.Lt k ∧ regionW.id < k ∧ depthW.id < k ∧
    pm.1.id < k ∧ zero.id < k ∧
    ∃ rows : List KvRow,
      rows.length = i ∧
      (∀ r ∈ rows, r.key.toNat < 2 ^ 32) ∧
      (∀ a b, a < b → (ha : a < rows.length) → (hb : b < rows.length) →
        (rows[a]'ha).key.toNat < (rows[b]'hb).key.toNat) ∧
      RowsStep H Q (dgWordAt mem (V ptr.id) (5 * slots + 14)) ((dwAt 2).v V) (root.v V) rows ∧
      (∀ t (ht : t < rows.length),
        let r := rows[t]'ht
        r.key = wordAt mem (V ptr.id) (5 * t) ∧
        r.key = wordAt mem outBase (5 * t) ∧
        r.oldVal = dgWordAt mem (V ptr.id) (5 * t + 1) ∧
        r.newVal = dgWordAt mem outBase (5 * t + 1))
  refine (bwp_forIn_range0 slots (dwAt 2) _ Irow
    ⟨by omega, by dlt, hdomain_lt.mono (by omega), by wlt, by wlt, by wlt, by wlt,
     [], rfl, fun _ h => absurd h List.not_mem_nil,
     fun _ _ _ ha => absurd ha (Nat.not_lt_zero _),
     RowsStep.nil, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩ ?_).step ?_
  · intro i root n₁ es₁ hilt ⟨hn₁, hrt_lt, hdm_lt, hrg_lt, hdp_lt, hpm_lt, hzz_lt,
      rows, hrows_len, hkeys_lt, hstrict, hchain, hio⟩
    bstep bound32 hb32
    refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le (hatW_lt (5 * i)) (by omega)) (by wlt))).step ?_
    intro _ n_b es_b _ ⟨_, _, hk_lt32⟩; replace hk_lt32 := hk_lt32 rfl
    have htail : ∀ (n₂ : Nat) (es₂ : ESt) (_ : n₁ ≤ n₂)
        (hord : i > 0 → (wordAt mem (V ptr.id) (5 * (i - 1))).toNat < (wordAt mem (V ptr.id) (5 * i)).toNat),
        SemBWP mem sponge CallOk V g true n₂ es₂
          (do
            requireEqW (output.getD (5 * i) zero) (input.getD (5 * i) zero)
            let p ← addKW pm.1 (BitVec.ofNat 64 (66 * i))
            let next ← readD p
            let siblings ← addKW p 2#64
            let old ← leaf domain ⟨input.getD (5 * i + 1) zero, input.getD (5 * i + 1 + 1) zero,
                input.getD (5 * i + 1 + 2) zero, input.getD (5 * i + 1 + 3) zero⟩ ⟨zero, zero, zero, zero⟩
            let new ← leaf domain ⟨output.getD (5 * i + 1) zero, output.getD (5 * i + 1 + 1) zero,
                output.getD (5 * i + 1 + 2) zero, output.getD (5 * i + 1 + 3) zero⟩ ⟨zero, zero, zero, zero⟩
            let _ ← callW regionW siblings depthW (old.wires ++ [input.getD (5 * i) zero] ++ root.wires)
            let _ ← callW regionW siblings depthW (new.wires ++ [input.getD (5 * i) zero] ++ next.wires)
            pure (ForInStep.yield next))
          (fun st n₃ _ => n₁ ≤ n₃ ∧ match st with
            | .yield a => Irow (i + 1) a n₃
            | .done _ => False) := by
      intro n₂ es₂ hle₂ hord
      refine (SemBWP.of_semWP (wp_requireEqW
        (Nat.lt_of_lt_of_le (houtW_lt (5 * i)) (by omega))
        (Nat.lt_of_lt_of_le (hatW_lt (5 * i)) (by omega)))).step ?_
      intro _ _ _ _ ⟨_, _, hout_key_eq⟩; replace hout_key_eq := hout_key_eq rfl
      bstep p hp
      refine (readD_bwp (by wlt)).step ?_
      intro next _ _ _ ⟨_, hnext_lt, hnext⟩; replace hnext := hnext rfl
      bstep sibs hsibs
      refine (leaf_bwp hs (hdm_lt.mono (by omega))
        ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
         Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
        ⟨by wlt, by wlt, by wlt, by wlt⟩ hdom_eq (by simp [DW.v, hz0]; rfl)).step ?_
      intro oldL _ _ _ ⟨_, holdL_lt, holdL⟩
      refine (leaf_bwp hs (hdm_lt.mono (by omega))
        ⟨Nat.lt_of_lt_of_le (houtW_lt _) (by omega), Nat.lt_of_lt_of_le (houtW_lt _) (by omega),
         Nat.lt_of_lt_of_le (houtW_lt _) (by omega), Nat.lt_of_lt_of_le (houtW_lt _) (by omega)⟩
        ⟨by wlt, by wlt, by wlt, by wlt⟩ hdom_eq (by simp [DW.v, hz0]; rfl)).step ?_
      intro newL _ _ _ ⟨_, hnewL_lt, hnewL⟩
      refine (bwp_callW (by wlt) (by wlt) (by wlt)
        (carry := oldL.wires ++ [input.getD (5 * i) zero] ++ root.wires) (by
          intro w hw
          simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Nat.lt_of_lt_of_le holdL_lt.a (by omega)
          · exact Nat.lt_of_lt_of_le holdL_lt.b (by omega)
          · exact Nat.lt_of_lt_of_le holdL_lt.c (by omega)
          · exact Nat.lt_of_lt_of_le holdL_lt.d (by omega)
          · exact Nat.lt_of_lt_of_le (hatW_lt (5 * i)) (by omega)
          · exact Nat.lt_of_lt_of_le hrt_lt.a (by omega)
          · exact Nat.lt_of_lt_of_le hrt_lt.b (by omega)
          · exact Nat.lt_of_lt_of_le hrt_lt.c (by omega)
          · exact Nat.lt_of_lt_of_le hrt_lt.d (by omega))).step ?_
      intro _ _ _ _ ⟨_, _, hcall_old, _⟩
      refine (bwp_callW (by wlt) (by wlt) (by wlt)
        (carry := newL.wires ++ [input.getD (5 * i) zero] ++ next.wires) (by
          intro w hw
          simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Nat.lt_of_lt_of_le hnewL_lt.a (by omega)
          · exact Nat.lt_of_lt_of_le hnewL_lt.b (by omega)
          · exact Nat.lt_of_lt_of_le hnewL_lt.c (by omega)
          · exact Nat.lt_of_lt_of_le hnewL_lt.d (by omega)
          · exact Nat.lt_of_lt_of_le (hatW_lt (5 * i)) (by omega)
          · exact Nat.lt_of_lt_of_le hnext_lt.a (by omega)
          · exact Nat.lt_of_lt_of_le hnext_lt.b (by omega)
          · exact Nat.lt_of_lt_of_le hnext_lt.c (by omega)
          · exact Nat.lt_of_lt_of_le hnext_lt.d (by omega))).step ?_
      intro _ _ _ _ ⟨_, _, hcall_new, _⟩
      refine .pure fun _ _ _ => ⟨by omega, by omega, hnext_lt.mono (by omega), hdm_lt.mono (by omega), by wlt, by wlt, by wlt, by wlt, ?_⟩
      have hm_old := hmerkle _ (hcall_old rfl) hregW rfl
      have hm_new := hmerkle _ (hcall_new rfl) hregW rfl
      have hdep32 : (V depthW.id).toNat = 32 := by rw [hdepW]; rfl
      rw [hdep32] at hm_old hm_new
      have hkey_val : V (input.getD (5 * i) zero).id = wordAt mem (V ptr.id) (5 * i) :=
        hatW_val (5 * i) (by omega)
      have hout_key_val : wordAt mem outBase (5 * i) = wordAt mem (V ptr.id) (5 * i) := by
        rw [← houtW_val (5 * i) (by omega), hout_key_eq, hkey_val]
      have hold_dg : DW.v V ⟨input.getD (5 * i + 1) zero, input.getD (5 * i + 1 + 1) zero,
          input.getD (5 * i + 1 + 2) zero, input.getD (5 * i + 1 + 3) zero⟩ =
          dgWordAt mem (V ptr.id) (5 * i + 1) :=
        Dg.ext (hatW_val (5 * i + 1) (by omega)) (hatW_val (5 * i + 1 + 1) (by omega))
               (hatW_val (5 * i + 1 + 2) (by omega)) (hatW_val (5 * i + 1 + 3) (by omega))
      have hnew_dg : DW.v V ⟨output.getD (5 * i + 1) zero, output.getD (5 * i + 1 + 1) zero,
          output.getD (5 * i + 1 + 2) zero, output.getD (5 * i + 1 + 3) zero⟩ =
          dgWordAt mem outBase (5 * i + 1) :=
        Dg.ext (houtW_val (5 * i + 1) (by omega)) (houtW_val (5 * i + 1 + 1) (by omega))
               (houtW_val (5 * i + 1 + 2) (by omega)) (houtW_val (5 * i + 1 + 3) (by omega))
      have hkey_lt : (wordAt mem (V ptr.id) (5 * i)).toNat < 2 ^ 32 := by
        rw [hb32, hkey_val] at hk_lt32; exact hk_lt32
      let newRow : KvRow := {
        key := wordAt mem (V ptr.id) (5 * i)
        oldVal := dgWordAt mem (V ptr.id) (5 * i + 1)
        newVal := dgWordAt mem outBase (5 * i + 1)
        sibs := siblingsAt mem (V sibs.id) 32
      }
      have hcarry_old0 : dgAt ((oldL.wires ++ [input.getD (5 * i) zero] ++ root.wires).map (fun w => V w.id)) 0 =
          kvLeaf H (dgWordAt mem (V ptr.id) (5 * slots + 14)) newRow.oldVal := by
        have : dgAt ((oldL.wires ++ [input.getD (5 * i) zero] ++ root.wires).map (fun w => V w.id)) 0 = oldL.v V := by
          simp [dgAt, DW.wires, DW.v]
        rw [this, holdL.1, hold_dg]
      have hcarry_old4 : ((oldL.wires ++ [input.getD (5 * i) zero] ++ root.wires).map (fun w => V w.id)).getD 4 0#64 =
          newRow.key := by
        simpa [DW.wires] using hkey_val
      have hcarry_old5 : dgAt ((oldL.wires ++ [input.getD (5 * i) zero] ++ root.wires).map (fun w => V w.id)) 5 =
          root.v V := by
        simp [dgAt, DW.wires, DW.v]
      have hcarry_new0 : dgAt ((newL.wires ++ [input.getD (5 * i) zero] ++ next.wires).map (fun w => V w.id)) 0 =
          kvLeaf H (dgWordAt mem (V ptr.id) (5 * slots + 14)) newRow.newVal := by
        have : dgAt ((newL.wires ++ [input.getD (5 * i) zero] ++ next.wires).map (fun w => V w.id)) 0 = newL.v V := by
          simp [dgAt, DW.wires, DW.v]
        rw [this, hnewL.1, hnew_dg]
      have hcarry_new4 : ((newL.wires ++ [input.getD (5 * i) zero] ++ next.wires).map (fun w => V w.id)).getD 4 0#64 =
          newRow.key := by
        simpa [DW.wires] using hkey_val
      have hcarry_new5 : dgAt ((newL.wires ++ [input.getD (5 * i) zero] ++ next.wires).map (fun w => V w.id)) 5 =
          next.v V := by
        simp [dgAt, DW.wires, DW.v]
      rw [hcarry_old0, hcarry_old4, hcarry_old5] at hm_old
      rw [hcarry_new0, hcarry_new4, hcarry_new5] at hm_new
      refine ⟨rows ++ [newRow], by simp [hrows_len], ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hkeys_lt r hr
        · simp only [List.mem_singleton] at hr; subst hr; exact hkey_lt
      · intro a b hab ha hb
        simp only [List.length_append, List.length_singleton] at ha hb
        by_cases hb' : b < rows.length
        · have ha' : a < rows.length := Nat.lt_trans hab hb'
          rw [List.getElem_append_left ha', List.getElem_append_left hb']
          exact hstrict a b hab ha' hb'
        · have hb_eq : b = rows.length := by omega
          subst hb_eq
          have ha' : a < rows.length := by omega
          rw [List.getElem_append_left ha', List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          have hprev_lt : (rows[rows.length - 1]'(by omega)).key.toNat < newRow.key.toNat := by
            have hi_pos : i > 0 := by omega
            have hlast := (hio (i - 1) (by omega)).1
            have heq_idx : rows.length - 1 = i - 1 := by omega
            simpa [heq_idx, hlast, newRow] using hord hi_pos
          by_cases hal : a = rows.length - 1
          · subst hal; exact hprev_lt
          · exact Nat.lt_trans (hstrict a (rows.length - 1) (by omega) ha' (by omega)) hprev_lt
      · exact rowsStep_snoc hchain (siblingsAt_length mem (V sibs.id) 32) hkey_lt
          (by simpa [newRow, ← hold_dg] using holdL.2) (by simpa [newRow, ← hnew_dg] using hnewL.2)
          hm_old.1 hm_old.2 hm_new.1 hm_new.2
      · intro t ht
        simp only [List.length_append, List.length_singleton] at ht
        by_cases ht' : t < rows.length
        · rw [List.getElem_append_left ht']
          exact hio t ht'
        · have hteq : t = rows.length := by omega
          subst hteq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero, hrows_len]
          exact ⟨rfl, hout_key_val.symm, rfl, rfl⟩
    by_cases hi0 : i > 0
    · simp only [hi0, ↓reduceIte]
      refine (SemBWP.of_semWP (wp_requireLtW
        (Nat.lt_of_lt_of_le (hatW_lt (5 * (i - 1))) (by omega))
        (Nat.lt_of_lt_of_le (hatW_lt (5 * i)) (by omega)))).step ?_
      intro _ n_o es_o _ ⟨_, _, hord⟩; replace hord := hord rfl
      exact (htail n_o es_o (by omega) (fun _ => by
        rw [hatW_val (5 * (i - 1)) (by omega), hatW_val (5 * i) (by omega)] at hord
        exact hord)).weaken fun s _ _ _ h => by cases s <;> exact h
    · simp only [hi0, ↓reduceIte]
      exact (htail n_b es_b (by omega) (fun h => absurd h hi0)).weaken
        fun s _ _ _ h => by cases s <;> exact h
  intro post m _ _ ⟨_, _, hpost_lt, _, _, _, _, _, rows, hrows_len, hkeys_lt, hstrict, hchain, hio⟩
  refine .pure fun _ _ _ => ⟨by omega, hpost_lt, by simpa [hwant, w64] using hlen_eq,
    rows, hrows_len, ?_, ?_, hdom_asked, hkeys_lt, hstrict, hchain, hio⟩
  · have harg : V (suffix.getD (7 + offset % 2) zero).id = wordAt mem (V ptr.id) (5 * slots + 21) := by
      simpa only [offset, RvCfgLeg.placeWords, show 5 * slots + 14 + 7 = 5 * slots + 21 by omega] using
        htail_val 7 (by decide)
    have hparams_eq : DW.v V ⟨suffix.getD (4 + offset % 2) zero, suffix.getD (5 + offset % 2) zero,
        suffix.getD (6 + offset % 2) zero, suffix.getD (7 + offset % 2) zero⟩ =
        ⟨asset.toBitVec, wordAt mem outBase (5 * slots), wordAt mem outBase (5 * slots + 1),
          wordAt mem (V ptr.id) (5 * slots + 21)⟩ :=
      Dg.ext (hpa.trans hassetW)
        (hpb.trans (houtW_val (5 * slots) (by omega)))
        (hpc.trans (houtW_val (5 * slots + 1) (by omega)))
        harg
    have hkeys_eq : ((List.range slots).map fun i => input.getD (5 * i) zero).map (fun x => V x.id) =
        rows.map (·.key) := by
      apply List.ext_getElem
      · simp [hrows_len]
      · intro i hi1 hi2
        have hi_lt : i < slots := by simpa [List.length_map, hrows_len] using hi2
        simp only [List.getElem_map, List.getElem_range]
        rw [hatW_val (5 * i) (by omega), ← (hio i (by omega)).1]
    have hkc : keysC.v V = mosaicStateRoot H (rows.map (·.key)) := by
      rw [hkeysC.1, hkeys_eq]
    simpa only [hparams_eq, hkc] using haction.2
  · have harg : V (suffix.getD (7 + offset % 2) zero).id = wordAt mem (V ptr.id) (5 * slots + 21) := by
      simpa only [offset, RvCfgLeg.placeWords, show 5 * slots + 14 + 7 = 5 * slots + 21 by omega] using
        htail_val 7 (by decide)
    have hparams_eq : DW.v V ⟨suffix.getD (4 + offset % 2) zero, suffix.getD (5 + offset % 2) zero,
        suffix.getD (6 + offset % 2) zero, suffix.getD (7 + offset % 2) zero⟩ =
        ⟨asset.toBitVec, wordAt mem outBase (5 * slots), wordAt mem outBase (5 * slots + 1),
          wordAt mem (V ptr.id) (5 * slots + 21)⟩ :=
      Dg.ext (hpa.trans hassetW)
        (hpb.trans (houtW_val (5 * slots) (by omega)))
        (hpc.trans (houtW_val (5 * slots + 1) (by omega)))
        harg
    have hkeys_eq : ((List.range slots).map fun i => input.getD (5 * i) zero).map (fun x => V x.id) =
        rows.map (·.key) := by
      apply List.ext_getElem
      · simp [hrows_len]
      · intro i hi1 hi2
        have hi_lt : i < slots := by simpa [List.length_map, hrows_len] using hi2
        simp only [List.getElem_map, List.getElem_range]
        rw [hatW_val (5 * i) (by omega), ← (hio i (by omega)).1]
    have hact_eq : action.v V = H ⟨asset.toBitVec, wordAt mem outBase (5 * slots),
        wordAt mem outBase (5 * slots + 1), wordAt mem (V ptr.id) (5 * slots + 21)⟩
        (mosaicStateRoot H (rows.map (·.key))) := by
      rw [haction.1, hparams_eq, hkeysC.1, hkeys_eq]
    have htx_eq : DW.v V ⟨input.getD (5 * slots) zero, input.getD (5 * slots + 1) zero,
        input.getD (5 * slots + 2) zero, input.getD (5 * slots + 3) zero⟩ =
        dgWordAt mem (V ptr.id) (5 * slots) :=
      Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega))
             (hatW_val _ (by omega)) (hatW_val _ (by omega))
    have hacc_eq : DW.v V ⟨input.getD (5 * slots + 6) zero, input.getD (5 * slots + 7) zero,
        input.getD (5 * slots + 8) zero, input.getD (5 * slots + 9) zero⟩ =
        dgWordAt mem (V ptr.id) (5 * slots + 6) :=
      Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega))
             (hatW_val _ (by omega)) (hatW_val _ (by omega))
    simpa only [htx_eq, hcaller_eq, hacc_eq, hact_eq] using htx_bound

end KvBwp

/-! ## Whole-book soundness of `ssq_rvcfg_kv_leg_v1` -/

section BookSound
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem entryProg_kv_bwp (hs : IsComp H Q sponge)
    (hmerkle : ∀ r, CallOk r → r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
        dgAt r.carry 5)
    (pk : ParsedKey) (slots : Nat) (asset : UInt64) :
    SemBWP mem sponge CallOk V ⟨10⟩ true 11 es
      (entryProg pk (5 * slots) (some asset) (some (check slots asset)))
      (fun r _ _ => KvLegRun H Q mem pk slots asset ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold RvCfgLeg.entryProg
  bstep zero hz0
  bstep one h1
  bstep p0 hp0
  bstep p8 hp8
  bstep p16 hp16
  bstep p24 hp24
  refine (sameD_bwp (x := dwAt 6) (by dlt) ⟨by wlt, by wlt, by wlt, by wlt⟩).step ?_
  intro _ _ _ _ ⟨_, hterms⟩
  bstep c0 hc0; bstep f0 hf0
  bstep c1 hc1; bstep f1 hf1
  bstep c2 hc2; bstep f2 hf2
  bstep c3 hc3; bstep f3 hf3
  bstep c4 hc4; bstep f4 hf4
  bstep c5 hc5; bstep f5 hf5
  bstep nf_nz hnf_nz; bstep u_nf hu_nf
  bstep minIn hminIn
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro inLe _ _ _ ⟨_, _, _, _⟩
  bstep u_inle hu_inle
  bstep exOut hexOut; bstep u_outl houtLen_eq
  refine (bwp_readWords_loop (5 * slots + 14) (by wlt)).step ?_
  intro inHead _ _ _ ⟨_, hin_len, hin_lt, hin_val⟩
  dsimp only [Option.isNone, Bool.false_eq_true, ↓reduceIte]
  refine (bwp_readWords_loop (5 * slots + 2) (by wlt)).step ?_
  intro outHead _ _ _ ⟨_, hout_len, hout_lt, hout_val⟩
  refine (check_bwp hs hmerkle slots asset (by omega) (by wlt) (by wlt)
    hin_len hout_len
    (fun w hw => Nat.lt_of_lt_of_le (hin_lt w hw) (by omega))
    hout_lt
    hin_val hout_val).step ?_
  intro postRoot _ _ _ ⟨_, hpost_lt, hinLen_eq, rows, hrows_len, hparams_asked, htx_bound,
    hdom_asked, hkeys_lt, hstrict, hchain, hio⟩
  bstep hasOps hhasOps
  refine bwp_whenW_bind (by wlt) (fun _ _ _ _ _ => ?_)
  bstep rMemPerm hrMemPerm
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> wlt)).step ?_
  intro _ _ _ _ ⟨_, _, _, _⟩
  bstep rMemSorted hrMemSorted
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> wlt)).step ?_
  intro _ _ _ _ ⟨_, _, _, _⟩
  refine .pure fun _ _ _ => ?_
  bstep w0Pair hw0Pair
  let Iw0 : Nat → Array Wire → Nat → Prop := fun _ arr k =>
    w0Pair.1.id < k ∧ f3.1.id < k ∧ one.id < k ∧ zero.id < k ∧ ∀ w ∈ arr.toList, w.id < k
  refine (bwp_forIn_range 0 20 (#[] : Array Wire) _ Iw0
    ⟨by wlt, by wlt, by wlt, by wlt, fun _ h => absurd h List.not_mem_nil⟩
    (fun i arr n₁ es₁ _ _ ⟨hw0p, hf31, hone, hzero, harr⟩ => by
      bstep p hp; bstep lh hlh
      refine .pure fun _ _ _ => ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      intro w hw
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hw
      rcases hw with (hw | rfl) | rfl
      · exact Nat.lt_of_lt_of_le (harr w hw) (by omega)
      · wlt
      · wlt)).step ?_
  intro w0 _ _ _ ⟨_, _, hf31_0, hone_0, hzero_0, hw0_lt⟩
  refine (bwp_forIn_range 0 39 PUnit.unit _
    (fun _ _ k => f3.1.id < k ∧ one.id < k ∧ zero.id < k ∧ ∀ w ∈ w0.toList, w.id < k)
    ⟨hf31_0, hone_0, hzero_0, hw0_lt⟩
    (fun j _ n₁ es₁ _ _ ⟨hf31, hone, hzero, hw0'⟩ => by
      have hwj_lt : (w0.getD j zero).id < n₁ := by
        by_cases hjw : j < w0.size
        · simp only [Array.getD, hjw, ↓reduceDIte]
          exact hw0' w0[j] (by rw [← Array.getElem_toList (h := hjw)]; exact List.getElem_mem (by simpa using hjw))
        · simp only [Array.getD, hjw, ↓reduceDIte]
          exact hzero
      have hchk : ∀ (want : Wire) (n₂ : Nat) (es₂ : ESt), n₁ ≤ n₂ → want.id < n₂ →
          SemBWP mem sponge CallOk V ⟨10⟩ true n₂ es₂
            (do requireEqW (w0.getD j zero) want; pure (ForInStep.yield PUnit.unit))
            (fun s n'' _ => n₁ ≤ n'' ∧ match s with
              | .yield _ => f3.1.id < n'' ∧ one.id < n'' ∧ zero.id < n'' ∧ ∀ w ∈ w0.toList, w.id < n''
              | .done _ => False) := by
        intro want n₂ es₂ hle₂ hwant_lt
        refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hwj_lt hle₂) hwant_lt)).step ?_
        intro _ _ _ _ ⟨_, _, _⟩
        exact .pure fun _ _ _ => ⟨by omega, by omega, by omega, by omega,
          fun w hw => Nat.lt_of_lt_of_le (hw0' w hw) (by omega)⟩
      by_cases h0 : (j == 0) = true
      · simp only [h0, ↓reduceIte]
        exact (SemBWP.pure (a := one) (Post := fun w _ _ => w = one) fun _ _ _ => rfl).step
          fun want n₂ es₂ hle h => by
            rw [h]; exact (hchk one n₂ es₂ hle (Nat.lt_of_lt_of_le hone hle)).weaken
              fun s _ _ _ hs => by cases s <;> exact hs
      · simp only [h0]
        by_cases h1' : (j == 1) = true
        · simp only [h1', ↓reduceIte]
          exact (SemBWP.of_semWP (wp_constW pk.entry)).step
            fun want n₂ es₂ hle ⟨_, hwl, _, _⟩ =>
              (hchk want n₂ es₂ hle hwl).weaken fun s _ _ _ hs => by cases s <;> exact hs
        · simp only [h1']
          by_cases h3' : (j == 3) = true
          · simp only [h3', ↓reduceIte]
            exact (SemBWP.of_semWP (wp_constW pk.sp)).step
              fun want n₂ es₂ hle ⟨_, hwl, _, _⟩ =>
                (hchk want n₂ es₂ hle hwl).weaken fun s _ _ _ hs => by cases s <;> exact hs
          · simp only [h3']
            by_cases h38 : (j == 38) = true
            · simp only [h38, ↓reduceIte]
              exact (SemBWP.pure (a := f3.1) (Post := fun w _ _ => w = f3.1) fun _ _ _ => rfl).step
                fun want n₂ es₂ hle h => by
                  rw [h]; exact (hchk f3.1 n₂ es₂ hle (Nat.lt_of_lt_of_le hf31 hle)).weaken
                    fun s _ _ _ hs => by cases s <;> exact hs
            · simp only [h38]
              exact (SemBWP.pure (a := zero) (Post := fun w _ _ => w = zero) fun _ _ _ => rfl).step
                fun want n₂ es₂ hle h => by
                  rw [h]; exact (hchk zero n₂ es₂ hle (Nat.lt_of_lt_of_le hzero hle)).weaken
                    fun s _ _ _ hs => by cases s <;> exact hs)).step ?_
  intro _ _ _ _ ⟨_, _⟩
  bstep rFrameLoop hrFrameLoop
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt)).step ?_
  intro _ n_fl _ _ ⟨_, _, _, _⟩
  let place := inHead.drop (5 * slots)
  let cashW := (outHead.drop (5 * slots)).getD 0 zero
  let amountW := (outHead.drop (5 * slots)).getD 1 zero
  have hcash_lt : cashW.id < n_fl := by
    change ((outHead.drop (5 * slots)).getD 0 zero).id < n_fl
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero,
      List.getElem?_eq_getElem (by omega)]
    exact Nat.lt_of_lt_of_le (hout_lt _ (List.getElem_mem (by omega))) (by omega)
  have hamt_lt : amountW.id < n_fl := by
    change ((outHead.drop (5 * slots)).getD 1 zero).id < n_fl
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega)]
    exact Nat.lt_of_lt_of_le (hout_lt _ (List.getElem_mem (by omega))) (by omega)
  refine (smallM_bwp hcash_lt).step ?_
  intro _ _ _ _ ⟨_, hcash_sm⟩
  refine (smallM_bwp (Nat.lt_of_lt_of_le hamt_lt (by omega))).step ?_
  intro _ _ _ _ ⟨_, hamt_sm⟩
  have hpack : ∀ {n₃ es₃} (_ : n_fl ≤ n₃) (hnat0 : asset = 0 → V amountW.id = 0#64),
      SemBWP mem sponge CallOk V ⟨10⟩ true n₃ es₃
        (packOuts postRoot ([zero, cashW, amountW] ++ place) zero)
        (fun r _ _ => KvLegRun H Q mem pk slots asset ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
    intro n₃ es₃ _ hnat0
    have houts_lt : ∀ x ∈ ([zero, cashW, amountW] ++ place), x.id < n₃ := by
      intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · wlt
      · exact Nat.lt_of_lt_of_le hcash_lt (by omega)
      · exact Nat.lt_of_lt_of_le hamt_lt (by omega)
      · exact Nat.lt_of_lt_of_le (hin_lt x (List.mem_of_mem_drop hx)) (by omega)
    refine (packOuts_bwp (hpost_lt.mono (by omega)) houts_lt (by wlt)).weaken ?_
    intro ret m _ _ ⟨_, _, hpost_rec, hspine⟩
    have hf3_eq : V f3.1.id = (mem 3#64).1 ∧ V f3.2.id = (mem 3#64).2 := by
      simpa only [W.toConsPtr, hc3] using hf3
    have hf4_eq : V f4.1.id = (mem 4#64).1 ∧ V f4.2.id = (mem 4#64).2 := by
      simpa only [W.toConsPtr, hc4] using hf4
    have hcash_eq : V cashW.id = wordAt mem (mem 4#64).2 (5 * slots) := by
      change V ((outHead.drop (5 * slots)).getD 0 zero).id = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem (by omega)]
      simpa [hf4_eq.2] using hout_val (5 * slots) (by omega)
    have hamt_eq : V amountW.id = wordAt mem (mem 4#64).2 (5 * slots + 1) := by
      change V ((outHead.drop (5 * slots)).getD 1 zero).id = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega)]
      simpa [hf4_eq.2] using hout_val (5 * slots + 1) (by omega)
    have hplace_len : ([zero, cashW, amountW] ++ place).length = 17 := by
      simp [place, hin_len]
    rw [hplace_len] at hspine
    have hplace_map : place.map (fun x => V x.id) =
        (dgWordAt mem (mem 3#64).2 (5 * slots)).words ++
        [wordAt mem (mem 3#64).2 (5 * slots + 4), wordAt mem (mem 3#64).2 (5 * slots + 5)] ++
        (dgWordAt mem (mem 3#64).2 (5 * slots + 6)).words ++
        (dgWordAt mem (mem 3#64).2 (5 * slots + 10)).words := by
      have hidx : ∀ k (hk : k < 14),
          (place.map (fun x => V x.id))[k]'(by simp [place, hin_len]; omega) =
            wordAt mem (mem 3#64).2 (5 * slots + k) := by
        intro k hk
        simp only [List.getElem_map, place, List.getElem_drop]
        simpa [hf3_eq.2] using hin_val (5 * slots + k) (by omega)
      apply List.ext_getElem
      · simp [place, hin_len, Dg.words]
      · intro k hk1 hk2
        have hk14 : k < 14 := by simp [place, hin_len] at hk1; exact hk1
        rw [hidx k hk14]
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
               k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [dgWordAt, Dg.words, Nat.add_assoc]
    rw [hf3_eq.2] at hparams_asked htx_bound hdom_asked hchain hio
    rw [hf4_eq.2] at hparams_asked htx_bound hio
    refine ⟨{
      post := postRoot.v V
      cash := wordAt mem (mem 4#64).2 (5 * slots)
      amount := wordAt mem (mem 4#64).2 (5 * slots + 1)
      tx := dgWordAt mem (mem 3#64).2 (5 * slots)
      nonce := wordAt mem (mem 3#64).2 (5 * slots + 4)
      slot := wordAt mem (mem 3#64).2 (5 * slots + 5)
      account := dgWordAt mem (mem 3#64).2 (5 * slots + 6)
      inst := dgWordAt mem (mem 3#64).2 (5 * slots + 10)
      caller := dgWordAt mem (mem 3#64).2 (5 * slots + 14)
      arg := wordAt mem (mem 3#64).2 (5 * slots + 21)
      rows := rows
    }, {
      terms_eq := by
        have ht := hterms rfl
        simpa [DW.v, hp0, hp8, hp16, hp24, vkOf] using ht
      post_eq := hpost_rec
      cash_small := by rw [← hcash_eq]; exact hcash_sm rfl
      amount_small := by rw [← hamt_eq]; exact hamt_sm rfl
      native_zero := fun ha0 => by rw [← hamt_eq]; exact hnat0 ha0
      outs_eq := by
        rw [hspine]
        simp only [List.cons_append, List.nil_append, List.map_cons, hz0, hcash_eq, hamt_eq,
          hplace_map]
      rows_len := hrows_len
      params_asked := hparams_asked
      tx_bound := htx_bound
      domain_asked := hdom_asked
      keys_lt := hkeys_lt
      keys_strict := hstrict
      rows_chain := hchain
      inLen_eq := by rw [← hf3_eq.1]; exact hinLen_eq
      outLen_eq := by rw [← hf4_eq.1]; simpa [hexOut, w64] using houtLen_eq
      rows_match_io := hio
      caller_match_io := rfl
      arg_match_io := rfl
    }⟩
  by_cases ha0 : asset = 0
  · have hbeq : (asset == 0) = true := beq_iff_eq.mpr ha0
    simp only [hbeq, ↓reduceIte]
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hamt_lt (by omega)) (by wlt))).step ?_
    intro _ _ _ _ ⟨_, _, heq⟩
    exact hpack (by omega) (fun _ => (heq rfl).trans hz0)
  · have hbeq : (asset == 0) = false := beq_eq_false_iff_ne.mpr ha0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact hpack (by omega) (fun h => absurd h ha0)

/-- **Whole-book soundness of `ssq_rvcfg_kv_leg_v1`**: an accepted entry run (`region = 0`,
`status = 0`) of the emitted KV verifier book establishes `KvLegRun`. -/
theorem kvBook_sound (hs : IsComp H Q sponge) (pk : ParsedKey) (slots : Nat) (asset : UInt64)
    (s : SRec) (run : BookSem (kvBook pk slots asset) mem sponge s)
    (hreg : s.region = BitVec.ofNat 64 entryId) (hok : s.status = 0#64) :
    KvLegRun H Q mem pk slots asset (dgAt s.carry 0) (dgAt s.carry 4) s.ret := by
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hsrc' := buildBook_src_unique pk (5 * slots) (some asset) (some (check slots asset))
      entryId (by decide) hsrc (hid.trans hreg)
    change src = SemM.regionC entryId "rvcfg_entry" 1 8
      (entryProg pk (5 * slots) (some asset) (some (check slots asset))) at hsrc'
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC entryId "rvcfg_entry" 1 8
        (entryProg pk (5 * slots) (some asset) (some (check slots asset))))
        s.arg0 s.arg1 s.fuelIn s.carry rs).log,
        EnvLogOk mem sponge (BookSem (kvBook pk slots asset) mem sponge) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc =>
        hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
    have hmerkle : ∀ r, BookSem (kvBook pk slots asset) mem sponge r →
        r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
        PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
        climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
          dgAt r.carry 5 :=
      fun r hr hm hst => rvcfg_merkle_sound hs pk (5 * slots) (some asset) (some (check slots asset))
        r.arg1.toNat r hr hm hst rfl
    have key := meets_of_bwp
      (P := fun _ _ cs ret => KvLegRun H Q mem pk slots asset (dgAt cs 0) (dgAt cs 4) ret)
      entryId "rvcfg_entry" 1 8
      (entryProg pk (5 * slots) (some asset) (some (check slots asset)))
      (fun _ _ cs _ V _ _ _ hvc => by
        have hpre : (dwAt 2).v V = dgAt cs 0 :=
          Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have htrm : (dwAt 6).v V = dgAt cs 4 :=
          Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        rw [← hpre, ← htrm]
        exact entryProg_kv_bwp hs hmerkle pk slots asset)
      s.arg0 s.arg1 s.fuelIn s.carry rs hclen (hstatus.trans hok) hlog
    rwa [← hret]

/-- **End-to-end sparse store update & frame theorem**: for any pre-state depth-32 sparse
tree `f` covered by `Q`, an accepted run of `ssq_rvcfg_kv_leg_v1` proves that:
1. every opened row's old value matches `f` under `caller`;
2. `post = treeRoot H 32 (applyRows H caller f rows)` and `TreeIn H Q 32 (applyRows ...)`;
3. every touched slot is updated to `kvLeaf H caller newVal`;
4. every untouched slot `k` is unchanged (`applyRows ... k = f k`). -/
theorem kvBook_updates_store (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q)
    (pk : ParsedKey) (slots : Nat) (asset : UInt64) (s : SRec)
    (run : BookSem (kvBook pk slots asset) mem sponge s)
    (hreg : s.region = BitVec.ofNat 64 entryId) (hok : s.status = 0#64)
    {f : Nat → Dg} (ht : TreeIn H Q 32 f) (hpre : dgAt s.carry 0 = treeRoot H 32 f) :
    ∃ d : KvLegData,
      KvLegValid H Q mem pk slots asset (dgAt s.carry 0) (dgAt s.carry 4) s.ret d ∧
      (∀ i (hi : i < d.rows.length),
        kvLeaf H d.caller (d.rows[i]'hi).oldVal = f (d.rows[i]'hi).key.toNat) ∧
      d.post = treeRoot H 32 (applyRows H d.caller f d.rows) ∧
      TreeIn H Q 32 (applyRows H d.caller f d.rows) ∧
      (∀ i (hi : i < d.rows.length),
        applyRows H d.caller f d.rows (d.rows[i]'hi).key.toNat =
          kvLeaf H d.caller (d.rows[i]'hi).newVal) ∧
      (∀ k, (∀ row ∈ d.rows, row.key.toNat ≠ k) → applyRows H d.caller f d.rows k = f k) := by
  obtain ⟨d, hd⟩ := kvBook_sound hs pk slots asset s run hreg hok
  exact ⟨d, hd, rowsStep_updates nb ht hpre hd.keys_strict hd.rows_chain⟩

/-- **Caller-isolation corollary of the actual book**: for any `KvLegValid` witness of an
accepted run of `ssq_rvcfg_kv_leg_v1`, no touched slot can be occupied by another caller's
nonempty value. -/
theorem KvLegValid.other_caller_refused (nb : ¬ Book.Broken H Q)
    {pk : ParsedKey} {slots : Nat} {asset : UInt64} {pre terms : Dg} {ret : Word}
    {f : Nat → Dg} (ht : TreeIn H Q 32 f) (hpre : pre = treeRoot H 32 f)
    {d : KvLegData} (hd : KvLegValid H Q mem pk slots asset pre terms ret d)
    (i : Nat) (hi : i < d.rows.length) {other v : Dg}
    (hne : other ≠ d.caller) (hv : v ≠ Dg.zero)
    (hq1 : Q ⟨leafTag, 0#64, 0#64, 0#64⟩ other)
    (hq2 : Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ other) v)
    (hocc : f (d.rows[i]'hi).key.toNat = kvLeaf H other v) : False := by
  have hupd := rowsStep_updates nb ht hpre hd.keys_strict hd.rows_chain
  have hmatch : kvLeaf H d.caller (d.rows[i]'hi).oldVal = kvLeaf H other v :=
    (hupd.1 i hi).trans hocc
  have hq_old : Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ d.caller) (d.rows[i]'hi).oldVal := by
    have hgo : ∀ {rs : List KvRow} {a b : Dg} (j : Nat) (hj : j < rs.length),
        RowsStep H Q d.caller a b rs → Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ d.caller) (rs[j]'hj).oldVal := by
      intro rs
      induction rs with
      | nil => intro _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
      | cons x xs ih =>
        intro a b j hj hst
        cases hst with
        | cons _ _ hqo _ _ _ _ _ hrest =>
          cases j with
          | zero => exact hqo
          | succ j => exact ih j (Nat.lt_of_succ_lt_succ hj) hrest
    exact hgo i hi hd.rows_chain
  simp only [kvLeaf, hv, ↓reduceIte] at hmatch
  by_cases hoz : (d.rows[i]'hi).oldVal = Dg.zero
  · rw [ite_eq_left hoz] at hmatch
    exact tooth_kv_nonempty_not_zero nb hq2 hmatch.symm
  · rw [ite_eq_right hoz] at hmatch
    exact tooth_kv_other_caller nb hne hq1 hd.domain_asked hq2 hq_old hmatch.symm

/-- **Book-level caller isolation**: any accepted run of `ssq_rvcfg_kv_leg_v1` produces a
witness whose touched slots never hold another caller's nonempty value. -/
theorem kvBook_other_caller_refused (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q)
    (pk : ParsedKey) (slots : Nat) (asset : UInt64) (s : SRec)
    (run : BookSem (kvBook pk slots asset) mem sponge s)
    (hreg : s.region = BitVec.ofNat 64 entryId) (hok : s.status = 0#64)
    {f : Nat → Dg} (ht : TreeIn H Q 32 f) (hpre : dgAt s.carry 0 = treeRoot H 32 f) :
    ∃ d : KvLegData,
      KvLegValid H Q mem pk slots asset (dgAt s.carry 0) (dgAt s.carry 4) s.ret d ∧
      ∀ (i : Nat) (hi : i < d.rows.length) (other v : Dg),
        other ≠ d.caller → v ≠ Dg.zero →
        Q ⟨leafTag, 0#64, 0#64, 0#64⟩ other →
        Q (H ⟨leafTag, 0#64, 0#64, 0#64⟩ other) v →
        f (d.rows[i]'hi).key.toNat ≠ kvLeaf H other v := by
  obtain ⟨d, hd⟩ := kvBook_sound hs pk slots asset s run hreg hok
  exact ⟨d, hd, fun i hi other v hne hv hq1 hq2 hocc =>
    hd.other_caller_refused nb ht hpre i hi hne hv hq1 hq2 hocc⟩

end BookSound

#assert_std_axioms siblingsAt_length TxBoundAt.neighbours rvcfg_merkle_sound
  kvBook_sound kvBook_updates_store KvLegValid.other_caller_refused kvBook_other_caller_refused

end PanZk.Zkvm.SolanaSquared.KvLeg
