import Dsig.Tactics.StdAxioms
import Dsig.Compiler.SlabDsl
import PanZk.Pool.PoolSpendSlabEmit

/-!
# Multi-Asset Variable-Amount `DRGPOOL5` (`2-in / 3-out`) Note Spend as One `SlabCircuit`

The specification, the `SlabCircuit` and its soundness proof for `DRGPOOL5`:

1. **Exact `135-Byte` One-Block Note (`note5Commit`):**
   `"DRGPN5\x01" (7 B) || asset_id (32 B) || amount (8 B) || owner_root (32 B) || app_tag (32 B)
    || salt (24 B) = 135 B` — absorbed in ONE `Keccak-p[1600,12]` rate block (`0` extra rounds).
2. **Two-Branch Ownership (`pkPrf5`, `ownerRoot5`):**
   `pk_prf = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)[0..32]` (`46 B`, 1 block),
   `owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)[0..32]` (`73 B`, 1 block).
3. **Deployment-Bound `111-Byte` Nullifier (`note5Nullifier`):**
   `nf = TurboSHAKE256("DRGNF5\x01" || sk_spend || cm || leaf_idx || pool_scope)[0..32]`
   (`111 B <= 135 B`, 1 block), with `leaf_idx` bit-bound to the exact 4-ary Merkle path index
   `pathIdx ps 0` via strict one-hot masks.
4. **Overflow-Free `2-in / 3-out` Multi-Asset Conservation:**
   Enforces `(if in0_dummy then 0 else in0.amt) + (if in1_dummy then 0 else in1.amt)
   = out0.amt + out1.amt + out2.amt + pub_out` over `Nat` (zero 64-bit wraparound via
   `Dsig.Compiler.SlabGadgets.addNoOverflowRows`), asset uniformity across every real input, all
   three outputs, and `pub_asset` whenever `pub_out ≠ 0`, plus dummy-input gating.
5. **Dummy Inputs Carry Nothing and Burn No Note:** a dummy input's amount is `0` and its leaf
   index has bit `63` set (`leafIdxRow`), while a real input's index is below `4 ^ d`. A dummy's
   nullifier is therefore `note5Nullifier` at an index no tree slot has, so it equals a live
   note's nullifier only through a nullifier collision (`pool5_dummy_nullifier_collision`).

## Main Theorems

* `pool5Note_msg_bytes`: a `DRGPOOL5` note preimage is **exactly `135` bytes**.
* `pool5Nullifier_msg_bytes`: a `DRGPOOL5` nullifier preimage is **exactly `111` bytes**.
* `pool5SpendCircuit_sat_implies_valid`: every satisfying trace yields two input openings (real
  with verified `owner_root`, `note5Commit`, `note5Nullifier` at `leafIdx = pathIdx`, and depth-`d`
  4-ary membership in `poolRoot`; or dummy with amount `0` and a leaf index at or above `2 ^ 63`),
  three output notes with verified
  `note5Commit` over `txAsset`, exact natural-number conservation, `pubOut ≠ 0 → pubAsset = txAsset`
  and `pubOut = 0 → pubAsset = 0`.
* `pool5SpendCircuit_sound`: against any pool `leaves`, satisfaction yields a conserved spend
  whose inputs are the trace's own openings (commitment and leaf-index words of the trace) and
  whose every non-dummy input is `SlotResolved`: it occupies the slot `leafIdx < 4 ^ d` in
  `leaves`, or its commitment is the empty leaf, or a path from it reaches the root at `leafIdx`
  and every such path, the trace's own included, has two colliding calls among its own `2 * d`
  node calls (`PathsCollide`).
* `pool5_distinct_note_openings_collision` & `pool5_scope_separation_collision`: note-commitment
  binding and cross-deployment (`pool_scope`) domain separation.
-/

namespace PanZk.Pool.Pool5Spend

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak
open PanZk.Authmesh.OnionStamp (boolRow boolRow_sat)
open PanZk.Pool.PoolSpend (hashRows hashRows_sound hashOut hash32Lo nodeTag poolDomain
  quadNode QuadStep StepWF climb climb_zero climb_one climb_two climb_three pathRoot pathRoot_length
  treeNode treeNode_length pathIdx pathIdx_lt pathRoot_extract Pool poolLeaf poolLeaf_length
  SpongeQuery TraceCollision TraceCollision.pair pathQueries member_extract paths_collide_of_ne
  emptyLeaf list4_congr eqWord_sat_iff onehot_some)

set_option autoImplicit false

/-! ## Domain Tags and Constants -/

/-- `"DRGPN5\x01"` (`7` bytes): `7 + 128 = 135` bytes exact (1 `Keccak-p[1600,12]` block). -/
def note5Tag : List UInt8 := [0x44, 0x52, 0x47, 0x50, 0x4E, 0x35, 0x01]

/-- `"DRGNF5\x01"` (`7` bytes): `7 + 104 = 111` bytes (`≤ 135`). -/
def nf5Tag : List UInt8 := [0x44, 0x52, 0x47, 0x4E, 0x46, 0x35, 0x01]

/-- `"DRGPOOL5/PK/v1"` (`14` bytes): `14 + 32 = 46` bytes (`≤ 135`). -/
def pk5Tag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x4F, 0x4F, 0x4C, 0x35, 0x2F, 0x50, 0x4B, 0x2F, 0x76, 0x31]

/-- `"DRGOWN/v1"` (`9` bytes): `9 + 64 = 73` bytes (`≤ 135`). -/
def own5Tag : List UInt8 := [0x44, 0x52, 0x47, 0x4F, 0x57, 0x4E, 0x2F, 0x76, 0x31]

/-- Initial depth of the 4-ary `DRGPOOL5` tree (`4^12 = 16,777,216` notes). -/
def pool5Depth : Nat := 12

/-- Both registered depths use the same 64-bit position word. The dummy bit
stays above every real position, including the last leaf at depth 20. -/
def pool5MaxDepth : Nat := 20

theorem pool5_capacity : 4 ^ pool5MaxDepth = 2 ^ 40 ∧ 2 * pool5MaxDepth < 63 := by decide

/-! ## Pure Specification of `DRGPOOL5` Notes, Ownership, and Nullifiers -/

/-- Pure-hash spend public key (`46 B`, 1 block). -/
def pkPrf5 (skSpend : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo pk5Tag skSpend

/-- Two-branch note ownership root (`73 B`, 1 block). -/
def ownerRoot5 (pkPrf guardRoot : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo own5Tag (pkPrf ++ guardRoot)

/-- Canonical 16-word (`128 B`) body of a `DRGPOOL5` note. -/
def note5Words (asset : List (BitVec 64)) (amt : BitVec 64)
    (owner appTag salt : List (BitVec 64)) : List (BitVec 64) :=
  asset ++ [amt] ++ owner ++ appTag ++ salt

/-- Exact `135 B` 1-block `DRGPOOL5` note commitment. -/
def note5Commit (asset : List (BitVec 64)) (amt : BitVec 64)
    (owner appTag salt : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo note5Tag (note5Words asset amt owner appTag salt)

/-- Deployment-bound `111 B` 1-block `DRGPOOL5` nullifier. -/
def note5Nullifier (skSpend cm : List (BitVec 64)) (leafIdx : BitVec 64)
    (poolScope : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo nf5Tag (skSpend ++ cm ++ [leafIdx] ++ poolScope)

/-- A `DRGPOOL5` note preimage is **exactly `135` bytes** (`1` rate block). -/
theorem pool5Note_msg_bytes (asset owner appTag salt : List (BitVec 64)) (amt : BitVec 64)
    (ha : asset.length = 4) (ho : owner.length = 4) (ht : appTag.length = 4)
    (hs : salt.length = 3) :
    note5Tag.length + 8 * (note5Words asset amt owner appTag salt).length = 135 := by
  have htag : note5Tag.length = 7 := rfl
  simp only [note5Words, List.length_append, List.length_singleton]
  omega

/-- A `DRGPOOL5` nullifier preimage is **exactly `111` bytes** (`≤ 135`). -/
theorem pool5Nullifier_msg_bytes (skSpend cm poolScope : List (BitVec 64)) (leafIdx : BitVec 64)
    (hsk : skSpend.length = 4) (hcm : cm.length = 4) (hsc : poolScope.length = 4) :
    nf5Tag.length + 8 * (skSpend ++ cm ++ [leafIdx] ++ poolScope).length = 111 := by
  have htag : nf5Tag.length = 7 := rfl
  simp only [List.length_append, List.length_singleton]
  omega

/-- A two-branch `owner_root` preimage is **exactly `73` bytes** (`≤ 135`). -/
theorem ownerRoot5_msg_bytes (pkPrf guardRoot : List (BitVec 64))
    (hp : pkPrf.length = 4) (hg : guardRoot.length = 4) :
    own5Tag.length + 8 * (pkPrf ++ guardRoot).length = 73 := by
  have htag : own5Tag.length = 9 := rfl
  simp only [List.length_append]
  omega

/-- Depth-`d` 4-ary tree membership reaching `root` at exact leaf index `idx`. -/
def QuadMemberAt (d : Nat) (root leaf : List (BitVec 64)) (idx : Nat) : Prop :=
  ∃ ps : List QuadStep,
    ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧ pathRoot ps leaf = root ∧ pathIdx ps 0 = idx

/-- Depth-`d` pool root over `4 ^ d` slots. -/
def pool5Root (d : Nat) (leaves : Pool) : List (BitVec 64) :=
  treeNode (poolLeaf leaves) d 0

/-- A well-formed path actually reaches this slot and exhibits a collision. Every other
opening of the same commitment at the same slot (including the trace's own path) also
exhibits a collision among its own node calls. -/
structure PathsCollide (d : Nat) (leaves : Pool) (cm : List (BitVec 64)) (idx : Nat) : Prop where
  lt : idx < 4 ^ d
  witness : ∃ ps : List QuadStep, ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧
    pathRoot ps cm = pool5Root d leaves ∧ pathIdx ps 0 = idx ∧
    TraceCollision (pathQueries (poolLeaf leaves) ps cm 0)
  onPath : ∀ ps : List QuadStep, ps.length = d → (∀ s ∈ ps, StepWF s) →
    pathRoot ps cm = pool5Root d leaves → pathIdx ps 0 = idx →
      TraceCollision (pathQueries (poolLeaf leaves) ps cm 0)

/-- In particular the first slot past the tree cannot witness a collision. -/
theorem not_pathsCollide_of_ge {d : Nat} {leaves : Pool} {cm : List (BitVec 64)} {idx : Nat}
    (h : 4 ^ d ≤ idx) : ¬ PathsCollide d leaves cm idx :=
  fun c => Nat.not_lt_of_ge h c.lt

/-- At depth zero even the in-range slot has no node calls. -/
theorem not_pathsCollide_zero (leaves : Pool) (cm : List (BitVec 64)) (idx : Nat) :
    ¬ PathsCollide 0 leaves cm idx := by
  intro c
  obtain ⟨ps, len, _, _, _, col⟩ := c.witness
  obtain rfl := List.eq_nil_of_length_eq_zero len
  exact PanZk.Pool.PoolSpend.not_traceCollision_nil col

/-- The outcome of authenticating commitment `cm` at slot `idx` against the pool `leaves`:
some depth-`d` path from `cm` reaches the root at `idx` and every such path (the trace's own
included) has two colliding node calls; or `cm` is the all-zero empty leaf; or the slot holds
`cm`. -/
def SlotResolved (d : Nat) (leaves : Pool) (cm : List (BitVec 64)) (idx : Nat) : Prop :=
  PathsCollide d leaves cm idx ∨
    cm = emptyLeaf ∨ leaves idx = some cm

/-- Depth-`d` membership of `cm` at `idx` under `pool5Root d leaves` resolves the slot. -/
theorem slotResolved_of_member (d : Nat) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    {cm : List (BitVec 64)} {idx : Nat} (hcm : cm.length = 4)
    (hm : QuadMemberAt d (pool5Root d leaves) cm idx) : SlotResolved d leaves cm idx := by
  by_cases hl : cm = poolLeaf leaves idx
  · unfold poolLeaf at hl
    cases hj : leaves idx with
    | none =>
      rw [hj] at hl
      exact Or.inr (Or.inl hl)
    | some leaf =>
      rw [hj] at hl
      exact Or.inr (Or.inr (hj.trans (congrArg some hl.symm)))
  · obtain ⟨ps, len, wf, root, pos⟩ := hm
    have bound := pathIdx_lt ps 0 wf
    rw [len, pos, Nat.one_mul] at bound
    have all := paths_collide_of_ne (d := d) (poolLeaf leaves) (poolLeaf_length leaves hleaves) hcm hl
    exact Or.inl ⟨bound, ⟨ps, len, wf, root, pos, all ps len wf root pos⟩, all⟩

/-- Given an explicit path `ps` from `cm` to the root at `idx` with no collision among its own
node calls, and a non-empty commitment, a resolved slot is occupied. -/
theorem SlotResolved.occupied {d : Nat} {leaves : Pool} {cm : List (BitVec 64)} {idx : Nat}
    (h : SlotResolved d leaves cm idx) (ps : List QuadStep) (hlen : ps.length = d)
    (hwf : ∀ s ∈ ps, StepWF s) (hroot : pathRoot ps cm = pool5Root d leaves)
    (hidx : pathIdx ps 0 = idx)
    (hnc : ¬ TraceCollision (pathQueries (poolLeaf leaves) ps cm 0))
    (hne : cm ≠ emptyLeaf) : leaves idx = some cm := by
  rcases h with hc | he | hs
  · exact absurd (hc.onPath ps hlen hwf hroot hidx) hnc
  · exact absurd he hne
  · exact hs

/-! ## Soundness from a fixed entry state

`SlabSound w m P` holds from every builder state, so its postcondition can only speak of the
returned handles. The spend-family circuits allocate each input's opening as the first words of
the input's gadget; to say that a decoded opening is the trace's own words, a postcondition must
name those words, which needs the state the gadget starts from. `SlabSoundAt w s m P` fixes it.
-/

namespace SlabAt
open Dsig.Compiler.SlabDsl

/-- Words `b, b + 1, ..., b + n - 1` of the trace `w`. -/
def wordsAt (w : Nat → BitVec 64) (b : Nat) : Nat → List (BitVec 64)
  | 0 => []
  | n + 1 => w b :: wordsAt w (b + 1) n

@[simp] theorem wordsAt_length (w : Nat → BitVec 64) (b n : Nat) : (wordsAt w b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [wordsAt, ih]

theorem wordsAt_congr {f g : Nat → BitVec 64} :
    ∀ {b n : Nat}, (∀ i, b ≤ i → i < b + n → f i = g i) → wordsAt f b n = wordsAt g b n
  | _, 0, _ => rfl
  | b, n + 1, h => by
    simp only [wordsAt]
    rw [h b (Nat.le_refl _) (by omega),
      wordsAt_congr (fun i h1 h2 => h i (by omega) (by omega))]

theorem allocRangeWords_vals (w : Nat → BitVec 64) :
    ∀ (b n : Nat), (allocRangeWords b n).map (fun x => x.val w) = wordsAt w b n
  | _, 0 => rfl
  | b, n + 1 => by
    simp only [allocRangeWords, List.map_cons, wordsAt, allocRangeWords_vals w (b + 1) n]
    rfl

/-- `m` run from the builder state `s`, with every row of the resulting state satisfied by `w`,
returns a value satisfying `P`. -/
def SlabSoundAt (w : Nat → BitVec 64) {α : Type} (s : SlabSt) (m : SlabM α) (P : α → Prop) :
    Prop :=
  (m.run s).2.RowsSat w → P (m.run s).1

theorem SlabSound.at {w : Nat → BitVec 64} {α : Type} {m : SlabM α} {P : α → Prop}
    (h : SlabSound w m P) (s : SlabSt) : SlabSoundAt w s m P :=
  h.hold s

/-- Sequencing from a fixed state: the continuation runs from the state `m` leaves, and sees the
handle `m` returned together with that state. -/
theorem SlabSoundAt.bind {w : Nat → BitVec 64} {α β : Type} {s : SlabSt} {m : SlabM α}
    {k : α → SlabM β} {P : α → Prop} {Goal : β → Prop} (hm : SlabSoundAt w s m P)
    (hk : ∀ a s', (a, s') = m.run s → P a → SlabSoundAt w s' (k a) Goal) :
    SlabSoundAt w s (m >>= k) Goal := by
  intro hsat
  simp only [SlabM.run_bind] at hsat ⊢
  have hrows : (m.run s).2.RowsSat w :=
    ⟨fun r hr => hsat.1 r (((k (m.run s).1).lawful (m.run s).2).rows_sub r hr),
     fun r hr => hsat.2 r (((k (m.run s).1).lawful (m.run s).2).muls_sub r hr)⟩
  exact hk _ _ rfl (hm hrows) hsat

/-- A satisfying trace of `SlabM.build m` satisfies every postcondition `m` has from the empty
state. -/
theorem SlabM.run_soundAt {w : Nat → BitVec 64} {α : Type} {m : SlabM α} {P : α → Prop}
    (hspec : SlabSoundAt w SlabSt.empty m P) {pubIo : List (BitVec 64)}
    (hsat : (SlabM.build m).Sat pubIo w) : P (m.run SlabSt.empty).1 := by
  obtain ⟨_, hand, hmul, _⟩ := (sat_iff_pubIo (SlabM.build m) pubIo w).1 hsat
  exact hspec ((toCircuit_rows_iff w _).1 ⟨hand, hmul⟩)

theorem allocPrivWord_run {s s' : SlabSt} {x : WWord} (e : (x, s') = allocPrivWord.run s) :
    x = ⟨s.nextWord⟩ ∧ s'.nextWord = s.nextWord + 1 :=
  ⟨congrArg Prod.fst e, congrArg (fun p => p.2.nextWord) e⟩

theorem allocPrivVec_run (w : Nat → BitVec 64) {n : Nat} {s s' : SlabSt} {x : WVec n}
    (e : (x, s') = (allocPrivVec n).run s) :
    x.vals w = wordsAt w s.nextWord n ∧ s'.nextWord = s.nextWord + n := by
  refine ⟨?_, congrArg (fun p => p.2.nextWord) e⟩
  have hx : x = ⟨allocRangeWords s.nextWord n, allocRangeWords_length s.nextWord n⟩ :=
    congrArg Prod.fst e
  rw [hx]
  exact allocRangeWords_vals w s.nextWord n

/-! ### How far a builder step moves the next free word

Where a gadget's first word sits is the entry state's `nextWord` plus what every earlier step
allocated. `Adv m k` says `m` allocates exactly `k` words from every state; the lemmas below give it
for the primitives and for sequencing, so a position is computed from the builder itself. -/

/-- `m` advances the next free word by exactly `k`, from every builder state. -/
def Adv {α : Type} (m : SlabM α) (k : Nat) : Prop :=
  ∀ s, (m.run s).2.nextWord = s.nextWord + k

/-- The state a step leaves, read off the equation `SlabSoundAt.bind` supplies. -/
theorem Adv.of_run {α : Type} {m : SlabM α} {k : Nat} (h : Adv m k) {s s' : SlabSt} {a : α}
    (e : (a, s') = m.run s) : s'.nextWord = s.nextWord + k := by
  rw [show s' = (m.run s).2 from congrArg Prod.snd e]
  exact h s

theorem Adv.pure {α : Type} (a : α) : Adv (Pure.pure a : SlabM α) 0 := fun _ => rfl

theorem Adv.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} {a b : Nat} (hm : Adv m a)
    (hk : ∀ x, Adv (k x) b) : Adv (m >>= k) (a + b) := by
  intro s
  simp only [SlabM.run_bind]
  rw [hk, hm, Nat.add_assoc]

theorem Adv.congr {α : Type} {m : SlabM α} {a b : Nat} (h : Adv m a) (e : a = b) : Adv m b :=
  e ▸ h

/-- Computing a long sequence's advance one step at a time: the rest of the sequence runs from a
state `a` words further on. -/
theorem Adv.run_bind {α β : Type} {m : SlabM α} {k : α → SlabM β} {a T : Nat} {s : SlabSt}
    (hm : Adv m a)
    (hk : ∀ x s', s'.nextWord = s.nextWord + a → ((k x).run s').2.nextWord = T) :
    ((m >>= k).run s).2.nextWord = T := by
  simp only [SlabM.run_bind]
  exact hk _ _ (hm s)

theorem allocPrivWord_adv : Adv allocPrivWord 1 := fun _ => rfl

theorem allocPrivVec_adv (n : Nat) : Adv (allocPrivVec n) n := fun _ => rfl

theorem emitRow_adv (r : SlabAndRow) : Adv (emitRow r) 0 := fun _ => rfl

theorem emitRows_adv (rs : List SlabAndRow) : Adv (emitRows rs) 0 := fun _ => rfl

theorem turboShake1BlockW_adv {n : Nat} (pfx : List UInt8) (msg : WVec n) (domain : UInt8) :
    Adv (turboShake1BlockW pfx msg domain) 325 := fun _ => rfl

/-- A loop whose every body step allocates `k` words allocates `d * k`. -/
theorem foldRangeM_adv {α : Type} (d : Nat) (init : α) (body : Nat → α → SlabM α) {k : Nat}
    (h : ∀ t acc, Adv (body t acc) k) : Adv (foldRangeM d init body) (d * k) := by
  induction d with
  | zero =>
    unfold foldRangeM
    exact (Adv.pure init).congr (Nat.zero_mul k).symm
  | succ t ih =>
    unfold foldRangeM
    exact (Adv.bind ih fun prev => h t prev).congr (by rw [Nat.succ_mul])

/-- Reading a sequence's returned value one step at a time. -/
theorem run_bind_fst {α β : Type} {m : SlabM α} {k : α → SlabM β} {s : SlabSt} {P : β → Prop}
    (hk : ∀ a s', (a, s') = m.run s → P ((k a).run s').1) : P (((m >>= k).run s).1) := by
  simp only [SlabM.run_bind]
  exact hk _ _ rfl

/-- Loop invariant rule from a fixed entry state: when every body step allocates `k` words, step
`t` runs from the state `t * k` words past the entry, so its postcondition can name its words. -/
theorem foldRangeM_soundAt {w : Nat → BitVec 64} {α : Type} (d : Nat) (init : α)
    (body : Nat → α → SlabM α) {k : Nat} (hadv : ∀ t acc, Adv (body t acc) k)
    (Inv : Nat → α → Prop) (s : SlabSt) (h0 : Inv 0 init)
    (hstep : ∀ t acc s', t < d → s'.nextWord = s.nextWord + t * k → Inv t acc →
      SlabSoundAt w s' (body t acc) (Inv (t + 1))) :
    SlabSoundAt w s (foldRangeM d init body) (Inv d) := by
  induction d with
  | zero =>
    unfold foldRangeM
    exact fun _ => h0
  | succ t ih =>
    unfold foldRangeM
    refine SlabSoundAt.bind (ih fun t' acc s' ht => hstep t' acc s' (by omega)) fun acc s' e hInv => ?_
    exact hstep t acc s' (by omega) ((foldRangeM_adv t init body hadv).of_run e) hInv

end SlabAt

/-! ## Word Layout (Bit-Identical to `dreggference_wire::pool5::Pool5SpendWitness`) -/

def range4 (base : Nat) : List Nat := [base, base + 1, base + 2, base + 3]
def range3 (base : Nat) : List Nat := [base, base + 1, base + 2]

def w4 (w : Nat → BitVec 64) (base : Nat) : List (BitVec 64) :=
  [w base, w (base + 1), w (base + 2), w (base + 3)]

@[simp] theorem w4_length (w : Nat → BitVec 64) (base : Nat) : (w4 w base).length = 4 := rfl

def w3 (w : Nat → BitVec 64) (base : Nat) : List (BitVec 64) :=
  [w base, w (base + 1), w (base + 2)]

/-- Words per input slot for tree depth `d`. -/
def inStride (d : Nat) : Nat := 1322 + 345 * d

/-- Words per output slot. -/
def outStride : Nat := 337

/-- Base word of input slot `i ∈ {0, 1}`. -/
def inB (d i : Nat) : Nat := 47 + inStride d * i

/-- Base word of output slot `j ∈ {0, 1, 2}`. -/
def outB (d j : Nat) : Nat := 47 + 2 * inStride d + outStride * j

/-- Base word of Merkle level `t` for input `i`. -/
def lvB5 (d i t : Nat) : Nat := inB d i + 1322 + 345 * t

def eW5 (d i t p : Nat) : Nat := lvB5 d i t + p
def cW5 (d i t p k : Nat) : Nat := lvB5 d i t + 4 + (4 * p + k)
def ndC5 (d i t : Nat) : Nat := lvB5 d i t + 20

def childWords5 (d i t : Nat) : List Nat :=
  (List.range 16).map fun off => lvB5 d i t + 4 + off

/-- Running digest word `k` at Merkle level `t` of input `i`. -/
def curW5 (d i : Nat) : Nat → Nat → Nat
  | 0, k => inB d i + 972 + k
  | t + 1, k => ndC5 d i t + 300 + k

def curOf5 (w : Nat → BitVec 64) (d i t : Nat) : List (BitVec 64) :=
  [w (curW5 d i t 0), w (curW5 d i t 1), w (curW5 d i t 2), w (curW5 d i t 3)]

def childOf5 (w : Nat → BitVec 64) (d i t p : Nat) : List (BitVec 64) :=
  [w (cW5 d i t p 0), w (cW5 d i t p 1), w (cW5 d i t p 2), w (cW5 d i t p 3)]

/-! ## Constraint Rows -/

/-- Strict one-hot row: the four masks XOR to all-ones. -/
def onehot5Row (d i t : Nat) : SlabAndRow :=
  SlabAndRow.eqLin
    ((((SlabLin.word (eW5 d i t 0)).xor (SlabLin.word (eW5 d i t 1))).xor
      (SlabLin.word (eW5 d i t 2))).xor (SlabLin.word (eW5 d i t 3)))
    (SlabLin.const (BitVec.allOnes 64))

/-- Pairwise disjointness rows guaranteeing AT MOST ONE of the 4 masks is all-ones. -/
def disjoint5Rows (d i t : Nat) : List SlabAndRow :=
  [ ⟨SlabLin.word (eW5 d i t 0), SlabLin.word (eW5 d i t 1), SlabLin.zero⟩
  , ⟨SlabLin.word (eW5 d i t 2), SlabLin.word (eW5 d i t 3), SlabLin.zero⟩
  , ⟨(SlabLin.word (eW5 d i t 0)).xor (SlabLin.word (eW5 d i t 1)),
     (SlabLin.word (eW5 d i t 2)).xor (SlabLin.word (eW5 d i t 3)), SlabLin.zero⟩ ]

/-- Bind bits `2*t` and `2*t + 1` of `leafIdx` (`inB d i + 21`) to the unique active mask at level `t`. -/
def idxBit5Rows (d i t : Nat) : List SlabAndRow :=
  let leafIdx := inB d i + 21
  [ ⟨SlabLin.const (1#64 <<< (2 * t)),
     (SlabLin.word leafIdx).xor ((SlabLin.word (eW5 d i t 1)).xor (SlabLin.word (eW5 d i t 3))),
     SlabLin.zero⟩
  , ⟨SlabLin.const (1#64 <<< (2 * t + 1)),
     (SlabLin.word leafIdx).xor ((SlabLin.word (eW5 d i t 2)).xor (SlabLin.word (eW5 d i t 3))),
     SlabLin.zero⟩ ]

/-! ### The leaf index of a real or dummy input

A real input's leaf index is a slot of the tree, below `2 ^ (2 * d)`. A dummy's leaf index has
bit `63` set and no other bit from `2 * d` up, so the nullifier a dummy publishes,
`note5Nullifier` at that index, has an index word no slot has: it equals a live note's nullifier
only through two distinct nullifier messages with one digest. The dummy mask `m` is `0` (real) or
all-ones (dummy), and one row `m &&& 2 ^ (63 - bits) = x >>> bits` states both cases. -/

/-- The leaf-index row of an input with dummy mask word `m` and leaf-index word `x`. -/
def leafIdxRow (m x bits : Nat) : SlabAndRow :=
  ⟨SlabLin.word m, SlabLin.const (1#64 <<< (63 - bits)),
   SlabLin.shift x (.srl (UInt8.ofNat bits))⟩

/-- What the leaf-index row states about `x >>> bits` for a dummy mask `m`. -/
theorem leafIdx_shift_cases {m x : BitVec 64} {bits : Nat} (hb : bits < 64)
    (h : m &&& (1#64 <<< (63 - bits)) = x >>> bits) :
    (m = 0#64 → x.toNat < 2 ^ bits) ∧ (m = BitVec.allOnes 64 → 2 ^ 63 ≤ x.toNat) := by
  constructor
  · intro hm
    rw [hm, BitVec.zero_and] at h
    have h0 := congrArg BitVec.toNat h.symm
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow] at h0
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos bits)).1 h0
  · intro hm
    rw [hm, BitVec.allOnes_and] at h
    have h0 := congrArg BitVec.toNat h.symm
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at h0
    have hp : 2 ^ (63 - bits) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.one_mod_two_pow (by decide), Nat.one_mul, Nat.mod_eq_of_lt hp] at h0
    have hle := Nat.div_mul_le_self x.toNat (2 ^ bits)
    rw [h0, ← Nat.pow_add, show 63 - bits + bits = 63 by omega] at hle
    exact hle

theorem leafIdxRow_sat {w : Nat → BitVec 64} {m x bits : Nat} (hb : bits < 64)
    (h : (leafIdxRow m x bits).Sat w) :
    (w m = 0#64 → (w x).toNat < 2 ^ bits) ∧
      (w m = BitVec.allOnes 64 → 2 ^ 63 ≤ (w x).toNat) := by
  unfold leafIdxRow SlabAndRow.Sat at h
  rw [eval_word, eval_const, eval_shift, eval_srl _ _ (by rw [u8_toNat_ofNat bits (by omega)]; omega),
    u8_toNat_ofNat bits (by omega), BitVec.xor_eq_zero_iff] at h
  exact leafIdx_shift_cases hb h

/-- The leaf-index row as a builder step over a dummy mask word and a leaf-index word. -/
def assertLeafIdxW (isDummy leafIdx : Dsig.Compiler.SlabDsl.WWord) (bits : Nat) :
    Dsig.Compiler.SlabDsl.SlabM Unit :=
  Dsig.Compiler.SlabDsl.emitRow
    ⟨isDummy.lin, SlabLin.const (1#64 <<< (63 - bits)), leafIdx.shift (.srl (UInt8.ofNat bits))⟩

@[simp] theorem assertLeafIdxW_pubIoRev (isDummy leafIdx : Dsig.Compiler.SlabDsl.WWord)
    (bits : Nat) (s : Dsig.Compiler.SlabDsl.SlabSt) :
    ((assertLeafIdxW isDummy leafIdx bits).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertLeafIdxW_sound (w : Nat → BitVec 64) (isDummy leafIdx : Dsig.Compiler.SlabDsl.WWord)
    (bits : Nat) (hb : bits < 64) :
    Dsig.Compiler.SlabDsl.SlabSound w (assertLeafIdxW isDummy leafIdx bits)
      (fun _ => (isDummy.val w = 0#64 → (leafIdx.val w).toNat < 2 ^ bits) ∧
        (isDummy.val w = BitVec.allOnes 64 → 2 ^ 63 ≤ (leafIdx.val w).toNat)) := by
  refine (Dsig.Compiler.SlabDsl.emitRow_sound w _).weaken fun _ h => ?_
  unfold SlabAndRow.Sat at h
  rw [Dsig.Compiler.SlabDsl.WWord.eval_lin, eval_const, Dsig.Compiler.SlabDsl.WWord.eval_shift,
    eval_srl _ _ (by rw [u8_toNat_ofNat bits (by omega)]; omega),
    u8_toNat_ofNat bits (by omega), BitVec.xor_eq_zero_iff] at h
  exact leafIdx_shift_cases hb h

def sel5Row (d i t p k : Nat) : SlabAndRow :=
  ⟨SlabLin.word (eW5 d i t p),
   (SlabLin.word (cW5 d i t p k)).xor (SlabLin.word (curW5 d i t k)), SlabLin.zero⟩

def sel5Rows (d i t : Nat) : List SlabAndRow :=
  (List.range 4).flatMap fun p => (List.range 4).map (sel5Row d i t p)

def lvl5Rows (d i t : Nat) : List SlabAndRow :=
  (List.range 4).map (fun p => boolRow (eW5 d i t p)) ++
  ([onehot5Row d i t] ++
  (disjoint5Rows d i t ++
  (idxBit5Rows d i t ++
  (sel5Rows d i t ++
  hashRows (ndC5 d i t) nodeTag (childWords5 d i t) poolDomain))))

/-- All constraint rows for input slot `i ∈ {0, 1}`. -/
def input5Rows (d i : Nat) : List SlabAndRow :=
  let b := inB d i
  let dummyW := b
  let skWs := range4 (b + 1)
  let guardWs := range4 (b + 5)
  let assetWs := range4 (b + 9)
  let amtW := b + 13
  let appTagWs := range4 (b + 14)
  let saltWs := range3 (b + 18)
  let leafIdxW := b + 21
  let pkOutWs := range4 (b + 322)
  let ownOutWs := range4 (b + 647)
  let cmOutWs := range4 (b + 972)
  let pubNfBase := 8 + 4 * i
  let effW := 42 + i
  [boolRow dummyW] ++
  hashRows (b + 22) pk5Tag skWs poolDomain ++
  hashRows (b + 347) own5Tag (pkOutWs ++ guardWs) poolDomain ++
  hashRows (b + 672) note5Tag (assetWs ++ [amtW] ++ ownOutWs ++ appTagWs ++ saltWs) poolDomain ++
  hashRows (b + 997) nf5Tag (skWs ++ cmOutWs ++ [leafIdxW] ++ range4 4) poolDomain ++
  (List.range 4).map (fun k => SlabAndRow.eqLin (SlabLin.word (b + 1297 + k)) (SlabLin.word (pubNfBase + k))) ++
  [⟨SlabLin.not (SlabLin.word dummyW), SlabLin.word amtW, SlabLin.word effW⟩] ++
  [⟨SlabLin.word dummyW, SlabLin.word amtW, SlabLin.zero⟩] ++
  (List.range 4).map (fun k =>
    ⟨SlabLin.not (SlabLin.word dummyW),
     (SlabLin.word (b + 9 + k)).xor (SlabLin.word (37 + k)), SlabLin.zero⟩) ++
  (List.range 4).map (fun k =>
    ⟨SlabLin.not (SlabLin.word dummyW), SlabLin.word (b + 14 + k), SlabLin.zero⟩) ++
  [leafIdxRow dummyW leafIdxW (2 * d)] ++
  (List.range d).flatMap (lvl5Rows d i) ++
  (List.range 4).map (fun k =>
    ⟨SlabLin.not (SlabLin.word dummyW),
     (SlabLin.word (curW5 d i d k)).xor (SlabLin.word k), SlabLin.zero⟩)

/-- All constraint rows for output slot `j ∈ {0, 1, 2}` (asset fixed to `txAsset` words `37..41`). -/
def output5Rows (d j : Nat) : List SlabAndRow :=
  let o := outB d j
  let pubCmBase := 16 + 4 * j
  hashRows (o + 12) note5Tag
    (range4 37 ++ [o] ++ range4 (o + 1) ++ range4 (o + 5) ++ range3 (o + 9)) poolDomain ++
  (List.range 4).map (fun k => SlabAndRow.eqLin (SlabLin.word (o + 312 + k)) (SlabLin.word (pubCmBase + k)))

/-- The carry word of the public-flow mask: the circuit's last word. -/
def flagCarry (d : Nat) : Nat := 57 + 2 * inStride d + 3 * outStride

/-- The public-flow mask (word `41`: all ones when `pubOut` is not zero, and zero when it is), the public asset it
gates, and the overflow-free `2-in / 3-out` conservation rows. -/
def conservation5Rows (d : Nat) : List SlabAndRow :=
  [ Dsig.Compiler.SlabDsl.carryRow (SlabLin.word 32) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero (flagCarry d)
  , SlabAndRow.eqLin (SlabLin.word 41) (SlabLin.shift (flagCarry d) (.sar 63)) ] ++
  (List.range 4).map (fun k =>
    ⟨SlabLin.word 41, (SlabLin.word (28 + k)).xor (SlabLin.word (37 + k)), SlabLin.zero⟩) ++
  (List.range 4).map (fun k =>
    ⟨SlabLin.not (SlabLin.word 41), SlabLin.word (28 + k), SlabLin.zero⟩) ++
  addNoOverflowRows 42 43 44 ++
  addNoOverflowRows (outB d 0) (outB d 1) 45 ++
  addNoOverflowRows 45 (outB d 2) 46 ++
  addNoOverflowRows 46 32 44

/-- Base word of the 10-word `nf0 ≠ nf1` inequality gadget (`C1`). -/
def neqB (d : Nat) : Nat := 47 + 2 * inStride d + 3 * outStride

/-- In-circuit 4-word nullifier inequality (`nf0 ≠ nf1`, 10 private words, 11 AND rows). -/
def neqNfRows (d : Nat) : List SlabAndRow :=
  let b := neqB d
  [ Dsig.Compiler.SlabDsl.carryRow ((SlabLin.word 8).xor (SlabLin.word 12))
      (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero b
  , SlabAndRow.eqLin (SlabLin.word (b + 1)) (SlabLin.shift b (.sar 63))
  , Dsig.Compiler.SlabDsl.carryRow ((SlabLin.word 9).xor (SlabLin.word 13))
      (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero (b + 2)
  , SlabAndRow.eqLin (SlabLin.word (b + 3)) (SlabLin.shift (b + 2) (.sar 63))
  , Dsig.Compiler.SlabDsl.carryRow ((SlabLin.word 10).xor (SlabLin.word 14))
      (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero (b + 4)
  , SlabAndRow.eqLin (SlabLin.word (b + 5)) (SlabLin.shift (b + 4) (.sar 63))
  , Dsig.Compiler.SlabDsl.carryRow ((SlabLin.word 11).xor (SlabLin.word 15))
      (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero (b + 6)
  , SlabAndRow.eqLin (SlabLin.word (b + 7)) (SlabLin.shift (b + 6) (.sar 63))
  , ⟨SlabLin.not (SlabLin.word (b + 1)), SlabLin.not (SlabLin.word (b + 3)), SlabLin.word (b + 8)⟩
  , ⟨SlabLin.not (SlabLin.word (b + 5)), SlabLin.not (SlabLin.word (b + 7)), SlabLin.word (b + 9)⟩
  , ⟨SlabLin.word (b + 8), SlabLin.word (b + 9), SlabLin.zero⟩ ]

/-- If `w a = w b`, the carry + sign-extend non-zero mask on `w a ^^^ w b` is `0#64`. -/
theorem zero_mask_of_carry_eq {w : Nat → BitVec 64} {a b c m : Nat}
    (hcr : (Dsig.Compiler.SlabDsl.carryRow ((SlabLin.word a).xor (SlabLin.word b))
      (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c).Sat w)
    (hmr : (SlabAndRow.eqLin (SlabLin.word m) (SlabLin.shift c (.sar 63))).Sat w)
    (heq : w a = w b) : w m = 0#64 := by
  have hc := (Dsig.Compiler.SlabDsl.carryRow_spec
    (by rw [eval_zero]; exact Dsig.Compiler.SlabDsl.zero_bits) hcr).1
  rw [eval_xor, eval_word, eval_word, heq, BitVec.xor_self, eval_const, eval_zero,
    BitVec.toNat_zero, BitVec.toNat_allOnes, show ((0#64).getLsbD 0).toNat = 0 from rfl] at hc
  have htop : (w c >>> 63).toNat = 0 := by simpa using hc
  have hmsb : (w c).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at htop
    simp [htop]
  rw [eqLin_sat_iff, eval_word, eval_shift] at hmr
  have hsar : (SlabShiftOp.sar 63).eval (w c) = (w c).sshiftRight 63 := rfl
  rw [hsar] at hmr
  rw [hmr]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero]
  by_cases hi0 : i = 0
  · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hmsb
  · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hmsb]

/-- A word shifted right by 63 with its sign is all ones when its top bit is set, and zero otherwise. -/
private theorem sar63_cases (v : BitVec 64) :
    v.sshiftRight 63 = if (v >>> 63).toNat = 1 then BitVec.allOnes 64 else 0#64 := by
  have hmsb : (v >>> 63).toNat = v.msb.toNat := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := v.isLt
    have : v.toNat / 2 ^ 63 < 2 := by omega
    by_cases hh : v.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
  rw [hmsb]
  cases hm : v.msb
  · simp only [Bool.toNat_false, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]
  · simp only [Bool.toNat_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, decide_eq_true hi]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]

/-- The carry of `w x + allOnes` and its sign extension make `w m` the mask of `w x ≠ 0`. -/
theorem nonzero_mask_of_carry {w : Nat → BitVec 64} {x c m : Nat}
    (hcr : (Dsig.Compiler.SlabDsl.carryRow (SlabLin.word x) (SlabLin.const (BitVec.allOnes 64))
      SlabLin.zero c).Sat w)
    (hmr : (SlabAndRow.eqLin (SlabLin.word m) (SlabLin.shift c (.sar 63))).Sat w) :
    w m = if w x = 0#64 then 0#64 else BitVec.allOnes 64 := by
  have hc := (Dsig.Compiler.SlabDsl.carryRow_spec
    (by rw [eval_zero]; exact Dsig.Compiler.SlabDsl.zero_bits) hcr).1
  rw [eval_word, eval_const, eval_zero, show ((0#64).getLsbD 0).toNat = 0 from rfl,
    BitVec.toNat_allOnes, Nat.add_zero] at hc
  rw [eqLin_sat_iff, eval_word, eval_shift] at hmr
  have hsar : (SlabShiftOp.sar 63).eval (w c) = (w c).sshiftRight 63 := rfl
  rw [hsar, sar63_cases, hc] at hmr
  rw [hmr]
  by_cases hz : w x = 0#64
  · simp [hz]
  · have hpos : 0 < (w x).toNat := by
      rcases Nat.eq_zero_or_pos (w x).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hz
      · exact h0
    have yes : 2 ^ 64 ≤ (w x).toNat + (2 ^ 64 - 1) := by omega
    simp [yes, hz]

theorem neqNfRows_sound {w : Nat → BitVec 64} {d : Nat}
    (h : ∀ r ∈ neqNfRows d, r.Sat w) : w4 w 8 ≠ w4 w 12 := by
  unfold neqNfRows at h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨hc0, hm0, hc1, hm1, hc2, hm2, hc3, hm3, hz01, hz23, hfin⟩ := h
  intro heq
  simp only [w4, List.cons.injEq, and_true] at heq
  obtain ⟨e0, e1, e2, e3⟩ := heq
  have z0 := zero_mask_of_carry_eq hc0 hm0 e0
  have z1 := zero_mask_of_carry_eq hc1 hm1 e1
  have z2 := zero_mask_of_carry_eq hc2 hm2 e2
  have z3 := zero_mask_of_carry_eq hc3 hm3 e3
  unfold SlabAndRow.Sat at hz01 hz23
  simp only [eval_not, eval_word, z0, z1, z2, z3, BitVec.not_zero, BitVec.allOnes_and,
    BitVec.xor_eq_zero_iff] at hz01 hz23
  rw [andZero_sat_iff, eval_word, eval_word, ← hz01, ← hz23, BitVec.allOnes_and] at hfin
  exact absurd hfin (by decide)

/-- The `DRGPOOL5` `2-in / 3-out` multi-asset variable-amount spend circuit at tree depth `d`
(`37` public words; `11,993` words at `d = 12`). -/
def pool5SpendCircuit (d : Nat) : SlabCircuit where
  numWords := 58 + 2 * inStride d + 3 * outStride
  pubIoWords := List.range 37
  andRows :=
    input5Rows d 0 ++ input5Rows d 1 ++
    output5Rows d 0 ++ output5Rows d 1 ++ output5Rows d 2 ++
    conservation5Rows d ++ neqNfRows d

/-! ## Strict One-Hot and Exact `leafIdx = pathIdx` Lemmas -/

/-- Four boolean masks in `{0, allOnes}` satisfying XOR = allOnes and pairwise disjointness:
**exactly one** mask is `allOnes` and the other three are `0`. -/
theorem strict_onehot_cases {a b c d : BitVec 64}
    (ha : a = 0#64 ∨ a = BitVec.allOnes 64) (hb : b = 0#64 ∨ b = BitVec.allOnes 64)
    (hc : c = 0#64 ∨ c = BitVec.allOnes 64) (hd : d = 0#64 ∨ d = BitVec.allOnes 64)
    (hxor : a ^^^ b ^^^ c ^^^ d = BitVec.allOnes 64)
    (hab : a &&& b = 0#64) (hcd : c &&& d = 0#64)
    (habcd : (a ^^^ b) &&& (c ^^^ d) = 0#64) :
    (a = BitVec.allOnes 64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = 0#64) ∨
    (a = 0#64 ∧ b = BitVec.allOnes 64 ∧ c = 0#64 ∧ d = 0#64) ∨
    (a = 0#64 ∧ b = 0#64 ∧ c = BitVec.allOnes 64 ∧ d = 0#64) ∨
    (a = 0#64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = BitVec.allOnes 64) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
    | exact absurd hxor (by decide)
    | exact absurd hab (by decide)
    | exact absurd hcd (by decide)
    | exact absurd habcd (by decide)

theorem bit_mask_zero_iff (k : Nat) (hk : k < 64) (x m : BitVec 64)
    (h : (1#64 <<< k) &&& (x ^^^ m) = 0#64) :
    x.getLsbD k = m.getLsbD k := by
  have hb := congrArg (fun v : BitVec 64 => v.getLsbD k) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero, hk, decide_true, Nat.sub_self, Nat.not_lt.mpr (Nat.le_refl k),
    decide_false, Bool.not_false, Bool.true_and] at hb
  have h1 : (1#64).getLsbD 0 = true := by decide
  rw [h1, Bool.true_and] at hb
  cases hx : x.getLsbD k <;> cases hm : m.getLsbD k <;> simp_all

theorem pathIdx_shift : ∀ (ps : List QuadStep) (j : Nat),
    pathIdx ps j = j * 4 ^ ps.length + pathIdx ps 0
  | [], j => by simp [pathIdx]
  | s :: ps, j => by
    simp only [pathIdx, Nat.mul_zero, Nat.zero_add, List.length_cons]
    rw [pathIdx_shift ps (4 * j + s.1), pathIdx_shift ps s.1, Nat.pow_succ]
    have hmul : (4 * j + s.1) * 4 ^ ps.length = j * (4 ^ ps.length * 4) + s.1 * 4 ^ ps.length := by
      rw [Nat.add_mul, Nat.mul_comm (4 ^ ps.length) 4, ← Nat.mul_assoc, Nat.mul_comm 4 j]
    omega

theorem pathIdx_cons_zero (s : QuadStep) (ps : List QuadStep) :
    pathIdx (s :: ps) 0 = s.1 * 4 ^ ps.length + pathIdx ps 0 := by
  simp only [pathIdx, Nat.mul_zero, Nat.zero_add]
  exact pathIdx_shift ps s.1

theorem four_pow_eq_two_pow (n : Nat) : 4 ^ n = 2 ^ (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.pow_add]

theorem digit4_of_two_bits (x : BitVec 64) (t p : Nat) (hp : p < 4) (_ht : 2 * t + 1 < 64)
    (h0 : x.getLsbD (2 * t) = (p % 2 == 1))
    (h1 : x.getLsbD (2 * t + 1) = (p / 2 == 1)) :
    (x.toNat / 2 ^ (2 * t)) % 4 = p := by
  have hb0 : x.toNat.testBit (2 * t) = (p % 2 == 1) := by
    simpa [BitVec.getLsbD] using h0
  have hb1 : x.toNat.testBit (2 * t + 1) = (p / 2 == 1) := by
    simpa [BitVec.getLsbD] using h1
  rw [Nat.testBit_eq_decide_div_mod_eq] at hb0 hb1
  have hdiv : x.toNat / 2 ^ (2 * t + 1) = (x.toNat / 2 ^ (2 * t)) / 2 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hdiv] at hb1
  let q := x.toNat / 2 ^ (2 * t)
  have hq : q % 4 = q % 2 + 2 * ((q / 2) % 2) := by omega
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp' with rfl | rfl | rfl | rfl <;> simp at hb0 hb1 <;> omega

theorem mod_next_four_pow (n t : Nat) :
    n % 2 ^ (2 * (t + 1)) = ((n / 2 ^ (2 * t)) % 4) * 2 ^ (2 * t) + n % 2 ^ (2 * t) := by
  have hpow : 2 ^ (2 * (t + 1)) = 2 ^ (2 * t) * 4 := by
    rw [Nat.mul_add, Nat.pow_add]
  let b := 2 ^ (2 * t)
  have hb : b > 0 := Nat.two_pow_pos _
  have h1 : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
  have h2 : n / b = 4 * ((n / b) / 4) + (n / b) % 4 := (Nat.div_add_mod (n / b) 4).symm
  have hlt : ((n / b) % 4) * b + n % b < b * 4 := by
    have hrem : n % b < b := Nat.mod_lt n hb
    have hmod : (n / b) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hle : ((n / b) % 4) * b ≤ 3 * b := Nat.mul_le_mul_right b (by omega)
    omega
  have heq : n = (b * 4) * ((n / b) / 4) + (((n / b) % 4) * b + n % b) := by
    calc n = b * (n / b) + n % b := h1
      _ = b * (4 * ((n / b) / 4) + (n / b) % 4) + n % b := by rw [← h2]
      _ = b * (4 * ((n / b) / 4)) + b * ((n / b) % 4) + n % b := by rw [Nat.mul_add]
      _ = (b * 4) * ((n / b) / 4) + (((n / b) % 4) * b + n % b) := by
            rw [Nat.mul_assoc, Nat.mul_comm b ((n / b) % 4), Nat.add_assoc]
  rw [hpow]
  have hmod : ((b * 4) * ((n / b) / 4) + (((n / b) % 4) * b + n % b)) % (b * 4) =
      ((n / b) % 4) * b + n % b := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rwa [← heq] at hmod

/-! ## Level and Path Decoding for `DRGPOOL5` -/

theorem sel5Row_sel {w : Nat → BitVec 64} {d i t p k : Nat} (h : (sel5Row d i t p k).Sat w)
    (hm : w (eW5 d i t p) = BitVec.allOnes 64) : w (cW5 d i t p k) = w (curW5 d i t k) := by
  unfold sel5Row at h
  rw [andZero_sat_iff] at h
  simp only [eval_xor, eval_word] at h
  rw [hm, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h
  exact h

theorem childWords5_map (w : Nat → BitVec 64) (d i t : Nat) :
    (childWords5 d i t).map w =
      childOf5 w d i t 0 ++ (childOf5 w d i t 1 ++ (childOf5 w d i t 2 ++ childOf5 w d i t 3)) := rfl

theorem level5_step (w : Nat → BitVec 64) (d i t : Nat) (ht : 2 * t + 1 < 64)
    (h : ∀ r ∈ lvl5Rows d i t, r.Sat w) :
    ∃ s : QuadStep, StepWF s ∧ curOf5 w d i (t + 1) = climb s (curOf5 w d i t) ∧
      ((w (inB d i + 21)).toNat / 2 ^ (2 * t)) % 4 = s.1 := by
  unfold lvl5Rows at h
  simp only [forall_mem_append', forall_mem_singleton', forall_mem_map_range] at h
  obtain ⟨hb, ho, hdisj, hidx, hs, hc⟩ := h
  have hn := hashRows_sound _ _ _ _ w hc
  have hcur : curOf5 w d i (t + 1) =
      quadNode (childOf5 w d i t 0) (childOf5 w d i t 1)
        (childOf5 w d i t 2) (childOf5 w d i t 3) := by
    have h1 : curOf5 w d i (t + 1) = hash32Lo nodeTag ((childWords5 d i t).map w) :=
      list4_congr (hn 0 (by decide)) (hn 1 (by decide)) (hn 2 (by decide)) (hn 3 (by decide))
    exact h1.trans (congrArg (hash32Lo nodeTag) (childWords5_map w d i t))
  have hsel : ∀ p, p < 4 → ∀ k, k < 4 → (sel5Row d i t p k).Sat w := fun p hp k hk =>
    hs (sel5Row d i t p k) (List.mem_flatMap.2 ⟨p, List.mem_range.2 hp,
      List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩)
  have hch : ∀ p, p < 4 → w (eW5 d i t p) = BitVec.allOnes 64 →
      childOf5 w d i t p = curOf5 w d i t := fun p hp hm =>
    list4_congr (sel5Row_sel (hsel p hp 0 (by decide)) hm)
      (sel5Row_sel (hsel p hp 1 (by decide)) hm)
      (sel5Row_sel (hsel p hp 2 (by decide)) hm)
      (sel5Row_sel (hsel p hp 3 (by decide)) hm)
  unfold onehot5Row at ho
  rw [eqLin_sat_iff] at ho
  simp only [eval_xor, eval_word, eval_const] at ho
  unfold disjoint5Rows at hdisj
  simp only [forall_mem_cons', andZero_sat_iff, eval_xor, eval_word] at hdisj
  obtain ⟨hab, hcd, habcd, _⟩ := hdisj
  unfold idxBit5Rows at hidx
  simp only [forall_mem_cons', andZero_sat_iff, eval_xor, eval_word,
    eval_const] at hidx
  obtain ⟨hbit0, hbit1, _⟩ := hidx
  have hcases := strict_onehot_cases
    (boolRow_sat (hb 0 (by decide))) (boolRow_sat (hb 1 (by decide)))
    (boolRow_sat (hb 2 (by decide))) (boolRow_sat (hb 3 (by decide)))
    ho hab hcd habcd
  rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · refine ⟨(0, childOf5 w d i t 1, childOf5 w d i t 2, childOf5 w d i t 3),
      ⟨(by decide : (0 : Nat) < 4), rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact hcur.trans ((congrArg
        (fun c => quadNode c (childOf5 w d i t 1) (childOf5 w d i t 2) (childOf5 w d i t 3))
        (hch 0 (by decide) h0)).trans (climb_zero _ _ _ _).symm)
    · rw [h1, h3] at hbit0; rw [h2, h3] at hbit1
      exact digit4_of_two_bits _ t 0 (by decide) ht
        (by
          have hb := bit_mask_zero_iff (2 * t) (by omega) _ _ hbit0
          simpa [BitVec.getLsbD_xor] using hb)
        (by
          have hb := bit_mask_zero_iff (2 * t + 1) ht _ _ hbit1
          simpa [BitVec.getLsbD_xor] using hb)
  · refine ⟨(1, childOf5 w d i t 0, childOf5 w d i t 2, childOf5 w d i t 3),
      ⟨(by decide : (1 : Nat) < 4), rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact hcur.trans ((congrArg
        (fun c => quadNode (childOf5 w d i t 0) c (childOf5 w d i t 2) (childOf5 w d i t 3))
        (hch 1 (by decide) h1)).trans (climb_one _ _ _ _).symm)
    · rw [h1, h3] at hbit0; rw [h2, h3] at hbit1
      exact digit4_of_two_bits _ t 1 (by decide) ht
        (by
          have hb := bit_mask_zero_iff (2 * t) (by omega) _ _ hbit0
          rw [BitVec.xor_zero, BitVec.getLsbD_allOnes, decide_eq_true (by omega)] at hb
          exact hb)
        (by
          have hb := bit_mask_zero_iff (2 * t + 1) ht _ _ hbit1
          simpa [BitVec.getLsbD_xor] using hb)
  · refine ⟨(2, childOf5 w d i t 0, childOf5 w d i t 1, childOf5 w d i t 3),
      ⟨(by decide : (2 : Nat) < 4), rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact hcur.trans ((congrArg
        (fun c => quadNode (childOf5 w d i t 0) (childOf5 w d i t 1) c (childOf5 w d i t 3))
        (hch 2 (by decide) h2)).trans (climb_two _ _ _ _).symm)
    · rw [h1, h3] at hbit0; rw [h2, h3] at hbit1
      exact digit4_of_two_bits _ t 2 (by decide) ht
        (by
          have hb := bit_mask_zero_iff (2 * t) (by omega) _ _ hbit0
          simpa [BitVec.getLsbD_xor] using hb)
        (by
          have hb := bit_mask_zero_iff (2 * t + 1) ht _ _ hbit1
          rw [BitVec.xor_zero, BitVec.getLsbD_allOnes, decide_eq_true ht] at hb
          exact hb)
  · refine ⟨(3, childOf5 w d i t 0, childOf5 w d i t 1, childOf5 w d i t 2),
      ⟨(by decide : (3 : Nat) < 4), rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact hcur.trans ((congrArg
        (fun c => quadNode (childOf5 w d i t 0) (childOf5 w d i t 1) (childOf5 w d i t 2) c)
        (hch 3 (by decide) h3)).trans (climb_three _ _ _ _).symm)
    · rw [h1, h3] at hbit0; rw [h2, h3] at hbit1
      exact digit4_of_two_bits _ t 3 (by decide) ht
        (by
          have hb := bit_mask_zero_iff (2 * t) (by omega) _ _ hbit0
          rw [BitVec.zero_xor, BitVec.getLsbD_allOnes, decide_eq_true (by omega)] at hb
          exact hb)
        (by
          have hb := bit_mask_zero_iff (2 * t + 1) ht _ _ hbit1
          rw [BitVec.zero_xor, BitVec.getLsbD_allOnes, decide_eq_true ht] at hb
          exact hb)

theorem cur_path5 (w : Nat → BitVec 64) (d i : Nat) (hd : 2 * d < 64)
    (h : ∀ t, t < d → ∀ r ∈ lvl5Rows d i t, r.Sat w) :
    ∀ t, t ≤ d → ∃ ps : List QuadStep,
      ps.length = t ∧ (∀ s ∈ ps, StepWF s) ∧
        curOf5 w d i t = pathRoot ps (curOf5 w d i 0) ∧
        (w (inB d i + 21)).toNat % 2 ^ (2 * t) = pathIdx ps 0
  | 0, _ => ⟨[], rfl, (fun _ hs => nomatch hs), rfl, by simp [pathIdx, Nat.mod_one]⟩
  | t + 1, ht => by
    obtain ⟨ps, hlen, hwf, hcur, hmod⟩ := cur_path5 w d i hd h t (by omega)
    obtain ⟨s, hs, hstep, hdig⟩ := level5_step w d i t (by omega) (h t (by omega))
    refine ⟨s :: ps, by simp [hlen], ?_, hstep.trans (congrArg (climb s) hcur), ?_⟩
    · intro s' hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact hs
      · exact hwf s' hs'
    · rw [pathIdx_cons_zero, hlen, four_pow_eq_two_pow, ← hmod, ← hdig]
      exact mod_next_four_pow (w (inB d i + 21)).toNat t

/-! ## Input & Output Slot Decoding -/

/-- Decoded validity witness of one input slot of a `DRGPOOL5` spend. -/
structure ValidInput5 (d : Nat) (poolRoot poolScope nf txAsset : List (BitVec 64))
    (effAmt : BitVec 64) : Type where
  isDummy : Bool
  skSpend : List (BitVec 64)
  guardRoot : List (BitVec 64)
  asset : List (BitVec 64)
  amt : BitVec 64
  appTag : List (BitVec 64)
  salt : List (BitVec 64)
  leafIdx : BitVec 64
  hsk : skSpend.length = 4
  hguard : guardRoot.length = 4
  hasset : asset.length = 4
  happ : appTag.length = 4
  hsalt : salt.length = 3
  hleafIdxBound : isDummy = false → leafIdx.toNat < 4 ^ d
  hdummyIdx : isDummy = true → 2 ^ 63 ≤ leafIdx.toNat
  hdummyZero : isDummy = true → amt = 0#64
  hnf : nf = note5Nullifier skSpend
    (note5Commit asset amt (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt) leafIdx poolScope
  heff : effAmt = if isDummy then 0#64 else amt
  hrealAsset : isDummy = false → asset = txAsset
  hrealStandard : isDummy = false → appTag = List.replicate 4 0#64
  hrealMember : isDummy = false →
    QuadMemberAt d poolRoot
      (note5Commit asset amt (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt) leafIdx.toNat

/-- Decoded validity witness of one output slot of a `DRGPOOL5` spend. -/
structure ValidOutput5 (txAsset cmOut : List (BitVec 64)) (outAmt : BitVec 64) : Type where
  owner : List (BitVec 64)
  appTag : List (BitVec 64)
  salt : List (BitVec 64)
  howner : owner.length = 4
  happ : appTag.length = 4
  hsalt : salt.length = 3
  hcm : cmOut = note5Commit txAsset outAmt owner appTag salt

/-- The commitment an input opening hashes to. -/
def ValidInput5.cm {d : Nat} {poolRoot poolScope nf txAsset : List (BitVec 64)}
    {effAmt : BitVec 64} (v : ValidInput5 d poolRoot poolScope nf txAsset effAmt) :
    List (BitVec 64) :=
  note5Commit v.asset v.amt (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.appTag v.salt

/-- Bind each field hashed by a note opening to the actual input slot,
including for dummy notes. -/
structure ValidInput5.AtWords {d : Nat} {root scope nf asset : List (BitVec 64)}
    {eff : BitVec 64} (v : ValidInput5 d root scope nf asset eff)
    (w : Nat → BitVec 64) (i : Nat) : Prop where
  sk : v.skSpend = w4 w (inB d i + 1)
  guard : v.guardRoot = w4 w (inB d i + 5)
  token : v.asset = w4 w (inB d i + 9)
  value : v.amt = w (inB d i + 13)
  tag : v.appTag = w4 w (inB d i + 14)
  salt : v.salt = w3 w (inB d i + 18)

/-- Input slot `i` of a satisfying trace decodes to an opening whose commitment is the trace's
commitment words `w4 w (inB d i + 972)` and whose leaf index is the trace's word
`w (inB d i + 21)`. -/
theorem decode_input5_traced (w : Nat → BitVec 64) (d i : Nat) (hd : 2 * d < 64)
    (h : ∀ r ∈ input5Rows d i, r.Sat w) :
    ∃ v : ValidInput5 d (w4 w 0) (w4 w 4) (w4 w (8 + 4 * i)) (w4 w 37) (w (42 + i)),
      v.cm = w4 w (inB d i + 972) ∧ v.leafIdx = w (inB d i + 21) ∧ v.AtWords w i := by
  let b := inB d i
  unfold input5Rows at h
  simp only [forall_mem_append', forall_mem_singleton', forall_mem_map_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdum, hpk⟩, hown⟩, hcm⟩, hnf⟩, hnfEq⟩, heffRow⟩, hdumAmt⟩, hassetRow⟩,
    happZeroRow⟩, hleafRow⟩, hlvl⟩, hrootRow⟩ := h
  have hpkS := hashRows_sound _ _ _ _ w hpk
  have hpkEq : w4 w (b + 322) = pkPrf5 (w4 w (b + 1)) :=
    list4_congr (hpkS 0 (by decide)) (hpkS 1 (by decide)) (hpkS 2 (by decide)) (hpkS 3 (by decide))
  have hownS := hashRows_sound _ _ _ _ w hown
  have hownMsg : (range4 (b + 322) ++ range4 (b + 5)).map w = w4 w (b + 322) ++ w4 w (b + 5) := rfl
  have hownEq : w4 w (b + 647) = ownerRoot5 (pkPrf5 (w4 w (b + 1))) (w4 w (b + 5)) := by
    have h1 : w4 w (b + 647) = hash32Lo own5Tag ((range4 (b + 322) ++ range4 (b + 5)).map w) :=
      list4_congr (hownS 0 (by decide)) (hownS 1 (by decide)) (hownS 2 (by decide)) (hownS 3 (by decide))
    rw [hownMsg, hpkEq] at h1
    exact h1
  have hcmS := hashRows_sound _ _ _ _ w hcm
  have hcmMsg : (range4 (b + 9) ++ [b + 13] ++ range4 (b + 647) ++ range4 (b + 14) ++ range3 (b + 18)).map w =
      note5Words (w4 w (b + 9)) (w (b + 13)) (w4 w (b + 647)) (w4 w (b + 14)) (w3 w (b + 18)) := rfl
  have hcmEq : w4 w (b + 972) =
      note5Commit (w4 w (b + 9)) (w (b + 13))
        (ownerRoot5 (pkPrf5 (w4 w (b + 1))) (w4 w (b + 5))) (w4 w (b + 14)) (w3 w (b + 18)) := by
    have h1 : w4 w (b + 972) = hash32Lo note5Tag
        ((range4 (b + 9) ++ [b + 13] ++ range4 (b + 647) ++ range4 (b + 14) ++ range3 (b + 18)).map w) :=
      list4_congr (hcmS 0 (by decide)) (hcmS 1 (by decide)) (hcmS 2 (by decide)) (hcmS 3 (by decide))
    rw [hcmMsg, hownEq] at h1
    exact h1
  have hnfS := hashRows_sound _ _ _ _ w hnf
  have hnfMsg : (range4 (b + 1) ++ range4 (b + 972) ++ [b + 21] ++ range4 4).map w =
      w4 w (b + 1) ++ w4 w (b + 972) ++ [w (b + 21)] ++ w4 w 4 := rfl
  have hnfEq' : w4 w (8 + 4 * i) = note5Nullifier (w4 w (b + 1)) (w4 w (b + 972)) (w (b + 21)) (w4 w 4) := by
    have f : ∀ k, k < 4 → w (8 + 4 * i + k) = hashOut nf5Tag
        ((range4 (b + 1) ++ range4 (b + 972) ++ [b + 21] ++ range4 4).map w) k := fun k hk =>
      ((eqWord_sat_iff w _ _).1 (hnfEq k hk)).symm.trans (hnfS k (by omega))
    have h1 : w4 w (8 + 4 * i) =
        hash32Lo nf5Tag ((range4 (b + 1) ++ range4 (b + 972) ++ [b + 21] ++ range4 4).map w) :=
      list4_congr (f 0 (by decide)) (f 1 (by decide)) (f 2 (by decide)) (f 3 (by decide))
    rw [hnfMsg] at h1
    exact h1
  rw [hcmEq] at hnfEq'
  -- The leaf-index row: a real index is below `2 ^ (2 * d)`, a dummy's has bit 63 set.
  obtain ⟨hidxReal, hidxDummy⟩ := leafIdxRow_sat (w := w) (m := b) (x := b + 21) (by omega) hleafRow
  -- Path extraction & exact `leafIdx = pathIdx ps 0` for a real input.
  have hlv : ∀ t, t < d → ∀ r ∈ lvl5Rows d i t, r.Sat w := fun t ht r hr =>
    hlvl r (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hr⟩)
  obtain ⟨ps, hplen, hpwf, hpcur, hpmod⟩ := cur_path5 w d i hd hlv d (Nat.le_refl _)
  -- Dummy flag cases (`0` = real, `allOnes` = dummy).
  have hdb := boolRow_sat hdum
  have hcur0 : curOf5 w d i 0 = w4 w (b + 972) := rfl
  rcases hdb with hreal | hdummy
  · -- Real input (`dummy = 0`, `~~~dummy = allOnes`).
    have hlt2d := hidxReal hreal
    have hlt4d : (w (b + 21)).toNat < 4 ^ d := by
      rw [four_pow_eq_two_pow]; exact hlt2d
    have hpidx : pathIdx ps 0 = (w (b + 21)).toNat := by
      rw [← hpmod, Nat.mod_eq_of_lt hlt2d]
    refine ⟨⟨false, w4 w (b + 1), w4 w (b + 5), w4 w (b + 9), w (b + 13), w4 w (b + 14),
      w3 w (b + 18), w (b + 21), rfl, rfl, rfl, rfl, rfl, fun _ => hlt4d, (fun h => nomatch h),
      (fun h => nomatch h), hnfEq', ?_, ?_, ?_, ?_⟩, hcmEq.symm, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · unfold SlabAndRow.Sat at heffRow
      simp only [eval_not, eval_word, hreal, BitVec.not_zero, BitVec.allOnes_and,
        BitVec.xor_eq_zero_iff] at heffRow
      exact heffRow.symm
    · intro _
      have fa : ∀ k, k < 4 → w (b + 9 + k) = w (37 + k) := fun k hk => by
        have hr := hassetRow k hk
        rw [andZero_sat_iff] at hr
        simp only [eval_not, eval_xor, eval_word, hreal, BitVec.not_zero, BitVec.allOnes_and,
          BitVec.xor_eq_zero_iff] at hr
        exact hr
      exact list4_congr (fa 0 (by decide)) (fa 1 (by decide)) (fa 2 (by decide)) (fa 3 (by decide))
    · intro _
      have ft : ∀ k, k < 4 → w (b + 14 + k) = 0#64 := fun k hk => by
        have hr := happZeroRow k hk
        rw [andZero_sat_iff] at hr
        simp only [eval_not, eval_word, hreal, BitVec.not_zero, BitVec.allOnes_and] at hr
        exact hr
      exact list4_congr (ft 0 (by decide)) (ft 1 (by decide)) (ft 2 (by decide)) (ft 3 (by decide))
    · intro _
      have fr : ∀ k, k < 4 → w (curW5 d i d k) = w k := fun k hk => by
        have hr := hrootRow k hk
        rw [andZero_sat_iff] at hr
        simp only [eval_not, eval_xor, eval_word, hreal, BitVec.not_zero, BitVec.allOnes_and,
          BitVec.xor_eq_zero_iff] at hr
        exact hr
      have htop : curOf5 w d i d = w4 w 0 :=
        list4_congr (fr 0 (by decide)) (fr 1 (by decide)) (fr 2 (by decide)) (fr 3 (by decide))
      refine ⟨ps, hplen, hpwf, ?_, hpidx⟩
      rw [← hcmEq, ← hcur0, ← hpcur, htop]
  · -- Dummy input (`dummy = allOnes`, `~~~dummy = 0`): zero amount, `effAmt = 0`, and a leaf
    -- index with bit 63 set.
    have hamt0 : w (b + 13) = 0#64 := by
      rw [andZero_sat_iff, eval_word, eval_word, hdummy, BitVec.allOnes_and] at hdumAmt
      exact hdumAmt
    refine ⟨⟨true, w4 w (b + 1), w4 w (b + 5), w4 w (b + 9), w (b + 13), w4 w (b + 14),
      w3 w (b + 18), w (b + 21), rfl, rfl, rfl, rfl, rfl, (fun h => nomatch h),
      (fun _ => hidxDummy hdummy), (fun _ => hamt0), hnfEq', ?_,
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩, hcmEq.symm, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    unfold SlabAndRow.Sat at heffRow
    simp only [eval_not, eval_word, hdummy, BitVec.not_allOnes, BitVec.zero_and,
      BitVec.zero_xor] at heffRow
    exact heffRow

theorem decode_input5 (w : Nat → BitVec 64) (d i : Nat) (hd : 2 * d < 64)
    (h : ∀ r ∈ input5Rows d i, r.Sat w) :
    ∃ v : ValidInput5 d (w4 w 0) (w4 w 4) (w4 w (8 + 4 * i)) (w4 w 37) (w (42 + i)),
      v.cm = w4 w (inB d i + 972) ∧ v.leafIdx = w (inB d i + 21) := by
  obtain ⟨v, cm, idx, _⟩ := decode_input5_traced w d i hd h
  exact ⟨v, cm, idx⟩

/-- The note message actually absorbed for output slot `j` of a spend trace. -/
def outputWords5 (w : Nat → BitVec 64) (d j : Nat) : List (BitVec 64) :=
  let o := outB d j
  note5Words (w4 w 37) (w o) (w4 w (o + 1)) (w4 w (o + 5)) (w3 w (o + 9))

def decode_output5 (w : Nat → BitVec 64) (d j : Nat) (h : ∀ r ∈ output5Rows d j, r.Sat w) :
    ValidOutput5 (w4 w 37) (w4 w (16 + 4 * j)) (w (outB d j)) := by
  let o := outB d j
  unfold output5Rows at h
  rw [forall_mem_append', forall_mem_map_range] at h
  obtain ⟨hcm, hEq⟩ := h
  have hs := hashRows_sound _ _ _ _ w hcm
  have hmsg : (range4 37 ++ [o] ++ range4 (o + 1) ++ range4 (o + 5) ++ range3 (o + 9)).map w =
      note5Words (w4 w 37) (w o) (w4 w (o + 1)) (w4 w (o + 5)) (w3 w (o + 9)) := rfl
  have f : ∀ k, k < 4 → w (16 + 4 * j + k) = hashOut note5Tag
      ((range4 37 ++ [o] ++ range4 (o + 1) ++ range4 (o + 5) ++ range3 (o + 9)).map w) k :=
    fun k hk => ((eqWord_sat_iff w _ _).1 (hEq k hk)).symm.trans (hs k (by omega))
  have h1 : w4 w (16 + 4 * j) =
      hash32Lo note5Tag ((range4 37 ++ [o] ++ range4 (o + 1) ++ range4 (o + 5) ++ range3 (o + 9)).map w) :=
    list4_congr (f 0 (by decide)) (f 1 (by decide)) (f 2 (by decide)) (f 3 (by decide))
  rw [hmsg] at h1
  exact ⟨w4 w (o + 1), w4 w (o + 5), w3 w (o + 9), rfl, rfl, rfl, h1⟩

/-! ## Main Soundness Theorems -/

/-- **Circuit soundness (no hash assumption):**
Every satisfying trace of `pool5SpendCircuit d` (`2 * d < 64`) proves:
* two valid inputs (each real with verified `owner_root`, 135-byte `note5Commit`, 111-byte
  deployment-bound `note5Nullifier` at `leafIdx = pathIdx`, and depth-`d` 4-ary path to
  `poolRoot`; or dummy with amount `0`, contributing `0`, whose leaf index is at or above
  `2 ^ 63`), input `i` being the trace's own opening: its
  commitment is the trace's words `w4 w (inB d i + 972)` and its leaf index `w (inB d i + 21)`,
* three valid 135-byte output notes over `txAsset` with the trace’s messages (`outputWords5`),
* **exact natural-number conservation** `effIn0 + effIn1 = out0 + out1 + out2 + pubOut`
  over the naturals, and
* `pubOut ≠ 0 → pubAsset = txAsset`, and `pubOut = 0 → pubAsset = 0`: the public-flow mask, word
  `41`, is of `pubOut` itself, so a spend that moves nothing out publishes no asset. -/
theorem pool5SpendCircuit_sat_implies_traced (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset binding : List (BitVec 64))
    (pubOut : BitVec 64)
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hCm2 : cmOut2.length = 4)
    (hPubA : pubAsset.length = 4) (_hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (h : (pool5SpendCircuit d).Sat
      (poolRoot ++ poolScope ++ nf0 ++ nf1 ++ cmOut0 ++ cmOut1 ++ cmOut2 ++
        pubAsset ++ [pubOut] ++ binding) w) :
    ∃ (txAsset : List (BitVec 64)) (eff0 eff1 o0 o1 o2 : BitVec 64),
      txAsset.length = 4 ∧
      (∃ v0 : ValidInput5 d poolRoot poolScope nf0 txAsset eff0,
        v0.cm = w4 w (inB d 0 + 972) ∧ v0.leafIdx = w (inB d 0 + 21) ∧ v0.AtWords w 0) ∧
      (∃ v1 : ValidInput5 d poolRoot poolScope nf1 txAsset eff1,
        v1.cm = w4 w (inB d 1 + 972) ∧ v1.leafIdx = w (inB d 1 + 21) ∧ v1.AtWords w 1) ∧
      (∃ v : ValidOutput5 txAsset cmOut0 o0,
        note5Words txAsset o0 v.owner v.appTag v.salt = outputWords5 w d 0) ∧
      (∃ v : ValidOutput5 txAsset cmOut1 o1,
        note5Words txAsset o1 v.owner v.appTag v.salt = outputWords5 w d 1) ∧
      (∃ v : ValidOutput5 txAsset cmOut2 o2,
        note5Words txAsset o2 v.owner v.appTag v.salt = outputWords5 w d 2) ∧
      eff0.toNat + eff1.toNat = o0.toNat + o1.toNat + o2.toNat + pubOut.toNat ∧
      (pubOut ≠ 0#64 → pubAsset = txAsset) ∧
      nf0 ≠ nf1 ∧
      (pubAsset = txAsset ∨ pubAsset = List.replicate 4 0#64) ∧
      (pubOut = 0#64 → pubAsset = List.replicate 4 0#64) := by
  rw [sat_iff_pubIo] at h
  obtain ⟨hio, hand, -, -⟩ := h
  have hio' : poolRoot ++ poolScope ++ nf0 ++ nf1 ++ cmOut0 ++ cmOut1 ++ cmOut2 ++
      pubAsset ++ [pubOut] ++ binding =
      w4 w 0 ++ w4 w 4 ++ w4 w 8 ++ w4 w 12 ++ w4 w 16 ++ w4 w 20 ++ w4 w 24 ++
        w4 w 28 ++ [w 32] ++ w4 w 33 := hio
  obtain ⟨hpre8, _⟩ := List.append_inj hio' (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1, hCm2, hPubA])
  obtain ⟨hpre7, hPubOutEq⟩ := List.append_inj hpre8 (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1, hCm2, hPubA])
  obtain ⟨hpre6, hPubAEq⟩ := List.append_inj hpre7 (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1, hCm2])
  obtain ⟨hpre5, hCm2Eq⟩ := List.append_inj hpre6 (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1])
  obtain ⟨hpre4, hCm1Eq⟩ := List.append_inj hpre5 (by simp [hRoot, hScope, hNf0, hNf1, hCm0])
  obtain ⟨hpre3, hCm0Eq⟩ := List.append_inj hpre4 (by simp [hRoot, hScope, hNf0, hNf1])
  obtain ⟨hpre2, hNf1Eq⟩ := List.append_inj hpre3 (by simp [hRoot, hScope, hNf0])
  obtain ⟨hpre1, hNf0Eq⟩ := List.append_inj hpre2 (by simp [hRoot, hScope])
  obtain ⟨hRootEq, hScopeEq⟩ := List.append_inj hpre1 hRoot
  have hpo : pubOut = w 32 := List.cons.inj hPubOutEq |>.1
  simp only [pool5SpendCircuit, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append,
    forall_mem_append'] at hand
  obtain ⟨⟨⟨⟨⟨⟨hi0, hi1⟩, ho0⟩, ho1⟩, ho2⟩, hcons⟩, hneq⟩ := hand
  have hNfNeq : w4 w 8 ≠ w4 w 12 := neqNfRows_sound hneq
  have dIn0 := decode_input5_traced w d 0 hd hi0
  have dIn1 := decode_input5_traced w d 1 hd hi1
  let dOut0 := decode_output5 w d 0 ho0
  let dOut1 := decode_output5 w d 1 ho1
  let dOut2 := decode_output5 w d 2 ho2
  unfold conservation5Rows at hcons
  simp only [forall_mem_append', forall_mem_cons',
    forall_mem_map_range] at hcons
  obtain ⟨⟨⟨⟨⟨⟨⟨hCarry, hFlag, _⟩, hPubEq⟩, hPubZero⟩, hAddIn⟩, hAdd01⟩, hAdd012⟩, hAddTot⟩ := hcons
  have hMask := nonzero_mask_of_carry hCarry hFlag
  have hS1 := addNoOverflowRows_sound hAddIn
  have hS2 := addNoOverflowRows_sound hAdd01
  have hS3 := addNoOverflowRows_sound hAdd012
  have hS4 := addNoOverflowRows_sound hAddTot
  have hBal : (w 42).toNat + (w 43).toNat =
      (w (outB d 0)).toNat + (w (outB d 1)).toNat + (w (outB d 2)).toNat + (w 32).toNat := by
    omega
  have hPubNz : w 32 ≠ 0#64 → w4 w 28 = w4 w 37 := by
    intro hne
    have hones : w 41 = BitVec.allOnes 64 := by rw [hMask]; simp [hne]
    have f : ∀ k, k < 4 → w (28 + k) = w (37 + k) := fun k hk => by
      have hr := hPubEq k hk
      rw [andZero_sat_iff] at hr
      simp only [eval_xor, eval_word, hones, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at hr
      exact hr
    exact list4_congr (f 0 (by decide)) (f 1 (by decide)) (f 2 (by decide)) (f 3 (by decide))
  have hPubZ : w 32 = 0#64 → w4 w 28 = List.replicate 4 0#64 := by
    intro he
    have hzero : w 41 = 0#64 := by rw [hMask]; simp [he]
    have f : ∀ k, k < 4 → w (28 + k) = 0#64 := fun k hk => by
      have hr := hPubZero k hk
      rw [andZero_sat_iff] at hr
      simp only [eval_not, eval_word, hzero, BitVec.not_zero, BitVec.allOnes_and] at hr
      exact hr
    exact list4_congr (f 0 (by decide)) (f 1 (by decide)) (f 2 (by decide)) (f 3 (by decide))
  have hPubCases : w4 w 28 = w4 w 37 ∨ w4 w 28 = List.replicate 4 0#64 := by
    by_cases he : w 32 = 0#64
    · exact .inr (hPubZ he)
    · exact .inl (hPubNz he)
  rw [hRootEq, hScopeEq, hNf0Eq, hNf1Eq, hCm0Eq, hCm1Eq, hCm2Eq, hPubAEq, hpo]
  exact ⟨w4 w 37, w 42, w 43, w (outB d 0), w (outB d 1), w (outB d 2),
    rfl, dIn0, dIn1, ⟨dOut0, rfl⟩, ⟨dOut1, rfl⟩, ⟨dOut2, rfl⟩,
    hBal, hPubNz, hNfNeq, hPubCases, hPubZ⟩

theorem pool5SpendCircuit_sat_implies_valid (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset binding : List (BitVec 64))
    (pubOut : BitVec 64)
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hCm2 : cmOut2.length = 4)
    (hPubA : pubAsset.length = 4) (_hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (h : (pool5SpendCircuit d).Sat
      (poolRoot ++ poolScope ++ nf0 ++ nf1 ++ cmOut0 ++ cmOut1 ++ cmOut2 ++
        pubAsset ++ [pubOut] ++ binding) w) :
    ∃ (txAsset : List (BitVec 64)) (eff0 eff1 o0 o1 o2 : BitVec 64),
      txAsset.length = 4 ∧
      (∃ v0 : ValidInput5 d poolRoot poolScope nf0 txAsset eff0,
        v0.cm = w4 w (inB d 0 + 972) ∧ v0.leafIdx = w (inB d 0 + 21)) ∧
      (∃ v1 : ValidInput5 d poolRoot poolScope nf1 txAsset eff1,
        v1.cm = w4 w (inB d 1 + 972) ∧ v1.leafIdx = w (inB d 1 + 21)) ∧
      Nonempty (ValidOutput5 txAsset cmOut0 o0) ∧
      Nonempty (ValidOutput5 txAsset cmOut1 o1) ∧
      Nonempty (ValidOutput5 txAsset cmOut2 o2) ∧
      eff0.toNat + eff1.toNat = o0.toNat + o1.toNat + o2.toNat + pubOut.toNat ∧
      (pubOut ≠ 0#64 → pubAsset = txAsset) ∧
      nf0 ≠ nf1 ∧
      (pubAsset = txAsset ∨ pubAsset = List.replicate 4 0#64) ∧
      (pubOut = 0#64 → pubAsset = List.replicate 4 0#64) := by
  obtain ⟨a, e, f, x, y, z, ha, ⟨u, hu, iu, _⟩, ⟨v, hv, iv, _⟩,
      ⟨o0, _⟩, ⟨o1, _⟩, ⟨o2, _⟩, rest⟩ :=
    pool5SpendCircuit_sat_implies_traced d hd poolRoot poolScope nf0 nf1 cmOut0 cmOut1 cmOut2
      pubAsset binding pubOut hRoot hScope hNf0 hNf1 hCm0 hCm1 hCm2 hPubA _hBind w h
  exact ⟨a, e, f, x, y, z, ha, ⟨u, hu, iu⟩, ⟨v, hv, iv⟩, ⟨o0⟩, ⟨o1⟩, ⟨o2⟩, rest⟩

/-- A non-dummy `ValidInput5` witness against `pool5Root d leaves` resolves its slot. -/
theorem validInput5_extract_slot (d : Nat) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    {poolScope nf txAsset : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidInput5 d (pool5Root d leaves) poolScope nf txAsset effAmt)
    (hreal : vin.isDummy = false) :
    SlotResolved d leaves
      (note5Commit vin.asset vin.amt
        (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
      vin.leafIdx.toNat :=
  slotResolved_of_member d leaves hleaves rfl (vin.hrealMember hreal)

/-- **Pool soundness (`DRGPOOL5`):** Against any pool `leaves` with root `pool5Root d leaves`,
a satisfying trace yields a fully conserved `2-in / 3-out` multi-asset spend whose input `i` is
the trace's own opening (commitment `w4 w (inB d i + 972)`, leaf index `w (inB d i + 21)`).
A dummy input has amount `0` and a leaf index at or above `2 ^ 63`, so its nullifier is no slot's
(`pool5_dummy_nullifier_collision`). A non-dummy input is `SlotResolved` at its
`leafIdx < 4 ^ d`: the slot holds the commitment; or
the commitment is the empty leaf; or a depth-`d` path from it reaches the root at that index and
every such path, the trace's own included, has two colliding node calls (`PathsCollide`). -/
theorem pool5SpendCircuit_sound (d : Nat) (hd : 2 * d < 64) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (poolScope nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset binding : List (BitVec 64))
    (pubOut : BitVec 64)
    (hScope : poolScope.length = 4) (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hCm2 : cmOut2.length = 4)
    (hPubA : pubAsset.length = 4) (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (h : (pool5SpendCircuit d).Sat
      (pool5Root d leaves ++ poolScope ++ nf0 ++ nf1 ++ cmOut0 ++ cmOut1 ++ cmOut2 ++
        pubAsset ++ [pubOut] ++ binding) w) :
    ∃ (txAsset : List (BitVec 64)) (eff0 eff1 o0 o1 o2 : BitVec 64)
      (v0 : ValidInput5 d (pool5Root d leaves) poolScope nf0 txAsset eff0)
      (v1 : ValidInput5 d (pool5Root d leaves) poolScope nf1 txAsset eff1),
      txAsset.length = 4 ∧
      v0.cm = w4 w (inB d 0 + 972) ∧ v0.leafIdx = w (inB d 0 + 21) ∧
      v1.cm = w4 w (inB d 1 + 972) ∧ v1.leafIdx = w (inB d 1 + 21) ∧
      (v0.isDummy = false →
        SlotResolved d leaves
          (note5Commit v0.asset v0.amt
            (ownerRoot5 (pkPrf5 v0.skSpend) v0.guardRoot) v0.appTag v0.salt)
          v0.leafIdx.toNat) ∧
      (v1.isDummy = false →
        SlotResolved d leaves
          (note5Commit v1.asset v1.amt
            (ownerRoot5 (pkPrf5 v1.skSpend) v1.guardRoot) v1.appTag v1.salt)
          v1.leafIdx.toNat) ∧
      Nonempty (ValidOutput5 txAsset cmOut0 o0) ∧
      Nonempty (ValidOutput5 txAsset cmOut1 o1) ∧
      Nonempty (ValidOutput5 txAsset cmOut2 o2) ∧
      eff0.toNat + eff1.toNat = o0.toNat + o1.toNat + o2.toNat + pubOut.toNat ∧
      (pubOut ≠ 0#64 → pubAsset = txAsset) ∧
      nf0 ≠ nf1 ∧
      (pubAsset = txAsset ∨ pubAsset = List.replicate 4 0#64) ∧
      (pubOut = 0#64 → pubAsset = List.replicate 4 0#64) := by
  have hRootLen : (pool5Root d leaves).length = 4 :=
    treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) d 0
  obtain ⟨txAsset, eff0, eff1, o0, o1, o2, htx, ⟨v0, hcm0, hidx0⟩, ⟨v1, hcm1, hidx1⟩,
      vo0, vo1, vo2, hbal, hpub, hneq, hpubz⟩ :=
    pool5SpendCircuit_sat_implies_valid d hd (pool5Root d leaves) poolScope nf0 nf1
      cmOut0 cmOut1 cmOut2 pubAsset binding pubOut hRootLen hScope hNf0 hNf1
      hCm0 hCm1 hCm2 hPubA hBind w h
  exact ⟨txAsset, eff0, eff1, o0, o1, o2, v0, v1, htx, hcm0, hidx0, hcm1, hidx1,
    validInput5_extract_slot d leaves hleaves v0, validInput5_extract_slot d leaves hleaves v1,
    vo0, vo1, vo2, hbal, hpub, hneq, hpubz⟩

/-- **One commitment, one note.** Two distinct `DRGPOOL5` note tuples with equal `135 B`
commitments are a one-block `TurboSHAKE256` collision between those two commitment calls. -/
theorem pool5_distinct_note_openings_collision
    (a1 o1 t1 s1 a2 o2 t2 s2 : List (BitVec 64)) (v1 v2 : BitVec 64)
    (ha1 : a1.length = 4) (ho1 : o1.length = 4) (ht1 : t1.length = 4) (hs1 : s1.length = 3)
    (ha2 : a2.length = 4) (ho2 : o2.length = 4) (ht2 : t2.length = 4) (hs2 : s2.length = 3)
    (hcm : note5Commit a1 v1 o1 t1 s1 = note5Commit a2 v2 o2 t2 s2)
    (hne : (a1, v1, o1, t1, s1) ≠ (a2, v2, o2, t2, s2)) :
    TraceCollision
      [(note5Tag, note5Words a1 v1 o1 t1 s1), (note5Tag, note5Words a2 v2 o2 t2 s2)] := by
  have hmsg : note5Words a1 v1 o1 t1 s1 ≠ note5Words a2 v2 o2 t2 s2 := by
    intro heq
    unfold note5Words at heq
    obtain ⟨r1, es⟩ := List.append_inj heq (by simp [ha1, ho1, ht1, ha2, ho2, ht2])
    obtain ⟨r2, et⟩ := List.append_inj r1 (by simp [ha1, ho1, ha2, ho2])
    obtain ⟨r3, eo⟩ := List.append_inj r2 (by simp [ha1, ha2])
    obtain ⟨ea, evl⟩ := List.append_inj r3 (ha1.trans ha2.symm)
    have ev : v1 = v2 := (List.cons.inj evl).1
    exact hne (by rw [ea, ev, eo, et, es])
  have b1 := pool5Note_msg_bytes a1 o1 t1 s1 v1 ha1 ho1 ht1 hs1
  have b2 := pool5Note_msg_bytes a2 o2 t2 s2 v2 ha2 ho2 ht2 hs2
  exact TraceCollision.pair (by omega) (by omega) hmsg hcm

/-- **Cross-deployment nullifier separation:** spending the same note under two distinct
`pool_scope`s (e.g., distinct `cluster_genesis` or `program_id`) produces equal nullifiers only
via a one-block `TurboSHAKE256` collision between those two nullifier calls. -/
theorem pool5_scope_separation_collision
    (sk cm sc1 sc2 : List (BitVec 64)) (idx : BitVec 64)
    (hsk : sk.length = 4) (hcm : cm.length = 4) (hs1 : sc1.length = 4) (hs2 : sc2.length = 4)
    (hneq : sc1 ≠ sc2)
    (hnf : note5Nullifier sk cm idx sc1 = note5Nullifier sk cm idx sc2) :
    TraceCollision
      [(nf5Tag, sk ++ cm ++ [idx] ++ sc1), (nf5Tag, sk ++ cm ++ [idx] ++ sc2)] := by
  have hmsg : sk ++ cm ++ [idx] ++ sc1 ≠ sk ++ cm ++ [idx] ++ sc2 := by
    intro heq
    obtain ⟨_, esc⟩ := List.append_inj heq (by simp [hsk, hcm])
    exact hneq esc
  have b1 := pool5Nullifier_msg_bytes sk cm sc1 idx hsk hcm hs1
  have b2 := pool5Nullifier_msg_bytes sk cm sc2 idx hsk hcm hs2
  exact TraceCollision.pair (by omega) (by omega) hmsg hnf

/-- **A dummy's nullifier is no slot's.** A dummy input's leaf index has bit `63` set
(`ValidInput5.hdummyIdx`); a note in a tree sits at an index below `2 ^ 63`. Their nullifiers
are equal only as a one-block `TurboSHAKE256` collision between the two nullifier calls, whatever
keys, commitments and scopes they hash. -/
theorem pool5_dummy_nullifier_collision
    (sk cm scope sk' cm' scope' : List (BitVec 64)) (idx idx' : BitVec 64)
    (hsk : sk.length = 4) (hcm : cm.length = 4) (hsc : scope.length = 4)
    (hsk' : sk'.length = 4) (hcm' : cm'.length = 4) (hsc' : scope'.length = 4)
    (hdummy : 2 ^ 63 ≤ idx.toNat) (hslot : idx'.toNat < 2 ^ 63)
    (hnf : note5Nullifier sk cm idx scope = note5Nullifier sk' cm' idx' scope') :
    TraceCollision
      [(nf5Tag, sk ++ cm ++ [idx] ++ scope), (nf5Tag, sk' ++ cm' ++ [idx'] ++ scope')] := by
  have hmsg : sk ++ cm ++ [idx] ++ scope ≠ sk' ++ cm' ++ [idx'] ++ scope' := by
    intro heq
    obtain ⟨hpre, -⟩ := List.append_inj heq (by simp [hsk, hcm, hsk', hcm'])
    obtain ⟨-, hi⟩ := List.append_inj hpre (by simp [hsk, hcm, hsk', hcm'])
    have : idx = idx' := (List.cons.inj hi).1
    rw [this] at hdummy
    omega
  have b1 := pool5Nullifier_msg_bytes sk cm scope idx hsk hcm hsc
  have b2 := pool5Nullifier_msg_bytes sk' cm' scope' idx' hsk' hcm' hsc'
  exact TraceCollision.pair (by omega) (by omega) hmsg hnf

/-! ## Negative Falsifiability Teeth (1-Note-1-Nullifier: Typed Notes Refused by Standard Spend) -/

/-- **Pool-Level Typed-Note Rejection (`tooth_spend_typed_note_pool_collision`):**
If a `DRGPOOL5` leaf at `vin.leafIdx` commits to a typed note (`appTag ≠ [0, 0, 0, 0]`, such as
a `ShieldedCoReceipt` order or partial-fill remainder note), spending that leaf as a non-dummy
input of `pool5SpendCircuit` is a one-block `TurboSHAKE256` collision between the input's
commitment call and the stored note's commitment call. -/
theorem tooth_spend_typed_note_pool_collision {d : Nat} {leaves : Pool}
    {poolScope nf txAsset : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidInput5 d (pool5Root d leaves) poolScope nf txAsset effAmt)
    (hreal : vin.isDummy = false)
    (hslot : leaves vin.leafIdx.toNat =
      some (note5Commit vin.asset vin.amt
        (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt))
    (a own tag salt : List (BitVec 64)) (amt : BitVec 64)
    (ha : a.length = 4) (ho : own.length = 4) (ht : tag.length = 4) (hs : salt.length = 3)
    (hLeaf : leaves vin.leafIdx.toNat = some (note5Commit a amt own tag salt))
    (htyped : tag ≠ List.replicate 4 0#64) :
    TraceCollision
      [(note5Tag, note5Words vin.asset vin.amt
          (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt),
       (note5Tag, note5Words a amt own tag salt)] := by
  have hcm : note5Commit vin.asset vin.amt
      (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt =
      note5Commit a amt own tag salt :=
    Option.some.inj (hslot.symm.trans hLeaf)
  have hzero : vin.appTag = List.replicate 4 0#64 := vin.hrealStandard hreal
  exact pool5_distinct_note_openings_collision
    vin.asset (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt
    a own tag salt vin.amt amt
    vin.hasset rfl vin.happ vin.hsalt ha ho ht hs hcm
    (fun heq => htyped ((congrArg (fun x => x.2.2.2.1) heq).symm.trans hzero))

/-- **Negative Duplicate-Nullifier Tooth (`tooth_spend_duplicate_nullifier_unsat`, C1):**
No trace with `nf0 = nf1` can satisfy `pool5SpendCircuit d`, preventing spending one real note
twice in a single proof. -/
theorem tooth_spend_duplicate_nullifier_unsat (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf cmOut0 cmOut1 cmOut2 pubAsset binding : List (BitVec 64))
    (pubOut : BitVec 64)
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hCm2 : cmOut2.length = 4)
    (hPubA : pubAsset.length = 4) (hBind : binding.length = 4)
    (w : Nat → BitVec 64) :
    ¬ (pool5SpendCircuit d).Sat
      (poolRoot ++ poolScope ++ nf ++ nf ++ cmOut0 ++ cmOut1 ++ cmOut2 ++
        pubAsset ++ [pubOut] ++ binding) w := by
  intro hsat
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hneq, _⟩ :=
    pool5SpendCircuit_sat_implies_valid d hd poolRoot poolScope nf nf
      cmOut0 cmOut1 cmOut2 pubAsset binding pubOut
      hRoot hScope hNf hNf hCm0 hCm1 hCm2 hPubA hBind w hsat
  exact hneq rfl

#assert_std_axioms not_pathsCollide_of_ge not_pathsCollide_zero SlotResolved.occupied
  SlabAt.wordsAt_length SlabAt.wordsAt_congr SlabAt.allocRangeWords_vals SlabAt.SlabSound.at
  SlabAt.SlabSoundAt.bind SlabAt.SlabM.run_soundAt SlabAt.allocPrivWord_run SlabAt.allocPrivVec_run
  SlabAt.Adv.of_run SlabAt.Adv.pure SlabAt.Adv.bind SlabAt.Adv.congr SlabAt.Adv.run_bind
  SlabAt.allocPrivWord_adv SlabAt.allocPrivVec_adv SlabAt.emitRow_adv SlabAt.emitRows_adv
  SlabAt.turboShake1BlockW_adv SlabAt.foldRangeM_adv SlabAt.run_bind_fst SlabAt.foldRangeM_soundAt
  w4_length leafIdx_shift_cases assertLeafIdxW_pubIoRev zero_mask_of_carry_eq sar63_cases
  nonzero_mask_of_carry neqNfRows_sound strict_onehot_cases bit_mask_zero_iff pathIdx_shift
  pathIdx_cons_zero four_pow_eq_two_pow digit4_of_two_bits mod_next_four_pow sel5Row_sel
  childWords5_map level5_step cur_path5 decode_input5_traced decode_input5
  pool5SpendCircuit_sat_implies_traced validInput5_extract_slot

end PanZk.Pool.Pool5Spend

#assert_std_axioms
  PanZk.Pool.Pool5Spend.pool5Note_msg_bytes
  PanZk.Pool.Pool5Spend.pool5Nullifier_msg_bytes
  PanZk.Pool.Pool5Spend.ownerRoot5_msg_bytes
  PanZk.Pool.Pool5Spend.pool5SpendCircuit_sat_implies_valid
  PanZk.Pool.Pool5Spend.slotResolved_of_member
  PanZk.Pool.Pool5Spend.pool5SpendCircuit_sound
  PanZk.Pool.Pool5Spend.pool5_distinct_note_openings_collision
  PanZk.Pool.Pool5Spend.pool5_scope_separation_collision
  PanZk.Pool.Pool5Spend.pool5_dummy_nullifier_collision
  PanZk.Pool.Pool5Spend.leafIdxRow_sat
  PanZk.Pool.Pool5Spend.assertLeafIdxW_sound
  PanZk.Pool.Pool5Spend.tooth_spend_typed_note_pool_collision
  PanZk.Pool.Pool5Spend.tooth_spend_duplicate_nullifier_unsat
