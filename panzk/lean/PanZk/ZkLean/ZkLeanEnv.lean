import PanZk.ZkLean.KernelLow
import PanZk.ZkLean.NatOpSound
import PanZk.ZkLean.ZkLeanExprTable
import PanZk.ZkLean.ZkLeanRegionsMerkle

/-!
# `PanZk.ZkLean.ZkLeanEnv`: the environment a certificate is checked against

`EnvRoot` is a Merkle root over leaves of a few kinds. `EnvEntry` is what a leaf stands for: the
type of a constant, the value of a definition, a recursor rule, the `Nat` constants (and that
addition and multiplication compute on literals), a closed library subterm. `EnvEntry.Ok env` says that the entry is true of the environment `env`; whoever
publishes the root vouches for that, and the theorem about the book assumes it of the entries of
the tree it is stated for.

An entry carries the hash its leaf commits, and asks of it that it be *a* hash of the expression
(`HashOf`), not the canonical `exprHash H env`: the exporter leaves the constructor bit clear in the
types and values it commits, so the canonical hash of a type that mentions a constructor is not the
one in the tree.

A declaration's body is committed in one of two ways (`EnvBody`): instantiated at a closed list of
universe levels, whose hash is paired with the body's, or uninstantiated with only its arity. The
instantiated case with nonempty levels uses a second compression with a fixed domain word.
The two blocks are both in the query set. Its outer block can never be an expression node.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.NatOpSound
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## Empty Merkle slots -/

/-- A block of `Q` hashes to zero, the leaf of an empty Merkle slot. -/
def ZeroPreimageAmong (H : Sponge64) (Q : Block64 → Prop) : Prop := ∃ x, Q x ∧ H x = zeroHash256

/-! ## Instantiation at no levels, and level lists -/

theorem instParams_nil : ∀ l : Level, Level.instParams [] [] l = l
  | .zero => rfl
  | .succ l => by simp only [Level.instParams, instParams_nil l]
  | .max a b => by simp only [Level.instParams, instParams_nil a, instParams_nil b]
  | .imax a b => by simp only [Level.instParams, instParams_nil a, instParams_nil b]
  | .param _ => rfl

theorem instLevels_nil : ∀ e : Expr, e.instLevels [] [] = e
  | .bvar _ | .fvar _ | .lit _ => rfl
  | .sort u => by simp only [Expr.instLevels, instParams_nil]
  | .const c us => by
    simp only [Expr.instLevels]
    congr 1
    induction us with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons, instParams_nil, ih]
  | .app f a => by simp only [Expr.instLevels, instLevels_nil f, instLevels_nil a]
  | .lam f a => by simp only [Expr.instLevels, instLevels_nil f, instLevels_nil a]
  | .forallE f a => by simp only [Expr.instLevels, instLevels_nil f, instLevels_nil a]
  | .letE t v b => by simp only [Expr.instLevels, instLevels_nil t, instLevels_nil v, instLevels_nil b]
  | .proj _ _ e => by simp only [Expr.instLevels, instLevels_nil e]

theorem levels_equiv_refl : ∀ us : List Level, Level.equivList us us = true
  | [] => rfl
  | u :: us => by simp only [Level.equivList, Level.equiv_refl, levels_equiv_refl us, Bool.and_self]

theorem equivList_symm : ∀ {us vs : List Level}, Level.equivList us vs = true → Level.equivList vs us = true
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Level.equivList] at h
  | u :: us, v :: vs, h => by
    simp only [Level.equivList, Bool.and_eq_true] at h ⊢
    exact ⟨Level.equiv_symm h.1, equivList_symm h.2⟩

theorem equivList_length : ∀ {us vs : List Level}, Level.equivList us vs = true → us.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Level.equivList] at h
  | u :: us, v :: vs, h => by
    simp only [Level.equivList, Bool.and_eq_true] at h
    simp only [List.length_cons, equivList_length h.2]

/-! ## `R_16`: two lists related cell by cell are equivalent -/

/-- A list cell of the level table: its head is a level and both children are earlier. -/
theorem lvlTable_cons {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {b : BitVec 64} (hL : LvlTableOk H Q mem b)
    {i : Nat} (hi : i < nLvl mem b) (ht : lvlTag' mem b i = 6) :
    lvlC1 mem b i < i ∧ lvlC2 mem b i < i ∧ lvlC1 mem b i < nLvl mem b ∧ lvlTag' mem b (lvlC1 mem b i) < 5 := by
  have no : ∀ t : BitVec 64, (readHash4 mem (lvlPtr mem b (BitVec.ofNat 64 i))).1 &&& 0xFF#64 = t → t.toNat = 6 :=
    fun _ h => (congrArg BitVec.toNat h).symm.trans ht
  cases hL i hi with
  | zero tag => exact absurd (no _ tag) (by decide)
  | succ _ tag => exact absurd (no _ tag) (by decide)
  | bin im _ _ tag => exact absurd (no _ tag) (by cases im <;> decide)
  | param tag => exact absurd (no _ tag) (by decide)
  | nil tag => exact absurd (no _ tag) (by decide)
  | cons p q tag lt₁ lt₂ op₁ op₂ lvl₁ =>
    refine ⟨lt₁, lt₂, op₁.1, ?_⟩
    simp only [lvlTag', lvlC1, bv64_ofNat_toNat, ← op₁.2]
    exact lvl₁

/-- Two closed levels with the same stored value are equivalent. -/
theorem equiv_of_recVal {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {p q : BitVec 64} {u v : Level}
    (hu : LvlDenotes H Q mem p u) (hv : LvlDenotes H Q mem q v) (h1 : recHp mem p = 0#64) (h2 : recHp mem q = 0#64)
    (h : recVal mem p = recVal mem q) : Level.equiv u v = true := by
  rw [Level.equiv_iff]
  intro σ
  rw [(hu.closed h1).2 σ, (hv.closed h2).2 σ, h]

/-- What an accepted comparison says of two lists: they are equivalent, and where the right one has no
parameter neither has the left one. -/
def ListsRelated (us vs : List Level) : Prop :=
  Level.equivList us vs = true ∧ ((∀ v ∈ vs, Level.params v = []) → ∀ u ∈ us, Level.params u = [])

theorem listsRelated_refl (us : List Level) : ListsRelated us us := ⟨levels_equiv_refl us, id⟩

theorem lvlListEq_step {H : Sponge64} {Q : Block64 → Prop} {CallOk : SRec → Prop} {mem : Heap} {a0 b : BitVec 64}
    (hL : LvlTableOk H Q mem b) (hOpen : ∀ a p, Called CallOk 12#64 a b p → OpenEntrySpec mem a b p)
    (hcall : ∀ a r, (lo32 a).toNat < (lo32 a0).toNat → Called CallOk 16#64 a b r →
      ListsRelated (lvlsAt mem b (lo32 a).toNat) (lvlsAt mem b (hi32 a).toNat))
    (h : LvlListEqSpec mem CallOk a0 b) :
    ListsRelated (lvlsAt mem b (lo32 a0).toNat) (lvlsAt mem b (hi32 a0).toNat) := by
  rcases h with h | ⟨pL, pR, oL, oR, htag, h⟩
  · rw [h]; exact listsRelated_refl _
  · obtain ⟨iL, rfl⟩ := openLvl (hOpen _ _ oL) (lo32_bound _)
    obtain ⟨iR, rfl⟩ := openLvl (hOpen _ _ oR) (hi32_bound _)
    have tL : ∀ t : BitVec 64, (mem (lvlPtr mem b (lo32 a0))).1 &&& 0xFF#64 = t →
        lvlTag' mem b (lo32 a0).toNat = t.toNat ∧ lvlTag' mem b (hi32 a0).toNat = t.toNat := by
      intro t ht
      simp only [lvlTag', bv64_ofNat_toNat]
      exact ⟨congrArg BitVec.toNat ht, congrArg BitVec.toNat (htag.symm.trans ht)⟩
    rcases h with h5 | ⟨h6, hhd, htl⟩
    · obtain ⟨t1, t2⟩ := tL _ h5
      rw [lvlsAt_nil t1, lvlsAt_nil t2]; exact listsRelated_refl _
    · obtain ⟨t1, t2⟩ := tL _ h6
      obtain ⟨a1, a2, a3, a4⟩ := lvlTable_cons hL iL t1
      obtain ⟨b1, b2, b3, b4⟩ := lvlTable_cons hL iR t2
      rw [lvlsAt_cons t1 a2, lvlsAt_cons t2 b2]
      have dL := (lvlTable_sound hL _ a3).1 a4
      have dR := (lvlTable_sound hL _ b3).1 b4
      simp only [lvlC1, lvlC2, bv64_ofNat_toNat] at dL dR ⊢
      have hhead : Level.equiv (lvlAt mem b (lo32 (mem (lvlPtr mem b (lo32 a0) ^^^ 1#64)).1).toNat)
            (lvlAt mem b (lo32 (mem (lvlPtr mem b (hi32 a0) ^^^ 1#64)).1).toNat) = true ∧
          (Level.params (lvlAt mem b (lo32 (mem (lvlPtr mem b (hi32 a0) ^^^ 1#64)).1).toNat) = [] →
            Level.params (lvlAt mem b (lo32 (mem (lvlPtr mem b (lo32 a0) ^^^ 1#64)).1).toNat) = []) := by
        rcases hhd with he | ⟨qL, qR, oqL, oqR, z1, z2, hv⟩
        · rw [he]; exact ⟨Level.equiv_refl _, id⟩
        · obtain ⟨_, rfl⟩ := openLvl (hOpen _ _ oqL) (lo32_bound _)
          obtain ⟨_, rfl⟩ := openLvl (hOpen _ _ oqR) (lo32_bound _)
          exact ⟨equiv_of_recVal dL dR z1 z2 hv, fun _ => (dL.closed z1).1⟩
      have htail : ListsRelated (lvlsAt mem b (hi32 (mem (lvlPtr mem b (lo32 a0) ^^^ 1#64)).1).toNat)
          (lvlsAt mem b (hi32 (mem (lvlPtr mem b (hi32 a0) ^^^ 1#64)).1).toNat) := by
        rcases htl with he | ⟨r, hr⟩
        · rw [he]; exact listsRelated_refl _
        · have u1 : lo32 (packW (hi32 (mem (lvlPtr mem b (lo32 a0) ^^^ 1#64)).1) (hi32 (mem (lvlPtr mem b (hi32 a0) ^^^ 1#64)).1)) =
              hi32 (mem (lvlPtr mem b (lo32 a0) ^^^ 1#64)).1 :=
            (pack32_unpack _ _).1.trans (lo32_of_lt (hi32_bound _))
          have u2 : hi32 (packW (hi32 (mem (lvlPtr mem b (lo32 a0) ^^^ 1#64)).1) (hi32 (mem (lvlPtr mem b (hi32 a0) ^^^ 1#64)).1)) =
              hi32 (mem (lvlPtr mem b (hi32 a0) ^^^ 1#64)).1 :=
            (pack32_unpack _ _).2.trans (lo32_of_lt (hi32_bound _))
          have := hcall _ _ (by rw [u1]; have := a2; simp only [lvlC2, bv64_ofNat_toNat] at this; exact this) hr
          rwa [u1, u2] at this
      constructor
      · change (Level.equiv _ _ && Level.equivList _ _) = true
        rw [Bool.and_eq_true]; exact ⟨hhead.1, htail.1⟩
      · intro hv w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hhead.2 (hv _ List.mem_cons_self)
        · exact htail.2 (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) w hw

/-! ## Entries -/

/-- How a declaration's body is committed, with the hash `h` of the committed expression. -/
inductive EnvBody where
  /-- Instantiated at closed levels. -/
  | inst (us : List Level) (h : Hash256)
  /-- Uninstantiated, with its number of universe parameters. -/
  | raw (n : Nat) (h : Hash256)

def EnvBody.arity : EnvBody → Nat
  | .inst us _ => us.length
  | .raw n _ => n

/-- The hash a leaf carries for the body. -/
def EnvBody.commit (H : Sponge64) : EnvBody → Hash256
  | .inst [] h => h
  | .inst (u :: us) h => instBodyHash H (lvlListHash H (u :: us)) h
  | .raw _ h => h

/-- The body commits the expression `e` over universe parameters `lps`, with all its hashed blocks
in `P`. -/
def EnvBody.Ok (H : Sponge64) (P : Block64 → Prop) (lps : List Nat) (e : Expr) (bd : EnvBody) : Prop :=
  bd.arity = lps.length ∧ bd.arity < 256 ∧
  match bd with
  | .inst us h => LvlsHashed H P us (lvlListHash H us) ∧ HashOf H P (e.instLevels lps us) h ∧
      (us ≠ [] → InstQueries H P (lvlListHash H us) h)
  | .raw _ h => HashOf H P e h

/-- The word `numUs | declKind << 8` of a leaf. -/
abbrev declMeta (n : Nat) (kind : BitVec 64) : BitVec 64 := BitVec.ofNat 64 n ||| (kind &&& 0xFF#64) <<< 8

/-- What a leaf of the environment tree stands for. -/
inductive EnvEntry where
  | typing (c : Nat) (kind : BitVec 64) (ci : ConstInfo) (bd : EnvBody)
  | delta (c : Nat) (kind : BitVec 64) (lps : List Nat) (v : Expr) (bd : EnvBody)
  /-- The rule of recursor `r` for constructor `k`; `w` packs the four arities. -/
  | schema (r k : Nat) (w : BitVec 64) (lps : List Nat) (ri : RecInfo) (rule : RecRule) (bd : EnvBody)
  | nat (n z s a m : Nat)
  /-- A closed subterm and its hash. -/
  | sub (e : Expr) (h : Hash256)
  | pad

/-- The block of a recursor rule's schema hash. -/
def schemaBlock (w : BitVec 64) (k n : Nat) (h : Hash256) : Block64 :=
  (w, (w >>> 32) &&& 0xFFFF#64, BitVec.ofNat 64 k, BitVec.ofNat 64 n, h.1, h.2.1, h.2.2.1, h.2.2.2)

/-- The block a leaf hashes (`none` for an empty slot, whose leaf is zero). -/
def EnvEntry.block (H : Sponge64) : EnvEntry → Option Block64
  | .typing c kind _ bd =>
      let h := bd.commit H
      some (domEnvLeaf, 0#64, BitVec.ofNat 64 c, declMeta bd.arity kind, h.1, h.2.1, h.2.2.1, h.2.2.2)
  | .delta c kind _ _ bd =>
      let h := bd.commit H
      some (domEnvLeaf, 1#64, BitVec.ofNat 64 c, declMeta bd.arity kind, h.1, h.2.1, h.2.2.1, h.2.2.2)
  | .schema r k w _ _ _ bd =>
      let h := H (schemaBlock w k bd.arity (bd.commit H))
      some (domEnvLeaf, 2#64, BitVec.ofNat 64 r, BitVec.ofNat 64 k, h.1, h.2.1, h.2.2.1, h.2.2.2)
  | .nat n z s a m =>
      some (domEnvLeaf, 3#64, BitVec.ofNat 64 n, BitVec.ofNat 64 z, BitVec.ofNat 64 s, BitVec.ofNat 64 a,
        BitVec.ofNat 64 m, 0#64)
  | .sub _ h => some (domEnvLeaf, 4#64, 0#64, 10#64, h.1, h.2.1, h.2.2.1, h.2.2.2)
  | .pad => none

def EnvEntry.hash (H : Sponge64) (en : EnvEntry) : Hash256 :=
  match en.block H with
  | some x => H x
  | none => zeroHash256

/-- The constant `op` computes `f` on literals at type `Nat`: an application of it to two literals
that has type `Nat` in a well-formed context is equal, at `Nat`, to the literal of the result. The
calculus has no rule for literal arithmetic, so the book's `Nat.add` and `Nat.mul` rows rest on
this property of the two definitions in `env`. -/
abbrev NatOpOk (env : Env) (op : Nat) (f : Nat → Nat → Nat) : Prop :=
  PanZk.ZkLean.NatOpSound.NatOpOk env op f

/-- What the entry says is true of `env`, and `P` holds of the blocks hashed under its leaf. -/
def EnvEntry.Holds (H : Sponge64) (P : Block64 → Prop) (env : Env) : EnvEntry → Prop
  | .typing c kind ci bd => c < 2 ^ 64 ∧ env.find? c = some ci ∧ bd.Ok H P ci.lparams ci.type ∧
      (kind &&& 0xFF#64 = 3#64 → isCtorConst env c = true)
  | .delta c _ lps v bd => c < 2 ^ 64 ∧ env.defnVal? c = some (lps, v) ∧ bd.Ok H P lps v
  | .schema r k w lps ri rule bd => r < 2 ^ 64 ∧ k < 2 ^ 64 ∧ env.recInfo? r = some (lps, ri) ∧
      List.find? (fun rr => rr.ctor == k) ri.rules = some rule ∧ bd.Ok H P lps rule.rhs ∧
      (w &&& 0xFFFF#64).toNat = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
      ((w >>> 16) &&& 0xFFFF#64).toNat = ri.nparams + rule.nfields ∧
      ((w >>> 32) &&& 0xFFFF#64).toNat = ri.nparams + ri.nmotives + ri.nminors ∧
      (w >>> 48).toNat = ri.nparams ∧ P (schemaBlock w k bd.arity (bd.commit H))
  | .nat n z s a m => n < 2 ^ 64 ∧ z < 2 ^ 64 ∧ s < 2 ^ 64 ∧ a < 2 ^ 64 ∧ m < 2 ^ 64 ∧ env.natIds = some (n, z, s) ∧
      NatOpOk env a (· + ·) ∧ NatOpOk env m (· * ·)
  | .sub e h => HashOf H P e h ∧ e.bvarRange = 0 ∧ e.hasFVar = false ∧ ∀ l ∈ e.levels, Level.params l = []
  | .pad => True

/-- The entry holds and its leaf block is in `P` too. -/
def EnvEntry.Ok (H : Sponge64) (P : Block64 → Prop) (env : Env) (en : EnvEntry) : Prop :=
  en.Holds H P env ∧ ∀ x, en.block H = some x → P x

theorem LvlsHashed.mono {H : Sponge64} {P P' : Block64 → Prop} (hs : ∀ x, P x → P' x) {us : List Level} {h : Hash256}
    (hu : LvlsHashed H P us h) : LvlsHashed H P' us h := ⟨hu.1, fun x hx => hs x (hu.2.1 x hx), hu.2.2⟩

theorem EnvBody.Ok.mono {H : Sponge64} {P P' : Block64 → Prop} (hs : ∀ x, P x → P' x) {lps : List Nat} {e : Expr}
    {bd : EnvBody} (h : bd.Ok H P lps e) : bd.Ok H P' lps e := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases bd with
  | inst us h => exact ⟨h3.1.mono hs, h3.2.1.mono hs, fun hne => ⟨hs _ (h3.2.2 hne).1, hs _ (h3.2.2 hne).2⟩⟩
  | raw n h => exact HashOf.mono hs h3

theorem EnvEntry.Ok.mono {H : Sponge64} {P P' : Block64 → Prop} (hs : ∀ x, P x → P' x) {env : Env} {en : EnvEntry}
    (h : en.Ok H P env) : en.Ok H P' env := by
  refine ⟨?_, fun x hx => hs x (h.2 x hx)⟩
  have h := h.1
  cases en with
  | typing => exact ⟨h.1, h.2.1, h.2.2.1.mono hs, h.2.2.2⟩
  | delta => exact ⟨h.1, h.2.1, h.2.2.mono hs⟩
  | schema =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
    exact ⟨a1, a2, a3, a4, a5.mono hs, a6, a7, a8, a9, hs _ a10⟩
  | nat => exact h
  | sub => exact ⟨h.1.mono hs, h.2⟩
  | pad => trivial

/-! ## A citation -/

/-- What the region checked of the body it cites, over the decoded tables: `us` is the authenticated
universe list and `eb` the cited expression. -/
inductive CitedBody (H : Sponge64) (Q : Block64 → Prop) (us : List Level) (eb : Expr) (rh : Hash256) : Prop where
  | mono (nil : us = []) (hash : HashOf H Q eb rh)
  | closed (ne : us ≠ []) (hl hb : Hash256) (lvls : LvlsHashed H Q us hl) (hash : HashOf H Q eb hb)
      (pair : InstQueries H Q hl hb) (eq : rh = instBodyHash H hl hb)
  | poly (src : Expr) (hash : HashOf H Q src rh) (inst : ∀ ps vs, src.instLevels ps vs = eb)

/-- The two outer blocks are disjoint for every input, including a digest
whose first two words look exactly like an expression header. -/
theorem instBody_separate (p : Hash256) (w a b c d e f : BitVec 64) :
    (domExprNode, w, a, b, c, d, e, f) ≠ instBodyBlock p :=
  fun h => (by decide : domExprNode ≠ InductiveKernelCheck.domInstBodyBv) (congrArg Prod.fst h)

theorem node_ne_pair {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {e : Expr}
    {h l b : Hash256} (he : HashOf H Q e h) (hp : InstQueries H Q l b) :
    h ≠ instBodyHash H l b := by
  obtain ⟨w, w2, w3, w4, w5, w6, w7, _, hq, hh⟩ := he.node
  exact fun eq => instBody_separate _ _ _ _ _ _ _ _ (hH _ _ hq hp.2 (hh.symm.trans eq))

theorem instBody_inj {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {l b l' b' : Hash256} (hp : InstQueries H Q l b) (hp' : InstQueries H Q l' b')
    (he : instBodyHash H l b = instBodyHash H l' b') : l = l' ∧ b = b' := by
  have e := hH _ _ hp.2 hp'.2 he
  exact hH.hashPair_inj hp.1 hp'.1 (congrArg (fun x : Block64 => x.2.2.2.2) e)

/-- **A cited body is the committed declaration's, at the authenticated levels.** -/
theorem citedBody_sound {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {lps : List Nat}
    {e eb : Expr} {bd : EnvBody} {us : List Level} {rh : Hash256} (hbd : bd.Ok H Q lps e)
    (hc : CitedBody H Q us eb rh) (hn : us.length = bd.arity) (hrh : rh = bd.commit H) :
    us.length = lps.length ∧ eb = e.instLevels lps us := by
  obtain ⟨har, _, hb⟩ := hbd
  have hlen : us.length = lps.length := hn.trans har
  cases bd with
  | inst vs h =>
    obtain ⟨hvs, hhash, hpair⟩ := hb
    cases vs with
    | nil =>
      have hnil : us = [] := List.eq_nil_of_length_eq_zero hn
      subst hnil
      have hlps : lps = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hlps
      change rh = h at hrh
      subst hrh
      cases hc with
      | mono _ hash => exact ⟨rfl, hash.inj hH hhash⟩
      | closed ne => exact absurd rfl ne
      | poly src hash inst =>
        have := hash.inj hH hhash
        rw [instLevels_nil] at this
        subst this
        exact ⟨rfl, (inst [] []).symm⟩
    | cons v vs =>
      have hQp := hpair (by simp)
      change rh = instBodyHash H (lvlListHash H (v :: vs)) h at hrh
      cases hc with
      | mono nil _ => rw [nil] at hn; exact absurd hn (by simp [EnvBody.arity])
      | closed ne hl hb' lvls hash pair eq =>
        obtain ⟨e1, e2⟩ := instBody_inj hH pair hQp (eq.symm.trans hrh)
        have hus : us = v :: vs := lvlListHash_inj_on hH lvls.2.1 hvs.2.1 lvls.2.2 hvs.2.2 (lvls.1.symm.trans e1)
        subst hus
        rw [e2] at hash
        exact ⟨hlen, hash.inj hH hhash⟩
      | poly src hash inst => exact (node_ne_pair hH hash hQp hrh).elim
  | raw n h =>
    change rh = h at hrh
    subst hrh
    cases hc with
    | mono nil hash =>
      subst nil
      have hlps : lps = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hlps
      exact ⟨rfl, (hash.inj hH hb).trans (instLevels_nil e).symm⟩
    | closed ne hl hb' lvls hash pair eq =>
      exact (node_ne_pair hH hb pair eq).elim
    | poly src hash inst =>
      have := hash.inj hH hb
      subst this
      exact ⟨hlen, (inst lps us).symm⟩

/-! ## From an opened leaf to an entry -/

/-- The tree's leaves are the entries' hashes, and zero past them. -/
def EnvTreeCommits (H : Sponge64) {d : Nat} (tree : MerkleTree H d) (entries : List EnvEntry) : Prop :=
  ∀ i < 2 ^ d, tree.getLeaf i = ((entries[i]?).map (EnvEntry.hash H)).getD zeroHash256

/-- The tree of depth `d` over the entries' hashes, zero past them. -/
def buildEnvTree (H : Sponge64) (d : Nat) (entries : List EnvEntry) : MerkleTree H d :=
  merkleOfLeaves H d fun i => ((entries[i]?).map (EnvEntry.hash H)).getD zeroHash256

theorem buildEnvTree_commits (H : Sponge64) (d : Nat) (entries : List EnvEntry) :
    EnvTreeCommits H (buildEnvTree H d entries) entries :=
  fun i hi => getLeaf_merkleOfLeaves H d _ i hi

/-! ## Entries that carry canonical hashes

A publisher hashes each committed expression over some environment `env₀`, which decides only the constructor bits of the
summary words (the exporter leaves them clear, as an `env₀` without constructors does). `EnvEntry.canon` puts those
hashes in an entry, `EnvEntry.blocks` lists the blocks hashed for it, and `EnvEntry.Says` is the entry's claim about
`env` with no hash in it. -/

/-- The body with the canonical hash of the expression it commits. -/
def EnvBody.canon (H : Sponge64) (env₀ : Env) (lps : List Nat) (e : Expr) : EnvBody → EnvBody
  | .inst us _ => .inst us (exprHash H env₀ (e.instLevels lps us))
  | .raw n _ => .raw n (exprHash H env₀ e)

/-- The blocks hashed in committing the body. -/
def EnvBody.blocks (H : Sponge64) (env₀ : Env) (lps : List Nat) (e : Expr) : EnvBody → List Block64
  | .inst us _ =>
      let l := lvlListHash H us
      let b := exprHash H env₀ (e.instLevels lps us)
      (if us.isEmpty then [] else [hashPairBlock l b, instBodyBlock (hashPair H l b)]) ++
        (lvlListHashBlocks H us ++ exprHashBlocks H env₀ (e.instLevels lps us))
  | .raw _ _ => exprHashBlocks H env₀ e

/-- Both compressions occur in the receiver's log for every nonempty
instantiation, regardless of the placeholder in the published entry. -/
theorem EnvBody.inst_queries (H : Sponge64) (env₀ : Env) (lps : List Nat) (e : Expr)
    (u : Level) (us : List Level) (h : Hash256) :
    InstQueries H (· ∈ (EnvBody.inst (u :: us) h).blocks H env₀ lps e)
      (lvlListHash H (u :: us)) (exprHash H env₀ (e.instLevels lps (u :: us))) :=
  ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- The body has the declaration's arity, and the numbers in what it commits fit in words. -/
def EnvBody.Fits (lps : List Nat) (e : Expr) (bd : EnvBody) : Prop :=
  bd.arity = lps.length ∧ bd.arity < 256 ∧
  match bd with
  | .inst us _ => (∀ u ∈ us, levelBounded64 u) ∧ exprBounded64 (e.instLevels lps us)
  | .raw _ _ => exprBounded64 e

theorem EnvBody.canon_ok (H : Sponge64) (env₀ : Env) {lps : List Nat} {e : Expr} {bd : EnvBody} (h : bd.Fits lps e) :
    (bd.canon H env₀ lps e).Ok H (· ∈ bd.blocks H env₀ lps e) lps e := by
  cases bd with
  | inst us h₀ =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, ⟨rfl, fun x hx => List.mem_append_right _ (List.mem_append_left _ hx), h3⟩,
      hashOf_exprHash H _ env₀ _ h4 fun x hx => List.mem_append_right _ (List.mem_append_right _ hx), ?_⟩
    intro ne
    cases us with
    | nil => exact absurd rfl ne
    | cons u us => exact EnvBody.inst_queries H env₀ lps e u us h₀
  | raw n h₀ => exact ⟨h.1, h.2.1, hashOf_exprHash H _ env₀ _ h.2.2 fun _ hx => hx⟩

/-- The entry with canonical hashes. -/
def EnvEntry.canon (H : Sponge64) (env₀ : Env) : EnvEntry → EnvEntry
  | .typing c kind ci bd => .typing c kind ci (bd.canon H env₀ ci.lparams ci.type)
  | .delta c kind lps v bd => .delta c kind lps v (bd.canon H env₀ lps v)
  | .schema r k w lps ri rule bd => .schema r k w lps ri rule (bd.canon H env₀ lps rule.rhs)
  | .nat n z s a m => .nat n z s a m
  | .sub e _ => .sub e (exprHash H env₀ e)
  | .pad => .pad

/-- The blocks hashed under the entry's canonical leaf. -/
def EnvEntry.blocks (H : Sponge64) (env₀ : Env) (en : EnvEntry) : List Block64 :=
  ((en.canon H env₀).block H).toList ++
  match en with
  | .typing _ _ ci bd => bd.blocks H env₀ ci.lparams ci.type
  | .delta _ _ lps v bd => bd.blocks H env₀ lps v
  | .schema _ k w lps _ rule bd =>
      let bd' := bd.canon H env₀ lps rule.rhs
      schemaBlock w k bd'.arity (bd'.commit H) :: bd.blocks H env₀ lps rule.rhs
  | .sub e _ => exprHashBlocks H env₀ e
  | .nat .. | .pad => []

/-- What the entry claims of `env`. -/
def EnvEntry.Says (env : Env) : EnvEntry → Prop
  | .typing c kind ci bd => c < 2 ^ 64 ∧ env.find? c = some ci ∧ bd.Fits ci.lparams ci.type ∧
      (kind &&& 0xFF#64 = 3#64 → isCtorConst env c = true)
  | .delta c _ lps v bd => c < 2 ^ 64 ∧ env.defnVal? c = some (lps, v) ∧ bd.Fits lps v
  | .schema r k w lps ri rule bd => r < 2 ^ 64 ∧ k < 2 ^ 64 ∧ env.recInfo? r = some (lps, ri) ∧
      List.find? (fun rr => rr.ctor == k) ri.rules = some rule ∧ bd.Fits lps rule.rhs ∧
      (w &&& 0xFFFF#64).toNat = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
      ((w >>> 16) &&& 0xFFFF#64).toNat = ri.nparams + rule.nfields ∧
      ((w >>> 32) &&& 0xFFFF#64).toNat = ri.nparams + ri.nmotives + ri.nminors ∧
      (w >>> 48).toNat = ri.nparams
  | .nat n z s a m => n < 2 ^ 64 ∧ z < 2 ^ 64 ∧ s < 2 ^ 64 ∧ a < 2 ^ 64 ∧ m < 2 ^ 64 ∧ env.natIds = some (n, z, s) ∧
      NatOpOk env a (· + ·) ∧ NatOpOk env m (· * ·)
  | .sub e _ => exprBounded64 e ∧ e.bvarRange = 0 ∧ e.hasFVar = false ∧ ∀ l ∈ e.levels, Level.params l = []
  | .pad => True

/-- An entry that says something true of `env` is a good leaf once it carries canonical hashes. -/
theorem EnvEntry.canon_ok (H : Sponge64) (env₀ : Env) {env : Env} {en : EnvEntry} (h : en.Says env) :
    (en.canon H env₀).Ok H (· ∈ en.blocks H env₀) env := by
  refine ⟨?_, fun x hx => List.mem_append_left _ (by rw [hx]; exact List.mem_singleton_self x)⟩
  cases en with
  | typing c kind ci bd =>
    exact ⟨h.1, h.2.1, (bd.canon_ok H env₀ h.2.2.1).mono fun _ hx => List.mem_append_right _ hx, h.2.2.2⟩
  | delta c kind lps v bd =>
    exact ⟨h.1, h.2.1, (bd.canon_ok H env₀ h.2.2).mono fun _ hx => List.mem_append_right _ hx⟩
  | schema r k w lps ri rule bd =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
    exact ⟨a1, a2, a3, a4,
      (bd.canon_ok H env₀ a5).mono fun _ hx => List.mem_append_right _ (List.mem_cons_of_mem _ hx),
      a6, a7, a8, a9, List.mem_append_right _ List.mem_cons_self⟩
  | nat => exact h
  | sub e h₀ => exact ⟨hashOf_exprHash H _ env₀ e h.1 fun _ hx => List.mem_append_right _ hx, h.2⟩
  | pad => trivial

instance decidableLevelBounded64 : (l : Level) → Decidable (levelBounded64 l)
  | .zero => .isTrue trivial
  | .succ u => decidableLevelBounded64 u
  | .max a b | .imax a b => @instDecidableAnd _ _ (decidableLevelBounded64 a) (decidableLevelBounded64 b)
  | .param p => Nat.decLt p _

instance decidableExprBounded64 : (e : Expr) → Decidable (exprBounded64 e)
  | .bvar i | .fvar i => Nat.decLt i _
  | .sort u => decidableLevelBounded64 u
  | .const c us => inferInstanceAs (Decidable (c < 2 ^ 64 ∧ ∀ u ∈ us, levelBounded64 u))
  | .app f a | .lam f a | .forallE f a => @instDecidableAnd _ _ (decidableExprBounded64 f) (decidableExprBounded64 a)
  | .letE t v b => @instDecidableAnd _ _ (decidableExprBounded64 t)
      (@instDecidableAnd _ _ (decidableExprBounded64 v) (decidableExprBounded64 b))
  | .lit (.natVal n) => Nat.decLt n _
  | .proj s i x => @instDecidableAnd _ _ (Nat.decLt s _) (@instDecidableAnd _ _ (Nat.decLt i _) (decidableExprBounded64 x))

instance (lps : List Nat) (e : Expr) : (bd : EnvBody) → Decidable (bd.Fits lps e)
  | .inst us h => inferInstanceAs (Decidable ((EnvBody.inst us h).arity = lps.length ∧ (EnvBody.inst us h).arity < 256 ∧
      (∀ u ∈ us, levelBounded64 u) ∧ exprBounded64 (e.instLevels lps us)))
  | .raw n h => inferInstanceAs (Decidable ((EnvBody.raw n h).arity = lps.length ∧ (EnvBody.raw n h).arity < 256 ∧
      exprBounded64 e))

/-- The receiver's check of an entry against its own `env`. For a `Nat` entry,
`checkStandardNatEntry` verifies `env.natIds` and checks clean low-sort step certificates for
`Nat.add` and `Nat.mul` (or confirms that an omitted operator is absent from `env`), establishing
`NatOpOk`. -/
def EnvEntry.check (env : Env) : EnvEntry → Bool
  | .typing c kind ci bd => decide (c < 2 ^ 64 ∧ env.find? c = some ci ∧ bd.Fits ci.lparams ci.type ∧
      (kind &&& 0xFF#64 = 3#64 → isCtorConst env c = true))
  | .delta c _ lps v bd => decide (c < 2 ^ 64 ∧ env.defnVal? c = some (lps, v) ∧ bd.Fits lps v)
  | .schema r k w lps ri rule bd => decide (r < 2 ^ 64 ∧ k < 2 ^ 64 ∧ env.recInfo? r = some (lps, ri) ∧
      List.find? (fun rr => rr.ctor == k) ri.rules = some rule ∧ bd.Fits lps rule.rhs ∧
      (w &&& 0xFFFF#64).toNat = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
      ((w >>> 16) &&& 0xFFFF#64).toNat = ri.nparams + rule.nfields ∧
      ((w >>> 32) &&& 0xFFFF#64).toNat = ri.nparams + ri.nmotives + ri.nminors ∧
      (w >>> 48).toNat = ri.nparams)
  | .nat n z s a m => checkStandardNatEntry env n z s a m
  | .sub e _ => decide (exprBounded64 e ∧ e.bvarRange = 0 ∧ e.hasFVar = false ∧ ∀ l ∈ e.levels, Level.params l = [])
  | .pad => true

theorem EnvEntry.says_of_check {env : Env} {en : EnvEntry} (h : en.check env = true) : en.Says env := by
  cases en with
  | nat n z s a m => exact natOpOk_of_standardNatEntry h
  | pad => trivial
  | _ =>
    simp only [EnvEntry.check, decide_eq_true_eq] at h
    exact h

/-- The contract of `R_2`: the hash at `leaf` climbs to the hash the request names, at the depth in
the low 16 bits of the request's first word. -/
def OpenContract (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (leaf req : BitVec 64) : Prop :=
  ∃ (idx : Nat) (path : List Hash256), path.length = ((mem req).1 &&& 0xFFFF#64).toNat ∧
    idx < 2 ^ ((mem req).1 &&& 0xFFFF#64).toNat ∧
    (∀ x ∈ merkleClimbBlocks H (readHash4 mem leaf) idx path, Q x) ∧
    merkleClimb H (readHash4 mem leaf) idx path = readHash4 mem (mem (req ^^^ 1#64)).1

theorem openContract_of_climb {H : Sponge64} {Q : Block64 → Prop} {CallOk : SRec → Prop} {mem : Heap} {leaf req : BitVec 64}
    (h : OpenSpec CallOk mem leaf req) (hclimb : ∀ c s r, Called CallOk 1#64 c s r → ClimbSpec H Q mem c s r) :
    OpenContract H Q mem leaf req := by
  obtain ⟨got, hc, he⟩ := h
  obtain ⟨path, hl, hi, hb, hr⟩ := hclimb _ _ _ hc
  exact ⟨_, path, hl, hi, hb, hr.symm.trans he⟩

/-- The depth byte of a request word `depth ||| idx << 16`. -/
theorem req_depth (d idx : BitVec 64) : ((d &&& 0xFF#64) ||| idx <<< 16) &&& 0xFFFF#64 = d &&& 0xFF#64 := by
  have hm8 : (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
  have hm16 : (0xFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 16 - 1) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hm8, hm16]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 8 i (by decide) hi,
    getLsbD_mask_pow2 16 i (by decide) hi]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    simp [h8, h16]
  · by_cases h16 : i < 16 <;> simp [h8, h16]

/-- **A leaf the run opened is an entry of the committed environment.** -/
theorem envLeaf_entry {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {CallOk : SRec → Prop}
    {mem : Heap} {b : BitVec 64} {d : Nat} {tree : MerkleTree H d} {entries : List EnvEntry} {leaf : Block64}
    (hTree : EnvTreeCommits H tree entries) (hTQ : ∀ x ∈ merkleTreeBlocks tree, Q x)
    (hEQ : ∀ en ∈ entries, ∀ x, en.block H = some x → Q x)
    (hd : ((mem (b + 10#64)).1 &&& 0xFF#64).toNat = d) (hroot : readHash4 mem b = tree.root)
    (hcall : ∀ l r ret, Called CallOk 2#64 l r ret → OpenContract H Q mem l r)
    (h : EnvLeaf H Q CallOk mem b leaf) :
    ZeroPreimageAmong H Q ∨ ∃ en ∈ entries, en.block H = some leaf := by
  obtain ⟨hq, el, req, idx, path, ret, hel, hreq, hc⟩ := h
  obtain ⟨i, p, hl, hi, hbl, hr⟩ := hcall _ _ _ hc
  have r1 : (mem req).1 = (mem (b + 10#64)).1 &&& 0xFF#64 ||| idx <<< 16 := congrArg Prod.fst hreq
  have r2 : (mem (req ^^^ 1#64)).1 = b := congrArg (·.2.2.1) hreq
  rw [r1, req_depth, hd] at hl hi
  rw [r2, hroot, hel] at hr
  rw [hel] at hbl
  have hleaf := merkleClimb_sound_on hH tree (H leaf) i p hTQ hbl hl hi hr
  rw [hTree i hi] at hleaf
  cases hen : entries[i]? with
  | none => rw [hen] at hleaf; exact Or.inl ⟨leaf, hq, hleaf⟩
  | some en =>
    rw [hen] at hleaf
    have hmem : en ∈ entries := List.mem_of_getElem? hen
    simp only [Option.map_some, Option.getD_some, EnvEntry.hash] at hleaf
    cases hblk : en.block H with
    | none => rw [hblk] at hleaf; exact Or.inl ⟨leaf, hq, hleaf⟩
    | some x =>
      rw [hblk] at hleaf
      have hx : Q x := hEQ en hmem x hblk
      rw [hH _ _ hq hx hleaf]
      exact Or.inr ⟨en, hmem, hblk⟩

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.lvlListEq_step
  PanZk.ZkLean.SemVmBookSound.EnvBody.inst_queries
  PanZk.ZkLean.SemVmBookSound.instBody_separate
  PanZk.ZkLean.SemVmBookSound.instBody_inj
  PanZk.ZkLean.SemVmBookSound.citedBody_sound
  PanZk.ZkLean.SemVmBookSound.buildEnvTree_commits
  PanZk.ZkLean.SemVmBookSound.EnvEntry.canon_ok
  PanZk.ZkLean.SemVmBookSound.EnvEntry.says_of_check
  PanZk.ZkLean.SemVmBookSound.envLeaf_entry
