-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsCore
import PanZk.Zkvm.PublicHttpsRecords

/-! # The two levels of the public HTTPS response tree

The data leaves check the width of the header word. The record opener
checks its TLS type, version and length. Keep the layout, end pointer and
close test unconditional so the entry can identify the lists before
supplying the five header bytes for the signed roots.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg recAt w64)
open PanZk.WitnessedCall (Bytes toU8 wordBytes leBytes)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall.RecordBook (RecordAt RecordsAt nextRec ctCells)
open PqTlsn.Spec.Records (mth node recordRoot headerLeaf chunkLeaf)

set_option autoImplicit false

/-- The record opener checks these five bytes before the entry uses the signed roots. -/
def Tree.Header (r : Bytes) : Prop :=
  r.take 5 = [23, 3, 3, (r.length - 5) / 256, (r.length - 5) % 256]

/-- Region 24 at the call made by both public HTTPS entries. -/
def treeLayoutC : RegionContract := fun mem p n cs ret =>
  cs.getD 0 0#64 = 0#64 → cs.getD 1 0#64 = 0#64 → cs.getD 3 0#64 = n → 1 ≤ n.toNat → n.toNat < 2 ^ 16 →
    ∃ recs : List Bytes,
      recs.length = n.toNat ∧ RecordsAt mem p recs ∧
      (mem (mem ret).2).1 = recordsEnd p recs ∧
      (∀ i, i + 1 < n.toNat → (mem (cs.getD 2 0#64 + w64 (6 * i))).2 ≠ 21#64) ∧
      ((∀ r ∈ recs, Tree.Header r) →
        ∃ roots : List (List UInt8),
          ((List.range recs.length).zip recs).mapM
            (fun x => recordRoot x.1 (toU8 x.2)) = some roots ∧
          toU8 ((recAt mem (mem ret).1).words.flatMap wordBytes) = mth roots)

namespace Tree

abbrev Digest := List UInt8

def bytes (d : Dg) : Digest := toU8 (d.words.flatMap wordBytes)
def root (m : Heap) (t : Word) : Digest := bytes (recAt m (m t).1)
def afterPtr (m : Heap) (t : Word) : Word := (m (m t).2).1

/-- A leaf of the outer tree. The close check uses the global index and count. -/
def Record (m : Heap) (adv count : Word) (i : Nat) (p q : Word) (d : Digest) : Prop :=
  ∃ r, RecordAt m p r ∧ q = nextRec p r ∧
    (i + 1 < count.toNat → (m (adv + w64 (6 * i))).2 ≠ 21#64) ∧
    (Header r → recordRoot i (toU8 r) = some d)

/-- A leaf of the inner tree. Each call keeps the record pointer fixed. -/
def Data (m : Heap) (r len : Word) (i : Nat) (p q : Word) (d : Digest) : Prop :=
  q = p ∧
  match i with
  | 0 =>
    (m p).1.toNat < 2 ^ 40 ∧
    d = headerLeaf r.toNat (toU8 (leBytes 5 (m p).1.toNat))
      (toU8 (streamBytes m (p + 1 + w64 (ctCells len.toNat)) 0 16))
  | j + 1 =>
    let a := p + w64 (4 * j) + 1
    let k := min 64 (len.toNat - 64 * j)
    let chunk := streamBytes m a 0 k
    streamBytes m a 0 64 = chunk ++ List.replicate (64 - k) 0 ∧
    d = chunkLeaf r.toNat j (toU8 chunk)

abbrev Step := Nat → Word → Word → Digest → Prop

/-- List of leaves with threaded heap pointer and consecutive indices. -/
inductive Span (step : Step) : Nat → Word → Word → List Digest → Prop where
  | nil {i p} : Span step i p p []
  | cons {i p q t d ds} : step i p q d → Span step (i + 1) q t ds → Span step i p t (d :: ds)

theorem Span.append {step : Step} {i : Nat} {p q t : Word} {ds es : List Digest}
    (l : Span step i p q ds) (r : Span step (i + ds.length) q t es) :
    Span step i p t (ds ++ es) := by
  induction l with
  | nil => exact r
  | @cons i p q t d ds h tail ih =>
    rw [List.length_cons, show i + (ds.length + 1) = i + 1 + ds.length by omega] at r
    exact .cons h (ih r)

theorem records {m : Heap} {adv count : Word} {i : Nat} {p q : Word} {ds : List Digest}
    (s : Span (Record m adv count) i p q ds) :
    ∃ rs : List Bytes, rs.length = ds.length ∧ RecordsAt m p rs ∧ q = recordsEnd p rs ∧
      (∀ j, i ≤ j → j < i + ds.length → j + 1 < count.toNat → (m (adv + w64 (6 * j))).2 ≠ 21#64) ∧
      ((∀ r ∈ rs, Header r) → ((List.range' i rs.length).zip rs).mapM
        (fun x => recordRoot x.1 (toU8 x.2)) = some ds) := by
  induction s with
  | nil => exact ⟨[], rfl, trivial, rfl, by simp; intros; omega, fun _ => rfl⟩
  | @cons i p q t d ds h _ ih =>
    obtain ⟨r, hr, rfl, early, hd⟩ := h
    obtain ⟨rs, len, laid, endp, more, roots⟩ := ih
    refine ⟨r :: rs, by simp only [List.length_cons, len], ⟨hr, laid⟩, endp, ?_, ?_⟩
    · intro j hj hj' hj''
      rw [List.length_cons] at hj'
      by_cases he : i = j
      · subst j; exact early hj''
      exact more j (by omega) (by omega) hj''
    · intro hs
      have head := hd (hs r List.mem_cons_self)
      have tail := roots (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.mapM_cons]
      simp only [head, tail]
      rfl

def leafStep (m : Heap) (lev loc bound : Word) : Step :=
  if lev = 0#64 then Record m loc bound else Data m loc bound

def Valid (lev loc bound : Word) (i n : Nat) : Prop :=
  1 ≤ n ∧ i + n < 2 ^ 16 ∧
    (lev ≠ 0#64 → loc.toNat < 2 ^ 16 ∧ bound.toNat ≤ 16624 ∧ i + n ≤ (bound.toNat + 63) / 64 + 1)

def treeC : RegionContract := fun m p n cs ret =>
  let lev := cs.getD 0 0#64
  let i := (cs.getD 1 0#64).toNat
  let loc := cs.getD 2 0#64
  let bound := cs.getD 3 0#64
  Valid lev loc bound i n.toNat →
    ∃ ds, ds.length = n.toNat ∧ Span (leafStep m lev loc bound) i p (afterPtr m ret) ds ∧
      root m ret = mth ds

def recordC : RegionContract := fun m p i cs ret =>
  i.toNat < 2 ^ 16 → Record m (cs.getD 0 0#64) (cs.getD 1 0#64) i.toNat p (afterPtr m ret) (root m ret)

def dataC : RegionContract := fun m p i cs ret =>
  let r := cs.getD 0 0#64
  let len := cs.getD 1 0#64
  r.toNat < 2 ^ 16 → len.toNat ≤ 16624 → i.toNat ≤ (len.toNat + 63) / 64 →
    Data m r len i.toNat p (afterPtr m ret) (root m ret)

theorem layout {m : Heap} {p n t : Word} {cs : List Word} (h : treeC m p n cs t) :
    treeLayoutC m p n cs t := by
  intro hl hi hb hn hlt
  simp only [treeC, hl, hi, hb, leafStep, ite_true, BitVec.toNat_zero] at h
  obtain ⟨ds, len, sp, hash⟩ := h ⟨hn, by omega, by simp⟩
  obtain ⟨rs, l, laid, endp, early, roots⟩ := records sp
  refine ⟨rs, l.trans len, laid, endp, fun j hj => early j (by omega) (by omega) hj,
    fun hs => ⟨ds, ?_, hash⟩⟩
  rw [List.range_eq_range']
  exact roots hs

#assert_std_axioms Span.append records layout
#print axioms layout
end Tree
end PanZk.Zkvm.SolanaSquared.PublicHttps
