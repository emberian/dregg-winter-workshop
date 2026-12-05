import Dsig.Emit.Aes128GcmPtDescriptor
import Dsig.Emit.Aes128GcmSound

/-! # Soundness of the AES-128-GCM descriptor with the plaintext

`aes128GcmPtDescriptor m n` contains the tables, gates and pulls of `aes128GcmDescriptor m`
unchanged, and its added tables have other names, so a satisfying assignment satisfies the tag
check (`sat_base`) and `aes128GcmDescriptor_sound_key` applies to it.
-/

namespace Dsig.Emit.Aes128Gcm

open Dsig.Piop Dsig.Ir Dsig.Emit.RealCrypto

set_option autoImplicit false

/-! ## The tag check is part of the descriptor -/

theorem forall_map_table {α : Type} {f : α → EmitPolyGate} {t : String} (h : ∀ x, (f x).table = t)
    (l : List α) : ∀ g ∈ l.map f, g.table = t := by
  intro g hg
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
  exact h x

theorem forall_append_table {l₁ l₂ : List EmitPolyGate} {t : String}
    (h₁ : ∀ g ∈ l₁, g.table = t) (h₂ : ∀ g ∈ l₂, g.table = t) : ∀ g ∈ l₁ ++ l₂, g.table = t := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem aesGates_table : ∀ g ∈ aesGates, g.table = aesT := by
  unfold aesGates blockGates aesBoolGates
  repeat' apply forall_append_table
  all_goals (apply forall_map_table; intro _; rfl)

theorem ghGates_table : ∀ g ∈ ghGates, g.table = ghT := by
  unfold ghGates ghBoolGates
  repeat' apply forall_append_table
  all_goals (apply forall_map_table; intro _; rfl)

/-- The table names of the tag check. -/
def BaseName (s : String) : Prop := s = aesT ∨ s = sbT ∨ s = ghT

theorem base_pull_tables (m : Nat) :
    ∀ p ∈ (aes128GcmDescriptor m).logupPulls,
      BaseName p.source ∧ BaseName p.target ∧ p.extraSources = [] := by
  intro p hp
  simp only [aes128GcmDescriptor, aesPulls, ghPulls, List.mem_append, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl) <;>
    exact ⟨by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl),
      by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl), rfl⟩

theorem find_pt (m n : Nat) {s : String} (hs : BaseName s) :
    (aes128GcmPtDescriptor m n).tables.find? (fun t => t.name == s) =
      (aes128GcmDescriptor m).tables.find? (fun t => t.name == s) := by
  rcases hs with rfl | rfl | rfl <;> rfl

theorem polyGateSat_congr {d d' : CanonicalDescriptor} {pub w : TableAssignment} {g : EmitPolyGate}
    (h : d'.tables.find? (fun t => t.name == g.table) = d.tables.find? (fun t => t.name == g.table)) :
    polyGateSat d' pub w g = polyGateSat d pub w g := by
  unfold polyGateSat; rw [h]; rfl

theorem logupPullSat_congr {d d' : CanonicalDescriptor} {pub w : TableAssignment} {p : EmitLogUpPull}
    (hs : d'.tables.find? (fun t => t.name == p.source) = d.tables.find? (fun t => t.name == p.source))
    (ht : d'.tables.find? (fun t => t.name == p.target) = d.tables.find? (fun t => t.name == p.target))
    (hOne : p.extraSources = []) :
    logupPullSat d' pub w p = logupPullSat d pub w p :=
  logupPullSat_congr_tables (fun s hs' => by
    simp only [EmitLogUpPull.sources, hOne, List.mem_singleton] at hs'
    subst hs'; exact hs) ht

/-- A satisfying assignment of `aes128GcmPtDescriptor m n` satisfies the tag check. -/
theorem sat_base {m n : Nat} {pub w : TableAssignment} (h : Sat (aes128GcmPtDescriptor m n) pub w) :
    Sat (aes128GcmDescriptor m) pub w := by
  refine ⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · have hn : BaseName g.table := by
      have : g ∈ aesGates ∨ g ∈ ghGates := List.mem_append.mp hg
      rcases this with h' | h'
      · exact Or.inl (aesGates_table g h')
      · exact Or.inr (Or.inr (ghGates_table g h'))
    rw [← polyGateSat_congr (find_pt m n hn)]
    exact h.1 g (List.mem_append_left _ hg)
  · obtain ⟨hs, ht, hOne⟩ := base_pull_tables m p hp
    rw [← logupPullSat_congr (find_pt m n hs) (find_pt m n ht) hOne]
    exact h.2.1 p (List.mem_append_left _ hp)
  · simp [aes128GcmDescriptor] at hb
  · simp [aes128GcmDescriptor] at hb

/-- **The tag half.** A satisfying assignment of `aes128GcmPtDescriptor m n` with the public
columns of the tag check certifies the tag under the committed key `keyOf m pub w`. -/
theorem aes128GcmPtDescriptor_tag_key (m n : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    (pub w : TableAssignment) (iv aad ct tag : List Nat) (hlen : (ghashInput aad ct).length = 16 * m)
    (hivb : ∀ b ∈ iv, b < 256) (htag : tag.length = 16) (htagb : ∀ b ∈ tag, b < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
    (hsat : Sat (aes128GcmPtDescriptor m n) pub w) :
    aes128GcmTag (keyOf m pub w) iv aad ct = tag :=
  aes128GcmDescriptor_sound_key m hm1 hm pub w iv aad ct tag hlen hivb htag htagb hiv hxb htg
    (sat_base hsat)

end Dsig.Emit.Aes128Gcm
