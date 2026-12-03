-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# Multi-vendor attested shard quorum: pinning and key-share secrecy

A client's `StreamReinsPIRe` secret `s` (`2048` ternary coefficients, taken mod `Q_STREAM`) is
split additively over `V` shards: `s = Σ_v s^(v) mod Q`. Each shard runs in a hardware enclave
from some silicon vendor and holds only its share; the GPU worker holds no key material.

The model separates three claims.

1. **Pinning** (`accepted_shard_is_pinned`, `quorum_vendor_floor`): a quote is accepted only if
   it verifies under its vendor root and its measurement is in the governance allowlist; a
   quorum is accepted only with at least `minVendors` distinct vendors, so a single-vendor
   set is rejected whenever `minVendors >= 2`.
2. **Share secrecy** (`reshare_*`): if some shard `h` is outside the adversary's set, then for
   any two secrets there is a bijection between their sharings that leaves every other shard's
   share unchanged. With uniformly random sharings, the adversary's view of the shares is
   identically distributed for every secret.
3. **Quorum privacy** (`quorum_private`): the adversary controls the GPU worker and every
   shard whose silicon is broken or whose measurement is not pinned. If at least one accepted
   shard has intact silicon and a pinned measurement, the shares the adversary sees do not
   depend on the secret, and any distinguisher between two activations reduces to one on the
   GPU worker's own view (`joint_view_reduces_to_gpu`). That reduction is where the lattice
   (RLWE) assumption enters, as the hypothesis `hGpu`.

Attestation soundness is a hypothesis on a shard (`silicon_ok → quote verifies → measurement is
what runs`), which holds exactly when the vendor's hardware is unbroken.
-/

namespace Dreggference.EnclaveQuorum

set_option autoImplicit false


/-! ## 1. Attestation and pinning -/

inductive Vendor where
  | amdSevSnp
  | intelTdx
  | awsNitro
  deriving DecidableEq, Repr

/-- An attested quote: `(vendor, measurement, ephemeral_shard_pubkey, nonce)` plus the vendor
evidence, kept opaque. The measurement is the Nitro `PCR0`, SEV-SNP `MEASUREMENT` or TDX `MRTD`; the
nonce and shard key are the ones bound into the evidence's report data. Digests are read as numbers. -/
structure Quote where
  vendor : Vendor
  measurement : Nat
  shardKey : Nat
  nonce : Nat
  sig : Nat

/-- Quote acceptance policy: pinned vendor-root verification and the governance allowlist. -/
structure Policy where
  /-- `true` iff the quote's signature verifies under the pinned root of its claimed vendor. -/
  rootVerifies : Quote → Bool
  /-- Governance-approved `verified_binary_sha384` measurements. -/
  allowed : Nat → Bool
  /-- The nonce the client issued for this session. -/
  expectedNonce : Nat
  minVendors : Nat

def Policy.accepts (p : Policy) (q : Quote) : Bool :=
  p.rootVerifies q && p.allowed q.measurement && decide (q.nonce = p.expectedNonce)

theorem accepted_shard_is_pinned {p : Policy} {q : Quote} (h : p.accepts q = true) :
    p.rootVerifies q = true ∧ p.allowed q.measurement = true ∧ q.nonce = p.expectedNonce := by
  simp [Policy.accepts] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Distinct vendors present in a list of quotes. -/
def vendors (qs : List Quote) : List Vendor :=
  qs.foldl (fun acc q => if acc.contains q.vendor then acc else acc ++ [q.vendor]) []

/-- A quorum is accepted iff every quote is accepted and enough distinct vendors appear. -/
def Policy.quorumAccepts (p : Policy) (qs : List Quote) : Bool :=
  qs.all p.accepts && decide (p.minVendors ≤ (vendors qs).length)

theorem quorum_all_pinned {p : Policy} {qs : List Quote} (h : p.quorumAccepts qs = true) :
    ∀ q ∈ qs, p.allowed q.measurement = true := by
  intro q hq
  simp [Policy.quorumAccepts] at h
  exact (accepted_shard_is_pinned (h.1 q hq)).2.1

theorem quorum_vendor_floor {p : Policy} {qs : List Quote} (h : p.quorumAccepts qs = true) :
    p.minVendors ≤ (vendors qs).length := by
  simp [Policy.quorumAccepts] at h
  exact h.2

/-- Every quote from one vendor yields one distinct vendor, so such a set is rejected when
`minVendors >= 2`. -/
theorem vendors_single (v : Vendor) (qs : List Quote) (hv : ∀ q ∈ qs, q.vendor = v) :
    (vendors qs).length ≤ 1 := by
  have key : ∀ (qs : List Quote) (acc : List Vendor), (∀ q ∈ qs, q.vendor = v) →
      (∀ a ∈ acc, a = v) → acc.length ≤ 1 →
      (qs.foldl (fun acc q => if acc.contains q.vendor then acc else acc ++ [q.vendor]) acc).length
        ≤ 1 := by
    intro qs
    induction qs with
    | nil => intro acc _ _ h; simpa using h
    | cons q rest ih =>
      intro acc hq hacc hlen
      simp only [List.foldl_cons]
      have hqv : q.vendor = v := hq q (by simp)
      by_cases hc : acc.contains q.vendor = true
      · simp only [hc, ite_true]
        exact ih acc (fun x hx => hq x (by simp [hx])) hacc hlen
      · simp only [hc, ite_false]
        have hnil : acc = [] := by
          cases acc with
          | nil => rfl
          | cons a t =>
            exfalso; apply hc
            have : a = v := hacc a (by simp)
            rw [hqv, this]; simp
        subst hnil
        exact ih [q.vendor] (fun x hx => hq x (by simp [hx]))
          (by simpa [hqv]) (by simp)
  exact key qs [] hv (by simp) (by simp)

theorem single_vendor_rejected {p : Policy} (hmin : 2 ≤ p.minVendors) (v : Vendor)
    {qs : List Quote} (hv : ∀ q ∈ qs, q.vendor = v) : p.quorumAccepts qs = false := by
  cases hq : p.quorumAccepts qs
  · rfl
  · exfalso
    have h1 := quorum_vendor_floor hq
    have h2 := vendors_single v qs hv
    omega

/-! ## 2. Additive sharing mod `Q`: a view-preserving bijection between secrets -/

/-- A sharing assigns each shard index a residue. -/
abbrev Sharing := Nat → Nat

def sumTo (f : Sharing) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- `σ` shares `s` among `V` shards mod `q`: every share is reduced and they sum to `s`. -/
def Shares (q V s : Nat) (σ : Sharing) : Prop :=
  (∀ i, i < V → σ i < q) ∧ sumTo σ V % q = s % q

/-- Replace shard `h`'s share. -/
def setShare (σ : Sharing) (h v : Nat) : Sharing := fun i => if i = h then v else σ i

theorem sumTo_setShare (σ : Sharing) (h v : Nat) :
    ∀ V, h < V → sumTo (setShare σ h v) V + σ h = sumTo σ V + v := by
  intro V
  induction V with
  | zero => intro hh; omega
  | succ n ih =>
    intro hh
    simp only [sumTo]
    by_cases hn : h = n
    · subst hn
      have hrest : sumTo (setShare σ h v) h = sumTo σ h := by
        have : ∀ m, m ≤ h → sumTo (setShare σ h v) m = sumTo σ m := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            simp only [sumTo, setShare]
            rw [ihm (by omega)]
            simp [show m ≠ h by omega]
        exact this h (Nat.le_refl _)
      simp [setShare, hrest]
      omega
    · have := ih (by omega)
      simp only [setShare, if_neg (Ne.symm hn)] at *
      omega

/-- The bijection between sharings of `s` and of `s'`: shard `h` absorbs the difference. -/
def reshare (q h s s' : Nat) (σ : Sharing) : Sharing :=
  setShare σ h ((σ h + s' + (q - s % q)) % q)

theorem reshare_preserves_others (q h s s' : Nat) (σ : Sharing) (i : Nat) (hi : i ≠ h) :
    reshare q h s s' σ i = σ i := by
  simp [reshare, setShare, hi]

/-- Residues agree when the values differ by multiples of `q`. -/
theorem mod_eq_of_add_mul (q x y m n : Nat) (h : x + q * m = y + q * n) : x % q = y % q := by
  have h1 : (x + q * m) % q = x % q := Nat.add_mul_mod_self_left x q m
  have h2 : (y + q * n) % q = y % q := Nat.add_mul_mod_self_left y q n
  rw [← h1, ← h2, h]

theorem reshare_sum {q V h s s' : Nat} (hq : 0 < q) (hh : h < V) {σ : Sharing}
    (hsum : sumTo σ V % q = s % q) : sumTo (reshare q h s s' σ) V % q = s' % q := by
  have key := sumTo_setShare σ h ((σ h + s' + (q - s % q)) % q) V hh
  have hs : s % q < q := Nat.mod_lt _ hq
  have hT := Nat.div_add_mod (sumTo σ V) q
  have hX := Nat.div_add_mod (σ h + s' + (q - s % q)) q
  have hmul : q * (sumTo σ V / q + 1) = q * (sumTo σ V / q) + q := by
    rw [Nat.mul_add, Nat.mul_one]
  unfold reshare
  apply mod_eq_of_add_mul q _ _ ((σ h + s' + (q - s % q)) / q) (sumTo σ V / q + 1)
  omega

theorem reshare_shares {q V h s s' : Nat} (hq : 0 < q) (hh : h < V) {σ : Sharing}
    (hσ : Shares q V s σ) : Shares q V s' (reshare q h s s' σ) := by
  obtain ⟨hlt, hsum⟩ := hσ
  refine ⟨fun i hi => ?_, reshare_sum hq hh hsum⟩
  by_cases hih : i = h
  · subst hih; simp [reshare, setShare]; exact Nat.mod_lt _ hq
  · rw [reshare_preserves_others q h s s' σ i hih]; exact hlt i hi

/-- `reshare` back and forth is the identity on reduced shares: a genuine bijection. -/
theorem reshare_involutive {q h s s' : Nat} (hq : 0 < q) {σ : Sharing} (hσh : σ h < q) :
    reshare q h s' s (reshare q h s s' σ) = σ := by
  funext i
  by_cases hih : i = h
  · subst hih
    simp only [reshare, setShare, ite_true]
    have hs : s % q < q := Nat.mod_lt _ hq
    have hs' : s' % q < q := Nat.mod_lt _ hq
    have hX := Nat.div_add_mod (σ i + s' + (q - s % q)) q
    have hS := Nat.div_add_mod s q
    have hS' := Nat.div_add_mod s' q
    have hmul : q * (s' / q + s / q + 2) = q * (s' / q) + q * (s / q) + 2 * q := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    have := mod_eq_of_add_mul q ((σ i + s' + (q - s % q)) % q + s + (q - s' % q)) (σ i)
      ((σ i + s' + (q - s % q)) / q) (s' / q + s / q + 2) (by omega)
    rw [this]; exact Nat.mod_eq_of_lt hσh
  · simp [reshare, setShare, hih]

/-! ## 3. Corruption, views, and quorum privacy -/

/-- A shard: its quote, and whether its vendor's silicon is broken (adversary-chosen). -/
structure Shard where
  quote : Quote
  siliconBroken : Vendor → Bool

/-- The adversary reads shard memory iff its vendor's silicon is broken or the binary it runs is
not pinned (an unpinned binary may export the share). -/
def Shard.corrupt (p : Policy) (sh : Shard) : Bool :=
  sh.siliconBroken sh.quote.vendor || !p.allowed sh.quote.measurement

/-- Shard `i` is corrupt; an index outside the quorum is treated as corrupt. -/
def corruptAt (p : Policy) (shards : List Shard) (i : Nat) : Bool :=
  match shards[i]? with
  | some sh => sh.corrupt p
  | none => true

/-- **Quorum privacy.** If some shard has intact silicon and a pinned measurement, then for any
two secrets there is a bijection of their sharings that does not move a single share the
adversary can read. -/
theorem quorum_private {p : Policy} {shards : List Shard} {q s s' : Nat} (hq : 0 < q)
    (hh : ∃ h, h < shards.length ∧ corruptAt p shards h = false) :
    ∀ σ : Sharing, Shares q shards.length s σ →
      ∃ σ' : Sharing, Shares q shards.length s' σ' ∧
        (∀ i, i < shards.length → corruptAt p shards i = true → σ' i = σ i) := by
  obtain ⟨h, hlt, hc⟩ := hh
  intro σ hσ
  refine ⟨reshare q h s s' σ, reshare_shares hq hlt hσ, fun i _ hci => ?_⟩
  apply reshare_preserves_others
  rintro rfl
  rw [hc] at hci
  exact Bool.false_ne_true hci

/-- Tightness: if every shard is corrupt, the adversary's view fixes the secret mod `q`. -/
theorem all_corrupt_recovers {V : Nat} (σ τ : Sharing) (h : ∀ i, i < V → σ i = τ i) :
    sumTo σ V = sumTo τ V := by
  induction V with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-! ## 4. Vendors: breaking silicon the quorum depends on -/

theorem mem_vendors {qs : List Quote} {v : Vendor} (h : v ∈ vendors qs) :
    ∃ q ∈ qs, q.vendor = v := by
  have key : ∀ (qs : List Quote) (acc : List Vendor), (∀ a ∈ acc, ∃ q ∈ qs, q.vendor = a) ∨ True →
      ∀ v, v ∈ qs.foldl (fun acc q => if acc.contains q.vendor then acc else acc ++ [q.vendor]) acc →
        v ∈ acc ∨ ∃ q ∈ qs, q.vendor = v := by
    intro qs
    induction qs with
    | nil => intro acc _ v hv; exact Or.inl (by simpa using hv)
    | cons q rest ih =>
      intro acc _ v hv
      simp only [List.foldl_cons] at hv
      by_cases hc : acc.contains q.vendor = true
      · simp only [hc, ite_true] at hv
        rcases ih acc (Or.inr trivial) v hv with h | ⟨q', hq', e⟩
        · exact Or.inl h
        · exact Or.inr ⟨q', by simp [hq'], e⟩
      · simp only [hc, ite_false] at hv
        rcases ih (acc ++ [q.vendor]) (Or.inr trivial) v hv with h | ⟨q', hq', e⟩
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨q, by simp, h.symm⟩
        · exact Or.inr ⟨q', by simp [hq'], e⟩
  rcases key qs [] (Or.inr trivial) v h with h | h
  · simp at h
  · exact h

/-- If the quorum is accepted yet leaks, every vendor in it has broken silicon: the attacker
must break at least `minVendors` distinct vendors at once. -/
theorem leak_requires_all_vendors_broken {p : Policy} {shards : List Shard}
    (hacc : p.quorumAccepts (shards.map (·.quote)) = true)
    (hleak : ∀ h, h < shards.length → corruptAt p shards h = true) :
    ∀ v ∈ vendors (shards.map (·.quote)), ∃ sh ∈ shards, sh.quote.vendor = v ∧
      sh.siliconBroken v = true := by
  intro v hv
  obtain ⟨qt, hqt, hqv⟩ := mem_vendors hv
  obtain ⟨sh, hsh, hshq⟩ := List.mem_map.mp hqt
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hsh
  have hcorr := hleak i hi
  have hpinned : p.allowed sh.quote.measurement = true :=
    quorum_all_pinned hacc sh.quote (List.mem_map.mpr ⟨sh, hsh, rfl⟩)
  simp only [corruptAt, List.getElem?_eq_getElem hi, hget, Shard.corrupt, hpinned] at hcorr
  simp at hcorr
  refine ⟨sh, hsh, by rw [hshq]; exact hqv, ?_⟩
  rw [← hqv, ← hshq]; exact hcorr

/-! ## 5. Reduction of the joint view to the GPU worker's own view -/

/-- The adversary's joint view pairs the GPU worker's view of the encrypted query with the
corrupt shards' shares `c`. The shares are fixed independently of the activation `x` (and, by
`quorum_private`, of the secret), so any relation `R` that the lattice assumption establishes
between GPU views for different activations holds for the joint views. -/
theorem joint_view_reduces_to_gpu {X G C : Type} (gpuView : X → G) (R : G → G → Prop)
    (hGpu : ∀ x x', R (gpuView x) (gpuView x')) (c : C) (x x' : X) :
    R (gpuView x, c).1 (gpuView x', c).1 ∧ (gpuView x, c).2 = (gpuView x', c).2 :=
  ⟨hGpu x x', rfl⟩

end Dreggference.EnclaveQuorum
