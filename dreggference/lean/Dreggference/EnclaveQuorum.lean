-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# Multi-vendor attested `(t, N, e)` Shamir shard quorum: pinning, domain diversity caps, `retarget` privacy, Berlekamp–Welch blame & `reply_mask` pad budget

Models `crates/dreggference-node/src/enclave_quorum.rs`:
1. **Pinning & vendor floor** (`accepted_shard_is_pinned`, `quorum_vendor_floor`, `single_vendor_rejected`).
2. **Additive `(V, V)` special case** (`reshare_*`, `quorum_private`, `leak_requires_all_vendors_broken`).
3. **Shipped `(t, N, e)` Shamir quorum over `𝔽_q`** (`shamir_t_collusion_perfect_privacy`,
   `berlekamp_welch_inband_unique_decode_and_blame`, `vendor_operator_domain_cap_survives_full_break`,
   `silicon_cap_survives_full_vendor_break`, `reply_mask_pad_budget_sharp`,
   `reply_mask_reuse_leaks_linear_diff`), matching `retarget`, `decode_robust`, `check_diversity`,
   and `reply_mask` in `enclave_quorum.rs`.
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
      · simp only [hc]
        have hnil : acc = [] := by
          cases acc with
          | nil => rfl
          | cons a t =>
            exfalso; apply hc
            have : a = v := hacc a (by simp)
            rw [hqv, this]; simp
        subst hnil
        exact ih [q.vendor] (fun x hx => hq x (by simp [hx]))
          (by simp [hqv]) (by simp)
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
      simp only [setShare, ite_eq_right (Ne.symm hn)] at *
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
      · simp only [hc] at hv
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

/-! ## 6. Shipped `(t, N, e)` Shamir Quorum over `𝔽_q`: `retarget`, Berlekamp–Welch, Domain Caps & `reply_mask` -/

/-- Elementary primality predicate on `Nat` (`2 ≤ q` and only trivial divisors). -/
def IsPrimeMod (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

/-- Computable Extended Euclidean Algorithm for prime-field inversion on `Fin q`. -/
def extGcdQuorum (a b : Nat) : Int × Int :=
  if _ha : a = 0 then (0, 1)
  else
    let qr := extGcdQuorum (b % a) a
    (qr.2 - ((b / a : Nat) : Int) * qr.1, qr.1)
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero _ha)

private theorem extGcdQuorum_bezout (a : Nat) :
    ∀ b : Nat, (a : Int) * (extGcdQuorum a b).1 + (b : Int) * (extGcdQuorum a b).2 = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    unfold extGcdQuorum
    by_cases ha : a = 0
    · rw [dite_eq_left ha]; subst ha; simp [Nat.gcd_zero_left]
    · rw [dite_eq_right ha]
      dsimp only
      have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      rw [Nat.gcd_rec a b, ← ih (b % a) hlt a]
      have hdiv : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
        have := Nat.div_add_mod b a; omega
      generalize (extGcdQuorum (b % a) a).1 = u
      generalize (extGcdQuorum (b % a) a).2 = v
      generalize ((b / a : Nat) : Int) = q_div at hdiv ⊢
      generalize ((b % a : Nat) : Int) = r_mod at hdiv ⊢
      calc
        (a : Int) * (v - q_div * u) + (b : Int) * u
          = (a : Int) * v - (a : Int) * (q_div * u) + ((a : Int) * q_div + r_mod) * u := by rw [Int.mul_sub, ← hdiv]
        _ = (a : Int) * v - ((a : Int) * q_div) * u + (((a : Int) * q_div) * u + r_mod * u) := by
              rw [← Int.mul_assoc (a : Int) q_div u, Int.add_mul]
        _ = r_mod * u + (a : Int) * v := by omega

def fqZero {q : Nat} (hq : IsPrimeMod q) : Fin q := ⟨0, by have := hq.1; omega⟩
def fqOne {q : Nat} (hq : IsPrimeMod q) : Fin q := ⟨1, by have := hq.1; omega⟩
def fqAdd {q : Nat} (hq : IsPrimeMod q) (a b : Fin q) : Fin q :=
  ⟨(a.val + b.val) % q, Nat.mod_lt _ (by have := hq.1; omega)⟩
def fqSub {q : Nat} (hq : IsPrimeMod q) (a b : Fin q) : Fin q :=
  ⟨(a.val + q - b.val) % q, Nat.mod_lt _ (by have := hq.1; omega)⟩
def fqNeg {q : Nat} (hq : IsPrimeMod q) (a : Fin q) : Fin q :=
  ⟨(q - a.val) % q, Nat.mod_lt _ (by have := hq.1; omega)⟩
def fqMul {q : Nat} (hq : IsPrimeMod q) (a b : Fin q) : Fin q :=
  ⟨(a.val * b.val) % q, Nat.mod_lt _ (by have := hq.1; omega)⟩
def fqInv {q : Nat} (hq : IsPrimeMod q) (a : Fin q) : Fin q :=
  if a.val = 0 then fqZero hq
  else ⟨((extGcdQuorum a.val q).1 % (q : Int)).toNat, by
    have hp0 : (0 : Int) < (q : Int) := by have := hq.1; omega
    have hnn : 0 ≤ (extGcdQuorum a.val q).1 % (q : Int) := Int.emod_nonneg _ (by omega)
    have hlt : (extGcdQuorum a.val q).1 % (q : Int) < (q : Int) := Int.emod_lt_of_pos _ hp0
    omega⟩

private theorem fq_mod_neg_from_sum {q x y : Nat} (_hq : 0 < q) (hx : x < q) (hy : y < q)
    (hsum : (x + y) % q = 0) : x = (q - y) % q := by
  by_cases hy0 : y = 0
  · subst hy0; rw [Nat.add_zero, Nat.mod_eq_of_lt hx] at hsum; rw [hsum, Nat.sub_zero, Nat.mod_self]
  · have hlt : x + y < 2 * q := by omega
    have hdiv := Nat.div_add_mod (x + y) q
    rw [hsum, Nat.add_zero] at hdiv
    rcases hqdiv : (x + y) / q with _ | _ | q'
    · rw [hqdiv, Nat.mul_zero] at hdiv; omega
    · rw [hqdiv, Nat.mul_one] at hdiv; rw [show x = q - y by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [hqdiv, Nat.mul_succ, Nat.mul_succ] at hdiv
      omega

private theorem fq_mul_eq_zero {q : Nat} (hq : IsPrimeMod q) {a b : Fin q}
    (h : fqMul hq a b = fqZero hq) : a = fqZero hq ∨ b = fqZero hq := by
  have hval : (a.val * b.val) % q = 0 := congrArg Fin.val h
  by_cases ha0 : a.val = 0
  · exact Or.inl (Fin.ext ha0)
  · right
    have haPos : 0 < a.val := Nat.pos_of_ne_zero ha0
    have hcop : Nat.Coprime a.val q := by
      rcases hq.2 (Nat.gcd a.val q) (Nat.gcd_dvd_right a.val q) with h1 | hq_eq
      · exact h1
      · have := Nat.le_of_dvd haPos (Nat.gcd_dvd_left a.val q); have := a.isLt; omega
    have hdvd_b : q ∣ b.val := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hval)
    by_cases hb0 : b.val = 0
    · exact Fin.ext hb0
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd_b; have := b.isLt; omega

private theorem fq_mul_inv_cancel {q : Nat} (hq : IsPrimeMod q) {a : Fin q}
    (ha : a ≠ fqZero hq) : fqMul hq a (fqInv hq a) = fqOne hq := by
  have ha0 : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
  have haPos : 0 < a.val := Nat.pos_of_ne_zero ha0
  apply Fin.ext
  dsimp only [fqMul, fqInv, fqOne]
  rw [ite_eq_right ha0]
  dsimp only
  have hg : Nat.gcd a.val q = 1 := by
    rcases hq.2 (Nat.gcd a.val q) (Nat.gcd_dvd_right a.val q) with h1 | hq_eq
    · exact h1
    · have := Nat.le_of_dvd haPos (Nat.gcd_dvd_left a.val q); have := a.isLt; omega
  have hbez := extGcdQuorum_bezout a.val q
  rw [hg] at hbez
  generalize (extGcdQuorum a.val q).1 = x at hbez ⊢
  generalize (extGcdQuorum a.val q).2 = y at hbez
  have hp_int : (1 : Int) < (q : Int) := by have := hq.1; omega
  have hnn : 0 ≤ x % (q : Int) := Int.emod_nonneg x (by omega)
  have htoNat : (((x % (q : Int)).toNat : Nat) : Int) = x % (q : Int) := Int.toNat_of_nonneg hnn
  have hmod_int : (((a.val * (x % (q : Int)).toNat) % q : Nat) : Int) = 1 := by
    rw [Int.natCast_emod, Int.natCast_mul, htoNat]
    have hx_decomp : x % (q : Int) = x - (q : Int) * (x / (q : Int)) := by rw [Int.emod_def]
    have hprod : (a.val : Int) * (x % (q : Int)) =
        1 + (-(y + (a.val : Int) * (x / (q : Int)))) * (q : Int) := by
      rw [hx_decomp, Int.mul_sub]
      have hm1 : (a.val : Int) * ((q : Int) * (x / (q : Int))) =
          (a.val : Int) * (x / (q : Int)) * (q : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm (a.val : Int) (q : Int), Int.mul_assoc, Int.mul_comm (q : Int) _]
      have hm2 : (-(y + (a.val : Int) * (x / (q : Int)))) * (q : Int) =
          -((q : Int) * y + (a.val : Int) * (x / (q : Int)) * (q : Int)) := by
        rw [Int.neg_mul, Int.add_mul, Int.mul_comm y (q : Int)]
      omega
    rw [hprod, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) hp_int
  omega

/-- Horner polynomial evaluation over `Fin q`. -/
def fqEval {q : Nat} (hq : IsPrimeMod q) : List (Fin q) → Fin q → Fin q
  | [], _ => fqZero hq
  | c :: cs, z => fqAdd hq c (fqMul hq z (fqEval hq cs z))

def fqCoeffAt {q : Nat} (hq : IsPrimeMod q) : List (Fin q) → Nat → Fin q
  | [], _ => fqZero hq
  | c :: _, 0 => c
  | _ :: cs, k + 1 => fqCoeffAt hq cs k

def fqPolyAdd {q : Nat} (hq : IsPrimeMod q) : List (Fin q) → List (Fin q) → List (Fin q)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => fqAdd hq x y :: fqPolyAdd hq xs ys

def fqPolySub {q : Nat} (hq : IsPrimeMod q) : List (Fin q) → List (Fin q) → List (Fin q)
  | [], [] => []
  | x :: xs, [] => x :: xs
  | [], y :: ys => fqNeg hq y :: fqPolySub hq [] ys
  | x :: xs, y :: ys => fqSub hq x y :: fqPolySub hq xs ys

def fqPolyScale {q : Nat} (hq : IsPrimeMod q) (r : Fin q) : List (Fin q) → List (Fin q)
  | [] => []
  | c :: cs => fqMul hq r c :: fqPolyScale hq r cs

def fqMulByLinear {q : Nat} (hq : IsPrimeMod q) (r : Fin q) (p : List (Fin q)) : List (Fin q) :=
  fqPolyAdd hq (fqPolyScale hq (fqNeg hq r) p) (fqZero hq :: p)

def fqQuotLinear {q : Nat} (hq : IsPrimeMod q) : List (Fin q) → Fin q → List (Fin q)
  | [], _ => []
  | _ :: cs, r => fqPolyAdd hq cs (fqPolyScale hq r (fqQuotLinear hq cs r))

def fqVanishPoly {q : Nat} (hq : IsPrimeMod q) : List (Fin q) → List (Fin q)
  | [] => [fqOne hq]
  | β :: rest => fqMulByLinear hq β (fqVanishPoly hq rest)

def fqVecToList {q : Nat} : {n : Nat} → (Fin n → Fin q) → List (Fin q)
  | 0, _ => []
  | n + 1, v => v ⟨0, Nat.zero_lt_succ n⟩ :: fqVecToList (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem fq_add_assoc {q : Nat} (hq : IsPrimeMod q) (a b c : Fin q) :
    fqAdd hq (fqAdd hq a b) c = fqAdd hq a (fqAdd hq b c) :=
  Fin.ext (by dsimp [fqAdd]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

private theorem fq_add_comm {q : Nat} (hq : IsPrimeMod q) (a b : Fin q) :
    fqAdd hq a b = fqAdd hq b a := Fin.ext (by dsimp [fqAdd]; rw [Nat.add_comm])

private theorem fq_add_zero {q : Nat} (hq : IsPrimeMod q) (a : Fin q) :
    fqAdd hq a (fqZero hq) = a := Fin.ext (by dsimp [fqAdd, fqZero]; exact Nat.mod_eq_of_lt a.isLt)

private theorem fq_zero_add {q : Nat} (hq : IsPrimeMod q) (a : Fin q) :
    fqAdd hq (fqZero hq) a = a := Fin.ext (by dsimp [fqAdd, fqZero]; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])

private theorem fq_add_neg {q : Nat} (hq : IsPrimeMod q) (a : Fin q) :
    fqAdd hq a (fqNeg hq a) = fqZero hq := Fin.ext (by
  dsimp [fqAdd, fqNeg, fqZero]
  have ha := a.isLt
  rw [Nat.add_mod a.val ((q - a.val) % q) q, Nat.mod_mod, ← Nat.add_mod, show a.val + (q - a.val) = q by omega, Nat.mod_self])

private theorem fq_sub_eq_add_neg {q : Nat} (hq : IsPrimeMod q) (a b : Fin q) :
    fqSub hq a b = fqAdd hq a (fqNeg hq b) := Fin.ext (by
  dsimp [fqSub, fqAdd, fqNeg]
  have hb := b.isLt
  rw [show a.val + q - b.val = a.val + (q - b.val) by omega,
      Nat.add_mod a.val ((q - b.val) % q) q, Nat.mod_mod, ← Nat.add_mod])

private theorem fq_mul_assoc {q : Nat} (hq : IsPrimeMod q) (a b c : Fin q) :
    fqMul hq (fqMul hq a b) c = fqMul hq a (fqMul hq b c) :=
  Fin.ext (by dsimp [fqMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])

private theorem fq_mul_comm {q : Nat} (hq : IsPrimeMod q) (a b : Fin q) :
    fqMul hq a b = fqMul hq b a := Fin.ext (by dsimp [fqMul]; rw [Nat.mul_comm])

private theorem fq_mul_one {q : Nat} (hq : IsPrimeMod q) (a : Fin q) :
    fqMul hq a (fqOne hq) = a := Fin.ext (by dsimp [fqMul, fqOne]; simp [Nat.mod_eq_of_lt a.isLt])

private theorem fq_mul_zero {q : Nat} (hq : IsPrimeMod q) (a : Fin q) :
    fqMul hq a (fqZero hq) = fqZero hq := Fin.ext (by simp [fqMul, fqZero])

private theorem fq_zero_mul {q : Nat} (hq : IsPrimeMod q) (a : Fin q) :
    fqMul hq (fqZero hq) a = fqZero hq := Fin.ext (by simp [fqMul, fqZero])

private theorem fq_mul_add {q : Nat} (hq : IsPrimeMod q) (a b c : Fin q) :
    fqMul hq a (fqAdd hq b c) = fqAdd hq (fqMul hq a b) (fqMul hq a c) :=
  Fin.ext (by dsimp [fqMul, fqAdd]; rw [Nat.mul_mod a.val ((b.val + c.val) % q) q, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod])

private theorem fq_add_mul {q : Nat} (hq : IsPrimeMod q) (a b c : Fin q) :
    fqMul hq (fqAdd hq a b) c = fqAdd hq (fqMul hq a c) (fqMul hq b c) :=
  Fin.ext (by dsimp [fqMul, fqAdd]; rw [Nat.mul_mod ((a.val + b.val) % q) c.val q, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod])

private theorem fq_mul_neg {q : Nat} (hq : IsPrimeMod q) (a b : Fin q) :
    fqMul hq a (fqNeg hq b) = fqNeg hq (fqMul hq a b) := Fin.ext (by
  dsimp [fqMul, fqNeg]
  have hp0 : 0 < q := by have := hq.1; omega
  have hb := b.isLt
  apply fq_mod_neg_from_sum hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
  rw [Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.add_mod (a.val * ((q - b.val) % q)) (a.val * b.val) q,
      Nat.mul_mod a.val ((q - b.val) % q) q, Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.add_mod, ← Nat.mul_add, show q - b.val + b.val = q by omega, Nat.mul_mod_left])

private theorem fq_neg_mul {q : Nat} (hq : IsPrimeMod q) (a b : Fin q) :
    fqMul hq (fqNeg hq a) b = fqNeg hq (fqMul hq a b) := by
  rw [fq_mul_comm, fq_mul_neg, fq_mul_comm]

private theorem fq_sub_eq_zero {q : Nat} (hq : IsPrimeMod q) {a b : Fin q}
    (h : fqSub hq a b = fqZero hq) : a = b := by
  rw [fq_sub_eq_add_neg] at h
  calc
    a = fqAdd hq a (fqZero hq) := (fq_add_zero hq a).symm
    _ = fqAdd hq a (fqAdd hq (fqNeg hq b) b) := by rw [fq_add_comm hq (fqNeg hq b) b, fq_add_neg]
    _ = fqAdd hq (fqAdd hq a (fqNeg hq b)) b := (fq_add_assoc hq _ _ _).symm
    _ = b := by rw [h, fq_zero_add]

private theorem fqEval_add {q : Nat} (hq : IsPrimeMod q) (p r : List (Fin q)) (z : Fin q) :
    fqEval hq (fqPolyAdd hq p r) z = fqAdd hq (fqEval hq p z) (fqEval hq r z) := by
  induction p generalizing r with
  | nil => simp [fqPolyAdd, fqEval, fq_zero_add]
  | cons a as ih =>
    cases r with
    | nil => simp [fqPolyAdd, fqEval, fq_add_zero]
    | cons b bs =>
      simp only [fqPolyAdd, fqEval, ih, fq_mul_add]
      calc
        fqAdd hq (fqAdd hq a b) (fqAdd hq (fqMul hq z (fqEval hq as z)) (fqMul hq z (fqEval hq bs z)))
          = fqAdd hq a (fqAdd hq b (fqAdd hq (fqMul hq z (fqEval hq as z)) (fqMul hq z (fqEval hq bs z)))) := fq_add_assoc hq _ _ _
        _ = fqAdd hq a (fqAdd hq (fqMul hq z (fqEval hq as z)) (fqAdd hq b (fqMul hq z (fqEval hq bs z)))) := by
              rw [← fq_add_assoc hq b, fq_add_comm hq b _, fq_add_assoc]
        _ = fqAdd hq (fqAdd hq a (fqMul hq z (fqEval hq as z))) (fqAdd hq b (fqMul hq z (fqEval hq bs z))) := (fq_add_assoc hq _ _ _).symm

private theorem fqEval_scale {q : Nat} (hq : IsPrimeMod q) (r : Fin q) (p : List (Fin q)) (z : Fin q) :
    fqEval hq (fqPolyScale hq r p) z = fqMul hq r (fqEval hq p z) := by
  induction p with
  | nil => simp [fqPolyScale, fqEval, fq_mul_zero]
  | cons c cs ih =>
    simp only [fqPolyScale, fqEval, ih, fq_mul_add]
    rw [← fq_mul_assoc hq z r _, fq_mul_comm hq z r, fq_mul_assoc]

private theorem fqEval_mulByLinear {q : Nat} (hq : IsPrimeMod q) (r : Fin q) (p : List (Fin q)) (z : Fin q) :
    fqEval hq (fqMulByLinear hq r p) z = fqMul hq (fqSub hq z r) (fqEval hq p z) := by
  unfold fqMulByLinear
  rw [fqEval_add, fqEval_scale]
  simp only [fqEval, fq_zero_add]
  rw [fq_sub_eq_add_neg, fq_add_mul, fq_neg_mul, fq_add_comm]

private theorem fqVanishPoly_vanishes {q : Nat} (hq : IsPrimeMod q) (pts : List (Fin q)) (z : Fin q) (hz : z ∈ pts) :
    fqEval hq (fqVanishPoly hq pts) z = fqZero hq := by
  induction pts with
  | nil => cases hz
  | cons β rest ih =>
    simp only [fqVanishPoly, fqEval_mulByLinear]
    rcases List.mem_cons.mp hz with rfl | hmem
    · rw [fq_sub_eq_add_neg, fq_add_neg, fq_zero_mul]
    · rw [ih hmem, fq_mul_zero]

private theorem fqVanishPoly_len {q : Nat} (hq : IsPrimeMod q) (pts : List (Fin q)) :
    (fqVanishPoly hq pts).length = pts.length + 1 := by
  have hAddLen : ∀ a b : List (Fin q), (fqPolyAdd hq a b).length = max a.length b.length := by
    intro a
    induction a with
    | nil => intro b; simp [fqPolyAdd]
    | cons x xs iha =>
      intro b; cases b with
      | nil => simp [fqPolyAdd]
      | cons y ys => simp [fqPolyAdd, iha, Nat.succ_max_succ]
  have hScaleLen : ∀ (r : Fin q) (a : List (Fin q)), (fqPolyScale hq r a).length = a.length := by
    intro r a; induction a with | nil => rfl | cons _ _ ih => simp [fqPolyScale, ih]
  induction pts with
  | nil => rfl
  | cons β rest ih =>
    simp only [fqVanishPoly, fqMulByLinear, hAddLen, hScaleLen, List.length_cons, ih]
    omega

private theorem fqVanishPoly_eval_zero_nz {q : Nat} (hq : IsPrimeMod q) (pts : List (Fin q))
    (hnz : ∀ β ∈ pts, β ≠ fqZero hq) :
    fqEval hq (fqVanishPoly hq pts) (fqZero hq) ≠ fqZero hq := by
  induction pts with
  | nil =>
    simp only [fqVanishPoly, fqEval, fq_mul_zero, fq_add_zero]
    intro h0; have := congrArg Fin.val h0; dsimp [fqOne, fqZero] at this; omega
  | cons β rest ih =>
    simp only [fqVanishPoly, fqEval_mulByLinear, fq_sub_eq_add_neg, fq_zero_add]
    intro hmul
    rcases fq_mul_eq_zero hq hmul with hneg | hrest
    · apply hnz β List.mem_cons_self
      have h1 := fq_add_neg hq β
      rw [hneg, fq_add_zero] at h1
      exact h1
    · exact ih (fun x hx => hnz x (List.mem_cons_of_mem β hx)) hrest

/-- Degree-`≤ t` Shamir sharing `s(X) = s + a_0 X + ... + a_{t-1} X^t` over `𝔽_q`. -/
def shamirShareEval {q t : Nat} (hq : IsPrimeMod q) (s : Fin q) (a : Fin t → Fin q) (z : Fin q) : Fin q :=
  fqEval hq (s :: fqVecToList a) z

/-- Explicit degree-`≤ t` polynomial shift `Δ(X)` in `enclave_quorum.rs::retarget`. -/
def shamirRetargetDelta {q m : Nat} (hq : IsPrimeMod q) (α : Fin m → Fin q) (s₀ s₁ : Fin q) : List (Fin q) :=
  let V := fqVanishPoly hq (fqVecToList α)
  fqPolyScale hq (fqSub hq s₁ s₀) (fqPolyScale hq (fqInv hq (fqEval hq V (fqZero hq))) V)

def shamirRetargetRand {q t m : Nat} (hq : IsPrimeMod q) (_hm : m ≤ t)
    (α : Fin m → Fin q) (s₀ s₁ : Fin q) (a : Fin t → Fin q) : Fin t → Fin q :=
  let Δ := shamirRetargetDelta hq α s₀ s₁
  fun j => fqAdd hq (a j) (fqCoeffAt hq Δ (j.val + 1))

private theorem fqVecToList_len {q n : Nat} (v : Fin n → Fin q) : (fqVecToList v).length = n := by
  induction n with | zero => rfl | succ n ih => simp [fqVecToList, ih]

private theorem fqMem_vecToList_exists {q n : Nat} (v : Fin n → Fin q) (z : Fin q) (hz : z ∈ fqVecToList v) :
    ∃ j : Fin n, v j = z := by
  induction n with
  | zero => cases hz
  | succ n ih =>
    rcases List.mem_cons.mp hz with rfl | htail
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
    · rcases ih (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) htail with ⟨i, hi⟩
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

private theorem fqMem_vecToList_self {q n : Nat} (v : Fin n → Fin q) (j : Fin n) : v j ∈ fqVecToList v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases hj : j.val with
    | zero =>
      have heq : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hj
      rw [heq]
      exact List.mem_cons_self
    | succ k =>
      have hk : k < n := by have := j.isLt; omega
      have heq : j = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext hj
      rw [heq]
      exact List.mem_cons_of_mem _ (ih (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨k, hk⟩)

private theorem fqEval_vecToList_of_len_le {q T : Nat} (hq : IsPrimeMod q) (p : List (Fin q))
    (hp : p.length ≤ T) (z : Fin q) :
    fqEval hq (fqVecToList (fun t : Fin T => fqCoeffAt hq p t.val)) z = fqEval hq p z := by
  induction T generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | succ T ih =>
    cases p with
    | nil =>
      simp only [fqVecToList, fqCoeffAt, fqEval]
      have h0 : fqEval hq (fqVecToList (fun _ : Fin T => fqZero hq)) z = fqZero hq := by
        simpa [fqCoeffAt, fqEval] using ih [] (Nat.zero_le T)
      rw [h0, fq_mul_zero, fq_add_zero]
    | cons c cs =>
      simp only [List.length_cons] at hp
      simp only [fqVecToList, fqCoeffAt, fqEval]
      rw [ih cs (by omega)]

private theorem fqEval_vecToList_add {q n : Nat} (hq : IsPrimeMod q) (u v : Fin n → Fin q) (z : Fin q) :
    fqEval hq (fqVecToList (fun t => fqAdd hq (u t) (v t))) z =
      fqAdd hq (fqEval hq (fqVecToList u) z) (fqEval hq (fqVecToList v) z) := by
  induction n with
  | zero => simp [fqVecToList, fqEval, fq_add_zero]
  | succ n ih =>
    simp only [fqVecToList, fqEval, ih, fq_mul_add]
    generalize u ⟨0, Nat.zero_lt_succ n⟩ = a
    generalize v ⟨0, Nat.zero_lt_succ n⟩ = b
    generalize fqEval hq (fqVecToList (fun i : Fin n => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) z = Eu
    generalize fqEval hq (fqVecToList (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) z = Ev
    calc
      fqAdd hq (fqAdd hq a b) (fqAdd hq (fqMul hq z Eu) (fqMul hq z Ev))
        = fqAdd hq a (fqAdd hq b (fqAdd hq (fqMul hq z Eu) (fqMul hq z Ev))) := fq_add_assoc hq _ _ _
      _ = fqAdd hq a (fqAdd hq (fqMul hq z Eu) (fqAdd hq b (fqMul hq z Ev))) := by
            rw [← fq_add_assoc hq b, fq_add_comm hq b _, fq_add_assoc]
      _ = fqAdd hq (fqAdd hq a (fqMul hq z Eu)) (fqAdd hq b (fqMul hq z Ev)) := (fq_add_assoc hq _ _ _).symm

/-- Shamir `retarget` privacy over `𝔽_q` for any `m ≤ t` corrupted shards. -/
theorem shamir_retarget_privacy_fq {q t m : Nat} (hq : IsPrimeMod q) (hm : m ≤ t)
    (α : Fin m → Fin q) (hα_nz : ∀ k : Fin m, α k ≠ fqZero hq)
    (s₀ s₁ : Fin q) :
    let Δ := shamirRetargetDelta hq α s₀ s₁
    let fwd := shamirRetargetRand hq hm α s₀ s₁
    let bwd := shamirRetargetRand hq hm α s₁ s₀
    Δ.length ≤ t + 1 ∧
    fqEval hq Δ (fqZero hq) = fqSub hq s₁ s₀ ∧
    (∀ k : Fin m, fqEval hq Δ (α k) = fqZero hq) ∧
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ (a : Fin t → Fin q) (k : Fin m),
      shamirShareEval hq s₁ (fwd a) (α k) = shamirShareEval hq s₀ a (α k)) := by
  intro Δ fwd bwd
  let V := fqVanishPoly hq (fqVecToList α)
  have hv_nz : fqEval hq V (fqZero hq) ≠ fqZero hq := by
    apply fqVanishPoly_eval_zero_nz hq
    intro β hβ
    rcases fqMem_vecToList_exists α β hβ with ⟨k, rfl⟩
    exact hα_nz k
  have hScaleLen : ∀ (r : Fin q) (l : List (Fin q)), (fqPolyScale hq r l).length = l.length := by
    intro r l; induction l with | nil => rfl | cons _ _ ih => simp [fqPolyScale, ih]
  have hScaleCoeff : ∀ (r : Fin q) (l : List (Fin q)) (j : Nat),
      fqCoeffAt hq (fqPolyScale hq r l) j = fqMul hq r (fqCoeffAt hq l j) := by
    intro r l; induction l with
    | nil => intro j; simp [fqPolyScale, fqCoeffAt, fq_mul_zero]
    | cons _ _ ih => intro j; cases j with | zero => rfl | succ j' => exact ih j'
  have hLen : Δ.length ≤ t + 1 := by
    dsimp only [Δ, shamirRetargetDelta]
    rw [hScaleLen, hScaleLen, fqVanishPoly_len, fqVecToList_len]
    omega
  have hZero : fqEval hq Δ (fqZero hq) = fqSub hq s₁ s₀ := by
    dsimp only [Δ, shamirRetargetDelta]
    rw [fqEval_scale, fqEval_scale, fq_mul_comm hq (fqInv hq _) _,
        fq_mul_inv_cancel hq hv_nz, fq_mul_one]
  have hVanish : ∀ k : Fin m, fqEval hq Δ (α k) = fqZero hq := by
    intro k
    dsimp only [Δ, shamirRetargetDelta]
    rw [fqEval_scale, fqEval_scale,
        fqVanishPoly_vanishes hq (fqVecToList α) (α k) (fqMem_vecToList_self α k),
        fq_mul_zero, fq_mul_zero]
  have hSubCancel : ∀ u v : Fin q, fqAdd hq (fqSub hq u v) (fqSub hq v u) = fqZero hq := by
    intro u v
    rw [fq_sub_eq_add_neg, fq_sub_eq_add_neg]
    calc
      fqAdd hq (fqAdd hq u (fqNeg hq v)) (fqAdd hq v (fqNeg hq u))
        = fqAdd hq u (fqAdd hq (fqAdd hq (fqNeg hq v) v) (fqNeg hq u)) := by simp only [fq_add_assoc]
      _ = fqZero hq := by rw [fq_add_comm hq (fqNeg hq v) v, fq_add_neg, fq_zero_add, fq_add_neg]
  have hCancelShift : ∀ j : Nat,
      fqAdd hq (fqCoeffAt hq (shamirRetargetDelta hq α s₀ s₁) j)
               (fqCoeffAt hq (shamirRetargetDelta hq α s₁ s₀) j) = fqZero hq := by
    intro j
    dsimp only [shamirRetargetDelta]
    rw [hScaleCoeff, hScaleCoeff, hScaleCoeff, hScaleCoeff, ← fq_add_mul, hSubCancel s₁ s₀, fq_zero_mul]
  refine ⟨hLen, hZero, hVanish, ?_, ?_, ?_⟩
  · intro a; funext j; simp only [fwd, bwd, shamirRetargetRand, fq_add_assoc, hCancelShift (j.val + 1), fq_add_zero]
  · intro a'; funext j
    simp only [fwd, bwd, shamirRetargetRand, fq_add_assoc]
    rw [fq_add_comm hq (fqCoeffAt hq (shamirRetargetDelta hq α s₁ s₀) _) _, hCancelShift (j.val + 1), fq_add_zero]
  · intro a k
    let δa : Fin t → Fin q := fun j => fqCoeffAt hq Δ (j.val + 1)
    have hCoeff0 : fqCoeffAt hq Δ 0 = fqSub hq s₁ s₀ := by
      have hc0 : fqEval hq Δ (fqZero hq) = fqCoeffAt hq Δ 0 := by
        cases Δ with | nil => rfl | cons c cs => simp [fqEval, fqCoeffAt, fq_zero_mul, fq_add_zero]
      rw [← hc0, hZero]
    have hEvalAtK : fqEval hq (fqSub hq s₁ s₀ :: fqVecToList δa) (α k) = fqZero hq := by
      have hListEq : (fqSub hq s₁ s₀ :: fqVecToList δa) =
          fqVecToList (fun i : Fin (t + 1) => fqCoeffAt hq Δ i.val) := by
        simp only [fqVecToList, hCoeff0]; rfl
      rw [hListEq, fqEval_vecToList_of_len_le hq Δ hLen (α k), hVanish k]
    unfold shamirShareEval fwd shamirRetargetRand
    simp only [fqEval] at hEvalAtK ⊢
    rw [fqEval_vecToList_add, fq_mul_add]
    generalize fqEval hq (fqVecToList a) (α k) = Ea
    generalize fqMul hq (α k) (fqEval hq (fqVecToList δa) (α k)) = Eδ at hEvalAtK ⊢
    have hEδ : Eδ = fqSub hq s₀ s₁ := by
      calc
        Eδ = fqAdd hq (fqZero hq) Eδ := (fq_zero_add hq Eδ).symm
        _ = fqAdd hq (fqAdd hq (fqSub hq s₀ s₁) (fqSub hq s₁ s₀)) Eδ := by rw [hSubCancel s₀ s₁]
        _ = fqAdd hq (fqSub hq s₀ s₁) (fqAdd hq (fqSub hq s₁ s₀) Eδ) := fq_add_assoc hq _ _ _
        _ = fqSub hq s₀ s₁ := by rw [hEvalAtK, fq_add_zero]
    rw [hEδ, fq_sub_eq_add_neg]
    calc
      fqAdd hq s₁ (fqAdd hq (fqMul hq (α k) Ea) (fqAdd hq s₀ (fqNeg hq s₁)))
        = fqAdd hq (fqAdd hq s₁ (fqAdd hq s₀ (fqNeg hq s₁))) (fqMul hq (α k) Ea) := by
            rw [fq_add_comm hq (fqMul hq (α k) Ea) _, ← fq_add_assoc]
      _ = fqAdd hq (fqAdd hq s₀ (fqAdd hq s₁ (fqNeg hq s₁))) (fqMul hq (α k) Ea) := by
            rw [← fq_add_assoc hq s₁ s₀ (fqNeg hq s₁), fq_add_comm hq s₁ s₀, fq_add_assoc hq s₀ s₁ (fqNeg hq s₁)]
      _ = fqAdd hq s₀ (fqMul hq (α k) Ea) := by rw [fq_add_neg, fq_add_zero]

/-- `(silicon, operator)` failure domain matching `enclave_quorum.rs::ShardDomain`. -/
structure FailureDomain where
  vendor : Vendor
  operator : Nat
  deriving DecidableEq, Repr

def failureDomainCount {N : Nat} (domOf : Fin N → FailureDomain) (dom : FailureDomain) : Nat :=
  ((List.finRange N).filter (fun i => decide (domOf i = dom))).length

def siliconCount {N : Nat} (domOf : Fin N → FailureDomain) (v : Vendor) : Nat :=
  ((List.finRange N).filter (fun i => decide ((domOf i).vendor = v))).length

def exposedByDomainAndExtra {N : Nat} (domOf : Fin N → FailureDomain)
    (brokenDom : FailureDomain) (extra : List (Fin N)) : List (Fin N) :=
  (List.finRange N).filter (fun i => decide (domOf i = brokenDom ∨ i ∈ extra))

private theorem perm_extract_eq {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hm : a ∈ l) : l.Perm (a :: l.erase a) := by
  induction l with
  | nil => cases hm
  | cons b bs ih =>
    by_cases he : b = a
    · subst b; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (fun h => he (eq_of_beq h))]
      exact ((ih ((List.mem_cons.mp hm).resolve_left (Ne.symm he))).cons b).trans (.swap a b _)

private theorem nodup_subset_len_le_eq {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha := hsub a List.mem_cons_self
    have hperm := perm_extract_eq ha
    have hlen_er : (l₂.erase a).length = l₂.length - 1 := by
      have := hperm.length_eq; simp only [List.length_cons] at this; omega
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    have hle := nodup_subset_len_le_eq as (l₂.erase a) hnd.2 (fun z hz => by
      have hz2 := hsub z (List.mem_cons_of_mem a hz)
      have hne : z ≠ a := fun heq => by subst heq; exact hnd.1 hz
      simpa [hne] using (hperm.mem_iff (a := z)).mp hz2)
    simp only [List.length_cons]; omega

private theorem filter_or_len_le_eq {α : Type} (l : List α) (p1 p2 : α → Bool) :
    (l.filter (fun x => p1 x || p2 x)).length ≤ (l.filter p1).length + (l.filter p2).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp1 : p1 x <;> cases hp2 : p2 x <;> simp_all <;> omega

/-- **Shipped `(silicon, operator)` Failure-Domain Diversity Theorem (`vendor_operator_domain_cap_survives_full_break`):**
    When `max_per_domain ≤ d` (`∀ dom, failureDomainCount domOf dom ≤ d`) and `d ≤ t`, breaking an
    entire `(silicon, operator)` domain `brokenDom` plus up to `t - d` additional shards `extra`
    (`extra.length ≤ t - d`) corrupts `≤ t` shares AND induces an **exact two-sided `retarget`
    bijection** on Shamir randomness `Fin t → Fin q` between any two secrets `s₀, s₁`, leaving
    every corrupted shard's share unchanged (zero information about `s` is revealed!). -/
theorem vendor_operator_domain_cap_survives_full_break
    {q N t d : Nat} (hq : IsPrimeMod q) (hdt : d ≤ t)
    (domOf : Fin N → FailureDomain)
    (hDomainCap : ∀ dom : FailureDomain, failureDomainCount domOf dom ≤ d)
    (α : Fin N → Fin q) (hα_nz : ∀ i : Fin N, α i ≠ fqZero hq)
    (brokenDom : FailureDomain)
    (extra : List (Fin N)) (hExtra : extra.length ≤ t - d)
    (s₀ s₁ : Fin q) :
    let exposed := exposedByDomainAndExtra domOf brokenDom extra
    exposed.length ≤ t ∧
    ∃ (fwd bwd : (Fin t → Fin q) → (Fin t → Fin q)),
      Function.LeftInverse bwd fwd ∧
      Function.RightInverse bwd fwd ∧
      (∀ (a : Fin t → Fin q) (i : Fin N),
        (domOf i = brokenDom ∨ i ∈ extra) →
        shamirShareEval hq s₁ (fwd a) (α i) = shamirShareEval hq s₀ a (α i)) := by
  intro exposed
  have hexp_le : exposed.length ≤ t := by
    dsimp only [exposed, exposedByDomainAndExtra]
    have hcongr : (List.finRange N).filter (fun i => decide (domOf i = brokenDom ∨ i ∈ extra)) =
        (List.finRange N).filter (fun i => decide (domOf i = brokenDom) || decide (i ∈ extra)) := by
      apply List.filter_congr
      intro i _
      by_cases hA : domOf i = brokenDom <;> by_cases hB : i ∈ extra <;> simp [hA, hB]
    have h1 := filter_or_len_le_eq (List.finRange N) (fun i => decide (domOf i = brokenDom)) (fun i => decide (i ∈ extra))
    rw [← hcongr] at h1
    have hDomLe : ((List.finRange N).filter (fun i => decide (domOf i = brokenDom))).length ≤ d := hDomainCap brokenDom
    have hExtLe : ((List.finRange N).filter (fun i => decide (i ∈ extra))).length ≤ extra.length :=
      nodup_subset_len_le_eq _ extra ((List.nodup_finRange N).filter _) (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2)
    omega
  let m := exposed.length
  let α_exp : Fin m → Fin q := fun k => α (exposed[k.val])
  have hα_exp_nz : ∀ k : Fin m, α_exp k ≠ fqZero hq := fun k => hα_nz (exposed[k.val])
  rcases shamir_retarget_privacy_fq hq hexp_le α_exp hα_exp_nz s₀ s₁ with ⟨_, _, _, hL, hR, hView⟩
  refine ⟨hexp_le, shamirRetargetRand hq hexp_le α_exp s₀ s₁, shamirRetargetRand hq hexp_le α_exp s₁ s₀, hL, hR, ?_⟩
  intro a i hCorrupt
  have hiMem : i ∈ exposed :=
    List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hCorrupt⟩
  rcases List.getElem_of_mem hiMem with ⟨k, hk, hget⟩
  have hViewK := hView a ⟨k, hk⟩
  dsimp only [α_exp] at hViewK
  rwa [hget] at hViewK

/-- Silicon-wide break safety (`QuorumConfig::silicon_break_safe`): when `max_per_silicon ≤ t`,
    breaking an entire hardware vendor (`amdSevSnp`, `intelTdx`, or `awsNitro`) leaves `s` information-theoretically hidden! -/
theorem silicon_cap_survives_full_vendor_break
    {q N t : Nat} (hq : IsPrimeMod q)
    (domOf : Fin N → FailureDomain)
    (hSiliconCap : ∀ v : Vendor, siliconCount domOf v ≤ t)
    (α : Fin N → Fin q) (hα_nz : ∀ i : Fin N, α i ≠ fqZero hq)
    (brokenVendor : Vendor)
    (s₀ s₁ : Fin q) :
    let exposed := (List.finRange N).filter (fun i => decide ((domOf i).vendor = brokenVendor))
    exposed.length ≤ t ∧
    ∃ (fwd bwd : (Fin t → Fin q) → (Fin t → Fin q)),
      Function.LeftInverse bwd fwd ∧
      Function.RightInverse bwd fwd ∧
      (∀ (a : Fin t → Fin q) (i : Fin N),
        (domOf i).vendor = brokenVendor →
        shamirShareEval hq s₁ (fwd a) (α i) = shamirShareEval hq s₀ a (α i)) := by
  intro exposed
  have hexp_le : exposed.length ≤ t := hSiliconCap brokenVendor
  let m := exposed.length
  let α_exp : Fin m → Fin q := fun k => α (exposed[k.val])
  have hα_exp_nz : ∀ k : Fin m, α_exp k ≠ fqZero hq := fun k => hα_nz (exposed[k.val])
  rcases shamir_retarget_privacy_fq hq hexp_le α_exp hα_exp_nz s₀ s₁ with ⟨_, _, _, hL, hR, hView⟩
  refine ⟨hexp_le, shamirRetargetRand hq hexp_le α_exp s₀ s₁, shamirRetargetRand hq hexp_le α_exp s₁ s₀, hL, hR, ?_⟩
  intro a i hBroken
  have hiMem : i ∈ exposed := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hBroken⟩
  rcases List.getElem_of_mem hiMem with ⟨k, hk, hget⟩
  have hViewK := hView a ⟨k, hk⟩
  dsimp only [α_exp] at hViewK
  rwa [hget] at hViewK

/-- **Shipped `(t, N, e)` Shamir `t`-Collusion Perfect Privacy (`shamir_t_collusion_perfect_privacy`):**
    For any `t` corrupted evaluation points `α : Fin t → Fin q` in `𝔽_q^\times` and any two secrets
    `s₀, s₁ ∈ 𝔽_q`, `shamirRetargetDelta` exhibits an explicit degree-`≤ t` polynomial shift `Δ(X)`
    with `Δ(0) = s₁ - s₀` and `Δ(α k) = 0` (`∀ k : Fin t`), inducing an exact two-sided bijection on
    randomness `Fin t → Fin q` producing identical share views! -/
theorem shamir_t_collusion_perfect_privacy
    {q t : Nat} (hq : IsPrimeMod q)
    (α : Fin t → Fin q) (hα_nz : ∀ k : Fin t, α k ≠ fqZero hq)
    (s₀ s₁ : Fin q) :
    let Δ := shamirRetargetDelta hq α s₀ s₁
    let fwd := shamirRetargetRand hq (Nat.le_refl t) α s₀ s₁
    let bwd := shamirRetargetRand hq (Nat.le_refl t) α s₁ s₀
    Δ.length ≤ t + 1 ∧
    fqEval hq Δ (fqZero hq) = fqSub hq s₁ s₀ ∧
    (∀ k : Fin t, fqEval hq Δ (α k) = fqZero hq) ∧
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ (a : Fin t → Fin q) (k : Fin t),
      shamirShareEval hq s₁ (fwd a) (α k) = shamirShareEval hq s₀ a (α k)) :=
  shamir_retarget_privacy_fq hq (Nat.le_refl t) α hα_nz s₀ s₁

/-! ### 6b. In-Band Berlekamp–Welch Unique Decoding & Exact Liar Localization (`decode_robust`) -/

private theorem fq_neg_zero {q : Nat} (hq : IsPrimeMod q) : fqNeg hq (fqZero hq) = fqZero hq := by
  have h := fq_add_neg hq (fqZero hq)
  rwa [fq_zero_add] at h

private theorem fq_neg_add_distrib {q : Nat} (hq : IsPrimeMod q) (u v : Fin q) :
    fqNeg hq (fqAdd hq u v) = fqAdd hq (fqNeg hq u) (fqNeg hq v) := by
  have h1 : fqAdd hq (fqAdd hq u v) (fqAdd hq (fqNeg hq u) (fqNeg hq v)) = fqZero hq := by
    calc
      fqAdd hq (fqAdd hq u v) (fqAdd hq (fqNeg hq u) (fqNeg hq v))
        = fqAdd hq u (fqAdd hq (fqAdd hq v (fqNeg hq v)) (fqNeg hq u)) := by
            rw [fq_add_assoc, ← fq_add_assoc hq v, fq_add_comm hq v (fqNeg hq u),
                fq_add_assoc, fq_add_comm hq (fqNeg hq u) (fqAdd hq v (fqNeg hq v))]
      _ = fqZero hq := by rw [fq_add_neg, fq_zero_add, fq_add_neg]
  calc
    fqNeg hq (fqAdd hq u v) = fqAdd hq (fqNeg hq (fqAdd hq u v)) (fqZero hq) := (fq_add_zero hq _).symm
    _ = fqAdd hq (fqNeg hq (fqAdd hq u v)) (fqAdd hq (fqAdd hq u v) (fqAdd hq (fqNeg hq u) (fqNeg hq v))) := by rw [h1]
    _ = fqAdd hq (fqAdd hq (fqNeg hq (fqAdd hq u v)) (fqAdd hq u v)) (fqAdd hq (fqNeg hq u) (fqNeg hq v)) := (fq_add_assoc hq _ _ _).symm
    _ = fqAdd hq (fqNeg hq u) (fqNeg hq v) := by rw [fq_add_comm hq (fqNeg hq _) _, fq_add_neg, fq_zero_add]

private theorem fqEval_sub {q : Nat} (hq : IsPrimeMod q) (p r : List (Fin q)) (z : Fin q) :
    fqEval hq (fqPolySub hq p r) z = fqSub hq (fqEval hq p z) (fqEval hq r z) := by
  induction p generalizing r with
  | nil =>
    induction r with
    | nil => simp [fqPolySub, fqEval, fq_sub_eq_add_neg, fq_add_neg]
    | cons b bs ihr =>
      simp only [fqPolySub, fqEval, ihr, fq_zero_add, fq_sub_eq_add_neg, fq_mul_neg, fq_neg_add_distrib]
  | cons a as ih =>
    cases r with
    | nil => simp [fqPolySub, fqEval, fq_sub_eq_add_neg, fq_neg_zero, fq_add_zero]
    | cons b bs =>
      simp only [fqPolySub, fqEval, ih, fq_sub_eq_add_neg, fq_mul_add, fq_mul_neg, fq_neg_add_distrib]
      calc
        fqAdd hq (fqAdd hq a (fqNeg hq b)) (fqAdd hq (fqMul hq z (fqEval hq as z)) (fqNeg hq (fqMul hq z (fqEval hq bs z))))
          = fqAdd hq a (fqAdd hq (fqNeg hq b) (fqAdd hq (fqMul hq z (fqEval hq as z)) (fqNeg hq (fqMul hq z (fqEval hq bs z))))) := fq_add_assoc hq _ _ _
        _ = fqAdd hq a (fqAdd hq (fqMul hq z (fqEval hq as z)) (fqAdd hq (fqNeg hq b) (fqNeg hq (fqMul hq z (fqEval hq bs z))))) := by
              rw [← fq_add_assoc hq (fqNeg hq b), fq_add_comm hq (fqNeg hq b) _, fq_add_assoc]
        _ = fqAdd hq (fqAdd hq a (fqMul hq z (fqEval hq as z))) (fqAdd hq (fqNeg hq b) (fqNeg hq (fqMul hq z (fqEval hq bs z)))) := (fq_add_assoc hq _ _ _).symm

private theorem fqBezout_remainder {q : Nat} (hq : IsPrimeMod q) (p : List (Fin q)) (z r : Fin q) :
    fqSub hq (fqEval hq p z) (fqEval hq p r) = fqMul hq (fqSub hq z r) (fqEval hq (fqQuotLinear hq p r) z) := by
  induction p with
  | nil => simp [fqEval, fqQuotLinear, fq_sub_eq_add_neg, fq_add_neg, fq_mul_zero]
  | cons c cs ih =>
    simp only [fqEval, fqQuotLinear, fqEval_add, fqEval_scale]
    rw [fq_mul_add]
    have hmul_ih : fqMul hq (fqSub hq z r) (fqMul hq r (fqEval hq (fqQuotLinear hq cs r) z)) =
        fqMul hq r (fqSub hq (fqEval hq cs z) (fqEval hq cs r)) := by
      rw [← fq_mul_assoc, fq_mul_comm hq (fqSub hq z r) r, fq_mul_assoc, ← ih]
    rw [hmul_ih]
    generalize fqEval hq cs z = Ez
    generalize fqEval hq cs r = Er
    have h1 : fqMul hq (fqSub hq z r) Ez = fqAdd hq (fqMul hq z Ez) (fqNeg hq (fqMul hq r Ez)) := by
      rw [fq_sub_eq_add_neg, fq_add_mul, fq_neg_mul]
    have h2 : fqMul hq r (fqSub hq Ez Er) = fqAdd hq (fqMul hq r Ez) (fqNeg hq (fqMul hq r Er)) := by
      rw [fq_sub_eq_add_neg, fq_mul_add, fq_mul_neg]
    rw [h1, h2]
    have hr_cancel : fqAdd hq (fqAdd hq (fqMul hq z Ez) (fqNeg hq (fqMul hq r Ez)))
                              (fqAdd hq (fqMul hq r Ez) (fqNeg hq (fqMul hq r Er))) =
        fqAdd hq (fqMul hq z Ez) (fqNeg hq (fqMul hq r Er)) := by
      calc
        fqAdd hq (fqAdd hq (fqMul hq z Ez) (fqNeg hq (fqMul hq r Ez))) (fqAdd hq (fqMul hq r Ez) (fqNeg hq (fqMul hq r Er)))
          = fqAdd hq (fqMul hq z Ez) (fqAdd hq (fqAdd hq (fqNeg hq (fqMul hq r Ez)) (fqMul hq r Ez)) (fqNeg hq (fqMul hq r Er))) := by
              simp only [fq_add_assoc]
        _ = fqAdd hq (fqMul hq z Ez) (fqNeg hq (fqMul hq r Er)) := by
              rw [fq_add_comm hq (fqNeg hq _) _, fq_add_neg, fq_zero_add]
    rw [hr_cancel, fq_sub_eq_add_neg, fq_neg_add_distrib]
    calc
      fqAdd hq (fqAdd hq c (fqMul hq z Ez)) (fqAdd hq (fqNeg hq c) (fqNeg hq (fqMul hq r Er)))
        = fqAdd hq (fqMul hq z Ez) (fqAdd hq (fqAdd hq c (fqNeg hq c)) (fqNeg hq (fqMul hq r Er))) := by
            rw [fq_add_comm hq c (fqMul hq z Ez), fq_add_assoc, ← fq_add_assoc hq c]
      _ = fqAdd hq (fqMul hq z Ez) (fqNeg hq (fqMul hq r Er)) := by rw [fq_add_neg, fq_zero_add]

private theorem fqMem_zero_imp_coeff0 {q : Nat} (hq : IsPrimeMod q) (L : List (Fin q))
    (h : ∀ x ∈ L, x = fqZero hq) (k : Nat) : fqCoeffAt hq L k = fqZero hq := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => exact h x List.mem_cons_self
    | succ k' => exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) k'

private theorem fqCoeff0_imp_mem_zero {q : Nat} (hq : IsPrimeMod q) (L : List (Fin q))
    (h : ∀ k, fqCoeffAt hq L k = fqZero hq) : ∀ x ∈ L, x = fqZero hq := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact h 0
    · exact ih (fun k => h (k + 1)) y hmem

private theorem fqEval_zero_of_mem_zero {q : Nat} (hq : IsPrimeMod q) (L : List (Fin q))
    (h : ∀ x ∈ L, x = fqZero hq) (z : Fin q) : fqEval hq L z = fqZero hq := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [fqEval, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy)),
        fq_mul_zero, fq_add_zero]

private theorem fqPoly_all_zero_of_vanish {q : Nat} (hq : IsPrimeMod q)
    (p pts : List (Fin q)) (hnd : pts.Nodup) (hlen : p.length ≤ pts.length)
    (hvanish : ∀ z ∈ pts, fqEval hq p z = fqZero hq) :
    ∀ c ∈ p, c = fqZero hq := by
  have hAddLen : ∀ a b : List (Fin q), (fqPolyAdd hq a b).length = max a.length b.length := by
    intro a; induction a with
    | nil => intro b; simp [fqPolyAdd]
    | cons _ _ iha => intro b; cases b with | nil => simp [fqPolyAdd] | cons _ _ => simp [fqPolyAdd, iha, Nat.succ_max_succ]
  have hScaleLen : ∀ (r : Fin q) (a : List (Fin q)), (fqPolyScale hq r a).length = a.length := by
    intro r a; induction a with | nil => rfl | cons _ _ ih => simp [fqPolyScale, ih]
  have hQuotLen : ∀ (u : List (Fin q)) (r : Fin q), (fqQuotLinear hq u r).length = u.length - 1 := by
    intro u r; induction u with
    | nil => rfl
    | cons _ cs ih => simp only [fqQuotLinear, hAddLen, hScaleLen, ih, List.length_cons]; omega
  have hCoeffGe : ∀ (u : List (Fin q)) (k : Nat), u.length ≤ k → fqCoeffAt hq u k = fqZero hq := by
    intro u; induction u with
    | nil => intro _ _; rfl
    | cons _ cs ih => intro k hk; cases k with | zero => simp at hk | succ k' => exact ih k' (by simp at hk; omega)
  have hCoeffAdd : ∀ (a b : List (Fin q)) (k : Nat), fqCoeffAt hq (fqPolyAdd hq a b) k = fqAdd hq (fqCoeffAt hq a k) (fqCoeffAt hq b k) := by
    intro a; induction a with
    | nil => intro b k; simp [fqPolyAdd, fqCoeffAt, fq_zero_add]
    | cons _ as iha => intro b k; cases b with
      | nil => simp [fqPolyAdd, fqCoeffAt, fq_add_zero]
      | cons _ bs => cases k with | zero => rfl | succ k' => exact iha bs k'
  have hCoeffScale : ∀ (r : Fin q) (a : List (Fin q)) (k : Nat), fqCoeffAt hq (fqPolyScale hq r a) k = fqMul hq r (fqCoeffAt hq a k) := by
    intro r a; induction a with
    | nil => intro k; simp [fqPolyScale, fqCoeffAt, fq_mul_zero]
    | cons _ as iha => intro k; cases k with | zero => rfl | succ k' => exact iha k'
  have hQuotHi : ∀ (u : List (Fin q)) (r : Fin q) (k : Nat), (∀ j, k < j → fqCoeffAt hq u j = fqZero hq) → fqCoeffAt hq (fqQuotLinear hq u r) k = fqZero hq := by
    intro u r; induction u with
    | nil => intro _ _; rfl
    | cons _ us ih =>
      intro k hhi
      simp only [fqQuotLinear, hCoeffAdd, hCoeffScale]
      have hus_k : fqCoeffAt hq us k = fqZero hq := hhi (k + 1) (Nat.lt_succ_self k)
      rw [hus_k, ih k (fun j hj => hhi (j + 1) (by omega)), fq_mul_zero, fq_add_zero]
  induction pts generalizing p with
  | nil => cases p with | nil => intro _ hc; cases hc | cons _ _ => simp at hlen
  | cons r rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hr_not_mem, hnd_rest⟩
    have hpr : fqEval hq p r = fqZero hq := hvanish r List.mem_cons_self
    let qt := fqQuotLinear hq p r
    have hqt_len : qt.length ≤ rest.length := by
      have := hQuotLen p r; simp only [List.length_cons] at hlen; dsimp [qt]; omega
    have hqt_van : ∀ z ∈ rest, fqEval hq qt z = fqZero hq := by
      intro z hz
      have hpz := hvanish z (List.mem_cons_of_mem r hz)
      have hbez := fqBezout_remainder hq p z r
      rw [hpz, hpr, fq_sub_eq_add_neg, fq_zero_add, fq_neg_zero] at hbez
      rcases fq_mul_eq_zero hq hbez.symm with hzr | hqz
      · exact False.elim (hr_not_mem (fq_sub_eq_zero hq hzr ▸ hz))
      · exact hqz
    have hqt0 := ih qt hnd_rest hqt_len hqt_van
    cases p with
    | nil => intro _ hc; cases hc
    | cons c cs =>
      have hqt_coeff0 : ∀ k, fqCoeffAt hq (fqPolyAdd hq cs (fqPolyScale hq r (fqQuotLinear hq cs r))) k = fqZero hq :=
        fqMem_zero_imp_coeff0 hq qt hqt0
      have hcs_coeff0 : ∀ k, fqCoeffAt hq cs k = fqZero hq := by
        suffices ∀ d k, cs.length - k ≤ d → fqCoeffAt hq cs k = fqZero hq by
          intro k; exact this (cs.length - k) k (Nat.le_refl _)
        intro d; induction d with
        | zero => intro k hk; by_cases hge : cs.length ≤ k; exact hCoeffGe cs k hge; omega
        | succ d ihd =>
          intro k hk
          by_cases hge : cs.length ≤ k
          · exact hCoeffGe cs k hge
          · have hql := hQuotHi cs r k (fun j hj => ihd j (by omega))
            have hs := hqt_coeff0 k
            rw [hCoeffAdd, hCoeffScale, hql, fq_mul_zero, fq_add_zero] at hs
            exact hs
      have hcs_mem0 : ∀ x ∈ cs, x = fqZero hq := fqCoeff0_imp_mem_zero hq cs hcs_coeff0
      have hcs_eval0 : fqEval hq cs r = fqZero hq := fqEval_zero_of_mem_zero hq cs hcs_mem0 r
      simp only [fqEval, hcs_eval0, fq_mul_zero, fq_add_zero] at hpr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hpr
      · exact hcs_mem0 x hmem

private theorem fqPoly_eq_of_eval_eq {q : Nat} (hq : IsPrimeMod q)
    (p r pts : List (Fin q)) (heq_len : p.length = r.length)
    (hnd : pts.Nodup) (hlen : p.length ≤ pts.length)
    (heval : ∀ z ∈ pts, fqEval hq p z = fqEval hq r z) :
    p = r := by
  have hSubLen : ∀ a b : List (Fin q), (fqPolySub hq a b).length = max a.length b.length := by
    intro a; induction a with
    | nil => intro b; induction b with | nil => rfl | cons _ _ ihb => simp [fqPolySub, ihb]
    | cons _ _ iha => intro b; cases b with | nil => simp [fqPolySub] | cons _ _ => simp [fqPolySub, iha, Nat.succ_max_succ]
  have hsub_len : (fqPolySub hq p r).length ≤ pts.length := by
    rw [hSubLen, heq_len, Nat.max_self, ← heq_len]; exact hlen
  have hsub_van : ∀ z ∈ pts, fqEval hq (fqPolySub hq p r) z = fqZero hq := by
    intro z hz; rw [fqEval_sub, heval z hz, fq_sub_eq_add_neg, fq_add_neg]
  have hall0 := fqPoly_all_zero_of_vanish hq (fqPolySub hq p r) pts hnd hsub_len hsub_van
  clear hsub_len hsub_van heval hlen hnd
  induction p generalizing r with
  | nil => cases r with | nil => rfl | cons _ _ => simp at heq_len
  | cons a as ih =>
    cases r with
    | nil => simp at heq_len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at heq_len
      simp only [fqPolySub] at hall0
      rw [fq_sub_eq_zero hq (hall0 _ List.mem_cons_self),
          ih bs heq_len (fun x hx => hall0 x (List.mem_cons_of_mem _ hx))]

def fqLiarSet {q m : Nat} (hq : IsPrimeMod q) (α y : Fin m → Fin q) (P : List (Fin q)) : List (Fin m) :=
  (List.finRange m).filter (fun i => decide (y i ≠ fqEval hq P (α i)))

def fqHammingDist {q m : Nat} (hq : IsPrimeMod q) (α y : Fin m → Fin q) (P : List (Fin q)) : Nat :=
  (fqLiarSet hq α y P).length

private theorem filter_and_compl_len_eq {α : Type} (l : List α) (b1 b2 : α → Bool) :
    l.length ≤ (l.filter (fun x => b1 x && b2 x)).length +
               (l.filter (fun x => !b1 x)).length +
               (l.filter (fun x => !b2 x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hb1 : b1 x <;> cases hb2 : b2 x <;> simp_all <;> omega

private theorem nodup_map_inj {α β : Type} (f : α → β) (hf : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_inj f hf hnd.2⟩
    rintro ⟨x, hx, hfx⟩
    exact hnd.1 (hf hfx ▸ hx)

/-- **In-Band Berlekamp–Welch Unique Decoding & Exact Liar Localization (`berlekamp_welch_inband_unique_decode_and_blame`):**
    When `m ≥ t + 1 + 2e` distinct shard evaluation points `α : Fin m → Fin q` reply and at most `e`
    deviate from the degree-`≤ t` Shamir codeword `P` (`P.length = t + 1`), any degree-`≤ t` candidate
    `P'` (`P'.length = t + 1`) within Hamming distance `≤ e` of `y` agrees with `P` on `≥ m - 2e ≥ t + 1`
    distinct points and therefore satisfies `P' = P`, uniquely recovering `P(0)` and the exact liar set
    `{i | y_i ≠ P(α_i)}` in-band with `0` aborts and `0` honest framing! -/
theorem berlekamp_welch_inband_unique_decode_and_blame
    {q t e m : Nat} (hq : IsPrimeMod q)
    (hm : t + 1 + 2 * e ≤ m)
    (α : Fin m → Fin q) (hα_inj : Function.Injective α)
    (y : Fin m → Fin q)
    (P P' : List (Fin q))
    (hPlen : P.length = t + 1) (hP'len : P'.length = t + 1)
    (hdP : fqHammingDist hq α y P ≤ e)
    (hdP' : fqHammingDist hq α y P' ≤ e) :
    P' = P ∧
    fqEval hq P' (fqZero hq) = fqEval hq P (fqZero hq) ∧
    fqLiarSet hq α y P' = fqLiarSet hq α y P ∧
    (∀ i : Fin m, y i = fqEval hq P (α i) → i ∉ fqLiarSet hq α y P') := by
  let b1 : Fin m → Bool := fun i => decide (y i = fqEval hq P (α i))
  let b2 : Fin m → Bool := fun i => decide (y i = fqEval hq P' (α i))
  let good := (List.finRange m).filter (fun i => b1 i && b2 i)
  have hcov := filter_and_compl_len_eq (List.finRange m) b1 b2
  have hb1_eq : (List.finRange m).filter (fun i => !b1 i) = fqLiarSet hq α y P := rfl
  have hb2_eq : (List.finRange m).filter (fun i => !b2 i) = fqLiarSet hq α y P' := rfl
  rw [List.length_finRange, hb1_eq, hb2_eq] at hcov
  dsimp only [fqHammingDist] at hdP hdP'
  have hgood_ge : t + 1 ≤ good.length := by dsimp only [good]; omega
  let pts := good.map α
  have hpts_nd : pts.Nodup := nodup_map_inj α hα_inj ((List.nodup_finRange m).filter _)
  have hpts_len : P'.length ≤ pts.length := by simp only [pts, List.length_map, hP'len]; exact hgood_ge
  have hpts_eval : ∀ z ∈ pts, fqEval hq P' z = fqEval hq P z := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
    have hboth := (List.mem_filter.mp hi).2
    rw [Bool.and_eq_true] at hboth
    exact (of_decide_eq_true hboth.2).symm.trans (of_decide_eq_true hboth.1)
  have hEq : P' = P := fqPoly_eq_of_eval_eq hq P' P pts (hP'len.trans hPlen.symm) hpts_nd hpts_len hpts_eval
  refine ⟨hEq, by rw [hEq], by rw [hEq], ?_⟩
  intro i hHon hIn
  rw [hEq] at hIn
  exact (of_decide_eq_true (List.mem_filter.mp hIn).2) hHon

/-! ### 6c. Sharp `reply_mask` Pad Budget Privacy & Reuse Attack Floor (`enclave_quorum.rs::reply_mask`) -/

def fqFindReceiptForSlot {m B : Nat} (slot : Fin m → Fin B) (b : Fin B) : Option (Fin m) :=
  (List.finRange m).find? (fun k => decide (slot k = b))

private theorem find_some_pred {α : Type} (p : α → Bool) :
    ∀ {l : List α} {w : α}, l.find? p = some w → p w = true
  | [], _, h => by cases h
  | a :: as, w, h => by
    simp only [List.find?_cons] at h
    cases hp : p a
    · rw [hp] at h; exact find_some_pred p h
    · rw [hp] at h; injection h with h; subst h; exact hp

private theorem fqFindReceiptForSlot_of_inj {m B : Nat} (slot : Fin m → Fin B)
    (hinj : Function.Injective slot) (k : Fin m) :
    fqFindReceiptForSlot slot (slot k) = some k := by
  unfold fqFindReceiptForSlot
  cases hf : (List.finRange m).find? (fun x => decide (slot x = slot k)) with
  | some w =>
    exact congrArg some (hinj (of_decide_eq_true (find_some_pred (fun x => decide (slot x = slot k)) hf)))
  | none =>
    exfalso
    have hfalse := (List.find?_eq_none.mp hf) k (List.mem_finRange k)
    exact hfalse (decide_eq_true rfl)

def fqMaskedLeafReceipts {q m B : Nat} (hq : IsPrimeMod q) (slot : Fin m → Fin B)
    (l : Fin m → Fin q) (pads : Fin B → Fin q) : Fin m → Fin q :=
  fun k => fqAdd hq (l k) (pads (slot k))

def fqPadBudgetShift {q m B : Nat} (hq : IsPrimeMod q) (slot : Fin m → Fin B)
    (l₀ l₁ : Fin m → Fin q) (pads : Fin B → Fin q) : Fin B → Fin q :=
  fun b =>
    match fqFindReceiptForSlot slot b with
    | some k => fqAdd hq (pads b) (fqSub hq (l₀ k) (l₁ k))
    | none => pads b

def fqPadPreimageForTarget {q m B : Nat} (hq : IsPrimeMod q) (slot : Fin m → Fin B)
    (l₀ target : Fin m → Fin q) : Fin B → Fin q :=
  fun b =>
    match fqFindReceiptForSlot slot b with
    | some k => fqSub hq (target k) (l₀ k)
    | none => fqZero hq

/-- **Positive `reply_mask` Pad Budget Theorem (`reply_mask_pad_budget_sharp`):**
    Opening `m ≤ B` leaf receipts with distinct pad slots `slot : Fin m → Fin B` (`Function.Injective slot`)
    induces an exact two-sided bijection on `pads : Fin B → Fin q` between any two secret evaluations
    `l₀, l₁ : Fin m → Fin q`, and hits every target receipt tuple `target : Fin m → Fin q` uniformly! -/
theorem reply_mask_pad_budget_sharp
    {q m B : Nat} (hq : IsPrimeMod q)
    (slot : Fin m → Fin B) (hSlotInj : Function.Injective slot)
    (l₀ l₁ target : Fin m → Fin q) :
    let fwd := fqPadBudgetShift hq slot l₀ l₁
    let bwd := fqPadBudgetShift hq slot l₁ l₀
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ pads : Fin B → Fin q, fqMaskedLeafReceipts hq slot l₁ (fwd pads) = fqMaskedLeafReceipts hq slot l₀ pads) ∧
    fqMaskedLeafReceipts hq slot l₀ (fqPadPreimageForTarget hq slot l₀ target) = target := by
  intro fwd bwd
  have hSubCancel : ∀ u v : Fin q, fqAdd hq (fqSub hq u v) (fqSub hq v u) = fqZero hq := by
    intro u v; rw [fq_sub_eq_add_neg, fq_sub_eq_add_neg]
    calc
      fqAdd hq (fqAdd hq u (fqNeg hq v)) (fqAdd hq v (fqNeg hq u))
        = fqAdd hq u (fqAdd hq (fqAdd hq (fqNeg hq v) v) (fqNeg hq u)) := by simp only [fq_add_assoc]
      _ = fqZero hq := by rw [fq_add_comm hq (fqNeg hq v) v, fq_add_neg, fq_zero_add, fq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pads; funext b; dsimp only [fwd, bwd, fqPadBudgetShift]
    cases fqFindReceiptForSlot slot b with
    | none => rfl
    | some k => dsimp only; rw [fq_add_assoc, hSubCancel (l₀ k) (l₁ k), fq_add_zero]
  · intro pads'; funext b; dsimp only [fwd, bwd, fqPadBudgetShift]
    cases fqFindReceiptForSlot slot b with
    | none => rfl
    | some k => dsimp only; rw [fq_add_assoc, hSubCancel (l₁ k) (l₀ k), fq_add_zero]
  · intro pads; funext k; dsimp only [fqMaskedLeafReceipts, fwd, fqPadBudgetShift]
    rw [fqFindReceiptForSlot_of_inj slot hSlotInj k]; dsimp only
    generalize l₀ k = a; generalize l₁ k = b; generalize pads (slot k) = p
    rw [fq_sub_eq_add_neg]
    calc
      fqAdd hq b (fqAdd hq p (fqAdd hq a (fqNeg hq b)))
        = fqAdd hq (fqAdd hq p a) (fqAdd hq b (fqNeg hq b)) := by
            rw [fq_add_comm hq b _, fq_add_assoc hq p (fqAdd hq a (fqNeg hq b)) b,
                fq_add_assoc hq a (fqNeg hq b) b, ← fq_add_assoc hq p a _,
                fq_add_comm hq (fqNeg hq b) b]
      _ = fqAdd hq a p := by rw [fq_add_neg, fq_add_zero, fq_add_comm]
  · funext k; dsimp only [fqMaskedLeafReceipts, fqPadPreimageForTarget]
    rw [fqFindReceiptForSlot_of_inj slot hSlotInj k]; dsimp only
    rw [fq_sub_eq_add_neg]
    calc
      fqAdd hq (l₀ k) (fqAdd hq (target k) (fqNeg hq (l₀ k)))
        = fqAdd hq (target k) (fqAdd hq (l₀ k) (fqNeg hq (l₀ k))) := by
            rw [fq_add_comm hq (l₀ k) _, fq_add_assoc, fq_add_comm hq (fqNeg hq (l₀ k)) (l₀ k)]
      _ = target k := by rw [fq_add_neg, fq_add_zero]

/-- **Sharp Pad-Reuse Attack Floor (`reply_mask_reuse_leaks_linear_diff`):**
    Reusing a single `reply_mask` pad slot `b₀ : Fin B` across two opened receipts cancels `pads b₀`
    identically (`(l₁ + pads b₀) - (l₂ + pads b₀) = l₁ - l₂`), leaking `L₁(s) - L₂(s)` in the clear
    and making simulation impossible whenever `l₁ - l₂ ≠ l₁' - l₂'`! -/
theorem reply_mask_reuse_leaks_linear_diff
    {q B : Nat} (hq : IsPrimeMod q)
    (b₀ : Fin B) (l₁ l₂ l₁' l₂' : Fin q) (pads : Fin B → Fin q) :
    fqSub hq (fqAdd hq l₁ (pads b₀)) (fqAdd hq l₂ (pads b₀)) = fqSub hq l₁ l₂ ∧
    (fqSub hq l₁ l₂ ≠ fqSub hq l₁' l₂' →
      ¬ ∃ pads' : Fin B → Fin q,
          fqAdd hq l₁' (pads' b₀) = fqAdd hq l₁ (pads b₀) ∧
          fqAdd hq l₂' (pads' b₀) = fqAdd hq l₂ (pads b₀)) := by
  have hDiff : ∀ (a b m : Fin q), fqSub hq (fqAdd hq a m) (fqAdd hq b m) = fqSub hq a b := by
    intro a b m
    rw [fq_sub_eq_add_neg, fq_neg_add_distrib, fq_sub_eq_add_neg]
    calc
      fqAdd hq (fqAdd hq a m) (fqAdd hq (fqNeg hq b) (fqNeg hq m))
        = fqAdd hq a (fqAdd hq (fqNeg hq b) (fqAdd hq m (fqNeg hq m))) := by
            rw [fq_add_assoc, ← fq_add_assoc hq m, fq_add_comm hq m (fqNeg hq b), fq_add_assoc]
      _ = fqAdd hq a (fqNeg hq b) := by rw [fq_add_neg, fq_add_zero]
  refine ⟨hDiff l₁ l₂ (pads b₀), ?_⟩
  intro hNe ⟨pads', heq1, heq2⟩
  apply hNe
  rw [← hDiff l₁ l₂ (pads b₀), ← heq1, ← heq2, hDiff l₁' l₂' (pads' b₀)]

/-- info: 'Dreggference.EnclaveQuorum.shamir_t_collusion_perfect_privacy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shamir_t_collusion_perfect_privacy

/-- info: 'Dreggference.EnclaveQuorum.berlekamp_welch_inband_unique_decode_and_blame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms berlekamp_welch_inband_unique_decode_and_blame

/-- info: 'Dreggference.EnclaveQuorum.vendor_operator_domain_cap_survives_full_break' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vendor_operator_domain_cap_survives_full_break

/-- info: 'Dreggference.EnclaveQuorum.silicon_cap_survives_full_vendor_break' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms silicon_cap_survives_full_vendor_break

/-- info: 'Dreggference.EnclaveQuorum.reply_mask_pad_budget_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reply_mask_pad_budget_sharp

/-- info: 'Dreggference.EnclaveQuorum.reply_mask_reuse_leaks_linear_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reply_mask_reuse_leaks_linear_diff

end Dreggference.EnclaveQuorum
