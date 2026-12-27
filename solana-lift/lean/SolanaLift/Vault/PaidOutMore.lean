-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Begun
import Dsig.Tooth

/-!
# An exit is paid, and an account of a dead ledger, by one transaction each

`anyone_claims`: an exit of a settled batch that was not claimed goes to whom it is, by one transaction that nobody has to sign for the program. The instruction's bytes are the exit, its place and the path of that place, which whoever
knows the batch's exits has (`claimData`). `anyone_escapes`: an account of the last state of a frozen vault is paid at its own address, by one transaction that its holder or anybody sends, and that the account signs if it is lamports alone; the bytes are what opens the account's record in that state (`escapeData`),
which whoever has the state has.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

/-! ## Words and digests in the instruction -/

/-- A word of four bytes that are known. -/
theorem half_of {g : GuestMem} (F : Flat g) {p : Nat} {v : UInt64} (hv : v.toNat < 2 ^ 32) (e : bytesAt g (.ofNat p) 4 = leB 4 v) (r : Readable g (.ofNat p) 4) : g.load .b4 (.ofNat p) = some v := by
  rw [bytes_low] at e
  have hu : (wordOf (memOf g).byte (.ofNat p) .b4).toNat < 2 ^ 32 := by show (UInt32.toUInt64 _).toNat < _; rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
  rw [load_word F (w := .b4) r]
  generalize wordOf (memOf g).byte (.ofNat p) .b4 = u at e hu ⊢
  refine congrArg some (leB_inj ?_)
  -- The upper four bytes of both are zero.
  have up : ∀ {x : UInt64}, x.toNat < 2 ^ 32 → leB 8 x = leB 4 x ++ [0, 0, 0, 0] := fun {x} hx => by
    have z : ∀ k, 4 ≤ k → k < 8 → (x >>> .ofNat (8 * k)).toUInt8 = 0 := fun k h1 h2 => by
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, lit_toNat (by omega), Nat.mod_eq_of_lt (show 8 * k < 64 by omega), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    show [_, _, _, _, (x >>> .ofNat (8 * 4)).toUInt8, (x >>> .ofNat (8 * 5)).toUInt8, (x >>> .ofNat (8 * 6)).toUInt8, (x >>> .ofNat (8 * 7)).toUInt8] = [_, _, _, _] ++ [0, 0, 0, 0]
    rw [z 4 (by decide) (by decide), z 5 (by decide) (by decide), z 6 (by decide) (by decide), z 7 (by decide) (by decide)]; rfl
  rw [up hu, up hv, e]

/-- Digests that are known, one after another. -/
theorem digests_of {g : GuestMem} : ∀ (l : List Dg) (p : Nat), bytesAt g (.ofNat p) (l.flatMap dgB).length = l.flatMap dgB → (List.range l.length).map (fun j => dgOf g (.ofNat (p + 32 * j))) = l
  | [], _, _ => rfl
  | x :: l, p, e => by
    rw [List.flatMap_cons, List.length_append, bytes_add, ofNat_add] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (bytesAt_length' _ _ _)
    rw [dgB_length] at e1 e2
    rw [bytes_dg] at e1
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero, dgB_inj e1]
    refine congrArg (x :: ·) (Eq.trans (List.map_congr_left fun j _ => ?_) (digests_of l (p + 32) e2))
    show dgOf g (.ofNat (p + 32 * (j + 1))) = _
    rw [show p + 32 * (j + 1) = p + 32 + 32 * j by omega]
theorem digests_length (l : List Dg) : (l.flatMap dgB).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, dgB_length, ih, List.length_cons]; omega

theorem treeSibs_length (H : Comp) : ∀ (n : Nat) (f : Nat → Dg) (i : Nat), (treeSibs H n f i).length = n
  | 0, _, _ => rfl
  | n + 1, f, i => congrArg (· + 1) (treeSibs_length H n (up H f) (i / 2))

section
variable {S₀ S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop} {W : World} {h : SyscallHandler} {m : GuestMem}

/-! ## An exit is claimed -/

/-- The instruction: the batch's number, the exit's place in it, what it pays, its kind and the digest of what comes along, and the siblings of its place from the leaf up. To whom it is, the transaction's third account says. -/
def claimData (s i : Nat) (e : Exit) (path : List Dg) : List UInt8 := [.ofNat Life.opClaim] ++ (leB 8 (.ofNat s) ++ (leB 4 (.ofNat i) ++ (leB 8 e.n ++ (leB 8 e.kind ++ (dgB e.what ++ path.flatMap dgB)))))
theorem claimData_length {s i : Nat} {e : Exit} {path : List Dg} (h : path.length = 8) : (claimData s i e path).length = 317 := by
  simp only [claimData, List.length_append, leB_length, dgB_length, digests_length, h, List.length_singleton]

/-- **Those bytes show the exit**, where their path is that of its place. -/
theorem claim_shows {D s i : Nat} {V : Dg} {es : List Exit} {e : Exit} (F : Flat m) (small : i < 2 ^ 32) (r : Readable m (.ofNat D) 317)
    (b : bytesAt m (.ofNat D) 317 = claimData s i e (treeSibs (nodeH K) 8 (leaves K V (.ofNat s) es) i)) : ShowsExit K m D V s i es e := by
  have lp := treeSibs_length (nodeH K) 8 (leaves K V (.ofNat s) es) i
  generalize ep : treeSibs (nodeH K) 8 (leaves K V (.ofNat s) es) i = path at b lp
  have ln := claimData_length (s := s) (i := i) (e := e) lp
  have rd : ∀ {o n : Nat}, o + n ≤ 317 → Readable m (.ofNat (D + o)) n := fun {o n} ho k hk => by
    have := r (o + k) (by omega)
    rwa [← ofNat_add, ← UInt64.add_assoc, ofNat_add] at this
  have b : bytesAt m (.ofNat D) (claimData s i e path).length = claimData s i e path := by rw [ln]; exact b
  have p1 := data_part (a := [.ofNat Life.opClaim]) (b := leB 8 (.ofNat s)) b rfl
  have p2 := data_part (a := [.ofNat Life.opClaim] ++ leB 8 (.ofNat s)) (b := leB 4 (.ofNat i)) b (by simp only [claimData, List.append_assoc]; rfl)
  have p3 := data_part (a := [.ofNat Life.opClaim] ++ (leB 8 (.ofNat s) ++ leB 4 (.ofNat i))) (b := leB 8 e.n) b (by simp only [claimData, List.append_assoc]; rfl)
  have p4 := data_part (a := [.ofNat Life.opClaim] ++ (leB 8 (.ofNat s) ++ (leB 4 (.ofNat i) ++ leB 8 e.n))) (b := leB 8 e.kind) b (by simp only [claimData, List.append_assoc]; rfl)
  have p5 := data_part (a := [.ofNat Life.opClaim] ++ (leB 8 (.ofNat s) ++ (leB 4 (.ofNat i) ++ (leB 8 e.n ++ leB 8 e.kind)))) (b := dgB e.what) b (by simp only [claimData, List.append_assoc]; rfl)
  have p6 := data_part (a := [.ofNat Life.opClaim] ++ (leB 8 (.ofNat s) ++ (leB 4 (.ofNat i) ++ (leB 8 e.n ++ (leB 8 e.kind ++ dgB e.what))))) (b := path.flatMap dgB) (c := []) b (by simp only [claimData, List.append_assoc, List.append_nil])
  simp only [List.length_append, leB_length, dgB_length, List.length_singleton] at p1 p2 p3 p4 p5 p6
  rw [bytes_dg] at p5
  exact { seq := word_of F p1 (rd (by decide))
          index := half_of F (by rw [lit_toNat (by omega)]; exact small) p2 (rd (by decide))
          amount := word_of F p3 (rd (by decide))
          kind := word_of F p4 (rd (by decide))
          what := dgB_inj p5
          path := by
            rw [ep]
            have := digests_of path (D + 61) p6
            rw [lp] at this
            refine Eq.trans (List.map_congr_left fun l _ => ?_) this
            rw [show D + (cPath + 32 * l) = D + 61 + 32 * l by have : cPath = 61 := rfl; omega] }

/-- The account walk only writes the heap. The batch number, eligible
recipients, index, exit and all eight siblings witnessing a collision
therefore come from the original serialized instruction and accounts. -/
theorem Began.input_clash {g : GuestMem} {A L : Nat → Nat} {D l : Nat}
    {Bs : List (List Exit)} (B : Began g m 4 A L D l) (F : Flat g)
    (bad : Clash K m 4 A D 0 Bs) : Clash K g 4 A D 0 Bs := by
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have := B.walked.low
  have := B.walked.high
  have away : ∀ {p k}, input ≤ p → Off own_ p k := by
    intro p k low w hw
    cases List.mem_singleton.1 hw
    simp only
    omega
  have word_eq : ∀ o, o < 317 → wAt m (.ofNat (D + o)) = wAt g (.ofNat (D + o)) :=
    fun _ _ => Settle.Keeps.word_at B.kept (by omega) (away (by omega))
  have digest : ∀ p, input ≤ p → p < 2 ^ 41 → dgOf m (.ofNat p) = dgOf g (.ofNat p) :=
    fun p _ _ => B.kept.dg (by rw [lit_toNat (by omega)]; exact away (by omega))
      (by rw [lit_toNat (by omega)]; omega)
  have key : ∀ j, j < 4 → keyOf_ m A j = keyOf_ g A j := by
    intro j hj
    have := B.small hj
    have : aKey = 8 := rfl
    exact digest _ (by omega) (by omega)
  have sibs : sibsOf m D = sibsOf g D := by
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    have : cPath = 61 := rfl
    exact digest _ (by omega) (by omega)
  have ix : claimAt m D = claimAt g D := by
    have : cIndex = 9 := rfl
    unfold claimAt
    rw [B.kept.load F (w := .b4) (a := .ofNat (D + cIndex)) (by rw [lit_toNat (by omega)]; exact away (by omega))]
  obtain ⟨xs, to, at_, named, collision⟩ := bad
  have ex : claimExit m D to = claimExit g D to := by
    have : cWhat = 29 := rfl
    unfold claimExit
    rw [word_eq cAmount (by decide), word_eq cKind (by decide), digest (D + cWhat) (by omega) (by omega)]
  rw [word_eq cSeq (by decide)] at at_ collision
  rw [key 0 (by decide), sibs, ix, ex] at collision
  refine ⟨xs, to, at_, named.imp_left ?_, collision⟩
  rintro ⟨j, hj, same⟩
  exact ⟨j, hj, same.trans (key j hj)⟩

/-- A different memory carrying a collision absent from the supplied claim
cannot be the handler entry for that transaction. -/
#tooth tooth_foreign_claim_memory :
    ∀ {g m : GuestMem} {A L : Nat → Nat} {D l : Nat} {Bs : List (List Exit)},
      Flat g → ¬ Clash K g 4 A D 0 Bs → Clash K m 4 A D 0 Bs → ¬ Began g m 4 A L D l :=
  fun flat clean bad entry => clean (entry.input_clash flat bad)

set_option maxHeartbeats 800000 in
/-- **An exit of a settled batch that was not claimed is paid by one transaction of anybody's**, to whom it is: that is one more step of the program's life, the vault's books are those of a port again, and `to` has the exit's lamports
more. A collision exception identifies a clash on the serialized input itself and at the handler's entry. The accounts are the vault, the batch's record, who is paid and who
paid for the record, as for an entry that goes back (`reclaimSlots`). Of the four it is asked what the chain has: that they are accounts as Solana's are (`Full`), that nobody has more than 2^62 lamports, that who is paid is not the shell
of a departure nor the name that stands for whoever settled (`Life.whoever`: who did is paid then, `claim_acts`), and that neither who is paid nor who paid for the record is this vault or the record, or a vault's address or a record's at which nobody is yet. -/
theorem anyone_claims {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (hn : rs.length < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) {V : Dg} (iv : IsVault (W V) I)
    {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more)
    {s i : Nat} {es : List Exit} {e : Exit} (hs : Bs[s]? = some es) (is : es[i]? = some e) (fresh : before Bs s + i ∉ P.v.claimed) (kind : e.kind = .ofNat kValue ∨ e.kind = .ofNat kBack)
    {R who : Dg} (at_ : At S₀ Q I V .batch s R) (own : (W R).own I) {yp : Nat → UInt64} (paid : (∀ j, j < 4 → (W R).w (bPayer + 8 * j) = some (yp j)) ∧ dg4 yp = who)
    (apart : e.to ≠ V ∧ e.to ≠ R ∧ who ≠ V ∧ who ≠ R) (named : e.to ≠ Life.whoever) (quiet : ∀ x, x = e.to ∨ x = who → (W x).nobodys → Nowhere S₀ Q I Vs x) (land : (W e.to).own I → 8 ≤ (W e.to).len → (W e.to).w 0 ≠ some shellTag)
    (full : ∀ x, x = V ∨ x = R ∨ x = e.to ∨ x = who → Full (W x)) (few : ∀ x, x = V ∨ x = R ∨ x = e.to ∨ x = who → ∀ z, (W x).hw aLamports = some z → z.toNat < 2 ^ 62) {data : List UInt8}
    (hdata : data = claimData s i e (treeSibs (nodeH K) 8 (leaves K V (.ofNat s) es) i)) (heard : Heard S Q (inputOf W I (reclaimSlots V R e.to who) data))
    {vm : VmState} (En : Entry vm) (hm : vm.mem = inputOf W I (reclaimSlots V R e.to who) data) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ g' m, Begins W I (reclaimSlots V R e.to who) data m ∧
      ((Clash K (inputOf W I (reclaimSlots V R e.to who) data) 4 (headOf W (reclaimSlots V R e.to who)) (dataOf W (reclaimSlots V R e.to who)) 0 Bs ∧
        Clash K m 4 (headOf W (reclaimSlots V R e.to who)) (dataOf W (reclaimSlots V R e.to who)) 0 Bs) ∨
      Life S₀ K Q I Vs out (⟨W, afterOf W (reclaimSlots V R e.to who) g', now, S, inputOf W I (reclaimSlots V R e.to who) data⟩ :: rs) now (afterOf W (reclaimSlots V R e.to who) g') ∧ Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now (afterOf W (reclaimSlots V R e.to who) g') ∧
        IsVault (afterOf W (reclaimSlots V R e.to who) g' V) I ∧
        (∃ P' Bs' rent', BooksOf S₀ K Q I (afterOf W (reclaimSlots V R e.to who) g') V P' Bs' rent' more ∧ ∃ slot', slot' ≤ now ∧ Since turbo Q Nt V slot' (Settle.patient P' more) ∧ Early (rs.length + 1) now P') ∧
        ∃ y y', (W e.to).hw aLamports = some y ∧ (afterOf W (reclaimSlots V R e.to who) g' e.to).hw aLamports = some y' ∧ y.toNat + e.n.toNat ≤ y'.toNat) := by
  have T := host.tidy; have Y := host.system
  have hV := st.begun V iv
  obtain ⟨to, n0, kd0, wh0⟩ := e
  dsimp only at kind apart named quiet land full few heard hm hdata ⊢
  obtain ⟨tV, tR, wV, wR⟩ := apart
  have dv := host.derives
  have rR := bk.recs R
  obtain ⟨tagR, lenR, es', hes, bat⟩ := rR.says at_ own
  obtain rfl : es' = es := Option.some.inj (hes.symm.trans hs)
  have VR : V ≠ R := fun e => by
    rw [← e] at tagR
    exact names_apart .batch vaultTag_ (by simp [otherNames]) (Option.some.inj (tagR.symm.trans iv.tag))
  have small : i < 256 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 is).1 bat.few
  have ln : data.length = 317 := by rw [hdata]; exact claimData_length (treeSibs_length _ _ _ _)
  have hop : data[0]? = some (.ofNat Life.opClaim) := by rw [hdata]; rfl
  -- Which account is where.
  obtain ⟨last, el⟩ : ∃ last : Passed, reclaimSlots V R to who = [.new V false true, .new R false true, .new to false true, last] ∧ ((who = to ∧ last = .again 2) ∨ (who ≠ to ∧ last = .new who false true)) := by
    by_cases e : who = to
    · exact ⟨_, rfl, .inl ⟨e, ite_eq_left e⟩⟩
    · exact ⟨_, rfl, .inr ⟨e, ite_eq_right e⟩⟩
  generalize reclaimSlots V R to who = ns at el heard hm ⊢
  obtain ⟨el, hl⟩ := el
  have only : ∀ {j : Nat} {x : Dg} {s w : Bool}, ns[j]? = some (Passed.new x s w) → s = false ∧ (j = 0 ∧ x = V ∨ j = 1 ∧ x = R ∨ j = 2 ∧ x = to ∨ j = 3 ∧ x = who ∧ who ≠ to) := fun {j x s w} e => by
    rw [el] at e
    match j, e with
    | 0, e => cases e; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | 1, e => cases e; exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
    | 2, e => cases e; exact ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
    | 3, e =>
      rcases hl with ⟨-, rfl⟩ | ⟨ne, rfl⟩
      · cases e
      · cases e; exact ⟨rfl, .inr (.inr (.inr ⟨rfl, rfl, ne⟩))⟩
    | j + 4, e => simp at e
  have len : ns.length = 4 := by rw [el]; rfl
  have s0 : ns[0]? = some (Passed.new V false true) := by rw [el]; rfl
  have s1 : ns[1]? = some (Passed.new R false true) := by rw [el]; rfl
  have s2 : ns[2]? = some (Passed.new to false true) := by rw [el]; rfl
  have s3 : ns[3]? = some last := by rw [el]; rfl
  have N : Allowed W ns := by
    refine ⟨by rw [len]; decide, fun i j x _ _ _ _ a b => ?_, fun i j e => ?_, fun i x s w e => full x ?_⟩
    · rcases (only a).2 with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha, na⟩ <;> rcases (only b).2 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb, nb⟩ <;> first | rfl | (exfalso; subst ha; first | exact VR hb | exact VR hb.symm | exact tV hb | exact tV hb.symm | exact wV hb | exact wV hb.symm | exact tR hb | exact tR hb.symm | exact wR hb | exact wR hb.symm | exact na hb | exact nb hb.symm)
    · rw [el] at e
      match i, e with
      | 0, e | 1, e | 2, e => cases e
      | 3, e =>
        rcases hl with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases e; exact ⟨by decide, _, _, _, s2⟩
        · cases e
      | i + 4, e => simp at e
    · rcases (only e).2 with ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r, -⟩
      · exact .inl r
      · exact .inr (.inl r)
      · exact .inr (.inr (.inl r))
      · exact .inr (.inr (.inr r))
  have d : data.length < 2 ^ 20 := by omega
  -- The handler goes through, wherever it begins.
  have run : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length →
      ∃ g' y y', Thru S 1 Life.claim m g' ∧ Ends m g' ∧ (W to).hw aLamports = some y ∧ (Acc.mk g' (slotAt W ns 2)).hw aLamports = some y' ∧ y.toNat + n0.toNat ≤ y'.toNat := fun {m} B Wm => by
    have prog := began_prog N d B
    have bytes := began_data N d B
    obtain ⟨p0, k0, l0, b0⟩ := began_new N d B s0
    obtain ⟨p1, k1, l1, b1⟩ := began_new N d B s1
    obtain ⟨p2, k2, l2, b2⟩ := began_new N d B s2
    -- The last of them.
    have h3 : keyOf_ m (headOf W ns) 3 = who ∧ (Acc.mk m (headOf W ns 3)).hw aLamports = (W who).hw aLamports := by
      rcases hl with ⟨e, rfl⟩ | ⟨-, rfl⟩
      · have q := began_again (W := W) s3 s2
        exact ⟨by unfold keyOf_ at k2 ⊢; rw [q]; exact k2.trans e.symm, by rw [q, e]; exact b2⟩
      · obtain ⟨-, a, -, c⟩ := began_new N d B s3; exact ⟨a, c⟩
    obtain ⟨k3, b3⟩ := h3
    have B' : Began (inputOf W I ns data) m 4 (headOf W ns) (lenOf W ns) (dataOf W ns) 317 := by have := B; unfold Begins at this; rwa [len, ln] at this
    rw [ln] at Wm prog bytes
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨r1, -, held⟩ := bk.held.like (st.sound _) (began_sound B' (i := 0) (by decide)) l0 iv.len ⟨z, z, hz, b0.trans hz, Nat.le_refl _⟩
    have ri : Rec S K Q (progOf m (dataOf W ns) 317) (keyOf_ m (headOf W ns) 0) P Bs (keyOf_ m (headOf W ns) 1) ⟨m, headOf W ns 1⟩ := by
      rw [prog, k0, k1]
      exact (rec_iff dv).2 (rR.like l1 (st.sound _).small (began_sound B' (i := 1) (by decide)).small)
    have sh : ShowsExit K m (dataOf W ns) V s i es' ⟨to, n0, kd0, wh0⟩ := claim_shows B.flat (by omega) (began_reads B' Wm (o := 0) (n := 317) (by decide)) (by rw [bytes, hdata])
    have py4 : ∀ j, j < 4 → wd m (headOf W ns 3 + (aKey + 8 * j)) = dw m (headOf W ns 1) (bPayer + 8 * j) := fun j hj => by
      rw [key_words (i := 3) Wm B' (by decide) (k3.trans paid.2.symm) hj]
      exact ((l1.data (bPayer + 8 * j) (by have : bPayer + 32 ≤ 176 := (by decide); have : batchLen = 176 := rfl; omega)).trans (paid.1 j hj)).symm
    obtain ⟨g', y, y', t, En', -, hy, hy', le_⟩ := Life.claim_accepted Sv T Y host.hashes B' Wm (by rw [prog]; exact IsVault.ours Wm B' (by decide) (iv.like l0)) held (bk.seat.like l0 iv.len).claimed
      (by have := reached_kept (port_reached since); exact this) (by rw [prog, k0, k1]; exact (at_iff dv).2 at_) ri (by rw [prog]; exact l1.own_.2 own) hs is (by rw [k0]; exact sh) fresh kind k2.symm
      (fun o l => by rw [prog] at o; rw [l2.len_] at l; rw [l2.data 0 l]; exact land (l2.own_.1 o) l) py4 (by rw [k2, k0]; exact tV) (by rw [k2, k1]; exact tR) (by rw [k2]; exact named) (by rw [k3, k0]; exact wV) (by rw [k3, k1]; exact wR)
      (fun j hj x hx => by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · exact few V (.inl rfl) x (b0.symm.trans hx)
        · exact few R (.inr (.inl rfl)) x (b1.symm.trans hx)
        · exact few to (.inr (.inr (.inl rfl))) x (b2.symm.trans hx)
        · exact few who (.inr (.inr (.inr rfl))) x (b3.symm.trans hx))
    exact ⟨g', y, y', t, En', b2.symm.trans hy, by rw [← p2]; exact hy', le_⟩
  obtain ⟨g', m, B, Wm, t, -, r⟩ := one_more b names life st hn ht on host N d (op := Life.opClaim) (v := 0) (s := Life.claim)
    (by decide +kernel) (fun e => absurd e (by decide)) hop (here := s0) iv (Kept.or (claim_kept T Y host.hashes)) (fun j x w e => by cases (only e).1) heard
    (fun B _ _ _ i hi no _ _ hV' _ _ a => none_made N d (fun j x s w e z => by
      rcases (only e).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl, -⟩
      · exact absurd iv.own (z.not_own names.prog)
      · exact absurd own (z.not_own names.prog)
      · exact quiet _ (.inl rfl) z
      · exact quiet _ (.inr rfl) z) B hi no hV' a)
    (fun B Wm => by obtain ⟨g', -, -, t, En', -⟩ := run B Wm; exact ⟨g', t, En'⟩) En hm pays le since early bk
  rw [len] at r
  have B4 : Began (inputOf W I ns data) m 4 (headOf W ns) (lenOf W ns) (dataOf W ns) data.length := by
    rw [← len]; exact B
  refine ⟨g', m, B, r.imp (fun c => ⟨B4.input_clash (input_laid (I := I) N d).1 c, c⟩)
    fun ⟨next, still, stays, P', Bs', rent', _, _, bk', on'⟩ => ⟨next, still, stays, ⟨P', Bs', rent', bk', on'⟩, ?_⟩⟩
  obtain ⟨g2, y, y', t2, -, hy, hy', le_⟩ := run B Wm
  obtain ⟨u, hu⟩ := t2.ok
  obtain rfl := t.one hu
  exact ⟨y, y', hy, by rw [after_at N s2]; exact hy', le_⟩

/-! ## An account of a dead ledger is paid -/

/-- A digest that can be read is read as its four words are. -/
theorem dgAt4_dg {g : GuestMem} (F : Flat g) {p : Nat} (r : Readable g (.ofNat p) 32) : dgAt4 g (.ofNat p) = dgOf g (.ofNat p) := by
  have one : ∀ j, j < 4 → wd g (p + 8 * j) = some (wAt g (.ofNat p + .ofNat (8 * j))) := fun j hj => by
    rw [ofNat_add]
    exact load_word F (w := .b8) fun i hi => by
      have := r (8 * j + i) (by simp only [size] at hi; omega)
      rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this
  exact dgAt4_of (one 0 (by decide)) (one 1 (by decide)) (one 2 (by decide)) (one 3 (by decide))

/-- What opens the record of an account in a state of the ledger: the roots of the done transactions and of the registry; the ledger's vault, fees, slot and bond pool; the record's six blocks; and the siblings in each tree on its way, that of the lowest digit
of its place first and each from the leaf up. Whoever has the state has it, and it is no secret. -/
structure Opened where
  done : Dg
  registry : Dg
  vault : UInt64
  fees : UInt64
  slot : UInt64
  bond : UInt64
  record : List Dg
  trees : List (List Dg)

/-- The root of the state that it is of, for the key numbered `i` and `ib` entries taken in. -/
def Opened.root (O : Opened) (i ib : Nat) : Dg :=
  chain turbo [chain turbo [climbs turbo i (chain turbo O.record) 0 O.trees, O.done, ⟨O.fees.toBitVec, BitVec.ofNat 64 ib, 0, 0⟩], O.registry, ⟨O.vault.toBitVec, O.slot.toBitVec, O.bond.toBitVec, 0⟩]

/-- The trees as the data have them: how many, and then the undermost first. -/
def treesData (l : List (List Dg)) : List UInt8 := leB 8 (.ofNat l.length) ++ l.reverse.flatMap fun s => s.flatMap dgB

/-- The instruction: its number, that the opening is in it, and the opening. -/
def escapeData (O : Opened) : List UInt8 := [.ofNat Life.opEscape, 0] ++ (dgB O.done ++ (dgB O.registry ++ (leB 8 O.vault ++ (leB 8 O.fees ++ (leB 8 O.slot ++ (leB 8 O.bond ++ (O.record.flatMap dgB ++ treesData O.trees)))))))
theorem trees_length : ∀ {l : List (List Dg)}, (∀ s ∈ l, s.length = 32) → (l.flatMap fun s => s.flatMap dgB).length = 1024 * l.length
  | [], _ => rfl
  | s :: l, h => by
    rw [List.flatMap_cons, List.length_append, digests_length, h s List.mem_cons_self, trees_length fun s hs => h s (List.mem_cons_of_mem _ hs), List.length_cons]; omega
theorem treesData_length {l : List (List Dg)} (h : ∀ s ∈ l, s.length = 32) : (treesData l).length = 8 + 1024 * l.length := by
  unfold treesData; rw [List.length_append, leB_length, trees_length fun s hs => h s (List.mem_reverse.1 hs), List.length_reverse]
theorem escapeData_length {O : Opened} (h6 : O.record.length = 6) (h32 : ∀ s ∈ O.trees, s.length = 32) : (escapeData O).length = 298 + 1024 * O.trees.length := by
  simp only [escapeData, List.length_append, leB_length, dgB_length, digests_length, h6, treesData_length h32, List.length_cons, List.length_nil]; omega

/-- **Those bytes show the account**, where the opening is of the vault's state. Its key is the first block of the record, and its place in the ledger is a hash of that. -/
theorem escape_shows {D : Nat} {P : Port} {O : Opened} {key x a' b' c' : Dg} {kd n : UInt64} {u v : BitVec 64} (F : Flat m) (r : Readable m (.ofNat D) (298 + 1024 * O.trees.length)) (b : bytesAt m (.ofNat D) (298 + 1024 * O.trees.length) = escapeData O)
    (rec : O.record = [key, x, ⟨kd.toBitVec, n.toBitVec, u, v⟩, a', b', c']) (h32 : ∀ s ∈ O.trees, s.length = 32) (few : 1 ≤ O.trees.length ∧ O.trees.length ≤ 8) (opens : P.v.root = O.root (slotOf key) P.v.inbox)
    (sol : kd ≠ 0 ∧ kd ≤ 3) (some_ : n ≠ 0) (most : n < limit) : ShowsAccount m D (298 + 1024 * O.trees.length) P n ∧ dgOf m (.ofNat (D + 98)) = key ∧ dgOf m (.ofNat (D + 130)) = x := by
  have h6 : O.record.length = 6 := by rw [rec]; rfl
  have ln := escapeData_length h6 h32
  have rd : ∀ {o n : Nat}, o + n ≤ 298 + 1024 * O.trees.length → Readable m (.ofNat (D + o)) n := fun {o n} ho k hk => by
    have := r (o + k) (by omega)
    rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this
  have b : bytesAt m (.ofNat D) (escapeData O).length = escapeData O := by rw [ln]; exact b
  have p0 := data_part (a := [.ofNat Life.opEscape]) (b := [0]) b rfl
  have p1 := data_part (a := [.ofNat Life.opEscape, 0]) (b := dgB O.done) b rfl
  have p2 := data_part (a := [.ofNat Life.opEscape, 0] ++ dgB O.done) (b := dgB O.registry) b (by simp only [escapeData, List.append_assoc]; rfl)
  have p3 := data_part (a := [.ofNat Life.opEscape, 0] ++ (dgB O.done ++ dgB O.registry)) (b := leB 8 O.vault) b (by simp only [escapeData, List.append_assoc]; rfl)
  have p4 := data_part (a := [.ofNat Life.opEscape, 0] ++ (dgB O.done ++ (dgB O.registry ++ leB 8 O.vault))) (b := leB 8 O.fees) b (by simp only [escapeData, List.append_assoc]; rfl)
  have p5 := data_part (a := [.ofNat Life.opEscape, 0] ++ (dgB O.done ++ (dgB O.registry ++ (leB 8 O.vault ++ leB 8 O.fees)))) (b := leB 8 O.slot) b (by simp only [escapeData, List.append_assoc]; rfl)
  have p6 := data_part (a := [.ofNat Life.opEscape, 0] ++ (dgB O.done ++ (dgB O.registry ++ (leB 8 O.vault ++ (leB 8 O.fees ++ leB 8 O.slot))))) (b := leB 8 O.bond) b (by simp only [escapeData, List.append_assoc]; rfl)
  have p7 := data_part (a := [.ofNat Life.opEscape, 0] ++ (dgB O.done ++ (dgB O.registry ++ (leB 8 O.vault ++ (leB 8 O.fees ++ (leB 8 O.slot ++ leB 8 O.bond)))))) (b := O.record.flatMap dgB) b (by simp only [escapeData, List.append_assoc]; rfl)
  have p8 := data_part (a := [.ofNat Life.opEscape, 0] ++ (dgB O.done ++ (dgB O.registry ++ (leB 8 O.vault ++ (leB 8 O.fees ++ (leB 8 O.slot ++ (leB 8 O.bond ++ O.record.flatMap dgB))))))) (b := treesData O.trees) (c := []) b
    (by simp only [escapeData, List.append_assoc, List.append_nil])
  simp only [List.length_append, leB_length, dgB_length, digests_length, h6, List.length_cons, List.length_nil] at p0 p1 p2 p3 p4 p5 p6 p7 p8
  rw [bytes_dg] at p1 p2
  have p1 := dgB_inj p1; have p2 := dgB_inj p2
  -- The record and the siblings, as they are read.
  have r6 := digests_of O.record (D + 98) (by rw [digests_length, h6]; exact p7)
  rw [h6] at r6
  have o6 : openRec m (D + 2) = O.record := by
    rw [← r6]; refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [show D + 2 + 96 + 32 * i = D + (98 + 32 * i) by omega, dgAt4_dg F (rd (by omega)), show D + (98 + 32 * i) = D + 98 + 32 * i by omega]
  -- How many trees, and each.
  have p8 : bytesAt m (.ofNat (D + 290)) (treesData O.trees).length = treesData O.trees := p8
  have cnt : wd m (D + 290) = some (.ofNat O.trees.length) := by
    have h := data_part (data := treesData O.trees) (a := []) (b := leB 8 (.ofNat O.trees.length)) p8 rfl
    rw [leB_length] at h
    exact word_of F h (rd (o := 290) (n := 8) (by omega))
  have ec : openCount m (D + 2) = O.trees.length := by
    unfold openCount countAt_
    rw [show D + 2 + 288 = D + 290 by omega, cnt, Option.getD_some, lit_toNat (by omega)]; omega
  have each : ∀ t (ht : t < O.trees.reverse.length), sibsAt m (D + 298 + 1024 * t) = O.trees.reverse[t] := fun t ht => by
    have all : ∀ s ∈ O.trees.reverse, s.length = 32 := fun s hs => h32 s (List.mem_reverse.1 hs)
    have lt : t < O.trees.length := by simpa using ht
    have h := data_part (data := treesData O.trees) (a := leB 8 (.ofNat O.trees.length) ++ (O.trees.reverse.take t).flatMap fun s => s.flatMap dgB) (b := O.trees.reverse[t].flatMap dgB)
      (c := (O.trees.reverse.drop (t + 1)).flatMap fun s => s.flatMap dgB) p8 (by
        unfold treesData
        conv => lhs; rw [← List.take_append_drop t O.trees.reverse, List.drop_eq_getElem_cons ht]
        simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc])
    rw [List.length_append, leB_length, trees_length fun s hs => all s (List.mem_of_mem_take hs), List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)] at h
    have d := digests_of O.trees.reverse[t] (D + 298 + 1024 * t) (by rw [show D + 298 + 1024 * t = D + 290 + (8 + 1024 * t) by omega]; exact h)
    rw [all _ (List.getElem_mem ht)] at d
    refine Eq.trans (List.map_congr_left fun i hi => ?_) d
    have hi := List.mem_range.1 hi
    rw [show D + 298 + 1024 * t + 32 * i = D + (298 + 1024 * t + 32 * i) by omega]
    exact dgAt4_dg F (rd (by omega))
  have o32 : openTrees m (D + 2) = O.trees := by
    unfold openTrees treesAt
    rw [ec, List.map_reverse]
    refine (congrArg List.reverse ?_).trans (List.reverse_reverse _)
    refine List.ext_getElem (by simp) fun t h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← each t h2]
  rw [rec] at r6
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.cons.injEq, and_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at r6
  obtain ⟨k0, k1, k2, -⟩ := r6
  have ws : ∀ {o : Nat}, o + 8 ≤ 298 → wd m (D + o) = some (wAt m (.ofNat (D + o))) := fun ho => load_word F (w := .b8) (rd (by simp only [size]; omega))
  have w := ws (o := 98) (by decide)
  have ka : (wAt m (.ofNat (D + 98))).toBitVec = key.a := by
    rw [← k0]; show _ = (wAt m (.ofNat (D + 98) + .ofNat 0)).toBitVec
    rw [show UInt64.ofNat (D + 98) + UInt64.ofNat 0 = .ofNat (D + 98) by simp]
  have k2a := congrArg Dg.a k2; have k2b := congrArg Dg.b k2
  have k2a : (wAt m (.ofNat (D + 98 + 64) + .ofNat 0)).toBitVec = kd.toBitVec := k2a
  have k2b : (wAt m (.ofNat (D + 98 + 64) + .ofNat 8)).toBitVec = n.toBitVec := k2b
  rw [ofNat_add, UInt64.toBitVec_inj] at k2a k2b
  have w0 : ∀ {o : Nat} {y : UInt64}, o + 8 ≤ 298 → bytesAt m (.ofNat (D + o)) 8 = leB 8 y → openW m (D + 2) (o - 2) = y.toBitVec ∨ o < 2 := fun {o y} ho e => by
    by_cases h2 : o < 2
    · exact .inr h2
    · refine .inl ?_
      unfold openW
      rw [show D + 2 + (o - 2) = D + o by omega, word_of F e (rd (by omega))]; rfl
  have w3 := (w0 (o := 66) (by decide) p3).resolve_right (by decide)
  have w4 := (w0 (o := 74) (by decide) p4).resolve_right (by decide)
  have w5 := (w0 (o := 82) (by decide) p5).resolve_right (by decide)
  have w6 := (w0 (o := 90) (by decide) p6).resolve_right (by decide)
  simp only [Nat.reduceSub] at w3 w4 w5 w6
  refine ⟨{ way := ?_, trees := ⟨by rw [ec]; exact few.1, by rw [ec]; exact cnt⟩, ends := by rw [ec], opens := ?_, solana := ⟨kd, ?_, sol⟩, has := ?_, some_ := some_, most := most }, k0, k1⟩
  · rw [load_word F (w := .b1) (rd (o := 1) (n := 1) (by omega))]
    have p0 : bytesAt m (.ofNat (D + 1)) 1 = [0] := p0
    simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at p0
    rw [show UInt64.ofNat (D + 1) + UInt64.ofNat 0 = .ofNat (D + 1) by simp] at p0
    simp only [wordOf]; rw [p0]; rfl
  · have kk : openKey m (D + 2) = key := by unfold openKey; rw [show D + 2 + 96 = D + 98 by omega, dgAt4_dg F (rd (o := 98) (by omega))]; exact k0
    rw [opens]
    unfold openRoot openAcc openIn openEnd Opened.root
    rw [o6, o32, kk, w3, w4, w5, w6, dgAt4_dg F (rd (o := 2) (by omega)), show D + 2 + 32 = D + 34 by omega, dgAt4_dg F (rd (o := 34) (by omega)), p1, p2]
  · rw [ws (o := 162) (by decide), show D + 162 = D + 98 + 64 + 0 by omega, k2a]
  · rw [ws (o := 170) (by decide), show D + 170 = D + 98 + 64 + 8 by omega, k2b]

/-- The transaction: who sends it, signing, and pays for the record that the account was paid; the vault; that record; the account, which may be who sends it, and signs too where `signs` says so; and the System program. -/
def escapeSlots (who V R key : Dg) (signs : Bool) : List Passed := [.new who true true, .new V false true, .new R false true, open Classical in if key = who then .again 0 else .new key signs true, .new Dg.zero false false]

/-- The record balance and recipient balances come from the same two worlds.
Only a self-funded creation charges the recipient, and then only the shortfall. -/
def EscapePaid (I R key who : Dg) (W W' : World) (cost n : UInt64) : Prop :=
  ∃ lr y y', (W R).hw aLamports = some lr ∧ (W key).hw aLamports = some y ∧
    (W' key).hw aLamports = some y' ∧ y.toNat + n.toNat = y'.toNat +
      (open Classical in if key = who ∧ ¬ (W R).own I then cost.toNat - lr.toNat else 0)

/-- The worst-case rent allowance follows by discarding the existing balance. -/
theorem EscapePaid.bound {I R key who : Dg} {W W' : World} {cost n : UInt64}
    (paid : EscapePaid I R key who W W' cost n) :
    ∃ y y', (W key).hw aLamports = some y ∧ (W' key).hw aLamports = some y' ∧
      y.toNat + n.toNat ≤ y'.toNat + (open Classical in if key = who then cost.toNat else 0) := by
  obtain ⟨lr, y, y', _, before_, after_, eq⟩ := paid
  refine ⟨y, y', before_, after_, ?_⟩
  rw [eq]
  by_cases same : key = who
  · rw [ite_eq_left same]; split <;> omega
  · simp only [same, false_and, ↓reduceIte, Nat.le_refl]

#tooth tooth_existing_record_cannot_charge :
    ∀ {I R key who : Dg} {W W' : World} {cost n y y' : UInt64}, (W R).own I →
      (W key).hw aLamports = some y → (W' key).hw aLamports = some y' →
      y'.toNat < y.toNat + n.toNat → ¬ EscapePaid I R key who W W' cost n := by
  rintro I R key who W W' cost n y y' owned before_ after_ short ⟨lr, z, z', _, hz, hz', h⟩
  obtain rfl := Option.some.inj (hz.symm.trans before_)
  obtain rfl := Option.some.inj (hz'.symm.trans after_)
  have noCharge : ¬ (key = who ∧ ¬ (W R).own I) := fun x => x.2 owned
  rw [ite_eq_right noCharge] at h
  omega

#tooth tooth_prefunded_record_overcharge :
    ∀ {I R who : Dg} {W W' : World} {cost n lr y y' : UInt64},
      (W R).hw aLamports = some lr → (W who).hw aLamports = some y → (W' who).hw aLamports = some y' →
      y'.toNat + (cost.toNat - lr.toNat) < y.toNat + n.toNat → ¬ EscapePaid I R who who W W' cost n := by
  rintro I R who W W' cost n lr y y' funds before_ after_ short ⟨l, z, z', hl, hz, hz', h⟩
  obtain rfl := Option.some.inj (hl.symm.trans funds)
  obtain rfl := Option.some.inj (hz.symm.trans before_)
  obtain rfl := Option.some.inj (hz'.symm.trans after_)
  split at h <;> omega

set_option maxHeartbeats 1600000 in
/-- **An account of the last state of a frozen vault is paid at its own address by one transaction**, that its holder or anybody sends, and that the account signs if its record is of lamports alone (`signed`): it is one more step of the program's life, the vault's books are those of a port again, and the account
receives `n` lamports less the shortfall on a new places record when funding that creation itself. `EscapePaid` gives the exact equation. Its projection bounds the deduction by the full cost for a self-payment. The account is one of
Solana's in the state that the vault has (`opens`, which whoever has the state computes) and was not paid. The opening may have a tree for each shared digit, up to three in one transaction (`few`).
`left` says that what the vault has for that state's accounts covers this one, as it does when the accounts of the state
have together what the ledger holds. -/
theorem anyone_escapes {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (hn : rs.length < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) (Py : Pays S I) {rate years : UInt64} (Rn : Rents S rate years)
    (nb : ¬ Broken turbo Q) {V : Dg} (iv : IsVault (W V) I) {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P)
    (bk : BooksOf S₀ K Q I W V P Bs rent more) (froz : P.v.frozen = true) (whole : bytesAt (W V).g (.ofNat ((W V).a + (aData + (vState + 32)))) 18 = List.replicate 18 0)
    {O : Opened} {key x a' b' c' : Dg} {kd n : UInt64} {u v : BitVec 64} (rec : O.record = [key, x, ⟨kd.toBitVec, n.toBitVec, u, v⟩, a', b', c']) (h32 : ∀ s ∈ O.trees, s.length = 32) (few_ : 1 ≤ O.trees.length ∧ O.trees.length ≤ 8) (opens : P.v.root = O.root (slotOf key) P.v.inbox)
    (sol : kd ≠ 0 ∧ kd ≤ 3) (some_ : n ≠ 0) (most : n < limit) (left : P.v.left + n.toNat ≤ P.v.taken - amt P.v.exits) (unpaid : ¬ paidAt Q P.v (slotOf key))
    {who R : Dg} {sg : Bool} (signed : x = PanZk.Zkvm.SolanaSquared.Book.emptyData → key = who ∨ sg = true) (keyless : sg = true → Nowhere S₀ Q I Vs key) (at_ : At S₀ Q I V .places (slotOf key) R) (other : ¬ (W key).own I) (apart : key ≠ V ∧ key ≠ R ∧ key ≠ Dg.zero ∧ who ≠ Dg.zero) (quiet : (W key).nobodys → Nowhere S₀ Q I Vs key)
    (signer : Nowhere S₀ Q I Vs who) (sys : Nowhere S₀ Q I Vs Dg.zero)
    (make : ¬ (W R).own I → (W R).hw aLen = some 0 ∧ (W who).nobodys ∧ (W who).hw aLen = some 0 ∧ ∃ z, (W who).hw aLamports = some z ∧ (136 * perByte rate years).toNat ≤ z.toNat)
    (full : ∀ x, x = who ∨ x = V ∨ x = R ∨ x = key ∨ x = Dg.zero → Full (W x)) (few : ∀ x, x = who ∨ x = V ∨ x = R ∨ x = key ∨ x = Dg.zero → ∀ z, (W x).hw aLamports = some z → z.toNat < 2 ^ 62)
    (heard : Heard S Q (inputOf W I (escapeSlots who V R key sg) (escapeData O))) {vm : VmState} (En : Entry vm) (hm : vm.mem = inputOf W I (escapeSlots who V R key sg) (escapeData O)) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ g' m, Begins W I (escapeSlots who V R key sg) (escapeData O) m ∧
      Life S₀ K Q I Vs out (⟨W, afterOf W (escapeSlots who V R key sg) g', now, S, inputOf W I (escapeSlots who V R key sg) (escapeData O)⟩ :: rs) now (afterOf W (escapeSlots who V R key sg) g') ∧ Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now (afterOf W (escapeSlots who V R key sg) g') ∧
        IsVault (afterOf W (escapeSlots who V R key sg) g' V) I ∧
        (∃ P' Bs' rent', BooksOf S₀ K Q I (afterOf W (escapeSlots who V R key sg) g') V P' Bs' rent' more ∧
          EscapePaid I R key who W (afterOf W (escapeSlots who V R key sg) g') (136 * perByte rate years) n ∧
          ∃ slot', slot' ≤ now ∧ Since turbo Q Nt V slot' (Settle.patient P' more) ∧ Early (rs.length + 1) now P') ∧
        ∃ y y', (W key).hw aLamports = some y ∧ (afterOf W (escapeSlots who V R key sg) g' key).hw aLamports = some y' ∧ y.toNat + n.toNat ≤ y'.toNat + (open Classical in if key = who then (136 * perByte rate years).toNat else 0) := by
  have T := host.tidy; have Y := host.system
  have hV := st.begun V iv
  have nz := names.prog
  have dv := host.derives
  have rR := bk.recs R
  obtain ⟨n13, n23, n34, n04⟩ := apart
  have n01 := (signer V hV).1
  have n02 : who ≠ R := fun e => (signer V hV).2 _ _ (e ▸ at_)
  have n12 : V ≠ R := fun e => by
    have t := (rR.says at_ (e ▸ iv.own)).1
    rw [← e] at t
    exact names_apart .places vaultTag_ (by simp [otherNames]) (Option.some.inj (t.symm.trans iv.tag))
  have n14 := (sys V hV).1.symm
  have n24 : R ≠ Dg.zero := fun e => (sys V hV).2 _ _ (e ▸ at_)
  obtain ⟨len_, el_⟩ : ∃ len_, len_ = 298 + 1024 * O.trees.length := ⟨_, rfl⟩
  have ln : (escapeData O).length = len_ := by rw [el_]; exact escapeData_length (by rw [rec]; rfl) h32
  have hop : (escapeData O)[0]? = some (.ofNat Life.opEscape) := rfl
  -- Which account is where.
  obtain ⟨last, el⟩ : ∃ last : Passed, escapeSlots who V R key sg = [.new who true true, .new V false true, .new R false true, last, .new Dg.zero false false] ∧ ((key = who ∧ last = .again 0) ∨ (key ≠ who ∧ last = .new key sg true)) := by
    by_cases e : key = who
    · exact ⟨_, rfl, .inl ⟨e, ite_eq_left e⟩⟩
    · exact ⟨_, rfl, .inr ⟨e, ite_eq_right e⟩⟩
  generalize escapeSlots who V R key sg = ns at el heard hm ⊢
  generalize hdata : escapeData O = data at ln hop heard hm ⊢
  obtain ⟨el, hl⟩ := el
  have only : ∀ {j : Nat} {x : Dg} {s w : Bool}, ns[j]? = some (Passed.new x s w) → j = 0 ∧ x = who ∨ (j = 1 ∧ x = V ∨ j = 2 ∧ x = R ∨ (j = 3 ∧ x = key ∧ key ≠ who) ∨ j = 4 ∧ x = Dg.zero) ∧ (s = true → j = 3 ∧ sg = true) := fun {j x s w} e => by
    rw [el] at e
    match j, e with
    | 0, e => cases e; exact .inl ⟨rfl, rfl⟩
    | 1, e => cases e; exact .inr ⟨.inl ⟨rfl, rfl⟩, fun h => by cases h⟩
    | 2, e => cases e; exact .inr ⟨.inr (.inl ⟨rfl, rfl⟩), fun h => by cases h⟩
    | 3, e =>
      rcases hl with ⟨-, rfl⟩ | ⟨ne, rfl⟩
      · cases e
      · cases e; exact .inr ⟨.inr (.inr (.inl ⟨rfl, rfl, ne⟩)), fun h => ⟨rfl, h⟩⟩
    | 4, e => cases e; exact .inr ⟨.inr (.inr (.inr ⟨rfl, rfl⟩)), fun h => by cases h⟩
    | j + 5, e => simp at e
  have len : ns.length = 5 := by rw [el]; rfl
  have s0 : ns[0]? = some (Passed.new who true true) := by rw [el]; rfl
  have s1 : ns[1]? = some (Passed.new V false true) := by rw [el]; rfl
  have s2 : ns[2]? = some (Passed.new R false true) := by rw [el]; rfl
  have s3 : ns[3]? = some last := by rw [el]; rfl
  have s4 : ns[4]? = some (Passed.new Dg.zero false false) := by rw [el]; rfl
  have N : Allowed W ns := by
    refine ⟨by rw [len]; decide, fun i j x _ _ _ _ a b => ?_, fun i j e => ?_, fun i x s w e => full x ?_⟩
    · rcases only a with ⟨rfl, ha⟩ | ⟨⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha, na⟩ | ⟨rfl, ha⟩, -⟩ <;> rcases only b with ⟨rfl, hb⟩ | ⟨⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb, nb⟩ | ⟨rfl, hb⟩, -⟩ <;>
        first | rfl | (exfalso; rw [ha] at hb; first | exact n01 hb | exact n01 hb.symm | exact n02 hb | exact n02 hb.symm | exact n04 hb | exact n04 hb.symm | exact n12 hb | exact n12 hb.symm | exact n13 hb | exact n13 hb.symm | exact n14 hb | exact n14 hb.symm | exact n23 hb | exact n23 hb.symm | exact n24 hb | exact n24 hb.symm | exact n34 hb | exact n34 hb.symm | exact na hb | exact nb hb.symm)
    · rw [el] at e
      match i, e with
      | 0, e | 1, e | 2, e | 4, e => cases e
      | 3, e =>
        rcases hl with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases e; exact ⟨by decide, _, _, _, s0⟩
        · cases e
      | i + 5, e => simp at e
    · rcases only e with ⟨-, r⟩ | ⟨⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r, -⟩ | ⟨-, r⟩, -⟩
      · exact .inl r
      · exact .inr (.inl r)
      · exact .inr (.inr (.inl r))
      · exact .inr (.inr (.inr (.inl r)))
      · exact .inr (.inr (.inr (.inr r)))
  have d : data.length < 2 ^ 20 := by omega
  -- The account is laid out in place 3, or where who sends it is.
  obtain ⟨p, s, sp, hp, flag⟩ : ∃ p s, ns[p]? = some (Passed.new key s true) ∧ headOf W ns 3 = headOf W ns p ∧ (x = PanZk.Zkvm.SolanaSquared.Book.emptyData → s = true) := by
    rcases hl with ⟨e, rfl⟩ | ⟨ne, rfl⟩
    · exact ⟨0, true, by rw [e]; exact s0, began_again s3 s0, fun _ => rfl⟩
    · exact ⟨3, sg, s3, rfl, fun e => (signed e).resolve_left ne⟩
  -- The handler goes through, wherever it begins.
  have run : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length →
      ∃ g' y y', Thru S 1 Life.escape m g' ∧ Ends m g' ∧ (¬ (W R).own I → wd g' (slotAt W ns 2 + aData) = some (Kit.word "SSQESCAP")) ∧ (W key).hw aLamports = some y ∧ (Acc.mk g' (slotAt W ns p)).hw aLamports = some y' ∧
        ∃ lr, (W R).hw aLamports = some lr ∧ y.toNat + n.toNat = y'.toNat +
          (open Classical in if key = who ∧ ¬ (W R).own I then (136 * perByte rate years).toNat - lr.toNat else 0) := fun {m} B Wm => by
    have prog := began_prog N d B
    have bytes := began_data N d B
    obtain ⟨p0, k0, l0, b0⟩ := began_new N d B s0
    obtain ⟨p1, k1, l1, b1⟩ := began_new N d B s1
    obtain ⟨p2, k2, l2, b2⟩ := began_new N d B s2
    obtain ⟨p3, k3, l3, b3⟩ := began_new N d B sp
    obtain ⟨p4, k4, l4, b4⟩ := began_new N d B s4
    have B' : Began (inputOf W I ns data) m 5 (headOf W ns) (lenOf W ns) (dataOf W ns) len_ := by have := B; unfold Begins at this; rwa [len, ln] at this
    rw [ln] at Wm prog bytes
    have k3 : keyOf_ m (headOf W ns) 3 = key := by unfold keyOf_ at k3 ⊢; rw [hp]; exact k3
    rw [← hp] at l3 b3
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨r1, -, held⟩ := bk.held.like (st.sound _) (began_sound B' (i := 1) (by decide)) l1 iv.len ⟨z, z, hz, b1.trans hz, Nat.le_refl _⟩
    have ri : Rec S K Q (progOf m (dataOf W ns) len_) (keyOf_ m (headOf W ns) 1) P Bs (keyOf_ m (headOf W ns) 2) ⟨m, headOf W ns 2⟩ := by
      rw [prog, k1, k2]
      exact (rec_iff dv).2 (rR.like l2 (st.sound _).small (began_sound B' (i := 2) (by decide)).small)
    obtain ⟨sh, kd98, xd⟩ := escape_shows (D := dataOf W ns) (P := P) B.flat (began_reads B' Wm (o := 0) (n := 298 + 1024 * O.trees.length) (by omega)) (by rw [← el_, bytes, hdata]) rec h32 few_ opens sol some_ most
    rw [← el_] at sh
    have sb : SignsBare m (headOf W ns) (dataOf W ns) := by
      by_cases bare : x = PanZk.Zkvm.SolanaSquared.Book.emptyData
      · right
        have f := (began_flags N d B sp).1
        rw [flag bare, ← hp] at f; exact f
      · refine .inl (Classical.byContradiction fun none_ => bare ?_)
        have w : ∀ (i : Nat) (v : UInt64), (v, i) ∈ Out.emptyData.zipIdx → i < 4 → wd m (dataOf W ns + (130 + 8 * i)) = some v := fun i v hv hi => by
          have r := began_reads B' Wm (o := 130 + 8 * i) (n := 8) (by omega)
          have hy : wd m (dataOf W ns + (130 + 8 * i)) = _ := load_word B.flat (w := .b8) r
          rw [hy]; exact congrArg some (Classical.byContradiction fun ne => none_ ⟨i, v, hv, _, hy, ne⟩)
        have w0 := w 0 0x8d0d4daa0a22a69f (by decide) (by decide); have w1 := w 1 0xd2225da9f93fa9ce (by decide) (by decide)
        have w2 := w 2 0x2963a44310df515a (by decide) (by decide); have w3 := w 3 0x6125b3c4f7c0e17f (by decide) (by decide)
        rw [← xd, ← dgAt4_dg B.flat (began_reads B' Wm (o := 130) (n := 32) (by omega)), dgAt4_of (p := dataOf W ns + 130) w0 w1 w2 w3]; rfl
    obtain ⟨yk, ek, w98⟩ : ∃ y : Nat → UInt64, keyOf_ m (headOf W ns) 3 = dg4 y ∧ ∀ j, j < 4 → wd m (dataOf W ns + (98 + 8 * j)) = some (y j) := by
      have there : ∀ j, j < 4 → ∃ x, wd m (dataOf W ns + 98 + 8 * j) = some x := fun j hj => by
        have r := began_reads B' Wm (o := 98 + 8 * j) (n := 8) (by omega)
        rw [Nat.add_assoc]; exact ⟨_, load_word B.flat (w := .b8) r⟩
      obtain ⟨y, y1, y2⟩ := words_of B.flat there
      exact ⟨y, (k3.trans kd98.symm).trans y2.symm, fun j hj => by rw [← Nat.add_assoc]; exact y1 j hj⟩
    -- The state is a ledger's of its own: 18 bytes of zeros.
    have gr : aData + growth = 10328 := rfl
    have vs : vState = 286 := rfl
    have vl : vState + 50 ≤ vaultLen := by decide
    have ivl := iv.len
    have z18 : bytesAt m (.ofNat (headOf W ns 1 + (aData + (vState + 32)))) 18 = List.replicate 18 0 := by
      rw [← whole]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      rw [ofNat_add, ofNat_add, show headOf W ns 1 + (aData + (vState + 32)) + i = headOf W ns 1 + (aData + (vState + 32 + i)) by omega, show (W V).a + (aData + (vState + 32)) + i = (W V).a + (aData + (vState + 32 + i)) by omega]
      exact l1.byte (vState + 32 + i) (by omega)
    have rdV : ∀ {o : Nat}, o < 10328 → (memOf m).rd (.ofNat (headOf W ns 1 + o)) := fun {o} ho => by
      by_cases h8 : o + 8 ≤ 10328
      · obtain ⟨y, hy⟩ := Wm.there B' (i := 1) (by decide) (o := o) (by omega)
        have := (load_some B.flat hy).1 0 (by decide)
        rwa [ofNat_add, Nat.add_zero] at this
      · obtain ⟨y, hy⟩ := Wm.there B' (i := 1) (by decide) (o := 10320) (by omega)
        have := (load_some B.flat hy).1 (o - 10320) (by simp only [size]; omega)
        rwa [ofNat_add, Nat.add_assoc, show 10320 + (o - 10320) = o by omega] at this
    have rdZ : ∀ {o k : Nat}, o + k ≤ 18 → Readable m (.ofNat (headOf W ns 1 + (aData + (vState + 32)) + o)) k := fun {o k} ho i hi => by
      rw [ofNat_add, Nat.add_assoc, Nat.add_assoc]; exact rdV (by have : aData = 88 := rfl; omega)
    have wz : ∀ {a c : List UInt8}, List.replicate 18 (0 : UInt8) = a ++ (List.replicate 8 0 ++ c) → a.length ≤ 10 → wd m (headOf W ns 1 + (aData + (vState + 32)) + a.length) = some 0 := fun {a c} e ho => by
      refine word_of B.flat ?_ (rdZ (by omega))
      have h := data_part (data := List.replicate 18 0) (by rw [List.length_replicate]; exact z18) e
      rw [List.length_replicate] at h
      exact h.trans rfl
    have half : m.load .b2 (.ofNat (headOf W ns 1 + (aData + (vState + 48)))) = some 0 := by
      have e : List.replicate 18 (0 : UInt8) = List.replicate 16 0 ++ (List.replicate 2 0 ++ []) := rfl
      have h := data_part (data := List.replicate 18 0) (by rw [List.length_replicate]; exact z18) e
      rw [List.length_replicate, List.length_replicate, show headOf W ns 1 + (aData + (vState + 32)) + 16 = headOf W ns 1 + (aData + (vState + 48)) by omega] at h
      have r := rdZ (o := 16) (k := 2) (by decide)
      rw [show headOf W ns 1 + (aData + (vState + 32)) + 16 = headOf W ns 1 + (aData + (vState + 48)) by omega] at r
      rw [load_word B.flat (w := .b2) r]
      simp only [bytesAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.replicate, List.cons.injEq, and_true] at h
      obtain ⟨h0, h1⟩ := h
      rw [show UInt64.ofNat (headOf W ns 1 + (aData + (vState + 48))) + UInt64.ofNat 0 = .ofNat (headOf W ns 1 + (aData + (vState + 48))) by simp] at h0
      simp only [wordOf]
      rw [h0, show (memOf m).byte (.ofNat (headOf W ns 1 + (aData + (vState + 48))) + 1) = 0 from h1]; rfl
    have ptr : ∀ i j, i < 5 → j < 5 → i ≠ j → ¬ (i = 0 ∧ j = 3) → ¬ (i = 3 ∧ j = 0) → headOf W ns i ≠ headOf W ns j := fun i j hi hj ne c1 c2 e => by
      have ke : keyOf_ m (headOf W ns) i = keyOf_ m (headOf W ns) j := by unfold keyOf_; rw [e]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        first | exact ne rfl | exact c1 ⟨rfl, rfl⟩ | exact c2 ⟨rfl, rfl⟩ | (simp only [k0, k1, k2, k3, k4] at ke; first | exact n01 ke | exact n01 ke.symm | exact n02 ke | exact n02 ke.symm | exact n04 ke | exact n04 ke.symm | exact n12 ke | exact n12 ke.symm | exact n13 ke | exact n13 ke.symm | exact n14 ke | exact n14 ke.symm | exact n23 ke | exact n23 ke.symm | exact n24 ke | exact n24 ke.symm | exact n34 ke | exact n34 ke.symm)
    obtain ⟨g', y, y', t, En', name, hy, hy', lr, lr1, eq⟩ := Life.escape_accepted Sv (by rw [prog]; exact Py) Rn T Y B' Wm (by rw [prog]; exact IsVault.ours Wm B' (by decide) (iv.like l1)) held
      (by have := reached_kept (port_reached since); exact this) froz ⟨by have := wz (a := []) (c := List.replicate 10 0) rfl (by decide); exact this, by
        have := wz (a := List.replicate 8 0) (c := [0, 0]) rfl (by decide)
        rw [List.length_replicate, Nat.add_assoc, Nat.add_assoc] at this; exact this, half⟩ sh sb
      (fun j hj => by
        rw [key_words (i := 3) Wm B' (by decide) ek hj, w98 j hj])
      (fun o => other (l3.own_.1 (by rw [prog] at o; exact o))) left (by rw [k3]; exact unpaid) (by rw [prog, k1, k2, k3]; exact (at_iff dv).2 at_) ri
      (fun no => by
        rw [prog] at no
        have no' : ¬ (W R).own I := fun o => no (l2.own_.2 o)
        obtain ⟨e1, e2, e3, z, e4, e5⟩ := make no'
        exact ⟨began_plain N d B s2 (rR.unsaid at_ no').1 e1, began_plain N d B s0 e2 e3, (began_flags N d B s0).1, z, b0.trans e4, e5⟩)
      (fun j hj => key_words (i := 4) Wm B' (by decide) (k4.trans dg4_zeros.symm) hj) ptr (by rw [k3, k1]; exact n13) (by rw [k3, k2]; exact n23)
      (fun j hj x hx => by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
        · exact few who (.inl rfl) x (b0.symm.trans hx)
        · exact few V (.inr (.inl rfl)) x (b1.symm.trans hx)
        · exact few R (.inr (.inr (.inl rfl))) x (b2.symm.trans hx)
        · exact few key (.inr (.inr (.inr (.inl rfl)))) x (b3.symm.trans hx)
        · exact few Dg.zero (.inr (.inr (.inr (.inr rfl)))) x (b4.symm.trans hx))
    refine ⟨g', y, y', t, En', fun no => by rw [← p2]; exact name fun o => no (l2.own_.1 (by rw [prog] at o; exact o)), b3.symm.trans hy, by rw [← p3, ← hp]; exact hy', lr, b2.symm.trans lr1, ?_⟩
    have same_key : headOf W ns 3 = headOf W ns 0 ↔ key = who := by
      constructor
      · intro c; unfold keyOf_ at k3 k0; rw [← k3, ← k0, c]
      · intro c
        rcases hl with ⟨-, rfl⟩ | ⟨ne, -⟩
        · exact began_again s3 s0
        · exact absurd c ne
    rw [prog] at eq
    have fee : (headOf W ns 3 = headOf W ns 0 ∧ ¬ (Acc.mk m (headOf W ns 2)).own I) ↔
        (key = who ∧ ¬ (W R).own I) := and_congr same_key (not_congr l2.own_)
    by_cases charge : key = who ∧ ¬ (W R).own I
    · rw [ite_eq_left charge]; rw [ite_eq_left (fee.mpr charge)] at eq; exact eq
    · rw [ite_eq_right charge]; rw [ite_eq_right (mt fee.mp charge)] at eq; exact eq
  obtain ⟨g', m, B, Wm, t, -, r⟩ := one_more b names life st hn ht on host N d (op := Life.opEscape) (v := 1) (s := Life.escape)
    (by decide +kernel) (fun e => absurd e (by decide)) hop (here := s1) iv (Sure.or (escape_sure T Y nb)) (fun j x w e => by
      rcases only e with ⟨-, rfl⟩ | ⟨r, q⟩
      · exact signer
      · obtain ⟨rfl, hs⟩ := q rfl
        rcases r with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact keyless hs
        · exact absurd h (by decide)) heard
    (fun {m u} B Wm wk lv i hi no _ U hU t n' a => by
      obtain ⟨j, x, s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B hi
      rw [h3] at a
      have no' := (sh.like B.flat fu).1.nobodys_.1 no
      rcases only h1 with ⟨-, rfl⟩ | ⟨⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl⟩, -⟩
      · exact absurd a ((signer U hU).2 t n')
      · exact absurd iv.own (no'.not_own nz)
      · obtain ⟨-, rfl, -⟩ := names.two hU hV a at_
        obtain ⟨g', -, -, t', -, name, -⟩ := run B Wm
        obtain rfl := left_by N d (op := Life.opEscape) (s := Life.escape) (by decide +kernel) hop B wk t' lv
        rw [h2]; exact name (no'.not_own nz)
      · exact absurd a ((quiet no' U hU).2 t n')
      · exact absurd a ((sys U hU).2 t n'))
    (fun B Wm => by obtain ⟨g', -, -, t, En', -⟩ := run B Wm; exact ⟨g', t, En'⟩) En hm pays le since early bk
  obtain ⟨next, still, stays, P', Bs', rent', _, _, bk', on'⟩ := r.resolve_left id
  obtain ⟨g2, y, y', t2, -, -, hy, hy', lr, lr1, eq⟩ := run B Wm
  obtain ⟨u, hu⟩ := t2.ok
  have sameRun := t.one hu
  subst g2
  have paid : (afterOf W ns g' key).hw aLamports = some y' := by rw [after_at N sp]; exact hy'
  have credit : EscapePaid I R key who W (afterOf W ns g') (136 * perByte rate years) n :=
    ⟨lr, y, y', lr1, hy, paid, eq⟩
  exact ⟨g', m, B, next, still, stays, ⟨P', Bs', rent', bk', credit, on'⟩, credit.bound⟩
end
#assert_std_axioms Began.input_clash tooth_foreign_claim_memory anyone_claims EscapePaid.bound anyone_escapes tooth_existing_record_cannot_charge tooth_prefunded_record_overcharge
end SolanaLift.Vault
