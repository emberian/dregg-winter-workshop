-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Written

/-!
# After an invocation the two memories are one again

When the callee has run, each region gets its account's data as it is then. `settled`: the older buffer, into which the older runtime wrote the accounts that the callee could write, is this memory uncut, and between the memories and the accounts all is again as `Worlds` says.
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false
attribute [local irreducible] near

/-- The memory `b` when every account's region has what the account has, and may be written if the program may change it. -/
def refreshed (regions : Array RegionDesc) (instr : InstrInfo) (U' : TxnCtx) (b : Memory) : Memory :=
  { b with resizeDelta := U'.resizeDelta, input := b.input.mapIdx fun i r => match regions[i]? with
    | some d => match d.account with
      | some j => { r with data := (acctOf U' instr j).data, writable := (U'.canDataBeChanged instr j).isOk }
      | none => r
    | none => r }

section
variable {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {lag : Nat} {ch : Chained regions} {ne : 0 < regions.size}

/-- The region's place in the buffer has the account's bytes when its length is changed, if what is cut off was zeros. -/
theorem Part.resize {P : Plan} {B : ByteArray} {i : Nat} {r r' : InputRegion} (p : Part P B i r) {n : Nat} (hn : n ≤ P.room i) (tidy : ∀ k, n ≤ k → k < r.data.size → r.data.get! k = 0) (e : r'.data = sized r.data n)
    (h : r'.vaddrOffset = r.vaddrOffset ∧ r'.addressSpaceReserved = r.addressSpaceReserved ∧ r'.hostBase = r.hostBase) : Part P B i r' := by
  have s : r'.data.size = n := by rw [e, sized_size]
  refine ⟨h.1.trans p.place, h.2.1.trans p.room, by omega, fun k hk => ?_, fun k h1 h2 => ?_, by rw [h.2.2]; exact p.host⟩
  · rw [e]
    unfold sized
    by_cases c : k < r.data.size
    · rw [Cpi.get_append _ _ _ (by simp only [ByteArray.size_extract, Path.zeros_size]; omega), ite_eq_left (by simp only [ByteArray.size_extract]; omega), Cpi.get_extract _ _ _ _ (by omega), Nat.zero_add]
      exact p.same k c
    · rw [Cpi.get_append _ _ _ (by simp only [ByteArray.size_extract, Path.zeros_size]; omega), ite_eq_right (by simp only [ByteArray.size_extract]; omega), Cpi.get_zeros]
      exact p.zero k (by omega) (by omega)
  · by_cases c : k < r.data.size
    · rw [p.same k c]; exact tidy k (by omega) c
    · exact p.zero k (by omega) h2

theorem sums_four {α : Type} {f g h k : α → Nat} : ∀ (l : List α), (∀ x ∈ l, f x + g x = h x + k x) → (l.map f).sum + (l.map g).sum = (l.map h).sum + (l.map k).sum
  | [], _ => rfl
  | x :: l, e => by
    have := e x (List.mem_cons_self ..)
    have := sums_four l fun y m => e y (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]; omega

/-- The account `k` keeps its data, its owner and its flag. -/
def Rests (T U : TxnCtx) (k : Nat) : Prop := ∀ x y : Account, T.accounts[k]? = some x → U.accounts[k]? = some y → y.data = x.data ∧ y.owner = x.owner ∧ y.executable = x.executable

/-- What the callee did, seen from the caller: `U` and `U'` are the accounts before it ran and `V`, `V'` after, over the one buffer and over regions. -/
structure Ran (instr : InstrInfo) (es : Array Entry) (L : Nat → Prop) (U U' V V' : TxnCtx) : Prop where
  tables : Tables L V V'
  slack : V'.resizeDelta - V.resizeDelta = U'.resizeDelta - U.resizeDelta
  cap : V'.resizeDelta ≤ maxAccountDataAllocsPerTxn
  size : V'.accounts.size = U'.accounts.size
  /-- It changed the data and the owner of accounts alone that it could write. -/
  still : ∀ k, (∀ (p : Nat) (e : Entry), es[p]? = some e → e.w = true → idxOf instr e.j ≠ k) → Rests U V k ∧ Rests U' V' k

/-- **After an invocation the two memories are one again.** `T'` is the table before anything, and `T₁` when the runtime has looked. -/
theorem settled (K : Known T₀ instr regions metas) {amb : Nat → Prop} {T T' T₁ U U' V V' : TxnCtx} {a₀ b₀ a b : Memory} {es : Array Entry} {cas' : Array CallerAccount} {fl : Array Bool}
    (W : Worlds lag T₀ instr regions amb T T' a₀ b₀) (n : regions.size = b₀.input.size) (P₁ : Pair lag instr regions (Loose amb instr T') T T₁)
    (looked : ∀ j m h d (r : InputRegion) (x : Account), j < instr.accounts.size → Fresh instr j → Placed T₀ instr regions j m h d → b₀.input[m + 1]? = some r → T₁.accounts[idxOf instr j]? = some x → r.data = x.data ∧ T₁.canDataBeChanged instr j = T'.canDataBeChanged instr j)
    (program : V'.programKey? instr = T₁.programKey? instr) (tsize : U'.accounts.size = T₁.accounts.size) (one_es : ∀ (p p' : Nat) (e e' : Entry), es[p]? = some e → es[p']? = some e' → e.j = e'.j → e = e')
    (fresh_es : ∀ (p : Nat) (e : Entry), es[p]? = some e → e.j < instr.accounts.size ∧ Fresh instr e.j ∧ e.n ≤ (acctOf T₀ instr e.j).data.size + 10240)
    (tidy : ∀ (p : Nat) (e : Entry) (x : Account), es[p]? = some e → T₁.accounts[idxOf instr e.j]? = some x → ∀ k, e.n ≤ k → k < x.data.size → x.data.get! k = 0) (Y : Synced lag instr regions (Loose amb instr T') es T T₁ es.size fl U U')
    (R : Ran instr es (fun k => Loose amb instr T' k ∧ ∀ (p : Nat) (e : Entry), p < es.size → es[p]? = some e → k ≠ idxOf instr e.j) U U' V V') {d₀ : Int} (I : Turns (planOf regions ch ne) T₀ instr regions V' es cas' d₀ b₀ es.size a b) :
    Worlds lag T₀ instr regions amb V V' { a with resizeDelta := V.resizeDelta } (refreshed regions instr V' b) ∧ Cut (planOf regions ch ne) { a with resizeDelta := V.resizeDelta } (refreshed regions instr V' b) := by
  classical
  -- What is so of each account of the instruction.
  have each : ∀ j, j < instr.accounts.size → Fresh instr j → ∃ m h d r x v' v, Placed T₀ instr regions j m h d ∧ b₀.input[m + 1]? = some r ∧ b.input[m + 1]? = some r ∧ T₁.accounts[idxOf instr j]? = some x ∧ r.data = x.data ∧
      V'.accounts[idxOf instr j]? = some v' ∧ V.accounts[idxOf instr j]? = some v ∧ v.data.size ≤ v'.data.size ∧ (acctOf V instr j).data.size + (acctOf U' instr j).data.size = (acctOf V' instr j).data.size + (acctOf U instr j).data.size ∧
      ((∃ (p : Nat) (e : Entry), es[p]? = some e ∧ e.j = j ∧ e.w = true) ∨ (∃ q, q ≤ (acctOf T₀ instr j).data.size + 10240 ∧ (∀ k, q ≤ k → k < r.data.size → r.data.get! k = 0) ∧ v'.data = sized r.data q)) ∧
      ((¬ ∃ (p : Nat) (e : Entry), es[p]? = some e ∧ e.j = j) → v'.data = x.data ∧ v'.owner = x.owner ∧ v'.executable = x.executable) := fun j hj fj => by
    obtain ⟨m, h, d, p, -⟩ := K.table.placed j hj fj
    obtain ⟨r, a', hr, ha, w, nw, g⟩ := W.region j m h d hj fj p
    obtain ⟨x, hx⟩ := P₁.there j hj fj
    have hs : idxOf instr j < V'.accounts.size := by rw [R.size, tsize]; exact (Array.getElem?_eq_some_iff.1 hx).1
    have hv := Array.getElem?_eq_getElem hs
    generalize V'.accounts[idxOf instr j] = v' at hv
    obtain ⟨v, hv0⟩ := R.tables.get hv
    obtain ⟨r', e1, -, -, e4⟩ := I.evo.parts _ _ hr
    obtain rfl := e4 ⟨d, j, p.data, p.dataOf.2.1⟩
    have dx := (looked j m h d _ x hj fj p hr hx).1
    have idx : ∀ (q : Nat) (e : Entry), es[q]? = some e → idxOf instr e.j = idxOf instr j → e.j = j := fun q e he c => fresh_one K.few (fresh_es q e he).1 hj (fresh_es q e he).2.1 fj c
    by_cases en : ∃ (q : Nat) (e : Entry), es[q]? = some e ∧ e.j = j
    · obtain ⟨q, e, he, ej⟩ := en
      have hq := (Array.getElem?_eq_some_iff.1 he).1
      obtain ⟨x2, y, _, hx2, hy, dy, -, -, -⟩ := Y.each q e hq he
      rw [ej, hx] at hx2; cases hx2
      rw [ej] at hy
      have no2 : ¬ (Loose amb instr T' (idxOf instr j) ∧ ∀ (p : Nat) (e : Entry), p < es.size → es[p]? = some e → idxOf instr j ≠ idxOf instr e.j) := fun c => c.2 q e hq he (by rw [ej])
      have sv := (R.tables.acct _ _ _ hv0 hv).2.2.2 no2
      obtain ⟨u, hu⟩ := Y.pair.same.get hy
      have su := (Y.pair.same.acct _ _ _ hu hy).2.2.2 no2
      refine ⟨m, h, d, _, x, v', v, p, hr, e1, hx, dx, hv, hv0, by rw [sv]; exact Nat.le_refl _, by rw [get_acct hv0, get_acct hy, get_acct hv, get_acct hu, sv, su], ?_, fun c => (c ⟨q, e, he, ej⟩).elim⟩
      by_cases ew : e.w = true
      · exact .inl ⟨q, e, he, ej, ew⟩
      · have st := (R.still (idxOf instr j) fun q' e' he' w' c => ew (by rw [← one_es q' q e' e he' he ((idx q' e' he' c).trans ej.symm)]; exact w')).2 y v' hy hv
        refine .inr ⟨e.n, by have := (fresh_es q e he).2.2; rw [ej] at this; exact this, fun k h1 h2 => ?_, by rw [st.1, dy, dx]⟩
        rw [dx] at h2 ⊢; exact tidy q e x he (by rw [ej]; exact hx) k h1 h2
    · have no : ∀ (q : Nat) (e : Entry), es[q]? = some e → idxOf instr e.j ≠ idxOf instr j := fun q e he c => en ⟨q, e, he, idx q e he c⟩
      obtain ⟨s1, s2⟩ := R.still (idxOf instr j) fun q e he _ => no q e he
      have t1 := (Y.rest (idxOf instr j) fun q e _ he => (no q e he).symm).1
      have hu' := t1.trans hx
      obtain ⟨u, hu⟩ := Y.pair.same.get hu'
      have s1 := s1 u v hu hv0
      have s2 := s2 x v' hu' hv
      have g2 := Y.pair.grown j hj fj
      rw [get_acct hu, get_acct hu'] at g2
      refine ⟨m, h, d, _, x, v', v, p, hr, e1, hx, dx, hv, hv0, by rw [s1.1, s2.1]; exact g2, by rw [get_acct hv0, get_acct hu', get_acct hv, get_acct hu, s1.1, s2.1]; omega, .inr ⟨x.data.size, ?_, fun k h1 h2 => by rw [dx] at h2; omega, by rw [dx, s2.1]; exact (sized_self _).symm⟩, fun _ => s2⟩
      have pt := I.cut.parts (m + 1)
      have sn : soon regions instr V' es es.size (m + 1) = none := soon_new p fun q e _ he c => en ⟨q, e, he, c⟩
      have := (pt _ (by rw [later_get, e1, sn]; rfl)).fits
      rw [(place_of p.data).2, p.dataAt.2.2] at this
      rw [← dx]; exact this
  have n' : b.input.size = b₀.input.size := I.evo.count
  -- What each region has then.
  have now : ∀ {j m h d r v'}, Placed T₀ instr regions j m h d → b.input[m + 1]? = some r → V'.accounts[idxOf instr j]? = some v' → (refreshed regions instr V' b).input[m + 1]? = some { r with data := v'.data, writable := (V'.canDataBeChanged instr j).isOk } := fun {j m h d r v'} p e1 hv => by
    simp only [refreshed, Array.getElem?_mapIdx, e1, Option.map_some, p.data, p.dataOf.2.1, get_acct hv]
  have plainly : ∀ (k : Nat) (d : RegionDesc), regions[k]? = some d → d.account = none → (refreshed regions instr V' b).input[k]? = b.input[k]? := fun k d hd ha => by
    simp only [refreshed, Array.getElem?_mapIdx, hd, ha]
    cases b.input[k]? <;> rfl
  have unnamed : ∀ j, j < instr.accounts.size → Fresh instr j → (¬ ∃ (p : Nat) (e : Entry), es[p]? = some e ∧ e.j = j) → V'.canDataBeChanged instr j = T'.canDataBeChanged instr j := fun j hj fj no => by
    obtain ⟨m, h, d, r, x, v', v, p, hr, -, hx, -, hv, -, -, -, -, st⟩ := each j hj fj
    rw [← (looked j m h d r x hj fj p hr hx).2, change_eq hj hv, change_eq hj hx, (st no).2.1, program]
  refine ⟨⟨R.tables.weaken fun k x x' hx hx' l => .inl ?_, rfl, ?_, R.cap, fun k d r hd hr no => ?_, fun k d r hd hr no => ?_, fun j m h d hj fj p => ?_⟩, ⟨I.cut.rodata, I.cut.stack, I.cut.heap, I.cut.one, I.cut.long, by simpa [refreshed, later] using I.cut.count, fun i r hr => ?_⟩⟩
  · obtain ⟨l, no⟩ := l
    rcases l with l | ⟨j, hj, fj, rfl, c⟩
    · exact .inl l
    · refine .inr ⟨j, hj, fj, rfl, ?_⟩
      rw [unnamed j hj fj fun ⟨p, e, he, ej⟩ => no p e (Array.getElem?_eq_some_iff.1 he).1 he (by rw [ej])]; exact c
  · -- What they grew by is counted the same.
    have total_ : total (refreshed regions instr V' b) = tableSum instr regions V' := by
      unfold total tableSum
      congr 1
      apply List.ext_getElem? fun k => ?_
      simp only [List.getElem?_map, Array.getElem?_toList]
      cases hd : regions[k]? with
      | none =>
        rw [Array.getElem?_eq_none (by have := Array.getElem?_eq_none_iff.1 hd; simp only [refreshed, Array.size_mapIdx]; omega)]; rfl
      | some d =>
        have hk := (Array.getElem?_eq_some_iff.1 hd).1
        rcases K.table.of_ k d hd with x | ⟨j, m, h, hj, f, e, p, -⟩
        · rw [plainly k d hd x.2.1]
          obtain ⟨r', e1, -, e3, -⟩ := I.evo.parts k _ (Array.getElem?_eq_getElem (show k < b₀.input.size by omega))
          rw [e1]
          simp only [Option.map_some, x.2.1, Option.some.injEq]
          rw [e3]; exact W.plain k d _ hd (Array.getElem?_eq_getElem _) x.2.1
        · obtain ⟨_, _, _, r, x, v', v, p', -, e1, -, -, hv, -⟩ := each j hj f
          have hb : b.input[m + 1]? = some b.input[m + 1] := Array.getElem?_eq_getElem (by omega)
          rw [e, now p hb hv]
          simp only [Option.map_some, p.dataOf.2.1, get_acct hv]
    have four : tableSum instr regions V + tableSum instr regions U' = tableSum instr regions V' + tableSum instr regions U := by
      refine sums_four _ fun d hd => ?_
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
      rw [Array.getElem?_toList] at hk
      cases hc : d.account with
      | none => rfl
      | some j =>
        dsimp only
        rcases K.table.of_ k d hk with x | ⟨j', m, h, hj, f, e, p, -⟩
        · rw [x.2.1] at hc; cases hc
        · obtain rfl : j' = j := by have := p.dataOf.2.1; rw [hc] at this; exact (Option.some.inj this).symm
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, g, _⟩ := each j' hj f
          exact g
    have c := Y.pair.count
    have sl := R.slack
    show V.resizeDelta - _ + (lag : Int) = V'.resizeDelta - _
    rw [total_]; omega
  · rw [plainly k d hd no] at hr
    have hk : k < b₀.input.size := by rw [← n']; exact (Array.getElem?_eq_some_iff.1 hr).1
    obtain ⟨r', e1, -, e3, -⟩ := I.evo.parts k _ (Array.getElem?_eq_getElem hk)
    rw [hr] at e1; cases e1
    exact e3.trans (W.plain k d _ hd (Array.getElem?_eq_getElem hk) no)
  · rw [plainly k d hd no] at hr
    have hk : k < b₀.input.size := by rw [← n']; exact (Array.getElem?_eq_some_iff.1 hr).1
    obtain ⟨r', e1, e2, -⟩ := I.evo.parts k _ (Array.getElem?_eq_getElem hk)
    rw [hr] at e1; cases e1
    exact e2.trans (W.headers k d _ hd (Array.getElem?_eq_getElem hk) no)
  · obtain ⟨m', h', d', r, x, v', v, p', -, e1, -, -, hv, hv0, le, -⟩ := each j hj fj
    obtain rfl : m' = m := by have := K.table.one _ _ _ _ j p'.data p.data p'.dataOf.2.1 p.dataOf.2.1; omega
    exact ⟨_, v', now p e1 hv, hv, rfl, fun _ => rfl, by rw [get_acct hv0]; exact le⟩
  · have hi : i < b.input.size := by have := (Array.getElem?_eq_some_iff.1 hr).1; simpa [refreshed] using this
    have hd : regions[i]? = some regions[i] := Array.getElem?_eq_getElem (by omega)
    rcases K.table.of_ i _ hd with x | ⟨j, m, h, hj, f, e, p, -⟩
    · rw [plainly i _ hd x.2.1] at hr
      exact I.cut.parts i r (by rw [later_get, hr, soon_free hd x.2.1]; rfl)
    · subst e
      obtain ⟨m', h', d', r₀, x, v', v, p', -, e1, -, dx, hv, -, -, -, way, -⟩ := each j hj f
      obtain rfl : m' = m := by have := K.table.one _ _ _ _ j p'.data p.data p'.dataOf.2.1 p.dataOf.2.1; omega
      rw [now p e1 hv] at hr
      cases hr
      by_cases wr : ∃ (q : Nat) (e : Entry), es[q]? = some e ∧ e.j = j ∧ e.w = true
      · obtain ⟨q, e, he, ej, ew⟩ := wr
        have sn : soon regions instr V' es es.size (m' + 1) = some v'.data := by
          simp only [soon, p.data, p.dataOf.2.1]
          rw [ite_eq_left ⟨q, e, (Array.getElem?_eq_some_iff.1 he).1, he, ej, ew⟩, get_acct hv]
        have q := I.cut.parts (m' + 1) _ (by rw [later_get, e1, sn]; rfl)
        exact ⟨q.place, q.room, q.fits, q.same, q.zero, q.host⟩
      · have sn : soon regions instr V' es es.size (m' + 1) = none := by
          simp only [soon, p.data, p.dataOf.2.1]
          rw [ite_eq_right fun ⟨q, e, _, h1, h2, h3⟩ => wr ⟨q, e, h1, h2, h3⟩]
        have q := I.cut.parts (m' + 1) _ (by rw [later_get, e1, sn]; rfl)
        obtain ⟨n, hn, tail, hdata⟩ := way.resolve_left wr
        exact q.resize (n := n) (by rw [(place_of p.data).2, p.dataAt.2.2]; exact hn) tail hdata ⟨rfl, rfl, rfl⟩

end
#assert_std_axioms settled
end SolanaLift.Layout
