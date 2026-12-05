import PanZk.Zkvm.XorAnd

/-! # XOR-AND circuits as Boolean quadratic systems

A Boolean quadratic system (BQS, Praxis Definition 4.1) over `F_q`, `q` the BN254 group order,
is a list of constraints `sum_f a_f(u) b_f(u) = c(u)` in unknowns `u_1, u_2, ...` with `u_0 = 1`.
Praxis's QAP enforces Booleanity, so a solution is a Boolean assignment; here an assignment is
`u : Nat → Bool`, and wire `0` of a form reads `1`.

`toBqs` translates a panzk XOR-AND circuit (`PanZk.Zkvm.XorAnd.Circuit`) with some inputs fixed
to public bits and some outputs required to be public bits. Every circuit wire becomes a *bit
form*: a constant, an unknown `u_i`, or `1 - u_i`. A row `w(out) = A(w) B(w) + C(w)` becomes the
product constraint `a * b = d`, where `a`, `b` are the parities of `A`, `B` and `d` the parity of
`C + out`, for a fresh unknown `out`. A parity of two or more non-constant bit forms takes one
linear constraint `sum + c = p + 2 sum_j 2^j h_j` with fresh `p, h`.

`toBqs_sound`: from any assignment satisfying the system, reading each wire's bit form gives an
assignment of the circuit's wires that satisfies `Sat`, agrees with the fixed inputs, and gives
the required outputs. With `sha256_xorand_sound` this says a BQS solution for the SHA-256
compression statement is a block that compresses to the required state.

The Rust translation (`crates/witness-enc/src/xorand.rs`) builds the same constraints in the same
order; a test there compares it with this file's output on the SHA-256 circuit. -/

namespace WitnessEnc

open PanZk.Zkvm.XorAnd (Lin Row Circuit Sat)

set_option autoImplicit false

/-- The order of BN254's groups. -/
def Q : Int := 21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- A linear form: `(unknown, coefficient)` pairs; unknown `0` is the constant `1`. -/
abbrev Form := List (Nat × Int)

def xv (u : Nat → Bool) (i : Nat) : Int := if i = 0 then 1 else if u i then 1 else 0

def Form.eval (u : Nat → Bool) : Form → Int
  | [] => 0
  | (i, c) :: f => c * xv u i + Form.eval u f

@[simp] theorem Form.eval_nil (u : Nat → Bool) : Form.eval u [] = 0 := rfl
@[simp] theorem Form.eval_cons (u : Nat → Bool) (i : Nat) (c : Int) (f : Form) :
    Form.eval u ((i, c) :: f) = c * xv u i + Form.eval u f := rfl

theorem Form.eval_append (u : Nat → Bool) (f g : Form) :
    Form.eval u (f ++ g) = Form.eval u f + Form.eval u g := by
  induction f with
  | nil => simp
  | cons x f ih => obtain ⟨i, c⟩ := x; simp [ih]; omega

/-- One constraint `sum_f a_f b_f = c`. -/
structure Con where
  prods : List (Form × Form)
  c : Form
  deriving Repr

def prodSum (u : Nat → Bool) : List (Form × Form) → Int
  | [] => 0
  | (a, b) :: ps => a.eval u * b.eval u + prodSum u ps

/-- A constraint holds over `F_q`. -/
def Con.Holds (u : Nat → Bool) (k : Con) : Prop := (prodSum u k.prods - k.c.eval u) % Q = 0

/-- An assignment satisfies a system when every constraint holds. -/
def BqsSat (cs : List Con) (u : Nat → Bool) : Prop := ∀ k ∈ cs, k.Holds u

/-! ## Bit forms -/

inductive BitF where
  | const (b : Bool)
  | pos (i : Nat)
  | neg (i : Nat)
  deriving DecidableEq, Repr, Inhabited

def BitF.val (u : Nat → Bool) : BitF → Bool
  | .const b => b
  | .pos i => u i
  | .neg i => !u i

def BitF.form : BitF → Form
  | .const b => if b then [(0, 1)] else []
  | .pos i => [(i, 1)]
  | .neg i => [(0, 1), (i, -1)]

def BitF.isConst : BitF → Bool
  | .const _ => true
  | _ => false

def BitF.flip : BitF → BitF
  | .const b => .const (!b)
  | .pos i => .neg i
  | .neg i => .pos i

/-- The unknowns a bit form reads are all nonzero. -/
def BitF.Ok : BitF → Prop
  | .const _ => True
  | .pos i => i ≠ 0
  | .neg i => i ≠ 0

theorem BitF.eval_form (u : Nat → Bool) (t : BitF) (h : t.Ok) :
    t.form.eval u = if t.val u then 1 else 0 := by
  cases t with
  | const b => cases b <;> simp [BitF.form, BitF.val, xv]
  | pos i =>
    simp only [BitF.Ok] at h
    cases hu : u i <;> simp [BitF.form, BitF.val, xv, h, hu]
  | neg i =>
    simp only [BitF.Ok] at h
    cases hu : u i <;> simp [BitF.form, BitF.val, xv, h, hu]

@[simp] theorem BitF.val_flip (u : Nat → Bool) (t : BitF) : t.flip.val u = !t.val u := by
  cases t <;> simp [BitF.flip, BitF.val]

theorem BitF.flip_ok (t : BitF) (h : t.Ok) : t.flip.Ok := by
  cases t <;> simp_all [BitF.flip, BitF.Ok]

/-! ## The parity gadget -/

/-- `bits m` is the least number of bits for `m`. -/
def bitLen (m : Nat) : Nat := if m = 0 then 0 else Nat.log2 m + 1

/-- `sum_{j < m} 2^(j+1) u_{base+j}` as a form. -/
def highForm (base : Nat) : Nat → Form
  | 0 => []
  | m + 1 => highForm base m ++ [(base + m, (2 : Int) ^ (m + 1))]

/-- The sum of the bit forms of `ts` and the constant `c`. -/
def sumForm (ts : List BitF) (c : Bool) : Form :=
  (if c then [(0, 1)] else []) ++ (ts.map BitF.form).flatten

/-- The parity gadget on the non-constant terms `vars` of `ts`, with `k` the number of true
constants plus `c`. -/
def parityCore (next : Nat) (ts : List BitF) (c : Bool) (k : Nat) : List BitF → BitF × List Con × Nat
  | [] => (.const (k % 2 == 1), [], next)
  | [t] => (if k % 2 == 0 then t else t.flip, [], next)
  | vars =>
    let m := bitLen ((vars.length + k) / 2)
    (.pos next, [⟨[([(0, 1)], sumForm ts c)], (next, 1) :: highForm (next + 1) m⟩], next + 1 + m)

/-- The parity of `ts` and `c`, with fresh unknowns from `next`: the result, the constraints
emitted, and the next fresh unknown. -/
def parity (next : Nat) (ts : List BitF) (c : Bool) : BitF × List Con × Nat :=
  parityCore next ts c (c.toNat + (ts.filter (fun t => t.isConst && t.val (fun _ => false))).length)
    (ts.filter (fun t => !t.isConst))

/-! ## Soundness of the parity gadget -/

/-- The XOR of the bit forms of `ts` and `c`. -/
def xorList (u : Nat → Bool) (ts : List BitF) (c : Bool) : Bool :=
  ts.foldr (fun t acc => t.val u ^^ acc) c

theorem xv_cases (u : Nat → Bool) (i : Nat) : xv u i = 0 ∨ xv u i = 1 := by
  unfold xv
  split
  · exact Or.inr rfl
  · cases u i <;> simp

theorem xv_nonneg (u : Nat → Bool) (i : Nat) : 0 ≤ xv u i := by
  rcases xv_cases u i with h | h <;> omega

theorem xv_le_one (u : Nat → Bool) (i : Nat) : xv u i ≤ 1 := by
  rcases xv_cases u i with h | h <;> omega

/-- The XOR is the parity of the number of true terms plus `c`. -/
theorem xorList_eq (u : Nat → Bool) (ts : List BitF) (c : Bool) :
    xorList u ts c = decide ((c.toNat + (ts.filter (fun t => t.val u)).length) % 2 = 1) := by
  induction ts with
  | nil => cases c <;> rfl
  | cons t ts ih =>
    simp only [xorList, List.foldr_cons] at ih ⊢
    rw [ih]
    cases h : t.val u
    · simp [h]
    · simp only [List.filter_cons, h, ite_true, List.length_cons]
      by_cases hA : (c.toNat + (List.filter (fun t => t.val u) ts).length) % 2 = 1
      · have : ¬ (c.toNat + ((List.filter (fun t => t.val u) ts).length + 1)) % 2 = 1 := by omega
        simp [hA, this]
      · have : (c.toNat + ((List.filter (fun t => t.val u) ts).length + 1)) % 2 = 1 := by omega
        simp [hA, this]

theorem highForm_eval (u : Nat → Bool) (base m : Nat) :
    ∃ H : Int, (highForm base m).eval u = 2 * H ∧ 0 ≤ H ∧ H + 1 ≤ ((2 ^ m : Nat) : Int) := by
  induction m with
  | zero => exact ⟨0, by simp [highForm], by omega, by simp⟩
  | succ m ih =>
    obtain ⟨H, hH, h0, h1⟩ := ih
    have hp : ((2 ^ (m + 1) : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) := by
      rw [Nat.pow_succ]; push_cast; omega
    have hc : ((2 : Int) ^ (m + 1)) = ((2 ^ (m + 1) : Nat) : Int) := by push_cast; rfl
    have he : (highForm base (m + 1)).eval u = 2 * H + ((2 ^ (m + 1) : Nat) : Int) * xv u (base + m) := by
      simp only [highForm, Form.eval_append, hH, Form.eval_cons, Form.eval_nil, hc]; omega
    rcases xv_cases u (base + m) with hx | hx
    · exact ⟨H, by rw [he, hx]; omega, h0, by rw [hp]; omega⟩
    · exact ⟨H + ((2 ^ m : Nat) : Int), by rw [he, hx, hp]; omega, by omega, by rw [hp]; omega⟩

theorem sum_forms_eval (u : Nat → Bool) (ts : List BitF) (hok : ∀ t ∈ ts, t.Ok) :
    Form.eval u (ts.map BitF.form).flatten = ((ts.filter (fun t => t.val u)).length : Int) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.flatten_cons, Form.eval_append]
    rw [BitF.eval_form u t (hok t (List.mem_cons_self ..)), ih fun x hx => hok x (List.mem_cons_of_mem _ hx)]
    cases h : t.val u <;> simp [h] <;> omega

/-- A multiple of `q` strictly between `-q` and `q` is zero. -/
theorem eq_zero_of_emod_q (x : Int) (h : x % Q = 0) (hlo : -Q < x) (hhi : x < Q) : x = 0 := by
  have hQ : Q = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
  rw [hQ] at h hlo hhi
  omega

theorem pow_bitLen_le (x : Nat) : 2 ^ bitLen x ≤ 2 * x + 1 := by
  unfold bitLen
  split
  · simp_all
  · rename_i h
    rw [Nat.pow_succ]
    have := Nat.log2_self_le h
    omega

/-- A constant bit form reads no unknown. -/
theorem BitF.val_of_const (u v : Nat → Bool) (t : BitF) (h : t.isConst = true) : t.val u = t.val v := by
  cases t <;> simp_all [BitF.isConst, BitF.val]

/-- True terms split into true constants and true non-constants. -/
theorem count_split (u : Nat → Bool) (ts : List BitF) :
    (ts.filter (fun t => t.val u)).length =
      (ts.filter (fun t => t.isConst && t.val (fun _ => false))).length +
        ((ts.filter (fun t => !t.isConst)).filter (fun t => t.val u)).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases hc : t.isConst
    · cases hv : t.val u <;> simp [hc, hv, ih] <;> omega
    · have := BitF.val_of_const u (fun _ => false) t hc
      cases hv : t.val u <;> simp_all <;> omega

theorem filter_ok (ts : List BitF) (hok : ∀ t ∈ ts, t.Ok) (p : BitF → Bool) :
    ∀ t ∈ ts.filter p, t.Ok := fun t ht => hok t (List.mem_filter.mp ht).1

/-- **The parity gadget is sound**: if its constraints hold, its result is the XOR of its terms
and `c`, and it reads only nonzero unknowns. -/
theorem parity_sound (u : Nat → Bool) (next : Nat) (ts : List BitF) (c : Bool)
    (hok : ∀ t ∈ ts, t.Ok) (hnext : next ≠ 0) (hlen : ts.length < 2 ^ 64)
    (hsat : ∀ k ∈ (parity next ts c).2.1, k.Holds u) :
    (parity next ts c).1.val u = xorList u ts c ∧ (parity next ts c).1.Ok := by
  have hsplit := count_split u ts
  rw [xorList_eq]
  unfold parity at hsat ⊢
  generalize hv : ts.filter (fun t => !t.isConst) = vars at hsat hsplit ⊢
  have hvok : ∀ t ∈ vars, t.Ok := hv ▸ filter_ok ts hok _
  have hvlen : vars.length ≤ ts.length := hv ▸ List.length_filter_le _ _
  generalize hkc : (ts.filter (fun t => t.isConst && t.val (fun _ => false))).length = kc at hsat hsplit ⊢
  have hcl : c.toNat ≤ 1 := by cases c <;> simp
  match vars, hvok, hvlen, hsat, hsplit with
  | [], _, _, _, hs =>
    simp only [List.filter_nil, List.length_nil, Nat.add_zero] at hs
    refine ⟨?_, trivial⟩
    simp only [parityCore]
    rw [show ∀ b, (BitF.const b).val u = b from fun _ => rfl, hs]
    by_cases h : (c.toNat + kc) % 2 = 1
    · simp [h]
    · have : ((c.toNat + kc) % 2 == 1) = false := by simp [h]
      rw [this]; simp [h]
  | [t], hvok, _, _, hs =>
    have ht := hvok t (List.mem_singleton_self t)
    simp only [parityCore]
    by_cases hk : (c.toNat + kc) % 2 = 0
    · simp only [hk, beq_self_eq_true, ite_true]
      refine ⟨?_, ht⟩
      cases h : t.val u <;> simp_all <;> omega
    · have hk' : ((c.toNat + kc) % 2 == 0) = false := by simp [hk]
      simp only [hk', ite_false, Bool.false_eq_true]
      refine ⟨?_, BitF.flip_ok t ht⟩
      rw [BitF.val_flip]
      cases h : t.val u <;> simp_all <;> omega
  | a :: b :: rest, hvok, hvlen, hsat, hs =>
    simp only [parityCore] at hsat ⊢
    refine ⟨?_, hnext⟩
    have hk := hsat _ (List.mem_singleton_self _)
    simp only [Con.Holds, prodSum, Form.eval_cons, Form.eval_nil] at hk
    obtain ⟨H, hH, h0, h1⟩ := highForm_eval u (next + 1)
      (bitLen (((a :: b :: rest).length + (c.toNat + kc)) / 2))
    have hsum : (sumForm ts c).eval u = (c.toNat : Int) + ((ts.filter (fun t => t.val u)).length : Int) := by
      unfold sumForm
      rw [Form.eval_append, sum_forms_eval u ts hok]
      cases c <;> simp [xv]
    have hkc' : kc ≤ ts.length := hkc ▸ List.length_filter_le _ _
    have hb := pow_bitLen_le (((a :: b :: rest).length + (c.toNat + kc)) / 2)
    generalize hK : ((a :: b :: rest).length + (c.toNat + kc)) / 2 = K at hb h1
    have hKle : K ≤ ts.length + 1 := by omega
    generalize hP : 2 ^ bitLen K = P at hb h1
    have hcnt := List.length_filter_le (fun t => t.val u) ts
    have hcntv := List.length_filter_le (fun t => t.val u) (a :: b :: rest)
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [hsum, hH] at hk
    generalize hcount : (ts.filter (fun t => t.val u)).length = cnt at hk hcnt
    have hx : xv u 0 = 1 := rfl
    simp only [hx, Int.one_mul, Int.mul_one, Int.add_zero] at hk
    have hxn0 := xv_nonneg u next
    have hxn1 := xv_le_one u next
    have hQlo : (2 : Int) ^ 70 < Q := by decide
    have h70 : (2 : Int) ^ 70 = 1180591620717411303424 := by decide
    have hzero := eq_zero_of_emod_q _ hk (by omega) (by omega)
    simp only [BitF.val]
    unfold xv at hzero
    simp only [hnext, ite_false] at hzero
    cases hu : u next
    · simp only [hu, Bool.false_eq_true, ite_false] at hzero
      have : ¬ (c.toNat + cnt) % 2 = 1 := by omega
      simp [this]
    · simp only [hu, ite_true] at hzero
      have : (c.toNat + cnt) % 2 = 1 := by omega
      simp [this]

/-! ## The translation -/

/-- The state of the translation: the next fresh unknown, the constraints so far, and the bit
form of each circuit wire so far. -/
structure TState where
  next : Nat
  cons : List Con
  wires : List BitF

def lookup (wires : List BitF) (i : Nat) : BitF := wires.getD i (.const false)

def terms (wires : List BitF) (f : Lin) : List BitF := f.ws.map (lookup wires)

/-- One row: the parities `a, b, c` of its forms, a fresh `out`, the parity `d` of `c + out`, and
the product constraint `a * b = d`. -/
def stepRow (s : TState) (r : Row) : TState :=
  let pa := parity s.next (terms s.wires r.a) r.a.c
  let pb := parity pa.2.2 (terms s.wires r.b) r.b.c
  let pc := parity pb.2.2 (terms s.wires r.c) r.c.c
  let out := BitF.pos pc.2.2
  let pd := parity (pc.2.2 + 1) [pc.1, out] false
  ⟨pd.2.2, s.cons ++ pa.2.1 ++ pb.2.1 ++ pc.2.1 ++ pd.2.1 ++ [⟨[(pa.1.form, pb.1.form)], pd.1.form⟩],
    s.wires ++ [out]⟩

def stepRows : TState → List Row → TState
  | s, [] => s
  | s, r :: rs => stepRows (stepRow s r) rs

/-- An input wire: a fixed public bit, or a fresh unknown. -/
def stepInput (s : TState) : Option Bool → TState
  | some v => ⟨s.next, s.cons, s.wires ++ [.const v]⟩
  | none => ⟨s.next + 1, s.cons, s.wires ++ [.pos s.next]⟩

def stepInputs : TState → List (Option Bool) → TState
  | s, [] => s
  | s, x :: xs => stepInputs (stepInput s x) xs

/-- Require output form `f` to be `v`. A constant that differs from `v` gets `1 * 1 = 0`. -/
def stepOutput (s : TState) (f : Lin) : Option Bool → TState
  | none => s
  | some v =>
    let po := parity s.next (terms s.wires f) f.c
    let extra : List Con :=
      if po.1.isConst then
        (if po.1.val (fun _ => false) = v then [] else [⟨[([(0, 1)], [(0, 1)])], []⟩])
      else [⟨[([(0, 1)], po.1.form)], (BitF.const v).form⟩]
    ⟨po.2.2, s.cons ++ po.2.1 ++ extra, s.wires⟩

def stepOutputs : TState → List (Lin × Option Bool) → TState
  | s, [] => s
  | s, (f, v) :: fs => stepOutputs (stepOutput s f v) fs

/-- The system for circuit `C` with input `i` fixed to `fixed[i]` when it is `some`, and output
`j` required to be `want[j]` when it is `some`. -/
def toBqs (C : Circuit) (fixed want : List (Option Bool)) : TState :=
  stepOutputs (stepRows (stepInputs ⟨1, [], []⟩ fixed) C.rows) (C.outputs.zip want)

/-! ## Soundness of the translation -/

theorem parityCore_next_ge (next : Nat) (ts : List BitF) (c : Bool) (k : Nat) (vars : List BitF) :
    next ≤ (parityCore next ts c k vars).2.2 := by
  match vars with
  | [] => simp [parityCore]
  | [_] => simp [parityCore]
  | _ :: _ :: _ => simp only [parityCore]; omega

theorem parity_next_ge (next : Nat) (ts : List BitF) (c : Bool) : next ≤ (parity next ts c).2.2 :=
  parityCore_next_ge _ _ _ _ _

theorem lookup_append (l m : List BitF) (i : Nat) (h : i < l.length) : lookup (l ++ m) i = lookup l i := by
  simp [lookup, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem lookup_append_len (l : List BitF) (t : BitF) (ys : List BitF) :
    lookup (l ++ t :: ys) l.length = t := by
  simp [lookup, List.getD_eq_getElem?_getD]

theorem lookup_ok (l : List BitF) (hok : ∀ t ∈ l, t.Ok) (i : Nat) : (lookup l i).Ok := by
  unfold lookup
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => trivial
  | some t => exact hok t (List.mem_of_getElem? h)

theorem terms_ok (l : List BitF) (hok : ∀ t ∈ l, t.Ok) (f : Lin) : ∀ t ∈ terms l f, t.Ok := by
  intro t ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact lookup_ok l hok i

theorem foldr_lookup (u : Nat → Bool) (l ys : List BitF) (ws : List Nat) (c : Bool)
    (hrd : ∀ i ∈ ws, i < l.length) :
    ws.foldr (fun i acc => (lookup l i).val u ^^ acc) c =
      ws.foldr (fun i acc => (lookup (l ++ ys) i).val u ^^ acc) c := by
  induction ws with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldr_cons]
    rw [lookup_append l ys i (hrd i (List.mem_cons_self ..)), ih fun j hj => hrd j (List.mem_cons_of_mem _ hj)]

/-- The XOR of a form's terms, read through a wire list that `W` extends, is the form's value
under the wires of `W`. -/
theorem xorList_terms (u : Nat → Bool) (l W : List BitF) (hW : ∃ ys, W = l ++ ys) (f : Lin)
    (hrd : ∀ i ∈ f.ws, i < l.length) :
    xorList u (terms l f) f.c = f.val (fun i => (lookup W i).val u) := by
  obtain ⟨ys, rfl⟩ := hW
  unfold xorList terms Lin.val
  rw [List.foldr_map]
  exact foldr_lookup u l ys f.ws f.c hrd

/-- A product constraint of three bit forms says `a && b = d`. -/
theorem product_holds (u : Nat → Bool) (a b d : BitF) (ha : a.Ok) (hb : b.Ok) (hd : d.Ok)
    (h : Con.Holds u ⟨[(a.form, b.form)], d.form⟩) : (a.val u && b.val u) = d.val u := by
  simp only [Con.Holds, prodSum, BitF.eval_form u a ha, BitF.eval_form u b hb, BitF.eval_form u d hd] at h
  have hQ : Q = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
  rw [hQ] at h
  generalize a.val u = x at h ⊢
  generalize b.val u = y at h ⊢
  generalize d.val u = z at h ⊢
  cases x <;> cases y <;> cases z <;> simp at h ⊢ <;> omega

theorem holds_sub (u : Nat → Bool) (xs ys : List Con) (h : ∀ k ∈ xs ++ ys, k.Holds u) :
    (∀ k ∈ xs, k.Holds u) ∧ ∀ k ∈ ys, k.Holds u :=
  ⟨fun k hk => h k (List.mem_append_left _ hk), fun k hk => h k (List.mem_append_right _ hk)⟩

/-- A row's constraints make the row hold, read through any wire list extending the state's. -/
theorem stepRow_holds (u : Nat → Bool) (s : TState) (r : Row) (W : List BitF)
    (hnext : s.next ≠ 0) (hok : ∀ t ∈ s.wires, t.Ok)
    (hW : ∃ ys, W = (stepRow s r).wires ++ ys)
    (hsat : ∀ k ∈ (stepRow s r).cons, k.Holds u)
    (hout : r.out = s.wires.length)
    (hrd : ∀ i ∈ r.a.ws ++ r.b.ws ++ r.c.ws, i < s.wires.length)
    (hlen : r.a.ws.length < 2 ^ 64 ∧ r.b.ws.length < 2 ^ 64 ∧ r.c.ws.length < 2 ^ 64) :
    r.Holds (fun i => (lookup W i).val u) := by
  obtain ⟨ys, hys⟩ := hW
  simp only [stepRow] at hsat hys
  generalize hpa : parity s.next (terms s.wires r.a) r.a.c = pa at hsat hys
  generalize hpb : parity pa.2.2 (terms s.wires r.b) r.b.c = pb at hsat hys
  generalize hpc : parity pb.2.2 (terms s.wires r.c) r.c.c = pc at hsat hys
  generalize hpd : parity (pc.2.2 + 1) [pc.1, BitF.pos pc.2.2] false = pd at hsat hys
  have hWs : ∃ zs, W = s.wires ++ zs := ⟨[BitF.pos pc.2.2] ++ ys, by rw [hys, List.append_assoc]⟩
  have n1 : s.next ≤ pa.2.2 := hpa ▸ parity_next_ge ..
  have n2 : pa.2.2 ≤ pb.2.2 := hpb ▸ parity_next_ge ..
  have n3 : pb.2.2 ≤ pc.2.2 := hpc ▸ parity_next_ge ..
  obtain ⟨h0, hprod⟩ := holds_sub u _ _ hsat
  obtain ⟨h1, hd⟩ := holds_sub u _ _ h0
  obtain ⟨h2, hc⟩ := holds_sub u _ _ h1
  obtain ⟨h3, hb⟩ := holds_sub u _ _ h2
  obtain ⟨_, ha⟩ := holds_sub u _ _ h3
  have tok := terms_ok s.wires hok
  have rd := fun (f : Lin) (hf : ∀ i ∈ f.ws, i ∈ r.a.ws ++ r.b.ws ++ r.c.ws) i (hi : i ∈ f.ws) => hrd i (hf i hi)
  have la : (terms s.wires r.a).length < 2 ^ 64 := by simp [terms]; exact hlen.1
  have lb : (terms s.wires r.b).length < 2 ^ 64 := by simp [terms]; exact hlen.2.1
  have lc : (terms s.wires r.c).length < 2 ^ 64 := by simp [terms]; exact hlen.2.2
  obtain ⟨va, oka⟩ := parity_sound u s.next _ _ (tok r.a) hnext la (hpa ▸ ha)
  obtain ⟨vb, okb⟩ := parity_sound u pa.2.2 _ _ (tok r.b) (by omega) lb (hpb ▸ hb)
  obtain ⟨vc, okc⟩ := parity_sound u pb.2.2 _ _ (tok r.c) (by omega) lc (hpc ▸ hc)
  rw [hpa] at va oka; rw [hpb] at vb okb; rw [hpc] at vc okc
  have okout : (BitF.pos pc.2.2).Ok := by simp only [BitF.Ok]; omega
  obtain ⟨vd, okd⟩ := parity_sound u (pc.2.2 + 1) [pc.1, BitF.pos pc.2.2] false
    (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption) (by omega) (by simp) (hpd ▸ hd)
  rw [hpd] at vd okd
  have hp := product_holds u pa.1 pb.1 pd.1 oka okb okd (hprod _ (List.mem_singleton_self _))
  have ea := xorList_terms u s.wires W hWs r.a (rd r.a (by intro i hi; simp [hi]))
  have eb := xorList_terms u s.wires W hWs r.b (rd r.b (by intro i hi; simp [hi]))
  have ec := xorList_terms u s.wires W hWs r.c (rd r.c (by intro i hi; simp [hi]))
  have ew : (lookup W r.out).val u = u pc.2.2 := by
    rw [hys, hout, List.append_assoc, List.singleton_append, lookup_append_len]
    rfl
  unfold Row.Holds
  show BitF.val u (lookup W r.out) = _
  rw [ew, ← ea, ← eb, ← ec, ← va, ← vb, ← vc, hp, vd]
  simp only [xorList, List.foldr_cons, List.foldr_nil]
  rw [show BitF.val u (BitF.pos pc.2.2) = u pc.2.2 from rfl]
  generalize BitF.val u pc.1 = x
  generalize u pc.2.2 = y
  cases x <;> cases y <;> rfl

theorem stepRow_wires (s : TState) (r : Row) : ∃ n, s.next ≤ n ∧ (stepRow s r).wires = s.wires ++ [.pos n] := by
  refine ⟨_, ?_, rfl⟩
  exact Nat.le_trans (parity_next_ge ..) (Nat.le_trans (parity_next_ge ..) (parity_next_ge ..))

theorem stepRow_cons (s : TState) (r : Row) : ∃ xs, (stepRow s r).cons = s.cons ++ xs := by
  simp only [stepRow, List.append_assoc]
  exact ⟨_, rfl⟩

theorem stepRow_next (s : TState) (r : Row) : s.next ≤ (stepRow s r).next := by
  simp only [stepRow]
  have := parity_next_ge (parity (parity (parity s.next (terms s.wires r.a) r.a.c).2.2 (terms s.wires r.b) r.b.c).2.2
    (terms s.wires r.c) r.c.c).2.2 [] false
  exact Nat.le_trans (Nat.le_trans (parity_next_ge ..) (Nat.le_trans (parity_next_ge ..) (parity_next_ge ..)))
    (Nat.le_trans (Nat.le_succ _) (parity_next_ge ..))

theorem stepRows_ext (rows : List Row) (s : TState) :
    s.next ≤ (stepRows s rows).next ∧ (∃ xs, (stepRows s rows).cons = s.cons ++ xs) ∧
      (∃ ys, (stepRows s rows).wires = s.wires ++ ys ∧ ys.length = rows.length ∧
        ∀ t ∈ ys, ∃ n, s.next ≤ n ∧ t = .pos n) := by
  induction rows generalizing s with
  | nil => exact ⟨Nat.le_refl _, ⟨[], by simp [stepRows]⟩, ⟨[], by simp [stepRows]⟩⟩
  | cons r rs ih =>
    obtain ⟨hn, ⟨xs, hx⟩, ⟨ys, hy, hl, hp⟩⟩ := ih (stepRow s r)
    obtain ⟨xs0, hx0⟩ := stepRow_cons s r
    obtain ⟨n0, hn0, hw0⟩ := stepRow_wires s r
    have hnr := stepRow_next s r
    refine ⟨Nat.le_trans hnr hn, ⟨xs0 ++ xs, ?_⟩, ⟨.pos n0 :: ys, ?_, by simp [hl], ?_⟩⟩
    · simp only [stepRows, hx, hx0, List.append_assoc]
    · simp only [stepRows, hy, hw0, List.append_assoc, List.singleton_append]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨n0, hn0, rfl⟩
      · obtain ⟨n, hn', rfl⟩ := hp t ht
        exact ⟨n, Nat.le_trans hnr hn', rfl⟩

/-- Every row of `rows` holds, read through any wire list extending the result's. -/
theorem stepRows_sound (u : Nat → Bool) (rows : List Row) (s : TState) (W : List BitF)
    (hnext : s.next ≠ 0) (hok : ∀ t ∈ s.wires, t.Ok)
    (hW : ∃ ys, W = (stepRows s rows).wires ++ ys)
    (hsat : ∀ k ∈ (stepRows s rows).cons, k.Holds u)
    (hwf : ∀ (k : Nat) (h : k < rows.length), rows[k].out = s.wires.length + k ∧
      (∀ i ∈ rows[k].a.ws ++ rows[k].b.ws ++ rows[k].c.ws, i < s.wires.length + k) ∧
      rows[k].a.ws.length < 2 ^ 64 ∧ rows[k].b.ws.length < 2 ^ 64 ∧ rows[k].c.ws.length < 2 ^ 64) :
    ∀ r ∈ rows, r.Holds (fun i => (lookup W i).val u) := by
  induction rows generalizing s with
  | nil => intro r hr; simp at hr
  | cons r rs ih =>
    have hrest := stepRows_ext rs (stepRow s r)
    obtain ⟨_, ⟨xs, hx⟩, ⟨ys, hy, _, _⟩⟩ := hrest
    obtain ⟨n0, hn0, hw0⟩ := stepRow_wires s r
    have hsat' : ∀ k ∈ (stepRows (stepRow s r) rs).cons, k.Holds u := hsat
    have hW' : ∃ zs, W = (stepRows (stepRow s r) rs).wires ++ zs := hW
    obtain ⟨zs, hz⟩ := hW'
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · refine stepRow_holds u s r' W hnext hok ⟨ys ++ zs, ?_⟩ ?_ h0.1 h0.2.1 h0.2.2
      · rw [hz, hy, List.append_assoc]
      · intro k hk; exact hsat' k (by rw [hx]; exact List.mem_append_left _ hk)
    · refine ih (stepRow s r) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hnext) (stepRow_next s r))) ?_
        ⟨zs, hz⟩ hsat' ?_ r' hr'
      · intro t ht
        rw [hw0] at ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hok t ht
        · simp at ht; subst ht; simp only [BitF.Ok]; omega
      · intro k hk
        have := hwf (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [hw0, List.length_append, List.length_singleton]
        refine ⟨by rw [this.1]; omega, fun i hi => by have := this.2.1 i hi; omega, this.2.2⟩

theorem stepInputs_prefix (xs : List (Option Bool)) (s : TState) :
    ∃ ys, (stepInputs s xs).wires = s.wires ++ ys := by
  induction xs generalizing s with
  | nil => exact ⟨[], by simp [stepInputs]⟩
  | cons x xs ih =>
    obtain ⟨ys, hy⟩ := ih (stepInput s x)
    cases x with
    | none => exact ⟨.pos s.next :: ys, by rw [stepInputs, hy]; simp [stepInput]⟩
    | some v => exact ⟨.const v :: ys, by rw [stepInputs, hy]; simp [stepInput]⟩

theorem stepInputs_ext (xs : List (Option Bool)) (s : TState) (hn : s.next ≠ 0)
    (hok : ∀ t ∈ s.wires, t.Ok) :
    (stepInputs s xs).cons = s.cons ∧ (stepInputs s xs).next ≠ 0 ∧
      (∀ t ∈ (stepInputs s xs).wires, t.Ok) ∧
      (stepInputs s xs).wires.length = s.wires.length + xs.length ∧
      ∀ (i : Nat) (v : Bool), xs[i]? = some (some v) →
        lookup (stepInputs s xs).wires (s.wires.length + i) = .const v := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, hn, hok, by simp [stepInputs], fun i v h => by simp at h⟩
  | cons x xs ih =>
    have hn' : (stepInput s x).next ≠ 0 := by cases x <;> simp [stepInput] <;> omega
    have hok' : ∀ t ∈ (stepInput s x).wires, t.Ok := by
      intro t ht
      cases x <;> simp only [stepInput, List.mem_append, List.mem_singleton] at ht <;>
        rcases ht with ht | rfl <;> first | exact hok t ht | exact hn | trivial
    obtain ⟨hc, hnx, hokx, hlen, hfix⟩ := ih (stepInput s x) hn' hok'
    have hl1 : (stepInput s x).wires.length = s.wires.length + 1 := by cases x <;> simp [stepInput]
    refine ⟨by rw [stepInputs, hc]; cases x <;> rfl, hnx, hokx, by rw [stepInputs, hlen, hl1]; simp only [List.length_cons]; omega, ?_⟩
    intro i v hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      obtain ⟨ys, hy⟩ := stepInputs_prefix xs (stepInput s (some v))
      rw [stepInputs, hy, Nat.add_zero]
      simp only [stepInput, List.append_assoc, List.singleton_append]
      exact lookup_append_len _ _ _
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := hfix i v hi
      rw [stepInputs, ← this, hl1]
      congr 1
      omega

theorem stepOutput_wires (s : TState) (f : Lin) (v : Option Bool) : (stepOutput s f v).wires = s.wires := by
  cases v <;> rfl

theorem stepOutput_ext (s : TState) (f : Lin) (v : Option Bool) :
    s.next ≤ (stepOutput s f v).next ∧ ∃ xs, (stepOutput s f v).cons = s.cons ++ xs := by
  cases v with
  | none => exact ⟨Nat.le_refl _, [], by simp [stepOutput]⟩
  | some v =>
    refine ⟨parity_next_ge .., ?_⟩
    simp only [stepOutput, List.append_assoc]
    exact ⟨_, rfl⟩

/-- A required output's constraints make the output form take the required bit. -/
theorem stepOutput_holds (u : Nat → Bool) (s : TState) (f : Lin) (v : Bool) (W : List BitF)
    (hnext : s.next ≠ 0) (hok : ∀ t ∈ s.wires, t.Ok) (hW : ∃ ys, W = s.wires ++ ys)
    (hrd : ∀ i ∈ f.ws, i < s.wires.length) (hlen : f.ws.length < 2 ^ 64)
    (hsat : ∀ k ∈ (stepOutput s f (some v)).cons, k.Holds u) :
    f.val (fun i => (lookup W i).val u) = v := by
  simp only [stepOutput] at hsat
  generalize hpo : parity s.next (terms s.wires f) f.c = po at hsat
  obtain ⟨h0, hextra⟩ := holds_sub u _ _ hsat
  obtain ⟨_, hpar⟩ := holds_sub u _ _ h0
  have lt : (terms s.wires f).length < 2 ^ 64 := by simp [terms]; exact hlen
  obtain ⟨vo, oko⟩ := parity_sound u s.next _ _ (terms_ok s.wires hok f) hnext lt (hpo ▸ hpar)
  rw [hpo] at vo oko
  rw [← xorList_terms u s.wires W hW f hrd, ← vo]
  have hQ : Q = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
  by_cases hc : po.1.isConst = true
  · simp only [hc, ite_true] at hextra
    have hval := BitF.val_of_const u (fun _ => false) po.1 hc
    by_cases hv : po.1.val (fun _ => false) = v
    · rw [hval, hv]
    · simp only [hv, ite_false] at hextra
      have := hextra _ (List.mem_singleton_self _)
      simp [Con.Holds, prodSum, xv, hQ] at this
  · simp only [hc, Bool.false_eq_true, ite_false] at hextra
    have := hextra _ (List.mem_singleton_self _)
    simp only [Con.Holds, prodSum, Form.eval_cons, Form.eval_nil, BitF.eval_form u _ oko,
      BitF.eval_form u (.const v) trivial] at this
    rw [hQ] at this
    have hx : xv u 0 = 1 := rfl
    rw [hx] at this
    generalize po.1.val u = x at this ⊢
    cases x <;> cases v <;> simp [BitF.val] at this ⊢ <;> omega

theorem stepOutputs_ext (fs : List (Lin × Option Bool)) (s : TState) :
    (stepOutputs s fs).wires = s.wires ∧ s.next ≤ (stepOutputs s fs).next ∧
      ∃ xs, (stepOutputs s fs).cons = s.cons ++ xs := by
  induction fs generalizing s with
  | nil => exact ⟨rfl, Nat.le_refl _, [], by simp [stepOutputs]⟩
  | cons fv fs ih =>
    obtain ⟨f, v⟩ := fv
    obtain ⟨hw, hn, xs, hx⟩ := ih (stepOutput s f v)
    obtain ⟨hn0, xs0, hx0⟩ := stepOutput_ext s f v
    refine ⟨by rw [stepOutputs, hw, stepOutput_wires], Nat.le_trans hn0 hn, xs0 ++ xs, ?_⟩
    rw [stepOutputs, hx, hx0, List.append_assoc]

theorem stepOutputs_sound (u : Nat → Bool) (fs : List (Lin × Option Bool)) (s : TState) (W : List BitF)
    (hnext : s.next ≠ 0) (hok : ∀ t ∈ s.wires, t.Ok) (hW : ∃ ys, W = s.wires ++ ys)
    (hrd : ∀ fv ∈ fs, (∀ i ∈ fv.1.ws, i < s.wires.length) ∧ fv.1.ws.length < 2 ^ 64)
    (hsat : ∀ k ∈ (stepOutputs s fs).cons, k.Holds u) :
    ∀ f v, (f, some v) ∈ fs → f.val (fun i => (lookup W i).val u) = v := by
  induction fs generalizing s with
  | nil => intro f v h; simp at h
  | cons fv fs ih =>
    obtain ⟨f0, v0⟩ := fv
    obtain ⟨hw, _, xs, hx⟩ := stepOutputs_ext fs (stepOutput s f0 v0)
    have hsat' : ∀ k ∈ (stepOutputs (stepOutput s f0 v0) fs).cons, k.Holds u := hsat
    have hsat0 : ∀ k ∈ (stepOutput s f0 v0).cons, k.Holds u := fun k hk =>
      hsat' k (by rw [hx]; exact List.mem_append_left _ hk)
    intro f v hmem
    rcases List.mem_cons.mp hmem with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := hrd (f, some v) (List.mem_cons_self ..)
      exact stepOutput_holds u s f v W hnext hok hW this.1 this.2 hsat0
    · have hn' : (stepOutput s f0 v0).next ≠ 0 := by
        have := (stepOutput_ext s f0 v0).1; omega
      refine ih (stepOutput s f0 v0) hn' (by rw [stepOutput_wires]; exact hok)
        (by rw [stepOutput_wires]; exact hW) (fun fv hfv => by rw [stepOutput_wires]; exact hrd fv (List.mem_cons_of_mem _ hfv))
        hsat' f v h

/-- What the translation needs of a circuit: one fixed-or-free entry per input, row `k` defines
wire `inputs + k` and reads only wires below it (as `panzk-xorand`'s parser checks), outputs
read only wires, and no form has `2^64` or more wires. -/
structure WellFormed (C : Circuit) (fixed : List (Option Bool)) : Prop where
  inputs : fixed.length = C.inputs
  rows : ∀ (k : Nat) (h : k < C.rows.length), C.rows[k].out = C.inputs + k ∧
    (∀ i ∈ C.rows[k].a.ws ++ C.rows[k].b.ws ++ C.rows[k].c.ws, i < C.inputs + k) ∧
    C.rows[k].a.ws.length < 2 ^ 64 ∧ C.rows[k].b.ws.length < 2 ^ 64 ∧ C.rows[k].c.ws.length < 2 ^ 64
  outputs : ∀ f ∈ C.outputs, (∀ i ∈ f.ws, i < C.inputs + C.rows.length) ∧ f.ws.length < 2 ^ 64

/-- The circuit assignment a BQS assignment `u` gives: each wire's bit form, read under `u`. -/
def wiresOf (C : Circuit) (fixed want : List (Option Bool)) (u : Nat → Bool) : Nat → Bool :=
  fun i => (lookup (toBqs C fixed want).wires i).val u

/-- **Soundness of the translation.** Any assignment satisfying the system gives a circuit
assignment that satisfies every row, takes the fixed value on every fixed input, and makes every
required output take its required bit. -/
theorem toBqs_sound (C : Circuit) (fixed want : List (Option Bool)) (u : Nat → Bool)
    (hwf : WellFormed C fixed) (hsat : BqsSat (toBqs C fixed want).cons u) :
    Sat C (wiresOf C fixed want u) ∧
      (∀ (i : Nat) (v : Bool), fixed[i]? = some (some v) → wiresOf C fixed want u i = v) ∧
      (∀ (f : Lin) (v : Bool), (f, some v) ∈ C.outputs.zip want → f.val (wiresOf C fixed want u) = v) := by
  have s0ok : ∀ t ∈ ([] : List BitF), t.Ok := by simp
  obtain ⟨_, hn0, hok0, hl0, hfix⟩ := stepInputs_ext fixed ⟨1, [], []⟩ (by decide) s0ok
  simp only [List.length_nil, Nat.zero_add] at hl0 hfix
  generalize hs0 : stepInputs ⟨1, [], []⟩ fixed = s0 at hn0 hok0 hl0 hfix
  obtain ⟨hn1, _, ys1, hy1, hl1, hp1⟩ := stepRows_ext C.rows s0
  generalize hs1 : stepRows s0 C.rows = s1 at hn1 hy1
  obtain ⟨hw2, _, xs2, hx2⟩ := stepOutputs_ext (C.outputs.zip want) s1
  have htb : toBqs C fixed want = stepOutputs s1 (C.outputs.zip want) := by
    rw [← hs1, ← hs0]; rfl
  unfold wiresOf BqsSat at *
  rw [htb] at hsat ⊢
  rw [hw2]
  have hsat1 : ∀ k ∈ s1.cons, k.Holds u := fun k hk => hsat k (by rw [hx2]; exact List.mem_append_left _ hk)
  have hok1 : ∀ t ∈ s1.wires, t.Ok := by
    intro t ht
    rw [hy1] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hok0 t ht
    · obtain ⟨n, hn, rfl⟩ := hp1 t ht
      simp only [BitF.Ok]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact stepRows_sound u C.rows s0 s1.wires hn0 hok0 ⟨[], by rw [← hs1]; simp⟩
      (by rw [hs1]; exact hsat1)
      (by
        intro k hk
        rw [hl0, hwf.inputs]
        exact hwf.rows k hk) r hr
  · intro i v hi
    have hi' : i < fixed.length := by
      rcases Nat.lt_or_ge i fixed.length with h | h
      · exact h
      · simp [List.getElem?_eq_none h] at hi
    rw [hy1, lookup_append _ _ _ (by rw [hl0]; exact hi'), hfix i v hi]
    rfl
  · have hrd : ∀ fv ∈ C.outputs.zip want, (∀ i ∈ fv.1.ws, i < s1.wires.length) ∧ fv.1.ws.length < 2 ^ 64 := by
      intro fv hfv
      have hf := (hwf.outputs fv.1 (List.of_mem_zip hfv).1)
      rw [hy1, List.length_append, hl0, hl1, hwf.inputs]
      exact hf
    exact stepOutputs_sound u (C.outputs.zip want) s1 s1.wires (by omega) hok1 ⟨[], by simp⟩ hrd hsat

/-- info: 'WitnessEnc.parity_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parity_sound

/-- info: 'WitnessEnc.toBqs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toBqs_sound

end WitnessEnc
