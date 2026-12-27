-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Difference
import Solana.Votor

/-! Ordinary Agave bank without a hard-fork suffix. Interpret each row as
its old and new live *encoded images*, dropping absent sides. Each list
retains key order. This represents the same interleaving as Rust because
the last 32 bytes identify the key and absent sides have weight zero.
The local receiver profile requires consecutive slots. -/
namespace Solana.Bank
open SignedDifference
set_option autoImplicit false

abbrev Bytes := List UInt8
abbrev Vector := Coord → Int
abbrev Header := Votor.Target

def key (x : Image) := x.drop (x.length - 32)
def owner (x : Image) := (x.drop (x.length - 64)).take 32
def flag (x : Image) := x[x.length - 65]?
def data (x : Image) := (x.drop 8).take (x.length - 73)
def be (x : Bytes) := x.foldl (fun n b => n * 256 + b.toNat) 0
def le (x : Bytes) := be x.reverse
def balance (x : Image) := le (x.take 8)

def valid (x : Image) : Bool :=
  x.length ≥ 73 && x.length ≤ 73 + 10 * 1024 * 1024 && balance x > 0 &&
  (flag x == some 0 || flag x == some 1)

def ordered (xs : List Image) : Prop := xs.Pairwise (fun a b => key a < key b)
instance (xs : List Image) : Decidable (ordered xs) := by unfold ordered; infer_instance

def shape (d : Delta) : Bool :=
  decide (ordered d.pre) && decide (ordered d.post) &&
  d.pre.all valid && d.post.all valid &&
  d.post.all (fun x => !(d.pre.contains x)) &&
  ((d.pre.map key ++ d.post.map key).eraseDups.length ≤ 65536)

theorem canonical {d : Delta} (ok : shape d) :
    Canonical d (max d.pre.length d.post.length) ∧ ordered d.pre ∧ ordered d.post := by
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨pre,post⟩,_⟩,_⟩,different⟩,_⟩ := ok
  have nd {xs : List Image} (h : ordered xs) : xs.Nodup :=
    h.imp (by intro a b lt eq; subst b; exact List.lt_irrefl _ lt)
  exact ⟨⟨nd post,nd pre,by simpa using different,Nat.le_max_right ..,Nat.le_max_left ..⟩,pre,post⟩

section Terms
variable {T : Type} [DecidableEq T]

def flip (d : DeltaOn T) : DeltaOn T := ⟨d.pre,d.post⟩

omit [DecidableEq T] in
theorem swap {w d : DeltaOn T} (p : Vector) (L : LatticeOn T)
    (same : advance p w L = advance p d L) :
    advance p (flip w) L = advance p (flip d) L := by
  funext i
  have eq := congrFun same i
  simp only [advance, net, flip] at *
  omega

omit [DecidableEq T] in
theorem reversed {d : DeltaOn T} {n : Nat} (h : Canonical d n) : Canonical (flip d) n :=
  ⟨h.preUnique,h.postUnique,fun x a b => h.noCancellation x b a,h.preBound,h.postBound⟩

/-- The relation is existential evidence of a hardness obligation, not an
assumption that all short mathematical relations are impossible. -/
def SideFailure (L : LatticeOn T) (w d : DeltaOn T) (m n : Nat) : Prop :=
  ∃ x, Extracted L (2*m + 2*n) w d x ∨ Extracted L (2*m + 2*n) d w x

def RelationFound (L : LatticeOn T) (w d : DeltaOn T) (m n : Nat) : Prop :=
  SideFailure L w d m n ∨ SideFailure L (flip w) (flip d) m n

private theorem side {w d : DeltaOn T} {m n : Nat} (k : T → Bytes)
    (cw : Canonical w m) (cd : Canonical d n)
    (ow : w.post.Pairwise (fun a b => k a < k b)) (od : d.post.Pairwise (fun a b => k a < k b))
    (p : Vector) (L : LatticeOn T)
    (same : advance p w L = advance p d L) :
    w.post = d.post ∨ SideFailure L w d m n := by
  by_cases equal : ∀ x, x ∈ w.post ↔ x ∈ d.post
  · exact .inl (List.Perm.eq_of_pairwise
      (fun _ _ _ _ a b => (List.lt_asymm a b).elim) ow od
      ((List.perm_ext_iff_of_nodup cw.postUnique cd.postUnique).mpr equal))
  · right
    apply Classical.byContradiction
    intro no
    apply equal
    intro x
    constructor
    · intro hx
      exact Classical.byContradiction fun h => no ⟨x,.inl (extraction cw cd p L same x hx h)⟩
    · intro hx
      apply Classical.byContradiction
      intro h
      have bad := extraction cd cw p L same.symm x hx h
      rw [Nat.add_comm] at bad
      exact no ⟨x,.inr bad⟩

def size (d : DeltaOn T) := max d.pre.length d.post.length

/-- Two canonical tables of terms, each side strictly increasing under a key `k`, that advance a
vector alike: equal, or an explicit relation. -/
theorem exact_or_relation_by {w d : DeltaOn T} {m n : Nat} (k : T → Bytes)
    (cw : Canonical w m) (cd : Canonical d n)
    (pre : w.pre.Pairwise (fun a b => k a < k b)) (post : w.post.Pairwise (fun a b => k a < k b))
    (pre' : d.pre.Pairwise (fun a b => k a < k b)) (post' : d.post.Pairwise (fun a b => k a < k b))
    (p : Vector) (L : LatticeOn T) (same : advance p w L = advance p d L) :
    w = d ∨ RelationFound L w d m n := by
  rcases side k cw cd post post' p L same with a|r
  · rcases side k (reversed cw) (reversed cd) pre pre' p L (swap p L same) with b|r
    · left
      cases w; cases d; simp_all [flip]
    · exact .inr (.inr r)
  · exact .inr (.inl r)

end Terms

theorem exact_or_relation {w d : Delta} (hw : shape w) (hd : shape d)
    (p : Vector) (L : Lattice) (same : advance p w L = advance p d L) :
    w = d ∨ RelationFound L w d (size w) (size d) := by
  obtain ⟨cw,pre,post⟩ := canonical hw
  obtain ⟨cd,pre',post'⟩ := canonical hd
  exact exact_or_relation_by key cw cd pre post pre' post' p L same

/-- Arguments to the concrete cryptographic operations. outer is SHA256
of a 32-byte digest and the 1024 little-endian 16-bit coordinates. inner
is SHA256 of parent digest, LE64 signature count and last tick. Digest
integers are unsigned 32-byte big endian. lattice reads 2048 BLAKE3 XOF
bytes. pda returns the descending-bump address for the given seed list. -/
structure ProjectionHashes where
  sha256 : Bytes → Nat
  keccak : Bytes → Bytes
  pda : Bytes → List Bytes → Option Bytes

structure Hashes extends ProjectionHashes where
  outer : Nat → Vector → Nat
  inner : Nat → UInt64 → Nat → Nat
  lattice : Lattice

instance : Coe Hashes ProjectionHashes := ⟨Hashes.toProjectionHashes⟩

structure Edge where
  parentInner : Nat
  parentRaw : Coord → Fin 65536
  signatures : UInt64
  changes : Delta

def Edge.start (e : Edge) : Vector := fun i => (e.parentRaw i).val
def parent (o : Hashes) (e : Edge) := o.outer e.parentInner e.start
def child (o : Hashes) (e : Edge) := advance e.start e.changes o.lattice
def inner (o : Hashes) (t : Header) (e : Edge) := o.inner (parent o e) e.signatures t.last
def digest (o : Hashes) (t : Header) (e : Edge) := o.outer (inner o t e) (child o e)

/-- These are local SHA binding failures, restricted to the two openings. -/
def HashFailure (o : Hashes) (t : Header) (w d : Edge) : Prop :=
  (digest o t w = digest o t d ∧
    (inner o t w ≠ inner o t d ∨ child o w ≠ child o d)) ∨
  (inner o t w = inner o t d ∧ parent o w ≠ parent o d) ∨
  (parent o w = parent o d ∧ w.start ≠ d.start)

theorem bind (o : Hashes) (t : Header) (w d : Edge)
    (hw : shape w.changes) (hd : shape d.changes)
    (eq : digest o t w = digest o t d) :
    w.changes = d.changes ∨ HashFailure o t w d ∨
      RelationFound o.lattice w.changes d.changes (size w.changes) (size d.changes) := by
  by_cases collision : HashFailure o t w d
  · exact .inr (.inl collision)
  have hi : inner o t w = inner o t d :=
    Classical.byContradiction fun ne => collision (.inl ⟨eq,.inl ne⟩)
  have hp : parent o w = parent o d :=
    Classical.byContradiction fun ne => collision (.inr (.inl ⟨hi,ne⟩))
  have hs : w.start = d.start :=
    Classical.byContradiction fun ne => collision (.inr (.inr ⟨hp,ne⟩))
  have hc : child o w = child o d :=
    Classical.byContradiction fun ne => collision (.inl ⟨eq,.inr ne⟩)
  unfold child at hc
  rw [hs] at hc
  exact (exact_or_relation hw hd _ _ hc).imp_right Or.inr

/-- Receiver selected cluster, program identity, loader, clock/sysvar
addresses and independently approved ELF digest. -/
structure Policy where
  genesis : Bytes
  program : Bytes
  loader : Bytes
  clock : Bytes
  sysvar : Bytes
  elf : Nat

inductive Mode where | creation | credit
  deriving DecidableEq

/-- Canonical funded terms are a premise. Their hash, target scope,
expiry, escrow pin and requested outcome remain checked below. -/
structure Request where
  slot : Nat
  genesis : Bytes
  tier : UInt8
  terms : Bytes
  pin : Bytes
  payer : Bytes
  payee : Bytes
  kind : UInt8
  mode : Mode

def zeros (n : Nat) : Bytes := List.replicate n 0
def ascii (s : String) := s.toUTF8.data.toList
def read (xs : List Image) (k : Bytes) := xs.find? (fun x => key x == k)
def owned (x : Image) (k : Bytes) (exec : UInt8) : Bool :=
  owner x == k && flag x == some exec

def header : Bytes := [3] ++ zeros 11 ++ [1] ++ zeros 32

/-- Genesis ProgramData slot zero with Some(zero pubkey). This is the
precise local loader profile, not a theorem about all loader histories. -/
def deployed (o : ProjectionHashes) (p : Policy) (d : Delta) : Bool := Id.run do
  let some pd := o.pda p.loader [p.program] | return false
  let some prog := read d.post p.program | return false
  let some code := read d.post pd | return false
  return pd.length == 32 && owned prog p.loader 1 &&
    data prog == [2,0,0,0] ++ pd && owned code p.loader 0 &&
    (data code).take 45 == header && (data code).length > 45 &&
    o.sha256 ((data code).drop 45) == p.elf

def time (x : Image) := le ((data x).drop 32)
def clockOK (p : Policy) (slot : Nat) (x : Image) :=
  owned x p.sysvar 0 && (data x).length == 40 &&
  le ((data x).take 8) == slot && time x < 2^63

def executionTime (p : Policy) (t : Header) (d : Delta) : Option Nat := do
  let old ← read d.pre p.clock
  let new ← read d.post p.clock
  guard (clockOK p (t.slot - 1) old && clockOK p t.slot new &&
    time old > 0 && time old ≤ time new && time new == t.nanos / 1000000000)
  return time old

def stamp (x : Image) := be (((data x).drop 41).take 8)

def step (p : Policy) (m : Mode) (now : Nat) (old : Option Image) (x : Image) : Bool :=
  match m, old with
  | .creation, none => stamp x == now
  | .creation, some a => stamp x == now && owned a (zeros 32) 0 && data a == []
  | .credit, none => false
  | .credit, some a => owned a p.program 0 && data a == data x &&
      balance a + 1 == balance x && stamp x ≤ now

theorem credit_keeps_outcome {p : Policy} {now : Nat} {old : Option Image} {x : Image}
    (h : step p .credit now old x) :
    ∃ a, old = some a ∧ data a = data x ∧ balance a + 1 = balance x ∧
      stamp a = stamp x ∧ stamp x ≤ now := by
  cases old with
  | none => simp [step] at h
  | some a =>
    simp only [step, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact ⟨a,rfl,h.1.1.2,h.1.2,by simp [stamp,h.1.1.2],h.2⟩

def intent (o : ProjectionHashes) (r : Request) := o.keccak (ascii "DRGXC/TERMS/v1" ++ r.terms)
def magic := ascii "JSP2REV1"
def expiry (r : Request) := be ((r.terms.drop 288).take 8)
def settles (r : Request) (x : Image) :=
  if r.kind == 1 then stamp x ≤ expiry r && r.payee != zeros 20
  else r.kind == 2 && stamp x > expiry r && r.payee == zeros 20

/-- Same packed fields and big-endian amount bounds as vault_order::Order::parse.
The receiver still has to source these terms from a live funded order. -/
def termsOK (x scope : Bytes) : Bool :=
  let field := fun (offset n : Nat) => (x.drop offset).take n
  x.length == 376 && field 0 32 != zeros 32 && field 0 32 != scope &&
  field 32 32 == scope && field 64 32 != zeros 32 &&
  field 96 32 == zeros 32 && field 128 16 != zeros 16 &&
  field 144 32 == zeros 32 && field 176 8 == zeros 8 &&
  field 184 8 != zeros 8 && field 192 32 != zeros 32 &&
  field 224 32 != zeros 32 && field 256 32 != zeros 32 &&
  field 288 8 != zeros 8 && field 344 32 != zeros 32

def account (o : ProjectionHashes) (p : Policy) (r : Request) : Option Bytes := do
  let pool ← o.pda p.program [ascii "JSP2SOL1", p.genesis, [r.tier]]
  guard ((r.tier == 1 || r.tier == 2) && pool.length == 32 &&
    termsOK r.terms (o.keccak (ascii "DRGPOOL5/SCOPE/v1" ++ p.program ++ p.genesis ++ pool)))
  o.pda p.program [magic, intent o r]

def body (o : ProjectionHashes) (p : Policy) (r : Request) (x : Image) :=
  owned x p.program 0 && (data x).length == 101 &&
  (data x).take 40 == magic ++ intent o r && (data x)[40]? == some r.kind &&
  ((data x).drop 49).take 32 == r.payer && r.payer != zeros 32 &&
  (data x).drop 81 == r.payee && settles r x

structure Read where
  address : Bytes
  now : Nat
  marker : Image

def locate (o : ProjectionHashes) (p : Policy) (r : Request) (t : Header) (d : Delta) :
    Option Read := do
  let address ← account o p r
  let now ← executionTime p t d
  let marker ← read d.post address
  return ⟨address,now,marker⟩

def encode (p : Policy) (z : Read) :=
  p.program ++ p.genesis ++ z.address ++ data z.marker

def route (o : ProjectionHashes) (p : Policy) (r : Request) (t : Header) (z : Read) :=
  p.program.length == 32 && p.genesis.length == 32 && z.address.length == 32 &&
  be p.genesis == t.network && r.genesis == p.genesis &&
  t.slot == r.slot && t.slot > 0 && t.slot < 128 &&
  o.keccak (p.program ++ p.genesis ++ z.address) == r.pin

def project (o : ProjectionHashes) (p : Policy) (r : Request) (t : Header)
    (d : Delta) : Option Bytes := do
  let z ← locate o p r t d
  guard (deployed o p d && route o p r t z && body o p r z.marker &&
    step p r.mode z.now (read d.pre z.address) z.marker)
  return encode p z

def check (o : Hashes) (p : Policy) (r : Request) (t : Header) (w : Edge) : Option Bytes :=
  let d := w.changes
  match locate o p r t d with
  | none => none
  | some z =>
    if shape d && digest o t w == t.bank && deployed o p d && route o p r t z &&
       body o p r z.marker && step p r.mode z.now (read d.pre z.address) z.marker
    then some (encode p z) else none

theorem check_project (o : Hashes) (p : Policy) (r : Request) (t : Header) (w : Edge)
    (hw : shape w.changes) (eq : digest o t w = t.bank) :
    check o p r t w = project o p r t w.changes := by
  cases hz : locate o p r t w.changes with
  | none => simp [check,project,hz]
  | some z =>
    simp [check,project,hz,hw,eq,guard]
    split <;> rfl

/-- The output opens the real changed marker and deployment, and the
previous live image (or its absence from the pre-side of this net change).
The receipt itself neither publishes a root nor transfers funds. -/
def Observed (o : Hashes) (p : Policy) (r : Request) (t : Header) (d : Delta) (b : Bytes) : Prop :=
  ∃ z : Read, account o p r = some z.address ∧
    executionTime p t d = some z.now ∧ read d.post z.address = some z.marker ∧
    z.marker ∈ d.post ∧ deployed o p d ∧ route o p r t z ∧ body o p r z.marker ∧
    step p r.mode z.now (read d.pre z.address) z.marker ∧
    b = encode p z ∧ b.length = 197

private theorem unpack {o : ProjectionHashes} {p : Policy} {r : Request} {t : Header} {d : Delta} {z : Read}
    (h : locate o p r t d = some z) :
    account o p r = some z.address ∧ executionTime p t d = some z.now ∧
    read d.post z.address = some z.marker ∧ z.marker ∈ d.post := by
  cases ha : account o p r with
  | none => simp [locate,ha] at h
  | some a =>
    cases hn : executionTime p t d with
    | none => simp [locate,ha,hn] at h
    | some n =>
      cases hx : read d.post a with
      | none => simp [locate,ha,hn,hx] at h
      | some x =>
        simp [locate,ha,hn,hx] at h
        subst z
        exact ⟨rfl,rfl,hx,List.mem_of_find?_eq_some hx⟩

/-- What the check establishes directly on the supplied edge, before comparing it
with the complete frozen delta. -/
theorem checked_edge {o : Hashes} {p : Policy} {r : Request} {t : Header} {w : Edge} {b : Bytes}
    (accepted : check o p r t w = some b) :
    shape w.changes = true ∧ digest o t w = t.bank ∧ Observed o p r t w.changes b := by
  simp only [check] at accepted
  split at accepted
  · contradiction
  · rename_i z hz
    split at accepted
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨hw, hwbank⟩, dep⟩, rt⟩, bod⟩, st⟩ := ok
      obtain ⟨a, e, m, u⟩ := unpack hz
      have enc := (Option.some.inj accepted).symm
      refine ⟨hw, hwbank, z, a, e, m, u, dep, rt, bod, st, enc, ?_⟩
      simp only [route, body, Bool.and_eq_true, beq_iff_eq] at rt bod
      rw [enc]
      simp only [encode, List.length_append]
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, glen⟩, alen⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := rt
      obtain ⟨⟨⟨⟨⟨⟨⟨_, dlen⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := bod
      omega
    · contradiction

/-- A valid certified target fixes the real child's bank digest. Assume D is
the *complete* actual net delta and its ordinary parent opening (including
sysvars, fees and all non-transactional changes). Same local crypto
operations for real and proposed data. Failure cases describe the exact
pairs for SHA binding, or a bounded relation for BLAKE3. No universal
injectivity or abstract nonexistence of lattice relations is postulated. -/
theorem sound {o : Hashes} {p : Policy} {r : Request} {t : Header} {w d : Edge} {b : Bytes}
    (accepted : check o p r t w = some b) (actual : shape d.changes)
    (frozen : digest o t d = t.bank) :
    Observed o p r t d.changes b ∨ HashFailure o t w d ∨
      RelationFound o.lattice w.changes d.changes (size w.changes) (size d.changes) := by
  obtain ⟨hw, hwbank, observation⟩ := checked_edge accepted
  rcases bind o t w d hw actual (hwbank.trans frozen.symm) with eq | bad
  · exact .inl (eq ▸ observation)
  · exact .inr bad

/-- Code continuity requires authenticated deployment bytes in this profile.
The 45-byte ProgramData prefix includes deployment slot zero. A change
in deployment slot cannot be hidden behind a correct ELF label. -/
theorem deployment_opened {o : ProjectionHashes} {p : Policy} {d : Delta} (ok : deployed o p d) :
    ∃ pd prog code, o.pda p.loader [p.program] = some pd ∧
    read d.post p.program = some prog ∧ read d.post pd = some code ∧
    owned prog p.loader 1 ∧ data prog = [2,0,0,0] ++ pd ∧
    owned code p.loader 0 ∧ (data code).take 45 = header ∧
    (data code).length > 45 ∧ o.sha256 ((data code).drop 45) = p.elf := by
  cases ha : o.pda p.loader [p.program] with
  | none => simp [deployed,ha] at ok
  | some pd =>
    cases hp : read d.post p.program with
    | none => simp [deployed,ha,hp] at ok
    | some prog =>
      cases hc : read d.post pd with
      | none => simp [deployed,ha,hp,hc] at ok
      | some code =>
        simp [deployed,ha,hp,hc] at ok
        obtain ⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,e⟩,f⟩,g⟩ := ok
        exact ⟨pd,prog,code,rfl,rfl,hc,a,b,c,e,f,g⟩

theorem outcome_time {r : Request} {x : Image} (ok : settles r x) :
    (r.kind = 1 ∧ stamp x ≤ expiry r ∧ r.payee ≠ zeros 20) ∨
    (r.kind = 2 ∧ expiry r < stamp x ∧ r.payee = zeros 20) := by
  unfold settles at ok
  split at ok
  · rename_i eq
    exact .inl ⟨by simpa using eq, by simpa using ok⟩
  · right
    simpa [and_assoc] using ok

/-- First authenticate the target with Votor, then check exactly that
target's bank and the independently chosen request. -/
def receive (h : Votor.Checks) (initial : Votor.Schedule) (changes : List Votor.Schedule)
    (cert : Votor.Certificate) (footer : Votor.Footer) (o : Hashes)
    (p : Policy) (r : Request) (w : Edge) : Option (Header × Bytes) := do
  let t ← Votor.receive h initial changes cert footer
  let b ← check o p r t w
  return (t,b)

/-- Conditional settlement read under an enrolled schedule, truthful BLS
and footer checks, valid block execution and authenticated epoch changes.
The bank preimage and complete net changes of that block must be supplied
as the actual edge. Explicit failure cases are local to this pair of
inputs. This theorem neither proves the cryptographic assumptions nor
turns a valid observation into authority to transfer value. -/
theorem receive_sound {h : Votor.Checks} {initial : Votor.Schedule}
    {changes : List Votor.Schedule} {cert : Votor.Certificate} {footer : Votor.Footer}
    {o : Hashes} {p : Policy} {r : Request} {w d : Edge} {t : Header} {b : Bytes}
    (ok : receive h initial changes cert footer o p r w = some (t,b))
    (actual : shape d.changes) (frozen : digest o t d = t.bank) :
    t.network = initial.network ∧ t.slot = cert.slot ∧ t.block = cert.block ∧
    h.opens t footer.proof ∧ (∃ s, Votor.Chain h initial changes s ∧
      Votor.wellFormed s ∧ s.epoch = t.slot / initial.width ∧ Votor.quorum h s cert) ∧
    (Observed o p r t d.changes b ∨ HashFailure o t w d ∨
      RelationFound o.lattice w.changes d.changes (size w.changes) (size d.changes)) := by
  cases receipt : Votor.receive h initial changes cert footer with
  | none => simp [receive, receipt] at ok
  | some target =>
    cases accepted : check o p r target w with
    | none => simp [receive,receipt,accepted] at ok
    | some record =>
      simp [receive,receipt,accepted] at ok
      obtain ⟨rfl,rfl⟩ := ok
      obtain ⟨net,_,slot,block,_,opened,path⟩ := Votor.receive_sound receipt
      exact ⟨net,slot,block,opened,path,sound accepted actual frozen⟩

/-- The same approved order on the same actual edge cannot certify two
different receipts, including a fill versus an expiry. The mode and
expected kind, payer and payee may differ between the requests. -/
theorem exclusive {o : Hashes} {p : Policy} {r s : Request} {t : Header}
    {d : Delta} {b c : Bytes} (a : Observed o p r t d b) (e : Observed o p s t d c)
    (terms : r.terms = s.terms) (tier : r.tier = s.tier) :
    b = c ∧ r.kind = s.kind := by
  obtain ⟨x,ax,_,mx,_,_,_,bx,_,ex,_⟩ := a
  obtain ⟨y,ay,_,my,_,_,_,by',_,ey,_⟩ := e
  have ac : account o p r = account o p s := by simp [account,intent,terms,tier]
  have addr := Option.some.inj (ax.symm.trans (ac.trans ay))
  rw [addr] at mx
  have same := Option.some.inj (mx.symm.trans my)
  constructor
  · simp only [ex, ey, encode, addr, same]
  · simp only [body,Bool.and_eq_true,beq_iff_eq] at bx by'
    have left := bx.1.1.1.1.2
    rw [same] at left
    exact Option.some.inj (left.symm.trans by'.1.1.1.1.2)

/-- Two successful requests against the same edge select the same outcome for an order. -/
theorem check_exclusive {o : Hashes} {p : Policy} {r s : Request} {t : Header}
    {w : Edge} {b c : Bytes} (a : check o p r t w = some b) (e : check o p s t w = some c)
    (terms : r.terms = s.terms) (tier : r.tier = s.tier) :
    b = c ∧ r.kind = s.kind :=
  exclusive (checked_edge a).2.2 (checked_edge e).2.2 terms tier

/-- The creation and credit requests are disjoint even for the same timestamp. -/
theorem creation_ne_credit {p : Policy} {now : Nat} {old : Option Image} {x : Image}
    (len : (data x).length = 101)
    (create : step p .creation now old x) (credit : step p .credit now old x) : False := by
  obtain ⟨a,rfl,same,_⟩ := credit_keeps_outcome credit
  simp only [step,Bool.and_eq_true,beq_iff_eq] at create
  rw [← same, create.2] at len
  contradiction

end Solana.Bank
