namespace PanZk.Pancake

abbrev Word := BitVec 64
abbrev Word32 := BitVec 32
abbrev Word8 := BitVec 8
abbrev Name := String

inductive Binop where
  | Add | Sub | And | Or | Xor
  deriving BEq, Repr

inductive Cmp where
  | Equal | Lower | Less | Test | NotEqual | NotLower | NotLess | NotTest
  deriving BEq, Repr

inductive Shift where
  | Lsl | Lsr | Asr | Ror
  deriving BEq, Repr

inductive WordLab where
  | Word (value : Word)
  deriving BEq, Repr

namespace Pan

inductive Shape where
  | One
  | Comb (shapes : List Shape)
  deriving BEq, Repr

inductive VarKind where
  | Local | Global
  deriving BEq, Repr

inductive Exp where
  | Const (value : Word)
  | Var (kind : VarKind) (name : Name)
  | Struct (exps : List Exp)
  | Field (index : Nat) (exp : Exp)
  | Load (shape : Shape) (addr : Exp)
  | Load32 (addr : Exp)
  | LoadByte (addr : Exp)
  | Op (op : Binop) (args : List Exp)
  | PanopMul (args : List Exp)
  | Cmp (cmp : Cmp) (left right : Exp)
  | Shift (shift : Shift) (exp : Exp) (amount : Nat)
  | BaseAddr
  | TopAddr
  | BytesInWord
  deriving BEq, Repr

structure RetTarget where
  kind : VarKind
  name : Name
  deriving BEq, Repr

inductive OpSize where
  | Op8 | OpW | Op32 | Op16
  deriving BEq, Repr

inductive Prog where
  | Skip
  | Dec (name : Name) (shape : Shape) (exp : Exp) (body : Prog)
  | Assign (kind : VarKind) (name : Name) (source : Exp)
  | Store (dest source : Exp)
  | Store32 (dest source : Exp)
  | StoreByte (dest source : Exp)
  | Seq (first second : Prog)
  | If (cond : Exp) (thenBranch elseBranch : Prog)
  | While (cond : Exp) (body : Prog)
  | Break
  | Continue
  | Call (callType : Option (Option RetTarget × Option (Name × Name × Prog)))
    (function : Name) (args : List Exp)
  | DecCall (name : Name) (shape : Shape) (function : Name) (args : List Exp) (body : Prog)
  | ExtCall (name : Name) (confPtr confLen arrayPtr arrayLen : Exp)
  | Raise (event : Name) (value : Exp)
  | Return (value : Exp)
  | ShMemLoad (size : OpSize) (kind : VarKind) (name : Name) (addr : Exp)
  | ShMemStore (size : OpSize) (addr value : Exp)
  | Tick
  | Annot (category text : Name)
  deriving BEq, Repr

abbrev ExceptionHandler := Name × Name × Prog
abbrev CallType := Option (Option RetTarget × Option ExceptionHandler)

inductive Value where
  | Val (value : WordLab)
  | Struct (values : List Value)
  deriving BEq, Repr

structure Param where
  name : Name
  shape : Shape
  deriving BEq, Repr

structure Function where
  params : List Param
  body : Prog
  deriving BEq, Repr

end Pan

namespace Crep

inductive Exp where
  | Const (value : Word)
  | Var (name : Nat)
  | Load (addr : Exp)
  | Load32 (addr : Exp)
  | LoadByte (addr : Exp)
  | LoadGlob (addr : BitVec 5)
  | Op (op : Binop) (args : List Exp)
  | CrepopMul (args : List Exp)
  | Cmp (cmp : Cmp) (left right : Exp)
  | Shift (shift : Shift) (exp : Exp) (amount : Nat)
  | BaseAddr
  | TopAddr
  deriving BEq, Repr

inductive Memop where
  | Load | Store | Load8 | Store8 | Load16 | Store16 | Load32 | Store32
  deriving BEq, Repr

inductive Prog where
  | Skip
  | Dec (name : Nat) (exp : Exp) (body : Prog)
  | Assign (name : Nat) (source : Exp)
  | Store (dest source : Exp)
  | Store32 (dest source : Exp)
  | StoreByte (dest source : Exp)
  | StoreGlob (dest : BitVec 5) (source : Exp)
  | Seq (first second : Prog)
  | If (cond : Exp) (thenBranch elseBranch : Prog)
  | While (cond : Exp) (body : Prog)
  | Break
  | Continue
  | Call (returnPart : Option (Option Nat × Prog × Option (Word × Prog)))
    (function : Name) (args : List Exp)
  | ExtCall (name : Name) (confPtr confLen arrayPtr arrayLen : Nat)
  | Raise (event : Word)
  | Return (value : Exp)
  | ShMem (op : Memop) (name : Nat) (addr : Exp)
  | Tick
  deriving BEq, Repr

abbrev ReturnPart := Option Nat × Prog × Option (Word × Prog)

structure Function where
  params : List Nat
  body : Prog
  deriving BEq, Repr

end Crep

inductive FFIName where
  | ExtCall (name : Name)
  | SharedMemRead
  | SharedMemWrite
  deriving BEq, Repr

structure IOEvent where
  name : FFIName
  conf : List Word8
  bytes : List (Word8 × Word8)
  deriving BEq, Repr

inductive FFIOutcome where
  | FFI_failed | FFI_diverged
  deriving BEq, Repr

structure FinalEvent where
  name : FFIName
  conf : List Word8
  bytes : List Word8
  outcome : FFIOutcome
  deriving BEq, Repr

inductive CrepResult where
  | Error | TimeOut | Break | Continue
  | Return (value : WordLab)
  | Exception (event : Word)
  | FinalFFI (event : FinalEvent)
  deriving BEq, Repr

inductive PanResult where
  | Error | TimeOut | Break | Continue
  | Return (value : Pan.Value)
  | Exception (event : Name) (value : Pan.Value)
  | FinalFFI (event : FinalEvent)
  deriving BEq, Repr

end PanZk.Pancake
