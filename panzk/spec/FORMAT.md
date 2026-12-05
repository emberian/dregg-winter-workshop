# Canonical S-expression interchange format

One format is shared by the HOL4 exporter (`hol4/`), the Lean port (`lean/PanZk/`) and the Lean
emitters (`panzk-emit`, `panzk-zkvm-emit`), which read programs and states in it. HOL4 is the source of truth: `vectors/crep.sexp`,
`vectors/pan.sexp` and `vectors/compile.sexp` are printed by HOL4 (`hol4/pancakeVectorScript.sml`)
from terms it evaluated with the upstream CakeML Pancake definitions. `vectors/teeth/` holds a
hand-written mutant (a store of 99 recorded with final memory 100) that HOL4 did not print; no
checker in the tree reads it yet.

## Lexical layer

- A file is a sequence of top-level forms, one per line, each terminated by `\n`.
  Lines starting with `;` are comments.
- A form is an atom or a list `(` form* `)`. Elements are separated by exactly one space;
  there is no space after `(` or before `)`.
- Atoms:
  - natural number: decimal, no leading zeros (`0` itself allowed), unbounded;
  - symbol: `[A-Za-z_][A-Za-z0-9_.-]*`;
  - string: `"` ... `"`, where every byte outside printable ASCII, plus `"` and `\`, is written
    `\xHH` (two upper-case hex digits).
- Machine words are printed as their unsigned value (`w2n`). All vectors use 64-bit words
  (`:64 word`) and little-endian memory (`be = F`).

## Encoding rule for datatypes

A value of a HOL4 datatype is printed as `(Ctor arg1 ... argN)` using the constructor name
exactly as declared in the HOL4 theory and the arguments in declared order. Nullary constructors
are printed as `(Ctor)`. Containers:

| HOL4 type            | encoding                                             |
|----------------------|------------------------------------------------------|
| `'a list`            | `(x1 ... xn)`                                        |
| `'a option`          | `(None)` / `(Some x)`                                |
| `a # b` (tuples)     | `(x y ...)` flattened right-nested tuple             |
| `mlstring`, `string` | string atom                                          |
| `num`, `'a word`     | number atom                                          |
| `bool`               | `0` / `1`                                            |
| finite map           | `((k v) ...)` sorted by key (numbers ascending, strings bytewise) |

Datatypes covered: `crepLang$exp`, `crepLang$prog`, `panLang$shape`, `panLang$exp`,
`panLang$prog`, `asm$binop` (`Add Sub And Or Xor`), `asm$cmp`
(`Equal Lower Less Test NotEqual NotLower NotLess NotTest`), `ast$shift` (`Lsl Lsr Asr Ror`),
`panSem$word_lab`, `panSem$v`, the `result` types of `crepSem` and `panSem`, and `ffi$final_event`.

## States

A crepLang state is printed with a fixed field order:

    (state (locals FMAP) (globals FMAP) (memaddrs (a1 ... an)) (memory ((a v) ...))
           (sh_memaddrs (a ...)) (clock N) (be 0) (base_addr N) (top_addr N)
           (code ((NAME (PARAMS...) PROG) ...)) (ffi N) (io_events (EV ...)))

`memaddrs` is sorted ascending; `memory` lists the contents of exactly the addresses in
`memaddrs`, in the same order (the memory function is `Word 0` elsewhere). panLang states insert
`(eshapes FMAP)` immediately after `globals`; this is the upstream `panSem$state.eshapes` map and
is required by `Raise` and exception handlers. Their locals/globals use the panSem value encoding,
and code is `(code ((NAME ((PARAM SHAPE) ...) PROG) ...))`.

## FFI oracle

All vectors use one deterministic oracle. The FFI state is a counter `c : num` (printed as
`(ffi c)`). A call `ExtCall name` with configuration bytes `conf` and array bytes `bytes` returns
the counter `c + 1` and the new array

    new_bytes[i] = bytes[i] + n2w c + n2w (SUM (MAP w2n conf)) + n2w (LENGTH name)    (mod 256)

and appends the event `(IO_event (ExtCall NAME) (conf...) ((old new) ...))` to `io_events`.
Shared-memory operations are not exercised by the vectors.

## Vector records

    (crep-eval (name STR) (prog PROG) (state STATE) (result RES) (final STATE))
    (pan-eval (name STR) (prog PROG) (state STATE) (result RES) (final STATE))
    (pan-to-crep (name STR) (pan-code ...) (crep-code ...))

`RES` is the `option` of the semantics' `result` type, e.g. `(None)`, `(Some (Return (Word 7)))`,
`(Some (TimeOut))`. Any change to this document is made by the HOL4 exporter first; the
consumers follow.
