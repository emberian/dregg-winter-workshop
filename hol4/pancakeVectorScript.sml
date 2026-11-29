Theory pancakeVector
Ancestors
  panSem crepSem pan_to_crep
Libs
  bossLib wordsLib wordsSyntax mlstringSyntax listSyntax optionSyntax pairSyntax
  pred_setSyntax

open bossLib wordsLib;
val _ = computeLib.add_funs [listTheory.LIST_TO_SET, bitstringTheory.v2w_T, bitstringTheory.v2w_F];

fun eval_tm tm = rhs (concl (EVAL tm));
fun mono_apply f x =
  let val (dom,_) = dom_rng (type_of f)
      val theta = match_type dom (type_of x)
  in mk_comb (inst theta f,x) end;
fun project accessor tm = eval_tm (mono_apply accessor tm);

fun hex_digit n = String.str (String.sub ("0123456789ABCDEF",n));
fun quote s =
  let fun escape c acc =
        let val n = Char.ord c in
          if n < 32 orelse n > 126 orelse c = #"\"" orelse c = #"\\" then
            "\\x" ^ hex_digit (n div 16) ^ hex_digit (n mod 16) ^ acc
          else String.str c ^ acc
        end
  in "\"" ^ CharVector.foldr (fn (c,acc) => escape c acc) "" s ^ "\"" end;

fun tuple_body tm =
  if pairSyntax.is_pair tm then
    let val (a,b) = pairSyntax.dest_pair tm
    in pp a ^ " " ^ tuple_body b end
  else pp tm
and pp tm =
  if wordsSyntax.is_word_literal tm then
    Arbnum.toString (wordsSyntax.dest_word_literal tm)
  else if numSyntax.is_numeral tm then
    Arbnum.toString (numSyntax.dest_numeral tm)
  else if mlstringSyntax.is_mlstring_literal tm then
    quote (mlstringSyntax.dest_mlstring tm)
  else if listSyntax.is_list tm then
    "(" ^ String.concatWith " " (map pp (#1 (listSyntax.dest_list tm))) ^ ")"
  else if optionSyntax.is_none tm then "(None)"
  else if optionSyntax.is_some tm then
    "(Some " ^ pp (optionSyntax.dest_some tm) ^ ")"
  else if pairSyntax.is_pair tm then "(" ^ tuple_body tm ^ ")"
  else if aconv tm boolSyntax.T then "1"
  else if aconv tm boolSyntax.F then "0"
  else
    let val (head,args) = strip_comb tm
        val (Name,_) = dest_const head
    in "(" ^ String.concatWith " " (Name :: map pp args) ^ ")" end;

datatype sort_key = NumKey of Arbnum.num | StringKey of string;
fun sort_key tm =
  if wordsSyntax.is_word_literal tm then NumKey (wordsSyntax.dest_word_literal tm)
  else if numSyntax.is_numeral tm then NumKey (numSyntax.dest_numeral tm)
  else if mlstringSyntax.is_mlstring_literal tm then StringKey (mlstringSyntax.dest_mlstring tm)
  else raise Fail "unsupported finite-map key";
fun key_compare a b =
  case (sort_key a,sort_key b) of
    (NumKey x,NumKey y) => Arbnum.compare (x,y)
  | (StringKey x,StringKey y) => String.compare (x,y)
  | _ => raise Fail "mixed finite-map key types";
fun key_insert x xs =
  case xs of
    [] => [x]
  | y :: ys => if key_compare x y = GREATER then y :: key_insert x ys else x :: y :: ys;
fun sort_keys xs = List.foldl (fn (x,acc) => key_insert x acc) [] xs;
fun enum_set tm = pred_setSyntax.strip_set tm;

fun fmap_entries fm =
  let val dom = project ``finite_map$FDOM`` fm
      val keys = sort_keys (enum_set dom)
  in map (fn k => (k,optionSyntax.dest_some
    (eval_tm ``finite_map$FLOOKUP ^fm ^k``))) keys end;
fun pp_fmap fm =
  "(" ^ String.concatWith " " (map (fn (k,v) => "(" ^ pp k ^ " " ^ pp v ^ ")")
    (fmap_entries fm)) ^ ")";
fun pp_set tm =
  "(" ^ String.concatWith " " (map pp (sort_keys (enum_set tm))) ^ ")";

fun field name value = "(" ^ name ^ " " ^ value ^ ")";
fun pp_memory accessor state addrs =
  let val memory = project accessor state
  in "(" ^ String.concatWith " " (map (fn addr =>
       let val value = eval_tm (mk_comb (memory,addr))
       in "(" ^ pp addr ^ " " ^ pp value ^ ")" end) addrs) ^ ")" end;

fun record_accessor theory record_name field_name =
  prim_mk_const {Name = "recordtype." ^ record_name ^ ".seldef." ^ field_name, Thy = theory};
fun state_projection theory field_name state =
  project (record_accessor theory "state" field_name) state;
fun ffi_projection field_name state =
  project (record_accessor "ffi" "ffi_state" field_name) state;

fun pp_crep_state state =
  let val addrs = sort_keys (enum_set (state_projection "crepSem" "memaddrs" state))
      val ffi = state_projection "crepSem" "ffi" state
  in String.concatWith " " ["(state",
    field "locals" (pp_fmap (state_projection "crepSem" "locals" state)),
    field "globals" (pp_fmap (state_projection "crepSem" "globals" state)),
    field "memaddrs" ("(" ^ String.concatWith " " (map pp addrs) ^ ")"),
    field "memory" (pp_memory (record_accessor "crepSem" "state" "memory") state addrs),
    field "sh_memaddrs" (pp_set (state_projection "crepSem" "sh_memaddrs" state)),
    field "clock" (pp (state_projection "crepSem" "clock" state)),
    field "be" (pp (state_projection "crepSem" "be" state)),
    field "base_addr" (pp (state_projection "crepSem" "base_addr" state)),
    field "top_addr" (pp (state_projection "crepSem" "top_addr" state)),
    field "code" (pp_fmap (state_projection "crepSem" "code" state)),
    field "ffi" (pp (ffi_projection "ffi_state" ffi)),
    field "io_events" (pp (ffi_projection "io_events" ffi)) ^ ")"] end;

fun pp_pan_state state =
  let val addrs = sort_keys (enum_set (state_projection "panSem" "memaddrs" state))
      val ffi = state_projection "panSem" "ffi" state
  in String.concatWith " " ["(state",
    field "locals" (pp_fmap (state_projection "panSem" "locals" state)),
    field "globals" (pp_fmap (state_projection "panSem" "globals" state)),
    field "eshapes" (pp_fmap (state_projection "panSem" "eshapes" state)),
    field "memaddrs" ("(" ^ String.concatWith " " (map pp addrs) ^ ")"),
    field "memory" (pp_memory (record_accessor "panSem" "state" "memory") state addrs),
    field "sh_memaddrs" (pp_set (state_projection "panSem" "sh_memaddrs" state)),
    field "clock" (pp (state_projection "panSem" "clock" state)),
    field "be" (pp (state_projection "panSem" "be" state)),
    field "base_addr" (pp (state_projection "panSem" "base_addr" state)),
    field "top_addr" (pp (state_projection "panSem" "top_addr" state)),
    field "code" (pp_fmap (state_projection "panSem" "code" state)),
    field "ffi" (pp (ffi_projection "ffi_state" ffi)),
    field "io_events" (pp (ffi_projection "io_events" ffi)) ^ ")"] end;

fun w n = wordsSyntax.mk_wordii (n,64);
fun w5 n = wordsSyntax.mk_wordii (n,5);
fun num n = numSyntax.mk_numeral (Arbnum.fromInt n);
fun name s = mlstringSyntax.mk_mlstring s;
fun cword n = ``panSem$Word ^(w n)``;
fun pword n = ``panSem$Val (panSem$Word ^(w n))``;
fun at64 tm = inst [mk_vartype "'a" |-> ``:64``] tm;
fun mk_list xs ty = listSyntax.mk_list (xs,ty);

val oracle = ``((\(fname:ffi$ffiname) (c:num) (conf:word8 list) (bytes:word8 list).
  case fname of
  | ffi$ExtCall n => ffi$Oracle_return (c+1)
      (MAP (\b. b + n2w c + n2w (SUM (MAP w2n conf)) + n2w (mlstring$strlen n)) bytes)
  | ffi$SharedMem _ => ffi$Oracle_final ffi$FFI_failed):(num) ffi$oracle)``;

fun ffi_state counter =
  ``<| oracle := ^oracle; ffi_state := ^(num counter); io_events := [] |>``;

fun crep_state locals globals memory code clock counter =
  let val local_alist = mk_list (map (fn (n,v) => pairSyntax.mk_pair (num n,cword v)) locals)
        (pairSyntax.mk_prod (numSyntax.num,``:64 panSem$word_lab``))
      val global_alist = mk_list (map (fn (n,v) => pairSyntax.mk_pair (w5 n,cword v)) globals)
        (pairSyntax.mk_prod (``:5 word``,``:64 panSem$word_lab``))
      val mem_alist = mk_list (map (fn (n,v) => pairSyntax.mk_pair (w n,cword v)) memory)
        (pairSyntax.mk_prod (``:64 word``,``:64 panSem$word_lab``))
      val memaddrs = mk_list (map (w o fst) memory) ``:64 word``
      val memfun = ``\a. case ALOOKUP ^mem_alist a of SOME v => v | NONE => panSem$Word 0w``
      val code_alist = mk_list (map (fn (n,p,b) => pairSyntax.mk_pair (name n,
        pairSyntax.mk_pair (mk_list (map num p) numSyntax.num,at64 b))) code)
        (pairSyntax.mk_prod (mlstringSyntax.mlstring_ty,
          pairSyntax.mk_prod (listSyntax.mk_list_type numSyntax.num,``:64 crepLang$prog``)))
  in ``(<| locals := alist_to_fmap ^local_alist;
          globals := alist_to_fmap ^global_alist;
          memaddrs := set ^memaddrs; memory := ^memfun; sh_memaddrs := {};
          clock := ^(num clock); be := F; base_addr := 0w; top_addr := 4096w;
          code := alist_to_fmap ^code_alist; ffi := ^(ffi_state counter) |>
        :(64,num) crepSem$state)`` end;

fun pan_state locals globals eshapes memory code clock counter =
  let val local_alist = mk_list (map (fn (n,v) => pairSyntax.mk_pair (name n,v)) locals)
        (pairSyntax.mk_prod (mlstringSyntax.mlstring_ty,``:64 panSem$v``))
      val global_alist = mk_list (map (fn (n,v) => pairSyntax.mk_pair (name n,v)) globals)
        (pairSyntax.mk_prod (mlstringSyntax.mlstring_ty,``:64 panSem$v``))
      val eshape_alist = mk_list (map (fn (n,v) => pairSyntax.mk_pair (name n,v)) eshapes)
        (pairSyntax.mk_prod (mlstringSyntax.mlstring_ty,``:panLang$shape``))
      val mem_alist = mk_list (map (fn (n,v) => pairSyntax.mk_pair (w n,cword v)) memory)
        (pairSyntax.mk_prod (``:64 word``,``:64 panSem$word_lab``))
      val memaddrs = mk_list (map (w o fst) memory) ``:64 word``
      val memfun = ``\a. case ALOOKUP ^mem_alist a of SOME v => v | NONE => panSem$Word 0w``
      val param_ty = pairSyntax.mk_prod (mlstringSyntax.mlstring_ty,``:panLang$shape``)
      val code_alist = mk_list (map (fn (n,p,b) => pairSyntax.mk_pair (name n,
        pairSyntax.mk_pair (mk_list (map pairSyntax.mk_pair p) param_ty,at64 b))) code)
        (pairSyntax.mk_prod (mlstringSyntax.mlstring_ty,
          pairSyntax.mk_prod (listSyntax.mk_list_type param_ty,``:64 panLang$prog``)))
  in ``(<| locals := alist_to_fmap ^local_alist;
          globals := alist_to_fmap ^global_alist; eshapes := alist_to_fmap ^eshape_alist;
          memaddrs := set ^memaddrs; memory := ^memfun; sh_memaddrs := {};
          clock := ^(num clock); be := F; base_addr := 0w; top_addr := 4096w;
          code := alist_to_fmap ^code_alist; ffi := ^(ffi_state counter) |>
        :(64,num) panSem$state)`` end;

val empty_crep = crep_state [] [] [] [] 10 0;
val empty_pan = pan_state [] [] [] [] [] 10 0;

fun crep_eval name_text prog state =
  let val prog64 = at64 prog;
      val evaluated = eval_tm ``crepSem$evaluate (^prog64,^state)``;
      val (result,final) = pairSyntax.dest_pair evaluated
  in "(crep-eval " ^ String.concatWith " " [field "name" (quote name_text),
       field "prog" (pp prog64), field "state" (pp_crep_state state),
       field "result" (pp result), field "final" (pp_crep_state final)] ^ ")" end;

fun pan_eval name_text prog state =
  let val prog64 = at64 prog;
      val evaluated = eval_tm ``panSem$evaluate (^prog64,^state)``;
      val (result,final) = pairSyntax.dest_pair evaluated
  in "(pan-eval " ^ String.concatWith " " [field "name" (quote name_text),
       field "prog" (pp prog64), field "state" (pp_pan_state state),
       field "result" (pp result), field "final" (pp_pan_state final)] ^ ")" end;

fun crep_return e = ``crepLang$Return ^e``;
fun pan_return e = ``panLang$Return ^e``;

fun prefer pairs = List.app (fn (n,tm) => temp_overload_on (n,tm)) pairs;
val _ = prefer [
  ("Const",``crepLang$Const``), ("Var",``crepLang$Var``),
  ("Load",``crepLang$Load``), ("Load32",``crepLang$Load32``),
  ("LoadByte",``crepLang$LoadByte``), ("LoadGlob",``crepLang$LoadGlob``),
  ("Op",``crepLang$Op``), ("Crepop",``crepLang$Crepop``),
  ("Cmp",``crepLang$Cmp``), ("Shift",``crepLang$Shift``),
  ("BaseAddr",``crepLang$BaseAddr``), ("TopAddr",``crepLang$TopAddr``),
  ("Skip",``crepLang$Skip``), ("Dec",``crepLang$Dec``),
  ("Assign",``crepLang$Assign``), ("Store",``crepLang$Store``),
  ("Store32",``crepLang$Store32``), ("StoreByte",``crepLang$StoreByte``),
  ("StoreGlob",``crepLang$StoreGlob``), ("Seq",``crepLang$Seq``),
  ("If",``crepLang$If``), ("While",``crepLang$While``),
  ("Break",``crepLang$Break``), ("Continue",``crepLang$Continue``),
  ("Call",``crepLang$Call``), ("ExtCall",``crepLang$ExtCall``),
  ("Raise",``crepLang$Raise``), ("Return",``crepLang$Return``),
  ("ShMem",``crepLang$ShMem``), ("Tick",``crepLang$Tick``)];

val crep_vectors = [
  crep_eval "const-return" (crep_return ``Const 42w``) empty_crep,
  crep_eval "dec-return" ``Dec 0 (Const 5w) (Return (Var 0))``
    (crep_state [(0,9)] [] [] [] 10 0),
  crep_eval "add" (crep_return ``Op Add [Const 1w; Const 2w; Const 3w]``) empty_crep,
  crep_eval "add-empty" (crep_return ``Op Add []``) empty_crep,
  crep_eval "sub" (crep_return ``Op Sub [Const 20w; Const 3w]``) empty_crep,
  crep_eval "sub-arity-error" (crep_return ``Op Sub [Const 20w]``) empty_crep,
  crep_eval "and" (crep_return ``Op And [Const 15w; Const 6w]``) empty_crep,
  crep_eval "or" (crep_return ``Op Or [Const 15w; Const 6w]``) empty_crep,
  crep_eval "xor" (crep_return ``Op Xor [Const 15w; Const 6w]``) empty_crep,
  crep_eval "mul" (crep_return ``Crepop Mul [Const 7w; Const 8w]``) empty_crep,
  crep_eval "equal" (crep_return ``Cmp Equal (Const 7w) (Const 7w)``) empty_crep,
  crep_eval "lower" (crep_return ``Cmp Lower (Const 0w) (Const 0xFFFFFFFFFFFFFFFFw)``) empty_crep,
  crep_eval "less" (crep_return ``Cmp Less (Const 0w) (Const 0xFFFFFFFFFFFFFFFFw)``) empty_crep,
  crep_eval "test" (crep_return ``Cmp Test (Const 1w) (Const 1w)``) empty_crep,
  crep_eval "not-equal" (crep_return ``Cmp NotEqual (Const 7w) (Const 8w)``) empty_crep,
  crep_eval "not-lower" (crep_return ``Cmp NotLower (Const 0w) (Const 0xFFFFFFFFFFFFFFFFw)``) empty_crep,
  crep_eval "not-less" (crep_return ``Cmp NotLess (Const 0w) (Const 0xFFFFFFFFFFFFFFFFw)``) empty_crep,
  crep_eval "not-test" (crep_return ``Cmp NotTest (Const 1w) (Const 1w)``) empty_crep,
  crep_eval "lsl" (crep_return ``Shift Lsl (Const 3w) 4``) empty_crep,
  crep_eval "lsr" (crep_return ``Shift Lsr (Const 48w) 4``) empty_crep,
  crep_eval "asr" (crep_return ``Shift Asr (Const 0xFFFFFFFFFFFFFFFFw) 1``) empty_crep,
  crep_eval "ror" (crep_return ``Shift Ror (Const 1w) 1``) empty_crep,
  crep_eval "shift-range-error" (crep_return ``Shift Lsl (Const 1w) 64``) empty_crep,
  crep_eval "base-top" ``Return (Op Add [BaseAddr; TopAddr])`` empty_crep,
  crep_eval "load-word" (crep_return ``Load (Const 0w)``)
    (crep_state [] [] [(0,0x0102030405060708)] [] 10 0),
  crep_eval "load32" (crep_return ``Load32 (Const 0w)``)
    (crep_state [] [] [(0,0x0102030405060708)] [] 10 0),
  crep_eval "load-byte" (crep_return ``LoadByte (Const 1w)``)
    (crep_state [] [] [(0,0x0102030405060708)] [] 10 0),
  crep_eval "store-word" ``Seq (Store (Const 0w) (Const 99w)) (Return (Load (Const 0w)))``
    (crep_state [] [] [(0,1)] [] 10 0),
  crep_eval "store32" ``Seq (Store32 (Const 4w) (Const 0xAABBCCDDw)) (Return (Load (Const 0w)))``
    (crep_state [] [] [(0,0x0102030405060708)] [] 10 0),
  crep_eval "store-byte" ``Seq (StoreByte (Const 2w) (Const 0xAAw)) (Return (Load (Const 0w)))``
    (crep_state [] [] [(0,0x0102030405060708)] [] 10 0),
  crep_eval "store32-align-error" ``Store32 (Const 1w) (Const 0w)``
    (crep_state [] [] [(0,0)] [] 10 0),
  crep_eval "globals" ``Seq (StoreGlob 3w (Const 77w)) (Return (LoadGlob 3w))`` empty_crep,
  crep_eval "while" ``While (Var 0) (Assign 0 (Op Sub [Var 0; Const 1w]))``
    (crep_state [(0,3)] [] [] [] 10 0),
  crep_eval "while-timeout" ``While (Const 1w) Skip``
    (crep_state [(0,9)] [] [] [] 2 0),
  crep_eval "while-break" ``While (Const 1w) Break`` empty_crep,
  crep_eval "while-continue-timeout" ``While (Const 1w) Continue``
    (crep_state [(0,9)] [] [] [] 2 0),
  crep_eval "if-true" ``If (Const 2w) (Return (Const 1w)) (Return (Const 0w))`` empty_crep,
  crep_eval "if-false" ``If (Const 0w) (Return (Const 1w)) (Return (Const 0w))`` empty_crep,
  crep_eval "and-empty" (crep_return ``Op And []``) empty_crep,
  crep_eval "tick" ``Tick`` empty_crep,
  crep_eval "tick-timeout" ``Tick`` (crep_state [(0,9)] [] [] [] 0 0),
  crep_eval "call-return" ``crepLang$Call NONE «f» [Const 41w]``
    (crep_state [] [] [] [("f",[0],``Return (Op Add [Var 0; Const 1w])``)] 10 0),
  crep_eval "call-assign" ``crepLang$Call (SOME (SOME 0,Return (Var 0),NONE)) «f» [Const 41w]``
    (crep_state [(0,0)] [] [] [("f",[0],``Return (Op Add [Var 0; Const 1w])``)] 10 0),
  crep_eval "raise" ``Raise 7w`` empty_crep,
  crep_eval "call-handler" ``crepLang$Call (SOME (NONE,Skip,SOME (7w,Return (Const 8w)))) «f» []``
    (crep_state [] [] [] [("f",[],``Raise 7w``)] 10 0),
  crep_eval "call-unhandled" ``crepLang$Call (SOME (NONE,Skip,NONE)) «f» []``
    (crep_state [] [] [] [("f",[],``Raise 7w``)] 10 0),
  crep_eval "extcall" ``ExtCall «inc» 0 1 2 3``
    (crep_state [(0,0),(1,2),(2,8),(3,4)] [] [(0,0x0201),(8,0x04030201)] [] 10 5)
];

val _ = prefer [
  ("Const",``panLang$Const``), ("Var",``panLang$Var``),
  ("Struct",``panLang$Struct``), ("Field",``panLang$Field``),
  ("Load",``panLang$Load``), ("Load32",``panLang$Load32``),
  ("LoadByte",``panLang$LoadByte``), ("Op",``panLang$Op``),
  ("Panop",``panLang$Panop``), ("Cmp",``panLang$Cmp``),
  ("Shift",``panLang$Shift``), ("BaseAddr",``panLang$BaseAddr``),
  ("TopAddr",``panLang$TopAddr``), ("BytesInWord",``panLang$BytesInWord``),
  ("Skip",``panLang$Skip``), ("Dec",``panLang$Dec``),
  ("Assign",``panLang$Assign``), ("Store",``panLang$Store``),
  ("Store32",``panLang$Store32``), ("StoreByte",``panLang$StoreByte``),
  ("Seq",``panLang$Seq``), ("If",``panLang$If``),
  ("While",``panLang$While``), ("Break",``panLang$Break``),
  ("Continue",``panLang$Continue``), ("Call",``panLang$Call``),
  ("DecCall",``panLang$DecCall``), ("ExtCall",``panLang$ExtCall``),
  ("Raise",``panLang$Raise``), ("Return",``panLang$Return``),
  ("ShMemLoad",``panLang$ShMemLoad``), ("ShMemStore",``panLang$ShMemStore``),
  ("Tick",``panLang$Tick``), ("Annot",``panLang$Annot``)];

val pan_vectors = [
  pan_eval "pan-const" (pan_return ``Const 42w``) empty_pan,
  pan_eval "pan-var-global" (pan_return ``Var Global «g»``)
    (pan_state [] [("g",pword 9)] [] [] [] 10 0),
  pan_eval "pan-struct-field" (pan_return ``Field 1 (Struct [Const 4w; Const 5w])``) empty_pan,
  pan_eval "pan-add" (pan_return ``Op Add [Const 1w; Const 2w; Const 3w]``) empty_pan,
  pan_eval "pan-sub" (pan_return ``Op Sub [Const 20w; Const 3w]``) empty_pan,
  pan_eval "pan-and" (pan_return ``Op And [Const 15w; Const 6w]``) empty_pan,
  pan_eval "pan-or" (pan_return ``Op Or [Const 15w; Const 6w]``) empty_pan,
  pan_eval "pan-xor" (pan_return ``Op Xor [Const 15w; Const 6w]``) empty_pan,
  pan_eval "pan-mul" (pan_return ``Panop Mul [Const 7w; Const 8w]``) empty_pan,
  pan_eval "pan-cmp" (pan_return ``Cmp NotLess (Const 0w) (Const 0xFFFFFFFFFFFFFFFFw)``) empty_pan,
  pan_eval "pan-shifts" (pan_return ``Struct [Shift Lsl (Const 3w) 4; Shift Lsr (Const 48w) 4;
    Shift Asr (Const 0xFFFFFFFFFFFFFFFFw) 1; Shift Ror (Const 1w) 1]``) empty_pan,
  pan_eval "pan-constants" (pan_return ``Struct [BaseAddr; TopAddr; BytesInWord]``) empty_pan,
  pan_eval "pan-load-shape" (pan_return ``Load (Comb [One;One]) (Const 0w)``)
    (pan_state [] [] [] [(0,11),(8,12)] [] 10 0),
  pan_eval "pan-store-struct" ``Seq (Store (Const 0w) (Struct [Const 11w; Const 12w]))
    (Return (Load (Comb [One;One]) (Const 0w)))``
    (pan_state [] [] [] [(0,0),(8,0)] [] 10 0),
  pan_eval "pan-load32" (pan_return ``Load32 (Const 0w)``)
    (pan_state [] [] [] [(0,0x0102030405060708)] [] 10 0),
  pan_eval "pan-load-byte" (pan_return ``LoadByte (Const 1w)``)
    (pan_state [] [] [] [(0,0x0102030405060708)] [] 10 0),
  pan_eval "pan-store32" ``Seq (Store32 (Const 4w) (Const 0xAABBCCDDw)) (Return (Load One (Const 0w)))``
    (pan_state [] [] [] [(0,0x0102030405060708)] [] 10 0),
  pan_eval "pan-store-byte" ``Seq (StoreByte (Const 2w) (Const 0xAAw)) (Return (Load One (Const 0w)))``
    (pan_state [] [] [] [(0,0x0102030405060708)] [] 10 0),
  pan_eval "pan-if-true" ``If (Const 2w) (Return (Const 1w)) (Return (Const 0w))`` empty_pan,
  pan_eval "pan-if-false" ``If (Const 0w) (Return (Const 1w)) (Return (Const 0w))`` empty_pan,
  pan_eval "pan-continue-timeout" ``While (Const 1w) Continue``
    (pan_state [("x",pword 1)] [] [] [] [] 2 0),
  pan_eval "pan-dec" ``Dec «x» One (Const 5w) (Return (Var Local «x»))``
    (pan_state [("x",pword 9)] [] [] [] [] 10 0),
  pan_eval "pan-assign-error" ``Assign Local «x» (Const 5w)``
    (pan_state [("x",``panSem$Struct []:64 panSem$v``)] [] [] [] [] 10 0),
  pan_eval "pan-while" ``While (Var Local «x»)
    (Assign Local «x» (Op Sub [Var Local «x»; Const 1w]))``
    (pan_state [("x",pword 3)] [] [] [] [] 10 0),
  pan_eval "pan-timeout" ``While (Const 1w) Skip`` (pan_state [("x",pword 1)] [] [] [] [] 1 0),
  pan_eval "pan-call" ``panLang$Call NONE «f» [Const 41w]``
    (pan_state [] [] [] [] [("f",[(name "x",``One``)],``Return (Op Add [Var Local «x»; Const 1w])``)] 10 0),
  pan_eval "pan-dec-call" ``DecCall «x» One «f» [Const 41w] (Return (Var Local «x»))``
    (pan_state [] [] [] [] [("f",[(name "x",``One``)],``Return (Op Add [Var Local «x»; Const 1w])``)] 10 0),
  pan_eval "pan-return-struct" (pan_return ``Struct [Const 4w; Const 5w]``) empty_pan,
  pan_eval "pan-raise" ``Raise «E» (Struct [Const 4w; Const 5w])``
    (pan_state [] [] [("E",``Comb [One;One]``)] [] [] 10 0),
  pan_eval "pan-handler" ``panLang$Call (SOME (NONE,SOME («E»,«x»,Return (Var Local «x»)))) «f» []``
    (pan_state [("x",pword 0)] [] [("E",``One``)] []
      [("f",[],``Raise «E» (Const 9w)``)] 10 0),
  pan_eval "pan-annot-tick" ``Seq (Annot «a» «b») Tick`` empty_pan,
  pan_eval "pan-extcall" ``ExtCall «inc» (Const 0w) (Const 2w) (Const 8w) (Const 4w)``
    (pan_state [] [] [] [(0,0x0201),(8,0x04030201)] [] 10 5)
];

fun pp_crep_code_term tm =
  let val triples = #1 (listSyntax.dest_list tm)
  in "(" ^ String.concatWith " " (map (fn triple =>
       let val (n,rest) = pairSyntax.dest_pair triple;
           val (params,body) = pairSyntax.dest_pair rest
       in "(" ^ pp n ^ " (" ^ pp params ^ " " ^ pp body ^ "))" end) triples) ^ ")" end;
fun compile_vector name_text code =
  let val decls = mk_list (map (fn (n,p,b) => ``panLang$Function
        <| name := ^(name n); inline := F; export := F; params := ^p; body := ^(at64 b); return := One |>``) code)
        ``:64 panLang$decl``
      val result = eval_tm ``pan_to_crep$compile_to_crep ^decls``
      val pp_input = "(" ^ String.concatWith " " (map (fn (n,p,b) =>
        "(" ^ pp (name n) ^ " (" ^ pp p ^ " " ^ pp b ^ "))") code) ^ ")"
  in "(pan-to-crep " ^ String.concatWith " " [field "name" (quote name_text),
       field "pan-code" pp_input, field "crep-code" (pp_crep_code_term result)] ^ ")" end;

val param_ty = pairSyntax.mk_prod (mlstringSyntax.mlstring_ty,``:panLang$shape``);
val no_params = mk_list [] param_ty;
val x_params = mk_list [pairSyntax.mk_pair (name "x",``One``)] param_ty;

val compile_vectors = [
  compile_vector "compile-skip" [("main",no_params,``Skip``)],
  compile_vector "compile-struct-return" [("main",no_params,``Return (Struct [Const 4w;Const 5w])``)],
  compile_vector "compile-dec-scope" [("main",no_params,
    ``Dec «x» (Comb [One;One]) (Struct [Const 4w;Const 5w]) (Return (Var Local «x»))``)],
  compile_vector "compile-dec-call" [
    ("f",x_params,``Return (Var Local «x»)``),
    ("main",no_params,``DecCall «y» One «f» [Const 9w] (Return (Var Local «y»))``)],
  compile_vector "compile-exception-handler" [
    ("f",no_params,``Raise «E» (Const 9w)``),
    ("main",no_params,``panLang$Call (SOME (NONE,SOME («E»,«x»,Return (Const 1w)))) «f» []``)],
  compile_vector "compile-extcall" [("main",no_params,
    ``ExtCall «inc» (Const 0w) (Const 2w) (Const 8w) (Const 4w)``)]
];

fun write_vectors file vectors =
  let val out = TextIO.openOut file
  in List.app (fn line => TextIO.output (out,line ^ "\n")) vectors;
     TextIO.closeOut out end;

val outputDir = case OS.Process.getEnv "PANZK_VECTORS" of SOME d => d | NONE => "../vectors";
val _ = write_vectors (outputDir ^ "/crep.sexp") crep_vectors;
val _ = write_vectors (outputDir ^ "/pan.sexp") pan_vectors;
val _ = write_vectors (outputDir ^ "/compile.sexp") compile_vectors;
val _ = print ("wrote " ^ Int.toString (length crep_vectors) ^ " crep, " ^
  Int.toString (length pan_vectors) ^ " pan, " ^ Int.toString (length compile_vectors) ^ " compile vectors\n");
