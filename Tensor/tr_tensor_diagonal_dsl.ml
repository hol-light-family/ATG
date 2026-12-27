(* ------------------------------------------------------------------------- *)
(* Bit bookkeeping for witness graphs: derivations of Boolean signals by     *)
(* gates of bounded arity (tr_tensor_diagonal_makes), per-bit costs          *)
(* (tr_tensor_diagonal_bit, tr_tensor_diagonal_digits,                       *)
(* tr_tensor_diagonal_codec_easy), binary presentations of label sets        *)
(* (tr_tensor_diagonal_codec) and recognizable presentations                 *)
(* (tr_tensor_diagonal_codec_fast).                                          *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - The situations form an explicit carrier U in a type A. A set of signals *)
(*   has type (A->bool)->bool and every relation takes the carrier right     *)
(*   after the width: tr_tensor_diagonal_makes w U S k D,                    *)
(*   tr_tensor_diagonal_bit w U S k b, tr_tensor_diagonal_digits w U S k z,  *)
(*   tr_tensor_diagonal_codec_easy c w U S k x. Signals are compared on U    *)
(*   only. A derivation on the situations that satisfy a predicate P has     *)
(*   as carrier the elements of U satisfying P (signals unchanged).          *)
(* - A test of a predicate P is tr_tensor_diagonal_bit w U S k P (a          *)
(*   predicate is a signal): there is no separate constant for tests.        *)
(* - A gate of arity n reads the inputs a i for i < n; the gate function f : *)
(*   (num->bool)->bool is applied to the vector that is F from n on.         *)
(* - A codec is a triple (dom,idx,val): dom the set of the labels, idx the   *)
(*   finite set of bit positions in a bit type B (polymorphic), val the      *)
(*   bits. tr_tensor_diagonal_codec c is validity (idx finite, val injective *)
(*   on dom modulo agreement on idx). Lemmas that decode values or use       *)
(*   injectivity carry typing hypotheses such as x s IN                      *)
(*   tr_tensor_diagonal_codec_dom c for s IN U.                              *)
(* - A word on a finite set I of bit positions is a function B->bool; the    *)
(*   domain of tr_tensor_diagonal_codec_word I is the set of functions       *)
(*   EXTENSIONAL on I (ARB outside I), as for cartesian_product. Raw bit     *)
(*   strings are all functions B->bool, with carrier UNIV.                   *)
(* - tr_tensor_diagonal_codec_prod has bits INL i and INR j;                 *)
(*   tr_tensor_diagonal_codec_pi has bits (i,j) and domain                   *)
(*   cartesian_product; tr_tensor_diagonal_codec_option has the presence bit *)
(*   INL one and bits INR j; tr_tensor_diagonal_codec_sum is defined from    *)
(*   the option and product codecs.                                          *)
(* - The transport of a codec along a bijection is                           *)
(*   tr_tensor_diagonal_codec_restrict; tr_tensor_diagonal_codec_subtype     *)
(*   shrinks the domain (values are not wrapped).                            *)
(* - tr_tensor_diagonal_int_testbit z i is bit i of the integer z (two       *)
(*   complement for negative integers), tr_tensor_diagonal_nat_testbit n i   *)
(*   is bit i of the number n, tr_tensor_diagonal_clog2 m is the least k     *)
(*   with m <= 2 EXP k.                                                      *)
(* - tr_tensor_diagonal_signed n is the set of integers of absolute value at *)
(*   most 2 pow n; tr_tensor_diagonal_codec_tiny uses a chosen bijection     *)
(*   onto an initial segment.                                                *)
(* - tr_tensor_diagonal_sum_elim and tr_tensor_diagonal_option_elim are the  *)
(*   eliminators for sums and options; tr_tensor_diagonal_option_get x is    *)
(*   the a with x = SOME a.                                                  *)
(* Arithmetic priority: prioritize_num (a combinatorial file).               *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 113 of 119 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Small helpers: eliminators for sums and options, bits of numbers.         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_sum_elim = new_recursive_definition sum_RECURSION
 `(!f:A->C g:B->C x. tr_tensor_diagonal_sum_elim f g (INL x) = f x) /\
  (!f:A->C g:B->C y. tr_tensor_diagonal_sum_elim f g (INR y) = g y)`;;

let tr_tensor_diagonal_option_elim = new_recursive_definition option_RECURSION
 `(!d:B f:A->B. tr_tensor_diagonal_option_elim d f NONE = d) /\
  (!d:B f:A->B a. tr_tensor_diagonal_option_elim d f (SOME a) = f a)`;;

let tr_tensor_diagonal_option_get = new_definition
 `tr_tensor_diagonal_option_get (x:A option) = @a. x = SOME a`;;

let tr_tensor_diagonal_nat_testbit = new_definition
 `tr_tensor_diagonal_nat_testbit n i <=> ODD(n DIV 2 EXP i)`;;

let tr_tensor_diagonal_int_testbit = new_definition
 `tr_tensor_diagonal_int_testbit (z:int) i <=> (z div (&2 pow i)) rem &2 = &1`;;

let tr_tensor_diagonal_clog2 = new_definition
 `tr_tensor_diagonal_clog2 m = minimal k. m <= 2 EXP k`;;

(* ------------------------------------------------------------------------- *)
(* Signals, available signals and derivations.                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_available = new_definition
 `tr_tensor_diagonal_available (S:(A->bool)->bool) = S UNION IMAGE (\(b:bool) (x:A). b) (:bool)`;;

let TR_TENSOR_DIAGONAL_MAKES_RULES,TR_TENSOR_DIAGONAL_MAKES_INDUCT,TR_TENSOR_DIAGONAL_MAKES_CASES = new_inductive_definition
 `(!S k D. (!d. d IN D ==> ?e. e IN tr_tensor_diagonal_available S /\ !x. x IN U ==> d x = e x)
           ==> tr_tensor_diagonal_makes w (U:A->bool) S k D) /\
  (!S k D n a f.
      n <= MAX 4 w /\ (!i. i < n ==> a i IN tr_tensor_diagonal_available S) /\
      tr_tensor_diagonal_makes w U ((\x:A. f (\i. if i < n then a i x else F)) INSERT S) k D
      ==> tr_tensor_diagonal_makes w U S (SUC k) D)`;;

let tr_tensor_diagonal_bit = new_definition
 `tr_tensor_diagonal_bit w (U:A->bool) S k (b:A->bool) <=> tr_tensor_diagonal_makes w U S k {b}`;;

let tr_tensor_diagonal_digits = new_definition
 `tr_tensor_diagonal_digits w (U:A->bool) S k (z:A->int) <=>
    !i. tr_tensor_diagonal_bit w U S k (\s. tr_tensor_diagonal_int_testbit (z s) i)`;;

(* ------------------------------------------------------------------------- *)
(* Codecs.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The type of a codec: a domain, a set of codes and their relation.         *)
new_type_abbrev("diagonal_codec",`:(A->bool)#(B->bool)#(A->B->bool)`);;

let tr_tensor_diagonal_codec_dom = new_definition
 `tr_tensor_diagonal_codec_dom (c:diagonal_codec) = FST c`;;

let tr_tensor_diagonal_codec_idx = new_definition
 `tr_tensor_diagonal_codec_idx (c:diagonal_codec) = FST(SND c)`;;

let tr_tensor_diagonal_codec_val = new_definition
 `tr_tensor_diagonal_codec_val (c:diagonal_codec) = SND(SND c)`;;

let tr_tensor_diagonal_codec = new_definition
 `tr_tensor_diagonal_codec (c:diagonal_codec) <=>
    FINITE (tr_tensor_diagonal_codec_idx c) /\
    !x y. x IN tr_tensor_diagonal_codec_dom c /\ y IN tr_tensor_diagonal_codec_dom c /\
          (!i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_codec_val c x i = tr_tensor_diagonal_codec_val c y i)
          ==> x = y`;;

let tr_tensor_diagonal_coords = new_definition
 `tr_tensor_diagonal_coords (Ix:B->bool) = IMAGE (\(i:B) (u:B->bool). u i) Ix`;;

let tr_tensor_diagonal_codec_len = new_definition
 `tr_tensor_diagonal_codec_len (c:diagonal_codec) = CARD (tr_tensor_diagonal_codec_idx c)`;;

let tr_tensor_diagonal_codec_of_fn = new_definition
 `tr_tensor_diagonal_codec_of_fn (c:diagonal_codec) (x:X->A) =
    IMAGE (\i s. tr_tensor_diagonal_codec_val c (x s) i) (tr_tensor_diagonal_codec_idx c)`;;

let tr_tensor_diagonal_codec_src = new_definition
 `tr_tensor_diagonal_codec_src (c:diagonal_codec) =
    tr_tensor_diagonal_codec_of_fn c (\a:A. a)`;;

let tr_tensor_diagonal_codec_easy = new_definition
 `tr_tensor_diagonal_codec_easy (c:diagonal_codec) w (U:X->bool) S k
                (x:X->A) <=>
    !i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_bit w U S k (\s. tr_tensor_diagonal_codec_val c (x s) i)`;;

let tr_tensor_diagonal_codec_range = new_definition
 `tr_tensor_diagonal_codec_range (c:diagonal_codec) =
    {u:B->bool | ?a. a IN tr_tensor_diagonal_codec_dom c /\
                     !i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_codec_val c a i = u i}`;;

let tr_tensor_diagonal_codec_fast = new_definition
 `tr_tensor_diagonal_codec_fast (c:diagonal_codec) w k <=>
    tr_tensor_diagonal_codec_len c <= k /\
    tr_tensor_diagonal_bit w (:B->bool) (tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx c)) k
           (\u. u IN tr_tensor_diagonal_codec_range c)`;;

(* ------------------------------------------------------------------------- *)
(* Basic codecs.                                                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_codec_word = new_definition
 `tr_tensor_diagonal_codec_word (Ix:B->bool) =
    ({u:B->bool | EXTENSIONAL Ix u}, Ix, (\(u:B->bool) (i:B). u i))`;;

let tr_tensor_diagonal_codec_bool = new_definition
 `tr_tensor_diagonal_codec_bool = ((:bool), {one}, (\(b:bool) (i:1). b))`;;

let tr_tensor_diagonal_codec_restrict = new_definition
 `tr_tensor_diagonal_codec_restrict (c:diagonal_codec) (f:C->A) (Y:C->bool) =
    (Y, tr_tensor_diagonal_codec_idx c, (\y. tr_tensor_diagonal_codec_val c (f y)))`;;

let tr_tensor_diagonal_codec_subtype = new_definition
 `tr_tensor_diagonal_codec_subtype (c:diagonal_codec) (p:A->bool) =
    ({x | x IN tr_tensor_diagonal_codec_dom c /\ p x}, tr_tensor_diagonal_codec_idx c, tr_tensor_diagonal_codec_val c)`;;

let tr_tensor_diagonal_codec_prod = new_definition
 `tr_tensor_diagonal_codec_prod (c:diagonal_codec)
                (d:(C->bool)#(D->bool)#(C->D->bool)) =
    (tr_tensor_diagonal_codec_dom c CROSS tr_tensor_diagonal_codec_dom d,
     IMAGE INL (tr_tensor_diagonal_codec_idx c) UNION IMAGE INR (tr_tensor_diagonal_codec_idx d),
     (\p:A#C. tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_codec_val c (FST p)) (tr_tensor_diagonal_codec_val d (SND p))))`;;

let tr_tensor_diagonal_codec_pi = new_definition
 `tr_tensor_diagonal_codec_pi (Ix:K->bool) (d:K->diagonal_codec) =
    (cartesian_product Ix (\i. tr_tensor_diagonal_codec_dom (d i)),
     {(i,j) | i IN Ix /\ j IN tr_tensor_diagonal_codec_idx (d i)},
     (\(x:K->A) (ij:K#B). tr_tensor_diagonal_codec_val (d (FST ij)) (x (FST ij)) (SND ij)))`;;

let tr_tensor_diagonal_codec_option = new_definition
 `tr_tensor_diagonal_codec_option (c:diagonal_codec) =
    (NONE INSERT IMAGE SOME (tr_tensor_diagonal_codec_dom c),
     INL one INSERT IMAGE INR (tr_tensor_diagonal_codec_idx c),
     (\x:A option. tr_tensor_diagonal_sum_elim (\u:1. ~(x = NONE))
                     (tr_tensor_diagonal_option_elim (\j:B. F) (tr_tensor_diagonal_codec_val c) x)))`;;

let tr_tensor_diagonal_codec_sum = new_definition
 `tr_tensor_diagonal_codec_sum (c:diagonal_codec)
               (d:(C->bool)#(D->bool)#(C->D->bool)) =
    tr_tensor_diagonal_codec_restrict (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_option c) (tr_tensor_diagonal_codec_option d))
      (tr_tensor_diagonal_sum_elim (\x:A. (SOME x, (NONE:C option)))
                   (\y:C. ((NONE:A option), SOME y)))
      (IMAGE INL (tr_tensor_diagonal_codec_dom c) UNION IMAGE INR (tr_tensor_diagonal_codec_dom d))`;;

let tr_tensor_diagonal_codec_fin = new_definition
 `tr_tensor_diagonal_codec_fin m =
    ({x:num | x < m}, {i:num | i < tr_tensor_diagonal_clog2 m}, (\x i. tr_tensor_diagonal_nat_testbit x i))`;;

let tr_tensor_diagonal_codec_tiny = new_definition
 `tr_tensor_diagonal_codec_tiny (X:A->bool) =
    tr_tensor_diagonal_codec_restrict (tr_tensor_diagonal_codec_fin (CARD X))
      (@e:A->num. BIJ e X {i | i < CARD X}) X`;;

let tr_tensor_diagonal_signed = new_definition
 `tr_tensor_diagonal_signed n = {z:int | abs z <= &2 pow n}`;;

let tr_tensor_diagonal_codec_signed = new_definition
 `tr_tensor_diagonal_codec_signed n =
    (tr_tensor_diagonal_signed n, {i:num | i < n + 2}, (\z i. tr_tensor_diagonal_int_testbit z i))`;;

(* ------------------------------------------------------------------------- *)
(* Components and validity of the basic codecs.                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_0 = prove
 (`!n. tr_tensor_diagonal_nat_testbit n 0 <=> ODD n`,
  REWRITE_TAC[tr_tensor_diagonal_nat_testbit; EXP; DIV_1]);;

let TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_SUC = prove
 (`!n i. tr_tensor_diagonal_nat_testbit n (SUC i) <=>
         tr_tensor_diagonal_nat_testbit (n DIV 2) i`,
  REWRITE_TAC[tr_tensor_diagonal_nat_testbit; EXP; DIV_DIV]);;

let TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_LT = prove
 (`!n i. n < 2 EXP i ==> ~tr_tensor_diagonal_nat_testbit n i`,
  SIMP_TAC[tr_tensor_diagonal_nat_testbit; DIV_LT; ARITH]);;

let TR_TENSOR_DIAGONAL_DSL_NAT_BITS_EQ = prove
 (`!x y. (!i. tr_tensor_diagonal_nat_testbit x i <=>
              tr_tensor_diagonal_nat_testbit y i) ==> x = y`,
  SUBGOAL_THEN
   `!n x y. x + y = n /\ (!i. tr_tensor_diagonal_nat_testbit x i <=>
                              tr_tensor_diagonal_nat_testbit y i) ==> x = y`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x + y = 0` THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `2`] DIVISION) THEN
  MP_TAC(SPECL [`y:num`; `2`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x DIV 2 = y DIV 2` ASSUME_TAC THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `x DIV 2 + y DIV 2`) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_SUC];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_0]);;

let TR_TENSOR_DIAGONAL_DSL_CLOG2 = prove
 (`!m. m <= 2 EXP tr_tensor_diagonal_clog2 m /\
       (!k. m <= 2 EXP k ==> tr_tensor_diagonal_clog2 m <= k)`,
  ASM_SMT_TAC[tr_tensor_diagonal_clog2; MINIMAL; LT_POW2_REFL]);;

let TR_TENSOR_DIAGONAL_DSL_INT_TESTBIT_NUM = prove
 (`!n i. tr_tensor_diagonal_int_testbit (&n) i <=>
         tr_tensor_diagonal_nat_testbit n i`,
  REWRITE_TAC[tr_tensor_diagonal_int_testbit; tr_tensor_diagonal_nat_testbit;
              INT_OF_NUM_POW; INT_OF_NUM_DIV; INT_OF_NUM_REM; INT_OF_NUM_EQ;
              ODD_MOD]);;

let TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_SUC = prove
 (`!x N. x rem (&2 pow (SUC N)) =
         x rem (&2 pow N) +
         (if tr_tensor_diagonal_int_testbit x N then &2 pow N else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_int_testbit; INT_POW] THEN
  MP_TAC(SPEC `N:num` INT_LT_POW2) THEN
  MP_TAC(SPECL [`x:int`; `(&2 pow N):int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW; INT_ABS_NUM] THEN
  MP_TAC(SPECL [`x div &2 pow N`; `&2:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM] THEN
  ABBREV_TAC `q = x div &2 pow N` THEN ABBREV_TAC `r = x rem &2 pow N` THEN
  ABBREV_TAC `q2 = q div &2` THEN ABBREV_TAC `b = q rem &2` THEN
  ABBREV_TAC `(P:int) = &2 pow N` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b:int = &0 \/ b = &1` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[INT_ARITH `~(&0:int = &1)`] THEN
  MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `q2:int` THEN
  (CONJ_TAC THENL
    [ASM_SMT_TAC[];
     ASM_INT_ARITH_TAC]));;

let TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_EQ = prove
 (`!x y N. (!i. i < N ==> (tr_tensor_diagonal_int_testbit x i <=>
                           tr_tensor_diagonal_int_testbit y i))
           ==> x rem (&2 pow N) = y rem (&2 pow N)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[INT_POW; INT_REM_1];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_SUC]]);;

let TR_TENSOR_DIAGONAL_DSL_INT_EQ_OF_REM = prove
 (`!x y M:int. x rem M = y rem M /\ abs(x - y) < M ==> x = y`,
  MESON_TAC[INT_CONG_IMP_EQ; INT_REM_EQ]);;

let TR_TENSOR_DIAGONAL_FIN_BIT_HI = prove
 (`!m i x. x < m /\ tr_tensor_diagonal_clog2 m <= i
           ==> ~tr_tensor_diagonal_nat_testbit x i`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_LT; LE_TRANS;
    TR_TENSOR_DIAGONAL_DSL_CLOG2; LE_EXP]);;

let TR_TENSOR_DIAGONAL_TEST_BIT_HI = prove
 (`!x n i. abs x <= &2 pow n /\ n < i
           ==> (tr_tensor_diagonal_int_testbit x i <=> x < &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_int_testbit] THEN
  SUBGOAL_THEN `&2 pow n < (&2 pow i):int` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_POW_MONO_LT THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `n < i:num` THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_CASES_TAC `(x:int) < &0` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `x div &2 pow i = -- &1` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_DIV_UNIQ THEN
      EXISTS_TAC `(x:int) + &2 pow i` THEN REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
      ASM_INT_ARITH_TAC;
      ASM_SMT_TAC[]];
    SUBGOAL_THEN `x div &2 pow i = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_DIV_UNIQ THEN
      EXISTS_TAC `x:int` THEN REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
      ASM_INT_ARITH_TAC;
      REWRITE_TAC[INT_REM_ZERO] THEN INT_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_CODEC_COMPONENTS = prove
 (`!(X:A->bool) (J:B->bool) v.
     tr_tensor_diagonal_codec_dom (X,J,v) = X /\ tr_tensor_diagonal_codec_idx (X,J,v) = J /\
     tr_tensor_diagonal_codec_val (X,J,v) = v`,
  REWRITE_TAC[tr_tensor_diagonal_codec_dom; tr_tensor_diagonal_codec_idx; tr_tensor_diagonal_codec_val]);;

let TR_TENSOR_DIAGONAL_CODEC_WORD = prove
 (`!Ix:B->bool. FINITE Ix ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_word Ix)`,
  REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_word;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM; EXTENSIONAL; FUN_EQ_THM] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_BOOL = prove
 (`tr_tensor_diagonal_codec tr_tensor_diagonal_codec_bool`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_bool;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FINITE_SING]);;

let TR_TENSOR_DIAGONAL_CODEC_RESTRICT = prove
 (`!(c:diagonal_codec) (f:C->A) Y.
     tr_tensor_diagonal_codec c /\ (!y. y IN Y ==> f y IN tr_tensor_diagonal_codec_dom c) /\
     (!x y. x IN Y /\ y IN Y /\ f x = f y ==> x = y)
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_restrict c f Y)`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_restrict;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_CODEC_SUBTYPE = prove
 (`!(c:diagonal_codec) p.
     tr_tensor_diagonal_codec c
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_subtype c p)`,
  REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_subtype;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_PROD = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod c d)`,
  REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_prod;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FORALL_IN_UNION; FORALL_IN_IMAGE;
              tr_tensor_diagonal_sum_elim; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_PI = prove
 (`!(Ix:K->bool) (d:K->diagonal_codec).
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_codec (d i))
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_pi Ix d)`,
  REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_pi;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd")) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let TR_TENSOR_DIAGONAL_CODEC_OPTION = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_option c)`,
  REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_option;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim;
              IN_INSERT; IN_IMAGE] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_option_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_SUM = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_sum c d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_sum] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_RESTRICT THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_OPTION; FORALL_IN_UNION;
    FORALL_IN_IMAGE; IN_UNION; IN_IMAGE; tr_tensor_diagonal_codec_prod;
    tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
    tr_tensor_diagonal_sum_elim; IN_CROSS; IN_INSERT; option_INJ] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_FIN = prove
 (`!m. tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_fin m)`,
  REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_fin;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FINITE_NUMSEG_LT;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_NAT_BITS_EQ; TR_TENSOR_DIAGONAL_FIN_BIT_HI]);;

let TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG = prove
 (`!X:A->bool. FINITE X ==> BIJ (@e:A->num. BIJ e X {i | i < CARD X})
                               X {i | i < CARD X}`,
  REPEAT STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`X:A->bool`; `{i:num | i < CARD(X:A->bool)}`]
         CARD_EQ_BIJECTION) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let TR_TENSOR_DIAGONAL_CODEC_TINY = prove
 (`!X:A->bool. FINITE X ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_tiny X)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_tiny] THEN
  ABBREV_TAC `e = @e:A->num. BIJ e X {i | i < CARD X}` THEN
  REWRITE_TAC[BIJ; INJ] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_RESTRICT THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_FIN] THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  ASM_SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_SIGNED = prove
 (`!n. tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_signed n)`,
  REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_signed;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FINITE_NUMSEG_LT;
              IN_ELIM_THM; tr_tensor_diagonal_signed] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_INT_EQ_OF_REM THEN
  EXISTS_TAC `(&2:int) pow (n + 2)` THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_EQ;
    INT_LT_POW2; INT_POW_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Bits of bounded numbers.                                                  *)
(* ------------------------------------------------------------------------- *)





let TR_TENSOR_DIAGONAL_CODEC_FINITE_DOM = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c ==> FINITE (tr_tensor_diagonal_codec_dom c)`,
  REWRITE_TAC[tr_tensor_diagonal_codec] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\a. {i | i IN tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\
              tr_tensor_diagonal_codec_val c a i}`;
    `tr_tensor_diagonal_codec_dom (c:diagonal_codec)`] FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:B`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{t | t SUBSET tr_tensor_diagonal_codec_idx (c:diagonal_codec)}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity and composition of derivations.                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES = prove
 (`!(S:(A->bool)->bool) e.
     e IN tr_tensor_diagonal_available S <=> e IN S \/ ?b. e = (\x. b)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_available; IN_UNION; IN_IMAGE; IN_UNIV]);;

let TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST = prove
 (`!(S:(A->bool)->bool) b. (\x:A. b) IN tr_tensor_diagonal_available S`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC = prove
 (`!(S:(A->bool)->bool) s. s IN S ==> s IN tr_tensor_diagonal_available S`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES]);;

let TR_TENSOR_DIAGONAL_DSL_AVAILABLE_MOD = prove
 (`!(U:A->bool) S S'.
     (!s. s IN S ==> ?t. t IN tr_tensor_diagonal_available S' /\
                         !x. x IN U ==> s x = t x)
     ==> !e. e IN tr_tensor_diagonal_available S
             ==> ?t. t IN tr_tensor_diagonal_available S' /\
                     !x. x IN U ==> e x = t x`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES]);;

let TR_TENSOR_DIAGONAL_AVAILABLE_SUP = prove
 (`!S D:(A->bool)->bool.
     S SUBSET tr_tensor_diagonal_available D
     ==> tr_tensor_diagonal_available S SUBSET tr_tensor_diagonal_available D`,
  REWRITE_TAC[SUBSET; TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_AVAILABLE_INSERT = prove
 (`!S (b:A->bool).
     tr_tensor_diagonal_available (b INSERT S) =
     b INSERT tr_tensor_diagonal_available S`,
  REWRITE_TAC[tr_tensor_diagonal_available] THEN SET_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_MAKES_WEAKEN_MOD = prove
 (`!w (U:A->bool) S k D.
     tr_tensor_diagonal_makes w U S k D
     ==> !w' S' k' D'.
           w <= w' /\
           (!s. s IN S ==> ?t. t IN tr_tensor_diagonal_available S' /\
                               !x. x IN U ==> s x = t x) /\
           k <= k' /\
           (!d. d IN D' ==> ?e. (e IN D \/ e IN tr_tensor_diagonal_available S') /\
                                !x. x IN U ==> d x = e x)
           ==> tr_tensor_diagonal_makes w' U S' k' D'`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_INDUCT THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "stop") THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dd")))) THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
    X_GEN_TAC `d:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "dd" (MP_TAC o SPEC `d:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool`
      (CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC)) THENL
     [REMOVE_THEN "stop" (MP_TAC o SPEC `e:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e':A->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DSL_AVAILABLE_MOD) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ss")
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dd")))) THEN
    SUBGOAL_THEN
     `?a':num->A->bool. !i. i < n ==> a' i IN tr_tensor_diagonal_available S' /\
                                      !x. x IN U ==> a i x = a' i x`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `i < n` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DSL_AVAILABLE_MOD) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?k''. k' = SUC k''` (X_CHOOSE_THEN `k'':num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `k' - 1` THEN UNDISCH_TAC `SUC k <= k'` THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `a':num->A->bool`; `f:(num->bool)->bool`] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `n <= MAX 4 w` THEN UNDISCH_TAC `w <= w':num` THEN ARITH_TAC;
      ASM_SIMP_TAC[];
      REMOVE_THEN "ih" MATCH_MP_TAC THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_AVAILABLE_INSERT; IN_INSERT] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        X_GEN_TAC `s:A->bool` THEN STRIP_TAC THENL
         [EXISTS_TAC `\x:A. f (\i. if i < n then a' i x else F):bool` THEN
          ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
          AP_TERM_TAC THEN ASM_SMT_TAC[];
          ASM_SMT_TAC[]];
        UNDISCH_TAC `SUC k <= SUC k''` THEN ARITH_TAC;
        ASM_SMT_TAC[]]]]);;

let TR_TENSOR_DIAGONAL_DSL_SUBSET_AVAILABLE = prove
 (`!S:(A->bool)->bool. S SUBSET tr_tensor_diagonal_available S`,
  REWRITE_TAC[tr_tensor_diagonal_available] THEN SET_TAC[]);;

let TR_TENSOR_DIAGONAL_MAKES_WEAKEN = prove
 (`!w w' (U:A->bool) S S' k k' D D'.
     tr_tensor_diagonal_makes w U S k D /\ w <= w' /\
     S SUBSET tr_tensor_diagonal_available S' /\ k <= k' /\
     D' SUBSET D UNION tr_tensor_diagonal_available S'
     ==> tr_tensor_diagonal_makes w' U S' k' D'`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_MAKES_WEAKEN_MOD]);;

let TR_TENSOR_DIAGONAL_MAKES_MONO = prove
 (`!w (U:A->bool) S k k' D.
     tr_tensor_diagonal_makes w U S k D /\ k <= k'
     ==> tr_tensor_diagonal_makes w U S k' D`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_WEAKEN; TR_TENSOR_DIAGONAL_DSL_SUBSET_AVAILABLE]);;

let TR_TENSOR_DIAGONAL_MAKES_WIDEN = prove
 (`!w w' (U:A->bool) S k D.
     tr_tensor_diagonal_makes w U S k D /\ w <= w'
     ==> tr_tensor_diagonal_makes w' U S k D`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_WEAKEN; TR_TENSOR_DIAGONAL_DSL_SUBSET_AVAILABLE]);;

let TR_TENSOR_DIAGONAL_MAKES_MORE = prove
 (`!w (U:A->bool) S S' k D.
     tr_tensor_diagonal_makes w U S k D /\ S SUBSET S'
     ==> tr_tensor_diagonal_makes w U S' k D`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_WEAKEN; TR_TENSOR_DIAGONAL_DSL_SUBSET_AVAILABLE]);;

let TR_TENSOR_DIAGONAL_MAKES_SUB = prove
 (`!w (U:A->bool) S k D E.
     tr_tensor_diagonal_makes w U S k D /\ E SUBSET D
     ==> tr_tensor_diagonal_makes w U S k E`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_WEAKEN; TR_TENSOR_DIAGONAL_DSL_SUBSET_AVAILABLE]);;

let TR_TENSOR_DIAGONAL_MAKES_KEEP = prove
 (`!w (U:A->bool) S k D.
     tr_tensor_diagonal_makes w U S k D
     ==> tr_tensor_diagonal_makes w U S k (S UNION D)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_WEAKEN; TR_TENSOR_DIAGONAL_DSL_SUBSET_AVAILABLE]);;

let TR_TENSOR_DIAGONAL_MAKES_REFL = prove
 (`!w (U:A->bool) S k. tr_tensor_diagonal_makes w U S k S`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_RULES; TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC]);;

let TR_TENSOR_DIAGONAL_DSL_MAKES_TRANS = prove
 (`!w (U:A->bool) S k D.
     tr_tensor_diagonal_makes w U S k D
     ==> !k' E. tr_tensor_diagonal_makes w U D k' E
                ==> tr_tensor_diagonal_makes w U S (k + k') E`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_INDUCT THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_MAKES_WEAKEN_MOD) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
    MATCH_MP_TAC(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `a:num->A->bool`; `f:(num->bool)->bool`] THEN
    ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_MAKES_TRANS = prove
 (`!w (U:A->bool) S k k' D E.
     tr_tensor_diagonal_makes w U S k D /\ tr_tensor_diagonal_makes w U D k' E
     ==> tr_tensor_diagonal_makes w U S (k + k') E`,
  MESON_TAC[TR_TENSOR_DIAGONAL_DSL_MAKES_TRANS]);;

let TR_TENSOR_DIAGONAL_MAKES_UNION = prove
 (`!w (U:A->bool) S k k' D E.
     tr_tensor_diagonal_makes w U S k D /\ tr_tensor_diagonal_makes w U S k' E
     ==> tr_tensor_diagonal_makes w U S (k + k') (D UNION E)`,
  REPEAT STRIP_TAC THEN TRANS_TAC TR_TENSOR_DIAGONAL_MAKES_TRANS `(S:(A->bool)->bool) UNION D` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAKES_KEEP] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_SUB THEN
  EXISTS_TAC `((S:(A->bool)->bool) UNION D) UNION E` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_KEEP; TR_TENSOR_DIAGONAL_MAKES_MORE]);;

let TR_TENSOR_DIAGONAL_MAKES_BIT = prove
 (`!w (U:A->bool) S k D b.
     tr_tensor_diagonal_makes w U S k D /\ b IN D
     ==> tr_tensor_diagonal_bit w U S k b`,
  ASM_SMT_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_MAKES_SUB]);;

(* Carriers can shrink, and only values on the carrier matter.               *)

let TR_TENSOR_DIAGONAL_DSL_MAKES_CARRIER = prove
 (`!w (U:A->bool) S k D.
     tr_tensor_diagonal_makes w U S k D
     ==> !V. V SUBSET U ==> tr_tensor_diagonal_makes w V S k D`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_INDUCT THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_RULES];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN X_GEN_TAC `V:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `a:num->A->bool`; `f:(num->bool)->bool`] THEN
    ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_MAKES_CARRIER = prove
 (`!w (U:A->bool) V S k D.
     tr_tensor_diagonal_makes w U S k D /\ V SUBSET U
     ==> tr_tensor_diagonal_makes w V S k D`,
  MESON_TAC[TR_TENSOR_DIAGONAL_DSL_MAKES_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Per-bit forms: tr_tensor_diagonal_bit, tr_tensor_diagonal_digits,         *)
(* tr_tensor_diagonal_codec_easy.                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_BIT_MONO = prove
 (`!w (U:A->bool) S k k' b.
     tr_tensor_diagonal_bit w U S k b /\ k <= k'
     ==> tr_tensor_diagonal_bit w U S k' b`,
  REWRITE_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_MAKES_MONO]);;

let TR_TENSOR_DIAGONAL_BIT_WIDEN = prove
 (`!w w' (U:A->bool) S k b.
     tr_tensor_diagonal_bit w U S k b /\ w <= w'
     ==> tr_tensor_diagonal_bit w' U S k b`,
  REWRITE_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_MAKES_WIDEN]);;

let TR_TENSOR_DIAGONAL_BIT_MORE = prove
 (`!w (U:A->bool) S D k b.
     tr_tensor_diagonal_bit w U S k b /\ S SUBSET D
     ==> tr_tensor_diagonal_bit w U D k b`,
  REWRITE_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_MAKES_MORE]);;

let TR_TENSOR_DIAGONAL_BIT_CONST = prove
 (`!w (U:A->bool) S k a. tr_tensor_diagonal_bit w U S k (\x:A. a)`,
  ASM_SMT_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_MAKES_RULES;
    TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST]);;

let TR_TENSOR_DIAGONAL_BIT_CONGR = prove
 (`!w (U:A->bool) S k b b'.
     tr_tensor_diagonal_bit w U S k b /\ (!s. s IN U ==> b s = b' s)
     ==> tr_tensor_diagonal_bit w U S k b'`,
  ASM_SMT_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_DSL_MAKES_WEAKEN_MOD; LE_REFL; IN_SING;
    TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC]);;

let TR_TENSOR_DIAGONAL_BIT_CARRIER = prove
 (`!w (U:A->bool) V S k b.
     tr_tensor_diagonal_bit w U S k b /\ V SUBSET U
     ==> tr_tensor_diagonal_bit w V S k b`,
  REWRITE_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_MAKES_CARRIER]);;

let TR_TENSOR_DIAGONAL_BIT_AFTER = prove
 (`!w (U:A->bool) S D j k b.
     tr_tensor_diagonal_bit w U D k b /\ tr_tensor_diagonal_makes w U S j D
     ==> tr_tensor_diagonal_bit w U S (j + k) b`,
  REWRITE_TAC[tr_tensor_diagonal_bit] THEN
  MESON_TAC[TR_TENSOR_DIAGONAL_MAKES_TRANS]);;

let TR_TENSOR_DIAGONAL_BIT_INPUT = prove
 (`!w (U:A->bool) S k b. b IN S ==> tr_tensor_diagonal_bit w U S k b`,
  MESON_TAC[TR_TENSOR_DIAGONAL_MAKES_BIT; TR_TENSOR_DIAGONAL_MAKES_REFL]);;

let TR_TENSOR_DIAGONAL_BIT_COORD = prove
 (`!w (U:(B->bool)->bool) Ix k i.
     i IN Ix ==> tr_tensor_diagonal_bit w U (tr_tensor_diagonal_coords Ix) k
                   (\u:B->bool. u i)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BIT_INPUT; tr_tensor_diagonal_coords; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_BIT_SRC = prove
 (`!w (U:A->bool) (c:diagonal_codec) k i.
     i IN tr_tensor_diagonal_codec_idx c
     ==> tr_tensor_diagonal_bit w U (tr_tensor_diagonal_codec_src c) k
           (\a. tr_tensor_diagonal_codec_val c a i)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BIT_INPUT; tr_tensor_diagonal_codec_src;
    tr_tensor_diagonal_codec_of_fn; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_DIGITS_MONO = prove
 (`!w (U:A->bool) S k k' z.
     tr_tensor_diagonal_digits w U S k z /\ k <= k'
     ==> tr_tensor_diagonal_digits w U S k' z`,
  REWRITE_TAC[tr_tensor_diagonal_digits] THEN MESON_TAC[TR_TENSOR_DIAGONAL_BIT_MONO]);;

let TR_TENSOR_DIAGONAL_DIGITS_WIDEN = prove
 (`!w w' (U:A->bool) S k z.
     tr_tensor_diagonal_digits w U S k z /\ w <= w'
     ==> tr_tensor_diagonal_digits w' U S k z`,
  REWRITE_TAC[tr_tensor_diagonal_digits] THEN MESON_TAC[TR_TENSOR_DIAGONAL_BIT_WIDEN]);;

let TR_TENSOR_DIAGONAL_DIGITS_CONST = prove
 (`!w (U:A->bool) S k a. tr_tensor_diagonal_digits w U S k (\x:A. a)`,
  REWRITE_TAC[tr_tensor_diagonal_digits; TR_TENSOR_DIAGONAL_BIT_CONST]);;

let TR_TENSOR_DIAGONAL_DIGITS_CONGR = prove
 (`!w (U:A->bool) S k z z'.
     tr_tensor_diagonal_digits w U S k z /\ (!s. s IN U ==> z s = z' s)
     ==> tr_tensor_diagonal_digits w U S k z'`,
  ASM_SMT_TAC[tr_tensor_diagonal_digits; TR_TENSOR_DIAGONAL_BIT_CONGR]);;

let TR_TENSOR_DIAGONAL_DIGITS_AFTER = prove
 (`!w (U:A->bool) S D j k z.
     tr_tensor_diagonal_digits w U D k z /\ tr_tensor_diagonal_makes w U S j D
     ==> tr_tensor_diagonal_digits w U S (j + k) z`,
  REWRITE_TAC[tr_tensor_diagonal_digits] THEN MESON_TAC[TR_TENSOR_DIAGONAL_BIT_AFTER]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_MONO = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k k' x.
     tr_tensor_diagonal_codec_easy c w U S k x /\ k <= k'
     ==> tr_tensor_diagonal_codec_easy c w U S k' x`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy] THEN MESON_TAC[TR_TENSOR_DIAGONAL_BIT_MONO]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_WIDEN = prove
 (`!(c:diagonal_codec) w w' (U:X->bool) S k x.
     tr_tensor_diagonal_codec_easy c w U S k x /\ w <= w'
     ==> tr_tensor_diagonal_codec_easy c w' U S k x`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy] THEN MESON_TAC[TR_TENSOR_DIAGONAL_BIT_WIDEN]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_CONST = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k a.
     tr_tensor_diagonal_codec_easy c w U S k (\s:X. a)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_BIT_CONST]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x y.
     tr_tensor_diagonal_codec_easy c w U S k x /\ (!s. s IN U ==> x s = y s)
     ==> tr_tensor_diagonal_codec_easy c w U S k y`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_BIT_CONGR]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_AFTER = prove
 (`!(c:diagonal_codec) w (U:X->bool) S D j k x.
     tr_tensor_diagonal_codec_easy c w U D k x /\ tr_tensor_diagonal_makes w U S j D
     ==> tr_tensor_diagonal_codec_easy c w U S (j + k) x`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_BIT_AFTER]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_ID = prove
 (`!(c:diagonal_codec) w k.
     tr_tensor_diagonal_codec_easy c w (tr_tensor_diagonal_codec_dom c)
       (tr_tensor_diagonal_codec_src c) k (\a. a)`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_BIT_SRC]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_MONO = prove
 (`!(c:diagonal_codec) w k k'.
     tr_tensor_diagonal_codec_fast c w k /\ k <= k'
     ==> tr_tensor_diagonal_codec_fast c w k'`,
  REWRITE_TAC[tr_tensor_diagonal_codec_fast] THEN
  MESON_TAC[LE_TRANS; TR_TENSOR_DIAGONAL_BIT_MONO]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_WIDEN = prove
 (`!(c:diagonal_codec) w w' k.
     tr_tensor_diagonal_codec_fast c w k /\ w <= w'
     ==> tr_tensor_diagonal_codec_fast c w' k`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_BIT_WIDEN]);;

(* Renaming the bit positions of a codec (for example into num: the codecs   *)
(* of tr_tensor_diagonal_soup_fast, Tensor/tr_tensor_diagonal_soup_fast.ml,  *)
(* have num bits).                                                           *)

let tr_tensor_diagonal_codec_rebit = new_definition
 `tr_tensor_diagonal_codec_rebit (c:diagonal_codec) (e:B->C) =
    (tr_tensor_diagonal_codec_dom c, IMAGE e (tr_tensor_diagonal_codec_idx c),
     (\a j. tr_tensor_diagonal_codec_val c a (@i. i IN tr_tensor_diagonal_codec_idx c /\ e i = j)))`;;

let TR_TENSOR_DIAGONAL_DSL_MAKES_PULL = prove
 (`!w (U:SA->bool) S k D.
     tr_tensor_diagonal_makes w U S k D
     ==> !(V:SB->bool) (f:SB->SA). (!t. t IN V ==> f t IN U)
         ==> tr_tensor_diagonal_makes w V (IMAGE (\b. b o f) S) k
               (IMAGE (\b. b o f) D)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_INDUCT THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "stop") THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `d:SA->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "stop" (MP_TAC o SPEC `d:SA->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:SA->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(e:SA->bool) o (f:SB->SA)` THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES;
      IN_IMAGE; o_THM];
    MAP_EVERY X_GEN_TAC [`S:(SA->bool)->bool`; `k:num`; `D:(SA->bool)->bool`;
                         `n:num`; `a:num->SA->bool`; `g:(num->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `\i. (a:num->SA->bool) i o (f:SB->SA)`;
                          `g:(num->bool)->bool`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES; IN_IMAGE; o_DEF];
      REMOVE_THEN "ih" (MP_TAC o SPECL [`V:SB->bool`; `f:SB->SA`]) THEN
      ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM]]]);;

let TR_TENSOR_DIAGONAL_DSL_REBIT_SEL = prove
 (`!(c:diagonal_codec) (e:B->C).
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\
            j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)
     ==> !i. i IN tr_tensor_diagonal_codec_idx c
             ==> (@i'. i' IN tr_tensor_diagonal_codec_idx c /\ e i' = e i) = i`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_REBIT_RANGE = prove
 (`!(c:diagonal_codec) (e:B->C) u.
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\
            j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)
     ==> (u IN tr_tensor_diagonal_codec_range (tr_tensor_diagonal_codec_rebit c e) <=>
          (u o e) IN tr_tensor_diagonal_codec_range c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_REBIT_SEL) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_range; tr_tensor_diagonal_codec_rebit;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM; FORALL_IN_IMAGE;
              o_THM] THEN
  ASM_SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_COORDS_PULL = prove
 (`!(Ix:B->bool) (e:B->C).
     IMAGE (\b. b o (\u:C->bool. u o e)) (tr_tensor_diagonal_coords Ix) =
     tr_tensor_diagonal_coords (IMAGE e Ix)`,
  REWRITE_TAC[tr_tensor_diagonal_coords; GSYM IMAGE_o] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM]);;

let TR_TENSOR_DIAGONAL_DSL_COORDS_PULL_BACK = prove
 (`!(c:diagonal_codec) (e:B->C).
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\
            j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)
     ==> IMAGE (\b. b o (\u:B->bool j. u (@i. i IN tr_tensor_diagonal_codec_idx c /\
                                                e i = j)))
               (tr_tensor_diagonal_coords (IMAGE e (tr_tensor_diagonal_codec_idx c))) =
         tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_REBIT_SEL) THEN
  REWRITE_TAC[tr_tensor_diagonal_coords; GSYM IMAGE_o] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM]);;

let TR_TENSOR_DIAGONAL_DSL_RANGE_LOCAL = prove
 (`!(c:diagonal_codec) u v.
     (!i. i IN tr_tensor_diagonal_codec_idx c ==> u i = v i)
     ==> (u IN tr_tensor_diagonal_codec_range c <=>
          v IN tr_tensor_diagonal_codec_range c)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_range; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_DSL_REBIT_IDX = prove
 (`!(c:diagonal_codec) (e:B->C).
     tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_rebit c e) =
     IMAGE e (tr_tensor_diagonal_codec_idx c)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_rebit; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_CODEC_REBIT = prove
 (`!(c:diagonal_codec) (e:B->C).
     tr_tensor_diagonal_codec c /\
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\
            j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_rebit c e) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_rebit c e) =
         tr_tensor_diagonal_codec_dom c /\
         tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_rebit c e) =
         tr_tensor_diagonal_codec_len c /\
         (!w (U:X->bool) S k x.
            tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_rebit c e) w U S k x <=>
            tr_tensor_diagonal_codec_easy c w U S k x) /\
         tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_rebit c e) =
         tr_tensor_diagonal_codec_src c /\
         (!w k. tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_rebit c e) w k <=>
                tr_tensor_diagonal_codec_fast c w k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_REBIT_SEL) THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_rebit c (e:B->C)) =
    tr_tensor_diagonal_codec_len (c:diagonal_codec)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_rebit;
     TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; CARD_IMAGE_INJ; tr_tensor_diagonal_codec];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_codec (c:diagonal_codec)` THEN
    REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_rebit;
                TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[FINITE_IMAGE];
    REWRITE_TAC[tr_tensor_diagonal_codec_rebit; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS];
    REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_rebit;
                TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn;
                tr_tensor_diagonal_codec_rebit; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
                GSYM IMAGE_o] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; o_THM] THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_codec_fast] THEN AP_TERM_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_DSL_REBIT_IDX] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o ISPECL
        [`(:B->bool)`;
         `\u:B->bool j. u (@i. i IN tr_tensor_diagonal_codec_idx
                                  (c:diagonal_codec) /\
                               (e:B->C) i = j)`] o
        MATCH_MP TR_TENSOR_DIAGONAL_DSL_MAKES_PULL) THEN
      REWRITE_TAC[IN_UNIV; IMAGE_CLAUSES] THEN
      FIRST_ASSUM(fun th -> try REWRITE_TAC
        [MATCH_MP TR_TENSOR_DIAGONAL_DSL_COORDS_PULL_BACK th]
        with Failure _ -> NO_TAC) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_REBIT_RANGE;
        TR_TENSOR_DIAGONAL_DSL_RANGE_LOCAL; o_THM];
      FIRST_ASSUM(MP_TAC o ISPECL [`(:C->bool)`; `\u:C->bool. u o (e:B->C)`] o
        MATCH_MP TR_TENSOR_DIAGONAL_DSL_MAKES_PULL) THEN
      REWRITE_TAC[IN_UNIV; IMAGE_CLAUSES; TR_TENSOR_DIAGONAL_DSL_COORDS_PULL] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[o_THM;
        TR_TENSOR_DIAGONAL_DSL_REBIT_RANGE]]]);;
