(* ------------------------------------------------------------------------- *)
(* Derived rules for integer and natural valued signals: shared derivations  *)
(* of low bit segments (tr_tensor_diagonal_low), ripple carry addition,      *)
(* subtraction and multiplication, sums and products, comparisons, and the   *)
(* unsigned, signed and tiny codecs (tr_tensor_diagonal_codec_fin,           *)
(* tr_tensor_diagonal_codec_signed, tr_tensor_diagonal_codec_tiny) with      *)
(* their recognizers; packing a codec into a number                          *)
(* (tr_tensor_diagonal_codec_enc_nat) for ordering.                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml):               *)
(* - Size bounds on integer signals are bounds on the integer abs;           *)
(*   tr_tensor_diagonal_n_digits of x : A->num is tr_tensor_diagonal_digits  *)
(*   of the integer cast.                                                    *)
(* - Signed values are integers in tr_tensor_diagonal_signed n; unsigned     *)
(*   values are numbers below m (hypotheses on the carrier where needed).    *)
(* - tr_tensor_diagonal_codec_pos is a chosen bijection from the bits onto   *)
(*   an initial segment; tr_tensor_diagonal_codec_enc_nat c a is a number    *)
(*   below 2 EXP tr_tensor_diagonal_codec_len c.                             *)
(*   tr_tensor_diagonal_codec_embed_fin c m is equal to                      *)
(*   tr_tensor_diagonal_codec_enc_nat c                                      *)
(*   (TR_TENSOR_DIAGONAL_CODEC_EMBED_FIN). The order of the labels of a      *)
(*   codec is the order of their tr_tensor_diagonal_codec_enc_nat values     *)
(*   (TR_TENSOR_DIAGONAL_CODEC_EASY_ORDER_LT, _ORDER_LE).                    *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 85 of the 107 theorems of this file are kept. *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl_logic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Shared derivations of low bit segments.                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_low_bits = new_definition
 `tr_tensor_diagonal_low_bits n (x:A->int) =
    IMAGE (\i s. tr_tensor_diagonal_int_testbit (x s) i) {i | i < n}`;;

let tr_tensor_diagonal_low = new_definition
 `tr_tensor_diagonal_low w (U:A->bool) S k n (x:A->int) <=> tr_tensor_diagonal_makes w U S k (tr_tensor_diagonal_low_bits n x)`;;

let TR_TENSOR_DIAGONAL_DSL_ARITH_REM_BOUNDS = prove
 (`!x N. &0 <= x rem &2 pow N /\ x rem &2 pow N < &2 pow N`,
  ASM_SMT_TAC[INT_LT_POW2]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_TESTBIT_REM = prove
 (`!z N. tr_tensor_diagonal_int_testbit z N <=> &2 pow N <= z rem &2 pow (SUC N)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_SUC; TR_TENSOR_DIAGONAL_DSL_ARITH_REM_BOUNDS]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_REM_BITS = prove
 (`!x y N i. x rem &2 pow N = y rem &2 pow N /\ i < N
             ==> (tr_tensor_diagonal_int_testbit x i <=> tr_tensor_diagonal_int_testbit y i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_TESTBIT_REM] THEN
  SUBGOAL_THEN `!z:int. z rem &2 pow (SUC i) = (z rem &2 pow N) rem &2 pow (SUC i)`
   (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[INT_REM_REM_POW_MIN];
    ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_ZERO_BIT = prove
 (`!i. ~tr_tensor_diagonal_int_testbit (&0) i`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_INT_TESTBIT_NUM; TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_LT;
    EXP_EQ_0]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_NOT_BIT = prove
 (`!x i. tr_tensor_diagonal_int_testbit (--x - &1) i <=> ~tr_tensor_diagonal_int_testbit x i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_TESTBIT_REM] THEN
  MP_TAC(SPECL [`x:int`; `SUC i`] TR_TENSOR_DIAGONAL_DSL_ARITH_REM_BOUNDS) THEN
  MP_TAC(SPEC `i:num` INT_LT_POW2) THEN
  SUBGOAL_THEN `(--x - &1) rem &2 pow (SUC i) =
                &2 pow (SUC i) - &1 - x rem &2 pow (SUC i)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`x:int`; `(&2 pow (SUC i)):int`] INT_DIVISION) THEN
    MP_TAC(SPEC `SUC i` INT_LT_POW2) THEN
    SIMP_TAC[INT_LT_IMP_NE; INT_ABS_POW; INT_ABS_NUM] THEN
    DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC INT_REM_UNIQ THEN
    EXISTS_TAC `--(x div &2 pow (SUC i)) - &1` THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_ADD_BIT = prove
 (`!x y b N.
     (b = &0 \/ b = &1)
     ==> (tr_tensor_diagonal_int_testbit (x + y + b) N <=>
          (tr_tensor_diagonal_int_testbit x N <=>
           (tr_tensor_diagonal_int_testbit y N <=>
            &2 pow N <= x rem &2 pow N + y rem &2 pow N + b))) /\
         (&2 pow (SUC N) <= x rem &2 pow (SUC N) + y rem &2 pow (SUC N) + b <=>
          tr_tensor_diagonal_int_testbit x N /\ tr_tensor_diagonal_int_testbit y N \/
          tr_tensor_diagonal_int_testbit x N /\ &2 pow N <= x rem &2 pow N + y rem &2 pow N + b \/
          tr_tensor_diagonal_int_testbit y N /\ &2 pow N <= x rem &2 pow N + y rem &2 pow N + b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_TESTBIT_REM] THEN
  SUBGOAL_THEN
   `(x + y + b) rem &2 pow (SUC N) =
    if x rem &2 pow (SUC N) + y rem &2 pow (SUC N) + b < &2 pow (SUC N)
    then x rem &2 pow (SUC N) + y rem &2 pow (SUC N) + b
    else x rem &2 pow (SUC N) + y rem &2 pow (SUC N) + b - &2 pow (SUC N)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`x:int`; `(&2 pow (SUC N)):int`] INT_DIVISION) THEN
    MP_TAC(SPECL [`y:int`; `(&2 pow (SUC N)):int`] INT_DIVISION) THEN
    MP_TAC(SPEC `SUC N` INT_LT_POW2) THEN
    SIMP_TAC[INT_LT_IMP_NE; INT_ABS_POW; INT_ABS_NUM] THEN
    DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC INT_REM_UNIQ THEN COND_CASES_TAC THENL
     [EXISTS_TAC `x div &2 pow (SUC N) + y div &2 pow (SUC N)`;
      EXISTS_TAC `x div &2 pow (SUC N) + y div &2 pow (SUC N) + &1`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_SUC; INT_POW] THEN
  ASM_SMT_TAC[INT_LT_POW2]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_SHIFT_BIT = prove
 (`!x j i. tr_tensor_diagonal_int_testbit (x * &2 pow j) i <=>
           j <= i /\ tr_tensor_diagonal_int_testbit x (i - j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_int_testbit] THEN
  ASM_CASES_TAC `j <= i` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
    REWRITE_TAC[ADD_SUB2] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INT_DIV_UNIQ THEN
    EXISTS_TAC `(x rem &2 pow d) * &2 pow j` THEN
    ASM_SMT_TAC[INT_LT_POW2; INT_ABS_POW; INT_POW_ADD;
      INT_LE_MUL; INT_LT_RMUL_EQ];
    SUBGOAL_THEN `?e. j = i + SUC e` (X_CHOOSE_THEN `e:num` SUBST1_TAC) THENL
     [EXISTS_TAC `j - i - 1` THEN UNDISCH_TAC `~(j <= i)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(x * &2 pow (i + SUC e)) div &2 pow i = (x * &2 pow e) * &2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
      ASM_SIMP_TAC[INT_LE_REFL; INT_LT_POW2; INT_ABS_POW; INT_ABS_NUM; INT_POW_ADD; INT_POW] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[INT_REM_MUL] THEN INT_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_GATE4 = prove
 (`!w (U:A->bool) S k D g (f:bool->bool->bool->bool->bool) a b c d.
     tr_tensor_diagonal_makes w U S k D /\
     a IN tr_tensor_diagonal_available D /\ b IN tr_tensor_diagonal_available D /\
     c IN tr_tensor_diagonal_available D /\ d IN tr_tensor_diagonal_available D /\
     (!s. s IN U ==> g s = f (a s) (b s) (c s) (d s))
     ==> tr_tensor_diagonal_makes w U S (k + 1) (g INSERT D)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_TRANS THEN
  EXISTS_TAC `D:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:A->bool) INSERT D = D UNION {g}` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_KEEP THEN REWRITE_TAC[GSYM tr_tensor_diagonal_bit] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_LOGIC_GATE THEN
  MAP_EVERY EXISTS_TAC
   [`0`; `tr_tensor_diagonal_available (D:(A->bool)->bool)`; `4`;
    `\i:num. if i = 0 then (a:A->bool) else if i = 1 then b else if i = 2 then c
             else d`;
    `\v:num->bool. (f:bool->bool->bool->bool->bool) (v 0) (v 1) (v 2) (v 3)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_RULES];
    ARITH_TAC;
    GEN_TAC THEN BETA_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ARITH_TAC;
    ASM_SIMP_TAC[ARITH]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_GATES = prove
 (`!w (U:A->bool) S K D (g:num->A->bool) N.
     tr_tensor_diagonal_makes w U S K D /\
     (!i. i < N ==> ?f a b. a IN tr_tensor_diagonal_available D /\ b IN tr_tensor_diagonal_available D /\
                            !s. s IN U ==> g i s = f (a s) (b s))
     ==> ?E. tr_tensor_diagonal_makes w U S (K + N) E /\ D SUBSET E /\ (!i. i < N ==> g i IN E)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g")) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `E:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "g" (MP_TAC o SPEC `N:num`) THEN REWRITE_TAC[LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:bool->bool->bool` (X_CHOOSE_THEN `a:A->bool`
      (X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `(g:num->A->bool) N INSERT E` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; ADD1] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_GATE4 THEN
      MAP_EVERY EXISTS_TAC
       [`\(p:bool) (q:bool) (r:bool) (t:bool). (f:bool->bool->bool) p q`;
        `a:A->bool`; `b:A->bool`;
        `\x:A. F`; `\x:A. F`] THEN
      ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST] THEN
      SUBGOAL_THEN `tr_tensor_diagonal_available (D:(A->bool)->bool) SUBSET tr_tensor_diagonal_available E`
       (fun th -> ASM_SMT_TAC[th]) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_AVAILABLE_SUP; TR_TENSOR_DIAGONAL_DSL_SUBSET_AVAILABLE];
      ASM SET_TAC[];
      ASM_SMT_TAC[]]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_AVAILABLE_MONO = prove
 (`!D E:(A->bool)->bool.
     D SUBSET E ==> tr_tensor_diagonal_available D SUBSET tr_tensor_diagonal_available E`,
  REWRITE_TAC[tr_tensor_diagonal_available] THEN SET_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_RIPPLE_CARRY = prove
 (`!w (U:A->bool) S K D x y c N.
     tr_tensor_diagonal_makes w U S K D /\
     (!i. i < N ==>
          (?a. a IN tr_tensor_diagonal_available D /\
               !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit (x s) i) /\
          (?a. a IN tr_tensor_diagonal_available D /\
               !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit (y s) i)) /\
     (?a. a IN tr_tensor_diagonal_available D /\ !s. s IN U ==> a s = c s)
     ==> ?E. tr_tensor_diagonal_makes w U S (K + 2 * N) E /\ D SUBSET E /\
             (!i. i < N ==> ?a. a IN E /\
                  !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit
                                        (x s + y s + (if c s then &1 else &0)) i) /\
             (?a. a IN tr_tensor_diagonal_available E /\
                  !s. s IN U ==>
                      (a s <=> &2 pow N <= x s rem &2 pow N + y s rem &2 pow N +
                                           (if c s then &1 else &0)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "xy") (LABEL_TAC "c"))) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:(A->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sum")
      (X_CHOOSE_THEN `cn:A->bool` STRIP_ASSUME_TAC))))) THEN
  USE_THEN "xy" (MP_TAC o SPEC `N:num`) THEN REWRITE_TAC[LT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `xa:A->bool` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `ya:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(xa:A->bool) IN tr_tensor_diagonal_available E /\ (ya:A->bool) IN tr_tensor_diagonal_available E`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DSL_ARITH_AVAILABLE_MONO) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `sn = \s:A. ((xa:A->bool) s <=> ((ya:A->bool) s <=> (cn:A->bool) s))` THEN
  ABBREV_TAC `cm = \s:A. (xa:A->bool) s /\ (ya:A->bool) s \/
                         xa s /\ (cn:A->bool) s \/ ya s /\ cn s` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_makes w U S ((K + 2 * N) + 1) ((sn:A->bool) INSERT E)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_GATE4 THEN
    MAP_EVERY EXISTS_TAC
     [`\(p:bool) (q:bool) (r:bool) (t:bool). (p <=> (q <=> r))`;
      `xa:A->bool`; `ya:A->bool`; `cn:A->bool`; `\x:A. F`] THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST] THEN EXPAND_TAC "sn" THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(cm:A->bool) INSERT (sn:A->bool) INSERT E` THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `K + 2 * SUC N = ((K + 2 * N) + 1) + 1` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_GATE4 THEN
    MAP_EVERY EXISTS_TAC
     [`\(p:bool) (q:bool) (r:bool) (t:bool). p /\ q \/ p /\ r \/ q /\ r`;
      `xa:A->bool`; `ya:A->bool`; `cn:A->bool`; `\x:A. F`] THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST; TR_TENSOR_DIAGONAL_AVAILABLE_INSERT; IN_INSERT] THEN
    EXPAND_TAC "cm" THEN REWRITE_TAC[];
    ASM SET_TAC[];
    X_GEN_TAC `i:num` THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [EXISTS_TAC `sn:A->bool` THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_ADD_BIT];
      USE_THEN "sum" (MP_TAC o C MATCH_MP (ASSUME `i < N`)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[IN_INSERT]];
    EXISTS_TAC `cm:A->bool` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_AVAILABLE_INSERT; TR_TENSOR_DIAGONAL_DSL_ARITH_ADD_BIT]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_RIPPLE = prove
 (`!w (U:A->bool) S K D x y c N.
     tr_tensor_diagonal_makes w U S K D /\
     (!i. i < N ==>
          (?a. a IN tr_tensor_diagonal_available D /\
               !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit (x s) i) /\
          (?a. a IN tr_tensor_diagonal_available D /\
               !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit (y s) i)) /\
     (?a. a IN tr_tensor_diagonal_available D /\ !s. s IN U ==> a s = c s)
     ==> ?E. tr_tensor_diagonal_makes w U S (K + 2 * N) E /\ D SUBSET E /\
             (!i. i < N ==> ?a. a IN E /\
                  !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit
                                        (x s + y s + (if c s then &1 else &0)) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_ARITH_RIPPLE_CARRY) THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_OF = prove
 (`!w (U:A->bool) S k k' E N z.
     tr_tensor_diagonal_makes w U S k E /\ k <= k' /\
     (!i. i < N ==> ?a. a IN tr_tensor_diagonal_available E /\
                        !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit (z s) i)
     ==> tr_tensor_diagonal_low w U S k' N z`,
  REWRITE_TAC[tr_tensor_diagonal_low] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_MAKES_WEAKEN_MOD) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC];
    REWRITE_TAC[tr_tensor_diagonal_low_bits; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_AV = prove
 (`!(U:A->bool) N x D i.
     tr_tensor_diagonal_low_bits N x SUBSET D /\ i < N
     ==> ?a. a IN tr_tensor_diagonal_available D /\
             !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit ((x:A->int) s) i`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC; tr_tensor_diagonal_low_bits; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_ADD = prove
 (`!w (U:A->bool) S K L N x y.
     tr_tensor_diagonal_low w U S K N x /\ tr_tensor_diagonal_low w U S L N y
     ==> tr_tensor_diagonal_low w U S (K + L + 2 * N) N (\s. x s + y s)`,
  REWRITE_TAC[tr_tensor_diagonal_low] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `K + L:num`;
                 `tr_tensor_diagonal_low_bits N (x:A->int) UNION tr_tensor_diagonal_low_bits N (y:A->int)`;
                 `x:A->int`; `y:A->int`; `\s:A. F`; `N:num`] TR_TENSOR_DIAGONAL_DSL_ARITH_RIPPLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAKES_UNION] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_AV THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      EXISTS_TAC `\s:A. F` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST]];
    ASM_SMT_TAC[tr_tensor_diagonal_low; TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_OF;
      TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_SUB = prove
 (`!w (U:A->bool) S K L N x y.
     tr_tensor_diagonal_low w U S K N x /\ tr_tensor_diagonal_low w U S L N y
     ==> tr_tensor_diagonal_low w U S (K + L + 3 * N) N (\s. x s - y s)`,
  REWRITE_TAC[tr_tensor_diagonal_low] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `K + L:num`;
                 `tr_tensor_diagonal_low_bits N (x:A->int) UNION tr_tensor_diagonal_low_bits N (y:A->int)`;
                 `\i:num s:A. ~tr_tensor_diagonal_int_testbit ((y:A->int) s) i`; `N:num`]
         TR_TENSOR_DIAGONAL_DSL_ARITH_GATES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAKES_UNION] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`U:A->bool`; `N:num`; `y:A->int`;
                   `tr_tensor_diagonal_low_bits N (x:A->int) UNION tr_tensor_diagonal_low_bits N (y:A->int)`;
                   `i:num`] TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_AV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`\p q:bool. ~p`; `a:A->bool`; `a:A->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `E1:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `(K + L) + N:num`;
                 `E1:(A->bool)->bool`; `x:A->int`; `\s:A. --((y:A->int) s) - &1`;
                 `\s:A. T`; `N:num`] TR_TENSOR_DIAGONAL_DSL_ARITH_RIPPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_AV THEN ASM_SMT_TAC[];
        EXISTS_TAC `\s:A. ~tr_tensor_diagonal_int_testbit ((y:A->int) s) i` THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_NOT_BIT; TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC]];
      EXISTS_TAC `\s:A. T` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_low; TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_OF;
    TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_NEG = prove
 (`!w (U:A->bool) S K N x.
     tr_tensor_diagonal_low w U S K N x ==> tr_tensor_diagonal_low w U S (K + 3 * N) N (\s. --(x s))`,
  REWRITE_TAC[tr_tensor_diagonal_low] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `K:num`;
                 `tr_tensor_diagonal_low_bits N (x:A->int)`;
                 `\i:num s:A. ~tr_tensor_diagonal_int_testbit ((x:A->int) s) i`; `N:num`]
         TR_TENSOR_DIAGONAL_DSL_ARITH_GATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`U:A->bool`; `N:num`; `x:A->int`; `tr_tensor_diagonal_low_bits N (x:A->int)`;
                   `i:num`]
           TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_AV) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`\p q:bool. ~p`; `a:A->bool`; `a:A->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `E1:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `K + N:num`;
                 `E1:(A->bool)->bool`; `\s:A. --((x:A->int) s) - &1`;
                 `\s:A. &0:int`; `\s:A. T`; `N:num`] TR_TENSOR_DIAGONAL_DSL_ARITH_RIPPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [EXISTS_TAC `\s:A. ~tr_tensor_diagonal_int_testbit ((x:A->int) s) i` THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_NOT_BIT; TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC];
        EXISTS_TAC `\s:A. F` THEN
        REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST; TR_TENSOR_DIAGONAL_DSL_ARITH_ZERO_BIT]];
      EXISTS_TAC `\s:A. T` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_low; TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_OF;
    TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_MUL_STEP = prove
 (`!x y j. x * (y rem &2 pow (SUC j)) =
           x * (y rem &2 pow j) +
           (if tr_tensor_diagonal_int_testbit y j then x * &2 pow j else &0)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_SUC]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_PP_BIT = prove
 (`!x y j i.
     tr_tensor_diagonal_int_testbit (if tr_tensor_diagonal_int_testbit y j then x * &2 pow j else &0) i <=>
     tr_tensor_diagonal_int_testbit y j /\ j <= i /\ tr_tensor_diagonal_int_testbit x (i - j)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_SHIFT_BIT; TR_TENSOR_DIAGONAL_DSL_ARITH_ZERO_BIT]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_IN = prove
 (`!N (x:A->int) i. i < N ==> (\s. tr_tensor_diagonal_int_testbit (x s) i) IN tr_tensor_diagonal_low_bits N x`,
  ASM_SMT_TAC[tr_tensor_diagonal_low_bits; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MUL = prove
 (`!w (U:A->bool) S K L N x y.
     tr_tensor_diagonal_low w U S K N x /\ tr_tensor_diagonal_low w U S L N y
     ==> tr_tensor_diagonal_low w U S (K + L + N * (3 * N)) N (\s. x s * y s)`,
  REWRITE_TAC[tr_tensor_diagonal_low] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `D = tr_tensor_diagonal_low_bits N (x:A->int) UNION tr_tensor_diagonal_low_bits N (y:A->int)` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_makes w U S (K + L) (D:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAKES_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= N
        ==> ?E. tr_tensor_diagonal_makes w U S (K + L + j * (3 * N)) E /\ D SUBSET E /\
                !i. i < N ==> ?a. a IN tr_tensor_diagonal_available E /\
                    !s. s IN U ==> a s = tr_tensor_diagonal_int_testbit
                                 ((x:A->int) s * ((y:A->int) s rem &2 pow j)) i`
  (MP_TAC o SPEC `N:num`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `D:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUBSET_REFL; INT_POW; INT_REM_1;
                      INT_MUL_RZERO] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST];
      ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `E:(A->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "acc")))) THEN
    MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`;
                   `K + L + j * (3 * N)`; `E:(A->bool)->bool`;
                   `\i:num s:A. tr_tensor_diagonal_int_testbit ((y:A->int) s) j /\ j <= i /\
                                tr_tensor_diagonal_int_testbit ((x:A->int) s) (i - j)`; `N:num`]
           TR_TENSOR_DIAGONAL_DSL_ARITH_GATES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`\p q:bool. p /\ j <= i /\ q`;
        `\s:A. tr_tensor_diagonal_int_testbit ((y:A->int) s) j`;
        `\s:A. tr_tensor_diagonal_int_testbit ((x:A->int) s) (i - j)`] THEN
      REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      EXPAND_TAC "D" THEN REWRITE_TAC[IN_UNION] THENL
       [DISJ2_TAC; DISJ1_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_IN THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `E1:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`;
                   `(K + L + j * (3 * N)) + N`; `E1:(A->bool)->bool`;
                   `\s:A. (x:A->int) s * ((y:A->int) s rem &2 pow j)`;
                   `\s:A. if tr_tensor_diagonal_int_testbit ((y:A->int) s) j
                          then (x:A->int) s * &2 pow j else &0`;
                   `\s:A. F`; `N:num`] TR_TENSOR_DIAGONAL_DSL_ARITH_RIPPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_AVAILABLE_MONO;
          TR_TENSOR_DIAGONAL_DSL_ARITH_PP_BIT; TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC];
        EXISTS_TAC `\s:A. F` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST]];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC; TR_TENSOR_DIAGONAL_DSL_ARITH_MUL_STEP];
    REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `E:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM tr_tensor_diagonal_low] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_OF THEN
    MAP_EVERY EXISTS_TAC [`K + L + N * (3 * N)`; `E:(A->bool)->bool`] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_REM_BITS; INT_MUL_REM;
      INT_REM_REM]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO = prove
 (`!w (U:A->bool) S k k' N x.
     tr_tensor_diagonal_low w U S k N x /\ k <= k' ==> tr_tensor_diagonal_low w U S k' N x`,
  REWRITE_TAC[tr_tensor_diagonal_low; TR_TENSOR_DIAGONAL_MAKES_MONO]);;

let TR_TENSOR_DIAGONAL_DIGITS_LOW = prove
 (`!w (U:A->bool) S k x n. tr_tensor_diagonal_digits w U S k x ==> tr_tensor_diagonal_low w U S (n * k) n x`,
  REWRITE_TAC[tr_tensor_diagonal_digits; tr_tensor_diagonal_low; tr_tensor_diagonal_low_bits] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `k:num`;
                 `\i:num s:A. tr_tensor_diagonal_int_testbit ((x:A->int) s) i`; `{i:num | i < n}`]
         TR_TENSOR_DIAGONAL_MAKES_RANGE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_DIGITS_OF_LOW = prove
 (`!w (U:A->bool) S k n x.
     tr_tensor_diagonal_low w U S k (n + 2) x /\ (!s. s IN U ==> abs (x s) <= &2 pow n)
     ==> tr_tensor_diagonal_digits w U S k x`,
  REWRITE_TAC[tr_tensor_diagonal_low; tr_tensor_diagonal_digits] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `i < n + 2` THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_BIT THEN
    EXISTS_TAC `tr_tensor_diagonal_low_bits (n + 2) (x:A->int)` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_IN];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
    EXISTS_TAC `\s:A. tr_tensor_diagonal_int_testbit ((x:A->int) s) (n + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_BIT THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_IN];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_TEST_BIT_HI]]]);;

(* ------------------------------------------------------------------------- *)
(* Signed arithmetic.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_DIGITS_ADD = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_digits w U S k x /\ tr_tensor_diagonal_digits w U S l y /\
     (!s. s IN U ==> abs (x s + y s) <= &2 pow n)
     ==> tr_tensor_diagonal_digits w U S ((n + 2) * (k + l + 2)) (\s. x s + y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_OF_LOW THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO THEN
  EXISTS_TAC `(n + 2) * k + (n + 2) * l + 2 * (n + 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_ADD THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_LOW];
    REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DIGITS_SUB = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_digits w U S k x /\ tr_tensor_diagonal_digits w U S l y /\
     (!s. s IN U ==> abs (x s - y s) <= &2 pow n)
     ==> tr_tensor_diagonal_digits w U S ((n + 2) * (k + l + 3)) (\s. x s - y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_OF_LOW THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO THEN
  EXISTS_TAC `(n + 2) * k + (n + 2) * l + 3 * (n + 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_SUB THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_LOW];
    REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DIGITS_MUL = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_digits w U S k x /\ tr_tensor_diagonal_digits w U S l y /\
     (!s. s IN U ==> abs (x s * y s) <= &2 pow n)
     ==> tr_tensor_diagonal_digits w U S ((n + 2) * (k + l + 3 * (n + 2))) (\s. x s * y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_OF_LOW THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO THEN
  EXISTS_TAC `(n + 2) * k + (n + 2) * l + (n + 2) * (3 * (n + 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MUL THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_LOW];
    REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DIGITS_NEG = prove
 (`!w (U:A->bool) S k x n.
     tr_tensor_diagonal_digits w U S k x /\ (!s. s IN U ==> abs (x s) <= &2 pow n)
     ==> tr_tensor_diagonal_digits w U S ((n + 2) * (k + 3)) (\s. --(x s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_OF_LOW THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[INT_ABS_NEG] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO THEN
  EXISTS_TAC `(n + 2) * k + 3 * (n + 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_NEG THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_LOW];
    REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DIGITS_SIGN_TEST = prove
 (`!w (U:A->bool) S k x n.
     tr_tensor_diagonal_digits w U S k x /\ (!s. s IN U ==> abs (x s) <= &2 pow n)
     ==> tr_tensor_diagonal_bit w U S k (\s. x s < &0)`,
  REWRITE_TAC[tr_tensor_diagonal_digits] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:A. tr_tensor_diagonal_int_testbit ((x:A->int) s) (n + 1)` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_TEST_BIT_HI]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_BOUND_SUB = prove
 (`!x y:int n. abs x <= &2 pow n /\ abs y <= &2 pow n
           ==> abs (x - y) <= &2 pow (n + 1)`,
  REWRITE_TAC[GSYM ADD1; INT_POW] THEN INT_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_DIGITS_LT = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_digits w U S k x /\ tr_tensor_diagonal_digits w U S l y /\
     (!s. s IN U ==> abs (x s) <= &2 pow n) /\
     (!s. s IN U ==> abs (y s) <= &2 pow n)
     ==> tr_tensor_diagonal_bit w U S ((n + 3) * (k + l + 3)) (\s. x s < y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:A. (x:A->int) s - y s < &0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_SIGN_TEST THEN EXISTS_TAC `n + 1` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `n + 3 = (n + 1) + 2` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_SUB THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_BOUND_SUB];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_BOUND_SUB]];
    REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DIGITS_LE = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_digits w U S k x /\ tr_tensor_diagonal_digits w U S l y /\
     (!s. s IN U ==> abs (x s) <= &2 pow n) /\
     (!s. s IN U ==> abs (y s) <= &2 pow n)
     ==> tr_tensor_diagonal_bit w U S ((n + 3) * (k + l + 3) + 1) (\s. x s <= y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:A. ~((y:A->int) s < x s)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_NOT THEN
    ONCE_REWRITE_TAC[ARITH_RULE `k + l + 3 = l + k + 3`] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_LT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_CONST = prove
 (`!w (U:A->bool) S k N a. tr_tensor_diagonal_low w U S k N (\s:A. a)`,
  REWRITE_TAC[tr_tensor_diagonal_low; tr_tensor_diagonal_low_bits] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_ISUM = prove
 (`!w (U:A->bool) S K N (z:K->A->int) t.
     FINITE t /\ (!i. i IN t ==> tr_tensor_diagonal_low w U S K N (z i))
     ==> tr_tensor_diagonal_low w U S (CARD t * (K + 2 * N)) N (\s. isum t (\i. z i s))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC(INST_TYPE [`:K`,`:A`] FINITE_INDUCT_STRONG) THEN CONJ_TAC THENL
   [REWRITE_TAC[ISUM_CLAUSES; TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_CONST];
    MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARD_CLAUSES; ISUM_CLAUSES] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO THEN
    EXISTS_TAC `K + CARD (t:K->bool) * (K + 2 * N) + 2 * N` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_ADD THEN ASM_SMT_TAC[ETA_AX];
      REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_IPRODUCT = prove
 (`!w (U:A->bool) S K N (z:K->A->int) t.
     FINITE t /\ (!i. i IN t ==> tr_tensor_diagonal_low w U S K N (z i))
     ==> tr_tensor_diagonal_low w U S (CARD t * (K + N * (3 * N))) N
           (\s. iproduct t (\i. z i s))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC(INST_TYPE [`:K`,`:A`] FINITE_INDUCT_STRONG) THEN CONJ_TAC THENL
   [REWRITE_TAC[IPRODUCT_CLAUSES; TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_CONST];
    MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARD_CLAUSES; IPRODUCT_CLAUSES] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO THEN
    EXISTS_TAC `K + CARD (t:K->bool) * (K + N * (3 * N)) + N * (3 * N)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MUL THEN ASM_SMT_TAC[ETA_AX];
      REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_DIGITS_SUM = prove
 (`!w (U:A->bool) S k (t:K->bool) z n.
     FINITE t /\ (!i. i IN t ==> tr_tensor_diagonal_digits w U S k (z i)) /\
     (!s. s IN U ==> abs (isum t (\i. z i s)) <= &2 pow n)
     ==> tr_tensor_diagonal_digits w U S (CARD t * ((n + 2) * (k + 2))) (\s. isum t (\i. z i s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_OF_LOW THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO THEN
  EXISTS_TAC `CARD (t:K->bool) * ((n + 2) * k + 2 * (n + 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_ISUM THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_LOW];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_DIGITS_PROD = prove
 (`!w (U:A->bool) S k (t:K->bool) z n.
     FINITE t /\ (!i. i IN t ==> tr_tensor_diagonal_digits w U S k (z i)) /\
     (!s. s IN U ==> abs (iproduct t (\i. z i s)) <= &2 pow n)
     ==> tr_tensor_diagonal_digits w U S (CARD t * ((n + 2) * (k + 3 * (n + 2))))
           (\s. iproduct t (\i. z i s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_OF_LOW THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_MONO THEN
  EXISTS_TAC `CARD (t:K->bool) * ((n + 2) * k + (n + 2) * (3 * (n + 2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_LOW_IPRODUCT THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_LOW];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_DIGITS_PROD_SIGN = prove
 (`!w (U:A->bool) S k (t:K->bool) z.
     FINITE t /\ (!i. i IN t ==> tr_tensor_diagonal_digits w U S k (z i)) /\
     (!i s. i IN t /\ s IN U ==> abs (z i s) <= &1)
     ==> tr_tensor_diagonal_digits w U S (CARD t * (2 * (k + 6))) (\s. iproduct t (\i. z i s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `k:num`; `t:K->bool`;
                 `z:K->A->int`; `0`] TR_TENSOR_DIAGONAL_DIGITS_PROD) THEN
  ASM_SMT_TAC[IPRODUCT_ABS_BOUND; INT_POW_ONE]);;

let TR_TENSOR_DIAGONAL_CODEC_LEN_SIGNED = prove
 (`!n. tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_signed n) = n + 2`,
  REWRITE_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_signed; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_IFF = prove
 (`!n w (U:A->bool) S k x.
     (!s. s IN U ==> x s IN tr_tensor_diagonal_signed n)
     ==> (tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_signed n) w U S k x <=> tr_tensor_diagonal_digits w U S k x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_signed; IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_digits; tr_tensor_diagonal_codec_signed; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              IN_ELIM_THM] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < n + 2` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:A. tr_tensor_diagonal_int_testbit ((x:A->int) s) (n + 1)` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_TEST_BIT_HI]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_VAL = prove
 (`!n w (U:A->bool) S k x.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_signed n) w U S k x /\
     (!s. s IN U ==> x s IN tr_tensor_diagonal_signed n)
     ==> tr_tensor_diagonal_digits w U S k x`,
  SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_IFF]);;

let TR_TENSOR_DIAGONAL_DIGITS_EQ = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_digits w U S k x /\ tr_tensor_diagonal_digits w U S l y /\
     (!s. s IN U ==> abs (x s) <= &2 pow n) /\
     (!s. s IN U ==> abs (y s) <= &2 pow n)
     ==> tr_tensor_diagonal_bit w U S ((n + 2) * (k + l + 2)) (\s. x s = y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:A. !i. i IN {i | i < n + 2}
                        ==> (tr_tensor_diagonal_int_testbit ((x:A->int) s) i <=>
                             tr_tensor_diagonal_int_testbit ((y:A->int) s) i)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `k + l + 2 = (k + l + 1) + 1` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o LAND_CONV)
      [GSYM CARD_NUMSEG_LT] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_ALL THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_EQ THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_digits]) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_INT_EQ_OF_REM THEN
      EXISTS_TAC `(&2 pow (n + 2)):int` THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_EQ THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`; INT_POW] THEN
        ASM_SMT_TAC[INT_LT_POW2]];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Naturals.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_n_digits = new_definition
 `tr_tensor_diagonal_n_digits w (U:A->bool) S k (x:A->num) <=> tr_tensor_diagonal_digits w U S k (\s. &(x s))`;;

let TR_TENSOR_DIAGONAL_N_DIGITS_MONO = prove
 (`!w (U:A->bool) S k l x.
     tr_tensor_diagonal_n_digits w U S k x /\ k <= l ==> tr_tensor_diagonal_n_digits w U S l x`,
  REWRITE_TAC[tr_tensor_diagonal_n_digits; TR_TENSOR_DIAGONAL_DIGITS_MONO]);;

let TR_TENSOR_DIAGONAL_N_DIGITS_CONST = prove
 (`!w (U:A->bool) S k a. tr_tensor_diagonal_n_digits w U S k (\s:A. a)`,
  REWRITE_TAC[tr_tensor_diagonal_n_digits; TR_TENSOR_DIAGONAL_DIGITS_CONST]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_NUM_BOUND = prove
 (`!x n. x <= 2 EXP n ==> abs(&x:int) <= &2 pow n`,
  REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LE]);;

let TR_TENSOR_DIAGONAL_N_DIGITS_ADD = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_n_digits w U S k x /\ tr_tensor_diagonal_n_digits w U S l y /\
     (!s. s IN U ==> x s + y s <= 2 EXP n)
     ==> tr_tensor_diagonal_n_digits w U S ((n + 2) * (k + l + 2)) (\s. x s + y s)`,
  REWRITE_TAC[tr_tensor_diagonal_n_digits; GSYM INT_OF_NUM_ADD] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ADD THEN ASM_SIMP_TAC[INT_OF_NUM_ADD;
    TR_TENSOR_DIAGONAL_DSL_ARITH_NUM_BOUND]);;

let TR_TENSOR_DIAGONAL_N_DIGITS_MUL = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_n_digits w U S k x /\ tr_tensor_diagonal_n_digits w U S l y /\
     (!s. s IN U ==> x s * y s <= 2 EXP n)
     ==> tr_tensor_diagonal_n_digits w U S ((n + 2) * (k + l + 3 * (n + 2))) (\s. x s * y s)`,
  REWRITE_TAC[tr_tensor_diagonal_n_digits; GSYM INT_OF_NUM_MUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MUL THEN ASM_SIMP_TAC[INT_OF_NUM_MUL;
    TR_TENSOR_DIAGONAL_DSL_ARITH_NUM_BOUND]);;

let TR_TENSOR_DIAGONAL_N_DIGITS_LT = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_n_digits w U S k x /\ tr_tensor_diagonal_n_digits w U S l y /\
     (!s. s IN U ==> x s <= 2 EXP n) /\ (!s. s IN U ==> y s <= 2 EXP n)
     ==> tr_tensor_diagonal_bit w U S ((n + 3) * (k + l + 3)) (\s. x s < y s)`,
  REWRITE_TAC[tr_tensor_diagonal_n_digits] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_LT THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_NUM_BOUND]);;

let TR_TENSOR_DIAGONAL_N_DIGITS_LE = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_n_digits w U S k x /\ tr_tensor_diagonal_n_digits w U S l y /\
     (!s. s IN U ==> x s <= 2 EXP n) /\ (!s. s IN U ==> y s <= 2 EXP n)
     ==> tr_tensor_diagonal_bit w U S ((n + 3) * (k + l + 3) + 1) (\s. x s <= y s)`,
  REWRITE_TAC[tr_tensor_diagonal_n_digits] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_LE THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_NUM_BOUND]);;

let TR_TENSOR_DIAGONAL_N_DIGITS_EQ = prove
 (`!w (U:A->bool) S k l x y n.
     tr_tensor_diagonal_n_digits w U S k x /\ tr_tensor_diagonal_n_digits w U S l y /\
     (!s. s IN U ==> x s <= 2 EXP n) /\ (!s. s IN U ==> y s <= 2 EXP n)
     ==> tr_tensor_diagonal_bit w U S ((n + 2) * (k + l + 2)) (\s. x s = y s)`,
  REWRITE_TAC[tr_tensor_diagonal_n_digits] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_EQ THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_NUM_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* Unsigned words (tr_tensor_diagonal_codec_fin,                             *)
(* tr_tensor_diagonal_codec_tiny).                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_DSL_ARITH_BIN = prove
 (`!u L. nsum {i | i < L} (\i. if u i then 2 EXP i else 0) < 2 EXP L /\
         !j. tr_tensor_diagonal_nat_testbit (nsum {i | i < L} (\i. if u i then 2 EXP i else 0)) j <=>
             j < L /\ u j`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG_LT] THENL
   [ASM_SIMP_TAC[LT; TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_LT; LT_NZ; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `V = nsum {i | i < L} (\i. if u i then 2 EXP i else 0)` THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bits")) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `j < L` THENL
   [SUBGOAL_THEN `(if u L then 2 EXP L else 0) =
                  (if u L then 2 EXP (L - j) else 0) * 2 EXP j`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[EXP_ADD];
      ALL_TAC] THEN
    SIMP_TAC[tr_tensor_diagonal_nat_testbit; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ASM_SMT_TAC[ODD_ADD; tr_tensor_diagonal_nat_testbit; ODD_EXP];
    ALL_TAC] THEN
  ASM_CASES_TAC `(j:num) = L` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_nat_testbit; LT_SUC_LE; LE_REFL] THEN
    SUBGOAL_THEN `(if u L then 2 EXP L else 0) = (if u L then 1 else 0) * 2 EXP L`
    SUBST1_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    ASM_SMT_TAC[DIV_MULT_ADD; DIV_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(j < SUC L)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_LT THEN
  TRANS_TAC LTE_TRANS `2 EXP (SUC L)` THEN ASM_SMT_TAC[EXP; LE_EXP]);;

let TR_TENSOR_DIAGONAL_CODEC_LEN_FIN = prove
 (`!m. tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_fin m) = tr_tensor_diagonal_clog2 m`,
  REWRITE_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_CODEC_LEN_TINY = prove
 (`!X:A->bool. tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_tiny X) = tr_tensor_diagonal_clog2 (CARD X)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_tiny; TR_TENSOR_DIAGONAL_CODEC_LEN_RESTRICT; TR_TENSOR_DIAGONAL_CODEC_LEN_FIN]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_IFF = prove
 (`!m w (U:A->bool) S k x.
     (!s. s IN U ==> x s < m)
     ==> (tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin m) w U S k x <=> tr_tensor_diagonal_n_digits w U S k x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_n_digits; tr_tensor_diagonal_digits; tr_tensor_diagonal_codec_fin;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM; TR_TENSOR_DIAGONAL_DSL_INT_TESTBIT_NUM] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i < tr_tensor_diagonal_clog2 m` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\s:A. F` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_FIN_BIT_HI]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_VAL = prove
 (`!m w (U:A->bool) S k x.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin m) w U S k x /\ (!s. s IN U ==> x s < m)
     ==> tr_tensor_diagonal_n_digits w U S k x`,
  MESON_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_IFF]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_WORD_DIGITS = prove
 (`!w L. tr_tensor_diagonal_n_digits w (:num->bool) (tr_tensor_diagonal_coords {i | i < L}) 0
           (\u. nsum {i | i < L} (\i. if u i then 2 EXP i else 0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_n_digits; tr_tensor_diagonal_digits; TR_TENSOR_DIAGONAL_DSL_INT_TESTBIT_NUM; TR_TENSOR_DIAGONAL_DSL_ARITH_BIN] THEN
  X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j < L` THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_COORD;
    IN_ELIM_THM; TR_TENSOR_DIAGONAL_BIT_CONST]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_FIN = prove
 (`!m w. tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_fin m) w ((tr_tensor_diagonal_clog2 m + 3) * 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_FIN] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  ABBREV_TAC `L = tr_tensor_diagonal_clog2 m` THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\u:num->bool. nsum {i | i < L} (\i. if u i then 2 EXP i else 0) < m` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`w:num`; `(:num->bool)`; `tr_tensor_diagonal_coords {i:num | i < L}`;
                   `0`; `0`;
                   `\u:num->bool. nsum {i | i < L} (\i. if u i then 2 EXP i else 0)`;
                   `\u:num->bool. m:num`; `L:num`] TR_TENSOR_DIAGONAL_N_DIGITS_LT) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_WORD_DIGITS; TR_TENSOR_DIAGONAL_N_DIGITS_CONST; ADD_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPEC `m:num` TR_TENSOR_DIAGONAL_DSL_CLOG2) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_BIN; LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->bool` THEN REWRITE_TAC[IN_UNIV; tr_tensor_diagonal_codec_range;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `nsum {i | i < L} (\i. if (u:num->bool) i then 2 EXP i else 0)` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_BIN];
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nsum {i | i < L} (\i. if (u:num->bool) i then 2 EXP i else 0) = x`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_NAT_BITS_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_BIN] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_FIN_BIT_HI]]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_TINY = prove
 (`!(X:A->bool) w.
     FINITE X
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_tiny X) w ((tr_tensor_diagonal_clog2 (CARD X) + 3) * 3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_tiny] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_EQUIV THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_FIN] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG) THEN
  REWRITE_TAC[BIJ; INJ; SURJ; tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_LT = prove
 (`!m w (U:A->bool) S k l x y.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin m) w U S k x /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin m) w U S l y /\
     (!s. s IN U ==> x s < m /\ y s < m)
     ==> tr_tensor_diagonal_bit w U S ((tr_tensor_diagonal_clog2 m + 3) * (k + l + 3)) (\s. x s < y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_LT THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_CLOG2; TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_VAL]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_LE = prove
 (`!m w (U:A->bool) S k l x y.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin m) w U S k x /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin m) w U S l y /\
     (!s. s IN U ==> x s < m /\ y s < m)
     ==> tr_tensor_diagonal_bit w U S ((tr_tensor_diagonal_clog2 m + 3) * (k + l + 3) + 1) (\s. x s <= y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_LE THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_CLOG2; TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_VAL]);;

(* ------------------------------------------------------------------------- *)
(* Signed words.                                                             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_DSL_ARITH_POS_BITS = prove
 (`!z i. &0 <= z /\ z < &2 pow i ==> ~tr_tensor_diagonal_int_testbit z i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_int_testbit] THEN
  SUBGOAL_THEN `z div &2 pow i = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN ASM_SMT_TAC[];
    REWRITE_TAC[INT_REM_ZERO] THEN INT_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_NEG_BITS = prove
 (`!z i. --(&2 pow i) <= z /\ z < &0 ==> tr_tensor_diagonal_int_testbit z i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_int_testbit] THEN
  SUBGOAL_THEN `z div &2 pow i = -- &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `(z:int) + &2 pow i` THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_TV_BITS = prove
 (`!u n i. tr_tensor_diagonal_int_testbit
             (&(nsum {i | i < n + 1} (\i. if u i then 2 EXP i else 0)) -
              (if u (n + 1) then &2 pow (n + 1) else &0)) i <=>
           u (if i <= n then i else n + 1)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `V = nsum {i | i < n + 1} (\i. if u i then 2 EXP i else 0)` THEN
  MP_TAC(SPECL [`u:num->bool`; `n + 1`] TR_TENSOR_DIAGONAL_DSL_ARITH_BIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bits")) THEN
  SUBGOAL_THEN `&0 <= &V:int /\ &V:int < &2 pow (n + 1)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_POW; INT_OF_NUM_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `i <= n` THEN ASM_REWRITE_TAC[] THENL
   [TRANS_TAC EQ_TRANS `tr_tensor_diagonal_int_testbit (&V) i` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_REM_BITS THEN EXISTS_TAC `n + 1` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      TRANS_TAC EQ_TRANS `&V:int` THEN CONJ_TAC THENL
       [MATCH_MP_TAC INT_REM_UNIQ THEN
        EXISTS_TAC `if u (n + 1) then -- &1 else &0:int` THEN
        ASM_SMT_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN ASM_INT_ARITH_TAC];
      USE_THEN "bits" (fun th -> REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_INT_TESTBIT_NUM; th]) THEN
      ASM_SIMP_TAC[ARITH_RULE `i <= n ==> i < n + 1`]];
    SUBGOAL_THEN `&2 pow (n + 1) <= (&2 pow i):int` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC INT_REDUCE_CONV THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_NEG_BITS THEN ASM_INT_ARITH_TAC;
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_POS_BITS THEN ASM_INT_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_SIGNED = prove
 (`!n w. tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_signed n) w (7 * n + 37)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_SIGNED] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_signed; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  ABBREV_TAC
   `tv = \u:num->bool.
           &(nsum {i | i < n + 1} (\i. if u i then 2 EXP i else 0)) -
           (if u (n + 1) then &2 pow (n + 1) else &0):int` THEN
  SUBGOAL_THEN `!u i. tr_tensor_diagonal_int_testbit ((tv:(num->bool)->int) u) i <=>
                      u (if i <= n then i else n + 1)` ASSUME_TAC THENL
   [EXPAND_TAC "tv" THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_TV_BITS]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. --(&2 pow (n + 1)) <= (tv:(num->bool)->int) u /\
                    tv u < &2 pow (n + 1)` (LABEL_TAC "tvb") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_BIN; INT_OF_NUM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_digits w (:num->bool) (tr_tensor_diagonal_coords {i | i < n + 2}) 0
                  (tv:(num->bool)->int)` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_digits] THEN X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COORD THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!u. abs((tv:(num->bool)->int) u) <= &2 pow (n + 1)) /\
                abs(--(&2 pow n)) <= (&2 pow (n + 1)):int /\
                abs(&2 pow n) <= (&2 pow (n + 1)):int` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "tvb" (MP_TAC o SPEC `u:num->bool`) THEN INT_ARITH_TAC;
      REWRITE_TAC[GSYM ADD1; INT_POW] THEN
      MP_TAC(SPEC `n:num` INT_LT_POW2) THEN
      INT_ARITH_TAC;
      REWRITE_TAC[GSYM ADD1; INT_POW] THEN
      MP_TAC(SPEC `n:num` INT_LT_POW2) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\u:num->bool. --(&2 pow n) <= (tv:(num->bool)->int) u /\
                            tv u <= &2 pow n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `(((n + 1) + 3) * (0 + 0 + 3) + 1) +
                (((n + 1) + 3) * (0 + 0 + 3) + 1) + 1` THEN
    CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_LE THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->bool` THEN REWRITE_TAC[IN_UNIV; tr_tensor_diagonal_codec_range;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM; tr_tensor_diagonal_signed] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `z = (tv:(num->bool)->int) u` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_INT_EQ_OF_REM THEN
      EXISTS_TAC `(&2 pow (n + 2)):int` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_INT_REM_POW_EQ];
        USE_THEN "tvb" (MP_TAC o SPEC `u:num->bool`) THEN
        UNDISCH_TAC `abs (z:int) <= &2 pow n` THEN
        MP_TAC(SPEC `n:num` INT_LT_POW2) THEN
        REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`; ARITH_RULE `n + 1 = SUC n`;
                    INT_POW] THEN
        INT_ARITH_TAC];
      ASM_REWRITE_TAC[GSYM INT_ABS_BOUNDS]]]);;

(* ------------------------------------------------------------------------- *)
(* Packing a codec into a number, and ordering.                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_codec_pos = new_definition
 `tr_tensor_diagonal_codec_pos (c:diagonal_codec) =
    @e:B->num. BIJ e (tr_tensor_diagonal_codec_idx c) {i | i < tr_tensor_diagonal_codec_len c}`;;

let tr_tensor_diagonal_codec_enc_nat = new_definition
 `tr_tensor_diagonal_codec_enc_nat (c:diagonal_codec) a =
    nsum (tr_tensor_diagonal_codec_idx c)
         (\j. if tr_tensor_diagonal_codec_val c a j then 2 EXP (tr_tensor_diagonal_codec_pos c j) else 0)`;;

let TR_TENSOR_DIAGONAL_DSL_ARITH_FIN_COMPONENTS = prove
 (`!m. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_fin m) = {x | x < m} /\
       tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_fin m) = {i | i < tr_tensor_diagonal_clog2 m} /\
       tr_tensor_diagonal_codec_val (tr_tensor_diagonal_codec_fin m) = (\x i. tr_tensor_diagonal_nat_testbit x i)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_CLOG2_EXP = prove
 (`!L. tr_tensor_diagonal_clog2 (2 EXP L) = L`,
  GEN_TAC THEN MP_TAC(SPEC `2 EXP L` TR_TENSOR_DIAGONAL_DSL_CLOG2) THEN
  REWRITE_TAC[LE_EXP; ARITH] THEN MESON_TAC[LE_ANTISYM; LE_REFL]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_CLOG2_GE = prove
 (`!L m. 2 EXP L <= m ==> L <= tr_tensor_diagonal_clog2 m`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `m:num` TR_TENSOR_DIAGONAL_DSL_CLOG2) THEN
  ASM_SMT_TAC[LE_TRANS; LE_EXP]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_POS_BIJ = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c
     ==> BIJ (tr_tensor_diagonal_codec_pos c) (tr_tensor_diagonal_codec_idx c) {i | i < tr_tensor_diagonal_codec_len c}`,
  REWRITE_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_pos; tr_tensor_diagonal_codec_len] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_POS_PROPS = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c
     ==> (!i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_codec_pos c i < tr_tensor_diagonal_codec_len c) /\
         (!i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\
                tr_tensor_diagonal_codec_pos c i = tr_tensor_diagonal_codec_pos c j ==> i = j) /\
         (!b. b < tr_tensor_diagonal_codec_len c
              ==> ?i. i IN tr_tensor_diagonal_codec_idx c /\ tr_tensor_diagonal_codec_pos c i = b)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_POS_BIJ; BIJ; INJ; SURJ]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_REINDEX = prove
 (`!(c:diagonal_codec) a.
     tr_tensor_diagonal_codec c
     ==> tr_tensor_diagonal_codec_enc_nat c a =
         nsum {i | i < tr_tensor_diagonal_codec_len c}
              (\i. if ?j. j IN tr_tensor_diagonal_codec_idx c /\ tr_tensor_diagonal_codec_pos c j = i /\
                          tr_tensor_diagonal_codec_val c a j
                   then 2 EXP i else 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_ARITH_POS_PROPS) THEN
  SUBGOAL_THEN `{i | i < tr_tensor_diagonal_codec_len c} =
                IMAGE (tr_tensor_diagonal_codec_pos c)
                  (tr_tensor_diagonal_codec_idx (c:diagonal_codec))` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_codec_enc_nat; NSUM_IMAGE; NSUM_EQ; o_THM]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_BITS = prove
 (`!(c:diagonal_codec) a.
     tr_tensor_diagonal_codec c
     ==> tr_tensor_diagonal_codec_enc_nat c a < 2 EXP tr_tensor_diagonal_codec_len c /\
         !b. tr_tensor_diagonal_nat_testbit (tr_tensor_diagonal_codec_enc_nat c a) b <=>
             ?j. j IN tr_tensor_diagonal_codec_idx c /\ tr_tensor_diagonal_codec_pos c j = b /\ tr_tensor_diagonal_codec_val c a j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_REINDEX th]) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_BIN] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_ARITH_POS_PROPS) THEN
  ASM_MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_TESTBIT = prove
 (`!(c:diagonal_codec) a i.
     tr_tensor_diagonal_codec c /\ i IN tr_tensor_diagonal_codec_idx c
     ==> (tr_tensor_diagonal_nat_testbit (tr_tensor_diagonal_codec_enc_nat c a) (tr_tensor_diagonal_codec_pos c i) <=>
          tr_tensor_diagonal_codec_val c a i)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_BITS; TR_TENSOR_DIAGONAL_DSL_ARITH_POS_PROPS]);;

let TR_TENSOR_DIAGONAL_CODEC_ENC_NAT = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c
     ==> (!a. tr_tensor_diagonal_codec_enc_nat c a < 2 EXP tr_tensor_diagonal_codec_len c) /\
         (!a b. a IN tr_tensor_diagonal_codec_dom c /\ b IN tr_tensor_diagonal_codec_dom c /\
                tr_tensor_diagonal_codec_enc_nat c a = tr_tensor_diagonal_codec_enc_nat c b ==> a = b)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_BITS; tr_tensor_diagonal_codec;
    TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_TESTBIT]);;

let tr_tensor_diagonal_codec_embed_fin = new_definition
 `tr_tensor_diagonal_codec_embed_fin (c:diagonal_codec) (m:num) =
    tr_tensor_diagonal_codec_enc_nat c`;;

let TR_TENSOR_DIAGONAL_CODEC_EMBED_FIN = prove
 (`!(c:diagonal_codec) m.
     tr_tensor_diagonal_codec c /\ 2 EXP tr_tensor_diagonal_codec_len c <= m
     ==> (!a. tr_tensor_diagonal_codec_embed_fin c m a < m) /\
         (!a b. a IN tr_tensor_diagonal_codec_dom c /\ b IN tr_tensor_diagonal_codec_dom c /\
                tr_tensor_diagonal_codec_embed_fin c m a = tr_tensor_diagonal_codec_embed_fin c m b ==> a = b) /\
         (!a. tr_tensor_diagonal_codec_embed_fin c m a = tr_tensor_diagonal_codec_enc_nat c a)`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_embed_fin; TR_TENSOR_DIAGONAL_CODEC_ENC_NAT]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_ENC_NAT = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin (2 EXP tr_tensor_diagonal_codec_len c)) w U S k
           (\s. tr_tensor_diagonal_codec_enc_nat c (x s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_DSL_ARITH_FIN_COMPONENTS; IN_ELIM_THM;
              TR_TENSOR_DIAGONAL_DSL_ARITH_CLOG2_EXP] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_POS_PROPS; TR_TENSOR_DIAGONAL_BIT_CONGR;
    TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_TESTBIT; tr_tensor_diagonal_codec_easy]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_EMBED_FIN_IFF = prove
 (`!(c:diagonal_codec) m w (U:X->bool) S k x.
     tr_tensor_diagonal_codec c /\ 2 EXP tr_tensor_diagonal_codec_len c <= m
     ==> (tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin m) w U S k
            (\s. tr_tensor_diagonal_codec_embed_fin c m (x s))
          <=> tr_tensor_diagonal_codec_easy c w U S k x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_embed_fin] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_ARITH_CLOG2_GE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_ARITH_POS_PROPS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "plt")
    (CONJUNCTS_THEN2 (LABEL_TAC "pinj") (LABEL_TAC "psurj"))) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_DSL_ARITH_FIN_COMPONENTS; IN_ELIM_THM] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `j:B` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
    EXISTS_TAC `\s:X. tr_tensor_diagonal_nat_testbit
                  (tr_tensor_diagonal_codec_enc_nat (c:diagonal_codec) (x s))
                  (tr_tensor_diagonal_codec_pos c j)` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_TESTBIT];
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `b < tr_tensor_diagonal_codec_len (c:diagonal_codec)` THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BIT_CONGR; TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_TESTBIT];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\s:X. F` THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST] THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_LT THEN
      MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `2 EXP tr_tensor_diagonal_codec_len (c:diagonal_codec)` THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_BITS; LE_EXP; ARITH] THEN ASM_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_EMBED_FIN = prove
 (`!(c:diagonal_codec) m w (U:X->bool) S k x.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x /\ 2 EXP tr_tensor_diagonal_codec_len c <= m
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin m) w U S k (\s. tr_tensor_diagonal_codec_embed_fin c m (x s))`,
  MESON_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_EMBED_FIN_IFF]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_ORDER_LT = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k l x y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x /\ tr_tensor_diagonal_codec_easy c w U S l y
     ==> tr_tensor_diagonal_bit w U S ((tr_tensor_diagonal_codec_len c + 3) * (k + l + 3))
           (\s. tr_tensor_diagonal_codec_enc_nat c (x s) < tr_tensor_diagonal_codec_enc_nat c (y s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_LT THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_BITS; TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_VAL;
    TR_TENSOR_DIAGONAL_CODEC_EASY_ENC_NAT]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_ORDER_LE = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k l x y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x /\ tr_tensor_diagonal_codec_easy c w U S l y
     ==> tr_tensor_diagonal_bit w U S ((tr_tensor_diagonal_codec_len c + 3) * (k + l + 3) + 1)
           (\s. tr_tensor_diagonal_codec_enc_nat c (x s) <= tr_tensor_diagonal_codec_enc_nat c (y s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_LE THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_ENC_BITS; TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_VAL;
    TR_TENSOR_DIAGONAL_CODEC_EASY_ENC_NAT]);;
