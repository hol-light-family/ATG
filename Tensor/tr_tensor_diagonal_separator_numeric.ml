(* ------------------------------------------------------------------------- *)
(* Fuel grades for the arithmetic of the bit-complexity DSL: the numeric     *)
(* rules hold (comparisons, sums and scalings of amounts at the next grade,  *)
(* recognizers of the codecs tr_tensor_diagonal_codec_fin k at grade one).   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_separator_graded.ml):  *)
(* - No predicate names the numeric rules: the assembly step                 *)
(*   TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP states the seven rules  *)
(*   as a conjunction (the recognizer of tr_tensor_diagonal_codec_fin k, the *)
(*   amount of an access to such a codec, sums, scalings, and the            *)
(*   comparisons <, <=, =, in this order), polymorphic in the situation type *)
(*   X: it holds at every type.                                              *)
(* - TR_TENSOR_DIAGONAL_GRADED_ACCESS_VAL and                                *)
(*   TR_TENSOR_DIAGONAL_GRADED_AMOUNT_SCALE, _ADD, _LT, _LE, _EQ are proved  *)
(*   here, after the assembly step: they cite it                             *)
(*   (Tensor/tr_tensor_diagonal_separator_graded.ml is loaded before this    *)
(*   file and cannot cite it).                                               *)
(* - TR_TENSOR_DIAGONAL_GRADED_COST assumes the validity of the budget.      *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl_arithmetic.ml";;
needs "Tensor/tr_tensor_diagonal_separator_graded.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let TR_TENSOR_DIAGONAL_GRADED_COST = prove
 (`!b n x y.
     tr_tensor_diagonal_graded_budget b /\
     (4096 <= tr_tensor_diagonal_graded_budget_fuel b n ==> x <= 32 * tr_tensor_diagonal_graded_budget_fuel b n) /\
     (4096 <= tr_tensor_diagonal_graded_budget_fuel b n ==> y <= 32 * tr_tensor_diagonal_graded_budget_fuel b n)
     ==> x * y < tr_tensor_diagonal_graded_budget_fuel b (n + 1)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `f = tr_tensor_diagonal_graded_budget_fuel b n` THEN STRIP_TAC THEN
  SUBGOAL_THEN `4096 <= f` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_tensor_diagonal_graded_budget]; ALL_TAC] THEN
  SUBGOAL_THEN `x <= 32 * f /\ y <= 32 * f` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `f EXP 4` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `(32 * f) * (32 * f)` THEN
    ASM_SIMP_TAC[LE_MULT2] THEN
    SUBGOAL_THEN `4096 * 4096 <= f * f` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NUM_RING `(32 * f) * (32 * f) = 1024 * (f * f)`;
                NUM_RING `f EXP 4 = (f * f) * (f * f)`] THEN
    ASM_SMT_TAC[LT_MULT_RCANCEL];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_POW_PRIME]]);;

(* Fuel facts and the cost bound for sources (internal).                    *)

let TR_TENSOR_DIAGONAL_GRADED_NUMERIC_FUEL = prove
 (`!(S:(X)tr_tensor_diagonal_graded_source) n.
     tr_tensor_diagonal_graded_source S
     ==> 4096 <= tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n /\
         4096 * tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n <=
         tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) (n + 1) /\
         tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0 <=
         tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n`,
  ASM_SMT_TAC[tr_tensor_diagonal_graded_source; tr_tensor_diagonal_graded_budget;
    TR_TENSOR_DIAGONAL_GRADED_BUDGET_JUMP; TR_TENSOR_DIAGONAL_GRADED_BUDGET_BASE]);;

let TR_TENSOR_DIAGONAL_GRADED_NUMERIC_COST = prove
 (`!(S:(X)tr_tensor_diagonal_graded_source) n x y.
     tr_tensor_diagonal_graded_source S /\
     x <= 32 * tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n /\
     y <= 32 * tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n
     ==> x * y <= tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) (n + 1)`,
  ASM_SIMP_TAC[LT_IMP_LE; TR_TENSOR_DIAGONAL_GRADED_COST; tr_tensor_diagonal_graded_source]);;

let TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP = prove
 (`(!b k. tr_tensor_diagonal_graded_budget b /\
          k <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b 0
          ==> tr_tensor_diagonal_graded_recognize b 1
                (tr_tensor_diagonal_codec_fin k)) /\
   (!(U:X->bool) S n k x.
      tr_tensor_diagonal_graded_source S /\
      tr_tensor_diagonal_graded_access U S n (tr_tensor_diagonal_codec_fin k) x
      ==> tr_tensor_diagonal_graded_amount U S n x) /\
   (!(U:X->bool) S n x y.
      tr_tensor_diagonal_graded_source S /\
      tr_tensor_diagonal_graded_amount U S n x /\
      tr_tensor_diagonal_graded_amount U S n y
      ==> tr_tensor_diagonal_graded_amount U S (n + 1) (\s. x s + y s)) /\
   (!(U:X->bool) S n x k.
      tr_tensor_diagonal_graded_source S /\
      tr_tensor_diagonal_graded_amount U S n x /\
      k <= 2 EXP tr_tensor_diagonal_graded_budget_fuel
                   (tr_tensor_diagonal_graded_source_b S) 0
      ==> tr_tensor_diagonal_graded_amount U S (n + 1) (\s. k * x s)) /\
   (!(U:X->bool) S n x y.
      tr_tensor_diagonal_graded_source S /\
      tr_tensor_diagonal_graded_amount U S n x /\
      tr_tensor_diagonal_graded_amount U S n y
      ==> tr_tensor_diagonal_graded_query U S (n + 1) (\s. x s < y s)) /\
   (!(U:X->bool) S n x y.
      tr_tensor_diagonal_graded_source S /\
      tr_tensor_diagonal_graded_amount U S n x /\
      tr_tensor_diagonal_graded_amount U S n y
      ==> tr_tensor_diagonal_graded_query U S (n + 1) (\s. x s <= y s)) /\
   (!(U:X->bool) S n x y.
      tr_tensor_diagonal_graded_source S /\
      tr_tensor_diagonal_graded_amount U S n x /\
      tr_tensor_diagonal_graded_amount U S n y
      ==> tr_tensor_diagonal_graded_query U S (n + 1) (\s. x s = y s))`,
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_graded_recognize] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
    EXISTS_TAC `(tr_tensor_diagonal_clog2 k + 3) * 3` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_FIN; TR_TENSOR_DIAGONAL_DSL_CLOG2;
      TR_TENSOR_DIAGONAL_GRADED_BUDGET_JUMP; tr_tensor_diagonal_graded_budget];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_graded_access; tr_tensor_diagonal_graded_amount] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `s:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:X`) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_codec_fin; tr_tensor_diagonal_codec_dom; IN_ELIM_THM] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_LEN_FIN; TR_TENSOR_DIAGONAL_DSL_CLOG2; LE_TRANS; LE_EXP];
      REWRITE_TAC[GSYM tr_tensor_diagonal_n_digits] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_VAL THEN EXISTS_TAC `k:num` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:X`) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_codec_fin; tr_tensor_diagonal_codec_dom; IN_ELIM_THM]];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_graded_amount; tr_tensor_diagonal_graded_query]
    THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP TR_TENSOR_DIAGONAL_GRADED_NUMERIC_FUEL) THEN
  ABBREV_TAC `f = tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b
    (S:(X)tr_tensor_diagonal_graded_source)) n` THEN
  ABBREV_TAC `f1 = tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b
    (S:(X)tr_tensor_diagonal_graded_source)) (n + 1)` THEN
  STRIP_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `s:X` THEN DISCH_TAC THEN TRANS_TAC LE_TRANS `2 EXP (f + 1)` THEN
     ASM_SMT_TAC[EXP_ADD; LE_EXP];
      REWRITE_TAC[GSYM tr_tensor_diagonal_n_digits] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_MONO THEN
      EXISTS_TAC `((f + 1) + 2) * (f + f + 2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_ADD THEN
        ASM_SMT_TAC[tr_tensor_diagonal_n_digits; EXP_ADD];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_NUMERIC_COST]]];
    ABBREV_TAC `f0 = tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0` THEN
    SUBGOAL_THEN `!s:X. s IN U ==> k * x s <= 2 EXP (f + f)` ASSUME_TAC THENL
     [ASM_SMT_TAC[EXP_ADD; LE_MULT2; LE_TRANS; LE_EXP]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[LE_TRANS; LE_EXP];
      REWRITE_TAC[GSYM tr_tensor_diagonal_n_digits] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_MONO THEN
      EXISTS_TAC `((f + f) + 2) * (0 + f + 3 * ((f + f) + 2))` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_N_DIGITS_MUL; tr_tensor_diagonal_n_digits;
          TR_TENSOR_DIAGONAL_N_DIGITS_CONST];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_NUMERIC_COST]]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `(f + 3) * (f + f + 3)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_LT THEN ASM_REWRITE_TAC[tr_tensor_diagonal_n_digits];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_NUMERIC_COST]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `(f + 3) * (f + f + 3) + 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_LE THEN ASM_REWRITE_TAC[tr_tensor_diagonal_n_digits];
      EXPAND_TAC "f1" THEN MATCH_MP_TAC(ARITH_RULE `x < y ==> x + 1 <= y`) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_COST; tr_tensor_diagonal_graded_source]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `(f + 2) * (f + f + 2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_N_DIGITS_EQ THEN ASM_REWRITE_TAC[tr_tensor_diagonal_n_digits];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_NUMERIC_COST]]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the assembly step: TR_TENSOR_DIAGONAL_GRADED_ACCESS_VAL   *)
(* and TR_TENSOR_DIAGONAL_GRADED_AMOUNT_SCALE, _ADD, _LT, _LE, _EQ.          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_NUMERIC_TAC i =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    CONJ TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o el i o CONJUNCTS) STRIP_ASSUME_TAC) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_AMOUNT_MONO THENL
   [EXISTS_TAC `n:num`; EXISTS_TAC `m:num`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;;

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_VAL = prove
 (`!(U:X->bool) S n k x.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_access U S n (tr_tensor_diagonal_codec_fin k) x
     ==> tr_tensor_diagonal_graded_amount U S n x`,
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP]);;

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_SCALE = prove
 (`!(U:X->bool) S n x k.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_amount U S n x /\
     k <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0
     ==> tr_tensor_diagonal_graded_amount U S (n + 1) (\s. k * x s)`,
    MP_TAC TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_ADD = prove
 (`!(U:X->bool) S n m x y.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_amount U S n x /\ tr_tensor_diagonal_graded_amount U S m y
     ==> tr_tensor_diagonal_graded_amount U S (MAX n m + 1) (\s. x s + y s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_NUMERIC_TAC 2);;

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_LT = prove
 (`!(U:X->bool) S n m x y.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_amount U S n x /\ tr_tensor_diagonal_graded_amount U S m y
     ==> tr_tensor_diagonal_graded_query U S (MAX n m + 1) (\s. x s < y s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_NUMERIC_TAC 4);;

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_LE = prove
 (`!(U:X->bool) S n m x y.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_amount U S n x /\ tr_tensor_diagonal_graded_amount U S m y
     ==> tr_tensor_diagonal_graded_query U S (MAX n m + 1) (\s. x s <= y s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_NUMERIC_TAC 5);;

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_EQ = prove
 (`!(U:X->bool) S n m x y.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_amount U S n x /\ tr_tensor_diagonal_graded_amount U S m y
     ==> tr_tensor_diagonal_graded_query U S (MAX n m + 1) (\s. x s = y s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_NUMERIC_TAC 6);;
