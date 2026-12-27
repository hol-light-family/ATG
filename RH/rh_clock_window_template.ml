(* ========================================================================= *)
(* The bit identity and the correction template. With M the idempotent bit   *)
(* matrix, D the insertion of a bit slot, E the polarized exponential and U  *)
(* the inverse fast factor at speed a, H(i,j) is the coefficient at i bit    *)
(* slots of (D^j U) E and f(i,j) = H(i,j) M. The Pascal recurrences          *)
(* H(i+1,j) = H(i,j+1) + f(i,j) and f(i+1,j) = f(i,j+1) + f(i,j) express M   *)
(* = f(0,0) through slow coefficients and the fast coefficients [U]_i,       *)
(* [U]_i M with k <= i < 2k, which are good by RH/rh_clock_window_span.ml;   *)
(* the representation gives the correction template                          *)
(* (RH_CLOCK_WINDOW_HAS_TEMPLATE).                                           *)
(*                                                                           *)
(* Encoding (RH/rh_clock_window_span.ml and the files it loads). The         *)
(* template condition is rh_clock_window_has_template c t B a b m k rty of   *)
(* RH/rh_clock_window_definitions.ml, polymorphic in the ring type R with    *)
(* the phantom argument rty:R->bool; the theorem holds for every rty. The    *)
(* cells are a finite cell set c:C->bool and the span condition is asked     *)
(* for cells in c. The statement has the form of the template hypothesis of  *)
(* RH_CLOCK_FORMULA_OF_TEMPLATE (RH/rh_clock_formula_assemble.ml).           *)
(*  - The families H(i,j) and f(i,j) are the functions                       *)
(*    rh_clock_window_problem_h c t a i j and                                *)
(*    rh_clock_window_problem_f c t a i j of the ring and the letters        *)
(*    (families as in RH/rh_clock_window_span.ml); the iterate D^j is        *)
(*    ITER j. The lemmas on them: RH_CLOCK_WINDOW_TEMPLATE_H_STEP, _F_STEP,  *)
(*    _H_DIAG, _F_AXIS, _H_ZERO (the Pascal recurrences), _GOOD_F_ZERO,      *)
(*    _GOOD_SLOW, _GOOD_F_RIGHT, _GOOD_F_LEFT, _GOOD_F, _GOOD_BIT (good      *)
(*    representations).                                                      *)
(*  - The template proof meets letter assignments given on the alphabet      *)
(*    only (rh_clock_window_has_template); it extends them by the zero       *)
(*    matrix to the tests of RH/rh_clock_window_span.ml, whose term values   *)
(*    agree since coefficients at a multiset only involve its letters.       *)
(*                                                                           *)
(* Priority: prioritize_real (times and speeds); naturals are typed.         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_window_definitions.ml";;
needs "RH/rh_clock_window_span.ml";;
needs "RH/rh_clock_window_counting.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Pascal families.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_problem_h = new_definition
 `rh_clock_window_problem_h (c:C->bool) (t:C->real) (a:real) (i:num) (j:num)
                            (r:R sring) (TT:rh_clock_letter->C->C->R) =
    rh_clock_window_series_coeff
      (rh_clock_window_mset_replicate i rh_clock_letter_bit)
      (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
         (ITER j (rh_clock_window_series_d rh_clock_letter_bit)
               (rh_clock_window_fast r c t a TT))
         (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT))`;;

let rh_clock_window_problem_f = new_definition
 `rh_clock_window_problem_f (c:C->bool) (t:C->real) (a:real) (i:num) (j:num)
                            (r:R sring) (TT:rh_clock_letter->C->C->R) =
    rh_clock_matrix_mul r c (rh_clock_window_problem_h c t a i j r TT)
                            (TT rh_clock_letter_bit)`;;

(* ------------------------------------------------------------------------- *)
(* The Pascal recurrences.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_TEMPLATE_H_IN = prove
 (`!(c:C->bool) t a i j (r:R sring) TT.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_problem_h c t a i j r TT IN rh_clock_matrix r c /\
            rh_clock_window_problem_f c t a i j r TT IN rh_clock_matrix r c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_window_problem_f; RH_CLOCK_MATRIX_OPS_IN; rh_clock_window_problem_h] THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_IN; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_SERIES; SRING_MUL; RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    RH_CLOCK_WINDOW_SPAN_ITER_D_IN]);;

let RH_CLOCK_WINDOW_TEMPLATE_H_STEP = prove
 (`!(c:C->bool) t a i j (r:R sring) TT.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
               rh_clock_matrix_mul r c (TT y) (TT x))
        ==> rh_clock_window_problem_h c t a (i + 1) j r TT =
            rh_clock_matrix_add r c (rh_clock_window_problem_h c t a i (j + 1) r TT)
                                    (rh_clock_window_problem_f c t a i j r TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[rh_clock_window_problem_h; rh_clock_window_problem_f; GSYM ADD1;
    RH_CLOCK_WINDOW_SPAN_REPLICATE_CLAUSES; GSYM RH_CLOCK_WINDOW_SERIES_COEFF_D;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_SERIES] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_D_MUL; RH_CLOCK_WINDOW_SERIES_D_EXPO; RH_CLOCK_MATRIX_SRING;
    RH_CLOCK_WINDOW_SERIES_MUL_ASSOC; RH_CLOCK_WINDOW_SERIES_CLOSED; RH_CLOCK_WINDOW_SERIES_OPS_IN;
    RH_CLOCK_WINDOW_SERIES_COEFF_ADD; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_SERIES_COEFF_MUL_CONST; ITER; RH_CLOCK_WINDOW_SPAN_ITER_D_IN;
      RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA]);;

let RH_CLOCK_WINDOW_TEMPLATE_ALG = prove
 (`!(R:A sring) x y M.
        x IN sring_carrier R /\ y IN sring_carrier R /\ M IN sring_carrier R /\
        sring_mul R M M = M
        ==> sring_mul R (sring_add R x (sring_mul R y M)) M =
            sring_add R (sring_mul R x M) (sring_mul R y M) /\
            sring_mul R (sring_add R x (sring_mul R y M))
                        (sring_add R (sring_1 R) (sring_neg R M)) =
            sring_mul R x (sring_add R (sring_1 R) (sring_neg R M))`,
  ASM_SMT_TAC[SRING_ADD_RDISTRIB; SRING_MUL; SRING_MUL_ASSOC; SRING_ADD_LDISTRIB; SRING_1;
    SRING_NEG; SRING_MUL_RID; SRING_MUL_RNEG; SRING_ADD_RNEG; SRING_ADD; SRING_ADD_RZERO]);;

let RH_CLOCK_WINDOW_TEMPLATE_ALG_AXIS = prove
 (`!(R:A sring) x y M.
        x IN sring_carrier R /\ y IN sring_carrier R /\ M IN sring_carrier R /\
        sring_mul R x (sring_add R (sring_1 R) (sring_neg R M)) =
        sring_mul R y (sring_add R (sring_1 R) (sring_neg R M))
        ==> sring_mul R x M =
            sring_add R x (sring_neg R (sring_add R y (sring_neg R (sring_mul R y M))))`,
  ASM_SMT_TAC[SRING_ADD_LDISTRIB; SRING_1; SRING_NEG; SRING_MUL_RID; SRING_MUL_RNEG; SRING_NEG_ADD;
    SRING_MUL; SRING_NEG_NEG; SRING_ADD_ASSOC; SRING_ADD_RNEG; SRING_ADD_LZERO]);;

let RH_CLOCK_WINDOW_TEMPLATE_ALG_SUB = prove
 (`!(R:A sring) x y z.
        x IN sring_carrier R /\ y IN sring_carrier R /\ z IN sring_carrier R /\
        x = sring_add R y z
        ==> y = sring_add R x (sring_neg R z) /\
            z = sring_add R x (sring_neg R y)`,
  ASM_SMT_TAC[SRING_ADD_ASSOC; SRING_NEG; SRING_ADD_RNEG; SRING_ADD_RZERO; SRING_ADD_SYM]);;

let RH_CLOCK_WINDOW_TEMPLATE_TO_SRING_ALL_TAC =
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM(MATCH_MP RH_CLOCK_MATRIX_SRING
    (ASSUME `FINITE (c:C->bool)`))]);;

let RH_CLOCK_WINDOW_TEMPLATE_F_STEP = prove
 (`!(c:C->bool) t a i j (r:R sring) TT.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
               rh_clock_matrix_mul r c (TT y) (TT x)) /\
        rh_clock_matrix_mul r c (TT rh_clock_letter_bit) (TT rh_clock_letter_bit) =
        TT rh_clock_letter_bit
        ==> rh_clock_window_problem_f c t a (i + 1) j r TT =
            rh_clock_matrix_add r c (rh_clock_window_problem_f c t a i (j + 1) r TT)
                                    (rh_clock_window_problem_f c t a i j r TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [rh_clock_window_problem_f] THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_TEMPLATE_H_STEP; rh_clock_window_problem_f] THEN
  MP_TAC(ISPECL [`c:C->bool`; `t:C->real`; `a:real`; `i:num`; `j + 1`; `r:R sring`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  RH_CLOCK_WINDOW_TEMPLATE_TO_SRING_ALL_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_TEMPLATE_ALG]);;

let RH_CLOCK_WINDOW_TEMPLATE_H_DIAG = prove
 (`!(c:C->bool) t a (r:R sring) TT.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
               rh_clock_matrix_mul r c (TT y) (TT x)) /\
        rh_clock_matrix_mul r c (TT rh_clock_letter_bit) (TT rh_clock_letter_bit) =
        TT rh_clock_letter_bit
        ==> !i j. rh_clock_matrix_mul r c (rh_clock_window_problem_h c t a i j r TT)
                    (rh_clock_matrix_add r c (rh_clock_matrix_one r c)
                       (rh_clock_matrix_neg r c (TT rh_clock_letter_bit))) =
                  rh_clock_matrix_mul r c
                    (rh_clock_window_problem_h c t a 0 (i + j) r TT)
                    (rh_clock_matrix_add r c (rh_clock_matrix_one r c)
                       (rh_clock_matrix_neg r c (TT rh_clock_letter_bit)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN ASM_SIMP_TAC[ADD1; RH_CLOCK_WINDOW_TEMPLATE_H_STEP] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j + 1`) THEN
  REWRITE_TAC[ARITH_RULE `i + (j + 1) = (i + 1) + j`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rh_clock_window_problem_f] THEN
  MP_TAC(ISPECL [`c:C->bool`; `t:C->real`; `a:real`; `i:num`; `j + 1`; `r:R sring`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  RH_CLOCK_WINDOW_TEMPLATE_TO_SRING_ALL_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_TEMPLATE_ALG]);;

let RH_CLOCK_WINDOW_TEMPLATE_F_AXIS = prove
 (`!(c:C->bool) t a i (r:R sring) TT.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
               rh_clock_matrix_mul r c (TT y) (TT x)) /\
        rh_clock_matrix_mul r c (TT rh_clock_letter_bit) (TT rh_clock_letter_bit) =
        TT rh_clock_letter_bit
        ==> rh_clock_window_problem_f c t a i 0 r TT =
            rh_clock_matrix_add r c (rh_clock_window_problem_h c t a i 0 r TT)
              (rh_clock_matrix_neg r c
                 (rh_clock_matrix_add r c (rh_clock_window_problem_h c t a 0 i r TT)
                    (rh_clock_matrix_neg r c
                       (rh_clock_window_problem_f c t a 0 i r TT))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_TEMPLATE_H_DIAG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `0`]) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_clock_window_problem_f] THEN
  MP_TAC(ISPECL [`c:C->bool`; `t:C->real`; `a:real`; `i:num`; `0`; `r:R sring`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  MP_TAC(ISPECL [`c:C->bool`; `t:C->real`; `a:real`; `0`; `i:num`; `r:R sring`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  RH_CLOCK_WINDOW_TEMPLATE_TO_SRING_ALL_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_TEMPLATE_ALG_AXIS THEN ASM_REWRITE_TAC[]);;

let RH_CLOCK_WINDOW_TEMPLATE_H_ZERO = prove
 (`!(c:C->bool) t a j (r:R sring) TT.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_problem_h c t a 0 j r TT =
            rh_clock_window_series_coeff
              (rh_clock_window_mset_replicate j rh_clock_letter_bit)
              (rh_clock_window_fast r c t a TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_clock_window_problem_h; RH_CLOCK_WINDOW_SPAN_REPLICATE_CLAUSES;
    CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC_ALL RH_CLOCK_WINDOW_SERIES)))));
    RH_CLOCK_WINDOW_SPAN_ITER_D_IN; RH_CLOCK_WINDOW_SPAN_SERIES_IN; RH_CLOCK_WINDOW_SERIES_CLOSED;
    RH_CLOCK_WINDOW_SPAN_IN_SRING; RH_CLOCK_WINDOW_SERIES_COEFF_MUL_EMPTY;
    RH_CLOCK_WINDOW_SERIES_COEFF_EMPTY_ITERATE_D; RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_EMPTY] THEN
  MATCH_MP_TAC SRING_MUL_RID THEN
  RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_COEFF_IN; RH_CLOCK_WINDOW_MULTISET_CLAUSES]);;

let RH_CLOCK_WINDOW_TEMPLATE_F_ZERO = prove
 (`!(c:C->bool) t a (r:R sring) TT.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_problem_f c t a 0 0 r TT = TT rh_clock_letter_bit`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_clock_window_problem_f; RH_CLOCK_WINDOW_TEMPLATE_H_ZERO;
               RH_CLOCK_WINDOW_SPAN_REPLICATE_CLAUSES; RH_CLOCK_WINDOW_COEFF_FAST_EMPTY] THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN MATCH_MP_TAC SRING_MUL_LID THEN
  RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC THEN ASM_REWRITE_TAC[]);;

let RH_CLOCK_WINDOW_TEMPLATE_TEST = prove
 (`!(r:R sring) (c:C->bool) t a b m B TT gr.
        rh_clock_window_problem_test r c t a b m B TT gr
        ==> (!x. TT x IN rh_clock_matrix r c) /\
            (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
                   rh_clock_matrix_mul r c (TT y) (TT x)) /\
            rh_clock_matrix_mul r c (TT rh_clock_letter_bit)
              (TT rh_clock_letter_bit) = TT rh_clock_letter_bit`,
  ASM_SMT_TAC[rh_clock_window_problem_test; rh_clock_window_test]);;

(* ------------------------------------------------------------------------- *)
(* Good representations.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_TEMPLATE_PROBLEM = prove
 (`!(c:C->bool) t a b B m k terms.
        rh_clock_window_problem c t a b B m k terms
        ==> FINITE c /\ &0 < a /\ a <= b /\ 0 < m /\ 0 < k`,
  ASM_SMT_TAC[rh_clock_window_problem]);;

let RH_CLOCK_WINDOW_TEMPLATE_ERR_RIGHT = prove
 (`!(r:R sring) (c:C->bool) t a m k gr y.
        FINITE c /\ rh_clock_pot r c gr /\ y IN gr (2 * k) 0 /\
        y IN rh_clock_window_slope r c rh_clock_window_side_slow t a (2 * k)
        ==> y IN rh_clock_window_problem_err r c t a m k gr`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_window_problem_err; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`rh_clock_matrix_zero (r:R sring) (c:C->bool)`; `y:C->C->R`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_clock_pot]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:C->C->R) IN rh_clock_matrix r c` MP_TAC THENL
   [RH_CLOCK_WINDOW_SPAN_POT_TAC `2 * k` `0`; ALL_TAC] THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN SIMP_TAC[SRING_ADD_LZERO]);;

let RH_CLOCK_WINDOW_TEMPLATE_GOOD_F_ZERO = prove
 (`!(c:C->bool) t a b B m k terms j.
        rh_clock_window_problem c t a b B m k terms /\ k <= j /\ j < 2 * k
        ==> rh_clock_window_problem_good c t a b B m k terms (3 * k)
              (rh_clock_window_problem_f c t a 0 j
                 :R sring->(rh_clock_letter->C->C->R)->C->C->R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_TEMPLATE_PROBLEM) THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                 rh_clock_matrix_mul r c
                   (rh_clock_window_series_coeff
                      (rh_clock_window_mset_replicate j rh_clock_letter_bit)
                      (rh_clock_window_fast r c t a TT))
                   (rh_clock_window_problem_tail_bit c T r TT)` THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_PROBLEM_GOOD_FAST; RH_CLOCK_WINDOW_TEMPLATE_TEST;
    rh_clock_window_problem_tail_bit; rh_clock_window_problem_f;
    RH_CLOCK_WINDOW_TEMPLATE_H_ZERO]);;

let RH_CLOCK_WINDOW_TEMPLATE_GOOD_H_ZERO = prove
 (`!(c:C->bool) t a b B m k terms j.
        rh_clock_window_problem c t a b B m k terms /\ k <= j /\ j < 2 * k
        ==> rh_clock_window_problem_good c t a b B m k terms (3 * k)
              (rh_clock_window_problem_h c t a 0 j
                 :R sring->(rh_clock_letter->C->C->R)->C->C->R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_TEMPLATE_PROBLEM) THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                 rh_clock_matrix_mul r c
                   (rh_clock_window_series_coeff
                      (rh_clock_window_mset_replicate j rh_clock_letter_bit)
                      (rh_clock_window_fast r c t a TT))
                   (rh_clock_window_problem_tail_bit c F r TT)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_FAST THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_TEMPLATE_TEST) THEN
    ASM_SIMP_TAC[rh_clock_window_problem_tail_bit; RH_CLOCK_WINDOW_TEMPLATE_H_ZERO] THEN
    RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN MATCH_MP_TAC SRING_MUL_RID THEN
    RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_COEFF_IN; RH_CLOCK_WINDOW_MULTISET_CLAUSES]]);;

let RH_CLOCK_WINDOW_TEMPLATE_SLOW_GRADE = prove
 (`!(r:R sring) (c:C->bool) t a b m B TT gr chunk lo mid hi pool u j.
        FINITE c /\ rh_clock_pot r c gr /\
        rh_clock_window_test r c t a b m B TT gr chunk lo mid hi pool /\
        (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_series_coeff
              (rh_clock_window_mset_replicate j rh_clock_letter_bit)
              (rh_clock_window_slow_factor r c t u TT) IN gr j 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `rh_clock_letters B`;
                 `gr:num->num->(C->C->R)->bool`; `\s:rh_clock_letter->num. 0`;
                 `t:C->real`; `u:real`; `TT:rh_clock_letter->C->C->R`]
    RH_CLOCK_WINDOW_SCORED_SLOW_FACTOR) THEN
  ASM_REWRITE_TAC[RH_CLOCK_WINDOW_SCORE_HOM_ZERO] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_TEST_SCORED; rh_clock_window_scored;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_SPAN_REPLICATE; rh_clock_window_path_grade;
    rh_clock_letters]);;

let RH_CLOCK_WINDOW_TEMPLATE_GOOD_SLOW = prove
 (`!(c:C->bool) t a b B m k terms i n.
        rh_clock_window_problem c t a b B m k terms /\ k <= i /\ i < 2 * k
        ==> rh_clock_window_problem_good c t a b B m k terms n
              (rh_clock_window_problem_h c t a i 0
                 :R sring->(rh_clock_letter->C->C->R)->C->C->R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_TEMPLATE_PROBLEM) THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_OF_ERR THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_window_problem_test] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_clock_window_problem_h c t a i 0 r TT =
    rh_clock_window_series_coeff (rh_clock_window_mset_replicate i rh_clock_letter_bit)
      (rh_clock_window_slow_factor r c t a (TT:rh_clock_letter->C->C->R))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_clock_window_problem_h; rh_clock_window_slow_factor; ITER];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_TEMPLATE_ERR_RIGHT THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `2 * k`; `0`; `0`] o CONJUNCT1 o CONJUNCT2 o
                GEN_REWRITE_RULE I [rh_clock_pot]) THEN
    REWRITE_TAC[SUBSET; LE_REFL] THEN ANTS_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[RH_CLOCK_WINDOW_TEMPLATE_SLOW_GRADE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_ON_SIDE_SLOW_FACTOR) THEN
  ASM_REWRITE_TAC[rh_clock_window_on_side; rh_clock_window_series_graded] THEN
  DISCH_THEN(MP_TAC o SPEC `rh_clock_window_mset_replicate i rh_clock_letter_bit`) THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_SPAN_REPLICATE;
              ADD_CLAUSES] THEN
  ABBREV_TAC
   `M = rh_clock_window_series_coeff (rh_clock_window_mset_replicate i rh_clock_letter_bit)
          (rh_clock_window_slow_factor r c t a (TT:rh_clock_letter->C->C->R))` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[rh_clock_window_slope; IN_ELIM_THM]) THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[rh_clock_window_slope; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `rh_clock_window_side_slow`; `t:C->real`;
                 `a:real`; `i:num`; `M:C->C->R`; `x:C`; `y:C`]
    RH_CLOCK_WINDOW_ALLOWS_OF_MEM_SLOPE) THEN
  ASM_REWRITE_TAC[rh_clock_window_side_possible; rh_clock_window_side_allows] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN DISJ1_TAC THEN
  TRANS_TAC REAL_LTE_TRANS `&i * a` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let RH_CLOCK_WINDOW_TEMPLATE_F_STEP_SUB = prove
 (`!(c:C->bool) t a i j (r:R sring) TT.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
               rh_clock_matrix_mul r c (TT y) (TT x)) /\
        rh_clock_matrix_mul r c (TT rh_clock_letter_bit) (TT rh_clock_letter_bit) =
        TT rh_clock_letter_bit
        ==> rh_clock_window_problem_f c t a i (j + 1) r TT =
            rh_clock_matrix_add r c (rh_clock_window_problem_f c t a (i + 1) j r TT)
              (rh_clock_matrix_neg r c (rh_clock_window_problem_f c t a i j r TT)) /\
            rh_clock_window_problem_f c t a i j r TT =
            rh_clock_matrix_add r c (rh_clock_window_problem_f c t a (i + 1) j r TT)
              (rh_clock_matrix_neg r c (rh_clock_window_problem_f c t a i (j + 1) r TT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C->bool`; `t:C->real`; `a:real`; `i + 1`; `j:num`; `r:R sring`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  MP_TAC(ISPECL [`c:C->bool`; `t:C->real`; `a:real`; `i:num`; `j + 1`; `r:R sring`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_TEMPLATE_H_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_TEMPLATE_F_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  RH_CLOCK_WINDOW_TEMPLATE_TO_SRING_ALL_TAC THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_ALG_SUB]);;

let RH_CLOCK_WINDOW_TEMPLATE_GOOD_F_RIGHT = prove
 (`!(c:C->bool) t a b B m k terms.
        rh_clock_window_problem c t a b B m k terms
        ==> !i j. k <= j /\ i + j < 2 * k
                  ==> rh_clock_window_problem_good c t a b B m k terms (3 * k + i)
                        (rh_clock_window_problem_f c t a i j
                           :R sring->(rh_clock_letter->C->C->R)->C->C->R)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_TEMPLATE_PROBLEM) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[ADD_CLAUSES; RH_CLOCK_WINDOW_TEMPLATE_GOOD_F_ZERO];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                 rh_clock_matrix_add r c
                   (rh_clock_window_problem_f c t a i (j + 1) r TT)
                   (rh_clock_window_problem_f c t a i j r TT)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `3 * k + SUC i = (3 * k + i) + 1`] THEN
    MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_TEST; RH_CLOCK_WINDOW_TEMPLATE_F_STEP]]);;

let RH_CLOCK_WINDOW_TEMPLATE_GOOD_F_LEFT = prove
 (`!(c:C->bool) t a b B m k terms.
        rh_clock_window_problem c t a b B m k terms
        ==> !j i. k <= i /\ i + j < 2 * k
                  ==> rh_clock_window_problem_good c t a b B m k terms (3 * k + 2 + j)
                        (rh_clock_window_problem_f c t a i j
                           :R sring->(rh_clock_letter->C->C->R)->C->C->R)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_TEMPLATE_PROBLEM) THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
    EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  rh_clock_matrix_add r c
                    (rh_clock_window_problem_h c t a i 0 r TT)
                    (rh_clock_matrix_neg r c
                       (rh_clock_matrix_add r c
                          (rh_clock_window_problem_h c t a 0 i r TT)
                          (rh_clock_matrix_neg r c
                             (rh_clock_window_problem_f c t a 0 i r TT))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `3 * k + 2 + 0 = (3 * k + 1) + 1`] THEN
      MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_GOOD_SLOW];
        MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
        ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_GOOD_H_ZERO; RH_CLOCK_WINDOW_TEMPLATE_GOOD_F_ZERO]];
      ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_TEST; RH_CLOCK_WINDOW_TEMPLATE_F_AXIS]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                 rh_clock_matrix_add r c
                   (rh_clock_window_problem_f c t a (i + 1) j r TT)
                   (rh_clock_matrix_neg r c (rh_clock_window_problem_f c t a i j r TT))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `3 * k + 2 + SUC j = (3 * k + 2 + j) + 1`] THEN
    MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_TEST; RH_CLOCK_WINDOW_TEMPLATE_F_STEP_SUB]]);;

let RH_CLOCK_WINDOW_TEMPLATE_GOOD_F = prove
 (`!(c:C->bool) t a b B m k terms.
        rh_clock_window_problem c t a b B m k terms
        ==> !n i j. i + j + n + 1 = 2 * k
                    ==> rh_clock_window_problem_good c t a b B m k terms (6 * k + n)
                          (rh_clock_window_problem_f c t a i j
                             :R sring->(rh_clock_letter->C->C->R)->C->C->R)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_TEMPLATE_PROBLEM) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_PROBLEM_GOOD_MONO; RH_CLOCK_WINDOW_TEMPLATE_GOOD_F_LEFT;
      RH_CLOCK_WINDOW_TEMPLATE_GOOD_F_RIGHT];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                 rh_clock_matrix_add r c
                   (rh_clock_window_problem_f c t a (i + 1) j r TT)
                   (rh_clock_matrix_neg r c
                      (rh_clock_window_problem_f c t a i (j + 1) r TT))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `6 * k + SUC n = (6 * k + n) + 1`] THEN
    MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_TEST; RH_CLOCK_WINDOW_TEMPLATE_F_STEP_SUB]]);;

let RH_CLOCK_WINDOW_TEMPLATE_GOOD_BIT = prove
 (`!(c:C->bool) t a b B m k terms.
        rh_clock_window_problem c t a b B m k terms
        ==> rh_clock_window_problem_good c t a b B m k terms (12 * k)
              (\(r:R sring) (TT:rh_clock_letter->C->C->R). TT rh_clock_letter_bit)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_TEMPLATE_PROBLEM) THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC `rh_clock_window_problem_f c t a 0 0
                :R sring->(rh_clock_letter->C->C->R)->C->C->R` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_MONO THEN
    EXISTS_TAC `6 * k + (2 * k - 1)` THEN ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_GOOD_F];
    ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_TEST; RH_CLOCK_WINDOW_TEMPLATE_F_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Extension of letter assignments by the zero matrix.                       *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_TEMPLATE_LETTERS = prove
 (`!B. rh_clock_letter_bit IN rh_clock_letters B /\
       (!j. j < B ==> rh_clock_letter_low j IN rh_clock_letters B /\
                      rh_clock_letter_pad j IN rh_clock_letters B)`,
  REWRITE_TAC[rh_clock_letters; IN_INSERT; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]);;

let RH_CLOCK_WINDOW_TEMPLATE_TEST_AGREE = prove
 (`!(r:R sring) (c:C->bool) t a b m B TT TT' gr chunk lo mid hi pool.
        (!x. x IN rh_clock_letters B ==> TT' x = TT x) /\
        rh_clock_window_test r c t a b m B TT gr chunk lo mid hi pool
        ==> rh_clock_window_test r c t a b m B TT' gr chunk lo mid hi pool`,
  ASM_SMT_TAC[rh_clock_window_test; RH_CLOCK_WINDOW_TEMPLATE_LETTERS]);;

let RH_CLOCK_WINDOW_TEMPLATE_AGREE = prove
 (`!(r:R sring) (c:C->bool) t a b B TT TT' e.
        (!x. x IN rh_clock_letters B ==> TT x = TT' x) /\ rh_clock_window_term B e
        ==> rh_clock_window_term_eval r c t a b TT e =
            rh_clock_window_term_eval r c t a b TT' e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_term] THEN STRIP_TAC THEN
  MP_TAC(SPEC `B:num` RH_CLOCK_WINDOW_TEMPLATE_LETTERS) THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_window_term_eval] THEN
  ABBREV_TAC `x0 = rh_clock_letter_pad (rh_clock_window_term_pad e)` THEN
  SUBGOAL_THEN `x0 IN rh_clock_letters B` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`; `b:real`;
                 `rh_clock_letters B`; `TT:rh_clock_letter->C->C->R`;
                 `TT':rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_CREDIT_AGREE_WINDOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(TT:rh_clock_letter->C->C->R) rh_clock_letter_bit = TT' rh_clock_letter_bit`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN BINOP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[rh_clock_window_series_coeff; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
      RH_CLOCK_WINDOW_SPAN_REPLICATE]] THEN
  REWRITE_TAC[rh_clock_window_series_coeff] THEN
  SUBGOAL_THEN
   `!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN rh_clock_letters B)
        ==> rh_clock_window_insert_window (r:R sring) (c:C->bool) t a b
              (TT:rh_clock_letter->C->C->R) x0 s =
            rh_clock_window_insert_window r c t a b TT' x0 s`
  (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[rh_clock_window_insert_window; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `(TT:rh_clock_letter->C->C->R) x0 = TT' x0` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rh_clock_window_mark; RH_CLOCK_WINDOW_SERIES; sring_sub] THEN
  rh_clock_window_credit_agree_tac);;

let RH_CLOCK_WINDOW_TEMPLATE_ZERO_MUL = prove
 (`!(r:R sring) (c:C->bool) y.
        FINITE c /\ y IN rh_clock_matrix r c
        ==> rh_clock_matrix_mul r c (rh_clock_matrix_zero r c) y =
            rh_clock_matrix_zero r c /\
            rh_clock_matrix_mul r c y (rh_clock_matrix_zero r c) =
            rh_clock_matrix_zero r c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RH_CLOCK_WINDOW_TEMPLATE_TO_SRING_ALL_TAC THEN
  ASM_SIMP_TAC[SRING_MUL_LZERO; SRING_MUL_RZERO]);;

let RH_CLOCK_WINDOW_TEMPLATE_ZERO_EXTEND = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) TT TR pool.
        FINITE c /\ pool SUBSET rh_clock_matrix r c /\
        (!x y. x IN pool /\ y IN pool
               ==> rh_clock_matrix_mul r c x y = rh_clock_matrix_mul r c y x) /\
        (!x. x IN X ==> TT x IN pool) /\
        (!l. TR l = if l IN X then TT l else rh_clock_matrix_zero r c)
        ==> (!l. l IN X ==> TR l = TT l) /\
            (!l. TR l IN rh_clock_matrix r c) /\
            (!l l'. rh_clock_matrix_mul r c (TR l) (TR l') =
                    rh_clock_matrix_mul r c (TR l') (TR l))`,
  ASM_SMT_TAC[RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_WINDOW_TEMPLATE_ZERO_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Existence of the single-window correction template.                       *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_HAS_TEMPLATE = prove
 (`!(rty:R->bool) (c:C->bool) (t:C->real) a b B m k.
        FINITE c /\ 0 < m /\ 0 < B /\ k = 4 * m * B /\
        &0 < a /\ a <= b /\
        (!i j. i IN c /\ j IN c ==> t i - t j < &2 * &m * &B * b)
        ==> rh_clock_window_has_template c t B a b m k rty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(B:num) <= m * B` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `B = 1 * B`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < k /\ B <= 2 * k /\ 2 * (2 * m * B) = k` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `k = 4 * m * B` THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_EXISTS_TERM_FINSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `terms:rh_clock_window_term->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_clock_window_problem (c:C->bool) t a b B m k terms` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_problem; REAL_OF_NUM_MUL; REAL_MUL_AC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_TEMPLATE_GOOD_BIT) THEN
  ASM_REWRITE_TAC[rh_clock_window_problem_good] THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:rh_clock_window_term->int`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bit"))) THEN
  REWRITE_TAC[rh_clock_window_has_template] THEN
  MAP_EVERY EXISTS_TAC [`terms:rh_clock_window_term->bool`;
                        `cf:rh_clock_window_term->int`] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rh_clock_criterion] THEN
  X_GEN_TAC `gr:num->num->(C->C->R)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `chunk:num` (X_CHOOSE_THEN `lo:C->C->R` (X_CHOOSE_THEN `mid:C->C->R`
      (X_CHOOSE_THEN `hi:C->C->R` (X_CHOOSE_TAC `pool:(C->C->R)->bool`)))))) THEN
  ABBREV_TAC `TR = \l. if l IN rh_clock_letters B then (TT:rh_clock_letter->C->C->R) l
                       else rh_clock_matrix_zero (r:R sring) (c:C->bool)` THEN
  SUBGOAL_THEN
   `pool SUBSET rh_clock_matrix (r:R sring) (c:C->bool) /\
    (!x y. x IN pool /\ y IN pool
           ==> rh_clock_matrix_mul r c x y = rh_clock_matrix_mul r c y x) /\
    (!x. x IN rh_clock_letters B ==> (TT:rh_clock_letter->C->C->R) x IN pool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_test];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `rh_clock_letters B`;
                 `TT:rh_clock_letter->C->C->R`; `TR:rh_clock_letter->C->C->R`;
                 `pool:(C->C->R)->bool`] RH_CLOCK_WINDOW_TEMPLATE_ZERO_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "TR" THEN REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `rh_clock_window_problem_test r c t a b m B
                  (TR:rh_clock_letter->C->C->R) gr` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_clock_window_problem_test] THEN
    MAP_EVERY EXISTS_TAC [`chunk:num`; `lo:C->C->R`; `mid:C->C->R`; `hi:C->C->R`;
                          `pool:(C->C->R)->bool`] THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_TEMPLATE_TEST_AGREE];
    ALL_TAC] THEN
  REMOVE_THEN "bit" (MP_TAC o SPECL [`r:R sring`; `TR:rh_clock_letter->C->C->R`;
                                     `gr:num->num->(C->C->R)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_TEMPLATE_LETTERS] THEN
  SUBGOAL_THEN
   `sring_sum (rh_clock_matrix_sring r c) terms
      (\e. rh_clock_matrix_smul r c (sring_of_int r (cf e))
             (rh_clock_window_term_eval r c t a b (TR:rh_clock_letter->C->C->R) e)) =
    sring_sum (rh_clock_matrix_sring r c) terms
      (\e. rh_clock_matrix_smul r c (sring_of_int r (cf e))
             (rh_clock_window_term_eval r c t a b TT e))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SRING_SUM_EQ; RH_CLOCK_WINDOW_TEMPLATE_AGREE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_window_problem_err; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_ALLOWS_OF_MEM_SLOPE; rh_clock_window_side_allows]);;
