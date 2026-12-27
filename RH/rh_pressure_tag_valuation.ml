(* ========================================================================= *)
(* Legendre estimates for local comparison, the bounds on the logarithmic    *)
(* charges used in mask exchange. A nonarchimedean absolute value with       *)
(* |p| < 1 is determined on the naturals by its value at p                   *)
(* (RH_LOCAL_DATA_AV_NAT_CAST); the Legendre defect j / (p - 1) - v_p(j!)    *)
(* (rh_local_data_defect p j) is nonnegative and sublinear                   *)
(* (RH_LOCAL_DATA_DEFECT_NONNEG, _DEFECT_LE); the charges of pi, s and of    *)
(* the exponential coefficients pi^j / j! follow (RH_LOCAL_DATA_LOG_PI,      *)
(* _LOG_S, _LOG_COEFF).                                                      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_data.ml for the local data).                 *)
(*  - The field is a ring k:B ring with field k; an absolute value is        *)
(*    absolute_value k v, a nonarchimedean one                               *)
(*    nonarchimedean_absolute_value k v (ANT/dedekind_absolute.ml); n as an  *)
(*    element of k is ring_of_num k n. The p-adic valuation of n is          *)
(*    index p n (Library/prime.ml); that p is prime is the hypothesis        *)
(*    prime p.                                                               *)
(*  - The local data are D:(A,B)rh_local_data with                           *)
(*    rh_local_data_valid r k p D.                                           *)
(*  - log 0 is unspecified in HOL: RH_LOCAL_DATA_LOG_PI and                  *)
(*    RH_LOCAL_DATA_LOG_S assume ring_char k = 0, so that pi, s and p are    *)
(*    nonzero in k.                                                          *)
(*  - RH_LOCAL_DATA_AV_NAT_CAST_OF_NOT_DVD only needs that k is a field:     *)
(*    field k.                                                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
needs "RH/rh_pressure_tag_data.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Restriction of a hot absolute value to the naturals.                      *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_AV_ONE_ADD = prove
 (`!(k:B ring) v q t.
        ~(ring_1 k = ring_0 k) /\ nonarchimedean_absolute_value k v /\
        v (ring_of_num k q) < &1
        ==> v (ring_of_num k (q * t + 1)) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
  SUBGOAL_THEN `(v:B->real) (ring_1 k) = &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_1]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
  ASM_SIMP_TAC[RING_1; RING_OF_NUM; RING_OF_NUM_MUL; ABSOLUTE_VALUE_MUL] THEN
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM; ABSOLUTE_VALUE_POS; RING_OF_NUM;
    REAL_LE_LMUL]);;

let RH_LOCAL_DATA_AV_MUL_LT = prove
 (`!(k:B ring) v a b.
        nonarchimedean_absolute_value k v /\ v (ring_of_num k a) < &1
        ==> v (ring_of_num k (a * b)) < &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[RING_OF_NUM_MUL; ABSOLUTE_VALUE_MUL; RING_OF_NUM] THEN
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM; ABSOLUTE_VALUE_POS; RING_OF_NUM;
    REAL_LE_LMUL]);;

let RH_LOCAL_DATA_AV_NAT_CAST_OF_NOT_DVD = prove
 (`!(k:B ring) v p n.
        field k /\ prime p /\ nonarchimedean_absolute_value k v /\
        v (ring_of_num k p) < &1 /\ ~(p divides n)
        ==> v (ring_of_num k n) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ ~(x < &1) ==> x = &1`) THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x y. n * x = p * y + 1 \/ p * x = n * y + 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `p:num`] BEZOUT_ADD) THEN
    ASM_SMT_TAC[coprime; PRIME_COPRIME_EQ];
    ASM_SMT_TAC[RH_LOCAL_DATA_AV_ONE_ADD; RH_LOCAL_DATA_AV_MUL_LT];
    ASM_SMT_TAC[RH_LOCAL_DATA_AV_ONE_ADD; RH_LOCAL_DATA_AV_MUL_LT]]);;

let RH_LOCAL_DATA_AV_NAT_CAST = prove
 (`!(k:B ring) v p n.
        field k /\ prime p /\ nonarchimedean_absolute_value k v /\
        v (ring_of_num k p) < &1 /\ ~(n = 0)
        ==> v (ring_of_num k n) = v (ring_of_num k p) pow (index p n)`,
  ASM_SMT_TAC[FIELD_NONTRIVIAL; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; INDEX_DECOMPOSITION;
    RING_OF_NUM_MUL; RING_OF_NUM_EXP; ABSOLUTE_VALUE_MUL; RING_OF_NUM;
    ABSOLUTE_VALUE_POW; RH_LOCAL_DATA_AV_NAT_CAST_OF_NOT_DVD]);;

(* ------------------------------------------------------------------------- *)
(* The Legendre defect.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_defect = new_definition
 `rh_local_data_defect (p:num) (j:num) =
    &j / (&p - &1) - &(index p (FACT j))`;;

let RH_LOCAL_DATA_INDEX_FACT_DIV = prove
 (`!p j. prime p
         ==> index p (FACT j) = j DIV p + index p (FACT (j DIV p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[GSYM INDEX_FACT_PRIME_MULT] THEN
  MP_TAC(SPECL [`j:num`; `p:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = j DIV p` THEN ABBREV_TAC `r = j MOD p` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INDEX_FACT] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [MULT_SYM] THEN
  SIMP_TAC[NSUM_ADD_SPLIT; ARITH_RULE `1 <= n + 1`; ARITH_RULE `a + b = a <=> b = 0`] THEN
  MATCH_MP_TAC NSUM_EQ_0_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC INDEX_ZERO THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p:num) divides (m - q * p)` MP_TAC THENL
   [ASM_SMT_TAC[DIVIDES_SUB; DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let RH_LOCAL_DATA_DEFECT_DIV = prove
 (`!p j. prime p
         ==> rh_local_data_defect p j =
             rh_local_data_defect p (j DIV p) + &(j MOD p) / (&p - &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_defect] THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_INDEX_FACT_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPECL [`j:num`; `p:num`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_num` o CONJUNCT1) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&2 <= &p` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let RH_LOCAL_DATA_DEFECT_NONNEG = prove
 (`!p j. prime p ==> &0 <= rh_local_data_defect p j`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j = 0` THENL
   [ASM_REWRITE_TAC[rh_local_data_defect; FACT; INDEX_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_DEFECT_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LE_ADD THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RDIV_LT_EQ; PRIME_IMP_NZ] THEN
    TRANS_TAC LTE_TRANS `2 * j` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
    ASM_SMT_TAC[REAL_LE_DIV]]);;

let RH_LOCAL_DATA_DEFECT_LE = prove
 (`!p e j. prime p /\ &0 < e
           ==> rh_local_data_defect p j <= e * &j + &2 / e`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SPEC_TAC(`j:num`,`j:num`) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&j <= &2 / e` THENL
   [TRANS_TAC REAL_LE_TRANS `&j` THEN CONJ_TAC THENL
     [REWRITE_TAC[rh_local_data_defect] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= z ==> x - z <= y`) THEN
      ASM_SIMP_TAC[REAL_POS; REAL_LE_LDIV_EQ; REAL_ARITH `&2 <= p ==> &0 < p - &1`;
        REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= j /\ &0 <= j * (p - &2)
                               ==> j <= j * (p - &1)`) THEN
      ASM_SMT_TAC[REAL_LE_MUL];
      MATCH_MP_TAC(REAL_ARITH `x <= b /\ &0 <= a ==> x <= a + b`) THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_DEFECT_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j DIV p`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; PRIME_IMP_NZ] THEN
    TRANS_TAC LTE_TRANS `2 * j` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(j MOD p) / (&p - &1) <= &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * &(j DIV p) <= &j` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `p * j DIV p` THEN ASM_SMT_TAC[LE_MULT2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 < e * &j` ASSUME_TAC THENL
   [UNDISCH_TAC `~(&j <= &2 / e)` THEN
    ASM_SIMP_TAC[REAL_NOT_LE; REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `e * &2 * &(j DIV p) <= e * &j` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Charges of the roots and of the exponential coefficients.                 *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_ROOT_FACTS = prove
 (`!(r:A ring) (k:B ring) p D v.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\ absolute_value k v
        ==> &0 < v (ring_of_num k p) /\
            &0 < v (rh_local_data_pi D) /\
            v (rh_local_data_pi D) pow (p - 1) = v (ring_of_num k p) /\
            &0 < v (rh_local_data_s D) /\
            v (rh_local_data_s D) pow (p EXP 2) =
            inv(v (ring_of_num k p)) pow (p - 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_valid] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN
   `(v:B->real) (rh_local_data_pi (D:(A,B)rh_local_data)) pow (p - 1) =
    v (ring_of_num k p) /\
    v (rh_local_data_s D) pow (p EXP 2) = inv(v (ring_of_num k p)) pow (p - 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM ABSOLUTE_VALUE_POW; RING_OF_NUM; ABSOLUTE_VALUE_NEG] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; RING_INV; RING_OF_NUM] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_INV; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_POS; REAL_POW_ZERO; EXP_EQ_0; REAL_POW_LT; REAL_LT_INV_EQ;
    ABSOLUTE_VALUE_POS_LT; RING_OF_NUM; RING_CHAR_EQ_0]);;

let RH_LOCAL_DATA_LOG_PI = prove
 (`!(r:A ring) (k:B ring) p D v.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\ absolute_value k v
        ==> log (v (rh_local_data_pi D)) =
            log (v (ring_of_num k p)) / (&p - &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_LOCAL_DATA_ROOT_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2 o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  SUBGOAL_THEN `&p - &1 = &(p - 1)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_SUB; ARITH_RULE `2 <= p ==> 1 <= p`]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(p - 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(v:B->real) (rh_local_data_pi (D:(A,B)rh_local_data)) pow (p - 1) =
                v (ring_of_num k p)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[LOG_POW] THEN
  UNDISCH_TAC `&0 < &(p - 1)` THEN CONV_TAC REAL_FIELD);;

let RH_LOCAL_DATA_LOG_S = prove
 (`!(r:A ring) (k:B ring) p D v.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\ absolute_value k v
        ==> log (v (rh_local_data_s D)) =
            --(log (v (ring_of_num k p))) * ((&p - &1) / &p pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_LOCAL_DATA_ROOT_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2 o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  SUBGOAL_THEN `&p - &1 = &(p - 1)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_SUB; ARITH_RULE `2 <= p ==> 1 <= p`]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN `&0 < &(p EXP 2)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; EXP_2; LT_NZ; MULT_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(p EXP 2) * log ((v:B->real) (rh_local_data_s (D:(A,B)rh_local_data))) =
    &(p - 1) * --log (v (ring_of_num k p))`
  MP_TAC THENL
   [ASM_SMT_TAC[LOG_POW; REAL_LT_INV_EQ; LOG_INV];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < &(p EXP 2)` THEN CONV_TAC REAL_FIELD);;

let RH_LOCAL_DATA_COEFF_FACTS = prove
 (`!(r:A ring) (k:B ring) p D v j.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        nonarchimedean_absolute_value k v /\ v (ring_of_num k p) < &1
        ==> v (rh_local_data_coeff k D j) =
            v (rh_local_data_pi D) pow j /
            v (ring_of_num k p) pow (index p (FACT j))`,
  ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_NONTRIVIAL; rh_local_data_valid;
    rh_local_data_coeff; ABSOLUTE_VALUE_DIV; RING_POW; RING_OF_NUM; ABSOLUTE_VALUE_POW;
    RH_LOCAL_DATA_AV_NAT_CAST; FACT_NZ]);;

let RH_LOCAL_DATA_LOG_COEFF = prove
 (`!(r:A ring) (k:B ring) p D v j.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        nonarchimedean_absolute_value k v /\ v (ring_of_num k p) < &1
        ==> log (v (rh_local_data_coeff k D j)) =
            rh_local_data_defect p j * log (v (ring_of_num k p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_ROOT_FACTS) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_LOG_PI) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_COEFF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LOG_DIV; REAL_POW_LT; LOG_POW;
    rh_local_data_defect] THEN REAL_ARITH_TAC);;

let RH_LOCAL_DATA_AV_COEFF = prove
 (`!(r:A ring) (k:B ring) p D v j.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        nonarchimedean_absolute_value k v /\ v (ring_of_num k p) < &1
        ==> v (rh_local_data_coeff k D j) <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_ROOT_FACTS) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_COEFF_FACTS) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_LOG_COEFF) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (v:B->real) (rh_local_data_coeff k (D:(A,B)rh_local_data) j)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_POW_LT];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP EXP_LOG th)]) THEN
  ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  UNDISCH_TAC `log ((v:B->real) (rh_local_data_coeff k (D:(A,B)rh_local_data) j)) =
               rh_local_data_defect p j * log (v (ring_of_num k p))` THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `d * l <= &0 <=> &0 <= d * --l`] THEN
  ASM_SMT_TAC[REAL_LE_MUL; RH_LOCAL_DATA_DEFECT_NONNEG; REAL_NEG_GE0; REAL_LT_IMP_LE; LOG_1;
    LOG_MONO_LT_IMP]);;
