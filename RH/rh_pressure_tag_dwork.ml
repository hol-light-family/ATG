(* ========================================================================= *)
(* The Dwork splitting function is integral after scaling at the precise     *)
(* slope (p - 1) / p^2: for local comparison data D, the series              *)
(* exp(pi S X - pi S^p X^p) (S the root s of D) has all coefficients of      *)
(* absolute value at most 1 for a nonarchimedean absolute value with         *)
(* |p| < 1 (RH_LOCAL_DATA_DWORK_INTEGRAL). Also the integrality of           *)
(* exp(pi X) (RH_LOCAL_DATA_INTEGRAL_EXP_ZERO) and the bound |p s^n| <= 1    *)
(* for n <= p (RH_LOCAL_DATA_AV_P_MUL_S_POW).                                *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_data.ml, RH/rh_pressure_tag_exp.ml,          *)
(* RH/rh_pressure_tag_integral.ml).                                          *)
(*  - K is NOT specialized to Q (it contains Dwork pi): a ring k:B ring      *)
(*    with field k and ring_char k = 0; the coefficient ring R is r:A ring;  *)
(*    the data are D:(A,B)rh_local_data with rh_local_data_valid r k p D     *)
(*    and prime p; p in K is ring_of_num k p.                                *)
(*  - An absolute value of K is absolute_value k v, a nonarchimedean one     *)
(*    nonarchimedean_absolute_value k v (ANT/dedekind_absolute.ml); that     *)
(*    all coefficients of a series have absolute value at most 1 is          *)
(*    rh_integral_series v.                                                  *)
(*  - Univariate power series are functions (1->num)->B; X is                *)
(*    poly_var k one, X^p is poly_pow k (poly_var k one) p, the scalar       *)
(*    multiple a . f is poly_mul k (poly_const k a) f (as in                 *)
(*    RH/rh_pressure_tag_exp.ml), subtraction is poly_sub; substitution      *)
(*    and the exponential series are rh_powser_subst and rh_powser_exp.      *)
(*  - RH_LOCAL_DATA_AV_P_MUL_S_POW assumes field k, ring_char k = 0 and      *)
(*    prime p: log 0 is unspecified, so the charges of pi, s and p are used  *)
(*    only when these are nonzero, as in RH_LOCAL_DATA_LOG_S.                *)
(*  - The lemmas RH_DWORK_... serve the proof of                             *)
(*    RH_LOCAL_DATA_DWORK_INTEGRAL.                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
needs "RH/rh_pressure_tag_valuation.ml";;
needs "RH/rh_pressure_tag_integral.ml";;
needs "RH/rh_pressure_tag_artin_hasse.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integrality of exp(pi X) and the bound on p s^n.                          *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_INTEGRAL_EXP_ZERO = prove
 (`!(r:A ring) (k:B ring) p (D:(A,B)rh_local_data) v.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        nonarchimedean_absolute_value k v /\ v (ring_of_num k p) < &1
        ==> rh_integral_series v (rh_local_data_exp k D 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_INTEGRAL_SERIES_UNIVARIATE] THEN
  X_GEN_TAC `j:num` THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_COEFF_EXP; RING_POW_0; RING_POW_ONE] THEN
  ASM_SMT_TAC[rh_local_data_coeff; RING_DIV; RING_OF_NUM; RING_POW;
    rh_local_data_valid; RING_MUL_RID; RH_LOCAL_DATA_AV_COEFF]);;

let RH_LOCAL_DATA_AV_P_MUL_S_POW = prove
 (`!(r:A ring) (k:B ring) p (D:(A,B)rh_local_data) v n.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        absolute_value k v /\ v (ring_of_num k p) < &1 /\ n <= p
        ==> v (ring_mul k (ring_of_num k p)
                          (ring_pow k (rh_local_data_s D) n)) <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_local_data_s (D:(A,B)rh_local_data) IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_local_data_valid]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:B ring) p = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_OF_NUM; RING_POW; ABSOLUTE_VALUE_POW;
               FIELD_NONTRIVIAL] THEN
  SUBGOAL_THEN `&0 < (v:B->real)(ring_of_num (k:B ring) p) /\
                &0 < v(rh_local_data_s (D:(A,B)rh_local_data))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; RING_OF_NUM; RH_LOCAL_DATA_S_NE_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM LOG_MONO_LE; REAL_LT_MUL; REAL_POW_LT; REAL_LT_01; LOG_1;
    LOG_MUL; LOG_POW; RH_LOCAL_DATA_LOG_S] THEN
  SUBGOAL_THEN
    `log((v:B->real)(ring_of_num (k:B ring) p)) < &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LT; LOG_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n * ((&p - &1) / &p pow 2) <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 <= &p` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_MESON_TAC[PRIME_GE_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&n * ((&p - &1) / &p pow 2) = (&n * (&p - &1)) / &p pow 2`
    SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT;
                 REAL_ARITH `&2 <= p ==> &0 < p`] THEN
    TRANS_TAC REAL_LE_TRANS `&p * (&p - &1)` THEN
    ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  ABBREV_TAC `L = log((v:B->real)(ring_of_num (k:B ring) p))` THEN
  ABBREV_TAC `c = (&p - &1) / &p pow 2` THEN
  SUBGOAL_THEN `&0 <= --L * (&1 - &n * c)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The splitting function at the chosen slope.                               *)
(* ------------------------------------------------------------------------- *)

let RH_DWORK_IN_POWSER_1 = prove
 (`!(r:A ring) (p:(1->num)->A).
        p IN ring_carrier(powser_ring r (:1)) <=> ring_powerseries r p`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV]);;

let RH_DWORK_COEFF_RESCALE = prove
 (`!(k:B ring) a g d.
        coeff d (rh_powser_rescale k a g) =
        ring_mul k (ring_pow k a d) (coeff d g)`,
  REWRITE_TAC[coeff; rh_powser_rescale]);;

let RH_DWORK_RESCALE_POWERSERIES = prove
 (`!(k:B ring) a g.
        a IN ring_carrier k /\ ring_powerseries k g
        ==> ring_powerseries k (rh_powser_rescale k a g)`,
  SIMP_TAC[RING_POWERSERIES_COEFF; RH_DWORK_COEFF_RESCALE; RING_MUL;
           RING_POW]);;

let RH_DWORK_RESCALE_MUL = prove
 (`!(k:B ring) a f g.
        a IN ring_carrier k /\ ring_powerseries k f /\ ring_powerseries k g
        ==> rh_powser_rescale k a (poly_mul k f g) =
            poly_mul k (rh_powser_rescale k a f) (rh_powser_rescale k a g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN
  REWRITE_TAC[RH_DWORK_COEFF_RESCALE; COEFF_POLY_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_POWERSERIES_COEFF]) THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:num) = i + (d - i)` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  RING_TAC);;

let RH_DWORK_RESCALE_POW = prove
 (`!(k:B ring) a f n.
        a IN ring_carrier k /\ ring_powerseries k f
        ==> rh_powser_rescale k a (poly_pow k f n) =
            poly_pow k (rh_powser_rescale k a f) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[POLY_POW] THENL
   [ASM_SMT_TAC[FUN_EQ_COEFF; RH_DWORK_COEFF_RESCALE; poly_1; COEFF_POLY_CONST;
     RING_POW_0; RING_MUL_LID; RING_MUL_RZERO; RING_POW];
    ASM_SIMP_TAC[RH_DWORK_RESCALE_MUL; RING_POWERSERIES_POW]]);;

let RH_DWORK_SUBST_RESCALE_COMM = prove
 (`!(k:B ring) a f e.
        a IN ring_carrier k /\ ring_powerseries k f /\
        f monomial_1 = ring_0 k /\ (!n. coeff n e IN ring_carrier k)
        ==> rh_powser_subst k (rh_powser_rescale k a f) e =
            rh_powser_rescale k a (rh_powser_subst k f e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[RH_DWORK_COEFF_RESCALE] THEN
  SUBGOAL_THEN
   `ring_powerseries k (rh_powser_rescale k a (f:(1->num)->B)) /\
    rh_powser_rescale k a f monomial_1 = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_DWORK_RESCALE_POWERSERIES; rh_powser_rescale;
      RING_MUL_RZERO; RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[coeff] THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_powser_rescale k a (f:(1->num)->B)`;
                 `e:(1->num)->B`; `1`; `d:num`; `\v:1. (d:num)`]
    RH_POWSER_SUBST_TRUNC) THEN
  MP_TAC(ISPECL [`k:B ring`; `f:(1->num)->B`;
                 `e:(1->num)->B`; `1`; `d:num`; `\v:1. (d:num)`]
    RH_POWSER_SUBST_TRUNC) THEN
  ASM_SIMP_TAC[RING_POW_1; RING_0; FINITE_MONOMIAL_VARS_1;
               MONOMIAL_DEG_UNIVARIATE; LE_REFL] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GSYM RH_DWORK_RESCALE_POW; rh_powser_rescale; GSYM RING_SUM_LMUL;
    FINITE_NUMSEG_LT; RING_MUL; RING_POW; RH_POWSER_POW_COEFF_IN] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MATCH_MP_TAC o RING_RULE o snd) THEN
  ASM_SIMP_TAC[RING_POW; RH_POWSER_POW_COEFF_IN]);;

let RH_DWORK_FACTS = prove
 (`!(r:A ring) (k:B ring) p (D:(A,B)rh_local_data) v.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        absolute_value k v /\ v (ring_of_num k p) < &1
        ==> rh_local_data_pi D IN ring_carrier k /\
            rh_local_data_s D IN ring_carrier k /\
            ~(rh_local_data_pi D = ring_0 k) /\
            ~(rh_local_data_s D = ring_0 k) /\
            ~(ring_of_num k p = ring_0 k) /\
            &0 < v (rh_local_data_pi D) /\ &0 < v (rh_local_data_s D) /\
            &0 < v (ring_of_num k p) /\
            log (v (ring_of_num k p)) < &0 /\
            log (v (rh_local_data_pi D)) =
            log (v (ring_of_num k p)) / (&p - &1) /\
            log (v (rh_local_data_s D)) =
            --(log (v (ring_of_num k p))) * ((&p - &1) / &p pow 2) /\
            &2 <= &p`,
  ASM_SMT_TAC[rh_local_data_valid; RING_OF_NUM_EQ_0; DIVIDES_ZERO;
    RH_LOCAL_DATA_PI_NE_ZERO; RH_LOCAL_DATA_S_NE_ZERO; ABSOLUTE_VALUE_POS_LT;
    RING_OF_NUM; LOG_MONO_LT; LOG_1; RH_LOCAL_DATA_LOG_PI; RH_LOCAL_DATA_LOG_S;
    PRIME_GE_2]);;

let RH_DWORK_SLOPE_LARGE = prove
 (`!Lp Lpi La P j.
        &2 <= P /\ Lp <= &0 /\ Lpi = Lp / (P - &1) /\
        La = Lpi + --Lp * ((P - &1) / P pow 2) /\ 2 <= j
        ==> P pow j * La <= Lpi + &j * Lp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `2 <= j` THEN SPEC_TAC(`j:num`,`j:num`) THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH_RULE `~(2 <= 0)`] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `j = 1` THENL
   [ASM_REWRITE_TAC[ARITH] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
    UNDISCH_TAC `&2 <= P` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `Lpi <= &0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `--x >= &0 ==> x <= &0`) THEN
    REWRITE_TAC[real_ge; real_div; GSYM REAL_MUL_LNEG] THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV];
    ALL_TAC] THEN
  REWRITE_TAC[real_pow; GSYM REAL_MUL_ASSOC] THEN
  TRANS_TAC REAL_LE_TRANS `P * (Lpi + &j * Lp)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  SUBGOAL_THEN `&2 <= &j` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= --Lpi * (P - &1) /\ &0 <= --Lp * (P * &j - (&j + &1))`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&2 * j <= P * j /\ &2 <= j ==> &0 <= P * j - (j + &1)`) THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
                    ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

let RH_DWORK_AV_ALPHA = prove
 (`!(r:A ring) (k:B ring) p (D:(A,B)rh_local_data) v.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        absolute_value k v /\ v (ring_of_num k p) < &1
        ==> v (ring_mul k (rh_local_data_pi D) (rh_local_data_s D)) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_DWORK_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; GSYM LOG_MONO_LE; REAL_LT_MUL; REAL_LT_01;
    LOG_1; LOG_MUL] THEN
  ABBREV_TAC `Lp = log((v:B->real)(ring_of_num (k:B ring) p))` THEN
  SUBGOAL_THEN
   `Lp / (&p - &1) + --Lp * ((&p - &1) / &p pow 2) =
    Lp * ((&2 * &p - &1) / ((&p - &1) * &p pow 2))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&2 <= &p` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= --x * c ==> x * c <= &0`) THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POW_LE]);;

let RH_DWORK_AV_TERM = prove
 (`!(r:A ring) (k:B ring) p (D:(A,B)rh_local_data) v j.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        absolute_value k v /\ v (ring_of_num k p) < &1 /\ 2 <= j
        ==> v (ring_mul k (ring_inv k (rh_local_data_pi D))
                 (ring_mul k
                    (ring_pow k (ring_mul k (rh_local_data_pi D)
                                            (rh_local_data_s D)) (p EXP j))
                    (ring_inv k (ring_of_num k (p EXP j))))) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_DWORK_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[RING_OF_NUM_EXP] THEN
  ABBREV_TAC `al = ring_mul k (rh_local_data_pi (D:(A,B)rh_local_data))
                              (rh_local_data_s D)` THEN
  SUBGOAL_THEN
   `(al:B) IN ring_carrier k /\
    ring_pow k al (p EXP j) IN ring_carrier k /\
    ring_pow k (ring_of_num k p) j IN ring_carrier (k:B ring) /\
    ring_inv k (ring_pow k (ring_of_num k p) j) IN ring_carrier k /\
    ring_inv k (rh_local_data_pi (D:(A,B)rh_local_data)) IN ring_carrier k /\
    ring_mul k (ring_pow k al (p EXP j))
               (ring_inv k (ring_pow k (ring_of_num k p) j)) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; ABSOLUTE_VALUE_POW;
    FIELD_NONTRIVIAL; RING_OF_NUM] THEN
  EXPAND_TAC "al" THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  ABBREV_TAC `A = (v:B->real)(rh_local_data_pi (D:(A,B)rh_local_data))` THEN
  ABBREV_TAC `S = (v:B->real)(rh_local_data_s (D:(A,B)rh_local_data))` THEN
  ABBREV_TAC `Q = (v:B->real)(ring_of_num (k:B ring) p)` THEN
  SUBGOAL_THEN `&0 < A * S /\ &0 < (A * S) pow (p EXP j) /\
                &0 < inv A /\ &0 < inv(Q pow j) /\
                &0 < (A * S) pow (p EXP j) * inv (Q pow j) /\
                &0 < inv A * ((A * S) pow (p EXP j) * inv (Q pow j))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_INV_EQ; REAL_POW_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM LOG_MONO_LE; REAL_LT_01; LOG_1; LOG_MUL; LOG_INV; LOG_POW;
    REAL_POW_LT] THEN
  ASM_SMT_TAC[REAL_OF_NUM_POW; RH_DWORK_SLOPE_LARGE]);;

let RH_DWORK_COEFF_P = prove
 (`!(r:A ring) (k:B ring) p (D:(A,B)rh_local_data).
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D
        ==> ring_mul k
              (ring_pow k (ring_mul k (rh_local_data_pi D) (rh_local_data_s D))
                p)
              (ring_inv k (ring_of_num k p)) =
            ring_neg k (ring_mul k (rh_local_data_pi D)
                                   (ring_pow k (rh_local_data_s D) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_valid]) THEN
  SUBGOAL_THEN `~(ring_of_num (k:B ring) p = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `pv = rh_local_data_pi (D:(A,B)rh_local_data)` THEN
  ABBREV_TAC `sv = rh_local_data_s (D:(A,B)rh_local_data)` THEN
  ABBREV_TAC `qv = ring_of_num (k:B ring) p` THEN
  SUBGOAL_THEN `(qv:B) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "qv" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (pv:B) p = ring_mul k (ring_neg k qv) pv`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_ADD; RING_POW_1; PRIME_GE_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  TRANS_TAC EQ_TRANS `ring_neg k (ring_mul k (ring_mul k pv (ring_pow k sv p))
    (ring_mul k qv (ring_inv k (qv:B))))` THEN
  CONJ_TAC THENL
   [W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV];
    ASM_SIMP_TAC[RING_MUL_RINV; FIELD_UNIT; RING_MUL_RID; RING_MUL;
      RING_POW]]);;

let RH_DWORK_TAIL_COEFF = prove
 (`!(r:A ring) (k:B ring) p (D:(A,B)rh_local_data) v d.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        absolute_value k v /\ v (ring_of_num k p) < &1
        ==> v (ring_mul k (ring_inv k (rh_local_data_pi D))
                 (ring_sub k
                    (ring_sub k
                       (if d = 1
                        then ring_mul k (rh_local_data_pi D) (rh_local_data_s D)
                        else ring_0 k)
                       (if d = p
                        then ring_mul k (rh_local_data_pi D)
                                        (ring_pow k (rh_local_data_s D) p)
                        else ring_0 k))
                    (ring_mul k
                       (ring_pow k (ring_mul k (rh_local_data_pi D)
                                               (rh_local_data_s D)) d)
                       (if ?j. d = p EXP j then ring_inv k (ring_of_num k d)
                        else ring_0 k)))) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_DWORK_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_DWORK_COEFF_P) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `pv = rh_local_data_pi (D:(A,B)rh_local_data)` THEN
  ABBREV_TAC `sv = rh_local_data_s (D:(A,B)rh_local_data)` THEN
  SUBGOAL_THEN
   `ring_mul k pv sv IN ring_carrier k /\
    ring_mul k pv (ring_pow k sv p) IN ring_carrier k /\
    ring_inv k (pv:B) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->real) (ring_mul k (ring_inv k pv) (ring_0 k)) <= &1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `d = 1` THENL
   [ASM_SMT_TAC[RING_SUB_RZERO; RING_POW_1; RING_OF_NUM_1; RING_INV_1;
      RING_MUL_RID; RING_SUB_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `d:num = p` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?j. p = p EXP j` (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `1` THEN REWRITE_TAC[EXP_1]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 1)` (fun th -> REWRITE_TAC[]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_RULE
     `!r x:A. x IN ring_carrier r
              ==> ring_sub r (ring_neg r x) (ring_neg r x) = ring_0 r`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_0] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_SUB_REFL; RING_0;
                 ABSOLUTE_VALUE_0; REAL_POS]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `2 <= j` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; RING_MUL; RING_POW; RING_INV; RING_OF_NUM;
               RING_MUL_RNEG] THEN
  SUBGOAL_THEN
   `ring_mul (k:B ring) (ring_inv k (pv:B))
      (ring_mul k (ring_pow k (ring_mul k pv sv) (p EXP j))
                  (ring_inv k (ring_of_num k (p EXP j)))) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG] THEN
  MP_TAC(SPEC_ALL RH_DWORK_AV_TERM) THEN
  ASM_REWRITE_TAC[]);;

let RH_DWORK_MONOMIAL_1_COEFF = prove
 (`!(f:(1->num)->A). f monomial_1 = coeff 0 f`,
  REWRITE_TAC[monomial_1; coeff]);;

let RH_LOCAL_DATA_DWORK_INTEGRAL = prove
 (`!(r:A ring) (k:B ring) p (D:(A,B)rh_local_data) v.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        nonarchimedean_absolute_value k v /\ v (ring_of_num k p) < &1
        ==> rh_integral_series v
              (rh_powser_subst k
                 (poly_sub k
                    (poly_mul k
                       (poly_const k
                          (ring_mul k (rh_local_data_pi D)
                                      (rh_local_data_s D)))
                       (poly_var k one))
                    (poly_mul k
                       (poly_const k
                          (ring_mul k (rh_local_data_pi D)
                                      (ring_pow k (rh_local_data_s D) p)))
                       (poly_pow k (poly_var k one) p)))
                 (rh_powser_exp k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(SPEC_ALL RH_DWORK_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_DWORK_AV_ALPHA) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `v:B->real`] RH_DWORK_TAIL_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tc") THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_INTEGRAL_EXP_ZERO) THEN
  ASM_SIMP_TAC[rh_local_data_exp; RING_POW_0; RING_MUL_RID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `p:num`; `v:B->real`]
    RH_ARTIN_HASSE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ah") THEN
  MP_TAC(ISPEC `k:B ring` RH_PRESSURE_TAG_EXP_Q_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `pv = rh_local_data_pi (D:(A,B)rh_local_data)` THEN
  ABBREV_TAC `sv = rh_local_data_s (D:(A,B)rh_local_data)` THEN
  ABBREV_TAC `al = ring_mul k (pv:B) sv` THEN
  ABBREV_TAC `be = ring_mul k (pv:B) (ring_pow k sv p)` THEN
  SUBGOAL_THEN `(al:B) IN ring_carrier k /\ (be:B) IN ring_carrier k /\
                ring_inv k (pv:B) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "be"] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV];
    ALL_TAC] THEN
  ABBREV_TAC `L = rh_artin_hasse_log_series (k:B ring) p` THEN
  SUBGOAL_THEN `ring_powerseries k (L:(1->num)->B) /\ L monomial_1 = ring_0 k /\
                !d. coeff d L =
                    if ?j. d = p EXP j then ring_inv k (ring_of_num k d)
                    else ring_0 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[RH_ARTIN_HASSE_CONSTANT_COEFF_LOG_SERIES;
                RH_ARTIN_HASSE_COEFF_LOG_SERIES; RING_POWERSERIES_COEFF] THEN
    GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[RING_INV; RING_OF_NUM; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. coeff n (rh_powser_exp (k:B ring)) IN ring_carrier k`
  ASSUME_TAC THENL
   [SIMP_TAC[coeff; rh_powser_exp; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries k (rh_powser_exp (k:B ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POWERSERIES_COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries k
      (poly_sub k (poly_mul k (poly_const k al) (poly_var k one))
                  (poly_mul k (poly_const k be)
                              (poly_pow k (poly_var k one) p))
       :(1->num)->B) /\
    !d. coeff d (poly_sub k (poly_mul k (poly_const k al) (poly_var k one))
                            (poly_mul k (poly_const k be)
                                        (poly_pow k (poly_var k one) p))
                 :(1->num)->B) =
        ring_sub k (if d = 1 then al else ring_0 k)
                   (if d = p then be else ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POWERSERIES_SUB; RING_POWERSERIES_MUL;
     RING_POWERSERIES_CONST; RING_POWERSERIES_VAR; RING_POWERSERIES_POW;
     COEFF_POLY_SUB; COEFF_POLY_LMUL; COEFF_POLY_VAR; COEFF_POLY_VARPOW;
     RING_MUL_RID; RING_MUL_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = poly_sub k (poly_mul k (poly_const k al) (poly_var k one))
                   (poly_mul k (poly_const k be)
                               (poly_pow k (poly_var k one) p))
        :(1->num)->B` THEN
  SUBGOAL_THEN
   `ring_powerseries k (rh_powser_rescale k al (L:(1->num)->B)) /\
    rh_powser_rescale k al L monomial_1 = ring_0 k /\
    !d. coeff d (rh_powser_rescale k al L) =
        ring_mul k (ring_pow k al d) (coeff d L)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DWORK_RESCALE_POWERSERIES; RH_DWORK_COEFF_RESCALE;
     rh_powser_rescale; RING_MUL_RZERO; RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `R = rh_powser_rescale k al (L:(1->num)->B)` THEN
  SUBGOAL_THEN
   `ring_powerseries k (poly_sub k (P:(1->num)->B) R) /\
    poly_sub k P R monomial_1 = ring_0 k /\
    P = poly_add k R (poly_sub k P R)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POWERSERIES_SUB] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [RH_DWORK_MONOMIAL_1_COEFF] THEN
      REWRITE_TAC[ETA_AX; COEFF_POLY_SUB] THEN
      ASM_SMT_TAC[RH_DWORK_MONOMIAL_1_COEFF; RING_SUB_REFL; RING_0];
      REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_ADD; COEFF_POLY_SUB] THEN
      GEN_TAC THEN W(MATCH_MP_TAC o RING_RULE o snd) THEN
      CONJ_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `Tt = poly_sub k (P:(1->num)->B) R` THEN
  UNDISCH_TAC `(P:(1->num)->B) = poly_add k R Tt` THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_SUBST_EXP_ADD; RH_DWORK_IN_POWSER_1;
    RH_POWSER_HAS_SUBST_ZERO] THEN
  MATCH_MP_TAC RH_INTEGRAL_SERIES_MUL THEN
  ASM_SIMP_TAC[RH_DWORK_IN_POWSER_1; RH_POWSER_SUBST_POWERSERIES] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[RH_DWORK_SUBST_RESCALE_COMM] THEN
    EXPAND_TAC "L" THEN REWRITE_TAC[GSYM rh_artin_hasse_series;
      RH_INTEGRAL_SERIES_UNIVARIATE; RH_DWORK_COEFF_RESCALE] THEN
    X_GEN_TAC `d:num` THEN
    SUBGOAL_THEN
      `coeff d (rh_artin_hasse_series (k:B ring) p) IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[rh_artin_hasse_series; RH_POWSER_SUBST_POWERSERIES;
       RING_POWERSERIES_COEFF];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW;
      FIELD_NONTRIVIAL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_LE_MUL2; REAL_POW_LE; ABSOLUTE_VALUE_POS; REAL_POW_1_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries k (poly_mul k (poly_const k (ring_inv k pv))
                                   (Tt:(1->num)->B)) /\
    poly_mul k (poly_const k (ring_inv k pv)) Tt monomial_1 = ring_0 k /\
    Tt = poly_mul k (poly_const k pv)
                    (poly_mul k (poly_const k (ring_inv k pv)) Tt) /\
    !d. coeff d (poly_mul k (poly_const k (ring_inv k pv)) Tt) =
        ring_mul k (ring_inv k pv) (coeff d Tt)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POWERSERIES_MUL; RING_POWERSERIES_CONST;
                 COEFF_POLY_LMUL] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [RH_DWORK_MONOMIAL_1_COEFF] THEN
      ASM_SIMP_TAC[ETA_AX; COEFF_POLY_LMUL] THEN
      ASM_SIMP_TAC[GSYM RH_DWORK_MONOMIAL_1_COEFF; RING_MUL_RZERO];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN GEN_TAC THEN
    ASM_SIMP_TAC[COEFF_POLY_LMUL; RING_POWERSERIES_MUL; RING_POWERSERIES_CONST;
      RING_MUL_ASSOC; RING_MUL_RINV; FIELD_UNIT; RING_MUL_LID;
      COEFF_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `tl = poly_mul k (poly_const k (ring_inv k pv))
                              (Tt:(1->num)->B)` THEN
  UNDISCH_TAC `(Tt:(1->num)->B) = poly_mul k (poly_const k pv) tl` THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RH_SUBST_RESCALE; RH_DWORK_IN_POWSER_1;
    RH_POWSER_HAS_SUBST_ZERO] THEN
  MATCH_MP_TAC RH_INTEGRAL_SERIES_SUBST THEN
  ASM_SIMP_TAC[RH_DWORK_IN_POWSER_1; RH_POWSER_HAS_SUBST_ZERO;
               RH_DWORK_RESCALE_POWERSERIES] THEN
  REWRITE_TAC[RH_INTEGRAL_SERIES_UNIVARIATE] THEN X_GEN_TAC `d:num` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "Tt" THEN
  ASM_SIMP_TAC[COEFF_POLY_SUB]);;
