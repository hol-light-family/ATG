(* ========================================================================= *)
(* Two lemmas on integrals and on the idele norm of a number field k.        *)
(*                                                                           *)
(* A measurable function whose norm is dominated by an integrable real       *)
(* function is integrable (MEASURE_INTEGRABLE_NORM_DOMINATED). The real      *)
(* powers of the idele norm are continuous on the ideles                     *)
(* (RSEA_CONTINUOUS_MAP_IDELE_NORM_RPOW).                                    *)
(*                                                                           *)
(* Loading: the needs lines below, in this order (FLT/thetasum.ml            *)
(* first); the file pins the numeral priorities after them and restores the  *)
(* interface at its end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 134 theorems of this file are kept.  *)


let cbd_rs_eisenstein_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/ideles.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/automorphic.ml";;
needs "Algebra/linear_groups.ml";;
needs "FLT/adele_ring.ml";;
needs "ANT/regulator.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/cauchy.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/measureintegral.ml";;
needs "Library/rstc.ml";;
needs "Library/grouptheory.ml";;
needs "Library/isum.ml";;
needs "Library/iter.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Algebra/matrix_modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/finite_fields.ml";;
needs "FLT/haarmeasure.ml";;
needs "Library/galois.ml";;
needs "Algebra/field_modules.ml";;
needs "FLT/fundomain.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/adelicfourier.ml";;
needs "FLT/idele_content.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adelichaar.ml";;
needs "ANT/places.ml";;
needs "Library/ring_det.ml";;
needs "FLT/adelicpoisson.ml";;
needs "FLT/archsplitmatch.ml";;
needs "Algebra/cup_products.ml";;
needs "Algebra/linear_algebra.ml";;
needs "ANT/ring_of_integers.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/haarquotient.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/fundomain_unfold.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_lattice.ml";;
type_invention_error := true;;

let cbd_rs_eisenstein_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A measurable function whose norm is dominated by an integrable real       *)
(* function is integrable.                                                   *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_NORM_DOMINATED = prove
 (`!(m:B measure_space) (f:B->real^N) (h:B->real).
        measure_measurable m f /\ measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(f x) <= h x)
        ==> measure_integrable m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRABLE_DOMINATED);;

new_type_abbrev("rsea_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The real powers of the idele norm are continuous on the ideles.           *)
(* ------------------------------------------------------------------------- *)

let RSEA_CONTINUOUS_MAP_IDELE_NORM_RPOW = prove
 (`!(k:A ring) y.
        number_field k
        ==> continuous_map (idele_topology k,euclidean)
                           (\u. Cx(idele_norm k u rpow y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
  MP_TAC(ISPECL [`k:A ring`; `\s:real. s rpow y`]
    CONTINUOUS_MAP_IDELE_NORM_COMPOSE) THEN
  ASM_SMT_TAC[o_DEF; REAL_CONTINUOUS_ON_RPOW]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of functions of the idele norm over a fundamental domain of the *)
(* principal ideles: y / (1 + y^2) and y^a cut off at y <= 1. These four     *)
(* lemmas are those of FLT/cbd_rs_eisbound.ml (which cannot be loaded        *)
(* here: it assumes the statements of this file), under names of this file.  *)
(* ------------------------------------------------------------------------- *)

let RSEA_RPOW_CUTOFF_INTEGRAL = prove
 (`!a. &0 < a
       ==> ((\y. (if y <= &1 then y rpow a else &0) * inv y)
            has_real_integral inv a) {y | &0 < y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\y:real. inv a * y rpow a`; `\y:real. y rpow (a - &1)`; `&0`; `&1`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`y:real`; `a:real`] HAS_REAL_DERIVATIVE_RPOW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o SPEC `inv a:real` o
        MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ONE; RPOW_ZERO; REAL_LT_IMP_NZ; REAL_MUL_RID;
               REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
  EXISTS_TAC
   `\y. if y IN real_interval[&0,&1] then y rpow (a - &1) else &0` THEN
  EXISTS_TAC `{&0}` THEN
  ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  X_GEN_TAC `y:real` THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
  DISCH_TAC THEN ASM_CASES_TAC `&0 < y` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
    ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1; real_div];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let RSEA_INTEGRABLE_MAJORANT = prove
 (`(\y. (y * inv(&1 + y pow 2)) * inv y) real_integrable_on {y | &0 < y}`,
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC `\y:real. inv(&1 + y pow 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
    EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; is_realinterval; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MESON_TAC[HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE;
                HAS_REAL_INTEGRAL_INTEGRABLE];
      REAL_ARITH_TAC]]);;

let RSEA_NORM_INTEGRALS = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom
        ==> ?vo. &0 < vo /\
                 measure_real_integrable (restrict_measure mi dom)
                   (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
                 &0 <= measure_real_integral (restrict_measure mi dom)
                   (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
                 (!a. &0 < a
                      ==> measure_real_integrable (restrict_measure mi dom)
                            (\t. if idele_norm k t <= &1
                                 then idele_norm k t rpow a else &0) /\
                          measure_real_integral (restrict_measure mi dom)
                            (\t. if idele_norm k t <= &1
                                 then idele_norm k t rpow a else &0) =
                          vo * inv a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
   EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_INTEGRAL_EQ_MUL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `vo:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nif")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y. &0 < y ==> &0 <= y * inv(&1 + y pow 2)` ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [REMOVE_THEN "nif" (MP_TAC o SPEC `\y:real. y * inv(&1 + y pow 2)`) THEN
    ASM_REWRITE_TAC[RSEA_INTEGRABLE_MAJORANT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_INTEGRAL_POS THEN
    REWRITE_TAC[RSEA_INTEGRABLE_MAJORANT; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    X_GEN_TAC `a:real` THEN DISCH_TAC THEN
    REMOVE_THEN "nif" (MP_TAC o SPEC
     `\y:real. if y <= &1 then y rpow a else &0`) THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC `a:real` RSEA_RPOW_CUTOFF_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `y:real` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_REFL];
        ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE]];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]]]);;

remove_type_abbrev "rsea_adele";;

the_interface := cbd_rs_eisenstein_saved_interface;;
type_invention_error := cbd_rs_eisenstein_saved_tie;;
