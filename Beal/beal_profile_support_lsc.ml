(* ========================================================================= *)
(* Support file of Beal/beal_profile_raster_density.ml: one theorem, in the  *)
(* form in which it is used there:                                           *)
(*                                                                           *)
(*   BEAL_PROF_SUPPORT_LSC_MAJORANT   the theorem of Vitali and Caratheodory *)
(*       for a function that is bounded on a set of finite measure and a     *)
(*       measure with a density: a lower semicontinuous majorant arbitrarily *)
(*       close in the integral.                                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The measure is a density rho with beal_meas rho                         *)
(*   (Beal/beal_lib_meas.ml); the set s is Lebesgue measurable with          *)
(*   beal_meas_finite rho s; the function f is Lebesgue measurable.          *)
(* - Lower semicontinuity of g on the line is written out:                   *)
(*   !x y. y < g x ==> ?d. &0 < d /\ !x'. abs(x' - x) < d ==> y < g x'       *)
(*   (the tree has no constant for it on the real line; the condition        *)
(*   ranges over all x' near x including x itself, which the net atreal x    *)
(*   does not).                                                              *)
(* - f is bounded on s (m <= f x <= M), the majorant is real valued with     *)
(*   f x <= g x <= M on s, and g is lower semicontinuous at EVERY point of   *)
(*   the line; this form avoids the extended reals. The conclusion also      *)
(*   states that g is measurable and that g - f is integrable on s.          *)
(* Proof. For M <= m the constant M. Otherwise: n with                       *)
(*   beal_meas_real rho s * (M - m) < n * e / 2, the step de = (M - m) / n,  *)
(*   the levels m + j * de, the sets a j = (x in s with m + j * de < f x),   *)
(*   open sets u j containing a j with the rho-measure of s INTER (u j DIFF  *)
(*   a j) below e / (2 * (M - m)) (BEAL_PROF_SUPPORT_LSC_OPEN_SUPERSET:      *)
(*   outer regularity of Lebesgue measure, LEBESGUE_MEASURABLE_OUTER_OPEN,   *)
(*   and absolute continuity of the integral of rho on s,                    *)
(*   ABSOLUTELY_CONTINUOUS_INTEGRAL), and                                    *)
(*   g x = min M (m + de * the number of j < n with x IN u j).               *)
(*   The number of j < n with m + j * de < y lies between (y - m) / de and   *)
(*   (y - m) / de + 1 for m <= y <= M (BEAL_PROF_SUPPORT_LSC_COUNT), so      *)
(*   f <= g <= f + de + de * the number of j < n with x IN u j DIFF a j on   *)
(*   s, and the integral of the right side is computed by                    *)
(*   BEAL_PROF_SUPPORT_LSC_STEP_INTEGRAL.                                    *)
(* Lemmas:                                                                   *)
(*   BEAL_PROF_SUPPORT_LSC_OUTER_OPEN      outer regularity on the real line *)
(*   BEAL_PROF_SUPPORT_LSC_ABS_CONT        a finite measure with a density   *)
(*                                         is small on sets of small         *)
(*                                         Lebesgue measure                  *)
(*   BEAL_PROF_SUPPORT_LSC_MEASURABLE_INTER  Lebesgue measurable INTER       *)
(*                                         real_measurable is real_measurable*)
(*   BEAL_PROF_SUPPORT_LSC_OPEN_SUPERSET   an open superset of a measurable  *)
(*                                         set with small excess in s        *)
(*   BEAL_PROF_SUPPORT_LSC_COUNT           the count of the levels below y   *)
(*   BEAL_PROF_SUPPORT_LSC_NBHD            a neighbourhood inside finitely   *)
(*                                         many open sets                    *)
(*   BEAL_PROF_SUPPORT_LSC_COUNT_MEASURABLE  a finite sum of indicators of   *)
(*                                         measurable sets is measurable     *)
(*   BEAL_PROF_SUPPORT_LSC_INDICATOR       the integral of an indicator      *)
(*   BEAL_PROF_SUPPORT_LSC_STEP_INTEGRAL   the integral of a step function   *)
(* Inputs: Beal/beal_lib_meas.ml.                                            *)
(* Used in Beal/beal_profile_raster_density.ml (BEAL_LM_G_EXISTS_LSC).       *)
(* Arithmetic priority: real. Natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_meas.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Outer regularity and absolute continuity, on the real line.               *)
(* ------------------------------------------------------------------------- *)

(* outer regularity of Lebesgue measure on the line, real form *)
let BEAL_PROF_SUPPORT_LSC_OUTER_OPEN = prove
 (`!s e. real_lebesgue_measurable s /\ &0 < e
         ==> ?t. real_open t /\ s SUBSET t /\
                 real_measurable (t DIFF s) /\ real_measure (t DIFF s) < e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_LEBESGUE_MEASURABLE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LEBESGUE_MEASURABLE_OUTER_OPEN) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real^1->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE drop t` THEN
  SUBGOAL_THEN `IMAGE lift (IMAGE drop t DIFF s) = t DIFF IMAGE lift s`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_DIFF] THEN
    ASM_SMT_TAC[LIFT_DROP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_OPEN; REAL_MEASURABLE_MEASURABLE; REAL_MEASURE_MEASURE;
    GSYM IMAGE_o; IMAGE_LIFT_DROP; SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:real` THEN
  DISCH_TAC THEN
  EXISTS_TAC `lift x` THEN ASM_SMT_TAC[LIFT_DROP; IN_IMAGE]);;

(* absolute continuity: a finite measure with a density is small on the      *)
(* subsets of small Lebesgue measure                                         *)
let BEAL_PROF_SUPPORT_LSC_ABS_CONT = prove
 (`!rho s e.
        beal_meas_finite rho s /\ &0 < e
        ==> ?d. &0 < d /\
                !t. t SUBSET s /\ real_measurable t /\ real_measure t < d
                    ==> beal_meas_real rho t < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_meas_finite]) THEN
  REWRITE_TAC[beal_meas_integrable_on; ABSOLUTELY_REAL_INTEGRABLE_ON] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real` o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] ABSOLUTELY_CONTINUOUS_INTEGRAL)) THEN
  ASM_SMT_TAC[REAL_MEASURABLE_MEASURABLE; REAL_MEASURE_MEASURE;
    IMAGE_SUBSET; beal_meas_real; beal_meas_integral_on; beal_meas_integrable_on;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_INTEGRAL; NORM_1]);;

(* the intersection of a Lebesgue measurable set with a set of finite        *)
(* Lebesgue measure                                                          *)
let BEAL_PROF_SUPPORT_LSC_MEASURABLE_INTER = prove
 (`!s t. real_lebesgue_measurable s /\ real_measurable t
         ==> real_measurable (s INTER t)`,
  REWRITE_TAC[REAL_LEBESGUE_MEASURABLE; REAL_MEASURABLE_MEASURABLE] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP MEASURABLE_LEBESGUE_MEASURABLE_INTER_MEASURABLE) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE] THEN MESON_TAC[LIFT_EQ]);;

(* an open superset of a measurable set a whose excess over a has small      *)
(* measure in s                                                              *)
let BEAL_PROF_SUPPORT_LSC_OPEN_SUPERSET = prove
 (`!rho s a e.
        real_lebesgue_measurable s /\ beal_meas_finite rho s /\
        real_lebesgue_measurable a /\ &0 < e
        ==> ?u. real_open u /\ a SUBSET u /\
                beal_meas_real rho (s INTER (u DIFF a)) < e`,
  ASM_SMT_TAC[BEAL_PROF_SUPPORT_LSC_ABS_CONT; BEAL_PROF_SUPPORT_LSC_OUTER_OPEN;
    INTER_SUBSET; BEAL_PROF_SUPPORT_LSC_MEASURABLE_INTER; REAL_MEASURE_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Step functions: counting, neighbourhoods, measurability, integrals.       *)
(* ------------------------------------------------------------------------- *)

(* the number of the levels m + j * de, j < n, that lie below y *)
let BEAL_PROF_SUPPORT_LSC_COUNT = prove
 (`!m de y (n:num).
        &0 < de
        ==> min (y - m) (&n * de) <=
            de * sum {j | j < n} (\j. if m + &j * de < y then &1 else &0) /\
            de * sum {j | j < n} (\j. if m + &j * de < y then &1 else &0) <=
            &n * de /\
            (m <= y
             ==> de * sum {j | j < n} (\j. if m + &j * de < y then &1 else &0)
                 <= (y - m) + de)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[SUM_CLAUSES_NUMSEG_LT]);;

(* a neighbourhood of x inside those of finitely many open sets that         *)
(* contain x                                                                 *)
let BEAL_PROF_SUPPORT_LSC_NBHD = prove
 (`!(u:num->real->bool) x (n:num).
        (!j. real_open (u j))
        ==> ?d. &0 < d /\
                !x'. abs(x' - x) < d
                     ==> !j. j < n /\ x IN u j ==> x' IN u j`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[REAL_LT_01; real_open;
    REAL_LT_MIN]);;

(* a finite sum of indicators of measurable sets is measurable *)
let BEAL_PROF_SUPPORT_LSC_COUNT_MEASURABLE = prove
 (`!(u:num->real->bool) (n:num).
        (!j. real_lebesgue_measurable (u j))
        ==> (\x. sum {j | j < n} (\j. if x IN u j then &1 else &0))
            real_measurable_on (:real)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[SUM_CLAUSES_NUMSEG_LT; REAL_MEASURABLE_ON_0;
    REAL_MEASURABLE_ON_ADD; real_lebesgue_measurable]);;

(* the integral of the indicator of a measurable set over a set of finite    *)
(* measure                                                                   *)
let BEAL_PROF_SUPPORT_LSC_INDICATOR = prove
 (`!rho s t.
        beal_meas_finite rho s /\ real_lebesgue_measurable s /\
        real_lebesgue_measurable t
        ==> beal_meas_integrable_on rho s (\r. if r IN t then &1 else &0) /\
            beal_meas_integral_on rho s (\r. if r IN t then &1 else &0) =
            beal_meas_real rho (s INTER t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; GSYM beal_meas_finite; GSYM beal_meas_real] THEN
  SUBST1_TAC(SET_RULE `(t:real->bool) INTER s = s INTER t`) THEN
  ASM_SMT_TAC[BEAL_MEAS_FINITE_SUBSET; REAL_LEBESGUE_MEASURABLE_INTER]);;

(* the integral of a step function de + de * (the number of j < n with x in  *)
(* v j) over a set of finite measure                                         *)
let BEAL_PROF_SUPPORT_LSC_STEP_INTEGRAL = prove
 (`!rho s (v:num->real->bool) de (n:num).
        beal_meas_finite rho s /\ real_lebesgue_measurable s /\
        (!j. real_lebesgue_measurable (v j))
        ==> beal_meas_integrable_on rho s
              (\x. de + de * sum {j | j < n}
                                 (\j. if x IN v j then &1 else &0)) /\
            beal_meas_integral_on rho s
              (\x. de + de * sum {j | j < n}
                                 (\j. if x IN v j then &1 else &0)) =
            beal_meas_real rho s * de +
            de * sum {j | j < n} (\j. beal_meas_real rho (s INTER v j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:num. beal_meas_integrable_on rho s
              (\r. if r IN (v:num->real->bool) j then &1 else &0) /\
            beal_meas_integral_on rho s
              (\r. if r IN v j then &1 else &0) =
            beal_meas_real rho (s INTER v j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_SUPPORT_LSC_INDICATOR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_SUM; BEAL_MEAS_INTEGRABLE_SUM; FINITE_NUMSEG_LT;
    BEAL_MEAS_INTEGRABLE_CONST; BEAL_MEAS_INTEGRABLE_CMUL; BEAL_MEAS_INTEGRAL_ADD;
    BEAL_MEAS_INTEGRABLE_ADD; BEAL_MEAS_INTEGRAL_CONST; BEAL_MEAS_INTEGRAL_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Vitali and Caratheodory for a bounded function.            *)
(* ------------------------------------------------------------------------- *)

(* For a function bounded on a set of finite measure and a measure with a    *)
(* density: a lower semicontinuous majorant arbitrarily close in the         *)
(* integral                                                                  *)
let BEAL_PROF_SUPPORT_LSC_MAJORANT = prove
 (`!rho s f m M e.
           beal_meas rho /\
           real_lebesgue_measurable s /\
           beal_meas_finite rho s /\
           f real_measurable_on (:real) /\
           (!x. x IN s ==> m <= f x /\ f x <= M) /\
           &0 < e
           ==> ?g. g real_measurable_on (:real) /\
                 (!x. x IN s ==> f x <= g x /\ g x <= M) /\
                 (!x y. y < g x ==> ?d. &0 < d /\ !x'. abs (x' - x) < d ==> y < g x') /\
                 beal_meas_integrable_on rho s (\x. g x - f x) /\
                 beal_meas_integral_on rho s (\x. g x - f x) <= e`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `M:real <= m` THENL
   [EXISTS_TAC `\x:real. M:real` THEN
    ASM_SIMP_TAC[REAL_MEASURABLE_ON_CONST; REAL_LE_REFL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rho:real->real`; `s:real->bool`;
                   `\x:real. M - f x`; `\x:real. &0`]
      BEAL_MEAS_INTEGRAL_CONGR) THEN
    ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_CONST; BEAL_MEAS_INTEGRAL_CONST];
    ALL_TAC] THEN
  (* the number n of levels and the step de *)
  MP_TAC(SPEC_ALL BEAL_MEAS_REAL_POS_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e / &2` REAL_ARCH) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o
    SPEC `beal_meas_real rho s * (M - m)`) THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `de = (M - m) / &n` THEN
  SUBGOAL_THEN `&0 < de /\ &n * de = M - m /\
                beal_meas_real rho s * de <= e / &2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "de" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_LT_LDIV_EQ]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq (concl th) &&
      rand(concl th) = `de:real`)) THEN
  (* the open sets *)
  SUBGOAL_THEN
   `?u:num->real->bool.
        !j. real_open (u j) /\
            {x | x IN s /\ m + &j * de < f x} SUBSET u j /\
            beal_meas_real rho
              (s INTER (u j DIFF {x | x IN s /\ m + &j * de < f x})) <
            e / (&2 * (M - m))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    MATCH_MP_TAC BEAL_PROF_SUPPORT_LSC_OPEN_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `{x:real | x IN s /\ m + &j * de < f x} =
        s INTER {x | (f:real->real) x > m + &j * de}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt];
        ASM_SMT_TAC[REAL_LEBESGUE_MEASURABLE_INTER;
          REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_GT]];
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the pointwise bounds on s *)
  SUBGOAL_THEN
   `!x. x IN s
        ==> f x <= m + de * sum {j | j < n}
                      (\j. if x IN (u:num->real->bool) j then &1 else &0) /\
            (m + de * sum {j | j < n} (\j. if x IN u j then &1 else &0)) -
            f x <=
            de + de * sum {j | j < n}
               (\j. if x IN u j DIFF {x | x IN s /\ m + &j * de < f x}
                    then &1 else &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `sum {j | j < n} (\j. if x IN (u:num->real->bool) j then &1 else &0) =
      sum {j | j < n} (\j. if m + &j * de < f x then &1 else &0) +
      sum {j | j < n}
          (\j. if x IN u j DIFF {x | x IN s /\ m + &j * de < f x}
               then &1 else &0)`
    SUBST1_TAC THENL
     [SIMP_TAC[GSYM SUM_ADD; FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[SUM_EQ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:real`; `de:real`; `(f:real->real) x`; `n:num`]
      BEAL_PROF_SUPPORT_LSC_COUNT) THEN
    ASM_SMT_TAC[REAL_LE_MUL; SUM_POS_LE];
    ALL_TAC] THEN
  (* the majorant *)
  EXISTS_TAC
   `\x. min M (m + de * sum {j | j < n}
                   (\j. if x IN (u:num->real->bool) j then &1 else &0))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. real_lebesgue_measurable ((u:num->real->bool) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LEBESGUE_MEASURABLE_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. min M (m + de * sum {j | j < n}
                   (\j. if x IN (u:num->real->bool) j then &1 else &0)))
    real_measurable_on (:real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_MIN THEN
    ASM_SIMP_TAC[REAL_MEASURABLE_ON_CONST; REAL_MEASURABLE_ON_ADD;
      REAL_MEASURABLE_ON_LMUL; BEAL_PROF_SUPPORT_LSC_COUNT_MEASURABLE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* between f and M on s *)
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* lower semicontinuous *)
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_PROF_SUPPORT_LSC_NBHD) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x':real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x':real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `de * sum {j | j < n}
               (\j. if x IN (u:num->real->bool) j then &1 else &0) <=
      de * sum {j | j < n} (\j. if x' IN u j then &1 else &0)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* integrable *)
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_BOUND THEN
    EXISTS_TAC `\r:real. M - m:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `(:real)` THEN ASM_SMT_TAC[REAL_MEASURABLE_ON_SUB];
      ASM_REWRITE_TAC[BEAL_MEAS_INTEGRABLE_CONST];
      ASM_SMT_TAC[BEAL_MEAS_AE_OF_FORALL]];
    DISCH_TAC] THEN
  (* the integral *)
  MP_TAC(ISPECL
   [`rho:real->real`; `s:real->bool`;
    `\j:num. (u:num->real->bool) j DIFF {x | x IN s /\ m + &j * de < f x}`;
    `de:real`; `n:num`] BEAL_PROF_SUPPORT_LSC_STEP_INTEGRAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
    MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_DIFF THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x:real | x IN s /\ m + &j * de < f x} =
      s INTER {x | (f:real->real) x > m + &j * de}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt];
      ASM_SMT_TAC[REAL_LEBESGUE_MEASURABLE_INTER;
        REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_GT]];
    STRIP_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `beal_meas_integral_on rho s (\x. de + de * sum {j | j < n}
    (\j. if x IN (u:num->real->bool) j DIFF {x | x IN s /\ m + &j * de < f x} then &1
    else &0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_MONO_AE; BEAL_MEAS_AE_OF_FORALL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `de * sum {j | j < n}
        (\j. beal_meas_real rho
               (s INTER ((u:num->real->bool) j DIFF
                         {x | x IN s /\ m + &j * de < f x}))) <=
    e / &2`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `de * (&n * e / (&2 * (M - m)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(ISPECL
     [`{j:num | j < n}`;
      `\j. beal_meas_real rho
             (s INTER ((u:num->real->bool) j DIFF
                       {x | x IN s /\ m + &j * de < f x}))`;
      `e / (&2 * (M - m))`] SUM_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[REAL_ARITH `de * (n * x) = (n * de) * x`] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `~(M:real <= m)` THEN CONV_TAC REAL_FIELD]);;

type_invention_error := false;;
