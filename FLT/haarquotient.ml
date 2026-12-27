(* ========================================================================= *)
(* Generic tools of measure theory and of Haar measures.                     *)
(*                                                                           *)
(* Measure tools: the integral of a series of nonnegative functions          *)
(* (MEASURE_REAL_INTEGRAL_SERIES_POS,                                        *)
(* MEASURE_REAL_INTEGRAL_SERIES_POS_TRANSFER), restriction to a measurable   *)
(* set (MEASURE_NULL_RESTRICT), density measures (DENSITY_MEASURE,           *)
(* DENSITY_MEASURE_POS, MEASURE_REAL_INTEGRAL_DENSITY,                       *)
(* MEASURE_NULL_DENSITY_POS), almost everywhere statements under pushforward *)
(* (MEASURE_AE_PUSHFORWARD) and fundamental domains                          *)
(* (FUNDAMENTAL_DOMAIN_AE_UNIQUE; FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ: an    *)
(* invariant nonnegative function has the same integral over two fundamental *)
(* domains of a countable group).                                            *)
(* IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0: over a            *)
(* fundamental domain of a countable subgroup gam of an abelian group, the   *)
(* integral of xi * f is 0 for a character xi that is trivial on gam and a   *)
(* gam-invariant f that is right invariant under an element t with xi t <>   *)
(* 1.                                                                        *)
(*                                                                           *)
(* Haar tools, on a second countable group: a Haar measure is sigma-finite   *)
(* (HAAR_MEASURE_SIGMA_FINITE), a right invariant Haar measure is preserved  *)
(* by inversion (HAAR_MEASURE_PUSHFORWARD_INV), and two Haar measures agree  *)
(* up to a positive factor (HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE). One-use  *)
(* helpers are local (let ... in).                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 53 of the 325 theorems of this file are kept. *)

needs "FLT/haarmeasure.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic measure tools.                                                    *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_SERIES_POS = prove
 (`!(m:A measure_space) (f:num->A->real).
        (!n. measure_real_integrable m (f n)) /\
        (!n x. x IN measure_carrier m ==> &0 <= f n x) /\
        (!x. x IN measure_carrier m ==> real_summable (from 0) (\n. f n x)) /\
        real_summable (from 0) (\n. measure_real_integral m (f n))
        ==> measure_real_integrable m
             (\x. real_infsum (from 0) (\n. f n x)) /\
            measure_real_integral m (\x. real_infsum (from 0) (\n. f n x)) =
            real_infsum (from 0) (\n. measure_real_integral m (f n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = \k (x:A). sum (from 0 INTER (0..k))
                              (\n. (f:num->A->real) n x)` THEN
  SUBGOAL_THEN
   `!k. measure_real_integrable m ((S:num->A->real) k) /\
        measure_real_integral m (S k) =
        sum (from 0 INTER (0..k)) (\n. measure_real_integral m (f n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_SUM; FINITE_INTER_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x. x IN measure_carrier m
          ==> &0 <= (S:num->A->real) k x /\ S k x <= S (SUC k) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "S" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_SIMP_TAC[FINITE_INTER_NUMSEG; SUBSET; IN_INTER; IN_NUMSEG;
                   IN_FROM] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `S:num->A->real`;
                 `real_infsum (from 0)
                   (\n. measure_real_integral m ((f:num->A->real) n))`]
    MEASURE_MONOTONE_CONVERGENCE_POS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_PARTIAL_SUMS_LE_INFSUM; MEASURE_REAL_INTEGRAL_POS_LE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `measure_ae m (\x:A. g x = real_infsum (from 0)
                                (\n. (f:num->A->real) n x))`
  ASSUME_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n. (S:num->A->real) n x` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    EXPAND_TAC "S" THEN ASM_SIMP_TAC[GSYM real_sums; REAL_SUMS_INFSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`;
                 `\x:A. real_infsum (from 0) (\n. (f:num->A->real) n x)`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\k. measure_real_integral m ((S:num->A->real) k)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; GSYM real_sums;
                  REAL_SUMS_INFSUM]);;

(* The integrals of nonnegative functions whose pointwise sum is integrable  *)
(* are summable.                                                             *)

let MEASURE_REAL_INTEGRAL_SERIES_POS_SUMMABLE = prove
 (`!(m:A measure_space) (g:num->A->real) (fs:A->real).
        (!n. measure_real_integrable m (g n)) /\
        (!n x. x IN measure_carrier m ==> &0 <= g n x) /\
        (!x. x IN measure_carrier m
             ==> ((\n. g n x) real_sums fs x) (from 0)) /\
        measure_real_integrable m fs
        ==> real_summable (from 0) (\n. measure_real_integral m (g n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n. measure_real_integral m ((g:num->A->real) n)`; `0`;
    `measure_real_integral m (fs:A->real)`]
   REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[LE_0] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POS_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_SUM; FINITE_NUMSEG; MEASURE_REAL_INTEGRAL_LE_AE;
    MEASURE_AE_TRIVIAL; REAL_INFSUM_UNIQUE; REAL_PARTIAL_SUMS_LE_INFSUM; FROM_INTER_NUMSEG;
    REAL_SUMS_SUMMABLE]);;

let MEASURE_NULL_RESTRICT = prove
 (`!(m:A measure_space) (s:A->bool) (k:A->bool).
        s IN measure_sets m
        ==> (measure_null (restrict_measure m s) k <=>
             measure_null m k /\ k SUBSET s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[measure_null; RESTRICT_MEASURE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let DENSITY_MEASURE_IN_UNIONS_SEQ = prove
 (`!(x:A) (a:num->A->bool).
      x IN UNIONS {a n | n IN (:num)} <=> ?n. x IN a n`,
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]);;

let DENSITY_MEASURE_CUT_SERIES = prove
 (`!(m:A measure_space) (f:A->real) (a:num->A->bool).
      measure_measurable m (lift o f) /\
      (!x. x IN measure_carrier m ==> &0 <= f x) /\
      (!n. a n IN measure_sets m) /\
      (!i j. ~(i = j) ==> DISJOINT (a i) (a j))
      ==> (measure_real_integrable m
            (\x. if x IN UNIONS {a n | n IN (:num)} then f x else &0) <=>
           (!n. measure_real_integrable m
                 (\x. if x IN a n then f x else &0)) /\
           real_summable (from 0)
            (\n. measure_real_integral m
                  (\x. if x IN a n then f x else &0))) /\
          (measure_real_integrable m
            (\x. if x IN UNIONS {a n | n IN (:num)} then f x else &0)
           ==> ((\n. measure_real_integral m
                      (\x. if x IN a n then f x else &0)) real_sums
                measure_real_integral m
                 (\x. if x IN UNIONS {a n | n IN (:num)} then f x else &0))
               (from 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY]) THEN
  ABBREV_TAC `u = UNIONS {(a:num->A->bool) n | n IN (:num)}` THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier m
        ==> ((\n. if x IN (a:num->A->bool) n then (f:A->real) x else &0)
             real_sums (if x IN u then f x else &0)) (from 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[DENSITY_MEASURE_IN_UNIONS_SEQ] THEN
    ASM_CASES_TAC `?n. x IN (a:num->A->bool) n` THEN ASM_SIMP_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_TAC `k:num`) THEN
      MP_TAC(ISPECL
       [`\n. if x IN (a:num->A->bool) n then (f:A->real) x else &0`;
        `{k:num}`; `from 0`] REAL_SERIES_FINITE_SUPPORT) THEN
      SUBGOAL_THEN `{k:num} INTER from 0 = {k}` SUBST1_TAC THENL
       [ASM_SIMP_TAC[EXTENSION; IN_INTER; IN_FROM; LE_0];
        ALL_TAC] THEN
      ASM_SMT_TAC[FINITE_SING; SUM_SING];
      FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
      ASM_REWRITE_TAC[REAL_SERIES_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN measure_carrier m
          ==> &0 <= (if x IN (a:num->A->bool) n then (f:A->real) x else &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_measurable m
         (lift o (\x. if x IN (a:num->A->bool) n then (f:A->real) x
                      else &0))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN measure_carrier m
          ==> (if x IN (a:num->A->bool) n then (f:A->real) x else &0) <=
              (if x IN u then f x else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DENSITY_MEASURE_IN_UNIONS_SEQ];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(b ==> a /\ c) /\ (a ==> b) ==> (a <=> b) /\ (a ==> c)`) THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\n x. if x IN (a:num->A->bool) n then (f:A->real) x else &0`]
      MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
    ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON; REAL_INFSUM_UNIQUE; REAL_SUMS_INFSUM];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m
           (\x. if x IN (a:num->A->bool) n then (f:A->real) x else &0)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_POS_MONO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_SERIES_POS_SUMMABLE THEN
    EXISTS_TAC `\x. if x IN u then (f:A->real) x else &0` THEN
    ASM_SIMP_TAC[]]);;

let DENSITY_MEASURE_CUT_SIGMA = prove
 (`!(m:A measure_space) (q:A->bool).
      q IN measure_sets m
      ==> UNIONS {s | s SUBSET measure_carrier m /\
                      s INTER q IN measure_sets m} = measure_carrier m /\
          sigma_algebra {s | s SUBSET measure_carrier m /\
                             s INTER q IN measure_sets m}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[UNIONS_SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC(SET_RULE `(c:A->bool) IN d ==> c SUBSET UNIONS d`) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; SUBSET_REFL; SET_RULE `(q:A->bool) SUBSET c ==> c INTER q = q`]];
    DISCH_THEN(fun th -> REWRITE_TAC[sigma_algebra; th])] THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SET_RULE `(q:A->bool) SUBSET c ==> c INTER q = q`];
    X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[SUBSET_DIFF] THEN
    SUBGOAL_THEN
     `(measure_carrier (m:A measure_space) DIFF t) INTER q =
      q DIFF (t INTER q)`
    SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[MEASURE_SETS_DIFF]];
    X_GEN_TAC `c:(A->bool)->bool` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_UNIONS] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[INTER_UNIONS; MEASURE_SETS_UNIONS; SIMPLE_IMAGE; COUNTABLE_IMAGE; SUBSET;
        FORALL_IN_IMAGE]]]);;

let DENSITY_MEASURE =
  prove
   (`!(m:A measure_space) (f:A->real).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x)
        ==> measure_carrier(density_measure m f) = measure_carrier m /\
            measure_sets(density_measure m f) =
            {s | s SUBSET measure_carrier m /\
                 s INTER {x | x IN measure_carrier m /\ &0 < f x} IN
                 measure_sets m} /\
            measure_finite(density_measure m f) =
            {s | s IN measure_sets(density_measure m f) /\
                 measure_real_integrable
                  (restrict_measure m
                    (s INTER {x | x IN measure_carrier m /\ &0 < f x})) f} /\
            measure_value(density_measure m f) =
            (\s. if s IN measure_finite(density_measure m f)
                 then measure_real_integral
                       (restrict_measure m
                         (s INTER {x | x IN measure_carrier m /\ &0 < f x})) f
                 else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[density_measure; LET_DEF; LET_END_DEF] THEN
    ABBREV_TAC `q = {x | x IN measure_carrier m /\ &0 < (f:A->real) x}` THEN
    SUBGOAL_THEN `(q:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_MEASURABLE_REAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN q ==> x IN measure_carrier m /\ &0 < (f:A->real) x`
    ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s x. x IN measure_carrier m
            ==> &0 <= (if x IN s INTER q then (f:A->real) x else &0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    ABBREV_TAC
     `ds = {s | s SUBSET measure_carrier m /\
                s INTER q IN measure_sets (m:A measure_space)}` THEN
    SUBGOAL_THEN
     `UNIONS ds = measure_carrier (m:A measure_space) /\
      sigma_algebra (ds:(A->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[DENSITY_MEASURE_CUT_SIGMA];
      ALL_TAC] THEN
    ABBREV_TAC
     `df = {s | s IN ds /\
                measure_real_integrable
                 (restrict_measure m (s INTER q)) (f:A->real)}` THEN
    ABBREV_TAC
     `v = \s. if s IN df
              then measure_real_integral
                    (restrict_measure m (s INTER q)) (f:A->real)
              else &0` THEN
    SUBGOAL_THEN `!s:A->bool. s IN df ==> s IN ds` ASSUME_TAC THENL
     [EXPAND_TAC "df" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s:A->bool. s IN ds
          ==> s SUBSET measure_carrier m /\ s INTER q IN measure_sets m /\
              (s IN df <=>
               measure_real_integrable m
                (\x. if x IN s INTER q then (f:A->real) x else &0)) /\
              (v:(A->bool)->real) s =
              measure_real_integral m (\x. if x IN s INTER q then f x else &0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(s:A->bool) SUBSET measure_carrier m /\ s INTER q IN measure_sets m`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(s:A->bool) IN ds` THEN EXPAND_TAC "ds" THEN
        SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `f:A->real` o
        MATCH_MP MEASURE_REAL_INTEGRAL_RESTRICT) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "df" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
        EXPAND_TAC "v" THEN EXPAND_TAC "df" THEN
        ASM_SMT_TAC[measure_real_integral]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_sets(measure_space(ds,df,v)) = ds /\
      measure_finite(measure_space(ds,df,v)) = df /\
      measure_value(measure_space(ds,df,v)) = (v:(A->bool)->real)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_SPACE_COMPONENTS THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_SMT_TAC[];
        SUBGOAL_THEN `({}:A->bool) IN ds` ASSUME_TAC THENL
         [EXPAND_TAC "ds" THEN
          REWRITE_TAC[IN_ELIM_THM; EMPTY_SUBSET; INTER_EMPTY;
                      MEASURE_SETS_EMPTY];
          ASM_SIMP_TAC[INTER_EMPTY; NOT_IN_EMPTY; MEASURE_REAL_INTEGRAL_ZERO]];
        ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POS_LE];
        EXPAND_TAC "v" THEN SIMP_TAC[];
        X_GEN_TAC `a:num->A->bool` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `!n. (a:num->A->bool) n SUBSET measure_carrier m /\
              a n INTER q IN measure_sets m`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `UNIONS {(a:num->A->bool) n INTER q | n IN (:num)} =
          UNIONS {a n | n IN (:num)} INTER q`
        ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `UNIONS {(a:num->A->bool) n | n IN (:num)} IN ds`
        ASSUME_TAC THENL
         [EXPAND_TAC "ds" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
           [ASM_REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC];
            MP_TAC(ISPECL [`m:A measure_space`; `\n. (a:num->A->bool)
              n INTER q`]
              MEASURE_SETS_UNIONS_SEQ) THEN
            ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`;
                       `\n. (a:num->A->bool) n INTER q`]
                         DENSITY_MEASURE_CUT_SERIES) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [REPEAT STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
          ASM_REWRITE_TAC[] THEN SET_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!n. (a:num->A->bool) n IN df <=>
              measure_real_integrable m
               (\x. if x IN a n INTER q then (f:A->real) x else &0)`
        (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `!n. (v:(A->bool)->real) (a n) =
              measure_real_integral m
               (\x. if x IN (a:num->A->bool) n INTER q then (f:A->real) x
                    else &0)`
        (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`r:A->bool`; `t:A->bool`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(t:A->bool) IN ds` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `(v:(A->bool)->real) t = &0` THEN
        UNDISCH_TAC `(t:A->bool) IN df` THEN
        ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
        MP_TAC(ISPECL [`m:A measure_space`;
          `\x. if x IN t INTER q then (f:A->real) x else &0`]
          MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
        ASM_SIMP_TAC[measure_ae] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `(t:A->bool) IN ds` THEN EXPAND_TAC "ds" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[MEASURE_NULL_COMPLETE]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_carrier]);;

let DENSITY_MEASURE_POS = prove
 (`!(m:A measure_space) (f:A->real).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 < f x)
        ==> measure_carrier(density_measure m f) = measure_carrier m /\
            measure_sets(density_measure m f) = measure_sets m /\
            measure_finite(density_measure m f) =
            {s | s IN measure_sets m /\
                 measure_real_integrable (restrict_measure m s) f} /\
            measure_value(density_measure m f) =
            (\s. if s IN measure_sets m /\
                    measure_real_integrable (restrict_measure m s) f
                 then measure_real_integral (restrict_measure m s) f
                 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DENSITY_MEASURE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ &0 < (f:A->real) x} = measure_carrier m`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET measure_carrier (m:A measure_space) /\
        s INTER measure_carrier m IN measure_sets m <=>
        s IN measure_sets m`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER;
                  SET_RULE `(s:A->bool) SUBSET c ==> s INTER c = s`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SET_RULE `{s:A->bool | s IN t} = t`; FUN_EQ_THM;
                  IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `s:A->bool` THEN
  ASM_CASES_TAC `(s:A->bool) IN measure_sets m` THEN
  ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER;
               SET_RULE `(s:A->bool) SUBSET c ==> s INTER c = s`]);;

let MEASURE_REAL_INTEGRAL_DENSITY_LE_INV_MUL = prove
 (`!(c:real) (y:real) (z:real).
      &0 < c /\ c <= y /\ &0 <= z ==> z <= inv c * (y * z)`,
  ASM_SMT_TAC[REAL_MUL_SYM; real_div; REAL_LE_RDIV_EQ; REAL_LE_LMUL]);;

let MEASURE_REAL_INTEGRAL_DENSITY_DENSITY_SETS = prove
 (`!(m:A measure_space) (f:A->real).
      measure_measurable m (lift o f) /\
      (!x. x IN measure_carrier m ==> &0 <= f x)
      ==> measure_carrier(density_measure m f) = measure_carrier m /\
          (!s. s IN measure_sets m
               ==> s IN measure_sets(density_measure m f) /\
                   (s IN measure_finite(density_measure m f) <=>
                    measure_real_integrable m
                     (\x. if x IN s then f x else &0)) /\
                   measure_value(density_measure m f) s =
                   measure_real_integral m
                    (\x. if x IN s then f x else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DENSITY_MEASURE] THEN
  X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
  ABBREV_TAC `q = {x | x IN measure_carrier m /\ &0 < (f:A->real) x}` THEN
  SUBGOAL_THEN `(q:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_MEASURABLE_REAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->bool) INTER q IN measure_sets m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_SETS_INTER]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:A->real` o
    MATCH_MP MEASURE_REAL_INTEGRAL_RESTRICT) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\x. if x IN s INTER q then (f:A->real) x else &0`;
    `\x. if x IN s then (f:A->real) x else &0`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXPAND_TAC "q" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    STRIP_TAC] THEN
  ASM_SMT_TAC[measure_real_integral; MEASURE_SETS_SUBSET_CARRIER]);;

let MEASURE_REAL_INTEGRAL_DENSITY_DENSITY_STEPS = prove
 (`!(m:A measure_space) (f:A->real) (e:num->A->bool) (c:num->real) k.
      measure_measurable m (lift o f) /\
      (!x. x IN measure_carrier m ==> &0 <= f x) /\
      FINITE k /\
      (!i. i IN k ==> e i IN measure_sets m /\
                      e i IN measure_finite(density_measure m f) /\
                      &0 <= c i)
      ==> measure_real_integrable (density_measure m f)
           (\x. sum k (\i. if x IN e i then c i else &0)) /\
          measure_real_integrable m
           (\x. sum k (\i. if x IN e i then c i else &0) * f x) /\
          measure_real_integral (density_measure m f)
           (\x. sum k (\i. if x IN e i then c i else &0)) =
          measure_real_integral m
           (\x. sum k (\i. if x IN e i then c i else &0) * f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MEASURE_REAL_INTEGRAL_DENSITY_DENSITY_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> measure_real_integrable m
             (\x. if x IN (e:num->A->bool) i then (f:A->real) x else &0) /\
            measure_value (density_measure m f) (e i) =
            measure_real_integral m (\x. if x IN e i then f x else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`density_measure (m:A measure_space) f`; `e:num->A->bool`;
                 `c:num->real`; `k:num->bool`]
                   MEASURE_REAL_INTEGRAL_STEPS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\i x. (c:num->real) i *
           (if x IN (e:num->A->bool) i then (f:A->real) x else &0)`;
    `k:num->bool`] MEASURE_REAL_INTEGRAL_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\x. sum k (\i. if x IN (e:num->A->bool) i then (c:num->real) i
                    else &0) * (f:A->real) x`;
    `\x. sum k (\i. (c:num->real) i *
           (if x IN (e:num->A->bool) i then (f:A->real) x else &0))`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ASM_SMT_TAC[SUM_RMUL; SUM_EQ; MEASURE_REAL_INTEGRAL_LMUL]);;

let MEASURE_REAL_INTEGRAL_DENSITY =
  prove
   (`!(m:A measure_space) (f:A->real) (u:A->real).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        measure_measurable m (lift o u) /\
        (!x. x IN measure_carrier m ==> &0 <= u x)
        ==> (measure_real_integrable (density_measure m f) u <=>
             measure_real_integrable m (\x. u x * f x)) /\
            measure_real_integral (density_measure m f) u =
            measure_real_integral m (\x. u x * f x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `measure_real_integrable (density_measure m f) (u:A->real) \/
      measure_real_integrable m (\x. u x * (f:A->real) x)`
    THENL
     [ALL_TAC;
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
      ASM_REWRITE_TAC[measure_real_integral]] THEN
    MP_TAC(SPEC_ALL MEASURE_REAL_INTEGRAL_DENSITY_DENSITY_SETS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n k. {x | x IN measure_carrier m /\
                 &k * inv(&2 pow n) <= (u:A->real) x} IN measure_sets m`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_MEASURABLE_REAL; MEASURE_SETS_LE_FROM_GT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n k. 1 <= k
            ==> {x | x IN measure_carrier m /\
                     &k * inv(&2 pow n) <= (u:A->real) x}
                IN measure_finite(density_measure m f)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [MP_TAC(ISPECL [`density_measure (m:A measure_space) f`; `u:A->real`]
          MEASURE_REAL_DYADIC_STEPS) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT1);
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `&0 < (&k:real) * inv(&2 pow n)` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LT_MUL THEN
          SIMP_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; REAL_POW_LT; ARITH] THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC
         `{x | x IN measure_carrier m /\
               &k * inv(&2 pow n) <= (u:A->real) x}`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC THEN
          ASM_REWRITE_TAC[]] THEN
        MP_TAC(ISPECL [`m:A measure_space`;
          `\x. if x IN {x | x IN measure_carrier m /\
                            &k * inv(&2 pow n) <= (u:A->real) x}
               then (f:A->real) x else &0`;
          `\x. inv(&k * inv(&2 pow n)) * ((u:A->real) x * (f:A->real) x)`]
          MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO];
            ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
            ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_DENSITY_LE_INV_MUL;
              REAL_LE_MUL; REAL_LE_INV_EQ]];
          SIMP_TAC[]]];
      ALL_TAC] THEN
    ABBREV_TAC
     `s = \n x. sum(1..n * 2 EXP n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow n) <= (u:A->real) x}
                      then inv(&2 pow n) else &0)` THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable (density_measure m f) ((s:num->A->real) n) /\
          measure_real_integrable m (\x. s n x * (f:A->real) x) /\
          measure_real_integral (density_measure m f) (s n) =
          measure_real_integral m (\x. s n x * f x)`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "s" THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_DENSITY_DENSITY_STEPS; FINITE_NUMSEG; IN_NUMSEG;
        REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. x IN measure_carrier m
            ==> &0 <= (s:num->A->real) n x /\ s n x <= s (SUC n) x /\
                s n x <= u x`
    ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM_SIMP_TAC[IN_ELIM_THM; DYADIC_SUM_FLOOR; DYADIC_FLOOR_MONO;
        DYADIC_FLOOR_BOUNDS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier m
          ==> ((\n. (s:num->A->real) n x) ---> u x) sequentially`
    ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM_SIMP_TAC[IN_ELIM_THM; DYADIC_SUM_FLOOR; DYADIC_FLOOR_LIMIT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?b. !n. measure_real_integral m
               (\x. (s:num->A->real) n x * (f:A->real) x) <= b`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [EXISTS_TAC `measure_real_integral (density_measure m f)
         (u:A->real)` THEN
        ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_POS_MONO;
          MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
        EXISTS_TAC
         `measure_real_integral m (\x. (u:A->real) x * (f:A->real) x)` THEN
        ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_POS_MONO;
          MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE; REAL_LE_MUL; REAL_LE_RMUL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`density_measure (m:A measure_space) f`;
      `s:num->A->real`; `u:A->real`; `b:real`]
      MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\n x. (s:num->A->real) n x * (f:A->real) x`;
      `\x. (u:A->real) x * (f:A->real) x`; `b:real`]
      MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_RMUL; REALLIM_RMUL];
      STRIP_TAC] THEN
    ASM_SMT_TAC[REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY]);;

let MEASURE_NULL_DENSITY_POS = prove
 (`!(m:A measure_space) (f:A->real) (n:A->bool).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 < f x)
        ==> (measure_null (density_measure m f) n <=> measure_null m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_null (density_measure (m:A measure_space) (f:A->real))
                 (n:A->bool) <=>
    n IN measure_sets m /\
    measure_real_integrable (restrict_measure m n) f /\
    measure_real_integral (restrict_measure m n) f = &0`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[measure_null; IN_ELIM_THM; DENSITY_MEASURE_POS] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `!x:A. x IN n ==> &0 < (f:A->real) x` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) (n:A->bool)`;
                   `f:A->real`] MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[measure_ae; MEASURE_NULL_RESTRICT; RESTRICT_MEASURE] THEN
    ASM_SMT_TAC[MEASURE_NULL_SUBSET];
    DISCH_TAC THEN
    SUBGOAL_THEN `(n:A->bool) IN measure_sets (m:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[MEASURE_NULL_IMP_SETS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) (n:A->bool)`;
                   `\x:A. (&0:real)`; `f:A->real`; `n:A->bool`]
      MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
    ASM_SMT_TAC[MEASURE_NULL_RESTRICT; MEASURE_REAL_INTEGRAL_ZERO;
      RESTRICT_MEASURE]]);;

let MEASURE_AE_PUSHFORWARD =
  prove
   (`!(f:A->B) u (m:A measure_space) (P:B->bool).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> (measure_ae (pushforward_measure f u m) P <=>
             measure_ae m (\x. P(f x)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
    EQ_TAC THENL
     [REWRITE_TAC[measure_ae; measure_null] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:B->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(n:B->bool) SUBSET u /\
        {x | x IN measure_carrier m /\ (f:A->B) x IN n} IN measure_finite m`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `(n:B->bool) IN measure_finite (pushforward_measure (f:A->B) u m)`
        THEN ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      EXISTS_TAC `{x | x IN measure_carrier m /\ (f:A->B) x IN n}` THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{y:B | y IN u /\ ~P y}` THEN
    SUBGOAL_THEN `{y:B | y IN u /\ ~P y} SUBSET u` ASSUME_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_null (m:A measure_space)
       {x | x IN measure_carrier m /\ (f:A->B) x IN u /\ ~P(f x)}`
    MP_TAC THENL
     [ASM_SMT_TAC[MEASURE_NULL_SUBSET];
      REWRITE_TAC[measure_null] THEN STRIP_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let FUNDAMENTAL_DOMAIN_AE_UNIQUE = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) (u:A->bool).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        fundamental_domain (group_carrier H) act m u
        ==> measure_ae m (\x. ?!z. z IN group_carrier H /\ act z x IN u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dj"))) THEN
  SUBGOAL_THEN
   `?en:num->B. (!i. en i IN group_carrier H) /\
                (!z. z IN group_carrier H ==> ?i. en i = z)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COUNTABLE_AS_IMAGE; GROUP_ID; IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae m
     (\x:A. (?z. z IN group_carrier H /\ (act:B->A->A) z x IN u) /\
            !i j. act ((en:num->B) i) x IN u /\ act (en j) x IN u
                  ==> en i = en j)`
  MP_TAC THENL
   [REWRITE_TAC[MEASURE_AE_AND; MEASURE_AE_COUNTABLE] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `(en:num->B) i = en j` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "dj" (MP_TAC o SPECL
     [`group_inv H ((en:num->B) i)`; `group_inv H ((en:num->B) j)`]) THEN
    ASM_SMT_TAC[GROUP_INV; GROUP_INV_EQ; MEASURE_AE_MONO;
      MEASURE_AE_NULL; IN_IMAGE; GROUP_ACTION_LINV];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_AE_MONO]);;

let MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ = prove
 (`!(m:A measure_space) (f:A->real) (g:A->real).
        measure_ae m (\x. f x = g x)
        ==> (measure_real_integrable m f <=> measure_real_integrable m g) /\
            measure_real_integral m f = measure_real_integral m g`,
  ASM_SMT_TAC[MEASURE_AE_MONO; MEASURE_REAL_INTEGRAL_AE_EQ;
    measure_real_integral]);;

(* Integrability and integral of a vector function from its components.     *)

let MEASURE_INTEGRAL_EQ_COMPONENTWISE = prove
 (`!(m:A measure_space) (n:B measure_space) (f:A->real^N) (g:B->real^N).
        (!i. 1 <= i /\ i <= dimindex(:N)
             ==> (measure_real_integrable m (\x. f x$i) <=>
                  measure_real_integrable n (\x. g x$i)) /\
                 measure_real_integral m (\x. f x$i) =
                 measure_real_integral n (\x. g x$i))
        ==> (measure_integrable m f <=> measure_integrable n g) /\
            measure_integral m f = measure_integral n g`,
  ASM_SMT_TAC[measure_integrable; measure_integral; CART_EQ; LAMBDA_BETA]);;

let MEASURE_REAL_INTEGRAL_SERIES_POS_TRANSFER = prove
 (`!(m:A measure_space) (g:num->A->real) (h:num->A->real) (fs:A->real)
    (ft:A->real).
        (!n. measure_real_integrable m (g n)) /\
        (!n. measure_real_integrable m (h n)) /\
        (!n. measure_real_integral m (h n) = measure_real_integral m (g n)) /\
        (!n x. x IN measure_carrier m ==> &0 <= g n x /\ &0 <= h n x) /\
        (!x. ((\n. g n x) real_sums fs x) (from 0)) /\
        (!x. ((\n. h n x) real_sums ft x) (from 0)) /\
        measure_real_integrable m fs
        ==> measure_real_integrable m ft /\
            measure_real_integral m ft = measure_real_integral m fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. real_infsum (from 0) (\n. (g:num->A->real) n x)) = fs /\
    (\x:A. real_infsum (from 0) (\n. (h:num->A->real) n x)) = ft`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_INFSUM_UNIQUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. real_summable (from 0) (\n. (g:num->A->real) n x) /\
          real_summable (from 0) (\n. (h:num->A->real) n x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[real_summable] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 0)
      (\n. measure_real_integral m ((g:num->A->real) n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_SERIES_POS_SUMMABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:num->A->real`]
    MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:num->A->real`]
    MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_AETRANS = prove
 (`!(f:A->A) (m:A measure_space) (P:A->bool).
      (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
      pushforward_measure f (measure_carrier m) m = m /\
      measure_ae m P
      ==> measure_ae m (\x. P(f x))`,
  ASM_SMT_TAC[MEASURE_AE_PUSHFORWARD]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_CNT1 = prove
 (`!(en:num->B) (gm:B->bool) (P:B->bool) (z0:B).
      (!i. en i IN gm) /\ (!z. z IN gm ==> ?i. en i = z) /\
      z0 IN gm /\ P z0 /\ (!z. z IN gm /\ P z ==> z = z0)
      ==> ((\n. if (!k. k < n ==> ~(en k = en n)) /\ P(en n)
                then &1 else &0) real_sums &1) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?i. (en:num->B) i = z0` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n:num. ((!k. k < n ==> ~((en:num->B) k = en n)) /\ P(en n)) <=>
            n = n0`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. if n = n0 then (&1:real) else &0`;
                 `{n0:num}`; `from 0`] REAL_SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{n0:num} INTER from 0 = {n0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_FROM; LE_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_SING; SUM_SING; IN_SING]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_CNT2 = prove
 (`!(en:num->B) (gm:B->bool) (P:B->bool) (b:bool) (c:real).
      (!i. en i IN gm) /\ (!z. z IN gm ==> ?i. en i = z) /\
      (b ==> ?!z. z IN gm /\ P z)
      ==> ((\n. if b /\ (!k. k < n ==> ~(en k = en n)) /\ P(en n)
                then c else &0) real_sums (if b then c else &0)) (from 0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN
  ASM_REWRITE_TAC[REAL_SERIES_0; EXISTS_UNIQUE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`en:num->B`; `gm:B->bool`; `P:B->bool`; `z:B`]
         FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_CNT1) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP REAL_SERIES_LMUL) THEN
  REWRITE_TAC[COND_RAND; REAL_MUL_RID; REAL_MUL_RZERO]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_PREIM = prove
 (`!(f:A->A) (m:A measure_space) (e:A->bool).
      (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
      pushforward_measure f (measure_carrier m) m = m /\
      e IN measure_sets m
      ==> {x | x IN measure_carrier m /\ f x IN e} IN measure_sets m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\a:(A->bool)->bool. (e:A->bool) IN a` o
             CONJUNCT1) THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_TRANSL = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (t:A->bool)
  (f:A->real) (gd:A->bool) (b:bool) (z:B).
      group_action H (measure_carrier m) act /\
      z IN group_carrier H /\
      pushforward_measure (act z) (measure_carrier m) m = m /\
      s IN measure_sets m /\ t IN measure_sets m /\
      measure_measurable m (lift o f) /\
      (!x. x IN measure_carrier m ==> &0 <= f x) /\
      (!x. x IN measure_carrier m ==> f(act z x) = f x) /\
      measure_real_integrable m (\x. if x IN s then f x else &0) /\
      measure_ae m gd /\ measure_ae m (\x. gd(act z x))
      ==> measure_real_integrable m
            (\x. if gd x /\ b /\ act z x IN t
                 then (if x IN s then f x else &0) else &0) /\
          measure_real_integrable m
            (\y. if gd y /\ b /\ act (group_inv H z) y IN s
                 then (if y IN t then f y else &0) else &0) /\
          measure_real_integral m
            (\y. if gd y /\ b /\ act (group_inv H z) y IN s
                 then (if y IN t then f y else &0) else &0) =
          measure_real_integral m
            (\x. if gd x /\ b /\ act z x IN t
                 then (if x IN s then f x else &0) else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier m
          ==> (act:B->A->A) z x IN measure_carrier m`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
  ASM_CASES_TAC `b:bool` THEN
  ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN
  SUBGOAL_THEN
   `{x:A | x IN measure_carrier m /\ (act:B->A->A) z x IN t}
    IN measure_sets m`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_PREIM; ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m
     (\x:A. if x IN {x | x IN measure_carrier m /\ (act:B->A->A) z x IN t}
            then (if x IN s then (f:A->real) x else &0) else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_POS_MONO; MEASURE_MEASURABLE_REAL_CASES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. if x IN {x | x IN measure_carrier m /\ (act:B->A->A) z x IN t}
           then (if x IN s then (f:A->real) x else &0) else &0`;
    `\x:A. if gd x /\ (act:B->A->A) z x IN t
           then (if x IN s then (f:A->real) x else &0) else &0`]
   MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MEASURE_AE_MONO];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`(act:B->A->A) z`; `measure_carrier m:A->bool`; `m:A measure_space`;
    `\y:A. if gd y /\ (act:B->A->A) (group_inv H z) y IN s
           then (if y IN t then (f:A->real) y else &0) else &0`]
   MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. if gd x /\ (act:B->A->A) z x IN t
           then (if x IN s then (f:A->real) x else &0) else &0`;
    `(\y:A. if gd y /\ (act:B->A->A) (group_inv H z) y IN s then (if y IN t then
     (f:A->real) y else &0) else &0) o act z`]
   MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN MEASURE_AE_ASSUMS_TAC THEN
  ASM_SMT_TAC[GROUP_ACTION_LINV; o_THM]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_UNIQINV = prove
 (`!(H:B group) (P:B->bool).
      (?!w. w IN group_carrier H /\ P w)
      ==> (?!z. z IN group_carrier H /\ P(group_inv H z))`,
  ASM_SMT_TAC[GROUP_INV; GROUP_INV_INV]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_FDCORE0 = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (t:A->bool)
  (f:A->real) (gd:A->bool) (en:num->B).
      group_action H (measure_carrier m) act /\
      (!z. z IN group_carrier H
           ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
      s IN measure_sets m /\ t IN measure_sets m /\
      measure_measurable m (lift o f) /\
      (!x. x IN measure_carrier m ==> &0 <= f x) /\
      (!z x. z IN group_carrier H /\ x IN measure_carrier m
             ==> f(act z x) = f x) /\
      measure_real_integrable m (\x. if x IN s then f x else &0) /\
      (!i. en i IN group_carrier H) /\
      (!z. z IN group_carrier H ==> ?i. en i = z) /\
      measure_ae m gd /\
      (!z. z IN group_carrier H ==> measure_ae m (\x. gd(act z x))) /\
      (!x. gd x ==> (?!z. z IN group_carrier H /\ act z x IN s) /\
                    (?!z. z IN group_carrier H /\ act z x IN t))
      ==> measure_real_integrable m (\x. if x IN t then f x else &0) /\
          measure_real_integral m (\x. if x IN t then f x else &0) =
          measure_real_integral m (\x. if x IN s then f x else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`H:B group`; `act:B->A->A`; `m:A measure_space`; `s:A->bool`;
    `t:A->bool`; `f:A->real`; `gd:A->bool`;
    `!k. k < n ==> ~((en:num->B) k = en n)`; `(en:num->B) n`]
   FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_TRANSL)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. if x IN s then (f:A->real) x else &0`;
                 `\x:A. if gd x then (if x IN s then (f:A->real) x else &0)
                        else &0`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\n (x:A). if gd x /\ (!k. k < n ==> ~((en:num->B) k = en n)) /\
                  (act:B->A->A) (en n) x IN t
               then (if x IN s then (f:A->real) x else &0) else &0`;
    `\n (y:A). if gd y /\ (!k. k < n ==> ~((en:num->B) k = en n)) /\
                  (act:B->A->A) (group_inv H (en n)) y IN s
               then (if y IN t then (f:A->real) y else &0) else &0`;
    `\x:A. if gd x then (if x IN s then (f:A->real) x else &0) else &0`;
    `\y:A. if gd y then (if y IN t then (f:A->real) y else &0) else &0`]
   MEASURE_REAL_INTEGRAL_SERIES_POS_TRANSFER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      X_GEN_TAC `x:A` THEN
      MP_TAC(ISPECL [`en:num->B`; `group_carrier H:B->bool`;
                     `\z:B. (act:B->A->A) z x IN t`; `(gd:A->bool) x`;
                     `if x IN s then (f:A->real) x else &0`]
                       FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_CNT2) THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `y:A` THEN
      MP_TAC(ISPECL [`en:num->B`; `group_carrier H:B->bool`;
                     `\z:B. (act:B->A->A) (group_inv H z) y IN s`;
                     `(gd:A->bool) y`;
                     `if y IN t then (f:A->real) y else &0`]
                       FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_CNT2) THEN
      ASM_SIMP_TAC[FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_UNIQINV];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. if gd x then (if x IN t then (f:A->real) x else &0)
                        else &0`;
                 `\x:A. if x IN t then (f:A->real) x else &0`]
     MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_FDCORE = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (t:A->bool)
  (f:A->real).
      group_action H (measure_carrier m) act /\
      COUNTABLE(group_carrier H) /\
      (!z. z IN group_carrier H
           ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
      fundamental_domain (group_carrier H) act m s /\
      fundamental_domain (group_carrier H) act m t /\
      measure_measurable m (lift o f) /\
      (!x. x IN measure_carrier m ==> &0 <= f x) /\
      (!z x. z IN group_carrier H /\ x IN measure_carrier m
             ==> f(act z x) = f x) /\
      measure_real_integrable m (\x. if x IN s then f x else &0)
      ==> measure_real_integrable m (\x. if x IN t then f x else &0) /\
          measure_real_integral m (\x. if x IN t then f x else &0) =
          measure_real_integral m (\x. if x IN s then f x else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) IN measure_sets m /\ (t:A->bool) IN
    measure_sets m`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?en:num->B. (!i. en i IN group_carrier H) /\
                (!z. z IN group_carrier H ==> ?i. en i = z)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COUNTABLE_AS_IMAGE; GROUP_ID; IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae m
     (\x:A. (?!z. z IN group_carrier H /\ (act:B->A->A) z x IN s) /\
            (?!z. z IN group_carrier H /\ act z x IN t))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_AE_AND; FUNDAMENTAL_DOMAIN_AE_UNIQUE];
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_FDCORE0 THEN
  ASM_SMT_TAC[FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_AETRANS; group_action]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ =
  prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (t:A->bool)
   (f:A->real).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m s /\
        fundamental_domain (group_carrier H) act m t /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x)
        ==> (measure_real_integrable (restrict_measure m s) f <=>
             measure_real_integrable (restrict_measure m t) f) /\
            measure_real_integral (restrict_measure m s) f =
            measure_real_integral (restrict_measure m t) f`,
    ASM_SMT_TAC[fundamental_domain; MEASURE_REAL_INTEGRAL_RESTRICT;
      FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_FDCORE; measure_real_integral]);;

(* Two fundamental domains give the same integral of an invariant function:  *)
(* for real functions of any sign, and for vector valued functions by        *)
(* components.                                                               *)

let IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_FDREAL = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m s /\
        fundamental_domain (group_carrier H) act m t /\
        measure_measurable m (lift o f) /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x)
        ==> (measure_real_integrable (restrict_measure m s) f <=>
             measure_real_integrable (restrict_measure m t) f) /\
            measure_real_integral (restrict_measure m s) f =
            measure_real_integral (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
    `s:A->bool`; `t:A->bool`; `\x:A. max (--(f:A->real) x) (&0)`]
    FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
  MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
    `s:A->bool`; `t:A->bool`; `\x:A. max ((f:A->real) x) (&0)`]
    FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
               MEASURE_MEASURABLE_REAL_CONST; REAL_ARITH `&0 <= max (x:real) (&0)`] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  SUBGOAL_THEN
   `!e. e IN measure_sets m
        ==> ((measure_real_integrable (restrict_measure m e) (f:A->real) <=>
              measure_real_integrable (restrict_measure m e)
                (\x. max (f x) (&0)) /\
              measure_real_integrable (restrict_measure m e)
                (\x. max (--f x) (&0))) /\
             (measure_real_integrable (restrict_measure m e) f
              ==> measure_real_integral (restrict_measure m e) f =
                  measure_real_integral (restrict_measure m e)
                    (\x. max (f x) (&0)) -
                  measure_real_integral (restrict_measure m e)
                    (\x. max (--f x) (&0))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `measure_measurable (restrict_measure m e) (lift o (f:A->real))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT;
                   MEASURE_MEASURABLE_REAL_CASES_ZERO];
      ALL_TAC] THEN
    ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POSNEG; MEASURE_REAL_INTEGRAL_DIFF_POS];
    ALL_TAC] THEN
  ASM_SMT_TAC[fundamental_domain; measure_real_integral]);;

let IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_FDVEC = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real^N).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m s /\
        fundamental_domain (group_carrier H) act m t /\
        measure_measurable m f /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x)
        ==> (measure_integrable (restrict_measure m s) f <=>
             measure_integrable (restrict_measure m t) f) /\
            measure_integral (restrict_measure m s) f =
            measure_integral (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_COMPONENTWISE THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC
  IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_FDREAL THEN
  EXISTS_TAC `H:B group` THEN EXISTS_TAC `act:B->A->A` THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL] THEN
  ASM_SMT_TAC[MEASURE_MEASURABLE_COMPONENTWISE]);;

let FUNDAMENTAL_DOMAIN_INTEGRAL_EQ = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real^N).
        group_action grp (measure_carrier m) act /\
        COUNTABLE(group_carrier grp) /\
        (!z. z IN group_carrier grp
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier grp) act m s /\
        fundamental_domain (group_carrier grp) act m t /\
        measure_measurable m f /\
        (!z x. z IN group_carrier grp /\ x IN measure_carrier m
               ==> f(act z x) = f x)
        ==> (measure_integrable (restrict_measure m s) f <=>
             measure_integrable (restrict_measure m t) f) /\
            measure_integral (restrict_measure m s) f =
            measure_integral (restrict_measure m t) f`,
  MATCH_ACCEPT_TAC
   IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_FDVEC);;

let IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_GLUE = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) s (f:A->real^N).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m s /\
        measure_measurable (restrict_measure m s) f /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x)
        ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (K ALL_TAC))) THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z (b:A->bool). z IN group_carrier H /\ b IN measure_sets m
          ==> {x | x IN measure_carrier m /\ (act:B->A->A) z x IN b} IN
              measure_sets m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_PREIM THEN
    ASM_SMT_TAC[ETA_AX; group_action];
    ALL_TAC] THEN
  REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `{y | y IN s /\ (f:A->real^N) y IN u} IN measure_sets m`
  ASSUME_TAC THENL
   [UNDISCH_TAC `measure_measurable (restrict_measure m s) (f:A->real^N)` THEN
    ASM_SIMP_TAC[measure_measurable; RESTRICT_MEASURE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (f:A->real^N) x IN u} =
    UNIONS (IMAGE (\z. {x | x IN measure_carrier m /\
                            (act:B->A->A) z x IN
                            {y | y IN s /\ f y IN u}})
                  (group_carrier H)) UNION
    {x | x IN measure_carrier m /\ f x IN u /\ x IN n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; UNIONS_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MEASURE_SETS_UNIONS; COUNTABLE_IMAGE; SUBSET; FORALL_IN_IMAGE];
    ASM_SMT_TAC[MEASURE_NULL_COMPLETE]]);;

(* The preimage of a fundamental domain under a map that pushes one measure  *)
(* to the other and commutes with the action is a fundamental domain.        *)

let FUNDAMENTAL_DOMAIN_PUSHFORWARD_PREIMAGE = prove
 (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (n:A measure_space)
    (p:A->A) (s:A->bool).
     fundamental_domain h act m s /\
     (!x. x IN measure_carrier n ==> p x IN measure_carrier m) /\
     pushforward_measure p (measure_carrier m) n = m /\
     (!z x. z IN h /\ x IN measure_carrier n
            ==> act z x IN measure_carrier n /\ p(act z x) = act z (p x))
     ==> fundamental_domain h act n {x | x IN measure_carrier n /\ p x IN s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `fundamental_domain (h:B->bool) (act:B->A->A) m s` THEN
  ASM_REWRITE_TAC[fundamental_domain; IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SMT_TAC[MEASURE_AE_PUSHFORWARD; measure_ae];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `{x:A | x IN measure_carrier n /\
                       p x IN IMAGE ((act:B->A->A) z) s INTER
                              IMAGE (act w) s}` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`z:B`; `w:B`]) THEN
      ASM_REWRITE_TAC[measure_null; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]]]);;

let IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_TRANSINT = prove
 (`!(G:A group) (m:A measure_space) s t (h:A->real^N).
        left_invariant_measure G m /\ s IN measure_sets m /\
        t IN group_carrier G /\
        {x | x IN group_carrier G /\ group_mul G t x IN s} IN measure_sets m
        ==> (measure_integrable (restrict_measure m s) h <=>
             measure_integrable
              (restrict_measure m
                 {x | x IN group_carrier G /\ group_mul G t x IN s})
              (\x. h(group_mul G t x))) /\
            measure_integral (restrict_measure m s) h =
            measure_integral
             (restrict_measure m
                {x | x IN group_carrier G /\ group_mul G t x IN s})
             (\x. h(group_mul G t x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN
   `!k:A->real.
      (measure_real_integrable (restrict_measure m s) k <=>
       measure_real_integrable
        (restrict_measure m
           {x | x IN group_carrier G /\ group_mul G t x IN s})
        (\x. k(group_mul G t x))) /\
      measure_real_integral (restrict_measure m s) k =
      measure_real_integral
       (restrict_measure m
          {x | x IN group_carrier G /\ group_mul G t x IN s})
       (\x. k(group_mul G t x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `t:A`;
      `\y:A. if y IN s then (k:A->real) y else &0`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_COMPONENTWISE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a left invariant measure m on an abelian group G, a fundamental       *)
(* domain s of a countable subgroup gam acting by left multiplication, a     *)
(* character xi of G trivial on gam with xi t <> 1, and f invariant under    *)
(* gam on the left and under t on the right, the integral of xi * f over s   *)
(* is 0 (no integrability hypothesis: measure_integral is 0 off the          *)
(* integrable functions). The idele class character case is G = the ideles,  *)
(* gam = the principal ideles.                                               *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0 =
  prove
   (`!(G:A group) (m:A measure_space) (gam:A->bool) (s:A->bool)
     (xi:A->complex) (f:A->complex) (t:A).
        abelian_group G /\ left_invariant_measure G m /\
        gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m s /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> xi(group_mul G x y) = xi x * xi y) /\
        (!z. z IN gam ==> xi z = Cx(&1)) /\
        t IN group_carrier G /\ ~(xi t = Cx(&1)) /\
        (!g z. g IN gam /\ z IN group_carrier G
               ==> f(group_mul G g z) = f z) /\
        (!z. z IN group_carrier G ==> f(group_mul G z t) = f z)
        ==> measure_integral (restrict_measure m s) (\z. xi z * f z) =
            Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    ABBREV_TAC `g = \z:A. (xi:A->complex) z * (f:A->complex) z` THEN
    SUBGOAL_THEN `gam SUBSET group_carrier(G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN gam
          ==> pushforward_measure (group_mul G z) (group_carrier G) m =
              (m:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z x. z IN gam /\ x IN group_carrier G
            ==> (g:A->complex)(group_mul G z x) = g x`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> (g:A->complex)(group_mul G t x) = xi t * g x`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[abelian_group; COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `fundamental_domain gam (group_mul G) m
       {x | x IN group_carrier G /\ group_mul G t x IN (s:A->bool)}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`gam:A->bool`; `group_mul (G:A group)`; `m:A measure_space`;
        `m:A measure_space`; `group_mul G (t:A)`; `s:A->bool`]
       FUNDAMENTAL_DOMAIN_PUSHFORWARD_PREIMAGE) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN ASM_SMT_TAC[GROUP_MUL; GROUP_MUL_ASSOC; abelian_group];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->bool) IN measure_sets m /\
      {x | x IN group_carrier G /\ group_mul G t x IN s} IN measure_sets m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    ASM_CASES_TAC `measure_integrable (restrict_measure m s) (g:A->complex)`
    THENL [ALL_TAC; ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure m s) (g:A->complex)`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
      ASM_SMT_TAC[measure_integrable; MEASURE_REAL_INTEGRABLE_ABS_EQ;
        MEASURE_MEASURABLE_REAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (g:A->complex)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_GLUE;
        CARRIER_SUBGROUP_GENERATED_SUBGROUP; GROUP_ACTION_SUBGROUP_TRANSLATION];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (gam:A->bool)`; `group_mul G:A->A->A`;
      `m:A measure_space`; `s:A->bool`;
      `{x | x IN group_carrier G /\ group_mul G t x IN (s:A->bool)}`;
      `g:A->complex`]
        IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_FDVEC) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_ACTION_SUBGROUP_TRANSLATION];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fd"))] THEN
    MP_TAC(ISPECL
     [`G:A group`; `m:A measure_space`; `s:A->bool`; `t:A`; `g:A->complex`]
     IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0_TRANSINT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tr"))] THEN
    MP_TAC(ISPECL
     [`restrict_measure m
        {x | x IN group_carrier G /\ group_mul G t x IN (s:A->bool)}`;
      `\x. (g:A->complex)(group_mul G t x)`;
      `\x. (xi:A->complex) t * (g:A->complex) x`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))] THEN
    MP_TAC(ISPECL
     [`restrict_measure m
        {x | x IN group_carrier G /\ group_mul G t x IN (s:A->bool)}`;
      `g:A->complex`; `(xi:A->complex) t`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lm"))] THEN
    SUBGOAL_THEN
     `measure_integral (restrict_measure m s) (g:A->complex) =
      xi(t:A) * measure_integral (restrict_measure m s) g`
    MP_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~((xi:A->complex) t = Cx(&1))` THEN
    CONV_TAC COMPLEX_FIELD);;

let PROD_TONELLI_IFF = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) (lift o k) /\
        (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= k z)
        ==> ((measure_real_integrable (prod_measure m1 m2) k <=>
              measure_ae m1 (\x. measure_real_integrable m2 (\y. k(x,y))) /\
              measure_real_integrable m1
               (\x. measure_real_integral m2 (\y. k(x,y)))) /\
             (measure_real_integrable (prod_measure m1 m2) k <=>
              measure_ae m2 (\y. measure_real_integrable m1 (\x. k(x,y))) /\
              measure_real_integrable m2
               (\y. measure_real_integral m1 (\x. k(x,y))))) /\
            (measure_real_integrable (prod_measure m1 m2) k
             ==> measure_real_integral (prod_measure m1 m2) k =
                 measure_real_integral m1
                  (\x. measure_real_integral m2 (\y. k(x,y))) /\
                 measure_real_integral (prod_measure m1 m2) k =
                 measure_real_integral m2
                  (\y. measure_real_integral m1 (\x. k(x,y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->real`]
    PROD_FUBINI_POS) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->real`]
    PROD_FUBINI_POS_SWAP) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->real`]
    PROD_TONELLI) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->real`]
    PROD_TONELLI_SWAP) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Generic Haar tools.                                                       *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_SIGMA_FINITE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space).
        haar_measure G top m /\ second_countable top
        ==> sigma_finite_measure m`,
  ASM_SMT_TAC[haar_measure; radon_measure; SIGMA_FINITE_COMPACTS_FINITE]);;

(* A measurable set of a Radon measure is a Borel set off a Borel null set.   *)

let RADON_MEASURE_SETS_BOREL_HULL = prove
 (`!top (m:A measure_space) s.
     radon_measure top m /\ s IN measure_sets m
     ==> ?t b. borel_in top t /\ borel_in top b /\ measure_null m b /\
               t DIFF b = s DIFF b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?t:A->bool. borel_in top t /\
                measure_null m ((s DIFF t) UNION (t DIFF s))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                 `(s DIFF t) UNION (t DIFF s):A->bool`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`t:A->bool`; `b:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let HAAR_MEASURE_PUSHFORWARD_INV_INV_PUSHFORWARD = prove
 (`!(G:A group) (m:A measure_space).
      measure_carrier m = group_carrier G
      ==> measure_carrier
           (pushforward_measure (group_inv G) (group_carrier G) m) =
          group_carrier G /\
          !t. t SUBSET group_carrier G
              ==> (t IN measure_sets
                    (pushforward_measure (group_inv G) (group_carrier G) m)
                   <=> IMAGE (group_inv G) t IN measure_sets m) /\
                  (t IN measure_finite
                    (pushforward_measure (group_inv G) (group_carrier G) m)
                   <=> IMAGE (group_inv G) t IN measure_finite m) /\
                  measure_value
                   (pushforward_measure (group_inv G) (group_carrier G) m)
                   t = measure_value m (IMAGE (group_inv G) t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`group_inv (G:A group)`; `group_carrier (G:A group)`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ group_inv G x IN t} =
    IMAGE (group_inv (G:A group)) t`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[GROUP_INV; GROUP_INV_INV; SUBSET];
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let HAAR_MEASURE_PUSHFORWARD_INV_HAAR_IMAGE_EXTEND = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (c:real).
   haar_measure G top m /\ homeomorphic_map (top,top) f /\
   (!s. borel_in top s
        ==> (IMAGE f s IN measure_finite m <=> s IN measure_finite m) /\
            measure_value m (IMAGE f s) = c * measure_value m s)
   ==> !s. s IN measure_sets m
           ==> IMAGE f s IN measure_sets m /\
               (IMAGE f s IN measure_finite m <=> s IN measure_finite m) /\
               measure_value m (IMAGE f s) = c * measure_value m s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw"))) THEN
  X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(LABEL_TAC "rb" o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o el 0 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  MP_TAC(SPEC_ALL RADON_MEASURE_SETS_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool`
    (X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(s:A->bool) SUBSET group_carrier G /\ t SUBSET group_carrier G /\
    b SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A->bool. u SUBSET group_carrier G
                ==> IMAGE (f:A->A) u DIFF IMAGE f b = IMAGE f (u DIFF b)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_DIFF_INJ; HOMEOMORPHIC_IMP_INJECTIVE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_in top (IMAGE (f:A->A) t) /\ IMAGE f s SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[BOREL_IN_HOMEOMORPHIC_MAP_IMAGE];
      FIRST_ASSUM(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_SURJECTIVE_MAP) THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_NULL_DIFF_EQ; measure_null]);;

let HAAR_MEASURE_PUSHFORWARD_INV_SQUARE_EQ_ONE = prove
 (`!(c:real) (x:real). &0 <= c /\ &0 < x /\ x = c * c * x ==> c = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_RING
   `(x:real) = c * c * x ==> (c - &1) * ((c + &1) * x) = &0`)) THEN
  REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC);;

let HAAR_MEASURE_PUSHFORWARD_INV_HAAR_INV_BOREL = prove
 (`!(G:A group) (top:A topology) (m:A measure_space).
   haar_measure G top m /\ second_countable top /\
   right_invariant_measure G m
   ==> !s. borel_in top s
           ==> (IMAGE (group_inv G) s IN measure_finite m <=>
                s IN measure_finite m) /\
               measure_value m (IMAGE (group_inv G) s) =
               measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier (G:A group) /\
    topspace (top:A topology) = group_carrier G /\
    continuous_map (top,top) (group_inv G) /\
    (!s. borel_in top s ==> s IN measure_sets m) /\
    (!k. compact_in top k ==> k IN measure_finite m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; topological_group; radon_measure];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HAAR_MEASURE_PUSHFORWARD_INV_INV_PUSHFORWARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ip")) THEN
  SUBGOAL_THEN
   `!s:A->bool. borel_in top s
                ==> s SUBSET group_carrier G /\
                    borel_in top (IMAGE (group_inv (G:A group)) s)`
  (LABEL_TAC "bs") THENL
   [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE; BOREL_IN_HOMEOMORPHIC_MAP_IMAGE;
      HOMEOMORPHIC_MAP_INVOLUTION; GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `left_invariant_measure (G:A group)
     (pushforward_measure (group_inv G) (group_carrier G) (m:A
       measure_space))`
  ASSUME_TAC THENL
   [REWRITE_TAC[left_invariant_measure] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `pushforward_measure (\x:A. group_mul G a (group_inv G x)) (group_carrier G)
      (m:A measure_space)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `pushforward_measure (\x:A. group_mul (G:A group) x (group_inv G a))
        (group_carrier G) (m:A measure_space) = m`
    (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THENL
     [ASM_SMT_TAC[right_invariant_measure; GROUP_INV];
      ASM_SMT_TAC[PUSHFORWARD_MEASURE_COMPOSE; GROUP_INV; GROUP_MUL; GROUP_INV_MUL; GROUP_INV_INV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `pushforward_measure (group_inv (G:A group))
                   (group_carrier G)
                    (m:A measure_space)`]
    LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; IMAGE_COMPACT_IN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c"))) THEN
  SUBGOAL_THEN
   `!s:A->bool. borel_in top s
       ==> (IMAGE (group_inv (G:A group)) s IN measure_finite m <=>
            c = &0 \/ s IN measure_finite m) /\
           measure_value m (IMAGE (group_inv G) s) = c * measure_value m s`
  (LABEL_TAC "cs") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:real) = &1` SUBST_ALL_TAC THENL
   [X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
     (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS
       (ASSUME `haar_measure (G:A group) (top:A topology) (m:A
         measure_space)`))
    THEN
    SUBGOAL_THEN `borel_in top (u:A->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC] THEN
    USE_THEN "bs" (MP_TAC o C MATCH_MP (ASSUME `borel_in top (u:A->bool)`) o
      SPEC `u:A->bool`) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE (group_inv (G:A group)) (IMAGE (group_inv G) u) = u`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; GROUP_INV_INV];
      ALL_TAC] THEN
    ASM_SMT_TAC[HAAR_MEASURE_PUSHFORWARD_INV_SQUARE_EQ_ONE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let HAAR_MEASURE_PUSHFORWARD_INV =
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space).
        haar_measure G top m /\ second_countable top /\
        right_invariant_measure G m
        ==> pushforward_measure (group_inv G) (group_carrier G) m = m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (m:A measure_space) = group_carrier (G:A group) /\
      topspace (top:A topology) = group_carrier G /\
      continuous_map (top,top) (group_inv G)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; topological_group; left_invariant_measure];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `group_inv (G:A group)`; `&1:real`]
                     HAAR_MEASURE_PUSHFORWARD_INV_HAAR_IMAGE_EXTEND) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[HAAR_MEASURE_PUSHFORWARD_INV_HAAR_INV_BOREL; HOMEOMORPHIC_MAP_INVOLUTION;
        GROUP_INV_INV];
      DISCH_THEN(LABEL_TAC "ex")] THEN
    ASM_SIMP_TAC[PUSHFORWARD_MEASURE_EQ_SELF; GROUP_INV] THEN
    X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\ group_inv G x IN t} =
      IMAGE (group_inv (G:A group)) t /\
      IMAGE (group_inv G) (IMAGE (group_inv G) t) = t`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      ASM_SMT_TAC[GROUP_INV; GROUP_INV_INV];
      ALL_TAC] THEN
    ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS; MEASURE_VALUE_NOT_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Two Haar measures agree up to a positive factor.                          *)
(* ------------------------------------------------------------------------- *)

let HAAR_QUOTIENT_WEIGHT_INTEGRAL_INTEGRAL_INDICATOR = prove
 (`!(m:A measure_space) (P:A->bool) (c:real).
      {x | x IN measure_carrier m /\ P x} IN measure_finite m
      ==> measure_real_integrable m (\x. c * (if P x then &1 else &0)) /\
          measure_real_integral m (\x. c * (if P x then &1 else &0)) =
          c * measure_value m {x | x IN measure_carrier m /\ P x}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\i:num. {x:A | x IN measure_carrier m /\ P x}`;
                 `\i:num. (&1:real)`; `{0:num}`]
    MEASURE_REAL_INTEGRAL_STEPS) THEN
  ASM_REWRITE_TAC[FINITE_SING; SUM_SING; REAL_POS; REAL_MUL_LID] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`c:real`] o MATCH_MP MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON]);;

let HAAR_QUOTIENT_INTEGRAL_ITERATED_MEASURABLE_REAL_MUL = prove
 (`!(m:A measure_space) (f:A->real) (g:A->real).
      measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
      ==> measure_measurable m (lift o (\x. f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
    `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_PASTECART; ETA_AX];
      ASM_SIMP_TAC[LIFT_CMUL; LIFT_DROP; CONTINUOUS_MUL; o_DEF; ETA_AX; LINEAR_CONTINUOUS_AT;
        LINEAR_FSTCART; LINEAR_SNDCART]];
    REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]);;

let HAAR_QUOTIENT_INTEGRAL_ITERATED_MEASURABLE_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->real).
      sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
      measure_measurable m1 (lift o f)
      ==> measure_measurable (prod_measure m1 m2)
           (lift o (\w. f(FST w)))`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{w | w IN measure_carrier (m1:A measure_space) CROSS
              measure_carrier (m2:B measure_space) /\
         t < (f:A->real)(FST w)} =
    {x | x IN measure_carrier m1 /\ t < f x} CROSS measure_carrier m2`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MESON_TAC[];
    ASM_SIMP_TAC[PROD_RECTANGLE_SETS_SIGMA; MEASURE_SETS_CARRIER]]);;

let HAAR_QUOTIENT_INTEGRAL_ITERATED_MEASURABLE_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:B->real).
      sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
      measure_measurable m2 (lift o f)
      ==> measure_measurable (prod_measure m1 m2)
           (lift o (\w. f(SND w)))`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{w | w IN measure_carrier (m1:A measure_space) CROSS
              measure_carrier (m2:B measure_space) /\
         t < (f:B->real)(SND w)} =
    measure_carrier m1 CROSS {y | y IN measure_carrier m2 /\ t < f y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MESON_TAC[];
    ASM_SIMP_TAC[PROD_RECTANGLE_SETS_SIGMA; MEASURE_SETS_CARRIER]]);;

let HAAR_QUOTIENT_DENSITY_INTEGRAL_MUL_RIGHT_SCALE_SCALE_INT =
  prove
   (`!(m:A measure_space) (c:real).
        &0 < c
        ==> (!g:A->real^1.
               measure_measurable (measure_scale c m) g <=>
               measure_measurable m g) /\
            (!f:A->real.
               (measure_real_integrable (measure_scale c m) f <=>
                measure_real_integrable m f) /\
               measure_real_integral (measure_scale c m) f =
               c * measure_real_integral m f)`,
    ASM_SIMP_TAC[MEASURE_SCALE_REAL_INTEGRABLE; MEASURE_SCALE_REAL_INTEGRAL; measure_measurable;
      MEASURE_SCALE_COMPONENTS]);;

(* HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE: two Haar measures m, m' on a second
   countable group agree up to one positive factor a: same carrier, the same
   finite sets among the sets measurable for both, and measure_value m' s = a *
   measure_value m s there. *)
let HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (m':A measure_space).
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top
     ==> ?a. &0 < a /\ measure_carrier m' = measure_carrier m /\
             !s. s IN measure_sets m /\ s IN measure_sets m'
                 ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                     measure_value m' s = a * measure_value m s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[radon_measure; haar_measure];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bor"))) THEN
  EXISTS_TAC `a:real` THEN
  ASM_SMT_TAC[radon_measure; topological_group; measure_null; BOREL_IN_TOPSPACE;
    RADON_MEASURE_SETS_BOREL_HULL; MEASURE_NULL_DIFF_EQ;
    MEASURE_SETS_SUBSET_CARRIER; haar_measure]);;

let HAAR_QUOTIENT_DENSITY_INTEGRAL_HAAR_SCALE_HQ_SCALE =
  prove
 (`!(m:A measure_space) (m':A measure_space) (a:real) (g:A->real).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
     (!x. x IN measure_carrier m ==> &0 <= g x)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(a = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. {x | x IN measure_carrier m /\ t < (g:A->real) x} IN measure_sets m /\
        {x | x IN measure_carrier m /\ t < g x} IN measure_sets m'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `measure_measurable m' (lift o (g:A->real))` THEN
    UNDISCH_TAC `measure_measurable m (lift o (g:A->real))` THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (g:A->real) <=> measure_real_integrable m g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS; REAL_INTEGRABLE_ON_LMUL_IFF];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[measure_real_integral; REAL_MUL_RZERO]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_SMT_TAC[REAL_INTEGRAL_LMUL;
    MEASURE_REAL_INTEGRABLE_POS]);;

(* ------------------------------------------------------------------------- *)
(* The integral of a multiple of an indicator function.                      *)
(* ------------------------------------------------------------------------- *)

(* MEASURE_REAL_INTEGRAL_CMUL_INDICATOR: c times the indicator of a set
   of finite measure is integrable, with integral c times its measure. *)
let MEASURE_REAL_INTEGRAL_CMUL_INDICATOR = prove
 (`!(m:A measure_space) (P:A->bool) (c:real).
      {x | x IN measure_carrier m /\ P x} IN measure_finite m
      ==> measure_real_integrable m (\x. c * (if P x then &1 else &0)) /\
          measure_real_integral m (\x. c * (if P x then &1 else &0)) =
          c * measure_value m {x | x IN measure_carrier m /\ P x}`,
  MATCH_ACCEPT_TAC HAAR_QUOTIENT_WEIGHT_INTEGRAL_INTEGRAL_INDICATOR);;

let EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE_OF_SHIFT_INVARIANT_INT_POS =
  prove
 (`!(m:A measure_space) (g:A->real) u c.
     measure_real_integrable m g /\
     (!x. x IN measure_carrier m ==> &0 <= g x) /\
     u IN measure_finite m /\ u SUBSET measure_carrier m /\
     ~measure_null m u /\ &0 < c /\ (!x. x IN u ==> c <= g x)
     ==> &0 < measure_real_integral m g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. x IN u`; `c:real`]
    MEASURE_REAL_INTEGRAL_CMUL_INDICATOR)) THEN
  SUBGOAL_THEN `{x:A | x IN measure_carrier m /\ x IN u} = u`
  SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[MEASURE_VALUE_POS; measure_null; REAL_LT_MUL;
    MEASURE_REAL_INTEGRAL_LE_AE; MEASURE_AE_TRIVIAL]);;

let RADON_MEASURE_RESTRICT_OPEN = prove
 (`!(top:A topology) (m:A measure_space) (h:A->bool).
     radon_measure top m /\ open_in top h
     ==> radon_measure (subtopology top h) (restrict_measure m h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) IN measure_sets m /\ h SUBSET topspace top`
  STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[OPEN_IN_SUBSET; OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; TOPSPACE_SUBTOPOLOGY; IN_ELIM_THM;
    measure_null; OPEN_IMP_BOREL_IN; BOREL_IN_SUBTOPOLOGY_EQ;
    COMPACT_IN_SUBTOPOLOGY; OPEN_IN_OPEN_SUBTOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
  [ASM SET_TAC[];
   X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (free_in
     `measure_null:A measure_space->(A->bool)->bool`
             o concl)) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `t INTER h:A->bool` THEN
   SUBGOAL_THEN
    `measure_null m ((s DIFF (t INTER h)) UNION
                     ((t INTER h) DIFF s):A->bool) /\
     (s DIFF (t INTER h)) UNION ((t INTER h) DIFF s) SUBSET h`
   MP_TAC THENL
   [ASM_SMT_TAC[MEASURE_NULL_SUBSET];
    ALL_TAC] THEN
   ASM_SMT_TAC[measure_null; BOREL_IN_INTER; OPEN_IMP_BOREL_IN];
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`s:A->bool`; `e:real`] o check (can (find_term ((=)
     `(+):real->real->real`)) o concl)) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `u INTER h:A->bool` THEN
   ASM_SMT_TAC[OPEN_IN_INTER; MEASURE_FINITE_INTER; MEASURE_VALUE_MONO;
     MEASURE_FINITE_SUBSET_SETS];
   ASM_SMT_TAC[]]);;

let HAAR_MEASURE_RESTRICT_OPEN_IN_SUBGROUP = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool).
     haar_measure G top m /\ h subgroup_of G /\ open_in top h
     ==> haar_measure (subgroup_generated G h) (subtopology top h)
                      (restrict_measure m h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN `(h:A->bool) IN measure_sets m /\ h SUBSET topspace top /\
                h SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[radon_measure; OPEN_IN_SUBSET; OPEN_IMP_BOREL_IN;
                 subgroup_of];
   ALL_TAC] THEN
  SUBGOAL_THEN `!a x:A. a IN h /\ x IN group_carrier G /\ group_mul G a x IN h
                       ==> x IN h`
  ASSUME_TAC THENL
  [ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; subgroup_of];
   ALL_TAC] THEN
  ASM_SIMP_TAC[haar_measure; left_invariant_measure; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    RESTRICT_MEASURE] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[RADON_MEASURE_RESTRICT_OPEN;
               HAUSDORFF_SPACE_SUBTOPOLOGY;
               LOCALLY_COMPACT_SPACE_OPEN_SUBSET] THEN
  REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN ASM_REWRITE_TAC[];
   X_GEN_TAC `a:A` THEN DISCH_TAC THEN
   SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`m:A measure_space`; `group_mul G (a:A)`;
                  `group_carrier G:A->bool`] PUSHFORWARD_MEASURE_EQ_SELF) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MUL; left_invariant_measure];
                   ALL_TAC] THEN
   DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
   ANTS_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; DISCH_TAC] THEN
   MP_TAC(ISPECL [`restrict_measure m (h:A->bool)`; `group_mul G (a:A)`;
                  `h:A->bool`] PUSHFORWARD_MEASURE_EQ_SELF) THEN
   ANTS_TAC THENL
   [ASM_SMT_TAC[RESTRICT_MEASURE; subgroup_of];
    DISCH_THEN SUBST1_TAC] THEN
   X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
   SUBGOAL_THEN `{x | x IN h /\ group_mul G a x IN t} =
                 {x | x IN group_carrier G /\ group_mul G (a:A) x IN t}`
   SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN
   ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
   SUBGOAL_THEN `{x | x IN group_carrier G /\ group_mul G a x IN t} SUBSET
                 (h:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
   ASM_SIMP_TAC[measure_null; RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
   ASM_SMT_TAC[HAAR_MEASURE_OPEN_POS; measure_null; subgroup_of]]);;
