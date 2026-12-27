(* ========================================================================= *)
(* The roof of finitely many queries (heights h j, scores s j): the profile  *)
(* r |-> max over j of the hinges max 0 (h j - s j / r); it is a radial      *)
(* profile; the load of a line (1 / r where the line is active); the         *)
(* exposure derivative: the integral of the roof against logarithmic measure *)
(* is differentiable in the score of one line, with derivative minus the     *)
(* integral of the load.                                                     *)
(*                                                                           *)
(*   beal_segre_roof J h s r       the roof                                  *)
(*   beal_segre_load J h s j r     the load of the line j                    *)
(*   beal_segre_rest J h s j       the roof with the line j removed          *)
(*                                 (:real->real)                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index set is a set J:U->bool of any HOL type U, the first argument  *)
(*   of the three constants, with FINITE J and ~(J = {}) in the statements   *)
(*   (j IN J implies the second); h, s:U->real are constrained on J only.    *)
(*   So J can be a finite set of idx                                         *)
(*   (Beal/beal_segre_mesh.ml) or a one-point set (BEAL_SEGRE_ROOF_SING,     *)
(*   used in Beal/beal_degree_exposed.ml).                                   *)
(* - The roof is sup (IMAGE (\j. max (&0) (h j - s j / r)) J): the maximum   *)
(*   of the hinges, for J finite and nonempty (SUP_FINITE). For J empty or   *)
(*   infinite the value is unspecified.                                      *)
(* - s j / r at r = 0 is 0; 1 / r is written inv r.                          *)
(* - The scores with the score of the line j moved by t are                  *)
(*       \i. s i + (if i = j then t else &0)                                 *)
(*   and h with the value at j set to 0 is \i. if i = j then &0 else h i.    *)
(* - That h is injective on J is written out: !i i'. i IN J /\ i' IN J /\    *)
(*   h i = h i' ==> i = i'.                                                  *)
(* - A radial profile is beal_prof_radial (&0) f; for almost all r for the   *)
(*   logarithmic measure is beal_meas_ae beal_prof_log_haar; integrable is   *)
(*   beal_meas_integrable_on beal_prof_log_haar (:real) f and the integral   *)
(*   is beal_meas_integral_on beal_prof_log_haar (:real) f (0 if f is not    *)
(*   integrable).                                                            *)
(* - BEAL_SEGRE_ROOF_AS_SUP is the definition as an equation of functions.   *)
(*   The induction principle for the roof is BEAL_SEGRE_ROOF_INDUCT (a       *)
(*   property of functions that holds for the hinges and is stable under the *)
(*   pointwise maximum holds for the roof); its lemma is                     *)
(*   BEAL_SEGRE_ROOF_INSERT.                                                 *)
(* - BEAL_SEGRE_LOAD_NONNEG holds for every J, h, s, j.                      *)
(*                                                                           *)
(* Inputs: Beal/beal_profile_radial.ml (beal_prof_radial and its closure     *)
(* properties BEAL_PROF_RADIAL_SUP, _HINGE, used for BEAL_SEGRE_RADIAL_ROOF; *)
(* through it Beal/beal_profile_log_haar.ml, with beal_prof_log_haar and     *)
(* BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV, used for BEAL_SEGRE_EXPOSURE,   *)
(* and Beal/beal_lib_meas.ml); Beal/beal_segre_support_parametric.ml         *)
(* (differentiation under the integral sign).                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_radial.ml";;
needs "Beal/beal_segre_support_parametric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The roof.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The roof: the profile given by queries (heights h, scores s) *)
let beal_segre_roof = new_definition
 `beal_segre_roof (J:U->bool) (h:U->real) (s:U->real) (r:real) =
    sup (IMAGE (\j. max (&0) (h j - s j / r)) J)`;;

let BEAL_SEGRE_HINGE_LE_ROOF = prove
 (`!(J:U->bool) h s j r.
        FINITE J /\ j IN J
        ==> max (&0) (h j - s j / r) <= beal_segre_roof J h s r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_segre_roof] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) REAL_LE_SUP_FINITE o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE] THEN EXISTS_TAC `j:U` THEN
  ASM_REWRITE_TAC[REAL_LE_REFL]);;

let BEAL_SEGRE_LINE_LE_ROOF = prove
 (`!(J:U->bool) h s j r.
        FINITE J /\ j IN J ==> h j - s j / r <= beal_segre_roof J h s r`,
  ASM_SMT_TAC[BEAL_SEGRE_HINGE_LE_ROOF]);;

let BEAL_SEGRE_ROOF_NONNEG = prove
 (`!(J:U->bool) h s r.
        FINITE J /\ ~(J = {}) ==> &0 <= beal_segre_roof J h s r`,
  ASM_SMT_TAC[BEAL_SEGRE_HINGE_LE_ROOF]);;

let BEAL_SEGRE_ROOF_CHOICE = prove
 (`!(J:U->bool) h s r.
        FINITE J /\ ~(J = {})
        ==> beal_segre_roof J h s r = &0 \/
            ?j. j IN J /\ beal_segre_roof J h s r = h j - s j / r`,
  ASM_SMT_TAC[beal_segre_roof; SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
    IN_IMAGE]);;

let BEAL_SEGRE_ROOF_LE = prove
 (`!(J:U->bool) h s r c.
        FINITE J /\ ~(J = {}) /\ &0 <= c /\
        (!j. j IN J ==> h j - s j / r <= c)
        ==> beal_segre_roof J h s r <= c`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_segre_roof; REAL_SUP_LE_FINITE;
    FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]);;

(* The definition as an equation of functions *)
let BEAL_SEGRE_ROOF_AS_SUP = prove
 (`!(J:U->bool) h s.
        beal_segre_roof J h s =
        (\r. sup (IMAGE (\j. max (&0) (h j - s j / r)) J))`,
  REWRITE_TAC[FUN_EQ_THM; beal_segre_roof]);;

(* The roof of one line *)
let BEAL_SEGRE_ROOF_SING = prove
 (`!(j:U) h s r.
        beal_segre_roof {j} h s r = max (&0) (h j - s j / r)`,
  REWRITE_TAC[beal_segre_roof; IMAGE_CLAUSES; SUP_SING]);;

(* One more line *)
let BEAL_SEGRE_ROOF_INSERT = prove
 (`!(J:U->bool) h s j.
        FINITE J /\ ~(J = {})
        ==> beal_segre_roof (j INSERT J) h s =
            (\r. max (max (&0) (h j - s j / r)) (beal_segre_roof J h s r))`,
  ASM_SMT_TAC[beal_segre_roof; IMAGE_CLAUSES; SUP_INSERT_FINITE;
    FINITE_IMAGE; IMAGE_EQ_EMPTY]);;

(* Induction for the roof: a property of functions that holds for the hinges *)
(* and is stable under the pointwise maximum holds for the roof              *)
let BEAL_SEGRE_ROOF_INDUCT = prove
 (`!(J:U->bool) h s P.
        FINITE J /\ ~(J = {}) /\
        (!f g. P f /\ P g ==> P (\r. max (f r) (g r))) /\
        (!j. j IN J ==> P (\r. max (&0) (h j - s j / r)))
        ==> P (beal_segre_roof J h s)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `!f g. P f /\ P g ==> (P:(real->real)->bool) (\r. max (f r) (g r))` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`J:U->bool`,`J:U->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`j:U`; `J:U->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `J:U->bool = {}` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `beal_segre_roof {j:U} h s = (\r. max (&0) (h j - s j / r))`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM; BEAL_SEGRE_ROOF_SING];
    ASM_SMT_TAC[BEAL_SEGRE_ROOF_INSERT]]);;

let BEAL_SEGRE_RADIAL_ROOF = prove
 (`!(J:U->bool) h s.
        FINITE J /\ ~(J = {}) /\ (!j. j IN J ==> &0 < s j)
        ==> beal_prof_radial (&0) (beal_segre_roof J h s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SEGRE_ROOF_INDUCT THEN
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_SUP; BEAL_PROF_RADIAL_HINGE]);;

let BEAL_SEGRE_MEASURABLE_ROOF = prove
 (`!(J:U->bool) h s.
        FINITE J /\ ~(J = {})
        ==> beal_segre_roof J h s real_measurable_on (:real)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`J:U->bool`; `h:U->real`; `s:U->real`;
                 `\f:real->real. f real_measurable_on (:real)`]
    BEAL_SEGRE_ROOF_INDUCT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX] THEN X_GEN_TAC `j:U` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_MAX THEN
  ASM_SIMP_TAC[REAL_MEASURABLE_ON_CONST; REAL_MEASURABLE_ON_SUB;
    REAL_MEASURABLE_ON_DIV; SING_GSPEC; REAL_NEGLIGIBLE_SING;
    REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET;
    REAL_CONTINUOUS_ON_ID; REAL_CLOSED_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The load of a line.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The load: the weight on an active line *)
let beal_segre_load = new_definition
 `beal_segre_load (J:U->bool) (h:U->real) (s:U->real) (j:U) (r:real) =
    if beal_segre_roof J h s r = h j - s j / r then inv r else &0`;;

(* The load is nonnegative on the positive reals (for every J, h, s, j) *)
let BEAL_SEGRE_LOAD_NONNEG = prove
 (`!(J:U->bool) h s j r. &0 < r ==> &0 <= beal_segre_load J h s j r`,
  ASM_SMT_TAC[beal_segre_load; REAL_LE_INV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The exposure derivative.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The roof with the line j removed *)
let beal_segre_rest = new_definition
 `beal_segre_rest (J:U->bool) (h:U->real) (s:U->real) (j:U) =
    beal_segre_roof J (\i. if i = j then &0 else h i)
                      (\i. if i = j then &0 else s i)`;;

let BEAL_SEGRE_ROOF_SINGLE = prove
 (`!(J:U->bool) h s j t r.
        FINITE J /\ j IN J
        ==> beal_segre_roof J h (\i. s i + (if i = j then t else &0)) r =
            max (beal_segre_rest J h s j r) (h j - (s j + t) / r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(J:U->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[beal_segre_rest] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= max y b /\ y <= x /\ b <= x ==> x = max y b`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SEGRE_ROOF_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SEGRE_ROOF_NONNEG];
      ALL_TAC] THEN
    X_GEN_TAC `i:U` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:U = j` THEN ASM_REWRITE_TAC[] THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= y ==> a <= max y b`) THEN
    MP_TAC(ISPECL
     [`J:U->bool`; `\i:U. if i = j then &0 else (h:U->real) i`;
      `\i:U. if i = j then &0 else (s:U->real) i`; `i:U`; `r:real`]
     BEAL_SEGRE_LINE_LE_ROOF) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID];
    MATCH_MP_TAC BEAL_SEGRE_ROOF_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_SEGRE_ROOF_NONNEG THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:U` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:U = j` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_SUB_REFL] THEN
      MATCH_MP_TAC BEAL_SEGRE_ROOF_NONNEG THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`J:U->bool`; `h:U->real`;
        `\i:U. (s:U->real) i + (if i = j then t else &0)`; `i:U`; `r:real`]
       BEAL_SEGRE_LINE_LE_ROOF) THEN
      ASM_REWRITE_TAC[REAL_ADD_RID]];
    MP_TAC(ISPECL
     [`J:U->bool`; `h:U->real`;
      `\i:U. (s:U->real) i + (if i = j then t else &0)`; `j:U`; `r:real`]
     BEAL_SEGRE_LINE_LE_ROOF) THEN
    ASM_REWRITE_TAC[]]);;

let BEAL_SEGRE_ROOF_LIP = prove
 (`!(J:U->bool) h s j t u r.
        FINITE J /\ j IN J /\ &0 < r
        ==> abs(beal_segre_roof J h (\i. s i + (if i = j then t else &0)) r -
                beal_segre_roof J h (\i. s i + (if i = j then u else &0)) r)
            <= abs(t - u) / r`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_SEGRE_ROOF_SINGLE] THEN
  ASM_SMT_TAC[real_div; REAL_ABS_MUL; REAL_ABS_INV]);;

let BEAL_SEGRE_AE_NO_TIE_AUX = prove
 (`!a b c d.
        ~(a = c)
        ==> beal_meas_ae beal_prof_log_haar (\r. ~(a - b / r = c - d / r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE] THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{(b - d) / (a - c)}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `r:real` THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let BEAL_SEGRE_AE_NO_TIE = prove
 (`!(J:U->bool) h s j.
        FINITE J /\ j IN J /\
        (!i i'. i IN J /\ i' IN J /\ h i = h i' ==> i = i') /\
        &0 < h j
        ==> beal_meas_ae beal_prof_log_haar
              (\r. ~(h j - s j / r = beal_segre_rest J h s j r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(J:U->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d. ~(a = c)
              ==> real_negligible {r | &0 < r /\ a - b / r = c - d / r}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_SEGRE_AE_NO_TIE_AUX) THEN
    ASM_REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE] THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `{r | &0 < r /\ (h:U->real) j - s j / r = &0 - &0 / r} UNION
    UNIONS (IMAGE (\i. {r | &0 < r /\
                           h j - s j / r =
                           (if i = j then &0 else h i) -
                           (if i = j then &0 else s i) / r}) J)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_NEGLIGIBLE_UNION_EQ] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_NEGLIGIBLE_UNIONS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `i:U` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; UNIONS_IMAGE] THEN
  X_GEN_TAC `r:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`J:U->bool`; `\i:U. if i = j then &0 else (h:U->real) i`;
    `\i:U. if i = j then &0 else (s:U->real) i`; `r:real`]
   BEAL_SEGRE_ROOF_CHOICE) THEN
  ASM_REWRITE_TAC[GSYM beal_segre_rest; real_div; REAL_MUL_LZERO;
    REAL_SUB_REFL]);;

let BEAL_SEGRE_DERIV_ROOF = prove
 (`!(J:U->bool) h s j.
        FINITE J /\ j IN J /\
        (!i i'. i IN J /\ i' IN J /\ h i = h i' ==> i = i') /\
        &0 < h j
        ==> beal_meas_ae beal_prof_log_haar
              (\r. ((\t. beal_segre_roof J h
                           (\i. s i + (if i = j then t else &0)) r)
                    has_real_derivative --(beal_segre_load J h s j r))
                   (atreal (&0)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
  EXISTS_TAC
   `\r. ~((h:U->real) j - s j / r = beal_segre_rest J h s j r) /\ &0 < r` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BEAL_MEAS_AE_AND; BEAL_PROF_LOG_HAAR_AE_POS] THEN
    MATCH_MP_TAC BEAL_SEGRE_AE_NO_TIE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_SEGRE_ROOF_SINGLE] THEN
  SUBGOAL_THEN
   `beal_segre_roof (J:U->bool) h s r =
    max (beal_segre_rest J h s j r) (h j - s j / r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:U->bool`; `h:U->real`; `s:U->real`; `j:U`; `&0`;
                   `r:real`] BEAL_SEGRE_ROOF_SINGLE) THEN
    ASM_REWRITE_TAC[COND_ID; REAL_ADD_RID; ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_segre_load] THEN
  ABBREV_TAC `c = beal_segre_rest (J:U->bool) h s j r` THEN
  ABBREV_TAC `a = (h:U->real) j - s j / r` THEN
  SUBGOAL_THEN `!t. (h:U->real) j - (s j + t) / r = a - t / r`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t e. &0 < e /\ abs t < r * e ==> abs(t / r) < e`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (REAL_ARITH `~(a:real = c) ==> a < c \/ c < a`)) THENL
   [SUBGOAL_THEN `~(max c a:real = a)`
     (fun th -> REWRITE_TAC[th; REAL_NEG_0]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. (c:real)`; `r * (c - a)`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_SUB_RZERO] THEN
    ASM_SMT_TAC[REAL_LT_MUL];
    SUBGOAL_THEN `max c a:real = a` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. a - t / r`; `r * (a - c)`] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_SUB_LT; REAL_SUB_RZERO] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[real_div] THEN
      MP_TAC(ISPECL [`\t:real. (a:real)`; `&0`; `\t:real. t * inv r`; `inv r`;
                     `atreal (&0)`] HAS_REAL_DERIVATIVE_SUB) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_SUB_LZERO] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`\t:real. t`; `&1`; `inv r`; `&0`]
        HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_LID]]]);;

(* The exposure derivative, integrated against logarithmic measure *)
let BEAL_SEGRE_EXPOSURE = prove
 (`!(J:U->bool) h s j.
        FINITE J /\ j IN J /\
        (!i i'. i IN J /\ i' IN J /\ h i = h i' ==> i = i') /\
        &0 < h j /\ &0 < s j
        ==> beal_meas_integrable_on beal_prof_log_haar (:real)
              (beal_segre_load J h s j) /\
            ((\t. beal_meas_integral_on beal_prof_log_haar (:real)
                    (\r. beal_segre_roof J h
                           (\i. s i + (if i = j then t else &0)) r -
                         beal_segre_roof J h s r))
             has_real_derivative
             --(beal_meas_integral_on beal_prof_log_haar (:real)
                  (beal_segre_load J h s j)))
            (atreal (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(J:U->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `l = ((s:U->real) j / &2) / h j` THEN
  SUBGOAL_THEN `&0 < l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_prof_log_haar`; `(:real)`;
    `\t r. beal_segre_roof (J:U->bool) h
             (\i. s i + (if i = j then t else &0)) r -
           beal_segre_roof J h s r`;
    `\r. --(beal_segre_load (J:U->bool) h s j r)`;
    `\r. if r IN {r | l <= r} then inv r else &0`;
    `&0`; `(s:U->real) j / &2`]
    BEAL_SEGRE_SUPPORT_HAS_DERIV_AT_INTEGRAL_OF_LIP) THEN
  REWRITE_TAC[BEAL_MEAS_INTEGRABLE_NEG; BEAL_MEAS_INTEGRAL_NEG; ETA_AX;
    IN_UNIV; REAL_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[BEAL_PROF_LOG_HAAR_MEAS; REAL_LEBESGUE_MEASURABLE_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_MEASURABLE_ON_SUB; BEAL_SEGRE_MEASURABLE_ROOF];
    SUBGOAL_THEN `(\i:U. s i + (if i = j then &0 else &0)) = s`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; COND_ID; REAL_ADD_RID]; ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_REFL; BEAL_MEAS_INTEGRABLE_CONST];
    ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV;
      BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV];
    MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN EXISTS_TAC `\r:real. &0 < r` THEN
    REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE_POS] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`t:real`; `u:real`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_ARITH `(a - c) - (b - c):real = a - b`] THEN
    ASM_CASES_TAC `l <= r` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < r ==> abs r = r`] THEN
      MP_TAC(SPEC_ALL BEAL_SEGRE_ROOF_LIP) THEN
      ASM_REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_NUM; REAL_MUL_LZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> abs(a - b) <= &0`) THEN
    ASM_SIMP_TAC[BEAL_SEGRE_ROOF_SINGLE] THEN
    SUBGOAL_THEN `&0 <= beal_segre_rest (J:U->bool) h s j r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[beal_segre_rest; BEAL_SEGRE_ROOF_NONNEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. abs v < (s:U->real) j / &2 ==> h j - (s j + v) / r <= &0`
     (fun th -> MP_TAC(SPEC `t:real` th) THEN MP_TAC(SPEC `u:real` th))
    THENL
     [X_GEN_TAC `v:real` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ARITH `a - b <= &0 <=> a <= b`] THEN
      ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_NOT_LE; REAL_LT_RDIV_EQ];
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
    EXISTS_TAC
     `\r. ((\t. beal_segre_roof (J:U->bool) h
                  (\i. s i + (if i = j then t else &0)) r)
           has_real_derivative --(beal_segre_load J h s j r))
          (atreal (&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_SEGRE_DERIV_ROOF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `r:real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\t. beal_segre_roof (J:U->bool) h
             (\i. s i + (if i = j then t else &0)) r`;
      `--(beal_segre_load (J:U->bool) h s j r)`;
      `\t:real. beal_segre_roof (J:U->bool) h s r`; `&0`; `atreal (&0)`]
      HAS_REAL_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_SUB_RZERO]]);;

type_invention_error := false;;
