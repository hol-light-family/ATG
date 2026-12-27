(* ========================================================================= *)
(* Measures on the real line by their densities, as far as the theories of   *)
(* cones, of the Bose measures and of profiles use them.                     *)
(*                                                                           *)
(* A measure on the line is its DENSITY rho:real->real with respect to       *)
(* Lebesgue measure (all measures of these theories have one: the slope      *)
(* measure, the logarithmic measure dr / r, the Bose measures below it,      *)
(* their finite sums and their images under r |-> t * r). The density is     *)
(* determined almost everywhere only, so an EQUALITY of measures is          *)
(* beal_meas_eq, never = and never an identity of integrals, and the         *)
(* integral, almost everywhere, the order and finite sums have each a        *)
(* congruence theorem for beal_meas_eq here.                                 *)
(*                                                                           *)
(*   a measure                              rho with beal_meas rho           *)
(*   f is integrable (on s)                 beal_meas_integrable_on rho s f  *)
(*                                          (s = (:real) for the whole line) *)
(*   the integral of f over s               beal_meas_integral_on rho s f    *)
(*   the measure of s is finite             beal_meas_finite rho s           *)
(*   the measure of s, a real number        beal_meas_real rho s             *)
(*   for almost all r, P r                  beal_meas_ae rho P               *)
(*   the order of measures                  beal_meas_le rho nu              *)
(*   the equality of measures               beal_meas_eq rho nu              *)
(*   the image under r |-> t * r, 0 < t     beal_meas_map_mul t rho          *)
(*   the sum of two measures, a finite sum  \r. rho r + nu r,                *)
(*                                          \r. sum k (\i. rho i r)          *)
(*   the multiple by a constant c           \r. c * rho r                    *)
(*   the restriction to s                   \r. if r IN s then rho r else &0 *)
(*   the zero measure, Lebesgue measure     \r. &0, \r. &1                   *)
(*   measurable functions, measurable sets  f real_measurable_on (:real),    *)
(*                                          real_lebesgue_measurable s       *)
(*   the integral of f from a to b,         beal_meas_integral_on rho        *)
(*   a <= b                                   {r | a < r /\ r <= b} f        *)
(*                                                                           *)
(* Encoding, and the values in the degenerate cases.                         *)
(* - beal_meas rho: rho is Lebesgue measurable and nonnegative EVERYWHERE    *)
(*   (so it is a property of the representative, not preserved by            *)
(*   beal_meas_eq; no local integrability is asked: 1 / r on r > 0 is the    *)
(*   density of the logarithmic measure).                                    *)
(* - Integrability is absolute integrability of f * rho; the integral of a   *)
(*   function that is not integrable is 0, and the real measure of a set of  *)
(*   infinite measure is 0. Statements about a set variable have             *)
(*   real_lebesgue_measurable s where it matters.                            *)
(* - beal_meas_map_mul t rho is the density of the image measure for 0 < t   *)
(*   (it is the zero function for t = 0, and it is negative for t < 0): the  *)
(*   statements about integrals and almost everywhere have 0 < t; the        *)
(*   identity for finite sums (BEAL_MEAS_MAP_MUL_SUM) holds for every t.     *)
(* - No measurability of the set or of the integrand is asked in             *)
(*   BEAL_MEAS_LE_INTEGRABLE, _LE_INTEGRAL, _LE_REAL, _INTEGRAL_UNION,       *)
(*   _INTEGRAL_SUBSET_LE, _REAL_MONO, _INTEGRABLE_ADD_MEAS,                  *)
(*   _INTEGRABLE_SUM_MEAS.                                                   *)
(* Inputs: the real analysis of the library (Multivariate/realanalysis.ml)   *)
(* through Beal/beal_prelude.ml.                                             *)
(* Contents: which densities are measures; equality and order; congruences   *)
(* for beal_meas_eq; almost everywhere; the integral as a function of the    *)
(* integrand, of the set, of the measure; sums of measures; images under     *)
(* r |-> t * r; Lebesgue measure; dominated convergence.                     *)
(* Support lemmas (the section after BEAL_MEAS_EQ_INTEGRAL):                 *)
(* BEAL_MEAS_NEGLIGIBLE_SCALING, _NEGLIGIBLE_DIV, _MEASURABLE_ON_SCALING,    *)
(* _INTEGRAL_SCALING (the substitution r = t * x), _REAL_INTEGRAL_LE_AE,     *)
(* _BOUNDED_AE_ABSOLUTELY_INTEGRABLE, _ABSOLUTELY_INTEGRABLE_SPIKE,          *)
(* _ABSOLUTELY_INTEGRABLE_SUBSET, _REAL_INTEGRABLE_UNION.                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 83 of the 109 theorems of this file are kept. *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* a density is a measure: measurable and nonnegative *)
let beal_meas = new_definition
 `beal_meas (rho:real->real) <=>
    rho real_measurable_on (:real) /\ (!r. &0 <= rho r)`;;

(* f is integrable on s for the measure (s = (:real): on the whole line) *)
let beal_meas_integrable_on = new_definition
 `beal_meas_integrable_on (rho:real->real) (s:real->bool) (f:real->real) <=>
    (\r. f r * rho r) absolutely_real_integrable_on s`;;

(* the integral of f over s against the measure; 0 if f is not integrable *)
let beal_meas_integral_on = new_definition
 `beal_meas_integral_on (rho:real->real) (s:real->bool) (f:real->real) =
    if beal_meas_integrable_on rho s f
    then real_integral s (\r. f r * rho r) else &0`;;

(* the measure of s is finite *)
let beal_meas_finite = new_definition
 `beal_meas_finite (rho:real->real) (s:real->bool) <=>
    beal_meas_integrable_on rho s (\r. &1)`;;

(* the measure of s, a real number; 0 if the measure of s is infinite *)
let beal_meas_real = new_definition
 `beal_meas_real (rho:real->real) (s:real->bool) =
    beal_meas_integral_on rho s (\r. &1)`;;

(* for almost all r for the measure, P r *)
let beal_meas_ae = new_definition
 `beal_meas_ae (rho:real->real) (P:real->bool) <=>
    real_negligible {r | ~(rho r = &0) /\ ~P r}`;;

(* the order of measures *)
let beal_meas_le = new_definition
 `beal_meas_le (rho:real->real) (nu:real->real) <=>
    real_negligible {r | ~(rho r <= nu r)}`;;

(* the equality of measures *)
let beal_meas_eq = new_definition
 `beal_meas_eq (rho:real->real) (nu:real->real) <=>
    real_negligible {r | ~(rho r = nu r)}`;;

(* the image of the measure under r |-> t * r, for 0 < t *)
let beal_meas_map_mul = new_definition
 `beal_meas_map_mul (t:real) (rho:real->real) = (\r. rho (r / t) / t)`;;

(* ------------------------------------------------------------------------- *)
(* Congruence of integrability and of the integral.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_EQ_INTEGRAL = prove
 (`!rho nu s f.
        beal_meas_eq rho nu
        ==> (beal_meas_integrable_on rho s f <=>
             beal_meas_integrable_on nu s f) /\
            beal_meas_integral_on rho s f = beal_meas_integral_on nu s f`,
  ASM_SMT_TAC[beal_meas_eq; beal_meas_integral_on; beal_meas_integrable_on;
    absolutely_real_integrable_on; REAL_INTEGRABLE_SPIKE_EQ; REAL_INTEGRAL_SPIKE]);;

(* ------------------------------------------------------------------------- *)
(* Support lemmas of the proofs (real analysis on the line that the library  *)
(* has only for vectors or only in the everywhere form): images of null      *)
(* sets and of measurable functions under r |-> t * r, the linear            *)
(* substitution in an integral, the almost-everywhere forms of monotonicity  *)
(* and of domination, spikes, restriction to a measurable subset.            *)
(* ------------------------------------------------------------------------- *)

(* the image of a null set under r |-> t * r is a null set (every t) *)
let BEAL_MEAS_NEGLIGIBLE_SCALING = prove
 (`!t s. real_negligible s ==> real_negligible (IMAGE (\x. t * x) s)`,
  ASM_SMT_TAC[HAS_REAL_MEASURE_0; HAS_REAL_MEASURE_SCALING]);;

(* null sets and the substitution r / t, for t nonzero *)
let BEAL_MEAS_NEGLIGIBLE_DIV = prove
 (`!t P. ~(t = &0)
         ==> (real_negligible {r | P (r / t)} <=>
              real_negligible {x:real | P x})`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `inv t:real` o
      MATCH_MP BEAL_MEAS_NEGLIGIBLE_SCALING);
    DISCH_THEN(MP_TAC o SPEC `t:real` o
      MATCH_MP BEAL_MEAS_NEGLIGIBLE_SCALING)] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:real` THENL
   [EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      REWRITE_TAC[real_div; REAL_MUL_SYM];
      DISCH_TAC THEN EXISTS_TAC `t * y:real` THEN
      ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID]];
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      ONCE_REWRITE_TAC[REAL_ARITH `(t * r) / t = r * (t / t):real`] THEN
      ASM_SIMP_TAC[REAL_DIV_REFL; REAL_MUL_RID];
      ASM_SMT_TAC[REAL_DIV_LMUL]]]);;

(* a measurable function stays measurable under r |-> r / t (every t) *)
let BEAL_MEAS_MEASURABLE_ON_SCALING = prove
 (`!t f. f real_measurable_on (:real)
         ==> (\r. f (r / t)) real_measurable_on (:real)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `t = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO;
                    REAL_MEASURABLE_ON_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[real_measurable_on; IMAGE_LIFT_UNIV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. inv t % x`; `lift o (f:real->real) o drop`;
                 `(:real^1)`] MEASURABLE_ON_LINEAR_IMAGE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LINEAR_SCALING; VECTOR_MUL_LCANCEL; REAL_INV_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\x:real^1. inv t % x) (:real^1) = (:real^1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[VECTOR_MUL_ASSOC;
      REAL_MUL_LINV; VECTOR_MUL_LID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; real_div; REAL_MUL_SYM]);;

(* the substitution r = t * x in an absolutely convergent integral over any *)
(* set (the real form of HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) *)
let BEAL_MEAS_INTEGRAL_SCALING = prove
 (`!t g s.
        &0 < t
        ==> ((\x. t * g (t * x)) absolutely_real_integrable_on
             {x | t * x IN s} <=>
             g absolutely_real_integrable_on s) /\
            (g absolutely_real_integrable_on s
             ==> real_integral {x | t * x IN s} (\x. t * g (t * x)) =
                 real_integral s g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`lift o (g:real->real) o drop`; `\x:real^1. t % x`;
                 `IMAGE lift {x | t * x IN s}`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
  REWRITE_TAC[LINEAR_SCALING] THEN
  SUBGOAL_THEN `det(matrix(\x:real^1. t % x)) = t` SUBST1_TAC THENL
   [SIMP_TAC[DET_1; matrix; LAMBDA_BETA; DIMINDEX_1; LE_REFL;
             VECTOR_MUL_COMPONENT; BASIS_COMPONENT; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^1. t % x) (IMAGE lift {x | t * x IN s}) = IMAGE lift s`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF; GSYM LIFT_CMUL] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[REAL_DIV_LMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`] THEN
  SUBGOAL_THEN
   `(\x:real^1. t % (lift o (g:real->real) o drop) (t % x)) =
    lift o (\x. t * g (t * x)) o drop`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL; DROP_CMUL]; ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_ON; REAL_INTEGRAL;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* REAL_INTEGRAL_LE with the inequality almost everywhere *)
let BEAL_MEAS_REAL_INTEGRAL_LE_AE = prove
 (`!f g s k.
        f real_integrable_on s /\ g real_integrable_on s /\
        real_negligible k /\ (!x. x IN s DIFF k ==> f x <= g x)
        ==> real_integral s f <= real_integral s g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `real_integral s f =
    real_integral s (\x. if x IN k then g x else (f:real->real) x) /\
    (\x. if x IN k then g x else (f:real->real) x) real_integrable_on s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_INTEGRAL_SPIKE; REAL_INTEGRABLE_SPIKE];
    ASM_SMT_TAC[REAL_INTEGRAL_LE]]);;

(* a measurable function dominated almost everywhere by an integrable one *)
let BEAL_MEAS_BOUNDED_AE_ABSOLUTELY_INTEGRABLE = prove
 (`!f g s k.
        f real_measurable_on s /\ g real_integrable_on s /\
        real_negligible k /\ (!x. x IN s DIFF k ==> abs(f x) <= g x)
        ==> f absolutely_real_integrable_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC
    REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\x. if x IN k then abs(f x) else (g:real->real) x` THEN
  ASM_SMT_TAC[REAL_INTEGRABLE_SPIKE]);;

(* absolute integrability is not affected by a change on a null set *)
let BEAL_MEAS_ABSOLUTELY_INTEGRABLE_SPIKE = prove
 (`!f g s k.
        real_negligible k /\ (!x. x IN s DIFF k ==> g x = f x) /\
        f absolutely_real_integrable_on s
        ==> g absolutely_real_integrable_on s`,
  REWRITE_TAC[absolutely_real_integrable_on] THEN ASM_SMT_TAC[REAL_INTEGRABLE_SPIKE]);;

(* restriction of an absolutely integrable function to a measurable subset *)
let BEAL_MEAS_ABSOLUTELY_INTEGRABLE_SUBSET = prove
 (`!f s t.
        f absolutely_real_integrable_on t /\ s SUBSET t /\
        real_lebesgue_measurable s
        ==> f absolutely_real_integrable_on s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  MP_TAC(ISPECL [`\x:real. if x IN s then &1 else &0`;
                 `\x. if x IN t then (f:real->real) x else &0`; `(:real)`]
    ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM real_lebesgue_measurable];
      REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN
      EXISTS_TAC `&1` THEN GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV]];
    ASM_SMT_TAC[FUN_EQ_THM]]);;

(* integrability on a union of two sets with null intersection *)
let BEAL_MEAS_REAL_INTEGRABLE_UNION = prove
 (`!f s t.
        f real_integrable_on s /\ f real_integrable_on t /\
        real_negligible (s INTER t)
        ==> f real_integrable_on (s UNION t)`,
  REWRITE_TAC[real_integrable_on] THEN MESON_TAC[HAS_REAL_INTEGRAL_UNION]);;

(* ------------------------------------------------------------------------- *)
(* Which densities are measures: constants (0, Lebesgue measure), sums.      *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_CONST = prove
 (`!c. &0 <= c ==> beal_meas (\r. c)`,
  SIMP_TAC[beal_meas; REAL_MEASURABLE_ON_CONST]);;

let BEAL_MEAS_ADD = prove
 (`!rho nu. beal_meas rho /\ beal_meas nu ==> beal_meas (\r. rho r + nu r)`,
  SIMP_TAC[beal_meas; REAL_MEASURABLE_ON_ADD; REAL_LE_ADD]);;

let BEAL_MEAS_SUM = prove
 (`!(k:A->bool) rho.
        FINITE k /\ (!i. i IN k ==> beal_meas (rho i))
        ==> beal_meas (\r. sum k (\i. rho i r))`,
  REWRITE_TAC[beal_meas] THEN REPEAT STRIP_TAC THENL
   [ALL_TAC; MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[]] THEN
  UNDISCH_TAC `!i:A. i IN k ==> (rho:A->real->real) i real_measurable_on (:real) /\
                                (!r. &0 <= rho i r)` THEN
  UNDISCH_TAC `FINITE(k:A->bool)` THEN
  SPEC_TAC(`k:A->bool`,`k:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; REAL_MEASURABLE_ON_0; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[REAL_MEASURABLE_ON_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Equality and order of measures.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_EQ_REFL = prove
 (`!rho. beal_meas_eq rho rho`,
  REWRITE_TAC[beal_meas_eq; EMPTY_GSPEC; REAL_NEGLIGIBLE_EMPTY]);;

let BEAL_MEAS_EQ_SYM = prove
 (`!rho nu. beal_meas_eq rho nu <=> beal_meas_eq nu rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_meas_eq] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let BEAL_MEAS_LE_REFL = prove
 (`!rho. beal_meas_le rho rho`,
  REWRITE_TAC[beal_meas_le; REAL_LE_REFL; EMPTY_GSPEC;
              REAL_NEGLIGIBLE_EMPTY]);;

let BEAL_MEAS_LE_TRANS = prove
 (`!rho nu ta. beal_meas_le rho nu /\ beal_meas_le nu ta
               ==> beal_meas_le rho ta`,
  REWRITE_TAC[beal_meas_le] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  ASM_SMT_TAC[REAL_NEGLIGIBLE_UNION]);;

(* a lemma: two sets that agree outside a negligible set are negligible      *)
(* together (used for the congruences)                                       *)
let BEAL_MEAS_NEGLIGIBLE_CONGR = prove
 (`!n a b. real_negligible n /\ (!r. ~(r IN n) ==> (r IN a <=> r IN b))
           ==> (real_negligible a <=> real_negligible b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THENL
   [EXISTS_TAC `(a:real->bool) UNION n`; EXISTS_TAC `(b:real->bool) UNION n`] THEN
  ASM_SIMP_TAC[REAL_NEGLIGIBLE_UNION] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Congruence for beal_meas_eq of almost everywhere, of the order and of     *)
(* finite sums (beal_meas itself is a property of the density, not of the    *)
(* measure, and has no congruence).                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_EQ_AE = prove
 (`!rho nu P. beal_meas_eq rho nu
              ==> (beal_meas_ae rho P <=> beal_meas_ae nu P)`,
  REWRITE_TAC[beal_meas_eq; beal_meas_ae] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MEAS_NEGLIGIBLE_CONGR THEN
  ASM_SMT_TAC[]);;

let BEAL_MEAS_EQ_LE = prove
 (`!rho rho' nu nu'.
        beal_meas_eq rho rho' /\ beal_meas_eq nu nu'
        ==> (beal_meas_le rho nu <=> beal_meas_le rho' nu')`,
  REWRITE_TAC[beal_meas_eq; beal_meas_le] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MEAS_NEGLIGIBLE_CONGR THEN
  ASM_SMT_TAC[REAL_NEGLIGIBLE_UNION]);;

let BEAL_MEAS_EQ_SUM = prove
 (`!(k:A->bool) rho nu.
        FINITE k /\ (!i. i IN k ==> beal_meas_eq (rho i) (nu i))
        ==> beal_meas_eq (\r. sum k (\i. rho i r)) (\r. sum k (\i. nu i r))`,
  REWRITE_TAC[beal_meas_eq] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\i:A. {r | ~((rho:A->real->real) i r = nu i r)}) k)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_NEGLIGIBLE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Almost everywhere.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_AE_OF_FORALL = prove
 (`!rho P. (!r. P r) ==> beal_meas_ae rho P`,
  SIMP_TAC[beal_meas_ae; EMPTY_GSPEC; REAL_NEGLIGIBLE_EMPTY]);;

let BEAL_MEAS_AE_MONO = prove
 (`!rho P Q. beal_meas_ae rho P /\ (!r. P r ==> Q r) ==> beal_meas_ae rho Q`,
  REWRITE_TAC[beal_meas_ae] THEN ASM_SMT_TAC[REAL_NEGLIGIBLE_SUBSET]);;

let BEAL_MEAS_AE_AND = prove
 (`!rho P Q. beal_meas_ae rho (\r. P r /\ Q r) <=>
             beal_meas_ae rho P /\ beal_meas_ae rho Q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_meas_ae; GSYM REAL_NEGLIGIBLE_UNION_EQ] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* for a sequence of properties *)
let BEAL_MEAS_AE_FORALL_NUM = prove
 (`!rho (P:num->real->bool).
        beal_meas_ae rho (\r. !n. P n r) <=> !n. beal_meas_ae rho (P n)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAS_AE_MONO];
    REWRITE_TAC[beal_meas_ae] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `UNIONS {{r | ~((rho:real->real) r = &0) /\ ~P n r} |
                        n IN (:num)}` THEN
    ASM_SIMP_TAC[REAL_NEGLIGIBLE_COUNTABLE_UNIONS; SUBSET; UNIONS_GSPEC; IN_ELIM_THM;
      IN_UNIV; NOT_FORALL_THM]]);;

(* almost everywhere passes to a smaller measure *)
let BEAL_MEAS_AE_LE = prove
 (`!rho nu P. beal_meas rho /\ beal_meas_le rho nu /\ beal_meas_ae nu P
              ==> beal_meas_ae rho P`,
  REWRITE_TAC[beal_meas; beal_meas_le; beal_meas_ae] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{r | ~((rho:real->real) r <= nu r)} UNION
              {r | ~((nu:real->real) r = &0) /\ ~P r}` THEN
  ASM_SMT_TAC[REAL_NEGLIGIBLE_UNION]);;

(* almost everywhere for a finite sum of measures *)
let BEAL_MEAS_AE_SUM = prove
 (`!(k:A->bool) rho P.
        FINITE k /\ (!i. i IN k ==> beal_meas (rho i))
        ==> (beal_meas_ae (\r. sum k (\i. rho i r)) P <=>
             !i. i IN k ==> beal_meas_ae (rho i) P)`,
  REWRITE_TAC[beal_meas; beal_meas_ae] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{r | ~(sum k (\i:A. (rho:A->real->real) i r) = &0) /\ ~P r} =
    UNIONS (IMAGE (\i. {r | ~(rho i r = &0) /\ ~P r}) k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUM_POS_EQ_0; SUM_EQ_0];
    EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
      FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
        CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM_MESON_TAC[];
      ASM_SMT_TAC[REAL_NEGLIGIBLE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]]]);;

let BEAL_MEAS_AE_MAP_MUL = prove
 (`!t rho P. &0 < t
             ==> (beal_meas_ae (beal_meas_map_mul t rho) P <=>
                  beal_meas_ae rho (\r. P (t * r)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_meas_ae; beal_meas_map_mul] THEN
  MP_TAC(ISPECL [`t:real`; `\x. ~((rho:real->real) x = &0) /\ ~P (t * x)`]
    BEAL_MEAS_NEGLIGIBLE_DIV) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[REAL_DIV_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The integral as a function of the integrand.                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_INTEGRAL_CONGR_AE = prove
 (`!rho s f g.
        beal_meas_ae rho (\r. r IN s ==> f r = g r)
        ==> (beal_meas_integrable_on rho s f <=>
             beal_meas_integrable_on rho s g) /\
            beal_meas_integral_on rho s f = beal_meas_integral_on rho s g`,
  ASM_SMT_TAC[beal_meas_ae; beal_meas_integral_on; beal_meas_integrable_on;
    absolutely_real_integrable_on; REAL_INTEGRABLE_SPIKE_EQ; REAL_INTEGRAL_SPIKE]);;

let BEAL_MEAS_INTEGRAL_CONGR = prove
 (`!rho s f g.
        (!r. r IN s ==> f r = g r)
        ==> (beal_meas_integrable_on rho s f <=>
             beal_meas_integrable_on rho s g) /\
            beal_meas_integral_on rho s f = beal_meas_integral_on rho s g`,
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_CONGR_AE; BEAL_MEAS_AE_OF_FORALL]);;

let BEAL_MEAS_INTEGRABLE_ADD = prove
 (`!rho s f g.
        beal_meas_integrable_on rho s f /\ beal_meas_integrable_on rho s g
        ==> beal_meas_integrable_on rho s (\r. f r + g r)`,
  SIMP_TAC[beal_meas_integrable_on; REAL_ADD_RDISTRIB;
           ABSOLUTELY_REAL_INTEGRABLE_ADD]);;

let BEAL_MEAS_INTEGRABLE_SUB = prove
 (`!rho s f g.
        beal_meas_integrable_on rho s f /\ beal_meas_integrable_on rho s g
        ==> beal_meas_integrable_on rho s (\r. f r - g r)`,
  SIMP_TAC[beal_meas_integrable_on; REAL_SUB_RDISTRIB;
           ABSOLUTELY_REAL_INTEGRABLE_SUB]);;

let BEAL_MEAS_INTEGRABLE_NEG = prove
 (`!rho s f. beal_meas_integrable_on rho s (\r. --(f r)) <=>
             beal_meas_integrable_on rho s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_meas_integrable_on] THEN EQ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_NEG) THEN
  REWRITE_TAC[REAL_MUL_LNEG; REAL_NEG_NEG]);;

let BEAL_MEAS_INTEGRABLE_CMUL = prove
 (`!rho s c f. beal_meas_integrable_on rho s f
               ==> beal_meas_integrable_on rho s (\r. c * f r)`,
  SIMP_TAC[beal_meas_integrable_on; GSYM REAL_MUL_ASSOC;
           ABSOLUTELY_REAL_INTEGRABLE_LMUL]);;

let BEAL_MEAS_INTEGRABLE_SUM = prove
 (`!rho s (k:A->bool) f.
        FINITE k /\ (!i. i IN k ==> beal_meas_integrable_on rho s (f i))
        ==> beal_meas_integrable_on rho s (\r. sum k (\i. f i r))`,
  ASM_SIMP_TAC[beal_meas_integrable_on; GSYM SUM_RMUL;
    ABSOLUTELY_REAL_INTEGRABLE_SUM]);;

let BEAL_MEAS_INTEGRABLE_ABS = prove
 (`!rho s f. beal_meas rho /\ beal_meas_integrable_on rho s f
             ==> beal_meas_integrable_on rho s (\r. abs(f r))`,
  REWRITE_TAC[beal_meas; beal_meas_integrable_on] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_ABS) THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 <= x ==> abs x = x`]);;

let BEAL_MEAS_INTEGRABLE_MAX = prove
 (`!rho s f g.
        beal_meas rho /\
        beal_meas_integrable_on rho s f /\ beal_meas_integrable_on rho s g
        ==> beal_meas_integrable_on rho s (\r. max (f r) (g r))`,
  REWRITE_TAC[beal_meas; beal_meas_integrable_on] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\r. max ((f:real->real) r) (g r) * rho r) =
    (\r. max (f r * rho r) (g r * rho r))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[real_max; REAL_LE_RMUL_EQ];
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_MAX THEN ASM_REWRITE_TAC[]]);;

let BEAL_MEAS_INTEGRABLE_CONST = prove
 (`!rho s c. beal_meas_integrable_on rho s (\r. c) <=>
             c = &0 \/ beal_meas_finite rho s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_meas_finite; beal_meas_integrable_on] THEN
  ASM_CASES_TAC `c = &0` THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; ABSOLUTELY_REAL_INTEGRABLE_0] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `inv c:real` o
      MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_LMUL) THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV];
    DISCH_THEN(MP_TAC o SPEC `c:real` o
      MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_LMUL) THEN
    REWRITE_TAC[REAL_MUL_LID]]);;

(* A measurable function dominated by an integrable one is integrable        *)
let BEAL_MEAS_INTEGRABLE_BOUND = prove
 (`!rho s f g.
        beal_meas rho /\ real_lebesgue_measurable s /\
        f real_measurable_on s /\ beal_meas_integrable_on rho s g /\
        beal_meas_ae rho (\r. r IN s ==> abs(f r) <= g r)
        ==> beal_meas_integrable_on rho s f`,
  REWRITE_TAC[beal_meas; beal_meas_integrable_on; beal_meas_ae] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MEAS_BOUNDED_AE_ABSOLUTELY_INTEGRABLE THEN
  ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_MEASURABLE_ON_MUL;
    REAL_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET; SUBSET_UNIV; REAL_ABS_MUL;
    REAL_LE_RMUL]);;

let BEAL_MEAS_INTEGRAL_ADD = prove
 (`!rho s f g.
        beal_meas_integrable_on rho s f /\ beal_meas_integrable_on rho s g
        ==> beal_meas_integral_on rho s (\r. f r + g r) =
            beal_meas_integral_on rho s f + beal_meas_integral_on rho s g`,
  ASM_SIMP_TAC[beal_meas_integral_on; BEAL_MEAS_INTEGRABLE_ADD; REAL_ADD_RDISTRIB;
    REAL_INTEGRAL_ADD; beal_meas_integrable_on;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let BEAL_MEAS_INTEGRAL_SUB = prove
 (`!rho s f g.
        beal_meas_integrable_on rho s f /\ beal_meas_integrable_on rho s g
        ==> beal_meas_integral_on rho s (\r. f r - g r) =
            beal_meas_integral_on rho s f - beal_meas_integral_on rho s g`,
  ASM_SIMP_TAC[beal_meas_integral_on; BEAL_MEAS_INTEGRABLE_SUB; REAL_SUB_RDISTRIB;
    REAL_INTEGRAL_SUB; beal_meas_integrable_on;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* for every f *)
let BEAL_MEAS_INTEGRAL_NEG = prove
 (`!rho s f. beal_meas_integral_on rho s (\r. --(f r)) =
             --(beal_meas_integral_on rho s f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_meas_integral_on; BEAL_MEAS_INTEGRABLE_NEG] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_NEG_0; REAL_MUL_LNEG] THEN
  ASM_SMT_TAC[REAL_INTEGRAL_NEG; beal_meas_integrable_on;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* for every f *)
let BEAL_MEAS_INTEGRAL_CMUL = prove
 (`!rho s c f. beal_meas_integral_on rho s (\r. c * f r) =
               c * beal_meas_integral_on rho s f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = &0` THENL
   [ASM_REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on;
                    REAL_MUL_LZERO; ABSOLUTELY_REAL_INTEGRABLE_0;
                    REAL_INTEGRAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on rho s (\r. c * (f:real->real) r) <=>
    beal_meas_integrable_on rho s f`
  ASSUME_TAC THENL
   [EQ_TAC THEN REWRITE_TAC[BEAL_MEAS_INTEGRABLE_CMUL] THEN
    DISCH_THEN(MP_TAC o SPEC `inv c:real` o
      MATCH_MP BEAL_MEAS_INTEGRABLE_CMUL) THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_meas_integral_on] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; GSYM REAL_MUL_ASSOC] THEN
  ASM_SMT_TAC[REAL_INTEGRAL_LMUL; beal_meas_integrable_on;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let BEAL_MEAS_INTEGRAL_SUM = prove
 (`!rho s (k:A->bool) f.
        FINITE k /\ (!i. i IN k ==> beal_meas_integrable_on rho s (f i))
        ==> beal_meas_integral_on rho s (\r. sum k (\i. f i r)) =
            sum k (\i. beal_meas_integral_on rho s (f i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_meas_integral_on; BEAL_MEAS_INTEGRABLE_SUM; GSYM SUM_RMUL] THEN
  MP_TAC(ISPECL [`\(i:A) r. (f:A->real->real) i r * (rho:real->real) r`;
                 `s:real->bool`; `k:A->bool`] REAL_INTEGRAL_SUM) THEN
  ASM_SMT_TAC[beal_meas_integrable_on; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* for every set and constant *)
let BEAL_MEAS_INTEGRAL_CONST = prove
 (`!rho s c. beal_meas_integral_on rho s (\r. c) = beal_meas_real rho s * c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_meas_real] THEN
  MP_TAC(ISPECL [`rho:real->real`; `s:real->bool`; `c:real`; `\r:real. &1`]
    BEAL_MEAS_INTEGRAL_CMUL) THEN
  REWRITE_TAC[REAL_MUL_RID] THEN REAL_ARITH_TAC);;

(* for every f *)
let BEAL_MEAS_INTEGRAL_POS_AE = prove
 (`!rho s f.
        beal_meas rho /\ beal_meas_ae rho (\r. r IN s ==> &0 <= f r)
        ==> &0 <= beal_meas_integral_on rho s f`,
  REWRITE_TAC[beal_meas; beal_meas_integral_on; beal_meas_integrable_on;
              beal_meas_ae] THEN
  ASM_SMT_TAC[BEAL_MEAS_REAL_INTEGRAL_LE_AE; REAL_INTEGRAL_0;
    REAL_INTEGRABLE_0; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_LE_MUL]);;

let BEAL_MEAS_INTEGRAL_MONO_AE = prove
 (`!rho s f g.
        beal_meas rho /\
        beal_meas_integrable_on rho s f /\ beal_meas_integrable_on rho s g /\
        beal_meas_ae rho (\r. r IN s ==> f r <= g r)
        ==> beal_meas_integral_on rho s f <= beal_meas_integral_on rho s g`,
  ASM_SMT_TAC[beal_meas_integral_on; beal_meas; beal_meas_integrable_on; beal_meas_ae;
    BEAL_MEAS_REAL_INTEGRAL_LE_AE; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
    REAL_LE_RMUL]);;

let BEAL_MEAS_INTEGRAL_ABS_LE = prove
 (`!rho s f.
        beal_meas rho /\ beal_meas_integrable_on rho s f
        ==> abs(beal_meas_integral_on rho s f) <=
            beal_meas_integral_on rho s (\r. abs(f r))`,
  ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_ABS; beal_meas_integral_on;
    REAL_INTEGRAL_ABS_BOUND_INTEGRAL; beal_meas_integrable_on; beal_meas;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_ABS_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The integral and the measure as functions of the set.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_INTEGRAL_RESTRICT = prove
 (`!rho s t f.
        (beal_meas_integrable_on rho t (\r. if r IN s then f r else &0) <=>
         beal_meas_integrable_on rho (s INTER t) f) /\
        beal_meas_integral_on rho t (\r. if r IN s then f r else &0) =
        beal_meas_integral_on rho (s INTER t) f`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\r. (if r IN s then (f:real->real) r else &0) * rho r) =
    (\r. if r IN s then f r * rho r else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on rho t
      (\r. if r IN s then (f:real->real) r else &0) <=>
    beal_meas_integrable_on rho (s INTER t) f`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_meas_integrable_on] THEN
    ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    REWRITE_TAC[IN_INTER] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_meas_integral_on; REAL_INTEGRAL_RESTRICT_INTER]);;

let BEAL_MEAS_INTEGRABLE_SUBSET = prove
 (`!rho s t f.
        beal_meas_integrable_on rho t f /\ s SUBSET t /\
        real_lebesgue_measurable s
        ==> beal_meas_integrable_on rho s f`,
  ASM_SMT_TAC[beal_meas_integrable_on; BEAL_MEAS_ABSOLUTELY_INTEGRABLE_SUBSET]);;

let BEAL_MEAS_INTEGRAL_UNION = prove
 (`!rho s t f.
        beal_meas_integrable_on rho s f /\ beal_meas_integrable_on rho t f /\
        real_negligible (s INTER t)
        ==> beal_meas_integrable_on rho (s UNION t) f /\
            beal_meas_integral_on rho (s UNION t) f =
            beal_meas_integral_on rho s f + beal_meas_integral_on rho t f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_meas_integrable_on rho (s UNION t) f` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_meas_integrable_on; absolutely_real_integrable_on;
     BEAL_MEAS_REAL_INTEGRABLE_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_meas_integral_on] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  ASM_SMT_TAC[HAS_REAL_INTEGRAL_UNION; HAS_REAL_INTEGRAL_INTEGRAL;
    beal_meas_integrable_on; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* Sets that differ by a null set (such as a half-open and a closed          *)
(* interval)                                                                 *)
let BEAL_MEAS_INTEGRAL_SPIKE_SET = prove
 (`!rho s t f.
        real_negligible ((s DIFF t) UNION (t DIFF s))
        ==> (beal_meas_integrable_on rho s f <=>
             beal_meas_integrable_on rho t f) /\
            beal_meas_integral_on rho s f = beal_meas_integral_on rho t f`,
  ASM_SMT_TAC[beal_meas_integral_on; beal_meas_integrable_on;
    absolutely_real_integrable_on; REAL_INTEGRABLE_SPIKE_SET_EQ;
      REAL_INTEGRAL_SPIKE_SET]);;

let BEAL_MEAS_REAL_POS_LE = prove
 (`!rho s. beal_meas rho ==> &0 <= beal_meas_real rho s`,
  ASM_SMT_TAC[beal_meas; beal_meas_real; beal_meas_integral_on;
    beal_meas_integrable_on; REAL_INTEGRAL_POS;
      ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let BEAL_MEAS_INTEGRAL_SUBSET_LE = prove
 (`!rho s t f.
        beal_meas rho /\ s SUBSET t /\ beal_meas_integrable_on rho t f /\
        beal_meas_ae rho (\r. r IN t ==> &0 <= f r)
        ==> beal_meas_integral_on rho s f <= beal_meas_integral_on rho t f`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [beal_meas_integral_on] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_MEAS_INTEGRAL_POS_AE THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[beal_meas_integral_on] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [beal_meas; beal_meas_integrable_on; beal_meas_ae]) THEN
  ASM_SIMP_TAC[GSYM REAL_INTEGRAL_RESTRICT] THEN
  MATCH_MP_TAC BEAL_MEAS_REAL_INTEGRAL_LE_AE THEN
  EXISTS_TAC `{r | ~((rho:real->real) r = &0) /\
                   ~(r IN t ==> &0 <= (f:real->real) r)}` THEN
  ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
               REAL_INTEGRABLE_RESTRICT_INTER] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `s INTER t = (s:real->bool)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE];
    ASM_SMT_TAC[REAL_LE_MUL]]);;

let BEAL_MEAS_REAL_MONO = prove
 (`!rho s t.
        beal_meas rho /\ s SUBSET t /\ beal_meas_finite rho t
        ==> beal_meas_real rho s <= beal_meas_real rho t`,
  ASM_SMT_TAC[beal_meas_real; beal_meas_finite; BEAL_MEAS_INTEGRAL_SUBSET_LE;
    BEAL_MEAS_AE_OF_FORALL]);;

let BEAL_MEAS_FINITE_SUBSET = prove
 (`!rho s t.
        beal_meas_finite rho t /\ s SUBSET t /\ real_lebesgue_measurable s
        ==> beal_meas_finite rho s`,
  REWRITE_TAC[beal_meas_finite] THEN MESON_TAC[BEAL_MEAS_INTEGRABLE_SUBSET]);;

let BEAL_MEAS_REAL_UNION = prove
 (`!rho s t.
        beal_meas_finite rho s /\ beal_meas_finite rho t /\
        real_negligible (s INTER t)
        ==> beal_meas_finite rho (s UNION t) /\
            beal_meas_real rho (s UNION t) =
            beal_meas_real rho s + beal_meas_real rho t`,
  ASM_SIMP_TAC[beal_meas_finite; beal_meas_real; BEAL_MEAS_INTEGRAL_UNION]);;

(* absolute continuity: Lebesgue null sets are null *)
let BEAL_MEAS_REAL_NEGLIGIBLE = prove
 (`!rho s. real_negligible s
           ==> beal_meas_finite rho s /\ beal_meas_real rho s = &0`,
  ASM_SMT_TAC[beal_meas_finite; beal_meas_real; BEAL_MEAS_INTEGRAL_SPIKE_SET;
    DIFF_EMPTY; EMPTY_DIFF; UNION_EMPTY; beal_meas_integrable_on;
    beal_meas_integral_on; ABSOLUTELY_REAL_INTEGRABLE_ON_EMPTY; REAL_INTEGRAL_EMPTY]);;

let BEAL_MEAS_REAL_EQ_0 = prove
 (`!rho s.
        beal_meas rho /\ beal_meas_finite rho s
        ==> (beal_meas_real rho s = &0 <=>
             beal_meas_ae rho (\r. ~(r IN s)))`,
  REWRITE_TAC[beal_meas; beal_meas_finite; beal_meas_real;
              beal_meas_integral_on; beal_meas_ae] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_meas_integrable_on; REAL_MUL_LID; ETA_AX]) THEN
  ASM_SIMP_TAC[REAL_MUL_LID; ETA_AX; REAL_INTEGRAL_EQ_HAS_INTEGRAL;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; HAS_REAL_INTEGRAL_NEGLIGIBLE_EQ] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* continuity from below *)
let BEAL_MEAS_REAL_UNIONS = prove
 (`!rho (s:num->real->bool).
        beal_meas rho /\ (!n. real_lebesgue_measurable (s n)) /\
        (!n. s n SUBSET s (SUC n)) /\
        beal_meas_finite rho (UNIONS {s n | n IN (:num)})
        ==> ((\n. beal_meas_real rho (s n)) --->
             beal_meas_real rho (UNIONS {s n | n IN (:num)})) sequentially`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = UNIONS {(s:num->real->bool) n | n IN (:num)}` THEN
  SUBGOAL_THEN `!n. (s:num->real->bool) n SUBSET u` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. beal_meas_finite rho ((s:num->real->bool) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_MEAS_FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n. m <= n ==> (s:num->real->bool) m SUBSET s n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    SET_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [beal_meas; beal_meas_finite; beal_meas_integrable_on; REAL_MUL_LID;
    ETA_AX]) THEN
  ASM_REWRITE_TAC[beal_meas_real; beal_meas_integral_on;
                  beal_meas_integrable_on; REAL_MUL_LID; ETA_AX] THEN
  MP_TAC(ISPECL
   [`\n x. if x IN (s:num->real->bool) n then (rho:real->real) x else &0`;
    `\x. if x IN u then (rho:real->real) x else &0`;
    `\x. if x IN u then (rho:real->real) x else &0`; `(:real)`]
    REAL_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[REAL_INTEGRABLE_RESTRICT_UNIV; REAL_INTEGRAL_RESTRICT_UNIV;
              IN_UNIV] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `x:real` THEN ASM_CASES_TAC `(x:real) IN u` THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC REALLIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      UNDISCH_TAC `(x:real) IN u` THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN `!n. ~((x:real) IN s (n:num))`
       (fun th -> REWRITE_TAC[th; REALLIM_CONST]) THEN
      ASM SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity in the measure.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_LE_INTEGRABLE = prove
 (`!rho nu s f.
        beal_meas rho /\ beal_meas nu /\ beal_meas_le rho nu /\
        beal_meas_integrable_on nu s f
        ==> beal_meas_integrable_on rho s f`,
  REWRITE_TAC[beal_meas; beal_meas_le; beal_meas_integrable_on] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `q = \r:real. min (rho r * inv(if nu r = &0 then &1 else nu r)) (&1)` THEN
  SUBGOAL_THEN `q real_measurable_on (:real)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC REAL_MEASURABLE_ON_MIN THEN
    REWRITE_TAC[REAL_MEASURABLE_ON_CONST] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_INV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
      ASM_REWRITE_TAC[REAL_MEASURABLE_ON_CONST] THEN
      MP_TAC(ISPECL [`nu:real->real`; `{&0}`]
        REAL_LEBESGUE_MEASURABLE_PREIMAGE_CLOSED) THEN
      ASM_REWRITE_TAC[REAL_CLOSED_SING; IN_SING];
      MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{}:real->bool` THEN
      ASM_SMT_TAC[REAL_NEGLIGIBLE_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r:real. &0 <= q r /\ q r <= &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL;
     REAL_LE_INV_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MEAS_ABSOLUTELY_INTEGRABLE_SPIKE THEN
  MAP_EVERY EXISTS_TAC
   [`\r. q r * ((f:real->real) r * nu r)`;
    `{r | ~((rho:real->real) r <= nu r)}`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN X_GEN_TAC `r:real` THEN
    STRIP_TAC THEN EXPAND_TAC "q" THEN
    ASM_CASES_TAC `(nu:real->real) r = &0` THENL
     [SUBGOAL_THEN `(rho:real->real) r = &0` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[REAL_MUL_RZERO]];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < (nu:real->real) r` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(rho:real->real) r * inv(nu r) <= &1` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `x <= &1 ==> min x (&1) = x`] THEN
      UNDISCH_TAC `~((nu:real->real) r = &0)` THEN CONV_TAC REAL_FIELD];
    ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    MP_TAC(ISPECL
     [`q:real->real`;
      `\x. if x IN s then (f:real->real) x * nu x else &0`; `(:real)`]
      ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV; real_bounded;
        FORALL_IN_IMAGE; IN_UNIV] THEN
      EXISTS_TAC `&1` THEN ASM_SMT_TAC[];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[]]]);;

let BEAL_MEAS_LE_INTEGRAL = prove
 (`!rho nu s f.
        beal_meas rho /\ beal_meas nu /\ beal_meas_le rho nu /\
        beal_meas_integrable_on nu s f /\
        beal_meas_ae nu (\r. r IN s ==> &0 <= f r)
        ==> beal_meas_integral_on rho s f <= beal_meas_integral_on nu s f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_meas_integrable_on rho s f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_LE_INTEGRABLE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_meas_integral_on] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [beal_meas; beal_meas_le; beal_meas_integrable_on; beal_meas_ae]) THEN
  MATCH_MP_TAC BEAL_MEAS_REAL_INTEGRAL_LE_AE THEN
  EXISTS_TAC `{r | ~((rho:real->real) r <= nu r)} UNION
              {r | ~((nu:real->real) r = &0) /\
                   ~(r IN s ==> &0 <= (f:real->real) r)}` THEN
  ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_NEGLIGIBLE_UNION;
    REAL_LE_ANTISYM; REAL_LE_LMUL]);;

(* The order of measures at a set (no measurability of s is needed)          *)
let BEAL_MEAS_LE_REAL = prove
 (`!rho nu s.
        beal_meas rho /\ beal_meas nu /\ beal_meas_le rho nu /\
        beal_meas_finite nu s
        ==> beal_meas_finite rho s /\
            beal_meas_real rho s <= beal_meas_real nu s`,
  ASM_SMT_TAC[beal_meas_finite; beal_meas_real; BEAL_MEAS_LE_INTEGRABLE;
    BEAL_MEAS_LE_INTEGRAL; BEAL_MEAS_AE_OF_FORALL]);;

(* ------------------------------------------------------------------------- *)
(* Sums of measures.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_INTEGRABLE_ADD_MEAS = prove
 (`!rho nu s f.
        beal_meas rho /\ beal_meas nu
        ==> (beal_meas_integrable_on (\r. rho r + nu r) s f <=>
             beal_meas_integrable_on rho s f /\
             beal_meas_integrable_on nu s f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC BEAL_MEAS_LE_INTEGRABLE THEN
    EXISTS_TAC `\r. (rho:real->real) r + nu r` THEN
    ASM_SIMP_TAC[BEAL_MEAS_ADD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_meas]) THEN
    ASM_REWRITE_TAC[beal_meas_le; REAL_LE_ADDR; REAL_LE_ADDL; EMPTY_GSPEC;
                    REAL_NEGLIGIBLE_EMPTY];
    SIMP_TAC[beal_meas_integrable_on; REAL_ADD_LDISTRIB;
             ABSOLUTELY_REAL_INTEGRABLE_ADD]]);;

let BEAL_MEAS_INTEGRAL_ADD_MEAS = prove
 (`!rho nu s f.
        beal_meas_integrable_on rho s f /\ beal_meas_integrable_on nu s f
        ==> beal_meas_integral_on (\r. rho r + nu r) s f =
            beal_meas_integral_on rho s f + beal_meas_integral_on nu s f`,
  ASM_SIMP_TAC[beal_meas_integrable_on; REAL_ADD_LDISTRIB;
    ABSOLUTELY_REAL_INTEGRABLE_ADD; beal_meas_integral_on; REAL_INTEGRAL_ADD;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let BEAL_MEAS_INTEGRABLE_SUM_MEAS = prove
 (`!(k:A->bool) rho s f.
        FINITE k /\ (!i. i IN k ==> beal_meas (rho i))
        ==> (beal_meas_integrable_on (\r. sum k (\i. rho i r)) s f <=>
             !i. i IN k ==> beal_meas_integrable_on (rho i) s f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_MEAS_LE_INTEGRABLE THEN
    EXISTS_TAC `\r. sum k (\i:A. (rho:A->real->real) i r)` THEN
    ASM_SIMP_TAC[BEAL_MEAS_SUM; beal_meas_le] THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{}:real->bool` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `r:real` THEN
    MP_TAC(ISPECL [`{i:A}`; `k:A->bool`; `\i:A. (rho:A->real->real) i r`]
      SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; IN_DIFF; IN_SING] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[beal_meas]; SIMP_TAC[]];
    REWRITE_TAC[beal_meas_integrable_on; GSYM SUM_LMUL] THEN DISCH_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_SUM THEN ASM_SIMP_TAC[]]);;

let BEAL_MEAS_INTEGRAL_SUM_MEAS = prove
 (`!(k:A->bool) rho s f.
        FINITE k /\ (!i. i IN k ==> beal_meas_integrable_on (rho i) s f)
        ==> beal_meas_integral_on (\r. sum k (\i. rho i r)) s f =
            sum k (\i. beal_meas_integral_on (rho i) s f)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_meas_integrable_on]) THEN
  ASM_SIMP_TAC[beal_meas_integral_on; beal_meas_integrable_on; GSYM SUM_LMUL;
    ABSOLUTELY_REAL_INTEGRABLE_SUM; REAL_INTEGRAL_SUM;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let BEAL_MEAS_LE_ADD = prove
 (`!rho nu. beal_meas nu
            ==> beal_meas_le rho (\r. rho r + nu r) /\
                beal_meas_le rho (\r. nu r + rho r)`,
  REWRITE_TAC[beal_meas; beal_meas_le] THEN REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[REAL_NEGLIGIBLE_SUBSET; REAL_NEGLIGIBLE_EMPTY]);;

let BEAL_MEAS_LE_SUM = prove
 (`!(k:A->bool) rho nu.
        FINITE k /\ (!i. i IN k ==> beal_meas_le (rho i) (nu i))
        ==> beal_meas_le (\r. sum k (\i. rho i r)) (\r. sum k (\i. nu i r))`,
  REWRITE_TAC[beal_meas_le] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\i:A. {r | ~((rho:A->real->real) i r <= nu i r)}) k)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_NEGLIGIBLE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Images under r |-> t * r.                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_MAP_MUL_SUM = prove
 (`!t (k:A->bool) rho.
        beal_meas_map_mul t (\r. sum k (\i. rho i r)) =
        (\r. sum k (\i. beal_meas_map_mul t (rho i) r))`,
  REWRITE_TAC[beal_meas_map_mul; real_div; SUM_RMUL]);;

let BEAL_MEAS_INTEGRAL_MAP_MUL = prove
 (`!t rho s f.
        &0 < t
        ==> (beal_meas_integrable_on (beal_meas_map_mul t rho) s f <=>
             beal_meas_integrable_on rho {r | t * r IN s} (\r. f (t * r))) /\
            beal_meas_integral_on (beal_meas_map_mul t rho) s f =
            beal_meas_integral_on rho {r | t * r IN s} (\r. f (t * r))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on;
              beal_meas_map_mul] THEN
  MP_TAC(ISPECL [`t:real`; `\r. (f:real->real) r * rho (r / t) / t`;
                 `s:real->bool`] BEAL_MEAS_INTEGRAL_SCALING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x. t * (f:real->real) (t * x) * rho ((t * x) / t) / t) =
    (\r. f (t * r) * rho r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 < t ==> (t * x) / t = x`] THEN
    UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lebesgue measure is the density 1.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_INTEGRAL_LEBESGUE = prove
 (`!s f. (beal_meas_integrable_on (\r. &1) s f <=>
          f absolutely_real_integrable_on s) /\
         beal_meas_integral_on (\r. &1) s f =
         (if f absolutely_real_integrable_on s then real_integral s f
          else &0)`,
  REWRITE_TAC[beal_meas_integrable_on; beal_meas_integral_on; REAL_MUL_RID;
              ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Dominated convergence, for a sequence and for a real parameter that       *)
(* tends to infinity.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAS_DOMINATED_CONVERGENCE = prove
 (`!rho s (f:num->real->real) g h.
        beal_meas rho /\
        (!n. beal_meas_integrable_on rho s (f n)) /\
        beal_meas_integrable_on rho s h /\
        (!n. beal_meas_ae rho (\r. r IN s ==> abs(f n r) <= h r)) /\
        beal_meas_ae rho
          (\r. r IN s ==> ((\n. f n r) ---> g r) sequentially)
        ==> beal_meas_integrable_on rho s g /\
            ((\n. beal_meas_integral_on rho s (f n)) --->
             beal_meas_integral_on rho s g) sequentially`,
  REWRITE_TAC[beal_meas; beal_meas_ae; beal_meas_integrable_on] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `k = {r | ~((rho:real->real) r = &0) /\
             ~(r IN s
               ==> ((\n. (f:num->real->real) n r) ---> g r) sequentially)}
        UNION
        UNIONS {{r | ~(rho r = &0) /\ ~(r IN s ==> abs(f n r) <= h r)} |
                n IN (:num)}` THEN
  SUBGOAL_THEN `real_negligible (k:real->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_REWRITE_TAC[REAL_NEGLIGIBLE_UNION_EQ] THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_COUNTABLE_UNIONS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN s /\ ~(r IN k) /\ ~((rho:real->real) r = &0)
        ==> (!n. abs((f:num->real->real) n r) <= h r) /\
            ((\n. f n r) ---> g r) sequentially`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    REWRITE_TAC[IN_UNION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\r. if r IN k then &0 else (h:real->real) r * rho r)
    real_integrable_on s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_INTEGRABLE_SPIKE;
      ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n r. if r IN k then &0 else (f:num->real->real) n r * rho r`;
    `\r. if r IN k then &0 else (g:real->real) r * rho r`;
    `\r. if r IN k then &0 else (h:real->real) r * rho r`;
    `s:real->bool`] REAL_DOMINATED_CONVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
      MAP_EVERY EXISTS_TAC
       [`\r. (f:num->real->real) n r * rho r`; `k:real->bool`] THEN
      ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; IN_DIFF];
      ASM_SMT_TAC[REAL_ABS_MUL;
        REAL_LE_RMUL];
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[REALLIM_CONST] THEN
      ASM_CASES_TAC `(rho:real->real) r = &0` THEN
      ASM_SIMP_TAC[REAL_MUL_RZERO; REALLIM_CONST; REALLIM_RMUL]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\r. (g:real->real) r * rho r) absolutely_real_integrable_on s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_ABSOLUTELY_INTEGRABLE_SPIKE THEN
    MAP_EVERY EXISTS_TAC
     [`\r. if r IN k then &0 else (g:real->real) r * rho r`;
      `k:real->bool`] THEN
    ASM_SIMP_TAC[IN_DIFF] THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_INTEGRABLE_BOUND THEN
    EXISTS_TAC `\r. if r IN k then &0 else (h:real->real) r * rho r` THEN
    ASM_SMT_TAC[REAL_ABS_NUM; REAL_LE_REFL; REAL_MUL_RZERO; REAL_ABS_MUL; REAL_LE_RMUL;
      REALLIM_UBOUND; TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_ABS; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on] THEN
  SUBGOAL_THEN
   `(!n. real_integral s (\r. (f:num->real->real) n r * rho r) =
         real_integral s (\r. if r IN k then &0 else f n r * rho r)) /\
    real_integral s (\r. (g:real->real) r * rho r) =
    real_integral s (\r. if r IN k then &0 else g r * rho r)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [GEN_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `k:real->bool` THEN
  ASM_SIMP_TAC[IN_DIFF]);;

let BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY = prove
 (`!rho s (f:real->real->real) g h.
        beal_meas rho /\
        (?b. !x. b <= x
                 ==> beal_meas_integrable_on rho s (f x) /\
                     beal_meas_ae rho (\r. r IN s ==> abs(f x r) <= h r)) /\
        beal_meas_integrable_on rho s h /\
        beal_meas_ae rho
          (\r. r IN s ==> ((\x. f x r) ---> g r) at_posinfinity)
        ==> beal_meas_integrable_on rho s g /\
            ((\x. beal_meas_integral_on rho s (f x)) --->
             beal_meas_integral_on rho s g) at_posinfinity`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:real`) STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!x:num->real.
        (!n. b <= x n /\ &n <= x n)
        ==> beal_meas_integrable_on rho s g /\
            ((\n. beal_meas_integral_on rho s
                    ((f:real->real->real) (x n))) --->
             beal_meas_integral_on rho s g) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_MEAS_DOMINATED_CONVERGENCE THEN EXISTS_TAC `h:real->real` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
    EXISTS_TAC
     `\r. r IN s
          ==> ((\x. (f:real->real->real) x r) ---> g r) at_posinfinity` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:real` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[REALLIM_AT_POSINFINITY;
      REALLIM_SEQUENTIALLY] THEN
    DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_SMT_TAC[REAL_ARCH_SIMPLE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `\n:num. max b (&n)`) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; real_ge;
                   REAL_NOT_LT] THEN
  DISCH_THEN(MP_TAC o GEN `n:num` o SPEC `max b (&n)`) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:num->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num->real`) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_SMT_TAC[]);;

type_invention_error := false;;
