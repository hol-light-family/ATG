(* ========================================================================= *)
(* Radial profiles at a floor a, windows (profiles equal to the floor off a  *)
(* compact range), bands (measurable sets of frequencies in a compact        *)
(* range), their closure properties, the rectangular profile rise and the    *)
(* integrability of f - a.                                                   *)
(*                                                                           *)
(*   beal_prof_radial a f       f is a radial profile at the floor a         *)
(*   beal_prof_window a f       a radial profile equal to its floor off a    *)
(*                              compact range                                *)
(*   beal_prof_is_band s        s is a measurable frequency set in a compact *)
(*                              range                                        *)
(*   beal_prof_rise a t s r     height t on s, clipped below at a; height a  *)
(*                              elsewhere                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The three predicates are definitions by conjunctions; projections of    *)
(*   their conjuncts are BEAL_PROF_RADIAL_MEASURABLE, _LE, _BDD, _NEAR,      *)
(*   BEAL_PROF_WINDOW_TO_RADIAL and BEAL_PROF_IS_BAND_MEASURABLE. A property *)
(*   of radial profiles is applied to a window through                       *)
(*   BEAL_PROF_WINDOW_TO_RADIAL.                                             *)
(* - Measurable is f real_measurable_on (:real) for functions and            *)
(*   real_lebesgue_measurable s for sets (Lebesgue, not Borel).              *)
(* - The conditions near 0 and far out are written in the explicit forms     *)
(*       ?l. &0 < l /\ !r. &0 < r /\ r < l ==> f r = a                       *)
(*       ?u. !r. u <= r ==> f r = a                                          *)
(*   in the definitions, in hypotheses (BEAL_PROF_RADIAL_RISE) and in        *)
(*   conclusions (BEAL_PROF_IS_BAND_NEAR, BEAL_PROF_IS_BAND_FAR). The        *)
(*   bridges to the nets atreal (&0) within {r | &0 < r} and at_posinfinity  *)
(*   are BEAL_PROF_EVENTUALLY_NHDS_GT and BEAL_PROF_EVENTUALLY_AT_TOP.       *)
(* - Measures are densities: a measure is rho with beal_meas rho; that s     *)
(*   has finite measure is beal_meas_finite rho s; the integral over the     *)
(*   line is beal_meas_integral_on rho (:real).                              *)
(* - Functions are lambda terms: the pointwise maximum is                    *)
(*   \r. max (f r) (g r).                                                    *)
(* - BEAL_PROF_RADIAL_MAP2, BEAL_PROF_WINDOW_MAP2: the operation ph is Borel *)
(*   measurable on the plane. With Lebesgue measurability in its place the   *)
(*   statement would be FALSE (the composition of a Lebesgue measurable      *)
(*   function of two variables with a measurable curve need not be           *)
(*   measurable), so the hypothesis is                                       *)
(*       (\z:real^2. lift(ph (z$1) (z$2))) borel_measurable_on (:real^2)     *)
(*   (Multivariate/topology.ml: the closure of the continuous functions      *)
(*   under pointwise limits of sequences), which every continuous ph has     *)
(*   (CONTINUOUS_IMP_BOREL_MEASURABLE_ON). In this file the two theorems     *)
(*   are applied to max, min, + and x |-> t * x.                             *)
(* - BEAL_PROF_INTEGRAL_RISE holds for every density rho and every set s     *)
(*   (BEAL_MEAS_INTEGRAL_RESTRICT holds for all sets).                       *)
(* - BEAL_PROF_RADIAL_INTEGRABLE_OF_SUPPORT, BEAL_PROF_RADIAL_INTEGRABLE:    *)
(*   the measure is a density with beal_meas rho.                            *)
(* - BEAL_PROF_RISE: the function unfolded.                                  *)
(* Inputs: Beal/beal_profile_log_haar.ml (beal_prof_log_haar) and through    *)
(* it Beal/beal_lib_meas.ml.                                                 *)
(* Proofs. The measurability part of BEAL_PROF_RADIAL_MAP2 is the lemma      *)
(* BEAL_PROF_MEASURABLE_MAP2 (a Borel function of two variables composed     *)
(* with two Lebesgue measurable functions is measurable), proved from        *)
(* MEASURABLE_ON_PREIMAGE_BOREL and BOREL_BOREL_MEASURABLE_PREIMAGE (the     *)
(* preimage of a Borel set under the Borel map is a Borel set).              *)
(* BEAL_PROF_RADIAL_SUP2, _INF2, _ADD, _CONST_MUL                            *)
(* and BEAL_PROF_WINDOW_SUP2 are instances of                                *)
(* BEAL_PROF_RADIAL_MAP2, BEAL_PROF_WINDOW_MAP2 (BOREL_MEASURABLE_MAX,       *)
(* _MIN, _ADD, _CMUL on the coordinates of the plane).                       *)
(* BEAL_PROF_RADIAL_INTEGRABLE_OF_SUPPORT and                                *)
(* BEAL_PROF_RADIAL_LOG_INTEGRABLE_SUB are BEAL_MEAS_INTEGRABLE_BOUND with   *)
(* dominating functions.                                                     *)
(* Lemmas: BEAL_PROF_MEASURABLE_MAP2, BEAL_PROF_BOREL_COORDS (the            *)
(* coordinates of the plane are Borel), BEAL_PROF_MEASURABLE_DIV             *)
(* (r |-> t / r is measurable).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 54 of the 68 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_log_haar.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* Radial profile at floor a *)
let beal_prof_radial = new_definition
 `beal_prof_radial (a:real) (f:real->real) <=>
    f real_measurable_on (:real) /\
    (!r. &0 < r ==> a <= f r) /\
    (?M. !r. &0 < r ==> f r <= M) /\
    (?l. &0 < l /\ !r. &0 < r /\ r < l ==> f r = a)`;;

(* Window: radial profile equal to its floor off a compact range *)
let beal_prof_window = new_definition
 `beal_prof_window (a:real) (f:real->real) <=>
    beal_prof_radial a f /\ (?u. !r. u <= r ==> f r = a)`;;

(* Band: a measurable frequency set in a compact range *)
let beal_prof_is_band = new_definition
 `beal_prof_is_band (s:real->bool) <=>
    real_lebesgue_measurable s /\
    (?a. &0 < a /\ !r. r IN s ==> a <= r) /\
    (?b. !r. r IN s ==> r <= b)`;;

(* Height t on s, clipped below at a; height a elsewhere *)
let beal_prof_rise = new_definition
 `beal_prof_rise (a:real) (t:real) (s:real->bool) (r:real) =
    if r IN s then max a t else a`;;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of the three definitions (projections).                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PROF_RADIAL_MEASURABLE = prove
 (`!a f. beal_prof_radial a f ==> f real_measurable_on (:real)`,
  SIMP_TAC[beal_prof_radial]);;

let BEAL_PROF_RADIAL_LE = prove
 (`!a f r. beal_prof_radial a f /\ &0 < r ==> a <= f r`,
  SIMP_TAC[beal_prof_radial]);;

let BEAL_PROF_RADIAL_BDD = prove
 (`!a f. beal_prof_radial a f ==> ?M. !r. &0 < r ==> f r <= M`,
  SIMP_TAC[beal_prof_radial]);;

(* The condition near 0, in the explicit form *)
let BEAL_PROF_RADIAL_NEAR = prove
 (`!a f. beal_prof_radial a f
         ==> ?l. &0 < l /\ !r. &0 < r /\ r < l ==> f r = a`,
  SIMP_TAC[beal_prof_radial]);;

let BEAL_PROF_WINDOW_TO_RADIAL = prove
 (`!a f. beal_prof_window a f ==> beal_prof_radial a f`,
  SIMP_TAC[beal_prof_window]);;

let BEAL_PROF_IS_BAND_MEASURABLE = prove
 (`!s. beal_prof_is_band s ==> real_lebesgue_measurable s`,
  SIMP_TAC[beal_prof_is_band]);;

(* ------------------------------------------------------------------------- *)
(* The explicit forms of the two nets (bridges).                             *)
(* ------------------------------------------------------------------------- *)

(* Eventually near 0 from the right *)
let BEAL_PROF_EVENTUALLY_NHDS_GT = prove
 (`!P. eventually P (atreal (&0) within {r | &0 < r}) <=>
       ?l. &0 < l /\ !r. &0 < r /\ r < l ==> P r`,
  ASM_SMT_TAC[EVENTUALLY_WITHINREAL]);;

(* Eventually at plus infinity *)
let BEAL_PROF_EVENTUALLY_AT_TOP = prove
 (`!P. eventually P at_posinfinity <=> ?u. !r:real. u <= r ==> P r`,
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge]);;

(* ------------------------------------------------------------------------- *)
(* Closure properties of radial profiles and windows.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_PROF_RADIAL_CONST = prove
 (`!a. beal_prof_radial a (\r. a)`,
  ASM_SMT_TAC[beal_prof_radial; REAL_MEASURABLE_ON_CONST; REAL_LT_01]);;

let BEAL_PROF_WINDOW_CONST = prove
 (`!a. beal_prof_window a (\r. a)`,
  ASM_SMT_TAC[beal_prof_window; beal_prof_radial; REAL_MEASURABLE_ON_CONST;
    REAL_LT_01]);;

let BEAL_PROF_RADIAL_OF_LE = prove
 (`!a f g.
        beal_prof_radial a f /\ g real_measurable_on (:real) /\
        (!r. &0 < r ==> a <= g r) /\ (!r. &0 < r ==> g r <= f r)
        ==> beal_prof_radial a g`,
  ASM_SMT_TAC[beal_prof_radial]);;

let BEAL_PROF_WINDOW_OF_LE = prove
 (`!a f g.
        beal_prof_window a f /\ g real_measurable_on (:real) /\
        (!r. &0 < r ==> a <= g r) /\ (!r. &0 < r ==> g r <= f r)
        ==> beal_prof_window a g`,
  ASM_SMT_TAC[beal_prof_window; BEAL_PROF_RADIAL_OF_LE;
    BEAL_PROF_RADIAL_NEAR]);;

(* a Borel function of two variables composed with two measurable functions *)
let BEAL_PROF_MEASURABLE_MAP2 = prove
 (`!ph f g.
        f real_measurable_on (:real) /\ g real_measurable_on (:real) /\
        (\z:real^2. lift(ph (z$1) (z$2))) borel_measurable_on (:real^2)
        ==> (\r. ph (f r) (g r)) real_measurable_on (:real)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real_measurable_on; IMAGE_LIFT_UNIV] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. vector[(f:real->real)(drop x); (g:real->real)(drop x)]:real^2)
    measurable_on (:real^1)`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[MEASURABLE_ON_COMPONENTWISE] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the preimage of a Borel set under the Borel map is a Borel set *)
  REWRITE_TAC[MEASURABLE_ON_PREIMAGE_BOREL; o_DEF] THEN DISCH_TAC THEN
  X_GEN_TAC `t:real^1->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{z:real^2 | lift(ph (z$1) (z$2)) IN t}`) THEN
  REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`\z:real^2. lift(ph (z$1) (z$2))`; `(:real^2)`;
                 `t:real^1->bool`] BOREL_BOREL_MEASURABLE_PREIMAGE) THEN
  ASM_REWRITE_TAC[BOREL_UNIV; IN_UNIV]);;

(* Stability under any monotone operation (the operation is Borel            *)
(* measurable on the plane; see the head of the file)                        *)
let BEAL_PROF_RADIAL_MAP2 = prove
 (`!a b f g ph.
        beal_prof_radial a f /\ beal_prof_radial b g /\
        (\z:real^2. lift(ph (z$1) (z$2))) borel_measurable_on (:real^2) /\
        (!x x' y y'. x <= x' /\ y <= y' ==> ph x y <= ph x' y')
        ==> beal_prof_radial (ph a b) (\r. ph (f r) (g r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_prof_radial] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_MEASURABLE_MAP2 THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    EXISTS_TAC `(ph:real->real->real) M M'` THEN ASM_MESON_TAC[];
    EXISTS_TAC `min l l'` THEN ASM_SIMP_TAC[REAL_LT_MIN]]);;

let BEAL_PROF_WINDOW_MAP2 = prove
 (`!a b f g ph.
        beal_prof_window a f /\ beal_prof_window b g /\
        (\z:real^2. lift(ph (z$1) (z$2))) borel_measurable_on (:real^2) /\
        (!x x' y y'. x <= x' /\ y <= y' ==> ph x y <= ph x' y')
        ==> beal_prof_window (ph a b) (\r. ph (f r) (g r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_prof_window] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_RADIAL_MAP2 THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `max u u'` THEN
    ASM_SIMP_TAC[REAL_ARITH `max u u' <= r ==> u <= r /\ u' <= r`]]);;

(* the coordinates of the plane are Borel functions (the operations to       *)
(* which BEAL_PROF_RADIAL_MAP2 is applied are built from them)               *)
let BEAL_PROF_BOREL_COORDS = prove
 (`(\z:real^2. lift(z$1)) borel_measurable_on (:real^2) /\
   (\z:real^2. lift(z$2)) borel_measurable_on (:real^2)`,
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_ON THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN
  REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC);;

(* r |-> t / r is measurable *)
let BEAL_PROF_MEASURABLE_DIV = prove
 (`!t. (\r. t / r) real_measurable_on (:real)`,
  GEN_TAC THEN REWRITE_TAC[real_div] THEN
  ASM_SMT_TAC[REAL_MEASURABLE_ON_LMUL; REAL_MEASURABLE_ON_INV; SING_GSPEC;
    REAL_NEGLIGIBLE_SING; ETA_AX; CONTINUOUS_IMP_REAL_MEASURABLE_ON;
    REAL_CONTINUOUS_ON_ID]);;

let BEAL_PROF_RADIAL_SUP2 = prove
 (`!a b f g.
        beal_prof_radial a f /\ beal_prof_radial b g
        ==> beal_prof_radial (max a b) (\r. max (f r) (g r))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_MAP2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BOREL_MEASURABLE_MAX; BEAL_PROF_BOREL_COORDS];
    REAL_ARITH_TAC]);;

let BEAL_PROF_RADIAL_SUP = prove
 (`!a f g.
        beal_prof_radial a f /\ beal_prof_radial a g
        ==> beal_prof_radial a (\r. max (f r) (g r))`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_SUP2]);;

let BEAL_PROF_RADIAL_INF2 = prove
 (`!a b f g.
        beal_prof_radial a f /\ beal_prof_radial b g
        ==> beal_prof_radial (min a b) (\r. min (f r) (g r))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_MAP2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BOREL_MEASURABLE_MIN; BEAL_PROF_BOREL_COORDS];
    REAL_ARITH_TAC]);;

let BEAL_PROF_RADIAL_INF = prove
 (`!a f g.
        beal_prof_radial a f /\ beal_prof_radial a g
        ==> beal_prof_radial a (\r. min (f r) (g r))`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_INF2]);;

let BEAL_PROF_WINDOW_SUP2 = prove
 (`!a b f g.
        beal_prof_window a f /\ beal_prof_window b g
        ==> beal_prof_window (max a b) (\r. max (f r) (g r))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PROF_WINDOW_MAP2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BOREL_MEASURABLE_MAX; BEAL_PROF_BOREL_COORDS];
    REAL_ARITH_TAC]);;

let BEAL_PROF_WINDOW_SUP = prove
 (`!a f g.
        beal_prof_window a f /\ beal_prof_window a g
        ==> beal_prof_window a (\r. max (f r) (g r))`,
  ASM_SMT_TAC[BEAL_PROF_WINDOW_SUP2]);;

let BEAL_PROF_RADIAL_RAISE = prove
 (`!a b f.
        beal_prof_radial a f /\ a <= b
        ==> beal_prof_radial b (\r. max b (f r))`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_SUP2; BEAL_PROF_RADIAL_CONST]);;

let BEAL_PROF_RADIAL_ADD = prove
 (`!a b f g.
        beal_prof_radial a f /\ beal_prof_radial b g
        ==> beal_prof_radial (a + b) (\r. f r + g r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_MAP2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LIFT_ADD; BOREL_MEASURABLE_ADD; BEAL_PROF_BOREL_COORDS];
    REAL_ARITH_TAC]);;

let BEAL_PROF_RADIAL_SHIFT = prove
 (`!a f t. beal_prof_radial a f ==> beal_prof_radial (a + t) (\r. f r + t)`,
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_ADD; BEAL_PROF_RADIAL_CONST]);;

let BEAL_PROF_RADIAL_CONST_MUL = prove
 (`!a f t.
        beal_prof_radial a f /\ &0 <= t
        ==> beal_prof_radial (t * a) (\r. t * f r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real`; `a:real`; `f:real->real`; `f:real->real`;
                 `\x (y:real). t * x`] BEAL_PROF_RADIAL_MAP2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[LIFT_CMUL;
    BOREL_MEASURABLE_CMUL; BEAL_PROF_BOREL_COORDS; REAL_LE_LMUL]);;

let BEAL_PROF_RADIAL_TILT = prove
 (`!a f t.
        beal_prof_radial a f /\ &0 <= t
        ==> beal_prof_radial a (\r. max a (f r - t / r))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN
  EXISTS_TAC `f:real->real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROF_RADIAL_MEASURABLE) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST;
      REAL_MEASURABLE_ON_SUB; BEAL_PROF_MEASURABLE_DIV];
    REAL_ARITH_TAC;
    ASM_SMT_TAC[BEAL_PROF_RADIAL_LE; REAL_LE_DIV]]);;

let BEAL_PROF_RADIAL_DILATE = prove
 (`!a f t.
        beal_prof_radial a f /\ &0 < t
        ==> beal_prof_radial a (\r. f (t * r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_prof_radial] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(\r. (f:real->real) (t * r)) = (\r. f (r / inv t))`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_INV; REAL_MUL_SYM];
      ASM_SIMP_TAC[BEAL_MEAS_MEASURABLE_ON_SCALING]];
    ASM_SMT_TAC[REAL_LT_MUL];
    EXISTS_TAC `M:real` THEN ASM_SMT_TAC[REAL_LT_MUL];
    EXISTS_TAC `l / t:real` THEN ASM_SMT_TAC[REAL_LT_MUL;
      REAL_LT_RDIV_EQ]]);;

let BEAL_PROF_WINDOW_DILATE = prove
 (`!a f t.
        beal_prof_window a f /\ &0 < t
        ==> beal_prof_window a (\r. f (t * r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_prof_window] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_RADIAL_DILATE THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `u / t:real` THEN ASM_SMT_TAC[REAL_LE_LDIV_EQ]]);;

let BEAL_PROF_RADIAL_HINGE = prove
 (`!a b t. &0 < t ==> beal_prof_radial a (\r. max a (b - t / r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_prof_radial] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST;
      REAL_MEASURABLE_ON_SUB; BEAL_PROF_MEASURABLE_DIV];
    REAL_ARITH_TAC;
    EXISTS_TAC `max a b` THEN ASM_SMT_TAC[REAL_LT_DIV];
    EXISTS_TAC `t / (abs(b - a) + &1)` THEN ASM_SMT_TAC[REAL_LT_RDIV_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The rectangular profile.                                                  *)
(* ------------------------------------------------------------------------- *)

(* the function unfolded *)
let BEAL_PROF_RISE = prove
 (`!a t s. beal_prof_rise a t s = (\r. if r IN s then max a t else a)`,
  REWRITE_TAC[FUN_EQ_THM; beal_prof_rise]);;

let BEAL_PROF_RADIAL_RISE = prove
 (`!a t s.
        real_lebesgue_measurable s /\
        (?l. &0 < l /\ !r. &0 < r /\ r < l ==> ~(r IN s))
        ==> beal_prof_radial a (beal_prof_rise a t s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_prof_radial; BEAL_PROF_RISE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
    ASM_REWRITE_TAC[REAL_MEASURABLE_ON_CONST;
                    SET_RULE `{x:real | x IN s} = s`];
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    EXISTS_TAC `max a t` THEN ASM_SMT_TAC[];
    EXISTS_TAC `l:real` THEN ASM_SIMP_TAC[]]);;

let BEAL_PROF_RISE_OF_MEM = prove
 (`!a t s r. r IN s ==> beal_prof_rise a t s r = max a t`,
  SIMP_TAC[beal_prof_rise]);;

let BEAL_PROF_RISE_OF_NOT_MEM = prove
 (`!a t s r. ~(r IN s) ==> beal_prof_rise a t s r = a`,
  SIMP_TAC[beal_prof_rise]);;

(* For every density and every set *)
let BEAL_PROF_INTEGRAL_RISE = prove
 (`!rho a t s.
        beal_meas_integral_on rho (:real) (\r. beal_prof_rise a t s r - a) =
        beal_meas_real rho s * (max a t - a)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\r. beal_prof_rise a t s r - a) =
    (\r. if r IN s then (\r:real. max a t - a) r else &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_prof_rise];
    REWRITE_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV;
                BEAL_MEAS_INTEGRAL_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Bands.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PROF_IS_BAND_COMPACT_RANGE = prove
 (`!s. beal_prof_is_band s
       ==> ?l u. &0 < l /\ l < u /\ s SUBSET real_interval[l,u]`,
  REWRITE_TAC[beal_prof_is_band; SUBSET; IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `max a b + &1`] THEN
  ASM_SMT_TAC[]);;

let BEAL_PROF_IS_BAND_MASS_LT_TOP = prove
 (`!s. beal_prof_is_band s ==> beal_meas_finite beal_prof_log_haar s`,
  ASM_SMT_TAC[BEAL_PROF_IS_BAND_COMPACT_RANGE; BEAL_MEAS_FINITE_SUBSET;
    BEAL_PROF_LOG_HAAR_CLOSED_INTERVAL; BEAL_PROF_IS_BAND_MEASURABLE]);;

let BEAL_PROF_IS_BAND_SUBSET = prove
 (`!s s'. beal_prof_is_band s /\ s' SUBSET s /\ real_lebesgue_measurable s'
          ==> beal_prof_is_band s'`,
  REWRITE_TAC[beal_prof_is_band; SUBSET] THEN MESON_TAC[]);;

let BEAL_PROF_IS_BAND_ICC = prove
 (`!a b. &0 < a ==> beal_prof_is_band (real_interval[a,b])`,
  REWRITE_TAC[beal_prof_is_band; REAL_LEBESGUE_MEASURABLE_INTERVAL;
              IN_REAL_INTERVAL] THEN MESON_TAC[]);;

let BEAL_PROF_IS_BAND_NEAR = prove
 (`!s. beal_prof_is_band s
       ==> ?l. &0 < l /\ !r. &0 < r /\ r < l ==> ~(r IN s)`,
  REWRITE_TAC[beal_prof_is_band] THEN MESON_TAC[REAL_NOT_LT]);;

let BEAL_PROF_IS_BAND_FAR = prove
 (`!s. beal_prof_is_band s ==> ?u. !r. u <= r ==> ~(r IN s)`,
  REWRITE_TAC[beal_prof_is_band] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `b + &1` THEN
  ASM_MESON_TAC[REAL_ARITH `b + &1 <= r ==> ~(r <= b)`]);;

let BEAL_PROF_IS_BAND_DILATE = prove
 (`!s t. beal_prof_is_band s /\ &0 < t
         ==> beal_prof_is_band {r | t * r IN s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_prof_is_band; IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_MUL_ME];
    EXISTS_TAC `a / t:real` THEN ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ];
    EXISTS_TAC `b / t:real` THEN ASM_SMT_TAC[REAL_LE_RDIV_EQ]]);;

let BEAL_PROF_IS_BAND_WINDOW_RISE = prove
 (`!s a t. beal_prof_is_band s
           ==> beal_prof_window a (beal_prof_rise a t s)`,
  ASM_SMT_TAC[beal_prof_window; BEAL_PROF_RADIAL_RISE;
    BEAL_PROF_IS_BAND_MEASURABLE; BEAL_PROF_IS_BAND_NEAR;
    BEAL_PROF_IS_BAND_FAR; beal_prof_rise]);;

let BEAL_PROF_IS_BAND_WINDOW = prove
 (`!s a f M.
        beal_prof_is_band s /\ f real_measurable_on (:real) /\
        (!r. &0 < r /\ ~(r IN s) ==> f r = a) /\
        (!r. r IN s ==> a <= f r) /\
        (!r. r IN s ==> f r <= M)
        ==> beal_prof_window a f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PROF_WINDOW_OF_LE THEN
  EXISTS_TAC `beal_prof_rise a M s` THEN
  ASM_SMT_TAC[BEAL_PROF_IS_BAND_WINDOW_RISE; beal_prof_rise]);;

let BEAL_PROF_WINDOW_BAND = prove
 (`!a f. beal_prof_window a f
         ==> beal_prof_is_band {r | &0 < r /\ ~(f r = a)}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_prof_window; beal_prof_radial; beal_prof_is_band;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{r | &0 < r /\ ~((f:real->real) r = a)} =
      {r | &0 < r} DIFF {r | f r IN {a}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM; IN_SING]; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LEBESGUE_MEASURABLE_DIFF; BEAL_PROF_MEASURABLE_IOI;
      REAL_LEBESGUE_MEASURABLE_PREIMAGE_CLOSED; REAL_CLOSED_SING];
    EXISTS_TAC `l:real` THEN ASM_SMT_TAC[];
    EXISTS_TAC `u:real` THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integrability of f - a.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PROF_RADIAL_INTEGRABLE_OF_SUPPORT = prove
 (`!a f rho s.
        beal_prof_radial a f /\ beal_meas rho /\
        beal_meas_ae rho (\r. &0 < r) /\
        real_lebesgue_measurable s /\ beal_meas_finite rho s /\
        (!r. &0 < r /\ ~(r IN s) ==> f r = a)
        ==> beal_meas_integrable_on rho (:real) (\r. f r - a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `M:real` o MATCH_MP BEAL_PROF_RADIAL_BDD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROF_RADIAL_MEASURABLE) THEN
  MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_BOUND THEN
  EXISTS_TAC `\r:real. if r IN s then (\r:real. M - a) r else &0` THEN
  ASM_REWRITE_TAC[REAL_LEBESGUE_MEASURABLE_UNIV; BEAL_MEAS_INTEGRAL_RESTRICT;
                  INTER_UNIV; IN_UNIV; BEAL_MEAS_INTEGRABLE_CONST] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_SUB; REAL_MEASURABLE_ON_CONST];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_MEAS_AE_MONO; BEAL_PROF_RADIAL_LE]);;

let BEAL_PROF_RADIAL_INTEGRABLE = prove
 (`!a f rho.
        beal_prof_radial a f /\ beal_meas rho /\
        beal_meas_ae rho (\r. &0 < r) /\
        (!l. &0 < l ==> beal_meas_finite rho {r | l <= r})
        ==> beal_meas_integrable_on rho (:real) (\r. f r - a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PROF_RADIAL_NEAR) THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_INTEGRABLE_OF_SUPPORT THEN
  EXISTS_TAC `{r:real | l <= r}` THEN
  ASM_SIMP_TAC[BEAL_PROF_MEASURABLE_ICI; IN_ELIM_THM; REAL_NOT_LE]);;

let BEAL_PROF_WINDOW_LOG_INTEGRABLE = prove
 (`!a f. beal_prof_window a f
         ==> beal_meas_integrable_on beal_prof_log_haar (:real)
               (\r. f r - a)`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_INTEGRABLE_OF_SUPPORT; BEAL_PROF_WINDOW_BAND;
    BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_LOG_HAAR_MEAS;
    BEAL_PROF_LOG_HAAR_AE_POS; BEAL_PROF_IS_BAND_MEASURABLE;
    BEAL_PROF_IS_BAND_MASS_LT_TOP]);;

let BEAL_PROF_RADIAL_LOG_INTEGRABLE_SUB = prove
 (`!a f g K.
        beal_prof_radial a f /\ beal_prof_radial a g /\
        (!r. &0 < r ==> abs(f r - g r) <= K / r)
        ==> beal_meas_integrable_on beal_prof_log_haar (:real)
              (\r. f r - g r)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `beal_prof_radial a g` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP BEAL_PROF_RADIAL_MEASURABLE th) THEN
    X_CHOOSE_THEN `lg:real` STRIP_ASSUME_TAC
     (MATCH_MP BEAL_PROF_RADIAL_NEAR th)) THEN
  UNDISCH_TAC `beal_prof_radial a f` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP BEAL_PROF_RADIAL_MEASURABLE th) THEN
    X_CHOOSE_THEN `lf:real` STRIP_ASSUME_TAC
     (MATCH_MP BEAL_PROF_RADIAL_NEAR th)) THEN
  MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_BOUND THEN
  EXISTS_TAC
   `\r:real. if r IN {r | min lf lg <= r} then (\r. K * inv r) r else &0` THEN
  REWRITE_TAC[BEAL_PROF_LOG_HAAR_MEAS; REAL_LEBESGUE_MEASURABLE_UNIV;
              BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_SUB THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_CMUL;
      BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV; REAL_LT_MIN];
    ASM_SMT_TAC[BEAL_MEAS_AE_MONO; BEAL_PROF_LOG_HAAR_AE_POS]]);;

type_invention_error := false;;
