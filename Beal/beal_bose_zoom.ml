(* ========================================================================= *)
(* The laws of the radial Bose measure of a local model. The potential at    *)
(* score 1, as a function of the height, is radial (the predicate            *)
(* beal_lm_bose_impl_radial of Beal/beal_bose_regular.ml), so the measure    *)
(* beal_lm_mu Lm si b is the zoom of a radial function and the laws          *)
(* beal_lm_bose_laws, beal_lm_bose_laws_ask_seed follow from                 *)
(* Beal/beal_bose_measure.ml (BEAL_LM_BOSE_IMPL_BOSE_LAWS); and along any    *)
(* family of local models whose zoom parameter tends to infinity the         *)
(* measures beal_lm_mu (Lm i) si (b i) tend weakly to beal_cone_sector_mass  *)
(* si times the logarithmic Haar measure (BEAL_LM_BOSE_IMPL_TENDS_MU).       *)
(*                                                                           *)
(*   beal_lm_bose_impl_zoom_f Lm si       the potential at score 1 as a      *)
(*                                        function of the height             *)
(*   beal_lm_bose_impl_zoom_shape Lm si b \x. beal_lm_pot Lm si x (inv b) -  *)
(*                                        x * beal_lm_pot Lm si (&1) (inv b) *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose.ml (a measure is its density: beal_lm_mu Lm   *)
(* si b; the laws are the pair of predicates beal_lm_bose_laws p Lm and      *)
(* beal_lm_bose_laws_ask_seed (:A) p Lm) and Beal/beal_bose_measure.ml (the  *)
(* radial functions beal_lm_bose_impl_radial ff, with the derivative         *)
(* real_derivative ff; the density beal_lm_bose_impl_radial_nu ff b;         *)
(* Lebesgue measure is \r. &1; the logarithmic Haar measure is               *)
(* beal_prof_log_haar). Further:                                             *)
(* - beal_lm_bose_impl_zoom_f and beal_lm_bose_impl_zoom_shape are functions *)
(*   real->real defined with the abstraction on the right, so that           *)
(*   REWRITE_TAC with the definitions unfolds them where they stand as       *)
(*   arguments: beal_lm_bose_impl_zoom_f Lm si is \x. beal_lm_pot Lm si x    *)
(*   (&1), the argument of beal_bose_zoom in the definition of beal_lm_mu,   *)
(*   and BEAL_LM_BOSE_IMPL_MU_EQ is proved by rewriting.                     *)
(* - BEAL_LM_BOSE_IMPL_BOSE_LAWS is one statement with the conjunction of    *)
(*   the two predicates (the second at every type A: the statement is        *)
(*   polymorphic). Its conjuncts are BEAL_BOSE_LAWS and                      *)
(*   BEAL_BOSE_LAWS_ASK_SEED of Beal/beal_bose_existence.ml.                 *)
(* - A family of local models is Lm:Z->beal_lm with !i. beal_lm_local_model  *)
(*   p (Lm i) (one prime p; the rings of the price models need not be the    *)
(*   same HOL term), taken along a net l:(Z)net; that the zoom parameter     *)
(*   b:Z->real tends to infinity is lib_tendsto b l at_posinfinity, and      *)
(*   convergence to a is (g ---> a) l.                                       *)
(* - The logarithm is lib_rlog; the integral of f against a density rho is   *)
(*   beal_meas_integral_on rho (:real) f; f integrable for Lebesgue measure  *)
(*   is beal_meas_integrable_on (\r. &1) (:real) f, for the logarithmic      *)
(*   Haar measure beal_meas_integrable_on beal_prof_log_haar (:real) f.      *)
(* - BEAL_LM_BOSE_IMPL_TENDS_MU has exactly the text of BEAL_BOSE_TENDS_MU   *)
(*   of Beal/beal_bose_existence.ml, with the variables in the order p Lm z  *)
(*   si b f.                                                                 *)
(* - BEAL_LM_BOSE_IMPL_TENDS_ZOOM_SHAPE, _TENDS_D, _TENDS_LOG, _TENDS_MU are *)
(*   about the eventual behaviour along the net only, so they hold whatever  *)
(*   the values b i <= 0 are (beal_bose_zoom ff b is the zero density for    *)
(*   b <= 0).                                                                *)
(* - BEAL_LM_BOSE_IMPL_ZOOM_SHAPE_C1: the derivative is real_derivative of   *)
(*   the function beal_lm_bose_impl_zoom_f Lm si, which is differentiable    *)
(*   because it is radial (BEAL_LM_BOSE_IMPL_REGULAR).                       *)
(* Inputs: Beal/beal_bose_branch.ml (BEAL_LM_BOSE_IMPL_RATIO_BOUND; through  *)
(* it Beal/beal_bose_seed_test.ml: _ASK_SEED; Beal/beal_bose_laws.ml:        *)
(* _QUERY_LAWS; Beal/beal_bose_radial_bounds.ml and                          *)
(* Beal/beal_bose_conservation.ml: _POT_CONVEX, _POT_CURVATURE,              *)
(* _POT_OF_NONPOS, _POT_SCALE, _POT_LE, _CAP_ASK_EQ, _ANGULAR_POT,           *)
(* _PARTITION_POT), Beal/beal_bose_measure.ml (the zoom laws of a radial     *)
(* function, beal_lm_bose_impl_radial_nu; through it                         *)
(* Beal/beal_bose_regular.ml: BEAL_LM_BOSE_IMPL_RADIAL_OF_CONVEX,            *)
(* _DERIV_LIMIT), Beal/beal_bose_weak.ml (BEAL_LM_BOSE_IMPL_WEAK_OF_IOC),    *)
(* Beal/beal_cone.ml (the laws of the costs).                                *)
(* The proofs: BEAL_LM_BOSE_IMPL_REGULAR from _RADIAL_OF_CONVEX with         *)
(* _POT_OF_NONPOS, _POT_CONVEX, _POT_CURVATURE; _BOSE_LAWS conjunct by       *)
(* conjunct from the zoom laws of Beal/beal_bose_measure.ml, _QUERY_LAWS,    *)
(* _CAP_ASK_EQ, _POT_SCALE, _POT_LE, _ANGULAR_POT, _PARTITION_POT,           *)
(* _ASK_SEED; _ZOOM_SHAPE_C1 from _POT_SCALE and the derivative of a radial  *)
(* function; _TENDS_ZOOM_SHAPE from _RATIO_BOUND (twice) and _POT_SCALE;     *)
(* _TENDS_D from _DERIV_LIMIT; _TENDS_LOG from _WEAK_OF_IOC with             *)
(* _RADIAL_NU_LE, _RADIAL_NU_REAL and _TENDS_D; _TENDS_MU from _TENDS_LOG,   *)
(* _RADIAL_ZOOM_EQ and the substitution BEAL_STIELTJES_MAP_NEG_EXP.          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_branch.ml";;
needs "Beal/beal_bose_measure.ml";;
needs "Beal/beal_bose_weak.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The potential at score 1 is radial; the laws of one local model.          *)
(* ------------------------------------------------------------------------- *)

(* The potential at score 1 as a function of the height *)
let beal_lm_bose_impl_zoom_f = new_definition
 `beal_lm_bose_impl_zoom_f (Lm:beal_lm) (si:beal_sector) =
    \x:real. beal_lm_pot Lm si x (&1)`;;

let BEAL_LM_BOSE_IMPL_CONVEX_POT = prove
 (`!p (Lm:beal_lm) si s.
        beal_lm_local_model p Lm /\ &0 < s
        ==> (\x. beal_lm_pot Lm si x s) real_convex_on (:real)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_convex_on; IN_UNIV] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `x:real`; `y:real`;
                 `s:real`; `v:real`] BEAL_LM_BOSE_IMPL_POT_CONVEX) THEN
  ASM_SMT_TAC[]);;

(* The potential at score 1 is radial *)
let BEAL_LM_BOSE_IMPL_REGULAR = prove
 (`!p (Lm:beal_lm) si.
        beal_lm_local_model p Lm
        ==> beal_lm_bose_impl_radial (beal_lm_bose_impl_zoom_f Lm si)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_RADIAL_OF_CONVEX THEN
  REWRITE_TAC[beal_lm_bose_impl_zoom_f] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_POT_OF_NONPOS; REAL_LT_01];
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_CONVEX_POT; REAL_LT_01];
    REWRITE_TAC[real_convex_on; IN_UNIV] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `x:real`;
                   `y:real`; `&1`; `v:real`]
                  BEAL_LM_BOSE_IMPL_POT_CURVATURE) THEN
    ASM_SMT_TAC[]]);;

(* The measure beal_lm_mu Lm si is the zoom of the potential at score 1 *)
let BEAL_LM_BOSE_IMPL_MU_EQ = prove
 (`!(Lm:beal_lm) si.
        beal_lm_mu Lm si = beal_bose_zoom (beal_lm_bose_impl_zoom_f Lm si)`,
  REWRITE_TAC[beal_lm_mu; beal_lm_bose_impl_zoom_f]);;

(* The laws of the Bose measure of a local model (both predicates; the       *)
(* second at every type A)                                                   *)
let BEAL_LM_BOSE_IMPL_BOSE_LAWS = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> beal_lm_bose_laws p Lm /\ beal_lm_bose_laws_ask_seed (:A) p Lm`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[beal_lm_bose_laws_ask_seed; BEAL_LM_BOSE_IMPL_ASK_SEED]] THEN
  SUBGOAL_THEN
   `!si. beal_lm_bose_impl_radial (beal_lm_bose_impl_zoom_f (Lm:beal_lm) si)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_REGULAR];
    ALL_TAC] THEN
  REWRITE_TAC[beal_lm_bose_laws; BEAL_LM_BOSE_IMPL_MU_EQ] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_BOSE_IMPL_QUERY_LAWS THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_LE];
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_TAIL];
    SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_MUL; BEAL_MEAS_EQ_REFL];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_ADD THEN
    ASM_REWRITE_TAC[beal_lm_bose_impl_zoom_f] THEN X_GEN_TAC `x:real` THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `x:real`; `&1`]
      BEAL_LM_BOSE_IMPL_ANGULAR_POT) THEN
    ASM_SMT_TAC[beal_lm_bose_impl_angular];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_SUM THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[beal_cone_sector_partition]; ALL_TAC] THEN
    REWRITE_TAC[beal_lm_bose_impl_zoom_f] THEN X_GEN_TAC `x:real` THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_PARTITION_POT; REAL_LT_01];
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_INTEGRABLE_HINGE];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_INTEGRAL_HINGE; beal_lm_bose_impl_zoom_f;
      GSYM BEAL_LM_BOSE_IMPL_POT_SCALE; REAL_LT_01; REAL_MUL_RID; REAL_LT_DIV;
      REAL_DIV_LMUL; REAL_LT_IMP_NZ; BEAL_LM_BOSE_IMPL_CAP_ASK_EQ];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_CAP_ASK_EQ) THEN
    MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_POT_LE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    BEAL_ASYM_ASM_ARITH_TAC[BEAL_LM_U]]);;

(* ------------------------------------------------------------------------- *)
(* The weak limit of the Bose measures along a zoom.                         *)
(* ------------------------------------------------------------------------- *)

let beal_lm_bose_impl_zoom_shape = new_definition
 `beal_lm_bose_impl_zoom_shape (Lm:beal_lm) (si:beal_sector) (b:real) =
    \x:real. beal_lm_pot Lm si x (inv b) - x * beal_lm_pot Lm si (&1) (inv b)`;;

(* The shape is convex and differentiable, with its derivative *)
let BEAL_LM_BOSE_IMPL_ZOOM_SHAPE_C1 = prove
 (`!p (Lm:beal_lm) si b x.
        beal_lm_local_model p Lm /\ &0 < b
        ==> beal_lm_bose_impl_zoom_shape Lm si b real_convex_on (:real) /\
            (beal_lm_bose_impl_zoom_shape Lm si b has_real_derivative
             (real_derivative (beal_lm_bose_impl_zoom_f Lm si) (b * x) -
              beal_lm_pot Lm si (&1) (inv b))) (atreal x)`,
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_CONVEX_POT; REAL_LT_INV_EQ;
     beal_lm_bose_impl_zoom_shape; real_convex_on];
    ALL_TAC] THEN
  ABBREV_TAC `c = beal_lm_pot (Lm:beal_lm) si (&1) (inv b)` THEN
  ABBREV_TAC `ff = beal_lm_bose_impl_zoom_f (Lm:beal_lm) si` THEN
  SUBGOAL_THEN
   `beal_lm_bose_impl_zoom_shape (Lm:beal_lm) si b =
    \y. inv b * (ff:real->real) (b * y) - y * c`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ff"; "c"] THEN
    ASM_SMT_TAC[beal_lm_bose_impl_zoom_shape; beal_lm_bose_impl_zoom_f;
      BEAL_LM_BOSE_IMPL_POT_SCALE; REAL_LT_INV_EQ; REAL_MUL_RID;
      REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((ff:real->real) has_real_derivative real_derivative ff (b * x))
    (atreal (b * x))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_HAS_DERIV; BEAL_LM_BOSE_IMPL_REGULAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\y. inv b * (ff:real->real) (b * y) - y * c) has_real_derivative
     (inv b * (real_derivative ff (b * x) * (b * &1)) - &1 * c)) (atreal x)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] REAL_DIFF_CHAIN_ATREAL) THEN
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LMUL_ATREAL; HAS_REAL_DERIVATIVE_ID];
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_RMUL_ATREAL; HAS_REAL_DERIVATIVE_ID]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD]);;

(* The limit of the shape at x > 0 *)
let BEAL_LM_BOSE_IMPL_TENDS_ZOOM_SHAPE = prove
 (`!p (Lm:Z->beal_lm) (l:(Z)net) si b x.
        (!i. beal_lm_local_model p (Lm i)) /\
        lib_tendsto b l at_posinfinity /\ &0 < x
        ==> ((\i. beal_lm_bose_impl_zoom_shape (Lm i) si (b i) x) --->
             beal_cone_sector_mass si * (x * lib_rlog x)) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_SEED_TEST_EVENTUALLY_POS) THEN
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\i:Z. (&2 * (&1 + x)) * inv (b i)` THEN CONJ_TAC THENL
   [UNDISCH_TAC `eventually (\i:Z. &0 < b i) l` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:Z` THEN REWRITE_TAC[beal_lm_bose_impl_zoom_shape] THEN
    DISCH_TAC THEN
    ABBREV_TAC `u = inv((b:Z->real) i)` THEN
    SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < x * u` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `(Lm:Z->beal_lm) i`; `si:beal_sector`; `x:real`;
                   `x * u:real`; `u:real`] BEAL_LM_BOSE_IMPL_RATIO_BOUND) THEN
    MP_TAC(ISPECL [`p:num`; `(Lm:Z->beal_lm) i`; `si:beal_sector`; `x:real`;
                   `u:real`; `x * u:real`] BEAL_LM_BOSE_IMPL_RATIO_BOUND) THEN
    MP_TAC(ISPECL [`p:num`; `(Lm:Z->beal_lm) i`; `si:beal_sector`; `&1`;
                   `u:real`; `x:real`] BEAL_LM_BOSE_IMPL_POT_SCALE) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `lib_rlog(x * u) = lib_rlog x + lib_rlog u` SUBST1_TAC THENL
     [MATCH_MP_TAC LIB_RLOG_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ASM_REAL_ARITH_TAC];
    SUBST1_TAC(REAL_ARITH `&0 = (&2 * (&1 + x)) * &0`) THEN
    MATCH_MP_TAC REALLIM_LMUL THEN
    REWRITE_TAC[tendsto_real; REAL_SUB_RZERO] THEN X_GEN_TAC `e:real` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `\x:real. inv e < x` o
      GEN_REWRITE_RULE I [lib_tendsto]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
      EXISTS_TAC `inv e + &1` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; REAL_LT_INV_EQ; REAL_INV_INV;
      REAL_LT_INV2]]);;

(* The limit of the derivative of the shape at exp y *)
let BEAL_LM_BOSE_IMPL_TENDS_D = prove
 (`!p (Lm:Z->beal_lm) (l:(Z)net) si b y.
        (!i. beal_lm_local_model p (Lm i)) /\
        lib_tendsto b l at_posinfinity
        ==> ((\i. real_derivative (beal_lm_bose_impl_zoom_f (Lm i) si)
                                  (b i * exp y) -
                  beal_lm_pot (Lm i) si (&1) (inv (b i))) --->
             beal_cone_sector_mass si * (y + &1)) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_SEED_TEST_EVENTUALLY_POS) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_DERIV_LIMIT THEN
  MAP_EVERY EXISTS_TAC [`\i:Z. beal_lm_bose_impl_zoom_shape ((Lm:Z->beal_lm) i) si
    (b i)`; `\i:Z. exp y`; `\x. beal_cone_sector_mass si * (x * lib_rlog x)`;
    `exp y`] THEN REWRITE_TAC[REALLIM_CONST] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_LM_BOSE_IMPL_ZOOM_SHAPE_C1];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\x. beal_cone_sector_mass si * (x * log x)` THEN
    EXISTS_TAC `exp y` THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[LIB_RLOG_POS];
      REAL_DIFF_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP] THEN
      MP_TAC(SPEC `y:real` REAL_EXP_POS_LT) THEN CONV_TAC REAL_FIELD];
    EXISTS_TAC `exp y` THEN ASM_SMT_TAC[REAL_EXP_POS_LT;
      BEAL_LM_BOSE_IMPL_TENDS_ZOOM_SHAPE];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_TENDS_ZOOM_SHAPE; REAL_EXP_POS_LT]]);;

let BEAL_LM_BOSE_IMPL_TENDS_LOG_CDENS = prove
 (`!c s f. beal_meas_integral_on (\r:real. c) s f =
           c * beal_meas_integral_on (\r. &1) s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM BEAL_MEAS_INTEGRAL_CMUL;
    beal_meas_integral_on; beal_meas_integrable_on; REAL_MUL_RID] THEN
  SUBGOAL_THEN `(\r. (f:real->real) r * c) = (\r. c * f r)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_MUL_SYM]; REFL_TAC]);;

let BEAL_LM_BOSE_IMPL_TENDS_LOG_CREAL = prove
 (`!c s. beal_meas_real (\r:real. c) s = c * beal_meas_real (\r. &1) s`,
  ASM_SMT_TAC[beal_meas_real; BEAL_LM_BOSE_IMPL_TENDS_LOG_CDENS]);;

(* The weak limit of the densities beal_lm_bose_impl_radial_nu *)
let BEAL_LM_BOSE_IMPL_TENDS_LOG = prove
 (`!p (Lm:Z->beal_lm) (l:(Z)net) si b f.
        (!i. beal_lm_local_model p (Lm i)) /\
        lib_tendsto b l at_posinfinity /\
        beal_meas_integrable_on (\r. &1) (:real) f
        ==> ((\i. beal_meas_integral_on
                    (beal_lm_bose_impl_radial_nu
                       (beal_lm_bose_impl_zoom_f (Lm i) si) (b i))
                    (:real) f) --->
             beal_cone_sector_mass si *
             beal_meas_integral_on (\r. &1) (:real) f) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_SEED_TEST_EVENTUALLY_POS) THEN
  REWRITE_TAC[GSYM BEAL_LM_BOSE_IMPL_TENDS_LOG_CDENS] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_WEAK_OF_IOC THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_LM_BOSE_IMPL_RADIAL_NU_MEAS;
     BEAL_LM_BOSE_IMPL_RADIAL_NU_LE; BEAL_LM_BOSE_IMPL_REGULAR];
    ASM_SIMP_TAC[BEAL_MEAS_CONST; BEAL_CONE_SECTOR_MASS_POS; REAL_LT_IMP_LE];
    REWRITE_TAC[beal_meas_le; BEAL_CONE_SECTOR_MASS_LE_ONE; EMPTY_GSPEC;
                REAL_NEGLIGIBLE_EMPTY];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[BEAL_LM_BOSE_IMPL_TENDS_LOG_CREAL] THEN
    ASM_SIMP_TAC[BEAL_BOSE_SUPPORT_LEBESGUE_IOC;
      REAL_ARITH `x < y ==> max (y - x) (&0) = y - x`] THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC
     `\i:Z. (real_derivative (beal_lm_bose_impl_zoom_f ((Lm:Z->beal_lm) i) si)
                             (b i * exp y) -
             beal_lm_pot (Lm i) si (&1) (inv (b i))) -
            (real_derivative (beal_lm_bose_impl_zoom_f (Lm i) si)
                             (b i * exp x) -
             beal_lm_pot (Lm i) si (&1) (inv (b i)))` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `eventually (\i:Z. &0 < b i) l` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      X_GEN_TAC `i:Z` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`beal_lm_bose_impl_zoom_f ((Lm:Z->beal_lm) i) si`; `(b:Z->real) i`;
        `x:real`; `y:real`] BEAL_LM_BOSE_IMPL_RADIAL_NU_REAL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_LM_BOSE_IMPL_REGULAR] THEN REAL_ARITH_TAC;
      SUBST1_TAC(REAL_ARITH
       `beal_cone_sector_mass si * (y - x) =
        beal_cone_sector_mass si * (y + &1) -
        beal_cone_sector_mass si * (x + &1)`) THEN
      MATCH_MP_TAC REALLIM_SUB THEN ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_TENDS_D]]]);;

(* The weak limit of the measures beal_lm_mu (text of BEAL_BOSE_TENDS_MU) *)
let BEAL_LM_BOSE_IMPL_TENDS_MU = prove
 (`!p (Lm:Z->beal_lm) (z:(Z)net) si b f.
        (!i. beal_lm_local_model p (Lm i)) /\
        lib_tendsto b z at_posinfinity /\
        beal_meas_integrable_on beal_prof_log_haar (:real) f
        ==> ((\i. beal_meas_integral_on (beal_lm_mu (Lm i) si (b i)) (:real) f)
             ---> beal_cone_sector_mass si *
                  beal_meas_integral_on beal_prof_log_haar (:real) f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x:real | exp(--x) IN (:real)} = (:real)` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(PURE_REWRITE_RULE[GSYM BEAL_LM_BOSE_IMPL_RADIAL_NEG_EXP_EQ]
   (ISPECL [`\x:real. &1`; `(:real)`; `f:real->real`]
      BEAL_STIELTJES_MAP_NEG_EXP)) THEN
  ASM_SIMP_TAC[BEAL_MEAS_CONST; REAL_POS; REAL_LEBESGUE_MEASURABLE_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:Z->beal_lm`; `z:(Z)net`; `si:beal_sector`; `b:Z->real`;
    `\x:real. (f:real->real) (exp(--x))`] BEAL_LM_BOSE_IMPL_TENDS_LOG) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_BOSE_SEED_TEST_EVENTUALLY_POS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:Z` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_MU_EQ] THEN
  MP_TAC(ISPECL
   [`beal_lm_bose_impl_zoom_f ((Lm:Z->beal_lm) i) si`; `(b:Z->real) i`]
   BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_EQ) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_REGULAR] THEN
  DISCH_THEN(MP_TAC o SPECL [`(:real)`; `f:real->real`] o
    MATCH_MP BEAL_MEAS_EQ_INTEGRAL) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`beal_lm_bose_impl_radial_nu
       (beal_lm_bose_impl_zoom_f ((Lm:Z->beal_lm) i) si) (b i)`;
    `(:real)`; `f:real->real`] BEAL_STIELTJES_MAP_NEG_EXP) THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_NU_MEAS; REAL_LEBESGUE_MEASURABLE_UNIV]);;

type_invention_error := false;;
