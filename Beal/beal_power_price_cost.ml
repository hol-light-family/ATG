(* ========================================================================= *)
(* The price of a rig of power sensors over a price: the series leg of the   *)
(* signal of each sensor with a penalty sequence, the body of the rig (the   *)
(* body of its taps plus the legs of the sensors at their heights), its      *)
(* cone price (charge) and the price without penalties (cost).               *)
(*                                                                           *)
(*   beal_pp_rig_leg iota R p e z s f      the series leg of the signal of   *)
(*                                         the sensor s with the penalties f *)
(*   beal_pp_rig_body S iota R p e z f     the body of the rig               *)
(*   beal_pp_rig_charge S iota R p e z f   its cone price                    *)
(*   beal_pp_rig_cost S iota R p e z       the price without penalties       *)
(*   BEAL_PP_RIG_ABSORB_TAP                the body of the taps absorbs the  *)
(*                                         tap of \x. x at the site vec 0    *)
(*   BEAL_PP_RIG_AV_SIGNAL_LT              a bound c for the z s i is a      *)
(*                                         bound for the signal of s         *)
(*   BEAL_PP_RIG_SEP_BODY                  the body of a rig is separated    *)
(*   BEAL_PP_RIG_COST_EQ_POWER             the cost with the power legs in   *)
(*                                         place of the series legs, for     *)
(*                                         signals of absolute value <= 1    *)
(*   BEAL_PP_RIG_LEG, BEAL_PP_RIG_BODY     typing: a leg, a body over p on X *)
(*   BEAL_PP_RIG_BODY_CONGR, BEAL_PP_RIG_CHARGE_CONGR                        *)
(*                                         body and charge depend on the     *)
(*                                         penalties f on S only (used in    *)
(*                                         Beal/beal_power_price_loss.ml for *)
(*                                         its telescoping sum)              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Rigs: Beal/beal_power_price_power_sensors.ml. A price is p:beal_pmb,    *)
(*   which is its own price model; its field is beal_cone_pm_ring p, so the  *)
(*   signal is beal_pp_rig_signal (beal_cone_pm_ring p) iota R e z s. e is   *)
(*   e:A->B with ring_homomorphism (ka,beal_cone_pm_ring p) e; z is          *)
(*   z:idx->idx->B, typed on S and iota s.                                   *)
(* - The penalties are f:idx->num->real; no penalties is \s n. &0.           *)
(* - beal_pp_rig_leg, beal_pp_rig_body: the carrier is                       *)
(*   beal_pp_rig_carrier R (a rig knows its carrier X); the operations take  *)
(*   the carriers S, iota that their definitions need. The sum over S of     *)
(*   bodies is beal_cone_body_sum p X S; beal_cone_leg_series,               *)
(*   beal_cone_leg_power: Beal/beal_degree_power.ml; beal_cone_leg_at_site,  *)
(*   beal_cone_body_view, beal_cone_body_tap, beal_cone_body_sep,            *)
(*   beal_cone_body_cost: the cone files; the leg of the sensor s stands at  *)
(*   the site beal_cone_up (beal_pp_rig_top R s).                            *)
(* - BEAL_PP_RIG_ABSORB_TAP: the price model L is over a field of its own    *)
(*   (L:beal_pmb).                                                           *)
(* - BEAL_PP_RIG_AV_SIGNAL_LT: the typing of z s on iota s and of e is       *)
(*   explicit.                                                               *)
(* - BEAL_PP_RIG_COST_EQ_POWER: the hypothesis on the signals is for         *)
(*   s IN S and x IN X.                                                      *)
(* Lemmas: BEAL_PP_VIEW_SUP_COPY, BEAL_PP_BODY_VIEW_ABSORB (a view, and its  *)
(* body, absorb the copy or tap of a function that the view has at the       *)
(* site), BEAL_PP_INTEGRAL_MAP (ring homomorphisms preserve integrality      *)
(* over the integers).                                                       *)
(* Inputs: Beal/beal_power_price_power_sensors.ml, Beal/beal_cone_price.ml   *)
(* (beal_cone_body_cost; through it Beal/beal_cone_tap.ml,                   *)
(* Beal/beal_cone_at_site.ml, Beal/beal_cone_separation.ml,                  *)
(* Beal/beal_cone_body.ml), Beal/beal_degree_power.ml                        *)
(* (beal_cone_leg_series, beal_cone_leg_power,                               *)
(* BEAL_CONE_LEG_SERIES_ZERO_PEN); Tensor/tr_arith_place_value.ml            *)
(* (TR_ARITH_ABV_LE_ONE_OF_IS_INTEGRAL) through the prelude.                 *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_power_price_power_sensors.ml";;
needs "Beal/beal_cone_price.ml";;
needs "Beal/beal_degree_power.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Lemmas: a view absorbs the copy of a function that it has at a site, and  *)
(* so does its body; used by BEAL_PP_RIG_ABSORB_TAP and in                   *)
(* Beal/beal_power_price_loss.ml                                             *)
let BEAL_PP_VIEW_SUP_COPY = prove
 (`!(V:(S)view) X a (f:idx->B).
        rh_view_carrier V = X /\ rh_view_has V a f
        ==> rh_view_sup V (rh_view_copy X a f) = V`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; RH_VIEW_REL_IN;
    rh_view_has]);;

let BEAL_PP_BODY_VIEW_ABSORB = prove
 (`!(L:beal_pm) X V a (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\
        rh_view_carrier V = X /\ rh_view_has V a f
        ==> beal_cone_body_add L X (beal_cone_body_view L X V)
                                   (beal_cone_body_tap L X a f) =
            beal_cone_body_view L X V`,
  ASM_SMT_TAC[beal_cone_body_tap; BEAL_CONE_BODY_VIEW_SUP; RH_VIEW_REL_COPY;
    BEAL_PP_VIEW_SUP_COPY]);;

let BEAL_PP_RIG_ABSORB_TAP = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (L:beal_pmb).
        field ka /\ beal_pp_rig ka X S iota R /\ FINITE X /\ beal_cone_price_model L
        ==> beal_cone_body_add L X
              (beal_cone_body_view L X (beal_pp_rig_tap R))
              (beal_cone_body_tap L X (vec 0) (\x:idx. x)) =
            beal_cone_body_view L X (beal_pp_rig_tap R)`,
  ASM_SMT_TAC[BEAL_PP_BODY_VIEW_ABSORB; BEAL_PP_RIG_TAP; BEAL_PP_RIG_TAP_ZERO]);;

(* A ring homomorphism maps elements integral over the integers to such      *)
(* elements                                                                  *)
let BEAL_PP_INTEGRAL_MAP = prove
 (`!(ka:A ring) (kb:B ring) e c.
        ring_homomorphism (ka,kb) e /\
        integral_element (integer_ring,ka) (ring_of_int ka) c
        ==> integral_element (integer_ring,kb) (ring_of_int kb) (e c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `ka:A ring`; `kb:B ring`; `ring_of_int (ka:A ring)`;
    `e:A->B`; `c:A`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FUN_EQ_THM; o_THM;
    RING_HOMOMORPHISM_RING_OF_INT]);;

let BEAL_PP_RIG_AV_SIGNAL_LT = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) e z s c x.
        field ka /\ beal_pp_rig ka X S iota R /\ beal_cone_price_model p /\
        ring_homomorphism (ka,beal_cone_pm_ring p) e /\
        FINITE (iota s) /\ s IN S /\ x IN X /\ &0 < c /\
        (!i. i IN iota s
             ==> z s i IN ring_carrier (beal_cone_pm_ring p) /\
                 beal_cone_pm_av p (z s i) < c)
        ==> beal_cone_pm_av p
              (beal_pp_rig_signal (beal_cone_pm_ring p) iota R e z s x) < c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_rig_signal] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LT THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `integral_element (integer_ring,beal_cone_pm_ring (p:beal_pmb))
      (ring_of_int (beal_cone_pm_ring p))
      ((e:A->B) (beal_pp_rig_coeff (R:beal_prig) s i x))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PP_INTEGRAL_MAP; BEAL_PP_RIG_INTEGRAL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  ASM_SMT_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; TR_ARITH_ABV_LE_ONE_OF_IS_INTEGRAL;
    ABSOLUTE_VALUE_POS; REAL_LE_LMUL; REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The leg of a sensor, the body of a rig.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_pp_rig_leg = new_definition
 `beal_pp_rig_leg (iota:idx->idx->bool) (R:beal_prig) (p:beal_pmb)
                  (e:A->B) (z:idx->idx->B) (s:idx) (f:num->real) =
    beal_cone_leg_series p (beal_pp_rig_carrier R)
      (beal_pp_rig_signal (beal_cone_pm_ring p) iota R e z s) f`;;

(* The leg of a sensor is a leg over p on X *)
let BEAL_PP_RIG_LEG = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z s f.
        beal_pp_rig ka X S iota R /\ FINITE X /\ beal_cone_price_model p
        ==> beal_cone_leg p X (beal_pp_rig_leg iota R p e z s f)`,
  ASM_SMT_TAC[beal_pp_rig_leg; BEAL_PP_RIG_CARRIER; BEAL_CONE_LEG_SERIES;
    BEAL_PP_RIG_SIGNAL]);;

let beal_pp_rig_body = new_definition
 `beal_pp_rig_body (S:idx->bool) (iota:idx->idx->bool) (R:beal_prig)
                   (p:beal_pmb) (e:A->B) (z:idx->idx->B)
                   (f:idx->num->real) =
    beal_cone_body_add p (beal_pp_rig_carrier R)
      (beal_cone_body_view p (beal_pp_rig_carrier R) (beal_pp_rig_tap R))
      (beal_cone_body_sum p (beal_pp_rig_carrier R) S
         (\s. beal_cone_leg_at_site p (beal_pp_rig_carrier R)
                (beal_pp_rig_leg iota R p e z s (f s))
                (beal_cone_up (beal_pp_rig_top R s))))`;;

(* The body of a rig is a body over p on X *)
let BEAL_PP_RIG_BODY = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z f.
        beal_pp_rig ka X S iota R /\ FINITE X /\ FINITE S /\
        beal_cone_price_model p
        ==> beal_cone_body p X (beal_pp_rig_body S iota R p e z f)`,
  ASM_SMT_TAC[beal_pp_rig_body; BEAL_PP_RIG_CARRIER; BEAL_CONE_BODY_ADD;
    BEAL_CONE_BODY_VIEW; BEAL_PP_RIG_TAP; BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE;
    BEAL_PP_RIG_LEG]);;

let BEAL_PP_RIG_SEP_BODY = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z f.
        beal_pp_rig ka X S iota R /\ FINITE X /\ FINITE S /\
        beal_cone_price_model p
        ==> beal_cone_body_sep p X (beal_pp_rig_body S iota R p e z f)`,
  ASM_SMT_TAC[beal_pp_rig_body; BEAL_PP_RIG_CARRIER; BEAL_PP_RIG_TAP;
    BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_SUM;
    BEAL_CONE_LEG_AT_SITE; BEAL_PP_RIG_LEG; BEAL_CONE_BODY_SEP_VIEW;
    BEAL_PP_RIG_SEPARATES]);;

(* The body depends on the penalties on S only (encoding) *)
let BEAL_PP_RIG_BODY_CONGR = prove
 (`!S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z f f'.
        beal_cone_price_model p /\ (!s. s IN S ==> f s = f' s)
        ==> beal_pp_rig_body S iota R p e z f =
            beal_pp_rig_body S iota R p e z f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_rig_body] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[beal_cone_body_sum; beal_cone_body_monoid;
    BEAL_CONE_CSUM_EQ; BEAL_CONE_BODY_MONOID]);;

(* ------------------------------------------------------------------------- *)
(* The price of a rig.                                                       *)
(* ------------------------------------------------------------------------- *)

let beal_pp_rig_charge = new_definition
 `beal_pp_rig_charge (S:idx->bool) (iota:idx->idx->bool) (R:beal_prig)
                     (p:beal_pmb) (e:A->B) (z:idx->idx->B)
                     (f:idx->num->real) =
    beal_cone_body_cost p (beal_pp_rig_carrier R)
      (beal_pp_rig_body S iota R p e z f) (beal_pp_rig_env R)`;;

(* The charge depends on the penalties on S only (encoding) *)
let BEAL_PP_RIG_CHARGE_CONGR = prove
 (`!S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z f f'.
        beal_cone_price_model p /\ (!s. s IN S ==> f s = f' s)
        ==> beal_pp_rig_charge S iota R p e z f =
            beal_pp_rig_charge S iota R p e z f'`,
  ASM_SMT_TAC[beal_pp_rig_charge; BEAL_PP_RIG_BODY_CONGR]);;

(* The price without penalties *)
let beal_pp_rig_cost = new_definition
 `beal_pp_rig_cost (S:idx->bool) (iota:idx->idx->bool) (R:beal_prig)
                   (p:beal_pmb) (e:A->B) (z:idx->idx->B) =
    beal_pp_rig_charge S iota R p e z (\s (n:num). &0)`;;

let BEAL_PP_RIG_COST_EQ_POWER = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z.
        beal_pp_rig ka X S iota R /\ FINITE X /\ FINITE S /\
        beal_cone_price_model p /\
        (!s x. s IN S /\ x IN X
               ==> beal_cone_pm_av p
                     (beal_pp_rig_signal (beal_cone_pm_ring p) iota R e z s x)
                   <= &1)
        ==> beal_pp_rig_cost S iota R p e z =
            beal_cone_body_cost p X
              (beal_cone_body_add p X
                 (beal_cone_body_view p X (beal_pp_rig_tap R))
                 (beal_cone_body_sum p X S
                    (\s. beal_cone_leg_at_site p X
                           (beal_cone_leg_power p X
                              (beal_pp_rig_signal (beal_cone_pm_ring p) iota R
                                                  e z s))
                           (beal_cone_up (beal_pp_rig_top R s)))))
              (beal_pp_rig_env R)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pp_rig_cost; beal_pp_rig_charge; beal_pp_rig_body;
              beal_pp_rig_leg] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_cone_body_sum; beal_cone_body_monoid] THEN
  MATCH_MP_TAC BEAL_CONE_CSUM_EQ THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM beal_cone_body_monoid; BEAL_CONE_BODY_MONOID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_SERIES_ZERO_PEN; beal_cone_pm_int; IN_ELIM_THM;
    BEAL_PP_RIG_SIGNAL]);;

type_invention_error := false;;
