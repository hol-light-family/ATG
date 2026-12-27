(* ========================================================================= *)
(* Rigs of power sensors: an environment and a system of taps on the         *)
(* assignments, the heights of finitely many sensors, and for each sensor a  *)
(* finite family of integral coefficient functions; the dilation of a rig    *)
(* and the signal of a sensor (the linear combination of its coefficients    *)
(* with given variables, evaluated in a commutative ring).                   *)
(*                                                                           *)
(*   :beal_prig                      the type of rigs, with the validity     *)
(*                                   predicate beal_pp_rig ka X S iota R     *)
(*   beal_pp_rig_env R, _tap R,      the components of a rig                 *)
(*   _top R, _coeff R                                                        *)
(*   beal_pp_rig_carrier R           the set X of a rig                      *)
(*   beal_pp_rig_typed S iota R si   the coefficient functions of a sensor s *)
(*                                   are typed by the sector si s            *)
(*   beal_pp_rig_scale R g           the dilation of R by g                  *)
(*   beal_pp_rig_signal kb iota R e z s x                                    *)
(*                                   the signal of the sensor s at x         *)
(*   BEAL_PP_RIG_TAP_ZERO, BEAL_PP_RIG_INTEGRAL                              *)
(*                                   the two conditions of validity          *)
(*   BEAL_PP_RIG_EXT                 rigs with the same components are equal *)
(*   BEAL_PP_RIG_SEPARATES           the tap of a rig separates              *)
(*   BEAL_PP_RIG_MAP_SIGNAL          a ring homomorphism maps the signal to  *)
(*                                   the signal with the mapped e and z      *)
(*   BEAL_PP_RIG_SIGNAL_TYPED        the signal of s is typed by si s        *)
(*                                                                           *)
(* Encoding (as for the trials of Beal/beal_gauss_trial.ml).                 *)
(* - A rig is a tuple R = (env,tap,top,coeff) : beal_prig over the type      *)
(*   variable A, with the validity predicate beal_pp_rig ka X S iota R whose *)
(*   conjuncts are the typing and the two conditions. The field of the       *)
(*   coefficients is ka:A ring; the assignments are a set X of idx; the      *)
(*   sensors are a set S of idx, and the index sets of their coefficient     *)
(*   families are a family iota:idx->idx->bool of sets of idx. S and iota    *)
(*   are NOT components of the tuple: the operations take those that their   *)
(*   definitions need (beal_pp_rig_signal: iota; beal_pp_rig_typed: S and    *)
(*   iota), before the rig. That S, the sets iota s and X are finite and     *)
(*   that X is not empty are hypotheses of the statements that need them.    *)
(* - The environment is a beal_env with carrier X, the tap a (real^2)view    *)
(*   with carrier X (Tensor/rh_price_view_defs.ml). A rig knows its set X:   *)
(*   it is beal_pp_rig_carrier R, the carrier of the environment.            *)
(* - The heights are top:idx->real and the coefficients are                  *)
(*   beal_pp_rig_coeff R s i x : A. Both are functions that are only         *)
(*   applied: they are not normalized, the predicate constrains the          *)
(*   coefficients on S, iota s and X, and no definition looks outside.       *)
(*   Equality of rigs is equality of the tuples (BEAL_PP_RIG_EXT): the       *)
(*   operations on rigs (beal_pp_rig_scale, and beal_pp_rig_trial of         *)
(*   Beal/beal_power_price_trial.ml) are defined so that the equations       *)
(*   between rigs and between their trials hold as equations of tuples.      *)
(* - The condition on the tap is rh_view_has (beal_pp_rig_tap R) (vec 0)     *)
(*   (\x. x); integral over the integers is integral_element                 *)
(*   (integer_ring,ka) (ring_of_int ka) a (ANT/integral.ml; it contains      *)
(*   a IN ring_carrier ka), as in Beal/beal_gauss_integral.ml.               *)
(* - beal_pp_rig_signal: the commutative ring is kb:B ring (a field of       *)
(*   prices, or the polynomial ring of Beal/beal_power_price_trial.ml), the  *)
(*   coefficients are mapped by e:A->B with ring_homomorphism (ka,kb) e, the *)
(*   variables are z:idx->idx->B, and the sum over iota s is                 *)
(*   ring_sum kb (iota s).                                                   *)
(* - No finiteness and no field hypothesis is in the predicate (as for       *)
(*   trials); field ka is a hypothesis where a statement needs it.           *)
(* - BEAL_PP_RIG_MAP_SIGNAL has the typing of z s on iota s as a hypothesis; *)
(*   BEAL_PP_RIG_SIGNAL_TYPED needs no validity hypothesis.                  *)
(* Lemmas: the conditions of validity as projections (BEAL_PP_RIG_ENV, _TAP, *)
(* _CARRIER, _TAP_ZERO, _INTEGRAL), the typing of the coefficients (_COEFF), *)
(* the components of the dilation (_SCALE_CLAUSES),                          *)
(* the typing of the signal (_SIGNAL: a value in the carrier, for all        *)
(* arguments).                                                               *)
(* Inputs: Beal/beal_cone_environment.ml (beal_env, beal_cone_env_typed);    *)
(* Tensor/rh_price_view_defs.ml (views) through the prelude.                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_environment.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rigs: the tuples (env,tap,top,coeff).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_prig",
 `:beal_env#(real^2)view#(idx->real)#(idx->idx->idx->A)`);;

let beal_pp_rig_env = new_definition
 `beal_pp_rig_env (R:beal_prig) = FST R`;;

let beal_pp_rig_tap = new_definition
 `beal_pp_rig_tap (R:beal_prig) = FST(SND R)`;;

let beal_pp_rig_top = new_definition
 `beal_pp_rig_top (R:beal_prig) = FST(SND(SND R))`;;

let beal_pp_rig_coeff = new_definition
 `beal_pp_rig_coeff (R:beal_prig) = SND(SND(SND R))`;;

(* The set X of a rig: the carrier of its environment *)
let beal_pp_rig_carrier = new_definition
 `beal_pp_rig_carrier (R:beal_prig) =
    beal_cone_env_carrier (beal_pp_rig_env R)`;;

let beal_pp_rig = new_definition
 `beal_pp_rig (ka:A ring) (X:idx->bool) (S:idx->bool)
              (iota:idx->idx->bool) (R:beal_prig) <=>
    beal_cone_env_carrier (beal_pp_rig_env R) = X /\
    rh_view_carrier (beal_pp_rig_tap R) = X /\
    rh_view_has (beal_pp_rig_tap R) (vec 0:real^2) (\x:idx. x) /\
    (!s i x. s IN S /\ i IN iota s /\ x IN X
             ==> integral_element (integer_ring,ka) (ring_of_int ka)
                   (beal_pp_rig_coeff R s i x))`;;

(* The conditions of validity, as projections.                               *)

(* The carrier of the environment is X *)
let BEAL_PP_RIG_ENV = prove
 (`!(ka:A ring) X S iota (R:beal_prig).
        beal_pp_rig ka X S iota R
        ==> beal_cone_env_carrier (beal_pp_rig_env R) = X`,
  SIMP_TAC[beal_pp_rig]);;

(* The carrier of a rig is X *)
let BEAL_PP_RIG_CARRIER = prove
 (`!(ka:A ring) X S iota (R:beal_prig).
        beal_pp_rig ka X S iota R ==> beal_pp_rig_carrier R = X`,
  SIMP_TAC[beal_pp_rig; beal_pp_rig_carrier]);;

(* The carrier of the tap is X *)
let BEAL_PP_RIG_TAP = prove
 (`!(ka:A ring) X S iota (R:beal_prig).
        beal_pp_rig ka X S iota R
        ==> rh_view_carrier (beal_pp_rig_tap R) = X`,
  SIMP_TAC[beal_pp_rig]);;

let BEAL_PP_RIG_TAP_ZERO = prove
 (`!(ka:A ring) X S iota (R:beal_prig).
        beal_pp_rig ka X S iota R
        ==> rh_view_has (beal_pp_rig_tap R) (vec 0:real^2) (\x:idx. x)`,
  SIMP_TAC[beal_pp_rig]);;

let BEAL_PP_RIG_INTEGRAL = prove
 (`!(ka:A ring) X S iota (R:beal_prig) s i x.
        beal_pp_rig ka X S iota R /\ s IN S /\ i IN iota s /\ x IN X
        ==> integral_element (integer_ring,ka) (ring_of_int ka)
              (beal_pp_rig_coeff R s i x)`,
  SIMP_TAC[beal_pp_rig]);;

(* Typing of the coefficients: values in the carrier of ka *)
let BEAL_PP_RIG_COEFF = prove
 (`!(ka:A ring) X S iota (R:beal_prig) s i x.
        beal_pp_rig ka X S iota R /\ s IN S /\ i IN iota s /\ x IN X
        ==> beal_pp_rig_coeff R s i x IN ring_carrier ka`,
  ASM_SMT_TAC[BEAL_PP_RIG_INTEGRAL; INTEGRAL_ELEMENT_IN_CARRIER]);;

(* Rigs with the same components are equal *)
let BEAL_PP_RIG_EXT = prove
 (`!(R:beal_prig) (R':beal_prig).
        R = R' <=>
        beal_pp_rig_env R = beal_pp_rig_env R' /\
        beal_pp_rig_tap R = beal_pp_rig_tap R' /\
        beal_pp_rig_top R = beal_pp_rig_top R' /\
        beal_pp_rig_coeff R = beal_pp_rig_coeff R'`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pp_rig_env; beal_pp_rig_tap;
              beal_pp_rig_top; beal_pp_rig_coeff; PAIR_EQ]);;

let BEAL_PP_RIG_SEPARATES = prove
 (`!(ka:A ring) X S iota (R:beal_prig).
        beal_pp_rig ka X S iota R
        ==> rh_view_separates (beal_pp_rig_tap R)`,
  ASM_SMT_TAC[BEAL_PP_RIG_TAP_ZERO; rh_view_has; rh_view_separates]);;

let beal_pp_rig_typed = new_definition
 `beal_pp_rig_typed (S:idx->bool) (iota:idx->idx->bool) (R:beal_prig)
                    (si:idx->beal_sector) <=>
    !s i. s IN S /\ i IN iota s
          ==> beal_cone_env_typed (beal_pp_rig_env R) (si s)
                (beal_pp_rig_coeff R s i)`;;

(* ------------------------------------------------------------------------- *)
(* Dilation.                                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_pp_rig_scale = new_definition
 `beal_pp_rig_scale (R:beal_prig) (g:real) =
    (beal_pp_rig_env R,
     rh_view_map (beal_pp_rig_tap R) (\a:real^2. g % a),
     (\s. g * beal_pp_rig_top R s),
     beal_pp_rig_coeff R)`;;

(* The components of the dilation *)
let BEAL_PP_RIG_SCALE_CLAUSES = prove
 (`(!(R:beal_prig) g.
        beal_pp_rig_env (beal_pp_rig_scale R g) = beal_pp_rig_env R) /\
   (!(R:beal_prig) g.
        beal_pp_rig_tap (beal_pp_rig_scale R g) =
        rh_view_map (beal_pp_rig_tap R) (\a. g % a)) /\
   (!(R:beal_prig) g s.
        beal_pp_rig_top (beal_pp_rig_scale R g) s =
        g * beal_pp_rig_top R s) /\
   (!(R:beal_prig) g.
        beal_pp_rig_coeff (beal_pp_rig_scale R g) = beal_pp_rig_coeff R) /\
   (!(R:beal_prig) g.
        beal_pp_rig_carrier (beal_pp_rig_scale R g) =
        beal_pp_rig_carrier R)`,
  REWRITE_TAC[beal_pp_rig_scale; beal_pp_rig_env; beal_pp_rig_tap;
              beal_pp_rig_top; beal_pp_rig_coeff; beal_pp_rig_carrier]);;

(* ------------------------------------------------------------------------- *)
(* The signal of a sensor.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The signal: the input to the power leg of sensor s, evaluated in a        *)
(* commutative ring kb                                                       *)
let beal_pp_rig_signal = new_definition
 `beal_pp_rig_signal (kb:B ring) (iota:idx->idx->bool) (R:beal_prig)
                     (e:A->B) (z:idx->idx->B) (s:idx) (x:idx) =
    ring_sum kb (iota s)
      (\i. ring_mul kb (z s i) (e (beal_pp_rig_coeff R s i x)))`;;

(* Typing of the signal: a value in the ring, for all arguments *)
let BEAL_PP_RIG_SIGNAL = prove
 (`!(kb:B ring) iota (R:beal_prig) e z s x.
        beal_pp_rig_signal kb iota R e z s x IN ring_carrier kb`,
  REWRITE_TAC[beal_pp_rig_signal; RING_SUM]);;

let BEAL_PP_RIG_MAP_SIGNAL = prove
 (`!(ka:A ring) (kb:B ring) (kc:C ring) X S iota (R:beal_prig) e z s x f.
        beal_pp_rig ka X S iota R /\ FINITE (iota s) /\
        ring_homomorphism (ka,kb) e /\ ring_homomorphism (kb,kc) f /\
        (!i. i IN iota s ==> z s i IN ring_carrier kb) /\
        s IN S /\ x IN X
        ==> f (beal_pp_rig_signal kb iota R e z s x) =
            beal_pp_rig_signal kc iota R (\a. f (e a)) (\t i. f (z t i)) s x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_rig_signal] THEN
  MP_TAC(ISPECL
   [`\i:idx. ring_mul kb ((z:idx->idx->B) s i)
               ((e:A->B) (beal_pp_rig_coeff (R:beal_prig) s i x))`;
    `(iota:idx->idx->bool) s`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism (kb:B ring,kc:C ring) f`))) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; o_THM; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_IN_CARRIER; BEAL_PP_RIG_COEFF]);;

(* The signal of a typed rig is typed (no validity hypothesis is needed) *)
let BEAL_PP_RIG_SIGNAL_TYPED = prove
 (`!(kb:B ring) S iota (R:beal_prig) si (e:A->B) z s.
        beal_pp_rig_typed S iota R si /\ s IN S
        ==> beal_cone_env_typed (beal_pp_rig_env R) (si s)
              (beal_pp_rig_signal kb iota R e z s)`,
  ASM_SMT_TAC[beal_pp_rig_typed; beal_cone_env_typed; beal_pp_rig_signal;
    RING_SUM_EQ]);;

type_invention_error := false;;
