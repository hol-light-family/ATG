(* ========================================================================= *)
(* Support file of Beal/beal_bose_regular.ml: the facts about one-sided      *)
(* derivatives on the line that Multivariate/realanalysis.ml does not have   *)
(* in the real-variable form.                                                *)
(*                                                                           *)
(*   BEAL_BOSE_SUPPORT_DERIVATIVE_LEFT_RIGHT                                 *)
(*       a derivative at x is a left derivative and a right derivative       *)
(*       with the same value                                                 *)
(*   BEAL_BOSE_SUPPORT_DERIVATIVE_UNIQUE_LEFT, _UNIQUE_RIGHT                 *)
(*       one-sided derivatives are unique                                    *)
(*   BEAL_BOSE_SUPPORT_CONVEX_ONE_SIDED                                      *)
(*       a convex function on the line has a left derivative l x and a       *)
(*       right derivative r x at every point, with l x <= r x and            *)
(*       r x <= l y for x < y                                                *)
(*                                                                           *)
(* Encoding. (f has_real_derivative a) (atreal x within {t | t <= x}) is     *)
(* the left derivative, with {t | x <= t} the right one; the open            *)
(* half-lines give the same notions (the point x is not part of the          *)
(* limit).                                                                   *)
(* What the tree has and where: real_convex_on with                          *)
(* REAL_CONVEX_ON_DERIVATIVE_SECANT_IMP,                                     *)
(* REAL_CONVEX_ON_SECANT_DERIVATIVE_IMP,                                     *)
(* REAL_CONVEX_ON_DERIVATIVE_INCREASING,                                     *)
(* HAS_REAL_DERIVATIVE_INCREASING_IMP, REAL_LE_X_SINH in                     *)
(* Multivariate/realanalysis.ml; CONVEX_ON_DIRECTIONAL_DERIVATIVE_FUNCTIONS  *)
(* (one-sided derivatives of a convex function real^1 -> real) in            *)
(* Multivariate/integration.ml, from which                                   *)
(* BEAL_BOSE_SUPPORT_CONVEX_ONE_SIDED is derived.                            *)
(* Inputs: the real analysis of Multivariate through the preludes. No Beal   *)
(* file.                                                                     *)
(* Used in Beal/beal_bose_regular.ml (BEAL_LM_BOSE_IMPL_DIFF_OF_SUM, and     *)
(* the proof of the differentiability of the cost at 0).                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* One-sided derivatives.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_BOSE_SUPPORT_DERIVATIVE_LEFT_RIGHT = prove
 (`!f f' x. (f has_real_derivative f') (atreal x) <=>
            (f has_real_derivative f') (atreal x within {t | t <= x}) /\
            (f has_real_derivative f') (atreal x within {t | x <= t})`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; HAS_REAL_DERIVATIVE_WITHINREAL;
    REALLIM_ATREAL; REALLIM_WITHINREAL; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let BEAL_BOSE_SUPPORT_DERIVATIVE_UNIQUE_LEFT = prove
 (`!f a b x. (f has_real_derivative a) (atreal x within {t | t <= x}) /\
             (f has_real_derivative b) (atreal x within {t | t <= x})
             ==> a = b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_WITHINREAL; REALLIM_WITHINREAL;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(&0 < abs(a - b)) ==> a = b`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abs(a - b) / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abs(a - b) / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x - min d1 d2 / &2`) THEN
  ASM_SMT_TAC[]);;

let BEAL_BOSE_SUPPORT_DERIVATIVE_UNIQUE_RIGHT = prove
 (`!f a b x. (f has_real_derivative a) (atreal x within {t | x <= t}) /\
             (f has_real_derivative b) (atreal x within {t | x <= t})
             ==> a = b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_WITHINREAL; REALLIM_WITHINREAL;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(&0 < abs(a - b)) ==> a = b`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abs(a - b) / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abs(a - b) / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x + min d1 d2 / &2`) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Convex functions on the line.                                             *)
(* ------------------------------------------------------------------------- *)

(* The one-sided derivatives of a function convex on the whole line *)
let BEAL_BOSE_SUPPORT_CONVEX_ONE_SIDED = prove
 (`!f. f real_convex_on (:real)
       ==> ?l r. (!x. (f has_real_derivative l x)
                      (atreal x within {t | t <= x})) /\
                 (!x. (f has_real_derivative r x)
                      (atreal x within {t | x <= t})) /\
                 (!x. l x <= r x) /\
                 (!x y. x < y ==> r x <= l y)`,
  GEN_TAC THEN REWRITE_TAC[REAL_CONVEX_ON; IMAGE_LIFT_UNIV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(f:real->real) o drop`; `(:real^1)`]
    CONVEX_ON_DIRECTIONAL_DERIVATIVE_FUNCTIONS) THEN
  ASM_REWRITE_TAC[IS_INTERVAL_UNIV; OPEN_UNIV; IN_UNIV;
                  LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\x. drop((l:real^1->real^1)(lift x))`;
    `\x. drop((r:real^1->real^1)(lift x))`] THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_WITHIN; LIFT_DROP] THEN
  SUBGOAL_THEN
   `(!x. IMAGE lift {t | t <= x} = {t | drop t <= drop(lift x)}) /\
    (!x. IMAGE lift {t | x <= t} = {t | drop(lift x) <= drop t})`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; LIFT_DROP] THEN
    ASM_SMT_TAC[LIFT_DROP];
    ALL_TAC] THEN
  ASM_SMT_TAC[LIFT_DROP]);;

type_invention_error := false;;
