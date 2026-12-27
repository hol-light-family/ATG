(* ========================================================================= *)
(* Parameters for the clock construction (the finite estimates of the        *)
(* high-digit construction): q, m, M, the slack parameter B, and derived     *)
(* scales.                                                                   *)
(*                                                                           *)
(* Encoding. The parameters are a record of type rh_clock_params built by    *)
(* rh_clock_params_mk q m M B, with the predicate rh_clock_params p for the  *)
(* six conditions on them (the lower bounds for q, B, m, M and the upper     *)
(* bounds for m, M, in this order). Accessors: rh_clock_params_q,            *)
(* rh_clock_params_m, rh_clock_params_big_m (for M) and                      *)
(* rh_clock_params_big_b (for B): the systematic names of M and B would      *)
(* collide with those of m and of the derived scale b. The derived values    *)
(* k, d, a, b, V, Z, r, tol are rh_clock_params_k, _d, _a, _b, _v, _z, _r,   *)
(* _tol.                                                                     *)
(*                                                                           *)
(* RH_CLOCK_PARAMS_LOWER (the four lower bounds) and RH_CLOCK_PARAMS_BOUNDS  *)
(* (all six conditions) assume rh_clock_params p.                            *)
(*                                                                           *)
(* Priority: prioritize_real; natural-number components are typed.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_clock_params_INDUCT,rh_clock_params_RECURSION = define_type
 "rh_clock_params = rh_clock_params_mk num num real num";;

let rh_clock_params_q = define
 `rh_clock_params_q (rh_clock_params_mk q m bm bb) = q`;;

let rh_clock_params_m = define
 `rh_clock_params_m (rh_clock_params_mk q m bm bb) = m`;;

let rh_clock_params_big_m = define
 `rh_clock_params_big_m (rh_clock_params_mk q m bm bb) = bm`;;

let rh_clock_params_big_b = define
 `rh_clock_params_big_b (rh_clock_params_mk q m bm bb) = bb`;;

let rh_clock_params = new_definition
 `rh_clock_params (p:rh_clock_params) <=>
        1000000 <= rh_clock_params_q p /\
        rh_clock_params_q p <= rh_clock_params_big_b p /\
        rh_clock_params_big_b p EXP 500 <= rh_clock_params_m p /\
        &1000 * &(rh_clock_params_q p) <= rh_clock_params_big_m p /\
        &(rh_clock_params_m p) <= exp(&(rh_clock_params_big_b p)) /\
        rh_clock_params_big_m p <= exp(&(rh_clock_params_big_b p))`;;

(* ------------------------------------------------------------------------- *)
(* Derived parameters.                                                       *)
(* ------------------------------------------------------------------------- *)

let rh_clock_params_k = new_definition
 `rh_clock_params_k (p:rh_clock_params) =
        4 * rh_clock_params_m p * rh_clock_params_big_b p`;;

let rh_clock_params_d = new_definition
 `rh_clock_params_d (p:rh_clock_params) =
        2 * rh_clock_params_m p * rh_clock_params_big_b p`;;

let rh_clock_params_a = new_definition
 `rh_clock_params_a (p:rh_clock_params) =
        &1 / (&10 * &(rh_clock_params_q p) * &(rh_clock_params_k p))`;;

let rh_clock_params_b = new_definition
 `rh_clock_params_b (p:rh_clock_params) =
        &10 / (&(rh_clock_params_q p) * &(rh_clock_params_k p))`;;

let rh_clock_params_v = new_definition
 `rh_clock_params_v (p:rh_clock_params) =
        (&(rh_clock_params_m p) * rh_clock_params_big_m p) pow 40`;;

let rh_clock_params_z = new_definition
 `rh_clock_params_z (p:rh_clock_params) =
        (&(rh_clock_params_m p) * rh_clock_params_big_m p) pow 60`;;

let rh_clock_params_r = new_definition
 `rh_clock_params_r (p:rh_clock_params) = rh_clock_params_big_b p EXP 400`;;

let rh_clock_params_tol = new_definition
 `rh_clock_params_tol (p:rh_clock_params) =
        exp(--(&(rh_clock_params_big_b p) pow 40))`;;

(* ------------------------------------------------------------------------- *)
(* The bounds on the parameters.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_PARAMS_LOWER = prove
 (`!p. rh_clock_params p
       ==> 1000000 <= rh_clock_params_q p /\
           rh_clock_params_q p <= rh_clock_params_big_b p /\
           rh_clock_params_big_b p EXP 500 <= rh_clock_params_m p /\
           &1000 * &(rh_clock_params_q p) <= rh_clock_params_big_m p`,
  SIMP_TAC[rh_clock_params]);;

let RH_CLOCK_PARAMS_BOUNDS = prove
 (`!p. rh_clock_params p
       ==> (1000000 <= rh_clock_params_q p /\
            rh_clock_params_q p <= rh_clock_params_big_b p /\
            rh_clock_params_big_b p EXP 500 <= rh_clock_params_m p /\
            &1000 * &(rh_clock_params_q p) <= rh_clock_params_big_m p) /\
           (&(rh_clock_params_m p) <= exp(&(rh_clock_params_big_b p)) /\
            rh_clock_params_big_m p <= exp(&(rh_clock_params_big_b p)))`,
  SIMP_TAC[rh_clock_params]);;
