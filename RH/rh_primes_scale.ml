(* ========================================================================= *)
(* Regular scales: integer data b, m = b^J, X = m^2 b^100                    *)
(* (rh_primes_xval), the fundamental band L with its trimmed core            *)
(* (rh_primes_regular_l), the band of dilations H (rh_primes_regular_h),     *)
(* the prime excess predicate rh_primes_band_excess for arbitrary prime      *)
(* weights, and the properties that hold for all large scales, b tending     *)
(* to infinity (rh_primes_scale_large).                                      *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The scale parameters (J, c with 100000 <= J and 0 < c) are a pair      *)
(*    P:num#real, with accessors rh_primes_scale_params_j,                   *)
(*    rh_primes_scale_params_c and the validity predicate                    *)
(*    rh_primes_scale_params P.                                              *)
(*  - A scale for q and P is a value s of the record type rh_scale           *)
(*    (constructor rh_primes_scale_mk b m u L core H, accessors              *)
(*    rh_primes_scale_b, _m, _u, _l, _core, _h) together with the validity   *)
(*    predicate rh_primes_scale q P s, the conjunction of the conditions on  *)
(*    the data, the band validity of L, core, H and the validity of P        *)
(*    itself. So the lemmas below need only rh_primes_scale q P s.           *)
(*  - rh_primes_scale_large q P Q means that Q holds eventually along the    *)
(*    scales, i.e. Q s for all valid s with b s >= some N. Frequently is     *)
(*    rh_primes_scale_frequently q P Q (for every N some valid s with        *)
(*    b s >= N and Q s), the negation of eventually not Q. Lemmas for users: *)
(*    RH_PRIMES_SCALE_LARGE_MONO, _AND,                                      *)
(*    RH_PRIMES_SCALE_FREQUENTLY_LARGE_AND.                                  *)
(*  - That f tends to infinity along the scales is stated as: for every      *)
(*    bound N, f s >= N eventually (RH_PRIMES_SCALE_TENDSTO_M,               *)
(*    _TENDSTO_B_REAL, _TENDSTO_M_REAL).                                     *)
(*  - The interior of a set of reals is euclideanreal interior_of.           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_primes_band.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Prime scale X = m^2 b^100.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_primes_xval = new_definition
 `rh_primes_xval (b:num) (m:num) = (&m:real) pow 2 * (&b:real) pow 100`;;

(* ------------------------------------------------------------------------- *)
(* The fundamental band L and its trimmed core.                              *)
(* ------------------------------------------------------------------------- *)

let rh_primes_regular_l = new_definition
 `rh_primes_regular_l (b:num) (m:num) (q:num)
                      (L:real#real->bool) (core:real#real->bool) <=>
        rh_primes_band_carrier L SUBSET real_interval[&1 / &b,&b] /\
        rh_primes_band_card L <= m EXP 100 /\
        rh_primes_band_fundamental L (&q) /\
        rh_primes_band_carrier core SUBSET rh_primes_band_carrier L /\
        (!x y. x IN rh_primes_band_carrier core /\
               abs(y - x) <= &1 / (&m:real) pow 100
               ==> y IN euclideanreal interior_of rh_primes_band_carrier L) /\
        log(&q) - &1 / (&m:real) pow 3 <= rh_primes_band_log_length core`;;

(* ------------------------------------------------------------------------- *)
(* The band of dilations H; c is a fixed positive real.                      *)
(* ------------------------------------------------------------------------- *)

let rh_primes_regular_h = new_definition
 `rh_primes_regular_h (b:num) (m:num) (c:real) (H:real#real->bool) <=>
        rh_primes_band_carrier H SUBSET real_interval[&1 / &b,&b] /\
        c * log(&m) <= &(rh_primes_band_card H) /\
        &(rh_primes_band_card H) <= inv c * log(&m) /\
        (!i. i IN H ==> c <= log(SND i) - log(FST i))`;;

(* ------------------------------------------------------------------------- *)
(* Prime excess persists throughout H for the weight w.                      *)
(* ------------------------------------------------------------------------- *)

let rh_primes_band_excess = new_definition
 `rh_primes_band_excess (b:num) (m:num) (q:num) (H:real#real->bool)
                        (core:real#real->bool) (d:num) (w:num->real) <=>
        !s. s IN rh_primes_band_carrier H
            ==> log(&q) / &d + &b / &m <=
                rh_primes_band_weight core (s / rh_primes_xval b m) w`;;

(* ------------------------------------------------------------------------- *)
(* Parameters held fixed in the asymptotics.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_primes_scale_params_j = new_definition
 `rh_primes_scale_params_j (P:num#real) = FST P`;;

let rh_primes_scale_params_c = new_definition
 `rh_primes_scale_params_c (P:num#real) = SND P`;;

let rh_primes_scale_params = new_definition
 `rh_primes_scale_params (P:num#real) <=>
        100000 <= rh_primes_scale_params_j P /\
        &0 < rh_primes_scale_params_c P`;;

(* ------------------------------------------------------------------------- *)
(* Regular data at one scale: the record and its validity.                   *)
(* ------------------------------------------------------------------------- *)

let rh_scale_INDUCT,rh_scale_RECURSION = define_type
 "rh_scale = rh_primes_scale_mk num num num (real#real->bool)
                                (real#real->bool) (real#real->bool)";;

let rh_primes_scale_b = new_recursive_definition rh_scale_RECURSION
 `rh_primes_scale_b (rh_primes_scale_mk b m u L core H) = b`;;

let rh_primes_scale_m = new_recursive_definition rh_scale_RECURSION
 `rh_primes_scale_m (rh_primes_scale_mk b m u L core H) = m`;;

let rh_primes_scale_u = new_recursive_definition rh_scale_RECURSION
 `rh_primes_scale_u (rh_primes_scale_mk b m u L core H) = u`;;

let rh_primes_scale_l = new_recursive_definition rh_scale_RECURSION
 `rh_primes_scale_l (rh_primes_scale_mk b m u L core H) = L`;;

let rh_primes_scale_core = new_recursive_definition rh_scale_RECURSION
 `rh_primes_scale_core (rh_primes_scale_mk b m u L core H) = core`;;

let rh_primes_scale_h = new_recursive_definition rh_scale_RECURSION
 `rh_primes_scale_h (rh_primes_scale_mk b m u L core H) = H`;;

let rh_primes_scale = new_definition
 `rh_primes_scale (q:num) (P:num#real) (s:rh_scale) <=>
        rh_primes_scale_params P /\
        2 <= rh_primes_scale_b s /\
        rh_primes_scale_m s =
          rh_primes_scale_b s EXP rh_primes_scale_params_j P /\
        rh_primes_scale_m s = q EXP rh_primes_scale_u s /\
        rh_primes_band(rh_primes_scale_l s) /\
        rh_primes_band(rh_primes_scale_core s) /\
        rh_primes_band(rh_primes_scale_h s) /\
        rh_primes_regular_l (rh_primes_scale_b s) (rh_primes_scale_m s) q
                            (rh_primes_scale_l s) (rh_primes_scale_core s) /\
        rh_primes_regular_h (rh_primes_scale_b s) (rh_primes_scale_m s)
                            (rh_primes_scale_params_c P) (rh_primes_scale_h s)`;;

(* ------------------------------------------------------------------------- *)
(* Eventually and frequently along the scales (b tending to infinity).       *)
(* ------------------------------------------------------------------------- *)

let rh_primes_scale_large = new_definition
 `rh_primes_scale_large (q:num) (P:num#real) (Q:rh_scale->bool) <=>
        ?N. !s. rh_primes_scale q P s /\ N <= rh_primes_scale_b s ==> Q s`;;

let rh_primes_scale_frequently = new_definition
 `rh_primes_scale_frequently (q:num) (P:num#real) (Q:rh_scale->bool) <=>
        !N. ?s. rh_primes_scale q P s /\ N <= rh_primes_scale_b s /\ Q s`;;

let RH_PRIMES_SCALE_LARGE_MONO = prove
 (`!q P (Q:rh_scale->bool) R.
        rh_primes_scale_large q P Q /\
        (!s. rh_primes_scale q P s /\ Q s ==> R s)
        ==> rh_primes_scale_large q P R`,
  REWRITE_TAC[rh_primes_scale_large] THEN MESON_TAC[]);;

let RH_PRIMES_SCALE_LARGE_AND = prove
 (`!q P (Q:rh_scale->bool) R.
        rh_primes_scale_large q P Q /\ rh_primes_scale_large q P R
        ==> rh_primes_scale_large q P (\s. Q s /\ R s)`,
  ASM_SMT_TAC[rh_primes_scale_large]);;

let RH_PRIMES_SCALE_FREQUENTLY_LARGE_AND = prove
 (`!q P (Q:rh_scale->bool) R.
        rh_primes_scale_frequently q P Q /\ rh_primes_scale_large q P R
        ==> rh_primes_scale_frequently q P (\s. Q s /\ R s)`,
  ASM_SMT_TAC[rh_primes_scale_frequently; rh_primes_scale_large]);;

(* ------------------------------------------------------------------------- *)
(* The prime scale of a scale, and elementary bounds.                        *)
(* ------------------------------------------------------------------------- *)

let rh_primes_scale_x = new_definition
 `rh_primes_scale_x (s:rh_scale) =
        rh_primes_xval (rh_primes_scale_b s) (rh_primes_scale_m s)`;;

let RH_PRIMES_SCALE_X_EQ = prove
 (`!s. rh_primes_scale_x s =
       (&(rh_primes_scale_m s):real) pow 2 * (&(rh_primes_scale_b s):real) pow 100`,
  REWRITE_TAC[rh_primes_scale_x; rh_primes_xval]);;

let RH_PRIMES_SCALE_B_POS = prove
 (`!q P s. rh_primes_scale q P s ==> 0 < rh_primes_scale_b s`,
  SIMP_TAC[rh_primes_scale] THEN ARITH_TAC);;

let RH_PRIMES_SCALE_B_LE_M = prove
 (`!q P s. rh_primes_scale q P s
           ==> rh_primes_scale_b s <= rh_primes_scale_m s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_scale; rh_primes_scale_params] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
  REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC);;

let RH_PRIMES_SCALE_M_GE = prove
 (`!q P s. rh_primes_scale q P s ==> 2 <= rh_primes_scale_m s`,
  ASM_SMT_TAC[RH_PRIMES_SCALE_B_LE_M; rh_primes_scale]);;

let RH_PRIMES_SCALE_M_POS = prove
 (`!q P s. rh_primes_scale q P s ==> 0 < rh_primes_scale_m s`,
  MESON_TAC[RH_PRIMES_SCALE_M_GE; ARITH_RULE `2 <= m ==> 0 < m`]);;

let RH_PRIMES_SCALE_X_POS = prove
 (`!q P s. rh_primes_scale q P s ==> &0 < rh_primes_scale_x s`,
  ASM_SMT_TAC[RH_PRIMES_SCALE_X_EQ; REAL_LT_MUL; REAL_POW_LT; RH_PRIMES_SCALE_M_POS;
    RH_PRIMES_SCALE_B_POS]);;

(* ------------------------------------------------------------------------- *)
(* b (as a real) and m (as a natural and as a real) tend to infinity along   *)
(* the scales.                                                               *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SCALE_TENDSTO_M = prove
 (`!q P N. rh_primes_scale_large q P (\s. N <= rh_primes_scale_m s)`,
  REWRITE_TAC[rh_primes_scale_large] THEN
  MESON_TAC[RH_PRIMES_SCALE_B_LE_M; LE_TRANS]);;

let RH_PRIMES_SCALE_TENDSTO_B_REAL = prove
 (`!q P x:real. rh_primes_scale_large q P (\s. x <= &(rh_primes_scale_b s))`,
  ASM_SMT_TAC[rh_primes_scale_large; REAL_ARCH_SIMPLE]);;

let RH_PRIMES_SCALE_TENDSTO_M_REAL = prove
 (`!q P x:real. rh_primes_scale_large q P (\s. x <= &(rh_primes_scale_m s))`,
  ASM_SMT_TAC[RH_PRIMES_SCALE_LARGE_MONO; RH_PRIMES_SCALE_TENDSTO_B_REAL;
    RH_PRIMES_SCALE_B_LE_M]);;
