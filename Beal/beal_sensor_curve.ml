(* ========================================================================= *)
(* The noise envelope of one sensor on one piece of its sector: the power    *)
(* leg sends up to the frequency profile full; there is noise at N + 1       *)
(* levels with slopes (the lines), and the sensor picks out their lower      *)
(* envelope (the lid).                                                       *)
(*                                                                           *)
(*   :beal_sens_curve = real#real#(num->real)#(num->real)                    *)
(*                                 the tuple (H,Q,level,slope)               *)
(*   beal_sens_curve_h c, _q c, _level c, _slope c   its components          *)
(*   beal_sens_curve_full c r      the full sensor profile                   *)
(*   beal_sens_curve_line c j r    one noise line                            *)
(*   beal_sens_curve_lid N c r     the lower envelope of the lines           *)
(*   beal_sens_curve_cap N c r     the capped profile                        *)
(*   beal_sens_curve_resid N c r   the residual profile (part above the cap) *)
(*   beal_sens_curve_valid N c     the validity of a curve                   *)
(*   BEAL_SENS_CURVE_VALID_Q, _VALID_LEVEL, _VALID_SLOPE   its conjuncts     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A curve has no invariant: it is the tuple (H,Q,level,slope). An index   *)
(*   is a number j:num with j < N + 1 (the convention of                     *)
(*   Beal/beal_sensor_slots.ml), so level and slope are functions num->real  *)
(*   that are only applied: they are not normalized and nothing looks at     *)
(*   them outside {j | j < N + 1}. A curve is built as a literal tuple with  *)
(*   lambda terms for level and slope.                                       *)
(* - The number N is the first argument of every constant whose definition   *)
(*   needs it (beal_sens_curve_lid, _cap, _resid, _valid), as for            *)
(*   beal_sens_prob; beal_sens_curve_full and beal_sens_curve_line do not    *)
(*   take it.                                                                *)
(* - The lower envelope is inf of the finite nonempty set                    *)
(*   {beal_sens_curve_line c j r | j | j < N + 1}.                           *)
(* - Division by r = 0 gives 0.                                              *)
(* Theorems: BEAL_SENS_CURVE_TUPLE (the components of a literal tuple) and   *)
(* the three conjuncts of the validity.                                      *)
(* Inputs: Beal/beal_sensor_slots.ml (the needs line; nothing of it is used  *)
(* here).                                                                    *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_slots.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Curves: noise parameters per piece.                                       *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_sens_curve",`:real#real#(num->real)#(num->real)`);;

let beal_sens_curve_h = new_definition
 `beal_sens_curve_h (c:beal_sens_curve) = FST c`;;

let beal_sens_curve_q = new_definition
 `beal_sens_curve_q (c:beal_sens_curve) = FST(SND c)`;;

let beal_sens_curve_level = new_definition
 `beal_sens_curve_level (c:beal_sens_curve) = FST(SND(SND c))`;;

let beal_sens_curve_slope = new_definition
 `beal_sens_curve_slope (c:beal_sens_curve) = SND(SND(SND c))`;;

(* The components of a literal tuple *)
let BEAL_SENS_CURVE_TUPLE = prove
 (`!(hh:real) (qq:real) (lv:num->real) (sl:num->real).
        beal_sens_curve_h (hh,qq,lv,sl) = hh /\
        beal_sens_curve_q (hh,qq,lv,sl) = qq /\
        beal_sens_curve_level (hh,qq,lv,sl) = lv /\
        beal_sens_curve_slope (hh,qq,lv,sl) = sl`,
  REWRITE_TAC[beal_sens_curve_h; beal_sens_curve_q; beal_sens_curve_level;
              beal_sens_curve_slope]);;

(* ------------------------------------------------------------------------- *)
(* The profiles of a curve.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The full sensor profile *)
let beal_sens_curve_full = new_definition
 `beal_sens_curve_full (c:beal_sens_curve) (r:real) =
    max (&0) (beal_sens_curve_h c - beal_sens_curve_q c / r)`;;

(* One noise line *)
let beal_sens_curve_line = new_definition
 `beal_sens_curve_line (c:beal_sens_curve) (j:num) (r:real) =
    beal_sens_curve_level c j + beal_sens_curve_slope c j / r`;;

(* The lid: the lower envelope of the lines j < N + 1 *)
let beal_sens_curve_lid = new_definition
 `beal_sens_curve_lid (N:num) (c:beal_sens_curve) (r:real) =
    inf {beal_sens_curve_line c j r | j | j < N + 1}`;;

(* The capped profile *)
let beal_sens_curve_cap = new_definition
 `beal_sens_curve_cap (N:num) (c:beal_sens_curve) (r:real) =
    min (beal_sens_curve_full c r) (beal_sens_curve_lid N c r)`;;

(* The residual profile (part above the cap) *)
let beal_sens_curve_resid = new_definition
 `beal_sens_curve_resid (N:num) (c:beal_sens_curve) (r:real) =
    beal_sens_curve_full c r - beal_sens_curve_cap N c r`;;

let beal_sens_curve_valid = new_definition
 `beal_sens_curve_valid (N:num) (c:beal_sens_curve) <=>
    &0 < beal_sens_curve_q c /\
    (!j:num. j < N + 1 ==> &0 <= beal_sens_curve_level c j) /\
    (!j:num. j < N + 1 ==> &0 <= beal_sens_curve_slope c j)`;;

let BEAL_SENS_CURVE_VALID_Q = prove
 (`!(N:num) c. beal_sens_curve_valid N c ==> &0 < beal_sens_curve_q c`,
  SIMP_TAC[beal_sens_curve_valid]);;

let BEAL_SENS_CURVE_VALID_LEVEL = prove
 (`!(N:num) c (j:num).
        beal_sens_curve_valid N c /\ j < N + 1
        ==> &0 <= beal_sens_curve_level c j`,
  SIMP_TAC[beal_sens_curve_valid]);;

let BEAL_SENS_CURVE_VALID_SLOPE = prove
 (`!(N:num) c (j:num).
        beal_sens_curve_valid N c /\ j < N + 1
        ==> &0 <= beal_sens_curve_slope c j`,
  SIMP_TAC[beal_sens_curve_valid]);;

type_invention_error := false;;
