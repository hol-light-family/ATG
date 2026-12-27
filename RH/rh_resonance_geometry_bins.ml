(* ========================================================================= *)
(* Slope bins for filtered powering (section A filtered power of one signal  *)
(* of the ERH paper, the definition of retention). The pulse fan divides     *)
(* the slopes in [-U, U] into regular bins of width about wf; a regular bin  *)
(* carries its closed slope interval, every bin its open sector, and the     *)
(* gate retention rule keeps the packets whose bins admit slopes with a      *)
(* horizontal fraction within chi of 1/n (rh_resonance_params_bin_retain).   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The parameters are those of RH/rh_resonance_params.ml (p:num#real,     *)
(*    scales rh_resonance_params_u, _wf, _g, _chi); fans and bins those of   *)
(*    RH/rh_reflection_fan_basic.ml.                                         *)
(*  - The number of regular bins is rh_resonance_params_count p, the least   *)
(*    natural number n with 2 U / wf <= n, characterized by                  *)
(*    RH_RESONANCE_PARAMS_COUNT_EQ (count <= n iff 2 U / wf <= n).           *)
(*  - The pulse fan is the data rh_resonance_params_fan_x (vector[&1;&0]),   *)
(*    rh_resonance_params_fan_y (vector[&0;&1]) and                          *)
(*    rh_resonance_params_fan_cut p, with its validity                       *)
(*    RH_RESONANCE_PARAMS_FAN (no hypothesis on p is needed: U >= 0).        *)
(*  - The bins of p are the set                                              *)
(*    rh_resonance_params_bin p = rh_fan_bins (count p) of rh_fan_bin.       *)
(*  - rh_resonance_params_bin_reg, _bin_lo, _bin_hi, _bin_i, _bin_sector,    *)
(*    _bin_accept_x, _bin_accept_y, _bin_retain are functions of bins (any   *)
(*    element of rh_fan_bin); _bin_lo and _bin_hi are 0 off the regular      *)
(*    bins; _bin_i is a real_interval; the coordinates of a point P are      *)
(*    P$1, P$2.                                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_params.ml";;
needs "RH/rh_reflection_fan_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_slope = new_definition
 `rh_resonance_slope (P:real^2) = P$2 / P$1`;;

(* ------------------------------------------------------------------------- *)
(* The number of regular bins, the mesh, the pulse fan.                      *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_params_count = new_definition
 `rh_resonance_params_count (p:num#real) =
    minimal n. &2 * rh_resonance_params_u p / rh_resonance_params_wf p <= &n`;;

let RH_RESONANCE_PARAMS_COUNT_EQ = prove
 (`!(p:num#real) n.
        rh_resonance_params_count p <= n <=>
        &2 * rh_resonance_params_u p / rh_resonance_params_wf p <= &n`,
  ASM_SMT_TAC[rh_resonance_params_count; MINIMAL; REAL_ARCH_SIMPLE]);;

let rh_resonance_params_mesh = new_definition
 `rh_resonance_params_mesh (p:num#real) =
    &2 * rh_resonance_params_u p / &(rh_resonance_params_count p)`;;

let rh_resonance_params_fan_x = new_definition
 `rh_resonance_params_fan_x = vector[&1; &0]:real^2`;;

let rh_resonance_params_fan_y = new_definition
 `rh_resonance_params_fan_y = vector[&0; &1]:real^2`;;

let rh_resonance_params_fan_cut = new_definition
 `rh_resonance_params_fan_cut (p:num#real) (i:num) =
    --(rh_resonance_params_u p) + rh_resonance_params_mesh p * &i`;;

let RH_RESONANCE_PARAMS_FAN = prove
 (`!p:num#real.
        rh_fan (rh_resonance_params_count p) rh_resonance_params_fan_x
               rh_resonance_params_fan_y (rh_resonance_params_fan_cut p)`,
  GEN_TAC THEN
  REWRITE_TAC[rh_fan; rh_resonance_params_fan_x; rh_resonance_params_fan_y;
    rh_resonance_params_fan_cut; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
    VEC_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_LADD] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE;
    rh_resonance_params_mesh; rh_resonance_params_u] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS; ARITH_RULE `130 = 2 * 65`;
    GSYM REAL_POW_POW] THEN
  MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_POW_2]);;

let rh_resonance_params_bin = new_definition
 `rh_resonance_params_bin (p:num#real) =
    rh_fan_bins (rh_resonance_params_count p)`;;

let RH_RESONANCE_CIRCUIT_MAP_FINITE_BIN = prove
 (`!p:num#real. FINITE (rh_resonance_params_bin p)`,
  REWRITE_TAC[rh_resonance_params_bin; RH_FAN_BIN_CARD]);;

(* ------------------------------------------------------------------------- *)
(* Regular bins, endpoints, slope intervals, sectors.                        *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_params_bin_reg = new_definition
 `rh_resonance_params_bin_reg (i:rh_fan_bin) <=> ?j. i = rh_fan_bin_mid j`;;

let rh_resonance_params_bin_lo = define
 `(rh_resonance_params_bin_lo (p:num#real) rh_fan_bin_back = &0) /\
  (rh_resonance_params_bin_lo p rh_fan_bin_low = &0) /\
  (rh_resonance_params_bin_lo p (rh_fan_bin_mid j) =
     rh_resonance_params_fan_cut p j) /\
  (rh_resonance_params_bin_lo p rh_fan_bin_high = &0)`;;

let rh_resonance_params_bin_hi = define
 `(rh_resonance_params_bin_hi (p:num#real) rh_fan_bin_back = &0) /\
  (rh_resonance_params_bin_hi p rh_fan_bin_low = &0) /\
  (rh_resonance_params_bin_hi p (rh_fan_bin_mid j) =
     rh_resonance_params_fan_cut p (j + 1)) /\
  (rh_resonance_params_bin_hi p rh_fan_bin_high = &0)`;;

let rh_resonance_params_bin_i = new_definition
 `rh_resonance_params_bin_i (p:num#real) (i:rh_fan_bin) =
    real_interval[rh_resonance_params_bin_lo p i,
                  rh_resonance_params_bin_hi p i]`;;

let rh_resonance_params_bin_sector = new_definition
 `rh_resonance_params_bin_sector (p:num#real) (i:rh_fan_bin) =
    rh_fan_inside (rh_resonance_params_count p) rh_resonance_params_fan_x
                  rh_resonance_params_fan_y (rh_resonance_params_fan_cut p) i`;;

(* ------------------------------------------------------------------------- *)
(* Acceptance and retention.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_params_bin_accept_x = new_definition
 `rh_resonance_params_bin_accept_x (p:num#real) (i:rh_fan_bin) <=>
    rh_resonance_params_bin_reg i /\
    rh_resonance_params_bin_hi p i <= --(rh_resonance_params_g p)`;;

let rh_resonance_params_bin_accept_y = new_definition
 `rh_resonance_params_bin_accept_y (p:num#real) (i:rh_fan_bin) <=>
    rh_resonance_params_bin_reg i /\
    rh_resonance_params_g p <= rh_resonance_params_bin_lo p i`;;

let rh_resonance_params_bin_retain = new_definition
 `rh_resonance_params_bin_retain (p:num#real) (x:rh_fan_bin) (y:rh_fan_bin)
                                 (w:rh_fan_bin) (n:num) <=>
    rh_resonance_params_bin_accept_x p x /\
    rh_resonance_params_bin_accept_y p y /\
    rh_resonance_params_bin_reg w /\
    ?a b c. a IN rh_resonance_params_bin_i p x /\
            b IN rh_resonance_params_bin_i p y /\
            c IN rh_resonance_params_bin_i p w /\
            abs((b - c) / (b - a) - &1 / &n) <= rh_resonance_params_chi p`;;
