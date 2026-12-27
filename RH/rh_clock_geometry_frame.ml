(* ========================================================================= *)
(* Angular clock coordinates for a high-seed summand. ell P measures the     *)
(* vertical displacement from the slope of the bit sector in units of the    *)
(* gap between the bit and anchor sectors; lag t P = P$1 - t ell P           *)
(* compares the angular time P$1 / ell P with t. Times are restricted to     *)
(* [L,H] = [1 - 1/q, 1 + 3/q].                                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Clock parameters: RH/rh_clock_params.ml (p:rh_clock_params with the    *)
(*    validity rh_clock_params p; q, M, k, a, b are                          *)
(*    &(rh_clock_params_q p), rh_clock_params_big_m p,                       *)
(*    &(rh_clock_params_k p), rh_clock_params_a p, rh_clock_params_b p).     *)
(*  - rho = 1/q, L, H and delta = a/100 are rh_clock_geometry_rho p,         *)
(*    _l p, _h p, _delta p.                                                  *)
(*  - Sectors: RH/rh_resonance_seed_sector.ml (a sector is a pair            *)
(*    sec:real#real with lo = FST sec and hi = SND sec; its interior is      *)
(*    rh_clock_sector_interior; the conditions on three sectors are          *)
(*    rh_clock_triple).                                                      *)
(*  - A frame (three sectors) is a triple                                    *)
(*    fr:(real#real)#(real#real)#(real#real) with the accessors              *)
(*    rh_clock_geometry_frame_ix, _iy, _iw (the bit, anchor and output       *)
(*    sectors) and the validity predicate rh_clock_geometry_frame p fr       *)
(*    (rh_clock_triple for q, M of p, including the sector validity).        *)
(*  - The gap, the normal, the normal of the lag, ell, lag, the ratio, the   *)
(*    open time and the close time are rh_clock_geometry_frame_gap fr,       *)
(*    _normal fr, _normal_lag fr t, _ell fr P, _lag fr t P, _ratio fr t,     *)
(*    _open_time fr, _close_time fr (they depend only on the sectors). The   *)
(*    plane is real^2: the second unit vector is basis 2, the axis is        *)
(*    rh_axis (RH/rh_price_geometry_axis.ml), the inner product is dot,      *)
(*    the coordinates of P are P$1 and P$2.                                  *)
(*  - That the ratio is strictly monotone is stated as                       *)
(*    ratio a < ratio b <=> a < b (RH_CLOCK_GEOMETRY_FRAME_RATIO_LT).        *)
(*  - The theorems assume rh_clock_params p and the frame validity where     *)
(*    they are needed.                                                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 49 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_seed_sector.ml";;
needs "RH/rh_clock_params.ml";;
needs "RH/rh_price_geometry_axis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The clock interval and the slack.                                         *)
(* ------------------------------------------------------------------------- *)

let rh_clock_geometry_rho = new_definition
 `rh_clock_geometry_rho (p:rh_clock_params) = &1 / &(rh_clock_params_q p)`;;

let rh_clock_geometry_l = new_definition
 `rh_clock_geometry_l (p:rh_clock_params) = &1 - rh_clock_geometry_rho p`;;

let rh_clock_geometry_h = new_definition
 `rh_clock_geometry_h (p:rh_clock_params) =
    &1 + &3 * rh_clock_geometry_rho p`;;

let rh_clock_geometry_delta = new_definition
 `rh_clock_geometry_delta (p:rh_clock_params) = rh_clock_params_a p / &100`;;

let RH_CLOCK_GEOMETRY_POS = prove
 (`!p. rh_clock_params p
       ==> 1 <= rh_clock_params_k p /\
           &1 <= &(rh_clock_params_k p) /\
           &1000000 <= &(rh_clock_params_q p)`,
  ASM_SMT_TAC[RH_CLOCK_PARAMS_LOWER; rh_clock_params_k; MULT_EQ_0; EXP_EQ_0]);;

let RH_CLOCK_GEOMETRY_RATES = prove
 (`!p. rh_clock_params p
       ==> &0 < rh_clock_geometry_rho p /\
           rh_clock_geometry_rho p <= &1 / &1000 /\
           &0 < rh_clock_params_a p /\
           rh_clock_params_a p <= rh_clock_geometry_rho p /\
           rh_clock_params_a p <= rh_clock_params_b p /\
           rh_clock_geometry_l p = &1 - rh_clock_geometry_rho p /\
           rh_clock_geometry_h p = &1 + &3 * rh_clock_geometry_rho p /\
           rh_clock_geometry_delta p = rh_clock_params_a p / &100`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_POS) THEN
  REWRITE_TAC[rh_clock_geometry_rho; rh_clock_geometry_l; rh_clock_geometry_h;
              rh_clock_geometry_delta; rh_clock_params_a; rh_clock_params_b] THEN
  ABBREV_TAC `q = &(rh_clock_params_q p)` THEN
  ABBREV_TAC `k = &(rh_clock_params_k p)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL];
    REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `q * &1 <= q * (&10 * k)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_LID; REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV]]);;

let RH_CLOCK_GEOMETRY_TWO_K_MUL_A = prove
 (`!p. rh_clock_params p
       ==> (&2 * &(rh_clock_params_k p)) * rh_clock_params_a p =
           rh_clock_geometry_rho p / &5`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_POS) THEN
  REWRITE_TAC[rh_clock_params_a; rh_clock_geometry_rho] THEN
  ABBREV_TAC `q = &(rh_clock_params_q p)` THEN
  ABBREV_TAC `k = &(rh_clock_params_k p)` THEN
  MAP_EVERY UNDISCH_TAC [`&1 <= k`; `&1000000 <= q`] THEN
  CONV_TAC REAL_FIELD);;

let RH_CLOCK_GEOMETRY_CUM_SLACK = prove
 (`!p i. rh_clock_params p /\ i <= 2 * rh_clock_params_k p
         ==> &0 <= &i * rh_clock_geometry_delta p /\
             &i * rh_clock_geometry_delta p <= rh_clock_geometry_rho p / &100`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_TWO_K_MUL_A) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&i <= &2 * &(rh_clock_params_k p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&i * rh_clock_params_a p <=
    (&2 * &(rh_clock_params_k p)) * rh_clock_params_a p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let RH_CLOCK_GEOMETRY_M_LARGE = prove
 (`!p. rh_clock_params p ==> &1000 <= rh_clock_params_big_m p`,
  ASM_SMT_TAC[RH_CLOCK_PARAMS_LOWER]);;

(* ------------------------------------------------------------------------- *)
(* Frames.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_clock_geometry_frame_ix = new_definition
 `rh_clock_geometry_frame_ix (fr:(real#real)#(real#real)#(real#real)) =
    FST fr`;;

let rh_clock_geometry_frame_iy = new_definition
 `rh_clock_geometry_frame_iy (fr:(real#real)#(real#real)#(real#real)) =
    FST(SND fr)`;;

let rh_clock_geometry_frame_iw = new_definition
 `rh_clock_geometry_frame_iw (fr:(real#real)#(real#real)#(real#real)) =
    SND(SND fr)`;;

let rh_clock_geometry_frame = new_definition
 `rh_clock_geometry_frame (p:rh_clock_params)
                          (fr:(real#real)#(real#real)#(real#real)) <=>
    rh_clock_triple (&(rh_clock_params_q p)) (rh_clock_params_big_m p)
      (rh_clock_geometry_frame_ix fr) (rh_clock_geometry_frame_iy fr)
      (rh_clock_geometry_frame_iw fr)`;;

let rh_clock_geometry_frame_gap = new_definition
 `rh_clock_geometry_frame_gap (fr:(real#real)#(real#real)#(real#real)) =
    FST(rh_clock_geometry_frame_iy fr) - SND(rh_clock_geometry_frame_ix fr)`;;

let RH_CLOCK_GEOMETRY_FRAME_GAP_POS = prove
 (`!p fr. rh_clock_params p /\ rh_clock_geometry_frame p fr
          ==> &0 < rh_clock_geometry_frame_gap fr`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_M_LARGE; rh_clock_geometry_frame;
    rh_clock_triple; rh_clock_geometry_frame_gap; REAL_LT_DIV]);;

let RH_CLOCK_GEOMETRY_FRAME_BASIC = prove
 (`!p fr.
        rh_clock_params p /\ rh_clock_geometry_frame p fr
        ==> FST(rh_clock_geometry_frame_ix fr) <
            SND(rh_clock_geometry_frame_ix fr) /\
            FST(rh_clock_geometry_frame_iy fr) <
            SND(rh_clock_geometry_frame_iy fr) /\
            FST(rh_clock_geometry_frame_iw fr) <
            SND(rh_clock_geometry_frame_iw fr) /\
            --(rh_clock_params_big_m p) <= FST(rh_clock_geometry_frame_ix fr) /\
            SND(rh_clock_geometry_frame_ix fr) <= rh_clock_params_big_m p /\
            --(rh_clock_params_big_m p) <= FST(rh_clock_geometry_frame_iy fr) /\
            SND(rh_clock_geometry_frame_iy fr) <= rh_clock_params_big_m p /\
            --(rh_clock_params_big_m p) <= FST(rh_clock_geometry_frame_iw fr) /\
            SND(rh_clock_geometry_frame_iw fr) <= rh_clock_params_big_m p /\
            &1 / rh_clock_params_big_m p <= rh_clock_geometry_frame_gap fr /\
            &0 < rh_clock_geometry_frame_gap fr /\
            SND(rh_clock_geometry_frame_ix fr) -
            FST(rh_clock_geometry_frame_ix fr) <=
            rh_clock_geometry_rho p pow 2 * rh_clock_geometry_frame_gap fr /\
            SND(rh_clock_geometry_frame_iy fr) -
            FST(rh_clock_geometry_frame_iy fr) <=
            rh_clock_geometry_rho p pow 2 * rh_clock_geometry_frame_gap fr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_M_LARGE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_POS) THEN
  UNDISCH_TAC `rh_clock_geometry_frame p fr` THEN
  REWRITE_TAC[rh_clock_geometry_frame; rh_clock_triple; rh_clock_sector;
              rh_clock_sector_m_bound; rh_clock_geometry_frame_gap;
              rh_clock_geometry_rho] THEN
  ABBREV_TAC `q = &(rh_clock_params_q p)` THEN
  SUBGOAL_THEN `!g. g / q pow 2 = (&1 / q) pow 2 * g`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN UNDISCH_TAC `&1000000 <= q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_DIV]);;

let rh_clock_geometry_frame_normal = new_definition
 `rh_clock_geometry_frame_normal (fr:(real#real)#(real#real)#(real#real)) =
    inv(rh_clock_geometry_frame_gap fr) %
    (basis 2 - SND(rh_clock_geometry_frame_ix fr) % rh_axis):real^2`;;

let rh_clock_geometry_frame_normal_lag = new_definition
 `rh_clock_geometry_frame_normal_lag
      (fr:(real#real)#(real#real)#(real#real)) (t:real) =
    rh_axis - t % rh_clock_geometry_frame_normal fr`;;

let rh_clock_geometry_frame_ell = new_definition
 `rh_clock_geometry_frame_ell (fr:(real#real)#(real#real)#(real#real))
                              (P:real^2) =
    rh_clock_geometry_frame_normal fr dot P`;;

let rh_clock_geometry_frame_lag = new_definition
 `rh_clock_geometry_frame_lag (fr:(real#real)#(real#real)#(real#real))
                              (t:real) (P:real^2) =
    P$1 - t * rh_clock_geometry_frame_ell fr P`;;

let RH_CLOCK_GEOMETRY_FRAME_NORMAL_1 = prove
 (`!fr. (rh_clock_geometry_frame_normal fr)$2 =
        inv(rh_clock_geometry_frame_gap fr)`,
  GEN_TAC THEN
  SIMP_TAC[rh_clock_geometry_frame_normal; VECTOR_MUL_COMPONENT;
           VECTOR_SUB_COMPONENT; BASIS_COMPONENT; DIMINDEX_2; ARITH;
           RH_AXIS_ONE] THEN
  REAL_ARITH_TAC);;

let RH_CLOCK_GEOMETRY_FRAME_NORMAL_NE = prove
 (`!p fr. rh_clock_params p /\ rh_clock_geometry_frame p fr
          ==> ~(rh_clock_geometry_frame_normal fr = vec 0)`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_GAP_POS; RH_CLOCK_GEOMETRY_FRAME_NORMAL_1;
    VEC_COMPONENT; REAL_LT_INV]);;

let RH_CLOCK_GEOMETRY_FRAME_NORMAL_LAG_NE = prove
 (`!p fr t. rh_clock_params p /\ rh_clock_geometry_frame p fr
            ==> ~(rh_clock_geometry_frame_normal_lag fr t = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_geometry_frame_normal_lag; CART_EQ; DIMINDEX_2;
              FORALL_2; VEC_COMPONENT; VECTOR_SUB_COMPONENT;
              VECTOR_MUL_COMPONENT; RH_CLOCK_GEOMETRY_FRAME_NORMAL_1;
              RH_AXIS_ZERO; RH_AXIS_ONE] THEN
  ASM_SMT_TAC[REAL_ENTIRE; REAL_LT_INV;
    RH_CLOCK_GEOMETRY_FRAME_GAP_POS]);;

let RH_CLOCK_GEOMETRY_FRAME_ELL_EQ = prove
 (`!fr (P:real^2).
        rh_clock_geometry_frame_ell fr P =
        (P$2 - SND(rh_clock_geometry_frame_ix fr) * P$1) /
        rh_clock_geometry_frame_gap fr`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[rh_clock_geometry_frame_ell; rh_clock_geometry_frame_normal; DOT_2;
    BASIS_COMPONENT; DIMINDEX_2; ARITH; VECTOR_MUL_COMPONENT;
    VECTOR_SUB_COMPONENT; RH_AXIS_ZERO; RH_AXIS_ONE; real_div] THEN
  REAL_ARITH_TAC);;

let RH_CLOCK_GEOMETRY_FRAME_LAG_INNER = prove
 (`!fr t (P:real^2).
        rh_clock_geometry_frame_normal_lag fr t dot P =
        rh_clock_geometry_frame_lag fr t P`,
  REWRITE_TAC[rh_clock_geometry_frame_normal_lag; rh_clock_geometry_frame_lag;
              rh_clock_geometry_frame_ell; DOT_LSUB; DOT_LMUL; RH_AXIS_INNER]);;

let RH_CLOCK_GEOMETRY_FRAME_ELL_ADD = prove
 (`!fr (P:real^2) Q.
        rh_clock_geometry_frame_ell fr (P + Q) =
        rh_clock_geometry_frame_ell fr P + rh_clock_geometry_frame_ell fr Q`,
  REWRITE_TAC[rh_clock_geometry_frame_ell; DOT_RADD]);;

let RH_CLOCK_GEOMETRY_FRAME_LAG_ADD = prove
 (`!fr t (P:real^2) Q.
        rh_clock_geometry_frame_lag fr t (P + Q) =
        rh_clock_geometry_frame_lag fr t P +
        rh_clock_geometry_frame_lag fr t Q`,
  ASM_SMT_TAC[rh_clock_geometry_frame_lag; RH_CLOCK_GEOMETRY_FRAME_ELL_ADD;
    VECTOR_ADD_COMPONENT]);;

let RH_CLOCK_GEOMETRY_FRAME_LAG_SEP = prove
 (`!fr t t' (P:real^2).
        rh_clock_geometry_frame_lag fr t P =
        rh_clock_geometry_frame_lag fr t' P +
        (t' - t) * rh_clock_geometry_frame_ell fr P`,
  REWRITE_TAC[rh_clock_geometry_frame_lag] THEN REAL_ARITH_TAC);;

let RH_CLOCK_GEOMETRY_FRAME_ABS_ELL_LE = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr
        ==> abs(rh_clock_geometry_frame_ell fr P) <=
            rh_clock_params_big_m p pow 3 * norm P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_M_LARGE) THEN
  ASSUME_TAC(ISPECL [`P:real^2`; `1:num`] COMPONENT_LE_NORM) THEN
  ASSUME_TAC(ISPECL [`P:real^2`; `2:num`] COMPONENT_LE_NORM) THEN
  ASSUME_TAC(ISPEC `P:real^2` NORM_POS_LE) THEN
  REWRITE_TAC[RH_CLOCK_GEOMETRY_FRAME_ELL_EQ] THEN
  ABBREV_TAC `M = rh_clock_params_big_m p` THEN
  ABBREV_TAC `g = rh_clock_geometry_frame_gap fr` THEN
  ABBREV_TAC `h = SND(rh_clock_geometry_frame_ix fr)` THEN
  SUBGOAL_THEN `inv g <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_INV_INV; REAL_LE_INV2; REAL_LT_DIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[real_div; REAL_ABS_MUL; REAL_ABS_INV] THEN
  SUBGOAL_THEN `abs((P:real^2)$2 - h * P$1) <= (&1 + M) * norm P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(h * (P:real^2)$1) <= M * norm P` MP_TAC THENL
     [ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_MUL2];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `((&1 + M) * norm(P:real^2)) * M` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `((&1 + M) * M) * norm(P:real^2) <= M pow 3 * norm P`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1000 * M <= M * M` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + M) * M <= (M * M) * M` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let RH_CLOCK_GEOMETRY_FRAME_ABS_LAG_LE = prove
 (`!p fr t (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\ abs t <= &2
        ==> abs(rh_clock_geometry_frame_lag fr t P) <=
            rh_clock_params_big_m p pow 4 * norm P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_M_LARGE) THEN
  ASSUME_TAC(ISPECL [`P:real^2`; `1:num`] COMPONENT_LE_NORM) THEN
  ASSUME_TAC(ISPEC `P:real^2` NORM_POS_LE) THEN
  REWRITE_TAC[rh_clock_geometry_frame_lag] THEN
  ABBREV_TAC `M = rh_clock_params_big_m p` THEN
  ABBREV_TAC `e = rh_clock_geometry_frame_ell fr P` THEN
  ABBREV_TAC `n = norm(P:real^2)` THEN
  SUBGOAL_THEN `abs(t * e) <= &2 * (M pow 3 * n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_MUL2; RH_CLOCK_GEOMETRY_FRAME_ABS_ELL_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + &2 * M pow 3) * n <= M pow 4 * n` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1000 * M pow 3 <= M * M pow 3 /\ &1 <= M pow 3`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE_1];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Slope geometry.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_clock_geometry_frame_ratio = new_definition
 `rh_clock_geometry_frame_ratio (fr:(real#real)#(real#real)#(real#real))
                                (t:real) =
    (t - SND(rh_clock_geometry_frame_ix fr)) /
    rh_clock_geometry_frame_gap fr`;;

let RH_CLOCK_GEOMETRY_FRAME_FW = prove
 (`!p fr.
        rh_clock_params p /\ rh_clock_geometry_frame p fr
        ==> !t. FST(rh_clock_geometry_frame_iw fr) <= t /\
                t <= SND(rh_clock_geometry_frame_iw fr)
                ==> &1 - &2 * rh_clock_geometry_rho p <=
                    rh_clock_geometry_frame_ratio fr t /\
                    rh_clock_geometry_frame_ratio fr t <=
                    &1 - rh_clock_geometry_rho p / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_POS) THEN
  UNDISCH_TAC `rh_clock_geometry_frame p fr` THEN
  REWRITE_TAC[rh_clock_geometry_frame; rh_clock_triple;
              rh_clock_geometry_frame_ratio; rh_clock_geometry_frame_gap;
              rh_clock_geometry_rho] THEN
  ABBREV_TAC `q = &(rh_clock_params_q p)` THEN
  SUBGOAL_THEN `&2 / q = &2 * (&1 / q) /\ &1 / (&2 * q) = (&1 / q) / &2`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&1000000 <= q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let RH_CLOCK_GEOMETRY_FRAME_RATIO_LT = prove
 (`!p fr.
        rh_clock_params p /\ rh_clock_geometry_frame p fr
        ==> !a b. rh_clock_geometry_frame_ratio fr a <
                  rh_clock_geometry_frame_ratio fr b <=> a < b`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_GAP_POS; rh_clock_geometry_frame_ratio;
    REAL_LT_DIV2_EQ]);;

let RH_CLOCK_GEOMETRY_FRAME_RATIO_LE = prove
 (`!p fr.
        rh_clock_params p /\ rh_clock_geometry_frame p fr
        ==> !t c. (c <= rh_clock_geometry_frame_ratio fr t <=>
                   c * rh_clock_geometry_frame_gap fr <=
                   t - SND(rh_clock_geometry_frame_ix fr)) /\
                  (rh_clock_geometry_frame_ratio fr t <= c <=>
                   t - SND(rh_clock_geometry_frame_ix fr) <=
                   c * rh_clock_geometry_frame_gap fr)`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_GAP_POS; rh_clock_geometry_frame_ratio;
    REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ]);;

let RH_CLOCK_GEOMETRY_FRAME_ELL_OF_RATIO = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\ &0 < P$1
        ==> rh_clock_geometry_frame_ell fr P =
            rh_clock_geometry_frame_ratio fr (P$2 / P$1) * P$1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < rh_clock_geometry_frame_gap fr` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_CLOCK_GEOMETRY_FRAME_GAP_POS]; ALL_TAC] THEN
  REWRITE_TAC[RH_CLOCK_GEOMETRY_FRAME_ELL_EQ; rh_clock_geometry_frame_ratio] THEN
  UNDISCH_TAC `&0 < rh_clock_geometry_frame_gap fr` THEN
  UNDISCH_TAC `&0 < (P:real^2)$1` THEN
  CONV_TAC REAL_FIELD);;

let RH_CLOCK_GEOMETRY_FRAME_ELL_BIT = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) P
        ==> --(rh_clock_geometry_rho p pow 2) * P$1 <=
            rh_clock_geometry_frame_ell fr P /\
            rh_clock_geometry_frame_ell fr P <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) P` THEN
  REWRITE_TAC[rh_clock_sector_interior] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_FRAME_ELL_OF_RATIO] THEN
  SUBGOAL_THEN
   `--(rh_clock_geometry_rho p pow 2) <=
    rh_clock_geometry_frame_ratio fr ((P:real^2)$2 / P$1) /\
    rh_clock_geometry_frame_ratio fr (P$2 / P$1) <= &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_FRAME_RATIO_LE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC(REAL_ARITH `&0 <= --x * y ==> x * y <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

let RH_CLOCK_GEOMETRY_FRAME_ELL_ANCHOR = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_sector_interior (rh_clock_geometry_frame_iy fr) P
        ==> P$1 <= rh_clock_geometry_frame_ell fr P /\
            rh_clock_geometry_frame_ell fr P <=
            (&1 + rh_clock_geometry_rho p pow 2) * P$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_clock_sector_interior (rh_clock_geometry_frame_iy fr) P` THEN
  REWRITE_TAC[rh_clock_sector_interior] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_FRAME_ELL_OF_RATIO] THEN
  SUBGOAL_THEN
   `&1 <= rh_clock_geometry_frame_ratio fr ((P:real^2)$2 / P$1) /\
    rh_clock_geometry_frame_ratio fr (P$2 / P$1) <=
    &1 + rh_clock_geometry_rho p pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_geometry_frame_gap; RH_CLOCK_GEOMETRY_FRAME_RATIO_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let RH_CLOCK_GEOMETRY_FRAME_RATIO_OUTPUT = prove
 (`!p fr t.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        t IN real_interval[FST(rh_clock_geometry_frame_iw fr),
                           SND(rh_clock_geometry_frame_iw fr)]
        ==> rh_clock_geometry_frame_ratio fr t IN
            real_interval[&1 - &2 * rh_clock_geometry_rho p,
                          &1 - rh_clock_geometry_rho p / &2]`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_FW; IN_REAL_INTERVAL]);;

let RH_CLOCK_GEOMETRY_FRAME_ELL_OUTPUT = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) P
        ==> (&1 - &2 * rh_clock_geometry_rho p) * P$1 <=
            rh_clock_geometry_frame_ell fr P`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) P` THEN
  REWRITE_TAC[rh_clock_sector_interior] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_FRAME_ELL_OF_RATIO] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MP_TAC(SPECL [`p:rh_clock_params`;
                `fr:(real#real)#(real#real)#(real#real)`;
                `(P:real^2)$2 / P$1`]
    RH_CLOCK_GEOMETRY_FRAME_RATIO_OUTPUT) THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_LT_IMP_LE]);;

let rh_clock_geometry_frame_open_time = new_definition
 `rh_clock_geometry_frame_open_time
      (fr:(real#real)#(real#real)#(real#real)) =
    inv(rh_clock_geometry_frame_ratio fr
          (SND(rh_clock_geometry_frame_iw fr)))`;;

let rh_clock_geometry_frame_close_time = new_definition
 `rh_clock_geometry_frame_close_time
      (fr:(real#real)#(real#real)#(real#real)) =
    inv(rh_clock_geometry_frame_ratio fr
          (FST(rh_clock_geometry_frame_iw fr)))`;;

let RH_CLOCK_GEOMETRY_FRAME_LE_INV = prove
 (`!x y. &0 < y /\ x * y <= &1 ==> x <= inv y`,
  ASM_SMT_TAC[REAL_LE_RDIV_EQ]);;

let RH_CLOCK_GEOMETRY_FRAME_INV_LE = prove
 (`!x y. &0 < y /\ &1 <= x * y ==> inv y <= x`,
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

let RH_CLOCK_GEOMETRY_FRAME_INV_MUL_LT = prove
 (`!r R x. &0 < r /\ &0 < x
           ==> (inv r * (R * x) < x <=> R < r) /\
               (x < inv r * (R * x) <=> r < R)`,
  ASM_SMT_TAC[REAL_LT_RMUL_EQ; real_div; REAL_LT_LDIV_EQ;
    REAL_LT_RDIV_EQ]);;

let RH_CLOCK_GEOMETRY_FRAME_ENDS = prove
 (`!p fr.
        rh_clock_params p /\ rh_clock_geometry_frame p fr
        ==> &1 - &2 * rh_clock_geometry_rho p <=
            rh_clock_geometry_frame_ratio fr
              (FST(rh_clock_geometry_frame_iw fr)) /\
            rh_clock_geometry_frame_ratio fr
              (SND(rh_clock_geometry_frame_iw fr)) <=
            &1 - rh_clock_geometry_rho p / &2 /\
            rh_clock_geometry_frame_ratio fr
              (FST(rh_clock_geometry_frame_iw fr)) <
            rh_clock_geometry_frame_ratio fr
              (SND(rh_clock_geometry_frame_iw fr)) /\
            &0 < rh_clock_geometry_frame_ratio fr
                   (FST(rh_clock_geometry_frame_iw fr)) /\
            &0 < rh_clock_geometry_frame_ratio fr
                   (SND(rh_clock_geometry_frame_iw fr))`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_RATES; RH_CLOCK_GEOMETRY_FRAME_BASIC;
    RH_CLOCK_GEOMETRY_FRAME_FW; RH_CLOCK_GEOMETRY_FRAME_RATIO_LT]);;

let RH_CLOCK_GEOMETRY_FRAME_OUTPUT_TIMES = prove
 (`!p fr.
        rh_clock_params p /\ rh_clock_geometry_frame p fr
        ==> &1 + rh_clock_geometry_rho p / &2 <=
            rh_clock_geometry_frame_open_time fr /\
            rh_clock_geometry_frame_open_time fr <
            rh_clock_geometry_frame_close_time fr /\
            rh_clock_geometry_frame_close_time fr <=
            &1 + &5 / &2 * rh_clock_geometry_rho p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_ENDS) THEN
  ASM_REWRITE_TAC[rh_clock_geometry_frame_open_time;
                  rh_clock_geometry_frame_close_time] THEN
  ABBREV_TAC `rlo = rh_clock_geometry_frame_ratio fr
                      (FST(rh_clock_geometry_frame_iw fr))` THEN
  ABBREV_TAC `rhi = rh_clock_geometry_frame_ratio fr
                      (SND(rh_clock_geometry_frame_iw fr))` THEN
  ABBREV_TAC `r = rh_clock_geometry_rho p` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= r * r /\ r * r <= r * (&1 / &1000)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_SQUARE; REAL_LE_LMUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_GEOMETRY_FRAME_LE_INV THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(&1 + r / &2) * rhi <= (&1 + r / &2) * (&1 - r / &2)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RH_CLOCK_GEOMETRY_FRAME_INV_LE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(&1 + &5 / &2 * r) * (&1 - &2 * r) <= (&1 + &5 / &2 * r) * rlo`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

let RH_CLOCK_GEOMETRY_FRAME_INTERIOR_OUTPUT_IFF = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\ &0 < P$1
        ==> (rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) P <=>
             rh_clock_geometry_frame_open_time fr *
             rh_clock_geometry_frame_ell fr P < P$1 /\
             P$1 < rh_clock_geometry_frame_close_time fr *
                   rh_clock_geometry_frame_ell fr P)`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_ENDS; RH_CLOCK_GEOMETRY_FRAME_ELL_OF_RATIO;
    rh_clock_sector_interior; rh_clock_geometry_frame_open_time;
    rh_clock_geometry_frame_close_time; RH_CLOCK_GEOMETRY_FRAME_INV_MUL_LT;
    RH_CLOCK_GEOMETRY_FRAME_RATIO_LT]);;

let RH_CLOCK_GEOMETRY_FRAME_NORM_BIT = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) P
        ==> norm P <= (&1 + rh_clock_params_big_m p) * P$1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) P` THEN
  REWRITE_TAC[rh_clock_sector_interior] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((P:real^2)$2) <= rh_clock_params_big_m p * P$1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(P:real^2)$2 = (P$2 / P$1) * P$1` SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_DIV_RMUL];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs((P:real^2)$1) = P$1` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[NORM_LE_L1; DIMINDEX_2; SUM_2]);;
