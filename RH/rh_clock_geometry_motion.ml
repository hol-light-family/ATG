(* ========================================================================= *)
(* Speed geometry, forward and backward invariants. In a transition from P   *)
(* to R = Q + P the letter momentum Q is in the bit sector or extremely      *)
(* small, so up to the one-step slack delta it can only increase the         *)
(* horizontal coordinate, decrease ell and increase lag t for 0 <= t <= 2.   *)
(* The forward invariant (from the anchor) and the backward invariant (from  *)
(* the endpoint) pin ell in [0.8, 2] and the angular time between L and H;   *)
(* the bins then compare time displacement with horizontal letter momentum.  *)
(*                                                                           *)
(* Encoding (RH/rh_clock_geometry_frame.ml, RH/rh_clock_geometry_grid.ml):   *)
(* clock parameters p:rh_clock_params with rh_clock_params p; a frame is a   *)
(* sector triple fr with rh_clock_geometry_frame p fr; rho, L, H, delta,     *)
(* ell, lag and the interiors of the bit, anchor and output sectors are      *)
(* rh_clock_geometry_rho p, _l p, _h p, _delta p,                            *)
(* rh_clock_geometry_frame_ell fr, _lag fr and                               *)
(* rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) (iy, iw); M, Z,  *)
(* k, a, b are rh_clock_params_big_m p, rh_clock_params_z p,                 *)
(* rh_clock_params_k p (num), rh_clock_params_a p, rh_clock_params_b p. A    *)
(* grid is the data N, cut with rh_clock_geometry_grid p fr N cut; its bins  *)
(* are rh_fan_bins N, the closed bin i is                                    *)
(* rh_fan_cover N (rh_clock_geometry_frame_normal fr) rh_axis cut i and the  *)
(* time of a bin is rh_clock_geometry_grid_time p cut. The horizontal        *)
(* coordinate of P is P$1.                                                   *)
(*  - L' = 1 - rho/2, the forward invariant, the backward invariant, the     *)
(*    anchors and the letter momenta are rh_clock_geometry_l_prime p and     *)
(*    rh_clock_geometry_frame_forward, _target, _anchor, _letter             *)
(*    (arguments p fr, the degree n, the point P).                           *)
(*  - The lemmas assume rh_clock_params p and the frame validity, the grid   *)
(*    lemmas the grid predicate and bins in rh_fan_bins N.                   *)
(*    RH_CLOCK_GEOMETRY_MOTION_TINY_ANCHOR is an internal lemma.             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_geometry_grid.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The invariants.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_clock_geometry_l_prime = new_definition
 `rh_clock_geometry_l_prime (p:rh_clock_params) =
    &1 - rh_clock_geometry_rho p / &2`;;

let rh_clock_geometry_frame_forward = new_definition
 `rh_clock_geometry_frame_forward (p:rh_clock_params)
      (fr:(real#real)#(real#real)#(real#real)) (n:num) (P:real^2) <=>
    --(rh_clock_geometry_rho p / &100) - &n * rh_clock_geometry_delta p <=
    rh_clock_geometry_frame_lag fr (rh_clock_geometry_l_prime p) P`;;

let rh_clock_geometry_frame_target = new_definition
 `rh_clock_geometry_frame_target (p:rh_clock_params)
      (fr:(real#real)#(real#real)#(real#real)) (n:num) (P:real^2) <=>
    &8 / &10 + &n * rh_clock_geometry_delta p <=
    rh_clock_geometry_frame_ell fr P /\
    P$1 <= &12 / &10 - &n * rh_clock_geometry_delta p /\
    rh_clock_geometry_frame_lag fr (rh_clock_geometry_h p) P <=
    --(&n * rh_clock_geometry_delta p)`;;

let rh_clock_geometry_frame_anchor = new_definition
 `rh_clock_geometry_frame_anchor (p:rh_clock_params)
      (fr:(real#real)#(real#real)#(real#real)) (P:real^2) <=>
    rh_clock_sector_interior (rh_clock_geometry_frame_iy fr) P \/
    rh_clock_params_big_m p pow 10 * norm P <= &1`;;

let rh_clock_geometry_frame_letter = new_definition
 `rh_clock_geometry_frame_letter (p:rh_clock_params)
      (fr:(real#real)#(real#real)#(real#real)) (P:real^2) <=>
    rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) P \/
    rh_clock_params_z p * norm P <= &1`;;

(* ------------------------------------------------------------------------- *)
(* Small momenta.                                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: parameter inequalities (the statements of                *)
(* RH_CLOCK_GEOMETRY_PEEL_BASIC, _POWS and _PARAMS of                        *)
(* RH/rh_clock_geometry_grid.ml).                                            *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_MOTION_PARAMS = prove
 (`!p. rh_clock_params p
       ==> &1000 <= rh_clock_params_big_m p /\
           rh_clock_params_big_m p pow 4 <=
           rh_clock_geometry_delta p * rh_clock_params_z p /\
           &100 * rh_clock_params_big_m p pow 4 <=
           rh_clock_geometry_rho p * rh_clock_params_big_m p pow 10 /\
           &10 * rh_clock_params_big_m p pow 3 <= rh_clock_params_z p /\
           &20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4 <=
           rh_clock_params_z p /\
           &20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4 *
           (&1 + rh_clock_params_big_m p) <= rh_clock_params_v p`,
  MATCH_ACCEPT_TAC RH_CLOCK_GEOMETRY_PEEL_PARAMS);;

let RH_CLOCK_GEOMETRY_FRAME_TINY = prove
 (`!p fr (P:real^2) e.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_params_big_m p pow 4 * norm P <= e
        ==> abs(P$1) <= e /\
            abs(rh_clock_geometry_frame_ell fr P) <= e /\
            !t. abs t <= &2 ==> abs(rh_clock_geometry_frame_lag fr t P) <= e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_MOTION_PARAMS) THEN
  SUBGOAL_THEN
   `norm(P:real^2) <= rh_clock_params_big_m p pow 4 * norm P /\
    rh_clock_params_big_m p pow 3 * norm P <=
    rh_clock_params_big_m p pow 4 * norm P` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; REAL_POW_LE_1];
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ARITH_TAC]];
    ALL_TAC] THEN
  ASM_SMT_TAC[COMPONENT_LE_NORM; RH_CLOCK_GEOMETRY_FRAME_ABS_ELL_LE;
    RH_CLOCK_GEOMETRY_FRAME_ABS_LAG_LE]);;

let RH_CLOCK_GEOMETRY_FRAME_TINY_LETTER = prove
 (`!p (P:real^2).
        rh_clock_params p /\ rh_clock_params_z p * norm P <= &1
        ==> rh_clock_params_big_m p pow 4 * norm P <= rh_clock_geometry_delta p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_MOTION_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  SUBGOAL_THEN
   `rh_clock_params_big_m p pow 4 * norm(P:real^2) <=
    (rh_clock_geometry_delta p * rh_clock_params_z p) * norm P /\
    rh_clock_geometry_delta p * (rh_clock_params_z p * norm P) <=
    rh_clock_geometry_delta p * &1` MP_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LE; REAL_LE_LMUL];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Anchors and endpoints.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_MOTION_TINY_ANCHOR = prove
 (`!p (P:real^2).
        rh_clock_params p /\ rh_clock_params_big_m p pow 10 * norm P <= &1
        ==> rh_clock_params_big_m p pow 4 * norm P <=
            rh_clock_geometry_rho p / &100`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_MOTION_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  SUBGOAL_THEN
   `(&100 * rh_clock_params_big_m p pow 4) * norm(P:real^2) <=
    (rh_clock_geometry_rho p * rh_clock_params_big_m p pow 10) * norm P /\
    rh_clock_geometry_rho p * (rh_clock_params_big_m p pow 10 * norm P) <=
    rh_clock_geometry_rho p * &1` MP_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LE; REAL_LE_LMUL];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC]);;

let RH_CLOCK_GEOMETRY_FRAME_ANCHOR_FORWARD = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_frame_anchor p fr P
        ==> rh_clock_geometry_frame_forward p fr 0 P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  REWRITE_TAC[rh_clock_geometry_frame_forward; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[rh_clock_geometry_frame_anchor]) THENL
   [SUBGOAL_THEN
     `rh_clock_geometry_l_prime p * (&1 + rh_clock_geometry_rho p pow 2) <= &1`
    ASSUME_TAC THENL
     [REWRITE_TAC[rh_clock_geometry_l_prime] THEN
      SUBGOAL_THEN `rh_clock_geometry_rho p * rh_clock_geometry_rho p <=
                    rh_clock_geometry_rho p * (&1 / &1000) /\
                    &0 <= rh_clock_geometry_rho p pow 3` MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE];
        REWRITE_TAC[REAL_POW_2; ARITH_RULE `3 = SUC 2`; real_pow] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `rh_clock_geometry_l_prime p * rh_clock_geometry_frame_ell fr P <=
      rh_clock_geometry_l_prime p *
      ((&1 + rh_clock_geometry_rho p pow 2) * (P:real^2)$1) /\
      (rh_clock_geometry_l_prime p * (&1 + rh_clock_geometry_rho p pow 2)) *
      P$1 <= &1 * P$1` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; rh_clock_sector_interior;
        RH_CLOCK_GEOMETRY_FRAME_ELL_ANCHOR; rh_clock_geometry_l_prime];
      REWRITE_TAC[rh_clock_geometry_frame_lag; REAL_MUL_ASSOC] THEN
      ASM_REAL_ARITH_TAC];
    ASM_SMT_TAC[RH_CLOCK_GEOMETRY_MOTION_TINY_ANCHOR; RH_CLOCK_GEOMETRY_FRAME_TINY;
      rh_clock_geometry_l_prime]]);;

let RH_CLOCK_GEOMETRY_FRAME_ANCHOR_INTERIOR = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_frame_anchor p fr P /\
        rh_clock_geometry_frame_target p fr 0 P
        ==> rh_clock_sector_interior (rh_clock_geometry_frame_iy fr) P`,
  ASM_SMT_TAC[rh_clock_geometry_frame_anchor; rh_clock_geometry_frame_target;
    RH_CLOCK_GEOMETRY_RATES; RH_CLOCK_GEOMETRY_MOTION_TINY_ANCHOR;
    RH_CLOCK_GEOMETRY_FRAME_TINY]);;

let RH_CLOCK_GEOMETRY_FRAME_ENDPOINT_TARGET = prove
 (`!p fr (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        P$1 IN real_interval[&9 / &10,&11 / &10] /\
        rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) P
        ==> rh_clock_geometry_frame_target p fr (2 * rh_clock_params_k p) P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `2 * rh_clock_params_k p`]
         RH_CLOCK_GEOMETRY_CUM_SLACK) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&85 / &100 <= rh_clock_geometry_frame_ell fr P` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&1 - &2 * rh_clock_geometry_rho p) * (P:real^2)$1` THEN
    ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_FRAME_ELL_OUTPUT] THEN
    TRANS_TAC REAL_LE_TRANS `(&99 / &100) * (&9 / &10)` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_OUTPUT_TIMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_INTERIOR_OUTPUT_IFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_clock_geometry_frame_target; rh_clock_geometry_frame_lag] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `(rh_clock_geometry_rho p / &2) * (&85 / &100) <=
      (&1 + &3 * rh_clock_geometry_rho p -
       rh_clock_geometry_frame_close_time fr) *
      rh_clock_geometry_frame_ell fr P`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* One transition.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_FRAME_LETTER_GEOMETRY = prove
 (`!p fr (Q:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_frame_letter p fr Q
        ==> --(rh_clock_geometry_delta p) <= Q$1 /\
            rh_clock_geometry_frame_ell fr Q <= rh_clock_geometry_delta p /\
            !t. t IN real_interval[&0,&2]
                ==> --(rh_clock_geometry_delta p) <=
                    rh_clock_geometry_frame_lag fr t Q /\
                    (Q$1 <= rh_clock_params_a p / &4
                     ==> rh_clock_geometry_frame_lag fr t Q <=
                         rh_clock_params_a p / &2) /\
                    (&4 * rh_clock_params_b p <= Q$1
                     ==> &4 * rh_clock_params_b p <=
                         rh_clock_geometry_frame_lag fr t Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[rh_clock_geometry_frame_letter])
  THENL
   [MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                   `Q:real^2`] RH_CLOCK_GEOMETRY_FRAME_ELL_BIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (Q:real^2)$1` ASSUME_TAC THENL
     [ASM_MESON_TAC[rh_clock_sector_interior]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 <= t * --(rh_clock_geometry_frame_ell fr Q) /\
      t * --(rh_clock_geometry_frame_ell fr Q) <=
      &2 * (rh_clock_geometry_rho p pow 2 * (Q:real^2)$1) /\
      (&2 * rh_clock_geometry_rho p pow 2) * Q$1 <= &1 * Q$1`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        SUBGOAL_THEN `rh_clock_geometry_rho p * rh_clock_geometry_rho p <=
                      rh_clock_geometry_rho p * (&1 / &1000)` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC]];
      REWRITE_TAC[rh_clock_geometry_frame_lag] THEN ASM_REAL_ARITH_TAC];
    ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_TINY_LETTER; RH_CLOCK_GEOMETRY_FRAME_TINY]]);;

let RH_CLOCK_GEOMETRY_FRAME_STEP = prove
 (`!p fr (P:real^2) (Q:real^2) n.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_frame_letter p fr Q
        ==> (rh_clock_geometry_frame_forward p fr n P
             ==> rh_clock_geometry_frame_forward p fr (n + 1) (Q + P)) /\
            (rh_clock_geometry_frame_target p fr (n + 1) (Q + P)
             ==> rh_clock_geometry_frame_target p fr n P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  REWRITE_TAC[rh_clock_geometry_frame_forward; rh_clock_geometry_frame_target;
              RH_CLOCK_GEOMETRY_FRAME_ELL_ADD; RH_CLOCK_GEOMETRY_FRAME_LAG_ADD;
              VECTOR_ADD_COMPONENT; GSYM REAL_OF_NUM_ADD] THEN
  ASM_SMT_TAC[rh_clock_geometry_l_prime; RH_CLOCK_GEOMETRY_FRAME_LETTER_GEOMETRY;
    IN_REAL_INTERVAL]);;

let RH_CLOCK_GEOMETRY_FRAME_PIN = prove
 (`!p fr (P:real^2) n.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        n <= 2 * rh_clock_params_k p /\
        rh_clock_geometry_frame_forward p fr n P /\
        rh_clock_geometry_frame_target p fr n P
        ==> (&8 / &10 <= rh_clock_geometry_frame_ell fr P /\
             rh_clock_geometry_frame_ell fr P <= &2) /\
            rh_clock_geometry_l p * rh_clock_geometry_frame_ell fr P <= P$1 /\
            P$1 <= rh_clock_geometry_h p * rh_clock_geometry_frame_ell fr P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_geometry_frame_forward; rh_clock_geometry_frame_target;
              rh_clock_geometry_frame_lag; rh_clock_geometry_l_prime] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `n:num`] RH_CLOCK_GEOMETRY_CUM_SLACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_clock_geometry_h; rh_clock_geometry_l;
                              rh_clock_geometry_delta]) THEN
  SUBGOAL_THEN
   `rh_clock_geometry_rho p * (&8 / &10) <=
    rh_clock_geometry_rho p * rh_clock_geometry_frame_ell fr P /\
    (&99 / &100) * rh_clock_geometry_frame_ell fr P <=
    (&1 - rh_clock_geometry_rho p) * rh_clock_geometry_frame_ell fr P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bins of a grid.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_GRID_ANCHOR_TIME = prove
 (`!p fr N cut (P:real^2) i.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr N cut /\ i IN rh_fan_bins N /\
        rh_clock_geometry_frame_anchor p fr P /\
        rh_clock_geometry_frame_target p fr 0 P /\
        P IN rh_fan_cover N (rh_clock_geometry_frame_normal fr) rh_axis cut i
        ==> rh_clock_geometry_grid_time p cut i <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `P:real^2`; `0`] RH_CLOCK_GEOMETRY_FRAME_PIN) THEN
  ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_FRAME_ANCHOR_FORWARD; LE_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < rh_clock_geometry_frame_ell fr P` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `N:num`; `cut:num->real`; `i:rh_fan_bin`; `P:real^2`]
         RH_CLOCK_GEOMETRY_GRID_LAG_OF_COVER) THEN
  ASM_REWRITE_TAC[rh_clock_geometry_frame_lag] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_ELL_ANCHOR) THEN
  ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_FRAME_ANCHOR_INTERIOR] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_clock_geometry_grid_time p cut i * rh_clock_geometry_frame_ell fr P <=
    &1 * rh_clock_geometry_frame_ell fr P` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_RMUL_EQ]]);;

let RH_CLOCK_GEOMETRY_GRID_TRACKED = prove
 (`!p fr N cut (P:real^2) n i.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr N cut /\ i IN rh_fan_bins N /\
        n <= 2 * rh_clock_params_k p /\
        rh_clock_geometry_frame_forward p fr n P /\
        rh_clock_geometry_frame_target p fr n P /\
        P IN rh_fan_cover N (rh_clock_geometry_frame_normal fr) rh_axis cut i
        ==> (&8 / &10 <= rh_clock_geometry_frame_ell fr P /\
             rh_clock_geometry_frame_ell fr P <= &2) /\
            &0 <= rh_clock_geometry_frame_lag fr
                    (rh_clock_geometry_grid_time p cut i) P /\
            rh_clock_geometry_frame_lag fr
              (rh_clock_geometry_grid_time p cut i) P <=
            rh_clock_params_a p / &10`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_PIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `N:num`; `cut:num->real`; `i:rh_fan_bin`; `P:real^2`]
         RH_CLOCK_GEOMETRY_GRID_LAG_OF_COVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  SUBGOAL_THEN
   `rh_clock_geometry_delta p * rh_clock_geometry_frame_ell fr P <=
    rh_clock_geometry_delta p * &2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let RH_CLOCK_GEOMETRY_GRID_SPEED = prove
 (`!p fr N cut (P:real^2) (Q:real^2) n i j.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr N cut /\
        i IN rh_fan_bins N /\ j IN rh_fan_bins N /\
        n < 2 * rh_clock_params_k p /\
        rh_clock_geometry_frame_letter p fr Q /\
        rh_clock_geometry_frame_forward p fr n P /\
        rh_clock_geometry_frame_target p fr (n + 1) (Q + P) /\
        P IN rh_fan_cover N (rh_clock_geometry_frame_normal fr) rh_axis cut j /\
        Q + P IN rh_fan_cover N (rh_clock_geometry_frame_normal fr) rh_axis cut i
        ==> (Q$1 <= rh_clock_params_a p / &4
             ==> rh_clock_geometry_grid_time p cut i -
                 rh_clock_geometry_grid_time p cut j < rh_clock_params_a p) /\
            (&4 * rh_clock_params_b p <= Q$1
             ==> rh_clock_params_b p <=
                 rh_clock_geometry_grid_time p cut i -
                 rh_clock_geometry_grid_time p cut j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `N:num`; `cut:num->real`; `Q + P:real^2`; `n + 1`; `i:rh_fan_bin`]
         RH_CLOCK_GEOMETRY_GRID_TRACKED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `n < m ==> n + 1 <= m`]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `N:num`; `cut:num->real`; `j:rh_fan_bin`]
         RH_CLOCK_GEOMETRY_GRID_TIME_BOUNDS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_LETTER_GEOMETRY) THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(MP_TAC o SPEC `rh_clock_geometry_grid_time p cut j` o
             CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`fr:(real#real)#(real#real)#(real#real)`;
                 `rh_clock_geometry_grid_time p cut j`;
                 `rh_clock_geometry_grid_time p cut i`; `Q + P:real^2`]
         RH_CLOCK_GEOMETRY_FRAME_LAG_SEP) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RH_CLOCK_GEOMETRY_FRAME_LAG_ADD] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < rh_clock_geometry_frame_ell fr (Q + P)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `(rh_clock_geometry_grid_time p cut i - rh_clock_geometry_grid_time p cut j) *
      rh_clock_geometry_frame_ell fr (Q + P) <
      rh_clock_params_a p * rh_clock_geometry_frame_ell fr (Q + P)` MP_TAC THENL
     [SUBGOAL_THEN
       `rh_clock_params_a p * (&8 / &10) <=
        rh_clock_params_a p * rh_clock_geometry_frame_ell fr (Q + P)`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[RH_CLOCK_GEOMETRY_GRID_TRACKED; LT_IMP_LE];
      ASM_SIMP_TAC[REAL_LT_RMUL_EQ]];
    SUBGOAL_THEN
     `rh_clock_params_b p * rh_clock_geometry_frame_ell fr (Q + P) <=
      (rh_clock_geometry_grid_time p cut i - rh_clock_geometry_grid_time p cut j) *
      rh_clock_geometry_frame_ell fr (Q + P)` MP_TAC THENL
     [SUBGOAL_THEN
       `rh_clock_params_b p * rh_clock_geometry_frame_ell fr (Q + P) <=
        rh_clock_params_b p * &2`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[RH_CLOCK_GEOMETRY_GRID_TRACKED; LT_IMP_LE];
      ASM_SIMP_TAC[REAL_LE_RMUL_EQ]]]);;
