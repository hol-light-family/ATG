(* ========================================================================= *)
(* Support estimates for the pulse cells: the common and input walls, the    *)
(* large support of the controller cell, and the gap-wall bounds (at most    *)
(* one of the two gap packets has small support).                            *)
(*                                                                           *)
(*   RH_RESONANCE_PARAMS_KCOM_HORIZONTAL, _KCOM_LOWER, _KIN_DIAGONAL,        *)
(*   _S_LOWER, _S_HORIZONTAL, _KUP_LOWER, _KDOWN_LOWER, _KUP_SLOPE,          *)
(*   _KDOWN_SLOPE, _KIN_SLOPE, _GAP_UNIQUE                                   *)
(*                                                                           *)
(* Encoding: the parameters are p:num#real with rh_resonance_params q p (a   *)
(* hypothesis of each of these theorems); the cells are those of             *)
(* RH/rh_resonance_geometry_defs.ml; the support of a cell K at P is         *)
(* rh_pl_fun (rh_cell_support K) P (RH/rh_price_geometry_cell.ml); the       *)
(* coordinates of P are P$1 and P$2; its slope is rh_resonance_slope P.      *)
(* The lemmas RH_RESONANCE_GEOMETRY_SUPPORT_COORDS, _GAP_SCALE and           *)
(* _GAP_COST are internal.                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_geometry_defs.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_GEOMETRY_SUPPORT_COORDS = prove
 (`!(K:real^2->bool) x y (P:real^2) r.
        rh_cell K /\ vector[x; y] IN K /\ r <= P$1 * x + P$2 * y
        ==> r <= rh_pl_fun (rh_cell_support K) P`,
  ASM_SMT_TAC[RH_CELL_INNER_LE_SUPPORT; DOT_2; VECTOR_2]);;

let RH_RESONANCE_PARAMS_KCOM_HORIZONTAL = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p
        ==> --(rh_resonance_params_w p) * P$1 <=
            rh_pl_fun (rh_cell_support (rh_resonance_params_kcom p)) P`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_GEOMETRY_SUPPORT_COORDS THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_CELLS; rh_resonance_params_kcom;
    RH_CELL_MEM_HULL; rh_resonance_params_common]);;

let RH_RESONANCE_PARAMS_KCOM_LOWER = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_params_w p *
            (--(rh_resonance_params_t p) * P$1 - P$2) <=
            rh_pl_fun (rh_cell_support (rh_resonance_params_kcom p)) P`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_GEOMETRY_SUPPORT_COORDS THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_CELLS; rh_resonance_params_common;
    RH_CELL_MEM_HULL; rh_resonance_params_kcom; rh_resonance_params_lower_site]);;

let RH_RESONANCE_PARAMS_KIN_DIAGONAL = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_params_w p * (P$1 + P$2) <=
            rh_pl_fun (rh_cell_support (rh_resonance_params_kin p)) P`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_GEOMETRY_SUPPORT_COORDS THEN
  MAP_EVERY EXISTS_TAC [`rh_resonance_params_w p`; `rh_resonance_params_w p`] THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_CELLS; rh_resonance_params_kin; RH_CELL_MEM_HULL;
    rh_resonance_params_kinsites; rh_resonance_params_k0sites]);;

let RH_RESONANCE_PARAMS_S_LOWER = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_params_b p pow 6000 *
            (abs(P$1) + max (--(P$2)) (&0)) <=
            rh_pl_fun (rh_cell_support (rh_resonance_params_s p)) P`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_GEOMETRY_SUPPORT_COORDS THEN
  ASM_CASES_TAC `&0 <= (P:real^2)$1` THEN
  ASM_CASES_TAC `&0 <= --((P:real^2)$2)` THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`;
             REAL_ARITH `~(&0 <= x) ==> abs x = --x`;
             REAL_ARITH `&0 <= y ==> max y (&0) = y`;
             REAL_ARITH `~(&0 <= y) ==> max y (&0) = &0`] THENL
   [MAP_EVERY EXISTS_TAC [`rh_resonance_params_b p pow 6000`;
                        `--(rh_resonance_params_b p pow 6000)`];
  MAP_EVERY EXISTS_TAC [`rh_resonance_params_b p pow 6000`; `&0`];
  MAP_EVERY EXISTS_TAC [`--(rh_resonance_params_b p pow 6000)`;
                        `--(rh_resonance_params_b p pow 6000)`];
  MAP_EVERY EXISTS_TAC [`--(rh_resonance_params_b p pow 6000)`; `&0`]] THEN
  REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS] THEN
  (CONJ_TAC THENL
  [ASM_SIMP_TAC[rh_resonance_params_s; RH_CELL_MEM_HULL;
     rh_resonance_params_ssites; rh_resonance_params_extent; IN_UNION; IN_INSERT];
   REAL_ARITH_TAC]));;

let RH_RESONANCE_PARAMS_S_HORIZONTAL = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_params_b p pow 6000 * abs(P$1) <=
            rh_pl_fun (rh_cell_support (rh_resonance_params_s p)) P`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `rh_resonance_params_b p pow 6000 *
    (abs((P:real^2)$1) + max (--(P$2)) (&0))` THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE; RH_RESONANCE_PARAMS_B_POS;
    RH_RESONANCE_PARAMS_S_LOWER]);;

(* ------------------------------------------------------------------------- *)
(* Gap separation.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_GEOMETRY_SUPPORT_GAP_SCALE = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> rh_resonance_params_g p * rh_resonance_params_b p pow 210 =
            rh_resonance_params_b p pow 10`,
  REWRITE_TAC[rh_resonance_params_g] THEN CONV_TAC REAL_FIELD);;

let RH_RESONANCE_GEOMETRY_SUPPORT_GAP_COST = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ rh_resonance_params_eta p <= P$1
        ==> rh_resonance_params_b p pow 4 < rh_resonance_params_b p pow 10 * P$1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_B_POS) THEN
  REWRITE_TAC[rh_resonance_params_eta] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LTE_TRANS `rh_resonance_params_b p pow 10 *
    inv(rh_resonance_params_b p pow 2)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `rh_resonance_params_b p pow 10 * inv(rh_resonance_params_b p pow 2) =
      rh_resonance_params_b p pow 8`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < rh_resonance_params_b p` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_POW_MONO_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]]);;

let RH_RESONANCE_PARAMS_KUP_LOWER = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ &0 < P$1 /\
        rh_resonance_slope P <= &2 * rh_resonance_params_g p
        ==> rh_resonance_params_b p pow 10 * P$1 <=
            rh_pl_fun (rh_cell_support (rh_resonance_params_kup p)) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_B_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_SUPPORT_GAP_SCALE) THEN
  MATCH_MP_TAC RH_RESONANCE_GEOMETRY_SUPPORT_COORDS THEN
  MAP_EVERY EXISTS_TAC [`&3 * rh_resonance_params_b p pow 10`;
                      `--(rh_resonance_params_b p pow 210)`] THEN
  REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_resonance_params_kup; rh_resonance_params_up_tip;
     RH_CELL_LE_SUP; rh_cell_seg; RH_CELL_MEM_HULL];
  ALL_TAC] THEN
  UNDISCH_TAC `rh_resonance_slope P <= &2 * rh_resonance_params_g p` THEN
  ASM_SIMP_TAC[rh_resonance_slope; REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`rh_resonance_params_b p pow 210`; `(P:real^2)$2`;
              `(&2 * rh_resonance_params_g p) * (P:real^2)$1`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(AP_THM (AP_TERM `( * ):real->real->real`
  (ASSUME `rh_resonance_params_g p * rh_resonance_params_b p pow 210 =
           rh_resonance_params_b p pow 10`)) `(P:real^2)$1`) THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_PARAMS_KDOWN_LOWER = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ &0 < P$1 /\
        --(&2 * rh_resonance_params_g p) <= rh_resonance_slope P
        ==> rh_resonance_params_b p pow 10 * P$1 <=
            rh_pl_fun (rh_cell_support (rh_resonance_params_kdown p)) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_B_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_SUPPORT_GAP_SCALE) THEN
  MATCH_MP_TAC RH_RESONANCE_GEOMETRY_SUPPORT_COORDS THEN
  MAP_EVERY EXISTS_TAC [`&3 * rh_resonance_params_b p pow 10`;
                      `rh_resonance_params_b p pow 210`] THEN
  REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_resonance_params_kdown; rh_resonance_params_down_tip;
     RH_CELL_LE_SUP; rh_cell_seg; RH_CELL_MEM_HULL];
  ALL_TAC] THEN
  UNDISCH_TAC `--(&2 * rh_resonance_params_g p) <= rh_resonance_slope P` THEN
  ASM_SIMP_TAC[rh_resonance_slope; REAL_LE_RDIV_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`rh_resonance_params_b p pow 210`;
              `--(&2 * rh_resonance_params_g p) * (P:real^2)$1`; `(P:real^2)$2`]
             REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(AP_THM (AP_TERM `( * ):real->real->real`
  (ASSUME `rh_resonance_params_g p * rh_resonance_params_b p pow 210 =
           rh_resonance_params_b p pow 10`)) `(P:real^2)$1`) THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_PARAMS_KUP_SLOPE = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ rh_resonance_params_eta p <= P$1 /\
        rh_pl_fun (rh_cell_support (rh_resonance_params_kup p)) P <=
        rh_resonance_params_b p pow 4
        ==> &2 * rh_resonance_params_g p < rh_resonance_slope P`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_ETA_POS; RH_RESONANCE_GEOMETRY_SUPPORT_GAP_COST;
    RH_RESONANCE_PARAMS_KUP_LOWER]);;

let RH_RESONANCE_PARAMS_KDOWN_SLOPE = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ rh_resonance_params_eta p <= P$1 /\
        rh_pl_fun (rh_cell_support (rh_resonance_params_kdown p)) P <=
        rh_resonance_params_b p pow 4
        ==> rh_resonance_slope P < --(&2 * rh_resonance_params_g p)`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_ETA_POS; RH_RESONANCE_GEOMETRY_SUPPORT_GAP_COST;
    RH_RESONANCE_PARAMS_KDOWN_LOWER]);;

let RH_RESONANCE_PARAMS_KIN_SLOPE = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ rh_resonance_params_eta p <= P$1 /\
        rh_pl_fun (rh_cell_support (rh_resonance_params_kin p)) P <=
        rh_resonance_params_b p pow 4
        ==> rh_resonance_slope P < --(&2 * rh_resonance_params_g p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_ETA_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_B_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_G_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_W_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `--(&2 * rh_resonance_params_g p) <= rh_resonance_slope P` THEN
  ASM_SIMP_TAC[rh_resonance_slope; REAL_LE_RDIV_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&4 * rh_resonance_params_g p <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN
   `rh_resonance_params_g p * rh_resonance_params_b p pow 200 = &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_resonance_params_g] THEN
    UNDISCH_TAC `&0 < rh_resonance_params_b p` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 <= rh_resonance_params_b p pow 200` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `rh_resonance_params_b p pow 1` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL];
  ALL_TAC] THEN
  SUBGOAL_THEN `(P:real^2)$1 / &2 <= P$1 + P$2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&4 * rh_resonance_params_g p`; `&1`; `(P:real^2)$1`]
         REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_params_w p * rh_resonance_params_eta p =
  rh_resonance_params_b p pow 4998`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_resonance_params_w; rh_resonance_params_eta] THEN
  UNDISCH_TAC `&0 < rh_resonance_params_b p` THEN CONV_TAC REAL_FIELD;
  ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * rh_resonance_params_b p pow 4 < rh_resonance_params_b p pow 4998`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
   `rh_resonance_params_b p pow 4998 =
    rh_resonance_params_b p pow 4994 * rh_resonance_params_b p pow 4`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_RMUL THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `rh_resonance_params_b p pow 1` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]];
  ALL_TAC] THEN
  MP_TAC(SPECL [`rh_resonance_params_w p`; `rh_resonance_params_eta p`;
              `(P:real^2)$1`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_PARAMS_KIN_DIAGONAL]);;

let RH_RESONANCE_PARAMS_GAP_UNIQUE = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ rh_resonance_params_eta p <= P$1
        ==> rh_resonance_params_b p pow 4 <
            rh_pl_fun (rh_cell_support (rh_resonance_params_kup p)) P \/
            rh_resonance_params_b p pow 4 <
            rh_pl_fun (rh_cell_support (rh_resonance_params_kdown p)) P`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_G_POS;
    RH_RESONANCE_PARAMS_KUP_SLOPE; RH_RESONANCE_PARAMS_KDOWN_SLOPE]);;
