(* ========================================================================= *)
(* The pulse input and controller sites are admissible for the mirror        *)
(* estimate (RH_RESONANCE_PARAMS_MIRROR_DATA): they are mirror data with     *)
(* the cutoff rh_resonance_params_t p, the holding sets                      *)
(* rh_resonance_params_k0sites p inside rh_resonance_params_kinsites p and   *)
(* the controls rh_resonance_params_ssites p.                                *)
(*                                                                           *)
(* Encoding: the parameters are p:num#real with rh_resonance_params q p (a   *)
(* hypothesis); the site sets are those of                                   *)
(* RH/rh_resonance_geometry_defs.ml; mirror data are                         *)
(* rh_reflection_mirror_mirror_data of RH/rh_reflection_mirror_data.ml.      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_geometry_defs.ml";;
needs "RH/rh_reflection_mirror_data.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_PARAMS_MIRROR_DATA = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> rh_reflection_mirror_mirror_data (rh_resonance_params_t p)
              (rh_resonance_params_k0sites p) (rh_resonance_params_kinsites p)
              (rh_resonance_params_ssites p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  SUBGOAL_THEN `&1 <= rh_resonance_params_b p` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= rh_resonance_params_t p /\ &0 <= rh_resonance_params_w p /\
  rh_resonance_params_t p <= rh_resonance_params_extent p /\
  rh_resonance_params_w p <= rh_resonance_params_extent p /\
  &0 <= rh_resonance_params_b p pow 210`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_resonance_params_t; rh_resonance_params_w;
      rh_resonance_params_extent; REAL_POW_LE_1; REAL_POW_MONO;
      REAL_ARITH `&1 <= x ==> &0 <= x`; ARITH_RULE `120 <= 6000`;
      ARITH_RULE `5000 <= 6000`];
  ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_reflection_mirror_mirror_data;
    RH_RESONANCE_PARAMS_SITES_FINITE; RH_RESONANCE_PARAMS_ZERO_MEM_SSITES] THEN
  CONJ_TAC THENL [REWRITE_TAC[rh_resonance_params_k0sites; IN_INSERT]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[rh_resonance_params_kinsites] THEN SET_TAC[];
                ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_params_k0sites; FORALL_IN_INSERT; NOT_IN_EMPTY;
              VEC_COMPONENT; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_params_k0sites; FORALL_IN_INSERT; NOT_IN_EMPTY;
              DOT_2; VEC_COMPONENT; VECTOR_2] THEN
  MP_TAC(SPECL [`(P:real^2)$1`; `rh_resonance_params_w p`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`--((P:real^2)$1 + P$2)`; `rh_resonance_params_w p`]
         REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:real^2` THEN STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_params_kinsites; FORALL_IN_INSERT] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `vec 0:real^2` THEN
    REWRITE_TAC[rh_resonance_params_k0sites; IN_INSERT;
                rh_resonance_params_lower_site; DOT_2; VEC_COMPONENT;
                VECTOR_2] THEN
    MP_TAC(SPECL [`rh_resonance_params_w p`;
                  `rh_resonance_params_t p * (P:real^2)$1 + P$2`]
           REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[]];
  ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_params_ssites; rh_resonance_params_common;
              FORALL_IN_UNION; FORALL_IN_INSERT; NOT_IN_EMPTY;
              rh_resonance_params_lower_site; rh_resonance_params_up_tip;
              rh_axis; VEC_COMPONENT; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
  ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`--(rh_resonance_params_extent p)`;
                      `rh_resonance_params_extent p`] THEN
  REWRITE_TAC[rh_resonance_params_ssites; IN_UNION; IN_INSERT] THEN
  ASM_SMT_TAC[rh_resonance_params_k0sites; VEC_COMPONENT; VECTOR_2]);;
