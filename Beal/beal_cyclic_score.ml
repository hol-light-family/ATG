(* ========================================================================= *)
(* Beal's conjecture, the bridge: the score is homogeneous of degree one     *)
(* (BEAL_CYCLIC_SHAPE_SCORE_SCALE, _SCORE_SCALE_ONE), and the scaled form of *)
(* the active local estimate (BEAL_CYCLIC_SHAPE_LOCAL_SCALED).               *)
(*                                                                           *)
(* BEAL_CYCLIC_SHAPE_SCORE_SCALE holds for all real arguments c, d of the    *)
(* score (the square root of HOL Light is odd); t >= 0.                      *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_local.ml.                                        *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_local.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_CYCLIC_SHAPE_SCORE_SCALE = prove
 (`!q sg c d t.
        &0 <= t
        ==> beal_cyclic_shape_score q sg (t * c) (t * d) =
            t * beal_cyclic_shape_score q sg c d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cyclic_shape_score] THEN
  SUBGOAL_THEN
   `(t * d) * (&2 * t * c - t * d) = t pow 2 * (d * (&2 * c - d))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[SQRT_MUL; POW_2_SQRT; real_div]);;

let BEAL_CYCLIC_SHAPE_SCORE_SCALE_ONE = prove
 (`!q sg d t.
        &0 <= t
        ==> beal_cyclic_shape_score q sg t (t * d) =
            t * beal_cyclic_shape_score q sg (&1) d`,
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_SCORE_SCALE]);;

let BEAL_CYCLIC_SHAPE_LOCAL_SCALED = prove
 (`!s p f q x gain short m t d j.
        beal_jbound p f (x - beal_cyclic_shape_eps short) m (m - &1) /\
        beal_cyclic_shape_vd s p < m - beal_cyclic_shape_wild s p /\
        &0 <= t /\ &0 <= d /\ d <= &1 /\
        t <= beal_cyclic_shape_depth s p short m /\
        t * d <= beal_cyclic_shape_depth s p short m - &1 /\
        j <= beal_cyclic_shape_score q
               (beal_cyclic_shape_weight_log s short) (&1) d /\
        gain <= &2 * beal_cyclic_shape_vf s p short + t * j
        ==> beal_cyclic_shape_local s p f q x gain`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CYCLIC_SHAPE_LOCAL_ACTIVE THEN
  MAP_EVERY EXISTS_TAC [`short:bool`; `m:real`; `t:real`; `t * d:real`] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; BEAL_CYCLIC_SHAPE_SCORE_SCALE_ONE] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;
