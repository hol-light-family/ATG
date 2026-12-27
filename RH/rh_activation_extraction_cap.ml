(* ========================================================================= *)
(* Capping a mask with a third clause, a single affine pair a (the           *)
(* independent signal, or catalyst). The capped mask has one more row,       *)
(* with no side facets, and its profile is the minimum of the old profile    *)
(* and the affine function of a.                                             *)
(*                                                                           *)
(* Encoding: masks are those of RH/rh_pressure_mask_basic.ml (record         *)
(* rh_mask, validity rh_mask_valid). The rows of the capped mask are the     *)
(* idx format ixoption (rh_mask_y M): the new row is ixnone, with the empty  *)
(* set of side facets, and the old row y is ixsome y, read back as           *)
(* HD (ixlist oy) (the payload of ixsome). The capped mask is                *)
(* rh_mask_cap M a, defined for every M and a; that it is a mask is          *)
(* RH_MASK_CAP_VALID, under the hypothesis                                   *)
(* rh_pl_fun (rh_mask_profile M) (vec 0) < rh_pair_b a. The affine function  *)
(* of a pair a is rh_pair_pl a and the minimum of PL functions is            *)
(* rh_pl_inf. RH_MASK_SIDE_PROFILE_CAP_NONE holds with no hypothesis and     *)
(* RH_MASK_PROFILE_CAP needs only rh_mask_valid M.                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_mask_cap = new_definition
 `rh_mask_cap (M:rh_mask) (a:real^(2,1)finite_sum) =
    RhMask (ixoption (rh_mask_y M)) (rh_mask_i M)
           (\oy. if oy = ixnone then {} else rh_mask_j M (HD (ixlist oy)))
           (\oy. if oy = ixnone then a else rh_mask_row M (HD (ixlist oy)))
           (rh_mask_head M)
           (\oy j. rh_mask_side M (HD (ixlist oy)) j)`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas on option indices.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_MASK_CAP_HD_IXSOME = prove
 (`!y. HD (ixlist (ixsome y)) = y /\ ~(ixsome y = ixnone)`,
  ASM_SIMP_TAC[TR_BASIC_IXOPTION_INJ; ixsome; ixlist; HD]);;

let RH_MASK_CAP_FORALL_IXOPTION = prove
 (`!(X:idx->bool) P.
        (!k. k IN ixoption X ==> P k) <=>
        P ixnone /\ (!y. y IN X ==> P (ixsome y))`,
  MATCH_ACCEPT_TAC TR_BASIC_FORALL_IN_IXOPTION);;

let RH_MASK_CAP_IXOPTION_FINITE = prove
 (`(!X. ~(ixoption X = {})) /\ (!X. FINITE X ==> FINITE (ixoption X))`,
  REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN SIMP_TAC[RH_MASK_IXOPTION_LEMMA]);;

let RH_MASK_CAP_VALID = prove
 (`!(M:rh_mask) (a:real^(2,1)finite_sum).
        rh_mask_valid M /\
        rh_pl_fun (rh_mask_profile M) (vec 0) < rh_pair_b a
        ==> rh_mask_valid (rh_mask_cap M a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN rh_mask_i M
        ==> rh_pair_b (rh_mask_head M i) <=
            rh_pl_fun (rh_mask_profile M) (vec 0)` MP_TAC THENL
   [ASM_SMT_TAC[RH_MASK_HEAD_LE; RH_MASK_PROFILE_ZERO; rh_pl_le;
     RH_PAIR_PL_APPLY; RH_PAIR_APPLY_ZERO];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[rh_mask_valid; rh_mask_cap; rh_mask_y; rh_mask_i; rh_mask_j;
              rh_mask_row; rh_mask_head; rh_mask_side] THEN
  ASM_SMT_TAC[RH_MASK_CAP_HD_IXSOME;
    RH_MASK_IXOPTION_LEMMA; FINITE_EMPTY]);;

let RH_MASK_SIDE_PROFILE_CAP_NONE = prove
 (`!(M:rh_mask) (a:real^(2,1)finite_sum).
        rh_mask_side_profile (rh_mask_cap M a) ixnone = rh_pair_pl a`,
  ASM_SMT_TAC[RH_PL_EXT; rh_mask_side_profile; rh_mask_cap; rh_mask_j;
    RH_PL_SUP_PRIME_APPLY; RH_MASK_IXOPTION_LEMMA; FINITE_EMPTY; ixoption;
    IMAGE_CLAUSES; SUP_SING; rh_mask_side_facet; rh_mask_row]);;

let RH_MASK_CAP_HEAD_PROFILE = prove
 (`!(M:rh_mask) (a:real^(2,1)finite_sum).
        rh_mask_head_profile (rh_mask_cap M a) = rh_mask_head_profile M`,
  REWRITE_TAC[rh_mask_head_profile; rh_mask_cap; rh_mask_i; rh_mask_head]);;

let RH_MASK_CAP_SIDE_PROFILE_SOME = prove
 (`!(M:rh_mask) (a:real^(2,1)finite_sum) y.
        rh_mask_side_profile (rh_mask_cap M a) (ixsome y) =
        rh_mask_side_profile M y`,
  ASM_SIMP_TAC[rh_mask_side_profile; rh_mask_side_facet; rh_mask_cap; rh_mask_j;
    rh_mask_row; rh_mask_side; RH_MASK_CAP_HD_IXSOME]);;

let RH_MASK_CAP_EQ_LE_IFF = prove
 (`!x y:real. (!b. b <= x <=> b <= y) ==> x = y`,
  MESON_TAC[REAL_LE_REFL; REAL_LE_ANTISYM]);;

let RH_MASK_PROFILE_CAP = prove
 (`!(M:rh_mask) (a:real^(2,1)finite_sum).
        rh_mask_valid M
        ==> rh_mask_profile (rh_mask_cap M a) =
            rh_pl_inf (rh_mask_profile M) (rh_pair_pl a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
  SUBGOAL_THEN `FINITE (rh_mask_y (M:rh_mask))` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_mask_valid]; ALL_TAC] THEN
  REWRITE_TAC[RH_PL_INF_APPLY; rh_mask_profile] THEN
  SUBGOAL_THEN `rh_mask_y (rh_mask_cap M a) = ixoption (rh_mask_y M)`
  SUBST1_TAC THENL [REWRITE_TAC[rh_mask_cap; rh_mask_y]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PL_INF_PRIME_APPLY; RH_MASK_CAP_IXOPTION_FINITE] THEN
  MATCH_MP_TAC RH_MASK_CAP_EQ_LE_IFF THEN X_GEN_TAC `b:real` THEN
  ASM_SIMP_TAC[GSYM RH_FIN_INF_EQ_INF_PRIME; RH_LE_FIN_INF_IFF;
    RH_MASK_CAP_IXOPTION_FINITE; REAL_LE_MIN; RH_MASK_CAP_FORALL_IXOPTION;
    RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME; RH_MASK_CAP_HEAD_PROFILE;
    RH_MASK_SIDE_PROFILE_CAP_NONE; RH_MASK_CAP_SIDE_PROFILE_SOME] THEN
  CONV_TAC TAUT);;
