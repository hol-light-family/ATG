(* ========================================================================= *)
(* Translating and scaling masks. Pointwise formulas for the head, side and  *)
(* clause profiles, the mask profile, the dummy profile, the rows and the    *)
(* tap locations of a shifted mask rh_mask_shift M c (all pairs raised by    *)
(* c) and a scaled mask rh_mask_scale M r (all pairs multiplied by r > 0).   *)
(*                                                                           *)
(* Encoding: masks are those of RH/rh_pressure_mask_basic.ml (record         *)
(* rh_mask with validity predicate rh_mask_valid; rh_mask_shift M c and      *)
(* rh_mask_scale M r; the pair with site 0 and intercept c is                *)
(* rh_pair_mk (vec 0) c and the multiple of a pair p by r is r % p). The     *)
(* value of a profile f at x is rh_pl_fun f x, of a pair p at x is           *)
(* rh_pair_eval p x. The clause indices are the idx format                   *)
(* ixoption (rh_mask_y M). The sum over the rows is the sum over the finite  *)
(* set rh_mask_y M.                                                          *)
(* The profile formulas assume rh_mask_valid M and, for side profiles and    *)
(* clauses, an index in the right set. The scale lemmas assume &0 < r        *)
(* (rh_mask_scale itself is total); the identities for rows, side facets     *)
(* and tap locations hold without hypotheses.                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Head profiles.                                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: monotone maps commute with finite sup and inf.           *)
(* ------------------------------------------------------------------------- *)

let RH_MASK_AFFINE_SUP_IMAGE = prove
 (`!(g:real->real) (s:I->bool) (f:I->real).
        FINITE s /\ ~(s = {}) /\ (!x y. x <= y ==> g x <= g y)
        ==> sup (IMAGE (\i. g (f i)) s) = g (sup (IMAGE f s))`,
  ASM_SMT_TAC[RH_MONOTONE_FIN_SUP; RH_FIN_SUP_EQ_SUP_PRIME]);;

let RH_MASK_AFFINE_INF_IMAGE = prove
 (`!(g:real->real) (s:I->bool) (f:I->real).
        FINITE s /\ ~(s = {}) /\ (!x y. x <= y ==> g x <= g y)
        ==> inf (IMAGE (\i. g (f i)) s) = g (inf (IMAGE f s))`,
  ASM_SMT_TAC[RH_MONOTONE_FIN_INF; RH_FIN_INF_EQ_INF_PRIME]);;

let RH_MASK_AFFINE_SUP_ADD = prove
 (`!(s:I->bool) (f:I->real) c.
        FINITE s /\ ~(s = {})
        ==> sup (IMAGE (\i. f i + c) s) = sup (IMAGE f s) + c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\z:real. z + c`; `s:I->bool`; `f:I->real`]
         RH_MASK_AFFINE_SUP_IMAGE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC);;

let RH_MASK_AFFINE_INF_ADD = prove
 (`!(s:I->bool) (f:I->real) c.
        FINITE s /\ ~(s = {})
        ==> inf (IMAGE (\i. f i + c) s) = inf (IMAGE f s) + c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\z:real. z + c`; `s:I->bool`; `f:I->real`]
         RH_MASK_AFFINE_INF_IMAGE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC);;

let RH_MASK_AFFINE_SUP_MUL = prove
 (`!(s:I->bool) (f:I->real) r.
        FINITE s /\ ~(s = {}) /\ &0 <= r
        ==> sup (IMAGE (\i. r * f i) s) = r * sup (IMAGE f s)`,
  ASM_SIMP_TAC[RH_MASK_AFFINE_SUP_IMAGE; REAL_LE_LMUL]);;

let RH_MASK_AFFINE_INF_MUL = prove
 (`!(s:I->bool) (f:I->real) r.
        FINITE s /\ ~(s = {}) /\ &0 <= r
        ==> inf (IMAGE (\i. r * f i) s) = r * inf (IMAGE f s)`,
  ASM_SIMP_TAC[RH_MASK_AFFINE_INF_IMAGE; REAL_LE_LMUL]);;

let RH_MASK_AFFINE_SHIFT_PAIR = prove
 (`!(p:real^(2,1)finite_sum) c (x:real^2).
        rh_pl_fun (rh_pair_pl (p + rh_pair_mk (vec 0) c)) x =
        rh_pl_fun (rh_pair_pl p) x + c`,
  REWRITE_TAC[RH_PAIR_PL_APPLY; RH_PAIR_ADD_APPLY; RH_PAIR_MK_APPLY;
              DOT_LZERO; REAL_ADD_LID]);;

let RH_MASK_AFFINE_SCALE_PAIR = prove
 (`!(p:real^(2,1)finite_sum) r (x:real^2).
        rh_pl_fun (rh_pair_pl (r % p)) x = r * rh_pl_fun (rh_pair_pl p) x`,
  REWRITE_TAC[RH_PAIR_PL_APPLY; RH_PAIR_SMUL_APPLY]);;

let RH_MASK_SHIFT_HEAD_PROFILE_APPLY = prove
 (`!(M:rh_mask) c (x:real^2).
        rh_mask_valid M
        ==> rh_pl_fun (rh_mask_head_profile (rh_mask_shift M c)) x =
            rh_pl_fun (rh_mask_head_profile M) x + c`,
  ASM_SIMP_TAC[rh_mask_valid; rh_mask_head_profile; rh_mask_shift; rh_mask_i;
    rh_mask_head; RH_PL_SUP_PRIME_APPLY; RH_MASK_AFFINE_SHIFT_PAIR;
    RH_MASK_AFFINE_SUP_ADD]);;

let RH_MASK_SCALE_HEAD_PROFILE_APPLY = prove
 (`!(M:rh_mask) r (x:real^2).
        rh_mask_valid M /\ &0 < r
        ==> rh_pl_fun (rh_mask_head_profile (rh_mask_scale M r)) x =
            r * rh_pl_fun (rh_mask_head_profile M) x`,
  ASM_SIMP_TAC[rh_mask_valid; rh_mask_head_profile; rh_mask_scale; rh_mask_i;
    rh_mask_head; RH_PL_SUP_PRIME_APPLY; RH_MASK_AFFINE_SCALE_PAIR;
    RH_MASK_AFFINE_SUP_MUL; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Side facets, side profiles and clauses.                                   *)
(* ------------------------------------------------------------------------- *)

let RH_MASK_SHIFT_SIDE_FACET = prove
 (`!(M:rh_mask) c y j.
        rh_mask_side_facet (rh_mask_shift M c) y j =
        rh_mask_side_facet M y j + rh_pair_mk (vec 0) c`,
  ASM_SMT_TAC[rh_mask_side_facet; rh_mask_shift; rh_mask_row; rh_mask_side]);;

let RH_MASK_SCALE_SIDE_FACET = prove
 (`!(M:rh_mask) r y j.
        rh_mask_side_facet (rh_mask_scale M r) y j =
        r % rh_mask_side_facet M y j`,
  ASM_SMT_TAC[rh_mask_side_facet; rh_mask_scale; rh_mask_row; rh_mask_side]);;

let RH_MASK_SHIFT_SIDE_PROFILE_APPLY = prove
 (`!(M:rh_mask) c y (x:real^2).
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_pl_fun (rh_mask_side_profile (rh_mask_shift M c) y) x =
            rh_pl_fun (rh_mask_side_profile M y) x + c`,
  ASM_SIMP_TAC[rh_mask_valid; rh_mask_side_profile; RH_MASK_SHIFT_SIDE_FACET;
    rh_mask_shift; rh_mask_j; RH_PL_SUP_PRIME_APPLY; RH_MASK_AFFINE_SHIFT_PAIR;
    RH_MASK_AFFINE_SUP_ADD; RH_MASK_IXOPTION_LEMMA]);;

let RH_MASK_SHIFT_CLAUSE_APPLY = prove
 (`!(M:rh_mask) c k (x:real^2).
        rh_mask_valid M /\ k IN ixoption (rh_mask_y M)
        ==> rh_pl_fun (rh_mask_clause (rh_mask_shift M c) k) x =
            rh_pl_fun (rh_mask_clause M k) x + c`,
  ASM_SMT_TAC[RH_MASK_IXOPTION_LEMMA; RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME;
    RH_MASK_SHIFT_HEAD_PROFILE_APPLY; RH_MASK_SHIFT_SIDE_PROFILE_APPLY]);;

let RH_MASK_SHIFT_PROFILE_APPLY = prove
 (`!(M:rh_mask) c (x:real^2).
        rh_mask_valid M
        ==> rh_pl_fun (rh_mask_profile (rh_mask_shift M c)) x =
            rh_pl_fun (rh_mask_profile M) x + c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_mask_y (M:rh_mask))` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_mask_valid]; ALL_TAC] THEN
  REWRITE_TAC[rh_mask_profile] THEN
  SUBGOAL_THEN `rh_mask_y (rh_mask_shift M c) = rh_mask_y M` SUBST1_TAC THENL
   [REWRITE_TAC[rh_mask_shift; rh_mask_y]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PL_INF_PRIME_APPLY; RH_MASK_IXOPTION_LEMMA] THEN
  TRANS_TAC EQ_TRANS
   `inf (IMAGE (\k. rh_pl_fun (rh_mask_clause M k) (x:real^2) + c)
               (ixoption (rh_mask_y M)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IMAGE_EQ; RH_MASK_SHIFT_CLAUSE_APPLY];
    ASM_SIMP_TAC[RH_MASK_AFFINE_INF_ADD; RH_MASK_IXOPTION_LEMMA]]);;

let RH_MASK_SHIFT_ROW = prove
 (`!(M:rh_mask) c y.
        rh_mask_row (rh_mask_shift M c) y =
        rh_mask_row M y + rh_pair_mk (vec 0) c`,
  REWRITE_TAC[rh_mask_shift; rh_mask_row]);;

let RH_MASK_SCALE_SIDE_PROFILE_APPLY = prove
 (`!(M:rh_mask) r y (x:real^2).
        rh_mask_valid M /\ &0 < r /\ y IN rh_mask_y M
        ==> rh_pl_fun (rh_mask_side_profile (rh_mask_scale M r) y) x =
            r * rh_pl_fun (rh_mask_side_profile M y) x`,
  ASM_SIMP_TAC[rh_mask_valid; rh_mask_side_profile; RH_MASK_SCALE_SIDE_FACET;
    rh_mask_scale; rh_mask_j; RH_PL_SUP_PRIME_APPLY; RH_MASK_AFFINE_SCALE_PAIR;
    RH_MASK_AFFINE_SUP_MUL; RH_MASK_IXOPTION_LEMMA; REAL_LT_IMP_LE]);;

let RH_MASK_SCALE_CLAUSE_APPLY = prove
 (`!(M:rh_mask) r k (x:real^2).
        rh_mask_valid M /\ &0 < r /\ k IN ixoption (rh_mask_y M)
        ==> rh_pl_fun (rh_mask_clause (rh_mask_scale M r) k) x =
            r * rh_pl_fun (rh_mask_clause M k) x`,
  ASM_SMT_TAC[RH_MASK_IXOPTION_LEMMA; RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME;
    RH_MASK_SCALE_HEAD_PROFILE_APPLY; RH_MASK_SCALE_SIDE_PROFILE_APPLY]);;

let RH_MASK_SCALE_PROFILE_APPLY = prove
 (`!(M:rh_mask) r (x:real^2).
        rh_mask_valid M /\ &0 < r
        ==> rh_pl_fun (rh_mask_profile (rh_mask_scale M r)) x =
            r * rh_pl_fun (rh_mask_profile M) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_mask_y (M:rh_mask))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_mask_valid]; ALL_TAC] THEN
  REWRITE_TAC[rh_mask_profile] THEN
  SUBGOAL_THEN `rh_mask_y (rh_mask_scale M r) = rh_mask_y M` SUBST1_TAC THENL
   [REWRITE_TAC[rh_mask_scale; rh_mask_y]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PL_INF_PRIME_APPLY; RH_MASK_IXOPTION_LEMMA] THEN
  TRANS_TAC EQ_TRANS
   `inf (IMAGE (\k. r * rh_pl_fun (rh_mask_clause M k) (x:real^2))
               (ixoption (rh_mask_y M)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IMAGE_EQ; RH_MASK_SCALE_CLAUSE_APPLY];
    MATCH_MP_TAC RH_MASK_AFFINE_INF_MUL THEN
    ASM_SIMP_TAC[RH_MASK_IXOPTION_LEMMA; REAL_LT_IMP_LE]]);;

let RH_MASK_SCALE_ROW = prove
 (`!(M:rh_mask) r y.
        rh_mask_row (rh_mask_scale M r) y = r % rh_mask_row M y`,
  REWRITE_TAC[rh_mask_scale; rh_mask_row]);;

(* ------------------------------------------------------------------------- *)
(* The dummy profile.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_MASK_DUMMY_PROFILE_APPLY = prove
 (`!(M:rh_mask) (x:real^2).
        rh_mask_valid M
        ==> rh_pl_fun (rh_mask_dummy_profile M) x =
            rh_pl_fun (rh_mask_head_profile M) x -
            rh_pl_fun (rh_mask_profile M) x +
            sum (rh_mask_y M)
                (\y. rh_pl_fun (rh_mask_side_profile M y) x -
                     rh_pair_eval (rh_mask_row M y) x)`,
  ASM_SIMP_TAC[rh_mask_valid; rh_mask_dummy_profile; RH_PL_ADD_APPLY;
    RH_PL_SUB_APPLY; RH_PL_SUM_APPLY; RH_PAIR_PL_APPLY]);;

let RH_MASK_SHIFT_DUMMY_PROFILE = prove
 (`!(M:rh_mask) c.
        rh_mask_valid M
        ==> rh_mask_dummy_profile (rh_mask_shift M c) =
            rh_mask_dummy_profile M`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `x:real^2` THEN
  ASM_SIMP_TAC[RH_MASK_DUMMY_PROFILE_APPLY; RH_MASK_SHIFT_VALID;
               RH_MASK_SHIFT_HEAD_PROFILE_APPLY; RH_MASK_SHIFT_PROFILE_APPLY] THEN
  SUBGOAL_THEN `rh_mask_y (rh_mask_shift M c) = rh_mask_y M` SUBST1_TAC THENL
   [REWRITE_TAC[rh_mask_shift; rh_mask_y]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `s = s' ==> (h + c) - (p + c) + s = h - p + s'`) THEN
  ASM_SMT_TAC[SUM_EQ; RH_MASK_SHIFT_SIDE_PROFILE_APPLY; RH_MASK_SHIFT_ROW;
    RH_PAIR_ADD_APPLY; RH_PAIR_MK_APPLY; DOT_LZERO]);;

let RH_MASK_SCALE_DUMMY_PROFILE = prove
 (`!(M:rh_mask) r.
        rh_mask_valid M /\ &0 < r
        ==> rh_mask_dummy_profile (rh_mask_scale M r) =
            rh_pl_smul r (rh_mask_dummy_profile M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `x:real^2` THEN
  ASM_SIMP_TAC[RH_MASK_DUMMY_PROFILE_APPLY; RH_MASK_SCALE_VALID;
               RH_MASK_SCALE_HEAD_PROFILE_APPLY; RH_MASK_SCALE_PROFILE_APPLY;
               RH_PL_SMUL_APPLY] THEN
  SUBGOAL_THEN `rh_mask_y (rh_mask_scale M r) = rh_mask_y M` SUBST1_TAC THENL
   [REWRITE_TAC[rh_mask_scale; rh_mask_y]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_SUB_LDISTRIB] THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[SUM_EQ; RH_MASK_SCALE_SIDE_PROFILE_APPLY; RH_MASK_SCALE_ROW;
    RH_PAIR_SMUL_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* Tap locations.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_MASK_SHIFT_TAP_LOC = prove
 (`!(M:rh_mask) c k.
        rh_mask_tap_loc (rh_mask_shift M c) k =
        rh_mask_tap_loc M k + rh_pair_mk (vec 0) c`,
  REWRITE_TAC[rh_mask_tap_loc; rh_mask_shift; rh_mask_head; rh_mask_side;
              ixcase] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let RH_MASK_SCALE_TAP_LOC = prove
 (`!(M:rh_mask) r k.
        rh_mask_tap_loc (rh_mask_scale M r) k = r % rh_mask_tap_loc M k`,
  REWRITE_TAC[rh_mask_tap_loc; rh_mask_scale; rh_mask_head; rh_mask_side;
              ixcase] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;
