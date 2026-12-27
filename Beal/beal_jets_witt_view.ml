(* ========================================================================= *)
(* The window probes of a scaled model on the shapes of truncated Witt       *)
(* vectors: the pull along the final coordinate (BEAL_SM_VIEW_PULL_FINAL),   *)
(* along a truncation (BEAL_SM_VIEW_PULL_TRUNC_LE), the push along the       *)
(* truncation by one slot (BEAL_SM_VIEW_PUSH_TRUNC_SUCC), the lift of a      *)
(* reading along a truncation (BEAL_SM_HAS_TRUNC_LIFT) and the reading of    *)
(* the ghost component (BEAL_SM_HAS_VIEW_GHOST); before them the capacity of *)
(* a view with an integrable profile (BEAL_SM_VIEW_CAP_OF_INTEGRABLE).       *)
(*                                                                           *)
(* Encoding (Beal/beal_profile_laws.ml, Beal/beal_profile_shape.ml).         *)
(* - The scaled model is Z:beal_sm with the hypotheses                       *)
(*   beal_sm_scaled_model k v kappa Z and beal_sm_window_laws k v kappa Z    *)
(*   (the window laws, Beal/beal_profile_rules.ml). The world is W; a        *)
(*   reading x of the probe P in W is beal_pc_world_has W P x.               *)
(* - p is ANY prime here: the hypothesis prime p. The shapes are the codes   *)
(*   Beal_shape_witt p n (truncated Witt vectors) and Beal_shape_id; the     *)
(*   probes beal_sm_view Z c S a f live on the family of groups              *)
(*   \z. beal_prof_shape_xgroup S (beal_sm_r Z z) of the codes of the shape  *)
(*   (for Beal_shape_id written \z. ring_additive_group (beal_sm_r Z z), the *)
(*   convention of Beal/beal_profile_laws.ml).                               *)
(* - The final coordinate, the truncations and the ghost component, additive *)
(*   maps between the Witt vectors of a stage ring, are the maps of the      *)
(*   unary codes on the codes of the shapes:                                 *)
(*   beal_prof_shape_unary_xf S S' g (beal_sm_r Z z) with                    *)
(*   g = Beal_shape_unary_final p n (Beal_shape_id to                        *)
(*   Beal_shape_witt p (n + 1)), Beal_shape_unary_trunc p m n                *)
(*   (Beal_shape_witt p n to Beal_shape_witt p m, for m <= n),               *)
(*   Beal_shape_unary_ghost p n (Beal_shape_witt p (n + 1) to                *)
(*   Beal_shape_id).                                                         *)
(* - That the profile is integrable is                                       *)
(*   beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - a); the   *)
(*   capacity is a sequence up to beal_asym_eq, with the factor              *)
(*   &(beal_prof_shape_dim S).                                               *)
(* - The dilations of the profiles are written inv(&p pow n) * r             *)
(*   (BEAL_SM_VIEW_PULL_FINAL) and &(p EXP n) * r (BEAL_SM_HAS_VIEW_GHOST).  *)
(* - BEAL_SM_HAS_TRUNC_LIFT: the equation of world values is an equation of  *)
(*   functions (as in BEAL_PC_WORLD_HAS_PUSH: it holds at all indices and    *)
(*   samples).                                                               *)
(* Inputs: Beal/beal_profile_laws.ml (the laws of beal_sm_win and            *)
(* beal_sm_view under the window laws; through it                            *)
(* Beal/beal_profile_rules.ml, Beal/beal_profile_shape.ml with               *)
(* Beal/beal_lib_witt.ml), Beal/beal_probe_calculus_push.ml (the push).      *)
(* Lemmas (the Witt operations on the codes of the shapes, from              *)
(* Beal/beal_lib_witt.ml and Beal/beal_profile_shape.ml):                    *)
(* BEAL_JETS_WITT_VIEW_VEC, _CODE (code and coordinate vector at a Witt      *)
(* shape), _XTRUNC (the unary map of the truncation on codes, unfolded),     *)
(* _TRUNC_VEC, _XTRUNC_SURJ (the truncation is onto), _XEXACT                *)
(* (the truncation by one slot kills exactly the final coordinates),         *)
(* _XTRUNC_ID, _XTRUNC_XTRUNC (the truncation to the same length, two        *)
(* truncations in a row), _SUCC_MUL; typing: _GROUPS_ID (the additive groups *)
(* of the stage rings), _HAS_TAP, _HAS_VAL (what a tap and a view supply),   *)
(* _XTRUNC_HOM. The proof of BEAL_SM_HAS_TRUNC_LIFT is an induction on       *)
(* n - m.                                                                    *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_laws.ml";;
needs "Beal/beal_probe_calculus_push.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
let BEAL_SM_VIEW_CAP_OF_INTEGRABLE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - a)
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_view Z c S a f) (beal_cone_up a))
              (\z. &(beal_prof_shape_dim S) *
                   beal_cone_sector_mass (beal_cut_j c) *
                   beal_meas_integral_on beal_prof_log_haar (:real)
                     (\r. f r - a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `S:beal_shape`; `a:real`; `f:real->real`; `\r:real. (a:real)`]
   BEAL_SM_VIEW_LEN_SUB) THEN
  ASM_SIMP_TAC[beal_pc_probe_cap; BEAL_PROF_RADIAL_CONST; BEAL_SM_VIEW_CONST]);;
let BEAL_SM_VIEW_PULL_FINAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c a f (p:num) (n:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        prime p /\
        beal_prof_radial a f
        ==> beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
              (\z. ring_additive_group (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup (Beal_shape_witt p (n + 1))
                                          (beal_sm_r Z z))
              (beal_sm_view Z c (Beal_shape_witt p (n + 1)) a f)
              (beal_cone_up a)
              (\z. beal_prof_shape_unary_xf Beal_shape_id
                     (Beal_shape_witt p (n + 1))
                     (Beal_shape_unary_final p n) (beal_sm_r Z z)) =
            beal_sm_view Z c Beal_shape_id a (\r. f (inv(&p pow n) * r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_id`; `Beal_shape_witt p (n + 1)`; `(p:num) EXP n`; `1`;
    `a:real`; `f:real->real`; `Beal_shape_unary_final p n`]
   BEAL_SM_VIEW_PULL_UNARY) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_FINAL_OP; BEAL_PROF_SHAPE_REFLECTS_FINAL;
               ARITH_RULE `0 < 1`; EXP_LT_0; PRIME_IMP_NZ;
               BEAL_SM_SHAPE_GROUPS_ID] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[real_div; REAL_MUL_LID; GSYM REAL_OF_NUM_POW]);;
let BEAL_SM_VIEW_PULL_TRUNC_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c a f (p:num) (m:num) (n:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        prime p /\
        beal_prof_radial a f /\
        m <= n
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup (Beal_shape_witt p n)
                                             (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup (Beal_shape_witt p m)
                                             (beal_sm_r Z z))
                 (beal_sm_view Z c (Beal_shape_witt p m) a f)
                 (beal_cone_up a)
                 (\z. beal_prof_shape_unary_xf (Beal_shape_witt p n)
                        (Beal_shape_witt p m)
                        (Beal_shape_unary_trunc p m n) (beal_sm_r Z z)))
              (beal_sm_view Z c (Beal_shape_witt p n) a f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_witt p n`; `Beal_shape_witt p m`; `1`; `1`; `a:real`;
    `f:real->real`; `Beal_shape_unary_trunc p m n`]
   BEAL_SM_VIEW_PULL_UNARY_LE) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_TRUNC_OP; ARITH_RULE `0 < 1`] THEN
  REWRITE_TAC[REAL_DIV_1; REAL_MUL_LID; ETA_AX]);;
(* The coordinate vector of a code of a Witt shape, and the code of a        *)
(* truncated Witt vector                                                     *)
let BEAL_JETS_WITT_VIEW_VEC = prove
 (`!(p:num) (n:num) (r:(idx)ring) c.
        prime p /\ c IN beal_prof_shape_x (Beal_shape_witt p n) r
        ==> beal_prof_shape_vec (Beal_shape_witt p n) r c IN
            ring_carrier (beal_witt p n r) /\
            beal_prof_shape_code (Beal_shape_witt p n)
              (beal_prof_shape_vec (Beal_shape_witt p n) r c) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP]);;

let BEAL_JETS_WITT_VIEW_CODE = prove
 (`!(p:num) (n:num) (r:(idx)ring) u.
        prime p /\ u IN ring_carrier (beal_witt p n r)
        ==> beal_prof_shape_code (Beal_shape_witt p n) u IN
            beal_prof_shape_x (Beal_shape_witt p n) r /\
            beal_prof_shape_vec (Beal_shape_witt p n) r
              (beal_prof_shape_code (Beal_shape_witt p n) u) = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Beal_shape_witt p n`; `r:(idx)ring`; `u:num->idx`]
    BEAL_PROF_SHAPE_VEC_CODE) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP]);;

(* The unary map of the truncation on the codes, unfolded *)
let BEAL_JETS_WITT_VIEW_XTRUNC = prove
 (`!(p:num) (m:num) (n:num) (r:(idx)ring) b.
        beal_prof_shape_unary_xf (Beal_shape_witt p n) (Beal_shape_witt p m)
          (Beal_shape_unary_trunc p m n) r b =
        beal_prof_shape_code (Beal_shape_witt p m)
          (beal_witt_trunc r m (beal_prof_shape_vec (Beal_shape_witt p n) r b))`,
  REWRITE_TAC[beal_prof_shape_unary_xf; beal_prof_shape_unary_f]);;

(* The truncation of the vector of a code is a truncated Witt vector *)
let BEAL_JETS_WITT_VIEW_TRUNC_VEC = prove
 (`!(p:num) (m:num) (n:num) (r:(idx)ring) b.
        prime p /\ b IN beal_prof_shape_x (Beal_shape_witt p n) r
        ==> beal_witt_trunc r m
              (beal_prof_shape_vec (Beal_shape_witt p n) r b) IN
            ring_carrier (beal_witt p m r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WITT_TRUNC_IN_CARRIER THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WITT_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `n:num`] THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_VIEW_VEC]);;

(* The truncation is onto, on the codes *)
let BEAL_JETS_WITT_VIEW_XTRUNC_SURJ = prove
 (`!(p:num) (m:num) (n:num) (r:(idx)ring) c.
        prime p /\ m <= n /\ c IN beal_prof_shape_x (Beal_shape_witt p m) r
        ==> ?b. b IN beal_prof_shape_x (Beal_shape_witt p n) r /\
                beal_prof_shape_unary_xf (Beal_shape_witt p n)
                  (Beal_shape_witt p m) (Beal_shape_unary_trunc p m n) r b =
                c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `m:num`; `r:(idx)ring`]
    BEAL_WITT_TRUNC_SURJECTIVE) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `beal_prof_shape_vec (Beal_shape_witt p m) (r:(idx)ring) c`) THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_VIEW_VEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->idx`
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  EXISTS_TAC `beal_prof_shape_code (Beal_shape_witt p n) (u:num->idx)` THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_VIEW_XTRUNC; BEAL_JETS_WITT_VIEW_CODE;
               BEAL_JETS_WITT_VIEW_VEC]);;

(* The truncation by one slot kills exactly the final coordinates *)
let BEAL_JETS_WITT_VIEW_XEXACT = prove
 (`!(p:num) (n:num) (r:(idx)ring) b.
        prime p /\ b IN beal_prof_shape_x (Beal_shape_witt p (n + 1)) r
        ==> (beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1))
               (Beal_shape_witt p n) (Beal_shape_unary_trunc p n (n + 1)) r b =
             group_id (beal_prof_shape_xgroup (Beal_shape_witt p n) r) <=>
             ?c. c IN ring_carrier r /\
                 beal_prof_shape_unary_xf Beal_shape_id
                   (Beal_shape_witt p (n + 1)) (Beal_shape_unary_final p n)
                   r c = b)`,
  MATCH_ACCEPT_TAC BEAL_LM_H_FROBENIUS_EXACT);;

(* n + 1 = n + 1 in the reals, in the form of the capacities *)
let BEAL_JETS_WITT_VIEW_SUCC_MUL = prove
 (`!(n:num) x. &(n + 1) * x = &n * x + &1 * x`,
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC);;

(* The additive groups of the stage rings are a family of groups *)
let BEAL_JETS_WITT_VIEW_GROUPS_ID = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_groups (\z. ring_additive_group (beal_sm_r Z z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `Beal_shape_id` o MATCH_MP BEAL_SM_SHAPE_GROUPS) THEN
  REWRITE_TAC[BEAL_SM_SHAPE_GROUPS_ID]);;

(* A value supplied by a tap is typed and sits at the site of the tap *)
let BEAL_JETS_WITT_VIEW_HAS_TAP = prove
 (`!(L:beal_series) si X a W x.
        beal_pc_world_has W (beal_pc_probe_tap L si X a) x
        ==> beal_pc_series L /\ beal_pc_groups X
            ==> beal_pc_world L W /\
                (!i w. x i w IN group_carrier (X i)) /\
                beal_pc_world_typed L W si x /\
                beal_pc_world_at L W a x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                 `beal_pc_probe_tap (L:beal_series) si X a`]
        BEAL_PC_PUSH_HAS_NORMAL) THEN
  DISCH_THEN(MP_TAC o SPEC_ALL) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; beal_pc_val] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_WORLD_HAS_TAP) THEN ASM_SIMP_TAC[beal_pc_val]);;

(* The values supplied by a view are codes of the shape *)
let BEAL_JETS_WITT_VIEW_HAS_VAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world_has W (beal_sm_view Z c S a f) x
        ==> !z w. x z w IN beal_prof_shape_x S (beal_sm_r Z z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_view (Z:beal_sm) c S a f`] BEAL_PC_PUSH_HAS_NORMAL) THEN
  DISCH_THEN(MP_TAC o SPEC_ALL) THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW; beal_pc_val; BEAL_PROF_SHAPE_XGROUP]);;

(* The truncation is an additive map of the codes *)
let BEAL_JETS_WITT_VIEW_XTRUNC_HOM = prove
 (`!(p:num) (m:num) (n:num) (r:(idx)ring).
        prime p /\ m <= n
        ==> group_homomorphism
              (beal_prof_shape_xgroup (Beal_shape_witt p n) r,
               beal_prof_shape_xgroup (Beal_shape_witt p m) r)
              (beal_prof_shape_unary_xf (Beal_shape_witt p n)
                 (Beal_shape_witt p m) (Beal_shape_unary_trunc p m n) r)`,
  MESON_TAC[BEAL_PROF_SHAPE_UNARY_XF; BEAL_PROF_SHAPE_TRUNC_OP]);;

let BEAL_SM_VIEW_PUSH_TRUNC_SUCC = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c a f (p:num) (n:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        prime p /\
        beal_prof_radial a f /\
        beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - a)
        ==> beal_pc_probe_push (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup (Beal_shape_witt p (n + 1))
                                          (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup (Beal_shape_witt p n)
                                          (beal_sm_r Z z))
              (beal_sm_view Z c (Beal_shape_witt p (n + 1)) a f)
              (\z. beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1))
                     (Beal_shape_witt p n)
                     (Beal_shape_unary_trunc p n (n + 1)) (beal_sm_r Z z)) =
            beal_sm_view Z c (Beal_shape_witt p n) a f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PUSH_EQ_OF_EXACT THEN
  MAP_EVERY EXISTS_TAC
   [`\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `\z:beal_sm_iota. beal_prof_shape_unary_xf Beal_shape_id
                     (Beal_shape_witt p (n + 1))
                     (Beal_shape_unary_final p n) (beal_sm_r (Z:beal_sm) z)`;
    `beal_cone_up a`] THEN
  MP_TAC(ISPECL [`p:num`; `n:num`] BEAL_PROF_SHAPE_FINAL_OP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PROF_SHAPE_UNARY_XF) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_ID_X; FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv(&p pow n)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_POW_LT THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_SIMP_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES; BEAL_SM_VIEW; BEAL_SM_SHAPE_GROUPS;
               BEAL_JETS_WITT_VIEW_GROUPS_ID; BEAL_PROF_SHAPE_XGROUP;
               RING_ADDITIVE_GROUP; BEAL_JETS_WITT_VIEW_XTRUNC_HOM;
               BEAL_JETS_WITT_VIEW_XTRUNC_SURJ; BEAL_JETS_WITT_VIEW_XEXACT;
               BEAL_SM_TAP_LE_VIEW; BEAL_SM_VIEW_PULL_TRUNC_LE;
               BEAL_SM_VIEW_PULL_FINAL; ARITH_RULE `n <= n + 1`;
               BEAL_SM_SERIES_U] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_witt p (n + 1)`; `a:real`; `f:real->real`]
   BEAL_SM_VIEW_CAP_OF_INTEGRABLE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_witt p n`; `a:real`; `f:real->real`]
   BEAL_SM_VIEW_CAP_OF_INTEGRABLE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_id`; `a:real`;
    `\r:real. (f:real->real) (inv(&p pow n) * r)`]
   BEAL_SM_VIEW_CAP_OF_INTEGRABLE) THEN
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_DILATE; BEAL_SM_SHAPE_GROUPS_ID;
               beal_prof_shape_dim] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(ISPEC `\r:real. (f:real->real) r - a`
      (MATCH_MP BEAL_PROF_LOG_HAAR_INTEGRAL_MUL th)) THEN
    MP_TAC(ISPEC `\r:real. (f:real->real) r - a`
      (MATCH_MP BEAL_PROF_LOG_HAAR_INTEGRABLE_MUL th))) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun t1 -> DISCH_THEN(fun t2 -> DISCH_THEN(fun t3 ->
    BEAL_ASYM_LINARITH_TAC
     [t1; t2; t3;
      ISPECL
       [`n:num`;
        `beal_cone_sector_mass (beal_cut_j c) *
         beal_meas_integral_on beal_prof_log_haar (:real)
           (\r. (f:real->real) r - a)`] BEAL_JETS_WITT_VIEW_SUCC_MUL]))));;
(* Truncation to the same length, and two truncations in a row, on the codes *)
let BEAL_JETS_WITT_VIEW_XTRUNC_ID = prove
 (`!(p:num) (n:num) (r:(idx)ring) b.
        prime p /\ b IN beal_prof_shape_x (Beal_shape_witt p n) r
        ==> beal_prof_shape_unary_xf (Beal_shape_witt p n)
              (Beal_shape_witt p n) (Beal_shape_unary_trunc p n n) r b = b`,
  MESON_TAC[BEAL_JETS_WITT_VIEW_XTRUNC; BEAL_JETS_WITT_VIEW_VEC;
            BEAL_WITT_TRUNC_ID]);;

let BEAL_JETS_WITT_VIEW_XTRUNC_XTRUNC = prove
 (`!(p:num) (l:num) (m:num) (n:num) (r:(idx)ring) b.
        prime p /\ l <= m /\ b IN beal_prof_shape_x (Beal_shape_witt p n) r
        ==> beal_prof_shape_unary_xf (Beal_shape_witt p m)
              (Beal_shape_witt p l) (Beal_shape_unary_trunc p l m) r
              (beal_prof_shape_unary_xf (Beal_shape_witt p n)
                 (Beal_shape_witt p m) (Beal_shape_unary_trunc p m n) r b) =
            beal_prof_shape_unary_xf (Beal_shape_witt p n)
              (Beal_shape_witt p l) (Beal_shape_unary_trunc p l n) r b`,
  SIMP_TAC[BEAL_JETS_WITT_VIEW_XTRUNC; BEAL_JETS_WITT_VIEW_TRUNC_VEC;
           BEAL_JETS_WITT_VIEW_CODE; BEAL_WITT_TRUNC_TRUNC]);;

let BEAL_SM_HAS_TRUNC_LIFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c a f (p:num) (m:num) (n:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        prime p /\
        beal_prof_radial a f /\
        beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - a) /\
        beal_pc_world_has W (beal_sm_view Z c (Beal_shape_witt p m) a f) x /\
        m <= n
        ==> ?y. beal_pc_world_has W
                  (beal_sm_view Z c (Beal_shape_witt p n) a f) y /\
                (\z w. beal_prof_shape_unary_xf (Beal_shape_witt p n)
                         (Beal_shape_witt p m)
                         (Beal_shape_unary_trunc p m n) (beal_sm_r Z z)
                         (y z w)) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    EXISTS_TAC `x:beal_sm_value` THEN
    ASM_SIMP_TAC[FUN_EQ_THM; BEAL_JETS_WITT_VIEW_XTRUNC_ID;
                 BEAL_JETS_WITT_VIEW_HAS_VAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:beal_sm_value`
    (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `a:real`; `f:real->real`; `p:num`; `m + d:num`]
   BEAL_SM_VIEW_PUSH_TRUNC_SUCC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PUSH; BEAL_SM_SERIES; BEAL_SM_VIEW;
               BEAL_SM_SHAPE_GROUPS; BEAL_PROF_SHAPE_XGROUP;
               BEAL_JETS_WITT_VIEW_XTRUNC_HOM;
               BEAL_JETS_WITT_VIEW_XTRUNC_SURJ; ARITH_RULE `n <= n + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':beal_sm_value`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  EXISTS_TAC `y':beal_sm_value` THEN
  REWRITE_TAC[ARITH_RULE `m + SUC d = (m + d) + 1`] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BEAL_JETS_WITT_VIEW_XTRUNC_XTRUNC THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_VIEW_HAS_VAL] THEN ARITH_TAC);;
let BEAL_SM_HAS_VIEW_GHOST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c a f (p:num) (n:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        prime p /\
        beal_prof_radial a f /\
        beal_pc_world_has W
          (beal_sm_view Z c (Beal_shape_witt p (n + 1)) a
                        (\r. f (&(p EXP n) * r))) x
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f)
              (\z w. beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1))
                       Beal_shape_id (Beal_shape_unary_ghost p n)
                       (beal_sm_r Z z) (x z w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o MATCH_MP BEAL_PROF_SHAPE_GHOST_OP) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_witt p (n + 1)`; `Beal_shape_id`; `1`; `(p:num) EXP n`;
    `a:real`; `f:real->real`; `Beal_shape_unary_ghost p n`]
   BEAL_SM_VIEW_PULL_UNARY_LE) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < 1`; EXP_LT_0; PRIME_IMP_NZ; REAL_DIV_1;
               BEAL_PC_PROBE_LE_IFF] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS;
               BEAL_SM_VIEW; BEAL_PROF_SHAPE_UNARY_XF]);;

type_invention_error := false;;
