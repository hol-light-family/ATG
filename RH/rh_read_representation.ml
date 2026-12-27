(* ========================================================================= *)
(* Representing profiles by masks. Profiles are integrable for the angular   *)
(* measure; the mass is monotone, nonnegative, additive, modular and         *)
(* homogeneous; spans of unions, of the origin, of Minkowski sums and of     *)
(* dilations; masks of concatenated families, of reindexed families, of      *)
(* pointwise monotone transforms, of unions with a fixed set, of pairwise    *)
(* unions and of dilations; every profile is the mask of a finite nonempty   *)
(* family, and becomes a span after adding a span.                           *)
(*                                                                           *)
(*   rh_read_sum_elim s t          the family that is s on INL and t on INR  *)
(*   RH_PROFILE_INTEGRABLE, RH_PROFILE_MASS_..., RH_PROFILE_SPAN_...,        *)
(*   RH_PROFILE_MASK_..., RH_PROFILE_EXISTS_MASK, RH_PROFILE_EXISTS_ADD_SPAN *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_read_mask.ml and RH/rh_read_profile.ml).   *)
(* - Profiles are rh_profile with rh_profile_fun (the profile as a           *)
(*   function), rh_profile_le, _sup, _inf, _add, _scale a f, _zero; that f   *)
(*   is integrable for the angular measure is                                *)
(*   rh_angular_integrable (rh_profile_fun f); monotonicity of the mass      *)
(*   (RH_PROFILE_MASS_MONO) is stated for two profiles.                      *)
(* - Site sets are sets of real^2 (FINITE hypotheses where spans of the      *)
(*   sets are compared: spans are profiles of cells only for finite sets);   *)
(*   the Minkowski sum of s and t is the set of all x + y with x IN s and    *)
(*   y IN t; the dilation of s by a is IMAGE (\x. a % x) s.                  *)
(* - Index sets are finite nonempty sets J:B->bool, K:C->bool of any type.   *)
(*   The concatenation of s and t is rh_read_sum_elim s t on the index set   *)
(*   IMAGE INL J UNION IMAGE INR K; pairs of indices are J CROSS K with      *)
(*   FST, SND; a reindexed family is \j. s (i j) with IMAGE i K = J.         *)
(* - RH_PROFILE_MASK_TRANSFORM_APPLY: the monotone transform is h:real->real *)
(*   with !a b. a <= b ==> h a <= h b; the point of the plane is z.          *)
(* - RH_PROFILE_EXISTS_MASK: the family is indexed by a finite nonempty set  *)
(*   J:num->bool (any finite set is in bijection with one), and the s i are  *)
(*   finite.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_read_mask.ml";;
needs "RH/rh_angular_basic.ml";;
needs "RH/rh_price_geometry_decompose.ml";;
needs "RH/rh_price_geometry_generate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Concatenation of index families.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_read_sum_elim = new_recursive_definition sum_RECURSION
 `(!(s:B->A) (t:C->A) a. rh_read_sum_elim s t (INL a) = s a) /\
  (!(s:B->A) (t:C->A) b. rh_read_sum_elim s t (INR b) = t b)`;;

(* ------------------------------------------------------------------------- *)
(* Mass.                                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_PROFILE_INTEGRABLE = prove
 (`!f:rh_profile. rh_angular_integrable (rh_profile_fun f)`,
  SIMP_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR; RH_PROFILE_CONTINUOUS]);;

let RH_PROFILE_MASS_MONO = prove
 (`!f g:rh_profile.
        rh_profile_le f g ==> rh_profile_mass f <= rh_profile_mass g`,
  ASM_SIMP_TAC[rh_profile_mass; RH_ANGULAR_INTEGRAL_MONO_AE; RH_PROFILE_INTEGRABLE;
    rh_profile_le]);;

let RH_LABEL_REPR_FUN_ADD = prove
 (`!f g:rh_profile.
        rh_profile_fun (rh_profile_add f g) =
        \x. rh_profile_fun f x + rh_profile_fun g x`,
  REWRITE_TAC[FUN_EQ_THM; RH_PROFILE_ADD_APPLY]);;

let RH_PROFILE_MASS_ADD = prove
 (`!f g:rh_profile.
        rh_profile_mass (rh_profile_add f g) =
        rh_profile_mass f + rh_profile_mass g`,
  ASM_SMT_TAC[rh_profile_mass; RH_LABEL_REPR_FUN_ADD; RH_ANGULAR_INTEGRAL_ADD;
    RH_PROFILE_INTEGRABLE]);;

let RH_PROFILE_MASS_SUP_ADD_MASS_INF = prove
 (`!f g:rh_profile.
        rh_profile_mass (rh_profile_sup f g) +
        rh_profile_mass (rh_profile_inf f g) =
        rh_profile_mass f + rh_profile_mass g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM RH_PROFILE_MASS_ADD] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RH_PROFILE_EXT THEN
  REWRITE_TAC[RH_PROFILE_ADD_APPLY; RH_PROFILE_SUP_APPLY; RH_PROFILE_INF_APPLY] THEN
  REAL_ARITH_TAC);;

let RH_PROFILE_MASS_SCALE = prove
 (`!(f:rh_profile) a.
        &0 <= a
        ==> rh_profile_mass (rh_profile_scale a f) = a * rh_profile_mass f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_profile_mass] THEN
  SUBGOAL_THEN `rh_profile_fun (rh_profile_scale a f) =
                (\x. a * rh_profile_fun f x)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; RH_PROFILE_SCALE_APPLY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_profile_fun f`; `a:real`] RH_ANGULAR_INTEGRAL_CMUL) THEN
  ASM_SIMP_TAC[RH_PROFILE_INTEGRABLE]);;

(* ------------------------------------------------------------------------- *)
(* Spans.                                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PROFILE_SPAN_UNION = prove
 (`!s t:real^2->bool.
        FINITE s /\ FINITE t
        ==> rh_profile_span (s UNION t) =
            rh_profile_sup (rh_profile_span s) (rh_profile_span t)`,
  ASM_SIMP_TAC[rh_profile_span; RH_CELL_HULL_UNION; RH_CELL_PROFILE_SUP; RH_CELL_HULL]);;

let RH_PROFILE_SPAN_INSERT_ZERO = prove
 (`!s:real^2->bool. rh_profile_span (vec 0 INSERT s) = rh_profile_span s`,
  REWRITE_TAC[rh_profile_span; rh_cell_hull; SET_RULE
   `(a:A) INSERT a INSERT s = a INSERT s`]);;

let RH_PROFILE_SPAN_ADD = prove
 (`!s t:real^2->bool.
        FINITE s /\ FINITE t /\ vec 0 IN s /\ vec 0 IN t
        ==> rh_profile_span {x + y | x IN s /\ y IN t} =
            rh_profile_add (rh_profile_span s) (rh_profile_span t)`,
  ASM_SIMP_TAC[rh_profile_span; RH_CELL_HULL_ADD; RH_CELL_PROFILE_ADD; RH_CELL_HULL]);;

let RH_PROFILE_SPAN_IMAGE_SMUL = prove
 (`!(s:real^2->bool) a.
        FINITE s /\ &0 <= a
        ==> rh_profile_span (IMAGE (\x. a % x) s) =
            rh_profile_scale a (rh_profile_span s)`,
  ASM_SMT_TAC[rh_profile_span; RH_CELL_HULL_IMAGE_SMUL; RH_CELL_PROFILE_SMUL;
    RH_CELL_HULL]);;

(* ------------------------------------------------------------------------- *)
(* Masks.                                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_REPR_MASK_EQ = prove
 (`!(J:I->bool) (s:I->real^2->bool) z c.
        FINITE J /\ ~(J = {})
        ==> (rh_profile_fun (rh_profile_mask J s) z = c <=>
             (?i. i IN J /\ rh_profile_fun (rh_profile_span (s i)) z = c) /\
             (!i. i IN J ==> c <= rh_profile_fun (rh_profile_span (s i)) z))`,
  ASM_SMT_TAC[RH_PROFILE_EXISTS_MASK_EQ; RH_PROFILE_LE_MASK_APPLY]);;

let RH_PROFILE_MASK_SUM_ELIM = prove
 (`!(J:B->bool) (K:C->bool) (s:B->real^2->bool) (t:C->real^2->bool).
        FINITE J /\ ~(J = {}) /\ FINITE K /\ ~(K = {})
        ==> rh_profile_mask (IMAGE INL J UNION IMAGE INR K)
              (rh_read_sum_elim s t) =
            rh_profile_inf (rh_profile_mask J s) (rh_profile_mask K t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PROFILE_EXT THEN X_GEN_TAC `z:real^2` THEN
  ASM_SIMP_TAC[RH_PROFILE_INF_APPLY; RH_LABEL_REPR_MASK_EQ; FINITE_UNION; FINITE_IMAGE;
    IMAGE_EQ_EMPTY; EMPTY_UNION; EXISTS_IN_UNION; FORALL_IN_UNION; EXISTS_IN_IMAGE;
    FORALL_IN_IMAGE; rh_read_sum_elim] THEN
  ASM_SMT_TAC[RH_LABEL_REPR_MASK_EQ]);;

let RH_PROFILE_MASK_COMP = prove
 (`!(J:B->bool) (K:C->bool) (s:B->real^2->bool) (i:C->B).
        FINITE K /\ ~(K = {}) /\ IMAGE i K = J
        ==> rh_profile_mask K (\j. s (i j)) = rh_profile_mask J s`,
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; RH_PROFILE_EXT; RH_PROFILE_EXISTS_MASK_EQ;
    RH_LABEL_REPR_MASK_EQ; IN_IMAGE]);;

let RH_PROFILE_MASK_TRANSFORM_APPLY = prove
 (`!(J:B->bool) (s:B->real^2->bool) (u:B->real^2->bool) (z:real^2)
    (h:real->real).
        FINITE J /\ ~(J = {}) /\
        (!a b. a <= b ==> h a <= h b) /\
        (!i. i IN J
             ==> rh_profile_fun (rh_profile_span (u i)) z =
                 h (rh_profile_fun (rh_profile_span (s i)) z))
        ==> rh_profile_fun (rh_profile_mask J u) z =
            h (rh_profile_fun (rh_profile_mask J s) z)`,
  ASM_SMT_TAC[RH_LABEL_REPR_MASK_EQ]);;

let RH_PROFILE_MASK_UNION_SPAN = prove
 (`!(J:B->bool) (s:B->real^2->bool) (x:real^2->bool).
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\ FINITE x
        ==> rh_profile_mask J (\i. s i UNION x) =
            rh_profile_sup (rh_profile_mask J s) (rh_profile_span x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PROFILE_EXT THEN X_GEN_TAC `z:real^2` THEN
  REWRITE_TAC[RH_PROFILE_SUP_APPLY] THEN
  MP_TAC(ISPECL [`J:B->bool`; `s:B->real^2->bool`; `\i. (s:B->real^2->bool) i UNION x`;
                 `z:real^2`;
                 `\a. max a (rh_profile_fun (rh_profile_span (x:real^2->bool)) z)`]
    RH_PROFILE_MASK_TRANSFORM_APPLY) THEN
  ASM_SMT_TAC[RH_PROFILE_SPAN_UNION; RH_PROFILE_SUP_APPLY]);;

let RH_PROFILE_MASK_UNION = prove
 (`!(J:B->bool) (K:C->bool) (s:B->real^2->bool) (t:C->real^2->bool).
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_profile_mask (J CROSS K) (\p. s (FST p) UNION t (SND p)) =
            rh_profile_sup (rh_profile_mask J s) (rh_profile_mask K t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PROFILE_EXT THEN X_GEN_TAC `z:real^2` THEN
  REWRITE_TAC[RH_PROFILE_SUP_APPLY] THEN
  MP_TAC(ISPECL [`J:B->bool`; `s:B->real^2->bool`; `z:real^2`]
    RH_PROFILE_EXISTS_MASK_EQ) THEN
  MP_TAC(ISPECL [`K:C->bool`; `t:C->real^2->bool`; `z:real^2`]
    RH_PROFILE_EXISTS_MASK_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:C` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:B` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RH_LABEL_REPR_MASK_EQ; FINITE_CROSS; CROSS_EQ_EMPTY; EXISTS_PAIR_THM;
    FORALL_PAIR_THM; IN_CROSS] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`i0:B`; `j0:C`] THEN
    ASM_SIMP_TAC[RH_PROFILE_SPAN_UNION; RH_PROFILE_SUP_APPLY];
    MAP_EVERY X_GEN_TAC [`i:B`; `j:C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_PROFILE_SPAN_UNION; RH_PROFILE_SUP_APPLY] THEN
    ASM_SMT_TAC[RH_PROFILE_MASK_LE; rh_profile_le]]);;

let RH_PROFILE_MASK_IMAGE_SMUL = prove
 (`!(J:B->bool) (s:B->real^2->bool) a.
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\ &0 <= a
        ==> rh_profile_mask J (\i. IMAGE (\x. a % x) (s i)) =
            rh_profile_scale a (rh_profile_mask J s)`,
  ASM_SMT_TAC[RH_PROFILE_EXT; RH_PROFILE_SCALE_APPLY; RH_PROFILE_MASK_TRANSFORM_APPLY;
    RH_PROFILE_SPAN_IMAGE_SMUL; REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Every profile is a mask, and becomes a span after adding a span.          *)
(* ------------------------------------------------------------------------- *)

let RH_PROFILE_EXISTS_MASK = prove
 (`!f:rh_profile.
        ?(J:num->bool) (s:num->real^2->bool).
            FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
            rh_profile_mask J s = f`,
  GEN_TAC THEN
  MP_TAC(ISPEC `rh_profile_to_pl f` RH_PL_HOMOG_EXISTS_CELL_INF_PRIME) THEN
  REWRITE_TAC[RH_PROFILE_TO_PL] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(real^2->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `S:(real^2->bool)->bool` FINITE_INDEX_NUMBERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `e:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!i. i IN J ==> rh_cell ((e:num->real^2->bool) i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(J:num->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_CLAUSES]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`J:num->bool`; `\i. rh_cell_vertices ((e:num->real^2->bool) i)`] THEN
  ASM_SIMP_TAC[RH_CELL_FINITE_VERTICES] THEN
  MATCH_MP_TAC RH_PROFILE_EXT THEN X_GEN_TAC `z:real^2` THEN
  SUBGOAL_THEN
   `rh_profile_fun f z =
    inf (IMAGE (\i. rh_pl_fun (rh_cell_support ((e:num->real^2->bool) i)) z) J)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_PROFILE_TO_PL_APPLY; RH_PL_INF_PRIME_APPLY; IMAGE_o; o_DEF];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_LABEL_REPR_MASK_EQ; RH_PROFILE_SPAN_VERTICES; RH_CELL_PROFILE_APPLY;
    INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let RH_PROFILE_EXISTS_ADD_SPAN = prove
 (`!f:rh_profile.
        ?s t:real^2->bool.
            FINITE s /\ FINITE t /\
            rh_profile_add f (rh_profile_span s) = rh_profile_span t`,
  GEN_TAC THEN
  MP_TAC(ISPEC `rh_profile_to_pl f` RH_PL_HOMOG_EXISTS_CVX_ADD_CELL) THEN
  REWRITE_TAC[RH_PROFILE_TO_PL] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `rh_pl_add (rh_profile_to_pl f) (rh_cell_support K)`
    RH_PL_CVX_EXISTS_CELL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PL_HOMOG_ADD; RH_PROFILE_TO_PL; RH_CELL_HOMOG_SUPPORT;
     RH_CELL_SUPPORT_NONNEG; rh_pl_le; RH_PL_ADD_APPLY; RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real^2->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`rh_cell_vertices (K:real^2->bool)`;
                        `rh_cell_vertices (L:real^2->bool)`] THEN
  ASM_SMT_TAC[RH_CELL_FINITE_VERTICES; RH_PROFILE_SPAN_VERTICES; RH_PROFILE_EXT;
    RH_PROFILE_ADD_APPLY; RH_CELL_PROFILE_APPLY; RH_PROFILE_TO_PL_APPLY; RH_PL_ADD_APPLY]);;
