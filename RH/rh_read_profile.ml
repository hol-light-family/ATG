(* ========================================================================= *)
(* Finite-read profiles, the nonnegative positively homogeneous PL functions *)
(* on the plane of momenta (the directional depth requested in a read), with *)
(* their pointwise lattice operations, sums and scalings.                    *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_pl_basic.ml, RH/rh_pressure_pl_cvx.ml).          *)
(*  - The profiles are the type rh_profile, in bijection with the PL         *)
(*    functions f with rh_pl_homog f and rh_pl_le rh_pl_zero f:              *)
(*    rh_profile_to_pl is the PL function of a profile and rh_profile_mk is  *)
(*    the constructor (meaningful on such f). Validity is in the type, as    *)
(*    for pl and momentum.                                                   *)
(*  - A profile as a function is rh_profile_fun f =                          *)
(*    rh_pl_fun (rh_profile_to_pl f) (RH_PROFILE_TO_PL_APPLY).               *)
(*  - Zero, max, min, sum and the order are rh_profile_zero, rh_profile_sup, *)
(*    rh_profile_inf, rh_profile_add and rh_profile_le (pointwise); the      *)
(*    scaling is rh_profile_scale (negative scales act as 0). The minimum of *)
(*    a family is rh_profile_finset_inf over a FINITE nonempty set of any    *)
(*    type. The laws of a distributive lattice with least element follow     *)
(*    from the apply lemmas and RH_PROFILE_EXT.                              *)
(*  - Continuity (RH_PROFILE_CONTINUOUS) is                                  *)
(*    continuous_map (euclidean,euclideanreal), as in RH_PL_CONTINUOUS.      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 34 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_cvx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of profiles.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_PROFILE_EXISTS = prove
 (`?f:pl. rh_pl_homog f /\ rh_pl_le rh_pl_zero f`,
  EXISTS_TAC `rh_pl_zero` THEN
  REWRITE_TAC[RH_PL_HOMOG_ZERO; rh_pl_le; REAL_LE_REFL]);;

let RH_PROFILE_TYBIJ = new_type_definition "rh_profile"
  ("rh_profile_mk","rh_profile_to_pl") RH_PROFILE_EXISTS;;

let RH_PROFILE_TO_PL = prove
 (`!f:rh_profile.
        rh_pl_homog (rh_profile_to_pl f) /\
        rh_pl_le rh_pl_zero (rh_profile_to_pl f)`,
  MESON_TAC[RH_PROFILE_TYBIJ]);;

let RH_PROFILE_MK_TO_PL = prove
 (`!g:pl. rh_pl_homog g /\ rh_pl_le rh_pl_zero g
          ==> rh_profile_to_pl (rh_profile_mk g) = g`,
  MESON_TAC[RH_PROFILE_TYBIJ]);;

let RH_PROFILE_TO_PL_INJECTIVE = prove
 (`!f g:rh_profile. rh_profile_to_pl f = rh_profile_to_pl g ==> f = g`,
  MESON_TAC[RH_PROFILE_TYBIJ]);;

let rh_profile_fun = new_definition
 `rh_profile_fun (f:rh_profile) = rh_pl_fun (rh_profile_to_pl f)`;;

let RH_PROFILE_TO_PL_APPLY = prove
 (`!(f:rh_profile) P. rh_pl_fun (rh_profile_to_pl f) P = rh_profile_fun f P`,
  REWRITE_TAC[rh_profile_fun]);;

let RH_PROFILE_EXT = prove
 (`!f g:rh_profile. (!P. rh_profile_fun f P = rh_profile_fun g P) ==> f = g`,
  REWRITE_TAC[rh_profile_fun] THEN ASM_SMT_TAC[RH_PROFILE_TO_PL_INJECTIVE;
    RH_PL_EXT]);;

let RH_PROFILE_CONTINUOUS = prove
 (`!f:rh_profile. continuous_map (euclidean,euclideanreal) (rh_profile_fun f)`,
  REWRITE_TAC[rh_profile_fun; RH_PL_CONTINUOUS]);;

let RH_PROFILE_APPLY_NONNEG = prove
 (`!(f:rh_profile) P. &0 <= rh_profile_fun f P`,
  ASM_SMT_TAC[RH_PROFILE_TO_PL; rh_pl_le; RH_PL_ZERO_APPLY; rh_profile_fun]);;

let RH_PROFILE_APPLY_SMUL = prove
 (`!(f:rh_profile) a P.
        &0 <= a ==> rh_profile_fun f (a % P) = a * rh_profile_fun f P`,
  ASM_SMT_TAC[rh_profile_fun; RH_PROFILE_TO_PL; rh_pl_homog]);;

(* ------------------------------------------------------------------------- *)
(* Zero, order and lattice operations.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_profile_zero = new_definition
 `rh_profile_zero = rh_profile_mk rh_pl_zero`;;

let rh_profile_le = new_definition
 `rh_profile_le (f:rh_profile) (g:rh_profile) <=>
    !P. rh_profile_fun f P <= rh_profile_fun g P`;;

let rh_profile_sup = new_definition
 `rh_profile_sup (f:rh_profile) (g:rh_profile) =
    rh_profile_mk (rh_pl_sup (rh_profile_to_pl f) (rh_profile_to_pl g))`;;

let rh_profile_inf = new_definition
 `rh_profile_inf (f:rh_profile) (g:rh_profile) =
    rh_profile_mk (rh_pl_inf (rh_profile_to_pl f) (rh_profile_to_pl g))`;;

let rh_profile_add = new_definition
 `rh_profile_add (f:rh_profile) (g:rh_profile) =
    rh_profile_mk (rh_pl_add (rh_profile_to_pl f) (rh_profile_to_pl g))`;;

let rh_profile_scale = new_definition
 `rh_profile_scale (a:real) (f:rh_profile) =
    rh_profile_mk (rh_pl_smul (max a (&0)) (rh_profile_to_pl f))`;;

let rh_profile_finset_inf = new_definition
 `rh_profile_finset_inf (s:I->bool) (Fp:I->rh_profile) =
    rh_profile_mk (rh_pl_finset_inf s (\i. rh_profile_to_pl (Fp i)))`;;

let RH_PROFILE_TO_PL_ZERO = prove
 (`rh_profile_to_pl rh_profile_zero = rh_pl_zero`,
  REWRITE_TAC[rh_profile_zero] THEN MATCH_MP_TAC RH_PROFILE_MK_TO_PL THEN
  REWRITE_TAC[RH_PL_HOMOG_ZERO; rh_pl_le; REAL_LE_REFL]);;

let RH_PROFILE_ZERO_APPLY = prove
 (`!P. rh_profile_fun rh_profile_zero P = &0`,
  REWRITE_TAC[rh_profile_fun; RH_PROFILE_TO_PL_ZERO; RH_PL_ZERO_APPLY]);;

let RH_PROFILE_ZERO_LE = prove
 (`!f:rh_profile. rh_profile_le rh_profile_zero f`,
  REWRITE_TAC[rh_profile_le; RH_PROFILE_ZERO_APPLY; RH_PROFILE_APPLY_NONNEG]);;

let RH_PROFILE_NONNEG_LEMMA = prove
 (`!f:rh_profile P. &0 <= rh_pl_fun (rh_profile_to_pl f) P`,
  REWRITE_TAC[GSYM rh_profile_fun; RH_PROFILE_APPLY_NONNEG]);;

let RH_PROFILE_TO_PL_SUP = prove
 (`!f g:rh_profile.
        rh_profile_to_pl (rh_profile_sup f g) =
        rh_pl_sup (rh_profile_to_pl f) (rh_profile_to_pl g)`,
  ASM_SIMP_TAC[rh_profile_sup; RH_PROFILE_MK_TO_PL; RH_PL_HOMOG_SUP;
    RH_PROFILE_TO_PL; rh_pl_le; RH_PL_ZERO_APPLY; RH_PL_SUP_APPLY; REAL_LE_MAX;
    RH_PROFILE_NONNEG_LEMMA]);;

let RH_PROFILE_TO_PL_INF = prove
 (`!f g:rh_profile.
        rh_profile_to_pl (rh_profile_inf f g) =
        rh_pl_inf (rh_profile_to_pl f) (rh_profile_to_pl g)`,
  ASM_SIMP_TAC[rh_profile_inf; RH_PROFILE_MK_TO_PL; RH_PL_HOMOG_INF;
    RH_PROFILE_TO_PL; rh_pl_le; RH_PL_ZERO_APPLY; RH_PL_INF_APPLY; REAL_LE_MIN;
    RH_PROFILE_NONNEG_LEMMA]);;

let RH_PROFILE_SUP_APPLY = prove
 (`!(f:rh_profile) g P.
        rh_profile_fun (rh_profile_sup f g) P =
        max (rh_profile_fun f P) (rh_profile_fun g P)`,
  REWRITE_TAC[rh_profile_fun; RH_PROFILE_TO_PL_SUP; RH_PL_SUP_APPLY]);;

let RH_PROFILE_INF_APPLY = prove
 (`!(f:rh_profile) g P.
        rh_profile_fun (rh_profile_inf f g) P =
        min (rh_profile_fun f P) (rh_profile_fun g P)`,
  REWRITE_TAC[rh_profile_fun; RH_PROFILE_TO_PL_INF; RH_PL_INF_APPLY]);;

let RH_PROFILE_FINSET_INF_APPLY = prove
 (`!(s:I->bool) (Fp:I->rh_profile) P.
        FINITE s /\ ~(s = {})
        ==> rh_profile_fun (rh_profile_finset_inf s Fp) P =
            inf (IMAGE (\i. rh_profile_fun (Fp i) P) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_profile_to_pl (rh_profile_finset_inf s (Fp:I->rh_profile)) =
    rh_pl_finset_inf s (\i. rh_profile_to_pl (Fp i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_profile_finset_inf; RH_PROFILE_MK_TO_PL;
      RH_PL_HOMOG_INF_PRIME; RH_PROFILE_TO_PL; rh_pl_le; RH_PL_ZERO_APPLY;
      RH_PL_INF_PRIME_APPLY; REAL_LE_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
      FORALL_IN_IMAGE; RH_PROFILE_NONNEG_LEMMA];
    ASM_SIMP_TAC[rh_profile_fun; RH_PL_INF_PRIME_APPLY]]);;

(* ------------------------------------------------------------------------- *)
(* Sums and scalings.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_PROFILE_TO_PL_ADD = prove
 (`!f g:rh_profile.
        rh_profile_to_pl (rh_profile_add f g) =
        rh_pl_add (rh_profile_to_pl f) (rh_profile_to_pl g)`,
  ASM_SIMP_TAC[rh_profile_add; RH_PROFILE_MK_TO_PL; RH_PL_HOMOG_ADD;
    RH_PROFILE_TO_PL; rh_pl_le; RH_PL_ZERO_APPLY; RH_PL_ADD_APPLY; REAL_LE_ADD;
    RH_PROFILE_NONNEG_LEMMA]);;

let RH_PROFILE_ADD_APPLY = prove
 (`!(f:rh_profile) g P.
        rh_profile_fun (rh_profile_add f g) P =
        rh_profile_fun f P + rh_profile_fun g P`,
  REWRITE_TAC[rh_profile_fun; RH_PROFILE_TO_PL_ADD; RH_PL_ADD_APPLY]);;

let RH_PROFILE_TO_PL_SCALE = prove
 (`!(f:rh_profile) a.
        rh_profile_to_pl (rh_profile_scale a f) =
        rh_pl_smul (max a (&0)) (rh_profile_to_pl f)`,
  ASM_SMT_TAC[rh_profile_scale; RH_PROFILE_MK_TO_PL; RH_PL_HOMOG_SMUL;
    RH_PROFILE_TO_PL; rh_pl_le; RH_PL_ZERO_APPLY; RH_PL_SMUL_APPLY;
    REAL_LE_MUL]);;

let RH_PROFILE_SCALE_APPLY = prove
 (`!(f:rh_profile) a P.
        &0 <= a ==> rh_profile_fun (rh_profile_scale a f) P =
                    a * rh_profile_fun f P`,
  ASM_SMT_TAC[rh_profile_fun; RH_PROFILE_TO_PL_SCALE; RH_PL_SMUL_APPLY]);;

let RH_PROFILE_SCALE_ONE = prove
 (`!f:rh_profile. rh_profile_scale (&1) f = f`,
  ASM_SMT_TAC[RH_PROFILE_EXT; RH_PROFILE_SCALE_APPLY]);;

let RH_PROFILE_SCALE_ZERO = prove
 (`!f:rh_profile. rh_profile_scale (&0) f = rh_profile_zero`,
  ASM_SMT_TAC[RH_PROFILE_EXT; RH_PROFILE_SCALE_APPLY; RH_PROFILE_ZERO_APPLY]);;
