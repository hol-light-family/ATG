(* ========================================================================= *)
(* The predicate beal_sm_realizes_profile: the world value x of global       *)
(* integers realizes the profile f in the world W across the cut c at floor  *)
(* zero, that is, x is typed on the input sector, admits a tap at zero, and  *)
(* its reductions at the stages are supplied through the view of f.          *)
(*                                                                           *)
(*   beal_sm_realizes_profile k Z W c f x                                    *)
(*                              (x:beal_sm_iota->beal_pc_samples->K)         *)
(*     BEAL_SM_REALIZES_PROFILE_TYPED, _FLOOR, _HAS                          *)
(*                              its three conditions                         *)
(*                                                                           *)
(* Encoding (as beal_pc_world_has_tap_mod in                                 *)
(* Beal/beal_sector_tap_definitions.ml).                                     *)
(* - The scaled model is Z, its series beal_sm_series Z; k:K ring is the     *)
(*   number field; the integers are the carrier of ring_of_integers k. k is  *)
(*   an explicit argument, before Z (the order of                            *)
(*   beal_sm_scaled_model k v kappa Z).                                      *)
(* - A world value x of integers has the INFINITE value type K:              *)
(*   x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->K, with the            *)
(*   polymorphic beal_pc_world_typed and beal_pc_world_at.                   *)
(* - beal_sm_realizes_profile is the conjunction of the three conditions,    *)
(*   preceded by beal_pc_world (beal_sm_series Z) W and                      *)
(*   !z w. x z w IN ring_carrier (ring_of_integers k). So it is a NORMALIZED *)
(*   predicate, like a probe and like beal_pc_world_has_tap_mod: it implies  *)
(*   that W is a world of the series and that x is typed                     *)
(*   (BEAL_SM_REALIZES_PROFILE_WORLD, _VAL), and a statement with a          *)
(*   hypothesis beal_sm_realizes_profile needs neither. A statement that     *)
(*   CONCLUDES beal_sm_realizes_profile of a value that it builds            *)
(*   (BEAL_SM_REALIZES_PROFILE_CONST, _ZERO of                               *)
(*   Beal/beal_scaled_model_profile_closure.ml) has the world and the typing *)
(*   of that value among its hypotheses.                                     *)
(* - The tap at zero is at vec 0; the view at floor zero is beal_sm_view Z c *)
(*   Beal_shape_id (&0) f, a probe with the family of groups                 *)
(*   \z. ring_additive_group (beal_sm_r Z z)                                 *)
(*   (Beal/beal_profile_definitions.ml, BEAL_SM_VIEW_ID); the reduced value  *)
(*   is \z w. beal_sm_glob Z z (x z w), a value in the stage rings (typed    *)
(*   there when x is integral: BEAL_SM_GLOB).                                *)
(* The theorems: BEAL_SM_REALIZES_PROFILE_WORLD, _VAL (the normalization),   *)
(* _TYPED, _FLOOR, _HAS (the three conditions), all proved by unfolding;     *)
(* BEAL_SM_REALIZES_PROFILE_GLOB (the reduced value is a value in the stage  *)
(* rings: the typing that the condition _HAS uses).                          *)
(* Inputs: Beal/beal_profile_definitions.ml (beal_sm_view; through it the    *)
(* series, Beal/beal_cut.ml and the public constants of the probe            *)
(* calculus), Beal/beal_profile_band.ml (not used here: the files above      *)
(* apply the predicate to band profiles).                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_definitions.ml";;
needs "Beal/beal_profile_band.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The realization of a profile.                                             *)
(* ------------------------------------------------------------------------- *)

(* The value x realizes the profile f in the world W across the cut c at     *)
(* floor zero. It is typed on the input sector and admits a tap at zero.     *)
let beal_sm_realizes_profile = new_definition
 `beal_sm_realizes_profile (k:K ring) (Z:beal_sm)
                           (W:beal_sm_world) (c:beal_cut)
                           (f:real->real)
                           (x:beal_sm_iota->beal_sm_samples->K)
    <=>
    beal_pc_world (beal_sm_series Z) W /\
    (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
    beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
    beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
    beal_pc_world_has W (beal_sm_view Z c Beal_shape_id (&0) f)
                        (\z w. beal_sm_glob Z z (x z w))`;;

(* the normalization: W is a world of the series, x is integral *)
let BEAL_SM_REALIZES_PROFILE_WORLD = prove
 (`!(k:K ring) (Z:beal_sm) W c f x.
        beal_sm_realizes_profile k Z W c f x
        ==> beal_pc_world (beal_sm_series Z) W`,
  SIMP_TAC[beal_sm_realizes_profile]);;

let BEAL_SM_REALIZES_PROFILE_VAL = prove
 (`!(k:K ring) (Z:beal_sm) W c f x.
        beal_sm_realizes_profile k Z W c f x
        ==> !z w. x z w IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_sm_realizes_profile]);;

let BEAL_SM_REALIZES_PROFILE_TYPED = prove
 (`!(k:K ring) (Z:beal_sm) W c f x.
        beal_sm_realizes_profile k Z W c f x
        ==> beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x`,
  SIMP_TAC[beal_sm_realizes_profile]);;

let BEAL_SM_REALIZES_PROFILE_FLOOR = prove
 (`!(k:K ring) (Z:beal_sm) W c f x.
        beal_sm_realizes_profile k Z W c f x
        ==> beal_pc_world_at (beal_sm_series Z) W (vec 0) x`,
  SIMP_TAC[beal_sm_realizes_profile]);;

let BEAL_SM_REALIZES_PROFILE_HAS = prove
 (`!(k:K ring) (Z:beal_sm) W c f x.
        beal_sm_realizes_profile k Z W c f x
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id (&0) f)
                                (\z w. beal_sm_glob Z z (x z w))`,
  SIMP_TAC[beal_sm_realizes_profile]);;

(* the reduced value of an integral world value is a value in the stage      *)
(* rings                                                                     *)
let BEAL_SM_REALIZES_PROFILE_GLOB = prove
 (`!(k:K ring) v kappa (Z:beal_sm)
    (x:beal_sm_iota->beal_sm_samples->K).
        beal_sm_scaled_model k v kappa Z /\
        (!z w. x z w IN ring_carrier (ring_of_integers k))
        ==> beal_pc_val (\z. ring_carrier (beal_sm_r Z z))
                        (\z w. beal_sm_glob Z z (x z w))`,
  REWRITE_TAC[beal_pc_val] THEN MESON_TAC[BEAL_SM_GLOB_IN]);;

type_invention_error := false;;
