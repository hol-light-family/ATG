(* ========================================================================= *)
(* Support file of the measurement calculus: congruence of the pullback of   *)
(* Beal/beal_cone_body.ml in the assignment map. A map from Y to X is a      *)
(* function g:idx->idx of which only the values on Y matter; two terms for   *)
(* the same map (a composition, a projection of codes, a lambda) agree on Y  *)
(* but need not be equal as HOL functions. The equality of the pullbacks is  *)
(* given by this lemma.                                                      *)
(*                                                                           *)
(*   BEAL_CONE_BODY_COMAP_CONGR   the pullback of a body depends on the map  *)
(*                                on the carrier Y only                      *)
(*   BEAL_CONE_LEG_GEN_REINDEX    a generating family of a leg may be        *)
(*                                reindexed (to move its index set to idx)   *)
(* (The congruence of taps in the tapped function is                         *)
(* BEAL_CONE_BODY_TAP_CONGR of Beal/beal_cone_tap.ml and                     *)
(* BEAL_CONE_PROOF_TAPS_CONGR of Beal/beal_cone_hold.ml.)                    *)
(*                                                                           *)
(* Inputs: Beal/beal_cone_leg.ml, Beal/beal_cone_body.ml (definitions only). *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_leg.ml";;
needs "Beal/beal_cone_body.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CONE_BODY_COMAP_CONGR = prove
 (`!(L:beal_pm) X Y b f g.
        (!y. y IN Y ==> f y = g y)
        ==> beal_cone_body_comap L X Y b f = beal_cone_body_comap L X Y b g`,
  ASM_SIMP_TAC[beal_cone_body_comap; beal_cone_body_of_fam; beal_cone_fam_sim;
    beal_cone_fam_comap; beal_cone_fam_coeff;
    beal_cone_fam_lay; beal_cone_fam_idx]);;

(* A generating family may be reindexed: generation depends only on the set  *)
(* of the generators. For moving an index set of any type to idx (the index  *)
(* sets of families placed at a site are sets of idx): take J' = IMAGE h J   *)
(* for h injective on J and f' j = f (the preimage of j).                    *)
let BEAL_CONE_LEG_GEN_REINDEX = prove
 (`!(L:beal_pm) X M (J:B->bool) (J':C->bool) f f'.
        beal_cone_leg_gen L X M J f /\
        (!i. i IN J ==> ?j. j IN J' /\ f' j = f i) /\
        (!j. j IN J' ==> ?i. i IN J /\ f i = f' j)
        ==> beal_cone_leg_gen L X M J' f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg_gen] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

type_invention_error := false;;
