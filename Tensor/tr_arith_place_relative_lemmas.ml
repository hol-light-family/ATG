(* ========================================================================= *)
(* The places of an extension above a place of a subfield: finitely many     *)
(* and at least one.                                                         *)
(*                                                                           *)
(* Conventions: see the header of Tensor/tr_arith_place_defs.ml. For number  *)
(* fields k, l and h with ring_homomorphism(k,l) h:                          *)
(*                                                                           *)
(*   tr_arith_place_above k l h v     = the places w of l with               *)
(*                                      tr_arith_place_comap k h w = v       *)
(*   tr_arith_fin_place_above k l h P = the finite places Q of l with        *)
(*                                      tr_arith_fin_place_comap k h Q = P   *)
(*                                                                           *)
(* Both sets are finite and not empty: TR_ARITH_PLACE_ABOVE_FINITE,          *)
(* TR_ARITH_PLACE_ABOVE_NONEMPTY and the FIN forms                           *)
(* TR_ARITH_FIN_PLACE_ABOVE_FINITE, TR_ARITH_FIN_PLACE_ABOVE_NONEMPTY. They  *)
(* correspond by the set equation TR_ARITH_FIN_PLACE_ABOVE_EQUIV with the    *)
(* injective INR (sums transfer by SUM_IMAGE).                               *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/tr_arith_place_product.ml";;
needs "Tensor/tr_arith_place_relative.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_arith_place_above = new_definition
 `tr_arith_place_above (k:A ring) (l:B ring) (h:A->B) v =
        {w | w IN tr_arith_place l /\ tr_arith_place_comap k h w = v}`;;

let tr_arith_fin_place_above = new_definition
 `tr_arith_fin_place_above (k:A ring) (l:B ring) (h:A->B) P =
        {Q | Q IN tr_arith_fin_place l /\ tr_arith_fin_place_comap k h Q = P}`;;

let TR_ARITH_PLACE_ABOVE_FINITE = prove
 (`!(k:A ring) (l:B ring) h v.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> FINITE(tr_arith_place_above k l h v)`,
  SIMP_TAC[tr_arith_place_above; TR_ARITH_PLACE_FINITE_COMAP]);;

let TR_ARITH_PLACE_ABOVE_NONEMPTY = prove
 (`!(k:A ring) (l:B ring) h v.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        v IN tr_arith_place k
        ==> ~(tr_arith_place_above k l h v = {})`,
  REWRITE_TAC[tr_arith_place_above; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  SMT_TAC[TR_ARITH_PLACE_COMAP_SURJECTIVE]);;

let TR_ARITH_FIN_PLACE_ABOVE_EQUIV = prove
 (`!(k:A ring) (l:B ring) h P.
        tr_arith_place_above k l h (INR P) =
        IMAGE INR (tr_arith_fin_place_above k l h P)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[tr_arith_place_above; tr_arith_fin_place_above;
              IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_ARITH_IN_PLACE; tr_arith_place_comap]);;

let TR_ARITH_FIN_PLACE_ABOVE_FINITE = prove
 (`!(k:A ring) (l:B ring) h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> FINITE(tr_arith_fin_place_above k l h P)`,
  ASM_SMT_TAC[TR_ARITH_PLACE_ABOVE_FINITE; TR_ARITH_FIN_PLACE_ABOVE_EQUIV;
    FINITE_IMAGE_INJ_EQ]);;

let TR_ARITH_FIN_PLACE_ABOVE_NONEMPTY = prove
 (`!(k:A ring) (l:B ring) h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        P IN tr_arith_fin_place k
        ==> ~(tr_arith_fin_place_above k l h P = {})`,
  ASM_SMT_TAC[TR_ARITH_PLACE_ABOVE_NONEMPTY; TR_ARITH_FIN_PLACE_ABOVE_EQUIV;
    TR_ARITH_FIN_PLACE_PLACE_EQ; IMAGE_EQ_EMPTY]);;
