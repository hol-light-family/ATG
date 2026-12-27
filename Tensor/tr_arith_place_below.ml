(* ========================================================================= *)
(* The finite places above a rational prime p: there is one                  *)
(* (TR_ARITH_P_PLACES_NONEMPTY), and their number is at most the degree of   *)
(* k over its prime subfield (TR_ARITH_CARD_P_PLACES_LE).                    *)
(*                                                                           *)
(* Conventions: see the header of Tensor/tr_arith_place_defs.ml.             *)
(*                                                                           *)
(* The set of these places is tr_arith_p_place k p of                        *)
(* Tensor/tr_arith_place_defs.ml: no new constant. Its finiteness is         *)
(* TR_ARITH_FIN_PLACE_FINITE_RES_PRIME of Tensor/tr_arith_place_value.ml.    *)
(*                                                                           *)
(* The primality of p is the hypothesis prime p. The proofs use              *)
(* TR_ARITH_FIN_PLACE_P_PLACE_EQ of Tensor/tr_arith_place_product.ml and     *)
(* NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q of ANT/prime_split.ml (the fundamental  *)
(* identity).                                                                *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_arith_place_product.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_ARITH_MEM_P_PLACES = prove
 (`!(k:A ring) p P.
        P IN tr_arith_p_place k p <=>
        P IN tr_arith_fin_place k /\ tr_arith_fin_place_res_prime k P = p`,
  REWRITE_TAC[tr_arith_p_place; IN_ELIM_THM]);;

let TR_ARITH_P_PLACES_NONEMPTY = prove
 (`!(k:A ring) p.
        number_field k /\ prime p ==> ~(tr_arith_p_place k p = {})`,
  SIMP_TAC[TR_ARITH_FIN_PLACE_P_PLACE_EQ; NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q]);;

let TR_ARITH_CARD_P_PLACES_LE = prove
 (`!(k:A ring) p.
        number_field k /\ prime p
        ==> CARD(tr_arith_p_place k p) <=
            extension_degree (subfield_generated k {},k) I`,
  SIMP_TAC[TR_ARITH_FIN_PLACE_P_PLACE_EQ; NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q]);;
