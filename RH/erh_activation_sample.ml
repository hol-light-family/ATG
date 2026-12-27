(* ========================================================================= *)
(* Evaluating pressures with the arithmetic prices, at global and local      *)
(* integral coefficients (general number field K).                           *)
(*                                                                           *)
(* General version of RH/rh_activation_sample.ml, whose                      *)
(* rh_cold_price_global and rh_cold_price_sample_pricing have the integers   *)
(* (integer_ring) as the global integers.                                    *)
(*                                                                           *)
(*   erh_cold_price_global a H i      the cold evaluation, global integers   *)
(*   rh_cold_price_sample_at_whole i av price                                *)
(*                                    the sample evaluation, local integers  *)
(*                                    (of RH/rh_activation_sample.ml, with   *)
(*                                    RH_COLD_PRICE_SAMPLE_AT_WHOLE and its  *)
(*                                    _APPLY: already general)               *)
(*   erh_cold_price_sample_pricing k P i av price                            *)
(*                                    the sample evaluation, global integers *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_pricing.ml,                                 *)
(* Tensor/rh_price_product_formula.ml, RH/rh_activation_low_local.ml,        *)
(* conventions of Tensor/tr_arith_place_defs.ml).                            *)
(*  - The field A of the cold price is a ring a:A ring and the cold price H  *)
(*    its value function (rh_cold_price a H). The number field K is k:B ring *)
(*    with number_field k; the map from K to A is i:B->A with                *)
(*    ring_homomorphism (k,a) i; a finite place v is P IN                    *)
(*    tr_arith_fin_place k. A sample is its data av, price with              *)
(*    rh_cold_price_sample a H k i t P av price. Pricings are triples with   *)
(*    rh_pricing.                                                            *)
(*  - The global integers O_K are the ring ring_of_integers k, a subring of  *)
(*    k on the same type B, so the inclusion of O_K in K is the identity and *)
(*    a pricing with coefficients O_K is a triple whose map has type B->A,   *)
(*    valid for rh_pricing (ring_of_integers k) a. Thus                      *)
(*    erh_cold_price_global a H i is the composition of the pricing of H     *)
(*    with i itself; k is not an argument of erh_cold_price_global (it       *)
(*    enters through the validity theorem ERH_COLD_PRICE_GLOBAL).            *)
(*  - The local integers at v are the subring tr_arith_fin_place_whole k P   *)
(*    of k and the map into them is tr_arith_fin_place_to_whole k P (the     *)
(*    identity); erh_cold_price_sample_pricing is the composition of         *)
(*    rh_cold_price_sample_at_whole with it.                                 *)
(*  - &0 <= t is a hypothesis of the validity theorem                        *)
(*    ERH_COLD_PRICE_SAMPLE_PRICING (as of RH_COLD_PRICE_SAMPLE_AT_WHOLE).   *)
(* The validity of the constructions is ERH_COLD_PRICE_GLOBAL and            *)
(* ERH_COLD_PRICE_SAMPLE_PRICING; the components of the pricings are given   *)
(* by the _APPLY theorems.                                                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_local.ml";;
needs "Tensor/rh_price_product_formula.ml";;
needs "RH/rh_pressure_bose_pricing.ml";;
needs "RH/rh_activation_sample.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cold evaluation on the global integers.                                   *)
(* ------------------------------------------------------------------------- *)

let erh_cold_price_global = new_definition
 `erh_cold_price_global (a:A ring) (H:plane_price)
                        (i:B->A) =
    rh_pricing_comp (rh_cold_price_pricing a H) i`;;

let ERH_COLD_PRICE_GLOBAL = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A).
        rh_cold_price a H /\ number_field k /\ ring_homomorphism (k,a) i
        ==> rh_pricing (ring_of_integers k) a (erh_cold_price_global a H i)`,
  ASM_SMT_TAC[erh_cold_price_global; RH_PRICING_COMP; RH_COLD_PRICE_PRICING;
    ring_of_integers; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]);;

let ERH_COLD_PRICE_GLOBAL_APPLY = prove
 (`!(a:A ring) (H:plane_price) (i:B->A).
        rh_pricing_v (erh_cold_price_global a H i) = rh_triv_av a /\
        rh_pricing_price (erh_cold_price_global a H i) = H /\
        rh_pricing_map (erh_cold_price_global a H i) = i`,
  REWRITE_TAC[erh_cold_price_global; RH_PRICING_COMP_APPLY;
              RH_COLD_PRICE_PRICING_APPLY; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Sample evaluation on the global integers.                                 *)
(* ------------------------------------------------------------------------- *)

let erh_cold_price_sample_pricing = new_definition
 `erh_cold_price_sample_pricing (k:B ring) (P:B->bool) (i:B->A)
     (av:A->real) (price:plane_price) =
    rh_pricing_comp (rh_cold_price_sample_at_whole i av price)
                    (tr_arith_fin_place_to_whole k P)`;;

let ERH_COLD_PRICE_SAMPLE_PRICING = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A)
    t P (av:A->real) (price:plane_price).
        number_field k /\ P IN tr_arith_fin_place k /\
        ring_homomorphism (k,a) i /\
        rh_cold_price_sample a H k i t P av price /\ &0 <= t
        ==> rh_pricing (ring_of_integers k) a
                       (erh_cold_price_sample_pricing k P i av price)`,
  ASM_SMT_TAC[erh_cold_price_sample_pricing; RH_PRICING_COMP;
    RH_COLD_PRICE_SAMPLE_AT_WHOLE; TR_ARITH_FIN_PLACE_TO_WHOLE]);;

let ERH_COLD_PRICE_SAMPLE_PRICING_APPLY = prove
 (`!(k:B ring) P (i:B->A) (av:A->real)
    (price:plane_price).
        rh_pricing_v (erh_cold_price_sample_pricing k P i av price) = av /\
        rh_pricing_price (erh_cold_price_sample_pricing k P i av price) =
        price /\
        rh_pricing_map (erh_cold_price_sample_pricing k P i av price) = i`,
  REWRITE_TAC[erh_cold_price_sample_pricing; RH_PRICING_COMP_APPLY;
              RH_COLD_PRICE_SAMPLE_AT_WHOLE_APPLY;
              tr_arith_fin_place_to_whole; ETA_AX]);;
