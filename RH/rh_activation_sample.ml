(* ========================================================================= *)
(* Evaluating pressures with the arithmetic prices. The cold evaluation of   *)
(* a cold price H through i : K -> A on the global integers, and the         *)
(* evaluation by a thermal sample of H above a finite place v on the local   *)
(* integers of v and on the global integers.                                 *)
(*                                                                           *)
(*   rh_cold_price_global a H k i     the cold evaluation, global integers   *)
(*   rh_cold_price_sample_at_whole i av price                                *)
(*                                    the sample evaluation, local integers  *)
(*   rh_cold_price_sample_pricing k P i av price                             *)
(*                                    the sample evaluation, global integers *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_pricing.ml,                                 *)
(* Tensor/rh_price_product_formula.ml, RH/rh_activation_low_local.ml).       *)
(*  - The field A is a ring a:A ring and the cold price H its value function *)
(*    (rh_cold_price a H, assumed where used). The number field K is a ring  *)
(*    k:B ring as in Tensor/rh_price_product_formula.ml (number_field k in   *)
(*    the users), the map from K to A is i:B->A with ring_homomorphism (k,a) *)
(*    i, and a finite place v is P IN tr_arith_fin_place k. A sample is its  *)
(*    data, the absolute value av and the plane price price, with            *)
(*    rh_cold_price_sample a H k i t P av price. Pricings are triples        *)
(*    (v,price,map) with rh_pricing.                                         *)
(*  - K = Q: the global integers O_K are the integers, the ring integer_ring *)
(*    on int, as for the signals of low signals                              *)
(*    (RH/rh_comparison_low_signal.ml) and of the sensors built from them.   *)
(*    So rh_cold_price_global and rh_cold_price_sample_pricing are pricings  *)
(*    with coefficients integer_ring, and the map from O_K to K is           *)
(*    ring_of_int k (the image of the integers in k). The number field k     *)
(*    itself stays general, as in Tensor/rh_price_product_formula.ml (users  *)
(*    choose a model of Q, e.g. subfield_generated complex_ring {}).         *)
(*  - The local integers at v are the subring tr_arith_fin_place_whole k P   *)
(*    of k, and the map of rh_cold_price_sample_at_whole is i itself (the    *)
(*    inclusion is the identity); the map into them is                       *)
(*    tr_arith_fin_place_to_whole k P (the identity).                        *)
(*  - &0 <= t is a hypothesis of the validity theorems                       *)
(*    RH_COLD_PRICE_SAMPLE_AT_WHOLE and RH_COLD_PRICE_SAMPLE_PRICING.        *)
(* The validity of the three constructions is RH_COLD_PRICE_GLOBAL,          *)
(* RH_COLD_PRICE_SAMPLE_AT_WHOLE and RH_COLD_PRICE_SAMPLE_PRICING; the       *)
(* components of the pricings are given by the _APPLY theorems.              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_local.ml";;
needs "Tensor/rh_price_product_formula.ml";;
needs "RH/rh_pressure_bose_pricing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cold evaluation on the global integers.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_cold_price_global = new_definition
 `rh_cold_price_global (a:A ring) (H:plane_price)
                       (k:B ring) (i:B->A) =
    rh_pricing_comp (rh_cold_price_pricing a H) (\n:int. i (ring_of_int k n))`;;

let RH_COLD_PRICE_GLOBAL = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A).
        rh_cold_price a H /\ ring_homomorphism (k,a) i
        ==> rh_pricing integer_ring a (rh_cold_price_global a H k i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_cold_price_global] THEN
  MATCH_MP_TAC RH_PRICING_COMP THEN EXISTS_TAC `a:A ring` THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_PRICING] THEN
  SUBGOAL_THEN `(\n:int. (i:B->A) (ring_of_int (k:B ring) n)) = i o ring_of_int k`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let RH_COLD_PRICE_GLOBAL_APPLY = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A).
        rh_pricing_v (rh_cold_price_global a H k i) = rh_triv_av a /\
        rh_pricing_price (rh_cold_price_global a H k i) = H /\
        rh_pricing_map (rh_cold_price_global a H k i) =
        (\n. i (ring_of_int k n))`,
  REWRITE_TAC[rh_cold_price_global; RH_PRICING_COMP_APPLY;
              RH_COLD_PRICE_PRICING_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* Sample evaluation on the local integers.                                  *)
(* ------------------------------------------------------------------------- *)

let rh_cold_price_sample_at_whole = new_definition
 `rh_cold_price_sample_at_whole (i:B->A) (av:A->real)
     (price:plane_price) =
    (av,price,i)`;;

let RH_COLD_PRICE_SAMPLE_AT_WHOLE = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A)
    t P (av:A->real) (price:plane_price).
        number_field k /\ P IN tr_arith_fin_place k /\
        ring_homomorphism (k,a) i /\
        rh_cold_price_sample a H k i t P av price /\ &0 <= t
        ==> rh_pricing (tr_arith_fin_place_whole k P) a
                       (rh_cold_price_sample_at_whole i av price)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cold_price_sample] THEN
  ASM_SMT_TAC[rh_pricing; rh_cold_price_sample_at_whole; rh_pricing_v;
    rh_pricing_price; rh_pricing_map; tr_arith_fin_place_whole;
    RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
    RING_CARRIER_SUBRING_GENERATED_SUBSET; RPOW_1_LE;
    TR_ARITH_FIN_PLACE_ABV_WHOLE_LE_ONE; ABSOLUTE_VALUE_POS;
    TR_ARITH_FIN_PLACE_ABV]);;

let RH_COLD_PRICE_SAMPLE_AT_WHOLE_APPLY = prove
 (`!(i:B->A) (av:A->real) (price:plane_price).
        rh_pricing_v (rh_cold_price_sample_at_whole i av price) = av /\
        rh_pricing_price (rh_cold_price_sample_at_whole i av price) = price /\
        rh_pricing_map (rh_cold_price_sample_at_whole i av price) = i`,
  REWRITE_TAC[rh_cold_price_sample_at_whole; rh_pricing_v; rh_pricing_price;
              rh_pricing_map]);;

(* ------------------------------------------------------------------------- *)
(* Sample evaluation on the global integers.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_cold_price_sample_pricing = new_definition
 `rh_cold_price_sample_pricing (k:B ring) (P:B->bool) (i:B->A) (av:A->real)
     (price:plane_price) =
    rh_pricing_comp (rh_cold_price_sample_at_whole i av price)
      (\n:int. tr_arith_fin_place_to_whole k P (ring_of_int k n))`;;

let RH_COLD_PRICE_SAMPLE_PRICING = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A)
    t P (av:A->real) (price:plane_price).
        number_field k /\ P IN tr_arith_fin_place k /\
        ring_homomorphism (k,a) i /\
        rh_cold_price_sample a H k i t P av price /\ &0 <= t
        ==> rh_pricing integer_ring a
                       (rh_cold_price_sample_pricing k P i av price)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_cold_price_sample_pricing] THEN
  MATCH_MP_TAC RH_PRICING_COMP THEN
  EXISTS_TAC `tr_arith_fin_place_whole (k:B ring) P` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_SAMPLE_AT_WHOLE];
    REWRITE_TAC[tr_arith_fin_place_to_whole; ETA_AX] THEN
    ASM_SMT_TAC[tr_arith_fin_place_whole; RING_OF_INT_SUBRING_GENERATED;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT]]);;

let RH_COLD_PRICE_SAMPLE_PRICING_APPLY = prove
 (`!(k:B ring) P (i:B->A) (av:A->real)
    (price:plane_price).
        rh_pricing_v (rh_cold_price_sample_pricing k P i av price) = av /\
        rh_pricing_price (rh_cold_price_sample_pricing k P i av price) =
        price /\
        rh_pricing_map (rh_cold_price_sample_pricing k P i av price) =
        (\n. i (ring_of_int k n))`,
  REWRITE_TAC[rh_cold_price_sample_pricing; RH_PRICING_COMP_APPLY;
              RH_COLD_PRICE_SAMPLE_AT_WHOLE_APPLY;
              tr_arith_fin_place_to_whole]);;
