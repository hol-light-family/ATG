(* ========================================================================= *)
(* The twist statement (the twist theorem of the ERH paper),                 *)
(* RH_REFLECTION_MIRROR_TWIST_STATEMENT: the twist price                     *)
(* (rh_reflection_mirror_twist_twist_price k p S of                          *)
(* RH/rh_reflection_mirror_twist_limit.ml) satisfies the twist price laws    *)
(* (core laws and the wire witness) and the limit formula on diagonals.      *)
(*                                                                           *)
(* Encoding: RH_REFLECTION_MIRROR_TWIST_STATEMENT states the twist statement *)
(* itself (no constant names it; the encoding is set out in the head of      *)
(* RH/rh_reflection_mirror_twist_spec.ml), for all coefficient types A and   *)
(* index types B. No law is a hypothesis: the capacity bound is the theorem  *)
(* RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS, cited where it is used, *)
(* in RH_REFLECTION_MIRROR_TWIST_WIRE_PRICE                                  *)
(* (RH/rh_reflection_mirror_twist_wire.ml); that the price has rates and     *)
(* the copy law are cited where they are used, in                            *)
(* RH/rh_reflection_mirror_twist_tag_price.ml.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_spec.ml";;
needs "RH/rh_reflection_mirror_capacity_spec.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "Tensor/rh_tensor_rate_copy_law.ml";;
needs "RH/rh_reflection_mirror_twist_wire.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_TWIST_STATEMENT = prove
 (`!(k:A ring) (S:real^2->bool) (p:(real^2)layout#(idx->A)->real).
        field k /\ FINITE (ring_carrier k) /\
        rh_reflection_mirror_controls S /\
        tr_schanuel_tensor_price_is_price k p /\
        (!x y. tr_schanuel_tensor_price_price_d k p x y = dist(x,y))
        ==> ?t:(real^2+real^2)layout#(idx->A)->real.
              rh_reflection_mirror_twist_laws k p S t /\
              !(As:B->bool) (a:B->real^2) (b:real^2) (D:idx->bool).
                  FINITE As /\ ~(As = {}) /\ ~(b IN S) /\
                  FINITE D /\ ~(D = {})
                  ==> ((\n. (p (tr_schanuel_tensor_price_raw_obj k
                                  (rh_reflection_mirror_twist_mirror_raw
                                     k As a b S D n)) -
                             rh_reflection_mirror_wid k p S *
                             tr_tensor_bits (rh_reflection_mirror_perms n)) /
                            &n)
                       ---> t (tr_schanuel_tensor_price_raw_obj k
                                 (tr_schanuel_tensor_price_raw_label k
                                    (NONE INSERT IMAGE SOME As)
                                    (rh_reflection_mirror_twist_double a b S)
                                    D))) sequentially`,
  ASM_SMT_TAC[rh_reflection_mirror_controls; rh_reflection_mirror_twist_laws;
    RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LAWS;
    RH_REFLECTION_MIRROR_TWIST_WIRE_PRICE; rh_reflection_mirror_twist_span_wire;
    RH_REFLECTION_MIRROR_TWIST_MIRROR_LIMIT]);;
