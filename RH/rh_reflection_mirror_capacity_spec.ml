(* ========================================================================= *)
(* The statement of the lower bound of the capacity lemma of the ERH paper,  *)
(* in bits, for log prices on one page: a control label copied to the        *)
(* controls S together with a vector at tip indexed by it can cost nearly    *)
(* the width of S times the bits of the labels plus the bits of the vector,  *)
(* in arbitrarily large dimension. The file defines the object of that       *)
(* statement:                                                                *)
(*                                                                           *)
(*   rh_reflection_mirror_capacity_controlled k S Ms Ds v                    *)
(*         the control label copied to S with the vector v at tip (Ms the    *)
(*         labels, Ds the coordinates of the vector)                         *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml).                      *)
(* - The field is a ring k:A ring; the labels and the coordinates of the     *)
(*   vectors are finite sets Ms, Ds of idx; v is v:idx->idx->A (values in    *)
(*   the carrier where that matters). The layout is                          *)
(*   tr_tensor_layout_prod (tr_tensor_layout_shared S (\x. x) Ms)            *)
(*   (tr_tensor_layout_atom tip Ds), with tip for rh_reflection_mirror_tip;  *)
(*   the constant assignment of c to the controls is the code                *)
(*   ixfun S (\x. c); the sum over the labels is ring_sum k Ms; the object   *)
(*   of a layout L with coefficients t is                                    *)
(*   tr_schanuel_tensor_price_raw_obj k (L,t).                               *)
(* - No proposition names the lower bound: it is the statement of the        *)
(*   theorem RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS of             *)
(*   RH/rh_reflection_mirror_capacity_main.ml, polymorphic in the            *)
(*   coefficient type A; it quantifies over all rings k:A ring with field k  *)
(*   and not number_field k. A price on the plane is p with                  *)
(*   tr_schanuel_tensor_price_is_price k p on the sites real^2; that its     *)
(*   distance is the Euclidean one is                                        *)
(*   tr_schanuel_tensor_price_price_d k p a b = dist(a,b) for all a, b. The  *)
(*   existential is over finite nonempty sets Ms, Ds of idx with             *)
(*   N <= CARD Ds; the bits are tr_tensor_bits; that an object is not zero   *)
(*   is inequality with tr_schanuel_tensor_price_obj_zero k.                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_pages.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_reflection_mirror_capacity_controlled = new_definition
 `rh_reflection_mirror_capacity_controlled (k:A ring) (S:real^2->bool)
       (Ms:idx->bool) (Ds:idx->bool) (v:idx->idx->A) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_tensor_layout_prod (tr_tensor_layout_shared S (\x:real^2. x) Ms)
                             (tr_tensor_layout_atom rh_reflection_mirror_tip Ds),
       \z. ring_sum k Ms
             (\c. if ixfst z = ixfun S (\x:real^2. c) then v c (ixsnd z)
                  else ring_0 k))`;;
