(* ========================================================================= *)
(* Pricings, the data to evaluate pressures of Bose systems: an absolute     *)
(* value v on a field K, a plane price for v, and a ring map from the        *)
(* coefficient ring R to K with image in the unit ball of v; the pricing of  *)
(* a cold price (trivial absolute value, identity map) and the change of     *)
(* coefficients.                                                             *)
(*                                                                           *)
(*   rh_pricing r k pr          pr is a pricing of r in the field k          *)
(*   rh_pricing_v pr, rh_pricing_price pr, rh_pricing_map pr                 *)
(*                              its absolute value, plane price and ring map *)
(*   rh_cold_price_pricing k P  the pricing of the cold price P              *)
(*   rh_pricing_comp pr g       the change of coefficients along g           *)
(*                                                                           *)
(* Encoding (Tensor/rh_price_defs.ml): the field K is a ring k:A ring and    *)
(* the coefficient ring R a ring r:B ring (Library/ringtheory.ml, rings are  *)
(* commutative); the absolute value is v:A->real; a plane price is its       *)
(* value function P:(real^2)layout->(idx->A)->real option with               *)
(* rh_plane_price k v P (which includes field k and that v is an absolute    *)
(* value); a ring map R to K is f:B->A with ring_homomorphism (r,k) f. A     *)
(* pricing is the triple pr = (v,P,f) with the predicate rh_pricing r k pr:  *)
(* the plane price, the ring map, then v (f x) <= &1 for the elements x of   *)
(* the carrier of r. The ring map of rh_cold_price_pricing k P is the        *)
(* function (\x. x), that of rh_pricing_comp pr g is                         *)
(* (\x. rh_pricing_map pr (g x)). The validity of the two constructions is   *)
(* the theorems RH_COLD_PRICE_PRICING and RH_PRICING_COMP.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pricings.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_pricing_v = new_definition
 `rh_pricing_v (pr:(A->real)#(plane_price#(B->A))) = FST pr`;;

let rh_pricing_price = new_definition
 `rh_pricing_price (pr:(A->real)#(plane_price#(B->A))) = FST(SND pr)`;;

let rh_pricing_map = new_definition
 `rh_pricing_map (pr:(A->real)#(plane_price#(B->A))) = SND(SND pr)`;;

let rh_pricing = new_definition
 `rh_pricing (r:B ring) (k:A ring)
             (pr:(A->real)#(plane_price#(B->A))) <=>
    rh_plane_price k (rh_pricing_v pr) (rh_pricing_price pr) /\
    ring_homomorphism (r,k) (rh_pricing_map pr) /\
    (!x. x IN ring_carrier r ==> rh_pricing_v pr (rh_pricing_map pr x) <= &1)`;;

(* The type of a pricing (rh_pricing): B for the field, A for the ring.      *)
new_type_abbrev("pricing",`:(B->real)#plane_price_b#(A->B)`);;

(* ------------------------------------------------------------------------- *)
(* The pricing of a cold price, and change of coefficient ring.              *)
(* ------------------------------------------------------------------------- *)

let rh_cold_price_pricing = new_definition
 `rh_cold_price_pricing (k:A ring)
                        (P:plane_price) =
    (rh_triv_av k,P,(\x:A. x))`;;

let RH_COLD_PRICE_PRICING = prove
 (`!(k:A ring) (P:plane_price).
        rh_cold_price k P ==> rh_pricing k k (rh_cold_price_pricing k P)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_cold_price; rh_pricing; rh_cold_price_pricing; rh_pricing_v;
              rh_pricing_price; rh_pricing_map; rh_plane_price] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ID; rh_triv_av]);;

let RH_COLD_PRICE_PRICING_APPLY = prove
 (`!(k:A ring) (P:plane_price).
        rh_pricing_v (rh_cold_price_pricing k P) = rh_triv_av k /\
        rh_pricing_price (rh_cold_price_pricing k P) = P /\
        rh_pricing_map (rh_cold_price_pricing k P) = (\x. x)`,
  REWRITE_TAC[rh_cold_price_pricing; rh_pricing_v; rh_pricing_price;
              rh_pricing_map]);;

let rh_pricing_comp = new_definition
 `rh_pricing_comp
    (pr:(A->real)#(plane_price#(B->A)))
    (g:C->B) =
    (rh_pricing_v pr,rh_pricing_price pr,(\x. rh_pricing_map pr (g x)))`;;

let RH_PRICING_COMP = prove
 (`!(r:B ring) (k:A ring) (r':C ring) pr g.
        rh_pricing r k pr /\ ring_homomorphism (r',r) g
        ==> rh_pricing r' k (rh_pricing_comp pr g)`,
  ASM_SIMP_TAC[rh_pricing; rh_pricing_comp; rh_pricing_v; rh_pricing_price;
    rh_pricing_map; ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE]);;

let RH_PRICING_COMP_APPLY = prove
 (`!(pr:(A->real)#(plane_price#(B->A)))
    (g:C->B).
        rh_pricing_v (rh_pricing_comp pr g) = rh_pricing_v pr /\
        rh_pricing_price (rh_pricing_comp pr g) = rh_pricing_price pr /\
        rh_pricing_map (rh_pricing_comp pr g) = (\x. rh_pricing_map pr (g x))`,
  REWRITE_TAC[rh_pricing_comp; rh_pricing_v; rh_pricing_price;
              rh_pricing_map]);;
