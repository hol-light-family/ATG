(* ========================================================================= *)
(* The arithmetic price interface. The archimedean magnitudes of a tensor    *)
(* (at an infinite place, and the weighted sum of their logs), thermal       *)
(* samples of a cold price above a finite place, the product formula         *)
(* property of one cold price for one number field and for all number        *)
(* fields. The local existence statement over number fields inside C         *)
(* containing i has no constant here: it is the statement of                 *)
(* RH_PRICE_LOCAL_PRODUCT_FORMULA (Tensor/rh_price_envelope_close.ml).       *)
(*                                                                           *)
(*   rh_price_arch_eu w X TT             the magnitude of TT at the infinite *)
(*                                       place w                             *)
(*   rh_price_arch k X TT                the weighted sum of the logs of the *)
(*                                       magnitudes                          *)
(*   rh_cold_price_sample a H k i t P av price                               *)
(*                                       av and price are a thermal sample   *)
(*                                       of H above the finite place P       *)
(*   rh_cold_price_product_formula_at a H k i                                *)
(*                                       the product formula property of H   *)
(*                                       for the number field k              *)
(*   rh_cold_price_product_formula a H   the same for all number fields      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_arith_place_defs.ml and                *)
(* Tensor/rh_price_defs.ml).                                                 *)
(* - The number field is a ring k:B ring (number_field k in the users); its  *)
(*   elements are the x IN ring_carrier k. The field of the cold price is a  *)
(*   ring a:A ring and the map of the number field into it is i:B->A         *)
(*   (ring_homomorphism (k,a) i is a hypothesis in                           *)
(*   rh_cold_price_product_formula). Prices are value functions              *)
(*   (real^2)layout->(idx->A)->real option (Tensor/rh_price_defs.ml); that H *)
(*   is a cold price is rh_cold_price a H, a separate hypothesis.            *)
(* - An infinite place is w IN infinite_places k (used as a function), a     *)
(*   finite place is P IN tr_arith_fin_place k with the normalized absolute  *)
(*   value tr_arith_fin_place_abv k P; the weights of the places are         *)
(*   tr_arith_place_weight k (INL w) and tr_arith_place_weight k (INR P).    *)
(* - rh_price_arch_eu: the sum is over a set X of any type (a format of idx  *)
(*   in the users). rh_price_arch: the logarithm is written with the guard   *)
(*   if e = &0 then &0 else log e (HOL log 0 is unspecified; e, a value of   *)
(*   rh_price_arch_eu, is nonnegative: RH_PRICE_ARCH_EU_NONNEG).             *)
(* - rh_cold_price_sample is a predicate on the data av and price (that av   *)
(*   is an absolute value follows from rh_plane_price a av price). The       *)
(*   power with the real exponent t is rpow. The upper bound quantifies      *)
(*   over the tensors with values in ring_carrier a on the format.           *)
(* - rh_cold_price_product_formula_at: that the tensor is not zero is        *)
(*   ?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k); that its entries *)
(*   are integral is TT x IN ring_carrier (ring_of_integers k); the set of   *)
(*   finite places is a FINITE subset s of tr_arith_fin_place k; the         *)
(*   samples are a pair of families av and price indexed by the places       *)
(*   P IN s; the image of the tensor is \x. i (TT x).                        *)
(* - rh_cold_price_product_formula quantifies over the number fields         *)
(*   subfield_generated complex_ring Kc inside C, for sets Kc of complex     *)
(*   numbers (every number field is isomorphic to one, and the predicate is  *)
(*   invariant under isomorphisms of the number field). In                   *)
(*   RH_PRICE_LOCAL_PRODUCT_FORMULA a subfield of C containing i is          *)
(*   likewise a set Kc with                                                  *)
(*   ii IN ring_carrier (subfield_generated complex_ring Kc); there the      *)
(*   field of the cold price is that subfield and the map i is \x. x.        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Archimedean magnitudes.                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_price_arch_eu = new_definition
 `rh_price_arch_eu (w:B->real) (X:C->bool) (TT:C->B) =
    sqrt(sum X (\x. w(TT x) pow 2))`;;

let rh_price_arch = new_definition
 `rh_price_arch (k:B ring) (X:C->bool) (TT:C->B) =
    sum (infinite_places k)
        (\w. tr_arith_place_weight k (INL w) *
             (if rh_price_arch_eu w X TT = &0 then &0
              else log(rh_price_arch_eu w X TT)))`;;

(* ------------------------------------------------------------------------- *)
(* Thermal samples and the product formula.                                  *)
(* ------------------------------------------------------------------------- *)

let rh_cold_price_sample = new_definition
 `rh_cold_price_sample (a:A ring)
      (H:plane_price) (k:B ring) (i:B->A)
      (t:real) (P:B->bool) (av:A->real)
      (price:plane_price) <=>
    rh_plane_price a av price /\
    (!x. x IN ring_carrier k
         ==> av (i x) = tr_arith_fin_place_abv k P x rpow t) /\
    (!L TT. (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a) /\
            (!x. x IN tr_tensor_layout_fmt L ==> av (TT x) <= &1)
            ==> rh_bot_le (price L TT) (H L TT))`;;

let rh_cold_price_product_formula_at = new_definition
 `rh_cold_price_product_formula_at (a:A ring)
      (H:plane_price) (k:B ring) (i:B->A) <=>
    !L TT.
      (!x. x IN tr_tensor_layout_fmt L
           ==> TT x IN ring_carrier (ring_of_integers k)) /\
      (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
      ==> !s t. FINITE s /\ s SUBSET tr_arith_fin_place k /\ &0 < t
                ==> ?(av:(B->bool)->A->real)
                     (price:(B->bool)->plane_price).
                      (!P. P IN s
                           ==> rh_cold_price_sample a H k i t P (av P)
                                 (price P)) /\
                      &0 <= sum s (\P. tr_arith_place_weight k (INR P) *
                                       (rh_flex_price_real (price P) L
                                          (\x. i (TT x)) -
                                        rh_flex_price_real H L
                                          (\x. i (TT x)))) +
                            t * rh_price_arch k (tr_tensor_layout_fmt L) TT`;;

let rh_cold_price_product_formula = new_definition
 `rh_cold_price_product_formula (a:A ring)
      (H:plane_price) <=>
    !(Kc:complex->bool) (i:complex->A).
        number_field (subfield_generated complex_ring Kc) /\
        ring_homomorphism (subfield_generated complex_ring Kc,a) i
        ==> rh_cold_price_product_formula_at a H
              (subfield_generated complex_ring Kc) i`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding lemmas.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_ARCH_EU_NONNEG = prove
 (`!(w:B->real) (X:C->bool) TT. &0 <= rh_price_arch_eu w X TT`,
  ASM_SMT_TAC[rh_price_arch_eu; SQRT_POS_LE; SUM_POS_LE; REAL_LE_POW_2]);;
