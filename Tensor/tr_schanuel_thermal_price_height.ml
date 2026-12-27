(* ========================================================================= *)
(* The height input (an integral nonzero test tensor cannot have, for all    *)
(* large n, cheap perturbations of its n-th power that are simultaneously    *)
(* small at every complex embedding and dyadically small, at rates of        *)
(* negative total) and dyadic smallness of a vector.                         *)
(*                                                                           *)
(*   tr_schanuel_thermal_price_dyadic_norm_bound k X E b                     *)
(*                                           dyadic smallness of E           *)
(*   tr_schanuel_thermal_price_height k rho  the height input                *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_thermal_price_defs.ml;                       *)
(* Tensor/tr_schanuel_tensor_height_local.ml).                               *)
(* - The field is a ring k:complex ring, a subfield of complex_ring where    *)
(*   the predicates are used (the number fields there are                    *)
(*   subfield_generated complex_ring Kc with number_field, as in             *)
(*   Tensor/rh_price_height_spec.ml); tr_schanuel_thermal_price_height       *)
(*   assumes nothing on k. A tensor is TT with values in ring_carrier k on   *)
(*   the format; that it is not zero is nonvanishing at a point of the       *)
(*   format; that it is integral is                                          *)
(*   integral_element (integer_ring,k) (ring_of_int k) (TT i). The           *)
(*   arithmetic of the perturbed tensors (the n-th power minus E) is that    *)
(*   of C, which is the arithmetic of the subfield.                          *)
(* - The complex embeddings are complex_embeddings k                         *)
(*   (ANT/complex_embeddings.ml); the rates a are a function on              *)
(*   complex->complex, relevant on the embeddings; sums over the embeddings  *)
(*   are sums over complex_embeddings k.                                     *)
(* - Not for all large n is ~(?N. !n. N <= n ==> ...). The layouts have a    *)
(*   nonempty format; the perturbations E take values in ring_carrier k on   *)
(*   the format of tr_tensor_layout_pow L n.                                 *)
(* - tr_schanuel_thermal_price_dyadic_norm_bound (any field): k:A ring,      *)
(*   X:B->bool. The power 2^(-j) in the field, j an integer, is              *)
(*   tr_schanuel_tensor_height_two_zpow k (--j) and the real 2^(-j) is       *)
(*   &2 rpow (--(real_of_int j)); the number d in the field is               *)
(*   ring_of_num k d. The values of E are not asked to lie in the carrier    *)
(*   (they do wherever the predicate is applied).                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "ANT/complex_embeddings.ml";;
needs "Tensor/tr_schanuel_tensor_height_local.ml";;
needs "Tensor/tr_schanuel_thermal_price_move.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Dyadic smallness.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_thermal_price_dyadic_norm_bound = new_definition
 `tr_schanuel_thermal_price_dyadic_norm_bound (k:A ring) (X:B->bool)
                                              (E:B->A) (b:real) <=>
    ?(j:int) (d:num).
        ODD d /\ &2 rpow (--(real_of_int j)) <= b /\
        !i. i IN X
            ==> integral_element (integer_ring,k) (ring_of_int k)
                  (ring_mul k
                     (ring_mul k (E i) (tr_schanuel_tensor_height_two_zpow k (--j)))
                     (ring_of_num k d))`;;

(* ------------------------------------------------------------------------- *)
(* The height input.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_thermal_price_height = new_definition
 `tr_schanuel_thermal_price_height (k:complex ring)
     (rho:(real^2)layout->(idx->complex)->real) <=>
    !(L:(real^2)layout) (TT:idx->complex).
      ~(tr_tensor_layout_fmt L = {}) /\
      (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
      (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))) /\
      (!x. x IN tr_tensor_layout_fmt L
           ==> integral_element (integer_ring,k) (ring_of_int k) (TT x))
      ==> !(a:(complex->complex)->real) (b:real) (d:real).
            &0 < d /\ sum (complex_embeddings k) (\g. a g + b) < &0
            ==> ~(?N. !n. N <= n
                     ==> (!g. g IN complex_embeddings k
                              ==> ?E:idx->complex.
                                    (!x. x IN tr_tensor_layout_fmt
                                                (tr_tensor_layout_pow L n)
                                         ==> E x IN ring_carrier k) /\
                                    rho (tr_tensor_layout_pow L n)
                                        (\x. tr_tensor_tpow complex_ring TT n x -
                                             E x) <=
                                    exp(&n * (tr_schanuel_thermal_price_ice rho L TT -
                                              d)) /\
                                    tr_schanuel_thermal_price_eu
                                      (tr_tensor_layout_fmt
                                         (tr_tensor_layout_pow L n))
                                      (\x. g (E x)) <=
                                    exp(&n * a g)) /\
                         (?E:idx->complex.
                             (!x. x IN tr_tensor_layout_fmt
                                         (tr_tensor_layout_pow L n)
                                  ==> E x IN ring_carrier k) /\
                             rho (tr_tensor_layout_pow L n)
                                 (\x. tr_tensor_tpow complex_ring TT n x - E x) <=
                             exp(&n * (tr_schanuel_thermal_price_ice rho L TT - d)) /\
                             tr_schanuel_thermal_price_dyadic_norm_bound k
                               (tr_tensor_layout_fmt (tr_tensor_layout_pow L n)) E
                               (exp(&n * b))))`;;
