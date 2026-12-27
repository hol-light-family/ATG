(* ========================================================================= *)
(* Restrictions whose local kernel has entries in a fixed subring            *)
(* (tr_tensor_layout_i_res), for example the integral elements at a finite   *)
(* place.                                                                    *)
(*                                                                           *)
(*   tr_tensor_layout_i_res k R L TT M U   U on M is a restriction of TT on  *)
(*                                         L with a kernel over R            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_layout.ml).                     *)
(* - The coefficient ring is k:A ring and the subring is a set R:A->bool.    *)
(*   The kernel is pure over the ring subring_generated k R, whose carrier   *)
(*   is R when R subring_of k: its constant and its local factors lie in R.  *)
(*   No hypothesis on R is needed for the definition; users with a subring   *)
(*   add R subring_of k.                                                     *)
(* - The sum over the format of L is ring_sum k (tr_tensor_layout_fmt L).    *)
(* - As for tr_tensor_layout_res, tensors matter on their formats only.      *)
(* The name has the prefix tr_tensor_layout_ of the constants of             *)
(* Tensor/tr_tensor_layout.ml, although the file is an rh_ file.             *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_tensor_layout.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_layout_i_res = new_definition
 `tr_tensor_layout_i_res (k:A ring) (R:A->bool) (L:(S)layout) (TT:idx->A)
                         (M:(S)layout) (U:idx->A) <=>
    ?f. tr_tensor_layout_pure (subring_generated k R)
          (tr_tensor_layout_prod L M) f /\
        !y. y IN tr_tensor_layout_fmt M
            ==> U y = ring_sum k (tr_tensor_layout_fmt L)
                        (\x. ring_mul k (TT x) (f (ixpair x y)))`;;
