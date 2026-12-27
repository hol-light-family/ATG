(* ========================================================================= *)
(* Activating one factor (section 12 of the abc paper). The two-site test on *)
(* one factor: the input has a layout on X and an extra row H at site T, the *)
(* output adds packet indices B at A and T; tensor with a wire V between A   *)
(* and T and apply local kernels f (local in the A index) and g (local in    *)
(* the T index, consuming the probe row and returning a row).                *)
(*                                                                           *)
(*   abc_cost_act k V H f g Z            the test with the kernels f, g      *)
(*                                       applied to the input Z              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The coefficients are in a ring k:A ring. The index sets X, H, B, V are  *)
(*   formats (sets of idx); an index of the output is coded by               *)
(*   ixpair (ixpair x h) (ixpair b b'). V and H are the explicit summation   *)
(*   sets (FINITE where the definition is used).                             *)
(* - The kernels are f:idx->idx->idx->A and g:idx->idx->idx->idx->A, both    *)
(*   read at the code ixpair x h of the first index; the input is Z:idx->A.  *)
(* - abc_cost_act k V H f g Z y is the sum over w in V and h in H of         *)
(*   g (ixfst y) (ixsnd(ixsnd y)) w h * (f (ixfst y) (ixfst(ixsnd y)) w *    *)
(*   Z (ixpair (ixfst(ixfst y)) h)) in k. The value is defined at every y;   *)
(*   only the values on formats matter.                                      *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_layout.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_cost_act = new_definition
 `abc_cost_act (k:A ring) (V:idx->bool) (H:idx->bool)
               (f:idx->idx->idx->A) (g:idx->idx->idx->idx->A) (Z:idx->A) =
    \y. ring_sum k V
          (\w. ring_sum k H
                 (\h. ring_mul k (g (ixfst y) (ixsnd (ixsnd y)) w h)
                        (ring_mul k (f (ixfst y) (ixfst (ixsnd y)) w)
                           (Z (ixpair (ixfst (ixfst y)) h)))))`;;

let ABC_COST_ACT_APPLY = prove
 (`!(k:A ring) V H f g (Z:idx->A) x h0 b b'.
        abc_cost_act k V H f g Z (ixpair (ixpair x h0) (ixpair b b')) =
        ring_sum k V
          (\w. ring_sum k H
                 (\h. ring_mul k (g (ixpair x h0) b' w h)
                        (ring_mul k (f (ixpair x h0) b w) (Z (ixpair x h)))))`,
  REWRITE_TAC[abc_cost_act; TR_BASIC_IXPAIR]);;
