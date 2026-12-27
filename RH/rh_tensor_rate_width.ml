(* ========================================================================= *)
(* The Gaussian mean width rh_tensor_rate_w of a finite set, normalized so   *)
(* that a segment has its length as width; zero on the empty set.            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The space is real^N and the finite set is a set s:real^N->bool (the    *)
(*    value on infinite sets is irrelevant). The supremum of the inner       *)
(*    products of u with the points of s is sup (IMAGE (\x. u dot x) s).     *)
(*  - The Gaussian integral is the Lebesgue integral with the weight         *)
(*    exp(-|u|^2/2), divided by the integral of the weight, as               *)
(*    oai_linear_algebra_spectral_books_std_gaussian_integral of             *)
(*    Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml. So for  *)
(*    a finite nonempty s:real^2->bool, rh_tensor_rate_w s is                *)
(*    oai_linear_algebra_spectral_books_mean_width s of                      *)
(*    Tensor/oai_linear_algebra_spectral_books_width.ml (RH_TENSOR_RATE_W_EQ *)
(*    of RH/rh_tensor_rate_mean_width.ml). This file does not load those     *)
(*    files.                                                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/measure.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_w = new_definition
 `rh_tensor_rate_w (s:real^N->bool) =
        if s = {} then &0
        else sqrt(&2 * pi) *
             (drop(integral (:real^N)
                     (\u. lift(exp(--(norm u pow 2 / &2)) *
                               sup (IMAGE (\x. u dot x) s)))) /
              drop(integral (:real^N)
                     (\u. lift(exp(--(norm u pow 2 / &2))))))`;;
