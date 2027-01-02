(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The zeros of Riemann's function xi, which by the Riemann hypothesis     *)
(*   are the points rho = 1/2 + i g with zeta(rho) = 0, each with its order  *)
(*   m. The partial fractions of Hadamard and von Mangoldt: xi'(s) / xi(s)   *)
(*   is the sum of the m / (s - rho) over the zeros. Hadamard's product:     *)
(*   2 xi(s) is the product of the (1 - s / rho)^m. The sum of the           *)
(*   m / |rho|^2 is 2 + gamma - log(4 pi), with Euler's constant gamma.      *)
(*   The numbers lambda_n of Li, the n-th derivative of                      *)
(*   s^(n - 1) log xi(s) at 1 divided by (n - 1)!, are the sums of the       *)
(*   m (1 - (1 - 1/rho)^n); and lambda_n >= 0 for n >= 1, which is Li's      *)
(*   criterion in the direction from the hypothesis. The sums and the        *)
(*   product are the limits, as T grows, of those over the zeros with        *)
(*   |g| <= T. The sum of the m / rho is 1 + gamma/2 - log(4 pi)/2. The      *)
(*   zeta function has no zero s with 0 < Re s < 1 and |Im s| <= 6 (its      *)
(*   first zero is near 1/2 + 14.13 i; the bound is what the sum of the      *)
(*   m / |rho|^2 gives). From the Riemann hypothesis. And two values that    *)
(*   use no hypothesis: lambda_1 = 1 + gamma/2 - log(4 pi)/2, and            *)
(*   zeta'(0) = -log(2 pi)/2 for the derivative of zeta at 0                 *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_li_criterion.ml";;                                  *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_li_criterion.ml HOL_ML_PATH=$PWD/init.ml \       *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

(* The fourth file, which has the derivative of zeta at 0, needs HOL Light's *)
(* library and two files that stand on the library alone. It is named after  *)
(* the others, which read the proof of the Riemann hypothesis and with it    *)
(* Multivariate/make_complex.ml of HOL Light (and which read the fourth file *)
(* themselves).                                                              *)

needs "Extras/li_criterion.ml";;
needs "Extras/xi_hadamard_product.ml";;
needs "Extras/zeta_zeros_inverse_squares.ml";;
needs "Extras/zeta_at_zero.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["XI_PARTIAL_FRACTIONS",XI_PARTIAL_FRACTIONS;
  "XI_HADAMARD_PRODUCT",XI_HADAMARD_PRODUCT;
  "ZETA_ZEROS_INVERSE_SQUARES",ZETA_ZEROS_INVERSE_SQUARES;
  "LI_NUMBERS_ZEROS",LI_NUMBERS_ZEROS;
  "LI_CRITERION",LI_CRITERION;
  "ZETA_ZEROS_INVERSE_SUM",ZETA_ZEROS_INVERSE_SUM;
  "LI_NUMBER_ONE",LI_NUMBER_ONE;
  "ZETA_NO_ZERO_LOW",ZETA_NO_ZERO_LOW;
  "ZETA_DERIV_0",ZETA_DERIV_0];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
