(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Selberg's theorem on primes in almost all short intervals, four         *)
(*   statements. Here psi is Chebyshev's function, the sum of the von        *)
(*   Mangoldt function over the n <= x, so that psi(x + h) - psi(x) is the   *)
(*   sum over the n with x < n <= x + h; X >= 2 is real and C is a           *)
(*   constant.                                                               *)
(*   - The mean square: for log(X)^2 <= h <= X the integral of               *)
(*     (psi(x + h) - psi(x) - h)^2 over [X, 2 X] is at most                  *)
(*     C h X log(2 X / h)^2. The bound is proved in this range; the          *)
(*     literature has it for all 1 <= h <= X. (For 0 <= h <= X the proof     *)
(*     gives C X (h log(2 X / h)^2 + log(X)^4), SMS_MEAN_SQUARE_ALL of       *)
(*     Extras/selberg_mean_square.ml: the explicit formula with the sum      *)
(*     over the zeros cut at a height has an error of the size of log(X)^2   *)
(*     at each point.) The three statements below are proved from this       *)
(*     one and lose nothing by its range.                                    *)
(*   - For 0 < h <= X the x in [X, 2 X] for which (x, x + h] contains no     *)
(*     prime form a set of measure at most C X log(X)^2 / h.                 *)
(*   - For 0 < h <= sqrt X and 0 < e <= 1 the x in [X, 2 X] for which the    *)
(*     number of the primes in (x, x + h] times log x differs from h by      *)
(*     more than e h form a set of measure at most C X log(X)^2 / (e^2 h).   *)
(*   - If f(x) tends to infinity with x, then for every e > 0 and all        *)
(*     large X the x in [X, 2 X] for which (x, x + f(x) log(x)^2] contains   *)
(*     no prime lie in a set of measure at most e X.                         *)
(*   From the Riemann hypothesis                                             *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_selberg.ml";;                                       *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_selberg.ml HOL_ML_PATH=$PWD/init.ml \            *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/selberg_mean_square.ml";;
needs "Extras/primes_almost_all_intervals.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["SELBERG_MEAN_SQUARE",SELBERG_MEAN_SQUARE;
  "SELBERG_PRIME_FREE_MEASURE",SELBERG_PRIME_FREE_MEASURE;
  "SELBERG_SHORT_INTERVAL_COUNT",SELBERG_SHORT_INTERVAL_COUNT;
  "SELBERG_ALMOST_ALL_INTERVALS",SELBERG_ALMOST_ALL_INTERVALS];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
