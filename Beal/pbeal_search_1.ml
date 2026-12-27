(* ========================================================================= *)
(* The finite search below 2^57, family 1: a fourth power, a p-th power      *)
(* (p a prime, 5 <= p <= 53) and a cube.                                     *)
(*                                                                           *)
(* Source: the paper "Beal's conjecture and primes of order three", Lemma    *)
(* 2.1, as a proof-producing sieve (see Beal/pbeal_search_tools.ml).         *)
(* The statements have ex = 4, ey = p, ez = 3: for 0 < y < ny and            *)
(* 0 < x < 19484 with x^4 and y^p coprime, x^4 + y^p is not a cube (sum),    *)
(* and neither x^4 + z^3 = y^p nor y^p + z^3 = x^4 with z > 0 (difference).  *)
(* This is the largest family: about 6.0e7 pairs (x,y) for each of sum and   *)
(* difference; for p = 5 a row y has on average 653 nodes in its tree.       *)
(*                                                                           *)
(* This file is a computation: PBEAL_SEARCH_1 is the conjunction of the      *)
(* statements pbeal_sv_upto (pbeal_sv_row nx ex ey R) ny of the family (R    *)
(* is pbeal_sv_sum ez or pbeal_sv_dif ez, defined in                         *)
(* Beal/pbeal_search_lemmas.ml). They are also stored in the                 *)
(* table pbs_table for Beal/pbeal_search.ml. The load time and the counts    *)
(* are in the line printed by pbs_run_family and in the header of            *)
(* Beal/pbeal_search.ml.                                                     *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_search_lemmas.ml";;
needs "Beal/pbeal_search_tools.ml";;

prioritize_real();;
prioritize_num();;

let PBEAL_SEARCH_1 = pbs_run_family 1;;
