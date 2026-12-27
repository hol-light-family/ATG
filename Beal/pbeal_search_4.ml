(* ========================================================================= *)
(* The finite search below 2^57, family 4: three powers with prime           *)
(* exponents from 5 to 53.                                                   *)
(*                                                                           *)
(* Source: the paper "Beal's conjecture and primes of order three", Lemma    *)
(* 2.1, as a proof-producing sieve (see Beal/pbeal_search_tools.ml).         *)
(* The statements have ez = r <= ex = p <= ey = q, sum and (unless the       *)
(* three exponents are equal) difference.                                    *)
(*                                                                           *)
(* This file is a computation: PBEAL_SEARCH_4 is the conjunction of the      *)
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

let PBEAL_SEARCH_4 = pbs_run_family 4;;
