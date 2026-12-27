(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. A computation:  *)
(* the rectangles beal_pair_rect 4 4 k (2 EXP 74) (2 EXP 74) for the reduced *)
(* exponents 5 <= k <= 73: 30279 rows of 370727 candidates.                  *)
(*                                                                           *)
(* Every row is proved by inference with the sieve of                        *)
(* Beal/beal_pair_search_tools.ml (lemmas: Beal/beal_pair_search_lemmas.ml). *)
(* The rectangles proved are stored in the table beal_pst_rects. The file    *)
(* prints its counts and its time.                                           *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_search_tools.ml";;

prioritize_real();;
prioritize_num();;

let beal_pair_search_four_a_start = beal_pst_start();;

beal_pst_rect_job 4 4 74 74 (beal_pst_exps 5 73);;

beal_pst_report "beal_pair_search_four_a" beal_pair_search_four_a_start;;
