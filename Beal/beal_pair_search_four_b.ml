(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. A computation:  *)
(* the rectangles beal_pair_rect i 5 k (2 EXP 74) (2 EXP 74) for i = 4, 5    *)
(* and the reduced exponents 5 <= k <= 73: two times 30279 rows of two times *)
(* 28526 candidates.                                                         *)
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

let beal_pair_search_four_b_start = beal_pst_start();;

beal_pst_rect_job 4 5 74 74 (beal_pst_exps 5 73);;

(* for two fifth powers, levels with more lemmas pay (found by trial: 145 s  *)
(* against 211 s)                                                            *)

beal_pst_maxvar := 12000;;

beal_pst_rect_job 5 5 74 74 (beal_pst_exps 5 73);;

beal_pst_maxvar := 2500;;

beal_pst_report "beal_pair_search_four_b" beal_pair_search_four_b_start;;
