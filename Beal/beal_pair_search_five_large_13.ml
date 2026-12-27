(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. A computation:  *)
(* the rows of the exponents k >= 11 of the large rectangle (exponents       *)
(* (3,5,k), y^5 < 2^129, z^k < 2^99): the 23 rectangles                      *)
(* beal_pair_rect 3 5 k (2 EXP 129) (2 EXP 99) for the reduced exponents     *)
(* 11 <= k <= 103 (882 rows), stored in beal_pst_rects. The file prints its  *)
(* counts and its time.                                                      *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_search_tools.ml";;

prioritize_real();;
prioritize_num();;

let beal_pair_search_five_large_13_start = beal_pst_start();;

beal_pst_large_rest ();;

beal_pst_report "beal_pair_search_five_large_13" beal_pair_search_five_large_13_start;;
