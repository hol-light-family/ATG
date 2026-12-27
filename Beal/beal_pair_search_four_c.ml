(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. A computation:  *)
(* the rectangles beal_pair_rect i j k (2 EXP 74) (2 EXP 74) for the reduced *)
(* exponents 4 <= i <= j <= k <= 73 with 7 <= j (the 207 jobs                *)
(* beal_pst_rect_job i j with 7 <= j): 10193 rows.                           *)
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

let beal_pair_search_four_c_start = beal_pst_start();;

List.iter (fun j -> List.iter (fun i ->
  beal_pst_rect_job i j 74 74 (beal_pst_exps (max j 5) 73)) (beal_pst_exps 4 j))
  (beal_pst_exps 7 73);;

beal_pst_report "beal_pair_search_four_c" beal_pair_search_four_c_start;;
