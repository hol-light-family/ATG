(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. A computation:  *)
(* piece 10 of 12 of the rows of the exponent k = 7 of the large rectangle   *)
(* (exponents (3,5,k), y^5 < 2^129, z^k < 2^99), for both relations.         *)
(*                                                                           *)
(* The rows z of the piece (beal_pst_large_cuts in                           *)
(* Beal/beal_pair_search_tools.ml) are proved by inference; the two theorems *)
(* |- beal_ps_rng (beal_ps_row 58421660 7 R) z1 z2, R = beal_ps_ydif 3 5 and *)
(* beal_ps_ysum 3 5, are stored in beal_pst_ranges and joined by             *)
(* Beal/beal_pair_search_five_large.ml. The pieces are independent and can   *)
(* be loaded in separate sessions. The file prints its counts and its time.  *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_search_tools.ml";;

prioritize_real();;
prioritize_num();;

let beal_pair_search_five_large_10_start = beal_pst_start();;

beal_pst_large_piece 10;;

beal_pst_report "beal_pair_search_five_large_10" beal_pair_search_five_large_10_start;;
