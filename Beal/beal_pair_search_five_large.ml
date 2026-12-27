(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. The fourth      *)
(* search, the large rectangle:                                              *)
(*                                                                           *)
(*   BEAL_PAIR_SEARCH_FIVE_LARGE :                                           *)
(*     |- !k. beal_reduced_exponent k /\ 7 <= k /\ k <= 103                  *)
(*            ==> beal_pair_rect 3 5 k (2 EXP 129) (2 EXP 99)                *)
(*                                                                           *)
(* (for all reduced exponents 7 <= k <= 103 the rectangle of                 *)
(* Beal/beal_pair_rectangles.ml. No proposition names the statement;         *)
(* BEAL_PAIR_ONE_FIFTH of Beal/beal_pair.ml cites the theorem, so that file  *)
(* needs this one).                                                          *)
(*                                                                           *)
(* The 18971 rows (of two times 58421659 candidates) are proved by           *)
(* inference in the thirteen computation files that this file needs          *)
(* (Beal/beal_pair_search_five_large_01.ml to _13.ml); this file joins the   *)
(* twelve pieces of the exponent 7 and assembles the 24 rectangles by the    *)
(* case analysis over the reduced exponents.                                 *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_search_tools.ml";;
needs "Beal/beal_pair_search_five_large_01.ml";;
needs "Beal/beal_pair_search_five_large_02.ml";;
needs "Beal/beal_pair_search_five_large_03.ml";;
needs "Beal/beal_pair_search_five_large_04.ml";;
needs "Beal/beal_pair_search_five_large_05.ml";;
needs "Beal/beal_pair_search_five_large_06.ml";;
needs "Beal/beal_pair_search_five_large_07.ml";;
needs "Beal/beal_pair_search_five_large_08.ml";;
needs "Beal/beal_pair_search_five_large_09.ml";;
needs "Beal/beal_pair_search_five_large_10.ml";;
needs "Beal/beal_pair_search_five_large_11.ml";;
needs "Beal/beal_pair_search_five_large_12.ml";;
needs "Beal/beal_pair_search_five_large_13.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_PAIR_SEARCH_FIVE_LARGE_7 = beal_pst_large_seven ();;

let BEAL_PAIR_SEARCH_FIVE_LARGE = prove
 (`!k. beal_reduced_exponent k /\ 7 <= k /\ k <= 103
            ==> beal_pair_rect 3 5 k (2 EXP 129) (2 EXP 99)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:num` (beal_pst_all_five 129 99)) THEN
  ANTS_TAC THENL [BEAL_PST_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
