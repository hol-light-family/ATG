(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. A computation:  *)
(* the third search, BEAL_PAIR_SEARCH_FIVE_SMALL. Every row is proved by     *)
(* inference with the sieve of Beal/beal_pair_search_tools.ml:               *)
(*                                                                           *)
(*   BEAL_PAIR_SEARCH_FIVE_SMALL :                                           *)
(*     |- !k. beal_reduced_exponent k /\ 7 <= k /\ k <= 103                  *)
(*            ==> beal_pair_rect 3 5 k (2 EXP 75) (2 EXP 102)                *)
(*                                                                           *)
(* (for all reduced exponents 7 <= k <= 103 the rectangle of                 *)
(* Beal/beal_pair_rectangles.ml. No proposition names the statement;         *)
(* BEAL_PAIR_ONE_FIFTH of Beal/beal_pair.ml cites the theorem, so that file  *)
(* needs this one): 24 rectangles, 25385 rows of two times 32767             *)
(* candidates. The file prints its counts and its time (about 3 minutes).    *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_search_tools.ml";;

prioritize_real();;
prioritize_num();;

let beal_pair_search_five_small_start = beal_pst_start();;

beal_pst_rect_job 3 5 75 102 (beal_pst_exps 7 103);;

beal_pst_report "beal_pair_search_five_small" beal_pair_search_five_small_start;;

let BEAL_PAIR_SEARCH_FIVE_SMALL = prove
 (`!k. beal_reduced_exponent k /\ 7 <= k /\ k <= 103
            ==> beal_pair_rect 3 5 k (2 EXP 75) (2 EXP 102)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:num` (beal_pst_all_five 75 102)) THEN
  ANTS_TAC THENL [BEAL_PST_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
