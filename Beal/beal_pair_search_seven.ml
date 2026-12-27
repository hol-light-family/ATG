(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. COMPUTATION:    *)
(* the second search, BEAL_PAIR_SEARCH_SEVEN.                                *)
(*                                                                           *)
(* Every row is proved by inference with the sieve of                        *)
(* Beal/beal_pair_search_tools.ml:                                           *)
(*                                                                           *)
(*   BEAL_PAIR_SEARCH_SEVEN :                                                *)
(*     |- !j k. beal_reduced_exponent j /\ beal_reduced_exponent k /\        *)
(*              7 <= j /\ j <= k /\ k <= 103                                 *)
(*              ==> beal_pair_rect 3 j k (2 EXP 102) (2 EXP 102)             *)
(*                                                                           *)
(* (for all reduced exponents 7 <= j <= k <= 103 the rectangle of            *)
(* Beal/beal_pair_rectangles.ml. No proposition names the statement;         *)
(* BEAL_PAIR_TWO_SEVEN of Beal/beal_pair.ml cites the theorem, so that file  *)
(* needs this one): 24 jobs, 300 rectangles, 27673 rows, the largest with    *)
(* two times 24346 candidates. The file prints its counts and its time       *)
(* (about 3 minutes).                                                        *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_search_tools.ml";;

prioritize_real();;
prioritize_num();;

let beal_pair_search_seven_start = beal_pst_start();;

List.iter (fun j -> beal_pst_rect_job 3 j 102 102 (beal_pst_exps j 103))
  (beal_pst_exps 7 103);;

beal_pst_report "beal_pair_search_seven" beal_pair_search_seven_start;;

let BEAL_PAIR_SEARCH_SEVEN = prove
 (`!j k. beal_reduced_exponent j /\ beal_reduced_exponent k /\
              7 <= j /\ j <= k /\ k <= 103
              ==> beal_pair_rect 3 j k (2 EXP 102) (2 EXP 102)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `j:num` (beal_pst_all_seven())) THEN
  ANTS_TAC THENL [BEAL_PST_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  ANTS_TAC THENL [BEAL_PST_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
