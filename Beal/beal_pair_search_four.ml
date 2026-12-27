(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases. The first       *)
(* search:                                                                   *)
(*                                                                           *)
(*   BEAL_PAIR_SEARCH_FOUR :                                                 *)
(*     |- !i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\      *)
(*                beal_reduced_exponent k /\                                 *)
(*                4 <= i /\ i <= j /\ j <= k /\ 5 <= k /\ k <= 73            *)
(*                ==> beal_pair_rect i j k (2 EXP 74) (2 EXP 74)             *)
(*                                                                           *)
(* (for all reduced exponents 4 <= i <= j <= k <= 73 with 5 <= k the         *)
(* rectangle of Beal/beal_pair_rectangles.ml. No proposition names the       *)
(* statement; BEAL_PAIR_ALL_FOUR of Beal/beal_pair.ml cites the theorem, so  *)
(* that file needs this one). The 1539 rectangles are proved by the three    *)
(* computation files that this file needs                                    *)
(* (Beal/beal_pair_search_four_a.ml, _b.ml, _c.ml: about 15 minutes          *)
(* together); this file only assembles them by the case analysis over the    *)
(* reduced exponents (BEAL_PAIR_MEM_EXPS, BEAL_PS_CASES, through             *)
(* beal_pst_all_four and BEAL_PST_MEM_TAC of                                 *)
(* Beal/beal_pair_search_tools.ml).                                          *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_search_tools.ml";;
needs "Beal/beal_pair_search_four_a.ml";;
needs "Beal/beal_pair_search_four_b.ml";;
needs "Beal/beal_pair_search_four_c.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_PAIR_SEARCH_FOUR = prove
 (`!i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\
                beal_reduced_exponent k /\
                4 <= i /\ i <= j /\ j <= k /\ 5 <= k /\ k <= 73
                ==> beal_pair_rect i j k (2 EXP 74) (2 EXP 74)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `i:num` (beal_pst_all_four())) THEN
  ANTS_TAC THENL [BEAL_PST_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [BEAL_PST_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  ANTS_TAC THENL [BEAL_PST_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
