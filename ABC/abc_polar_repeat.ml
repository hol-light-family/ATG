(* ========================================================================= *)
(* Reindexing and repeating the rows of a matrix preserve the moment         *)
(* conditions (ABC_POLAR_MOMENTS_REINDEX, ABC_POLAR_MOMENTS_REPLICATE).      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index sets are finite carrier sets as in ABC/abc_polar_moments.ml.  *)
(*   The reindexing is a bijection BIJ e TT II; the rows are repeated over   *)
(*   TT CROSS II, with the matrix \x. A (SND x).                             *)
(* - Finiteness hypotheses are explicit.                                     *)
(* - Internal lemma: ABC_POLAR_MOMENTS_CROSS_SUM (sums over TT CROSS II of   *)
(*   functions of the second component).                                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_moments.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_POLAR_MOMENTS_CROSS_SUM = prove
 (`!(TT:C->bool) (II:A->bool) (G:A->real).
        FINITE TT /\ FINITE II
        ==> sum (TT CROSS II) (\x. G (SND x)) = &(CARD TT) * sum II G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`TT:C->bool`; `\i:C. (II:A->bool)`;
                 `\(i:C) (j:A). (G:A->real) j`] SUM_SUM_PRODUCT) THEN
  ASM_SIMP_TAC[ETA_AX; SUM_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CROSS] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]);;

let ABC_POLAR_MOMENTS_REINDEX = prove
 (`!(II:A->bool) (JJ:B->bool) (TT:C->bool) (A:A->B->int) (e:C->A).
        FINITE II /\ BIJ e TT II /\ abc_polar_moments II JJ A
        ==> abc_polar_moments TT JJ (\t. A (e t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; abc_polar_moments] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (e:C->A) TT = II` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`!x:A. x IN II ==> ?y:C. y IN TT /\ e y = x`;
      `!x:C. x IN TT ==> (e:C->A) x IN II`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(TT:C->bool) = CARD(II:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ; FINITE_IMAGE_INJ_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!g:A->real. sum TT (\t:C. g (e t)) = sum II g`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
   [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF]);;

let ABC_POLAR_MOMENTS_REPLICATE = prove
 (`!(II:A->bool) (JJ:B->bool) (TT:C->bool) (A:A->B->int).
        FINITE TT /\ FINITE II /\ abc_polar_moments II JJ A
        ==> abc_polar_moments (TT CROSS II) JJ (\x. A (SND x))`,
  REWRITE_TAC[abc_polar_moments] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CARD_CROSS; GSYM REAL_OF_NUM_MUL; ABC_POLAR_MOMENTS_CROSS_SUM]
  THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD(TT:C->bool)) *
    (&3 * &(CARD(II:A->bool)) * sum JJ (\j. (v:B->real) j pow 2) pow 2)` THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;
