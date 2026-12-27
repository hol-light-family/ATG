(* ========================================================================= *)
(* Counting sector totals. The number of degrees below n times a degree      *)
(* tuple d grows subexponentially in n (a product of linear factors:         *)
(* RH_GRADED_COUNT_CARD), so the logarithmic overhead of summing over        *)
(* totals vanishes after dividing by the length n (RH_GRADED_COUNT).         *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_word.ml).                                 *)
(*  - A degree tuple is a pair of type (X->num)#(I->num); the finiteness     *)
(*    of the two supports is a hypothesis where needed.                      *)
(*  - n times d is rh_graded_deg_nsmul n d (componentwise multiplication);   *)
(*    the set of the degrees below d (componentwise order) is                *)
(*    rh_graded_deg_iic d.                                                   *)
(*  - The limit is stated as ---> &0 sequentially.                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_word.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_graded_deg_nsmul = new_definition
 `rh_graded_deg_nsmul (n:num) (d:(X->num)#(I->num)) =
    ((\x. n * FST d x),(\i. n * SND d i))`;;

let rh_graded_deg_iic = new_definition
 `rh_graded_deg_iic (d:(X->num)#(I->num)) =
    {e:(X->num)#(I->num) | (!x. FST e x <= FST d x) /\
                           (!i. SND e i <= SND d i)}`;;

let RH_GRADED_COUNT_CARD = prove
 (`!d:(X->num)#(I->num).
        FINITE {x | ~(FST d x = 0)} /\ FINITE {i | ~(SND d i = 0)}
        ==> ?D k. !n.
              FINITE (rh_graded_deg_iic (rh_graded_deg_nsmul n d)) /\
              1 <= CARD (rh_graded_deg_iic (rh_graded_deg_nsmul n d)) /\
              CARD (rh_graded_deg_iic (rh_graded_deg_nsmul n d))
                <= (n * D + 1) EXP k`,
  GEN_TAC THEN
  ABBREV_TAC `sx = {x:X | ~(FST (d:(X->num)#(I->num)) x = 0)}` THEN
  ABBREV_TAC `si = {i:I | ~(SND (d:(X->num)#(I->num)) i = 0)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?D. (!x:X. FST (d:(X->num)#(I->num)) x <= D) /\
                    (!i:I. SND d i <= D)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (FST (d:(X->num)#(I->num))) sx UNION
                  IMAGE (SND d) si` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `D:num`) THEN EXISTS_TAC `D:num` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:X` THEN
      ASM_CASES_TAC `FST (d:(X->num)#(I->num)) (x:X) = 0` THEN
      ASM_REWRITE_TAC[LE_0] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN
      EXISTS_TAC `x:X` THEN EXPAND_TAC "sx" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `i:I` THEN
      ASM_CASES_TAC `SND (d:(X->num)#(I->num)) (i:I) = 0` THEN
      ASM_REWRITE_TAC[LE_0] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `i:I` THEN EXPAND_TAC "si" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`D:num`; `CARD(sx:X->bool) + CARD(si:I->bool)`] THEN
  X_GEN_TAC `n:num` THEN
  ABBREV_TAC `A = {f:X->num | (!x. x IN sx ==> f x IN {m | m <= n * D}) /\
                              (!x. ~(x IN sx) ==> f x = 0)}` THEN
  ABBREV_TAC `B = {g:I->num | (!i. i IN si ==> g i IN {m | m <= n * D}) /\
                              (!i. ~(i IN si) ==> g i = 0)}` THEN
  SUBGOAL_THEN `(A:(X->num)->bool) HAS_SIZE (n * D + 1) EXP CARD(sx:X->bool) /\
                (B:(I->num)->bool) HAS_SIZE (n * D + 1) EXP CARD(si:I->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN
    ASM_SMT_TAC[HAS_SIZE; NUMSEG_LE; HAS_SIZE_NUMSEG; SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_deg_iic (rh_graded_deg_nsmul n (d:(X->num)#(I->num))) SUBSET
    (A:(X->num)->bool) CROSS (B:(I->num)->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"; "sx"; "si"] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; rh_graded_deg_iic;
                rh_graded_deg_nsmul; IN_ELIM_THM] THEN
    ASM_SMT_TAC[LE_TRANS; LE_MULT_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE ((A:(X->num)->bool) CROSS (B:(I->num)->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_CROSS; HAS_SIZE]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_SUBSET] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0;
      GSYM MEMBER_NOT_EMPTY; FINITE_SUBSET] THEN
    EXISTS_TAC `(\x:X. 0),(\i:I. 0)` THEN
    REWRITE_TAC[rh_graded_deg_iic; IN_ELIM_THM; LE_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_SUBSET; HAS_SIZE; CARD_CROSS; EXP_ADD]);;

let RH_GRADED_COUNT = prove
 (`!d:(X->num)#(I->num).
        FINITE {x | ~(FST d x = 0)} /\ FINITE {i | ~(SND d i = 0)}
        ==> ((\n. log(&(CARD(rh_graded_deg_iic (rh_graded_deg_nsmul n d)))) /
                  &n) ---> &0) sequentially`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_GRADED_COUNT_CARD) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num` (X_CHOOSE_TAC `k:num`)) THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. &k * (log(&n) / &n) + (&k * log(&(D + 1))) * inv(&n)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_ADD THEN ASM_SMT_TAC[REALLIM_NULL_LMUL;
      REALLIM_LOG_OVER_N; REALLIM_1_OVER_N]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  ABBREV_TAC `c = CARD(rh_graded_deg_iic
                    (rh_graded_deg_nsmul n (d:(X->num)#(I->num))))` THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&c)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `log(&c) <= &k * (log(&n) + log(&(D + 1)))` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&((n * D + 1) EXP k))` THEN
   ASM_SMT_TAC[REAL_OF_NUM_POW; LOG_POW; REAL_LE_LMUL;
     LOG_MUL; LOG_MONO_LE_IMP; REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&k * (log(&n) / &n) + (&k * log(&(D + 1))) * inv(&n) =
                (&k * (log(&n) + log(&(D + 1)))) / &n`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_LE_DIV2_EQ] THEN
  ASM_REAL_ARITH_TAC);;
