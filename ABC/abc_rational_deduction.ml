(* ========================================================================= *)
(* From finite lists to Theorem A: a coprime pair a + b = c reorders into    *)
(* a triple with the same c and product a b (ABC_RATIONAL_REORDER), and the  *)
(* finite-list assertion ABC_RATIONAL_FORBIDDEN implies the abc conjecture   *)
(* (deliberately ineffectively: the exceptional heights are bounded and      *)
(* absorbed into one constant).                                              *)
(*                                                                           *)
(* Encoding: triples as in ABC/abc_rational_base.ml, the conjecture as in    *)
(* ABC/abc_basic.ml. ABC_RATIONAL_DEDUCTION_EXCEPTIONAL_BOUND is an internal *)
(* lemma. The finite-list assertion is not a hypothesis: it is the theorem   *)
(* ABC_RATIONAL_FORBIDDEN of ABC/abc_rational_assembly.ml (which this file   *)
(* therefore also needs), cited inside the proof of                          *)
(* ABC_RATIONAL_DEDUCTION_EXCEPTIONAL_BOUND. So the deduction is the one     *)
(* theorem ABC_RATIONAL_REDUCTION, which states the proposition              *)
(* abc_conjecture.                                                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_list_aux.ml";;
needs "ABC/abc_rational_assembly.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_REORDER = prove
 (`!a b c:num.
        0 < a /\ 0 < b /\ a + b = c /\ coprime(a,b)
        ==> ?t. abc_rational_triple t /\ abc_rational_triple_c t = c /\
                abc_rational_triple_a t * abc_rational_triple_b t = a * b`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC(ARITH_RULE `a <= b \/ b <= a:num`) THENL
   [EXISTS_TAC `(a:num,b:num,c:num)`;
    EXISTS_TAC `(b:num,a:num,c:num)`] THEN
  REWRITE_TAC[abc_rational_triple; ABC_RATIONAL_TRIPLE_ABC] THEN
  ASM_MESON_TAC[COPRIME_SYM; ADD_SYM; MULT_SYM]);;

let ABC_RATIONAL_DEDUCTION_EXCEPTIONAL_BOUND = prove
 (`!et. &0 < et /\ et <= &1
            ==> ?B. !t. abc_rational_triple t /\
                        abc_rational_triple_r t <=
                        (&1 - et) * abc_rational_triple_h t
                        ==> abc_rational_triple_h t <= B`,
  MP_TAC ABC_RATIONAL_FORBIDDEN THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `et:real` ABC_RATIONAL_PARAM_CHOOSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:real#num#num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:real#num#num`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = abc_rational_param_length P` THEN
  ABBREV_TAC `sep = abc_scale_separation (abc_rational_param_scale P)` THEN
  SUBGOAL_THEN `&0 < sep` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_SCALE_SEPARATION_POS; ABC_RATIONAL_PARAM_SCALE];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ?tt:num->num#num#num.
          (!i. i < n ==> abc_rational_triple (tt i) /\
                         abc_rational_param_bad P (tt i)) /\
          abc_rational_param_spaced P n tt`
   (fun th -> ASM_MESON_TAC[th]) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[LT; abc_rational_param_spaced];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `tt:num->num#num#num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `&(abc_rational_param_k P) pow 3 +
    sum {i | i < n} (\i. sep * abc_rational_triple_h ((tt:num->num#num#num) i))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num#num#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. i < n ==> &0 <= sep * abc_rational_triple_h ((tt:num->num#num#num) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; ABC_RATIONAL_TRIPLE_H_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n ==> sep * abc_rational_triple_h ((tt:num->num#num#num) j) <=
                  sum {i | i < n} (\i. sep * abc_rational_triple_h (tt i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_BOUND; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i < n then (tt:num->num#num#num) i else u` THEN
  ASM_SMT_TAC[abc_rational_param_spaced; abc_rational_param_bad; SUM_POS_LE;
    REAL_POW_LE]);;

let ABC_RATIONAL_REDUCTION = prove
 (`abc_conjecture`,
  REWRITE_TAC[abc_conjecture] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e / (&1 + e)`
    ABC_RATIONAL_DEDUCTION_EXCEPTIONAL_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `exp(max B (&0))` THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_REORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `a * b * c =
    abc_rational_triple_a t * abc_rational_triple_b t * abc_rational_triple_c t`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[MULT_ASSOC]; ALL_TAC] THEN
  UNDISCH_TAC `abc_rational_triple_c t = c` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num#num#num`) THEN
  ASM_REWRITE_TAC[abc_rational_triple_h; abc_rational_triple_r] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_TRIPLE_CPOS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `abc_rational_triple_a t * abc_rational_triple_b t *
               abc_rational_triple_c t` ABC_RADICAL_POS) THEN
  SPEC_TAC(`abc_radical(abc_rational_triple_a t * abc_rational_triple_b t *
                        abc_rational_triple_c t)`,`r:num`) THEN
  SPEC_TAC(`abc_rational_triple_c t`,`cc:num`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
  REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[rpow; GSYM REAL_EXP_ADD] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
    [GSYM(MATCH_MP EXP_LOG th)]) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&0 <= log(&r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_POS];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 <= log(&r)` THEN
  UNDISCH_TAC
   `log (&r) <= (&1 - e / (&1 + e)) * log (&cc) ==> log (&cc) <= B` THEN
  SPEC_TAC(`log(&r)`,`y:real`) THEN SPEC_TAC(`log(&cc)`,`x:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&1 + e) * (&1 - e / (&1 + e)) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MP_TAC(REAL_ARITH `&0 <= max B (&0) /\ B <= max B (&0)`) THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `y <= (&1 - e / (&1 + e)) * x` THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `x < (&1 + e) * y` MP_TAC THENL
   [SUBGOAL_THEN `x = (&1 + e) * ((&1 - e / (&1 + e)) * x)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LID]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;
