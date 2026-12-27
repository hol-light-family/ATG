(* ========================================================================= *)
(* The abc conjecture. For every real e > 0:                                 *)
(* - ABC_ABC_VARIANTS_LT_CONSTANT_MUL: there is a constant C with            *)
(*   c < C times rad(abc) rpow (1 + e) for all pairwise coprime positive     *)
(*   a, b, c with a + b = c;                                                 *)
(* - ABC_ABC: only finitely many such triples (a,b,c) in num#num#num have    *)
(*   rad(abc) rpow (1 + e) < c;                                              *)
(* - ABC_ABC_VARIANTS_QUALITY: only finitely many have quality > 1 + e.      *)
(*                                                                           *)
(* The proof follows the formal proof in Lean 4 published at                 *)
(* github.com/openai/math.                                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The radical is abc_radical of ABC/abc_basic.ml (abc_radical 0 = 1).     *)
(* - Pairwise coprime is pairwise (\x y. coprime(x,y)) {a,b,c}; pairwise is  *)
(*   the predicate of the HOL Light library of sets (distinct members        *)
(*   only).                                                                  *)
(* - Real powers are rpow; the base is a positive real here.                 *)
(* - The quality abc_quality a b c is the quotient of the logarithms of c    *)
(*   and of rad(abc), with lib_rlog (Tensor/lib_real_log.ml) for the         *)
(*   logarithm, which is 0 at 0.                                             *)
(* - The sets of triples are written with explicit binders a,b,c.            *)
(* - Lemmas: ABC_MAIN_COPRIME (coprime a b from the pairwise condition),     *)
(*   ABC_MAIN_BOUND and ABC_MAIN_QUALITY_BOUND (the real inequalities of     *)
(*   the proofs of ABC_ABC and of ABC_ABC_VARIANTS_QUALITY).                 *)
(* - The proof of ABC_ABC_VARIANTS_LT_CONSTANT_MUL begins with the abc       *)
(*   conjecture in the form of ABC/abc_basic.ml: the theorem                 *)
(*   ABC_RATIONAL_REDUCTION (ABC/abc_rational_deduction.ml), which states    *)
(*   the proposition abc_conjecture.                                         *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_rational_probes_grouping.ml";;
needs "ABC/abc_rational_reduction.ml";;
needs "ABC/abc_finite_obstruction.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Quality of a triple.                                                      *)
(* ------------------------------------------------------------------------- *)

let abc_quality = new_definition
 `abc_quality (a:num) (b:num) (c:num) =
    lib_rlog(&c) / lib_rlog(&(abc_radical(a * b * c)))`;;

(* ------------------------------------------------------------------------- *)
(* The form with a constant.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_MAIN_COPRIME = prove
 (`!a b c:num.
        0 < b /\ pairwise (\x y. coprime(x,y)) {a,b,c} /\ a + b = c
        ==> coprime(a,b)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `c:num`] o REWRITE_RULE[pairwise]) THEN
  REWRITE_TAC[IN_INSERT] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "c" THEN CONV_TAC NUMBER_RULE);;

let ABC_ABC_VARIANTS_LT_CONSTANT_MUL = prove
 (`!e:real.
        &0 < e
        ==> ?C:real.
              !a b c:num.
                0 < a /\ 0 < b /\ 0 < c /\
                pairwise (\x y. coprime(x,y)) {a,b,c} /\
                a + b = c
                ==> &c < C * &(abc_radical(a * b * c)) rpow (&1 + e)`,
  MP_TAC ABC_RATIONAL_REDUCTION THEN
  REWRITE_TAC[abc_conjecture] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `K + &1` THEN ASM_SMT_TAC[ABC_MAIN_COPRIME; RPOW_POS_LT;
    ABC_RADICAL_REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many exceptions.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_MAIN_BOUND = prove
 (`!K e R c N:real.
        &0 < e /\ &0 < R /\ &0 < c /\
        c < K * R rpow (&1 + e / &2) /\
        R rpow (&1 + e) < c /\
        K * (K rpow inv(e / &2)) rpow (&1 + e / &2) < N
        ==> c < N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `R rpow (e / &2) < K` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R rpow (e / &2)`; `K:real`; `R rpow (&1 + e / &2)`]
      REAL_LT_RMUL_EQ) THEN
    ASM_SMT_TAC[RPOW_ADD; RPOW_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `R < K rpow inv(e / &2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(R rpow (e / &2)) rpow inv(e / &2) = R`
     (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THENL
     [ASM_SMT_TAC[RPOW_RPOW; REAL_MUL_RINV; RPOW_POW];
      ASM_SMT_TAC[RPOW_LT2; RPOW_POS_LT; REAL_LT_INV]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LT_TRANS `K * R rpow (&1 + e / &2)` THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC REAL_LT_TRANS `K * (K rpow inv(e / &2)) rpow (&1 + e / &2)` THEN
  ASM_SMT_TAC[REAL_LT_LMUL; RPOW_LT2; RPOW_POS_LT]);;

let ABC_ABC = prove
 (`!e:real.
        &0 < e
        ==> FINITE {(a,b,c) | a,b,c |
                    0 < a /\ 0 < b /\ 0 < c /\
                    pairwise (\x y. coprime(x,y)) {a,b,c} /\
                    a + b = c /\
                    &(abc_radical(a * b * c)) rpow (&1 + e) < &c}`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e / &2` ABC_ABC_VARIANTS_LT_CONSTANT_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `K:real`) THEN
  X_CHOOSE_TAC `N:num`
   (SPEC `K * (K rpow inv(e / &2)) rpow (&1 + e / &2)` REAL_ARCH_LT) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(0..N) CROSS (0..N) CROSS (0..N)` THEN
  ASM_SMT_TAC[FINITE_CROSS; FINITE_NUMSEG; IN_CROSS;
    IN_NUMSEG; ABC_MAIN_BOUND; ABC_RADICAL_REAL_POS]);;

let ABC_MAIN_QUALITY_BOUND = prove
 (`!e R c:real.
        &0 < e /\ &1 <= R /\ &1 < c /\ lib_rlog c / lib_rlog R > &1 + e
        ==> R rpow (&1 + e) < c`,
  ASM_SMT_TAC[LIB_RLOG_POS; real_gt; LOG_POS; real_div; REAL_INV_0;
    LOG_MONO_LT; LOG_RPOW; REAL_LT_RDIV_EQ]);;

let ABC_ABC_VARIANTS_QUALITY = prove
 (`!e:real.
        &0 < e
        ==> FINITE {(a,b,c) | a,b,c |
                    0 < a /\ 0 < b /\ 0 < c /\
                    pairwise (\x y. coprime(x,y)) {a,b,c} /\
                    a + b = c /\
                    abc_quality a b c > &1 + e}`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[ABC_ABC; ABC_MAIN_QUALITY_BOUND; abc_quality; ABC_RADICAL_POS]);;
