(* ========================================================================= *)
(* Grouping factors by exponent (section 4.2): a positive integer n is a     *)
(* product of powers g x ^ abc_rational_pow_idx x (x < E, exponents 1        *)
(* through E) whose bases cost at most log rad(n) + log n / E in total       *)
(* (ABC_RATIONAL_PROBES_EXISTS_FACTORS); the radical is multiplicative and   *)
(* its logarithm is additive on coprime arguments.                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The radical is abc_radical (ABC/abc_basic.ml).                          *)
(* - The factors are a bare function g:num->num (values for x < E matter)    *)
(*   with the predicate abc_rational_probes_factors E n g; that there are    *)
(*   factors is the existence of such a g. The logarithms are of positive    *)
(*   numbers (0 < g x, n is their product, rad >= 1), so plain log.          *)
(* - ABC_RATIONAL_PROBES_SPLIT_MULT and the lemmas on nproduct               *)
(*   (ABC_RATIONAL_PROBES_NPRODUCT_SWAP, _NPRODUCT_EXP, _LOG_NPRODUCT_EXP)   *)
(*   serve the proof of ABC_RATIONAL_PROBES_EXISTS_FACTORS.                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_rational_form.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_PROBES_RADICAL_MUL = prove
 (`!m n. coprime(m,n) ==> abc_radical(m * n) = abc_radical m * abc_radical n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_SMT_TAC[COPRIME_0; ABC_RADICAL_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SMT_TAC[COPRIME_0; ABC_RADICAL_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_RADICAL_ALT; MULT_EQ_0] THEN
  SUBGOAL_THEN `{p | prime p /\ p divides m * n} =
                {p | prime p /\ p divides m} UNION {p | prime p /\ p divides n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN
    MESON_TAC[PRIME_DIVPROD_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC NPRODUCT_UNION THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..m` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[DIVIDES_LE];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..n` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[DIVIDES_LE];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[COPRIME_PRIME; PRIME_1]]);;

let ABC_RATIONAL_PROBES_LOG_RADICAL_MUL = prove
 (`!m n. coprime(m,n)
         ==> log(&(abc_radical(m * n))) =
             log(&(abc_radical m)) + log(&(abc_radical n))`,
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_RADICAL_MUL; REAL_OF_NUM_MUL; LOG_MUL; ABC_RADICAL_REAL_POS]);;

let abc_rational_probes_factors = new_definition
 `abc_rational_probes_factors (E:num) (n:num) (g:num->num) <=>
    (!x. x < E ==> 0 < g x) /\
    nproduct {x | x < E} (\x. g x EXP abc_rational_pow_idx x) = n /\
    sum {x | x < E} (\x. log(&(g x))) <=
    log(&(abc_radical n)) + log(&n) / &E`;;

let ABC_RATIONAL_PROBES_SPLIT_MULT = prove
 (`!E k. 0 < E
         ==> ?m:num->num.
               nsum {x | x < E} (\x. m x * abc_rational_pow_idx x) = k /\
               nsum {x | x < E} m * E <= E + k`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [EXISTS_TAC `\x:num. 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; NSUM_0] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\x. (if x = E - 1 then (k - 1) DIV E else 0) +
                  (if x = (k - 1) MOD E then 1 else 0)` THEN
  REWRITE_TAC[RIGHT_ADD_DISTRIB] THEN
  SIMP_TAC[NSUM_ADD; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; MULT_CLAUSES] THEN
  REWRITE_TAC[NSUM_DELTA; IN_ELIM_THM; abc_rational_pow_idx] THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < E ==> E - 1 < E`; MOD_LT_EQ;
               ARITH_RULE `0 < E ==> ~(E = 0)`;
               ARITH_RULE `0 < E ==> E - 1 + 1 = E`] THEN
  ASM_SIMP_TAC[NSUM_DELTA; IN_ELIM_THM; ARITH_RULE `0 < E ==> E - 1 < E`;
               MOD_LT_EQ; ARITH_RULE `0 < E ==> ~(E = 0)`] THEN
  ASM_SMT_TAC[]);;

let ABC_RATIONAL_PROBES_NPRODUCT_SWAP = prove
 (`!f:A->B->num s t.
      FINITE s /\ FINITE t
      ==> nproduct s (\i. nproduct t (f i)) = nproduct t (\j. nproduct s (\i. f i j))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; NPRODUCT_ONE; NPRODUCT_MUL; ETA_AX]);;

let ABC_RATIONAL_PROBES_NPRODUCT_EXP = prove
 (`!(f:A->num) k s. FINITE s ==> nproduct s (\x. f x EXP k) = nproduct s f EXP k`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; EXP_ONE; MULT_EXP]);;

let ABC_RATIONAL_PROBES_LOG_NPRODUCT_EXP = prove
 (`!(s:num->bool) (a:num->num).
        FINITE s /\ (!p. p IN s ==> 0 < p)
        ==> log(&(nproduct s (\p. p EXP a p))) = sum s (\p. &(a p) * log(&p))`,
  ASM_SMT_TAC[REAL_OF_NUM_NPRODUCT; LOG_PRODUCT; EXP_LT_0; SUM_EQ; REAL_OF_NUM_POW;
    LOG_POW]);;

let ABC_RATIONAL_PROBES_EXISTS_FACTORS = prove
 (`!E n. 0 < E /\ 0 < n ==> ?g. abc_rational_probes_factors E n g`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {p | prime p /\ p divides n}` THEN
  SUBGOAL_THEN `FINITE (S:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `0..n` THEN REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
    ASM_MESON_TAC[DIVIDES_LE; LE_0; ARITH_RULE `0 < n ==> ~(n = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN S ==> 0 < p` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ?m:num->num.
          nsum {x | x < E} (\x. m x * abc_rational_pow_idx x) = index p n /\
          nsum {x | x < E} m * E <= E + index p n`
  MP_TAC THENL [ASM_SMT_TAC[ABC_RATIONAL_PROBES_SPLIT_MULT]; ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:num->num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x:num. nproduct S (\p. p EXP (mm:num->num->num) p x)` THEN
  REWRITE_TAC[abc_rational_probes_factors] THEN
  REPEAT CONJ_TAC THENL
  [ASM_SMT_TAC[NPRODUCT_POS_LT; EXP_LT_0];
   SUBGOAL_THEN
   `!x. nproduct S (\p. p EXP (mm:num->num->num) p x) EXP abc_rational_pow_idx x =
        nproduct S (\p. p EXP (mm p x * abc_rational_pow_idx x))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM ABC_RATIONAL_PROBES_NPRODUCT_EXP; EXP_EXP];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_RATIONAL_PROBES_NPRODUCT_SWAP o
    lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM EXP_NSUM; FINITE_NUMSEG_LT] THEN
  EXPAND_TAC "S" THEN MATCH_MP_TAC PRIME_FACTORIZATION THEN ASM_ARITH_TAC;
   ASM_SIMP_TAC[ABC_RATIONAL_PROBES_LOG_NPRODUCT_EXP] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUM_RMUL] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM; FINITE_NUMSEG_LT] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&(abc_radical n)) = sum S (\p. log(&p))` SUBST1_TAC THENL
   [ASM_SMT_TAC[ABC_RADICAL_ALT; REAL_OF_NUM_NPRODUCT; LOG_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&n) = sum S (\p. &(index p n) * log(&p))` SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP PRIME_FACTORIZATION (ASSUME `~(n = 0)`))] THEN
    ASM_SIMP_TAC[ABC_RATIONAL_PROBES_LOG_NPRODUCT_EXP];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum S (\p. (&1 + &(index p n) / &E) * log(&p))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_LE_RDIV_EQ; REAL_ARITH `&0 < e ==> (a <= &1 + b / e <=> a - &1 <= b / e)`] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPEC `p:num`) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD; ETA_AX] THEN
      REAL_ARITH_TAC;
      ASM_SMT_TAC[LOG_POS]];
    ASM_SMT_TAC[SUM_ADD; real_div; SUM_RMUL; REAL_EQ_IMP_LE; SUM_EQ]]]);;

let ABC_RATIONAL_PROBES_FACTORS_LOG_NONNEG = prove
 (`!E n g x.
        abc_rational_probes_factors E n g /\ x < E ==> &0 <= log(&(g x))`,
  ASM_SMT_TAC[abc_rational_probes_factors; LOG_POS]);;

let ABC_RATIONAL_PROBES_FACTORS_LOG_PROD = prove
 (`!E n g (v:num->num).
        abc_rational_probes_factors E n g
        ==> log(&(nproduct {x | x < E} (\x. g x EXP v x))) =
            sum {x | x < E} (\x. &(v x) * log(&(g x)))`,
  REWRITE_TAC[abc_rational_probes_factors] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[REAL_OF_NUM_NPRODUCT; FINITE_NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LOG_PRODUCT o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_OF_NUM_LT; EXP_LT_0;
               ARITH_RULE `0 < p ==> ~(p = 0)`] THEN
  ASM_SMT_TAC[SUM_EQ; REAL_OF_NUM_POW; LOG_POW]);;

let ABC_RATIONAL_PROBES_FACTORS_SUM_LOG = prove
 (`!E n g.
        abc_rational_probes_factors E n g
        ==> sum {x | x < E} (\x. &(abc_rational_pow_idx x) * log(&(g x))) =
            log(&n)`,
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_FACTORS_LOG_PROD; abc_rational_probes_factors]);;

let ABC_RATIONAL_PROBES_FACTORS_LOG_LE = prove
 (`!E n g x.
        abc_rational_probes_factors E n g /\ x < E
        ==> log(&(g x)) <= log(&n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP ABC_RATIONAL_PROBES_FACTORS_SUM_LOG) THEN
  TRANS_TAC REAL_LE_TRANS `&(abc_rational_pow_idx x) * log(&(g x))` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; ABC_RATIONAL_PROBES_FACTORS_LOG_NONNEG; ABC_RATIONAL_POW_IDX_POS];
    MP_TAC(ISPECL [`\y. &(abc_rational_pow_idx y) * log(&((g:num->num) y))`;
                   `sum {y | y < E} (\y. &(abc_rational_pow_idx y) * log(&((g:num->num) y)))`;
                   `{y:num | y < E}`] SUM_POS_BOUND) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_NUMSEG_LT; REAL_LE_MUL; ABC_RATIONAL_PROBES_FACTORS_LOG_NONNEG];
      DISCH_THEN(MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[IN_ELIM_THM]]]);;
