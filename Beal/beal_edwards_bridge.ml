(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the height bound 2^270 from the two *)
(* interface inequalities, and the reduction of the exclusion of the         *)
(* signature to the predicate beal_edwards_bad.                              *)
(*                                                                           *)
(* Statements.                                                               *)
(* - BEAL_EDWARDS_LOG_CLOSE: for natural numbers m, b > 0 with 31 m <= 32 b, *)
(*   log m <= log b + 1/31.                                                  *)
(* - BEAL_EDWARDS_BOUND: a primitive sum t, n, q with t 3-full, n 4-full and *)
(*   q 5-full has MAX t (MAX n q) <= 2^270.                                  *)
(* - BEAL_EDWARDS_VIA_BAD: if there is no bad pair then beal_exclude 3 4 5.  *)
(*                                                                           *)
(* The proofs.                                                               *)
(* BEAL_EDWARDS_BOUND: let M be the maximum and suppose 2^270 < M, so        *)
(* 187 < log M (it uses 0.693147 < log 2). If M <= 32 t the first            *)
(* inequality of degree twelve (with q 4-full because 5-full, and            *)
(* 60 <= log M) gives                                                        *)
(*   2001/10000 log t <= 439/100 + log(sqrt n + sqrt q) / 3,                 *)
(* and log M <= 5 log 2 + log t, log(sqrt n + sqrt q) <= log 2 + log M / 2   *)
(* contradict 187 < log M (it uses log 2 < 0.693148; the margin is wide:     *)
(* these give log M < 159). Otherwise 32 t < M, and the bound of degree      *)
(* six (the theorem BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL) for the                *)
(* primitive sum q, n, t with the short weight (5, 25609/100000) and the     *)
(* long weight (4, 8986/100000) gives                                        *)
(*   25609/100000 log q + 8986/100000 log n <= log M / 3 + 2333/1000         *)
(* (the maximum with 10 is log M / 3); since one of n, q is M and the other  *)
(* is at least M - t >= 31/32 M, BEAL_EDWARDS_LOG_CLOSE bounds both          *)
(* logarithms from below by log M - 1/31, a contradiction with 187 < log M   *)
(* (these give log M < 185.9).                                               *)
(* BEAL_EDWARDS_VIA_BAD: from a primitive sum a^3, b^4, c^5 (all three       *)
(* orders of the equation) take (z,y) = (c,-a), (-c,-a) or (-c,a), so that   *)
(* z^5 + y^3 + b^4 = 0; the bases are positive and coprime, a^3 is 3-full    *)
(* etc. (BEAL_FULL_POW), and BEAL_EDWARDS_BOUND gives the height bound.      *)
(*                                                                           *)
(* No bound is a hypothesis: BEAL_EDWARDS_BOUND cites the theorems           *)
(* BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL (Beal/beal_cyclic_degree_six_bound.ml)   *)
(* and BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL                                   *)
(* (Beal/beal_cyclic_degree_twelve_estimate.ml; only its first conjunct is   *)
(* used here).                                                               *)
(*                                                                           *)
(* In the proofs: BEAL_EDWARDS_LOG_CLOSE goes through                        *)
(* log m <= log((1 + 1/31) b) and log(1 + x) <= x (LOG_LE); the bounds of    *)
(* log 2 have six digits (BEAL_CYCLIC_RATIONAL_LOG2_GT of                    *)
(* Beal/beal_cyclic_rational.ml and BEAL_EDWARDS_BRIDGE_LOG2_LT, both from   *)
(* LOG2_APPROX_32): the tightest step needs only 0.6926 < log 2. The helper  *)
(* lemmas of BEAL_EDWARDS_BOUND are BEAL_EDWARDS_BRIDGE_SQRT_SUM and _LOG_32 *)
(* (the two inequalities of logarithms of its first case), _MAX and _CLOSE   *)
(* (the largest of the three terms); BEAL_EDWARDS_BRIDGE_BAD is the common   *)
(* part of the three cases of BEAL_EDWARDS_VIA_BAD.                          *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml, Beal/beal_cyclic_bounds.ml,            *)
(* Beal/beal_pair_height.ml (BEAL_PAIR_BITS; through it                      *)
(* Beal/beal_cyclic_rational.ml: BEAL_CYCLIC_RATIONAL_LOG2_GT),              *)
(* Beal/beal_edwards_spec.ml (beal_edwards_bad),                             *)
(* Beal/beal_cyclic_degree_six_bound.ml (BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL),  *)
(* Beal/beal_cyclic_degree_twelve_estimate.ml                                *)
(* (BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL). Numerical input: LOG2_APPROX_32 of *)
(* Multivariate/cauchy.ml.                                                   *)
(* Priority: num (real and integer quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_pair_height.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_spec.ml";;
needs "Beal/beal_cyclic_degree_six_bound.ml";;
needs "Beal/beal_cyclic_degree_twelve_estimate.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Logarithms.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_LOG_CLOSE = prove
 (`!(m:num) (b:num).
        0 < m /\ 0 < b /\ 31 * m <= 32 * b
        ==> log(&m) <= log(&b) + &1 / &31`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `log((&1 + &1 / &31) * &b)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP];
    ASM_SIMP_TAC[LOG_MUL; REAL_OF_NUM_LT; REAL_ARITH `&0 < &1 + &1 / &31`] THEN
    ASM_SMT_TAC[LOG_LE]]);;

let BEAL_EDWARDS_BRIDGE_LOG2_LT = prove
 (`log(&2) < &693148 / &1000000`,
  ASM_SMT_TAC[LOG2_APPROX_32]);;

let BEAL_EDWARDS_BRIDGE_SQRT_SUM = prove
 (`!n q M. 0 < n /\ 0 < q /\ n <= M /\ q <= M
           ==> log(sqrt(&n) + sqrt(&q)) <= log(&2) + log(&M) / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &M` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&2) + log(&M) / &2 = log(&2 * sqrt(&M))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[LOG_MUL; SQRT_POS_LT; LOG_SQRT; REAL_ARITH `&0 < &2`];
    ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LT];
    MATCH_MP_TAC(REAL_ARITH
     `a <= m /\ b <= m ==> a + b <= &2 * m`) THEN
    ASM_SMT_TAC[SQRT_MONO_LE]]);;

let BEAL_EDWARDS_BRIDGE_LOG_32 = prove
 (`!M t. 0 < M /\ 0 < t /\ M <= 32 * t
         ==> log(&M) <= &5 * log(&2) + log(&t)`,
  ASM_SMT_TAC[LOG_MUL; LOG_POW; LOG_MONO_LE_IMP]);;

(* ------------------------------------------------------------------------- *)
(* The largest of the three terms.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_BRIDGE_MAX = prove
 (`!t n q. 0 < t
           ==> 0 < MAX t (MAX n q) /\ t <= MAX t (MAX n q) /\
               n <= MAX t (MAX n q) /\ q <= MAX t (MAX n q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN ARITH_TAC);;

let BEAL_EDWARDS_BRIDGE_CLOSE = prove
 (`!t n q. (t = n + q \/ n = t + q \/ q = t + n) /\
           32 * t < MAX t (MAX n q)
           ==> 31 * MAX t (MAX n q) <= 32 * n /\
               31 * MAX t (MAX n q) <= 32 * q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The height bound.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_BOUND = prove
 (`!(t:num) (n:num) (q:num).
            beal_primitive_sum t n q /\
            beal_full 3 t /\ beal_full 4 n /\ beal_full 5 q
            ==> MAX t (MAX n q) <= 2 EXP 270`,
  LABEL_TAC "d6" BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL THEN
  LABEL_TAC "d12" (CONJUNCT1 BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `0 < t /\ 0 < n /\ 0 < q /\ (t = n + q \/ n = t + q \/ q = t + n)`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
  THENL
   [ASM_SMT_TAC[beal_primitive_sum];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_BRIDGE_MAX) THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_BRIDGE_CLOSE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `M = MAX t (MAX n q)` THEN
  DISCH_THEN(LABEL_TAC "close") THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&187 < log(&M)` (LABEL_TAC "hi") THENL
   [MP_TAC(SPECL [`M:num`; `270`] BEAL_PAIR_BITS) THEN
    ASM_SMT_TAC[BEAL_CYCLIC_RATIONAL_LOG2_GT];
    ALL_TAC] THEN
  ASM_CASES_TAC `M <= 32 * t` THENL
   [REMOVE_THEN "d12" (MP_TAC o SPECL [`t:num`; `n:num`; `q:num`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[beal_log_ht; BEAL_FULL_MONO];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL BEAL_EDWARDS_BRIDGE_LOG_32) THEN
    ASM_SMT_TAC[BEAL_EDWARDS_BRIDGE_SQRT_SUM; BEAL_EDWARDS_BRIDGE_LOG2_LT];
    ALL_TAC] THEN
  REMOVE_THEN "close" MP_TAC THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN STRIP_TAC THEN
  REMOVE_THEN "d6" (MP_TAC o SPECL
   [`q:num`; `n:num`; `t:num`; `5`; `4`;
    `&25609 / &100000`; `&8986 / &100000`]) THEN
  ASM_SMT_TAC[BEAL_PRIMITIVE_SUM_CBA; beal_short_weight; beal_long_weight;
    beal_log_ht; MAX; BEAL_EDWARDS_LOG_CLOSE]);;

(* ------------------------------------------------------------------------- *)
(* The reduction to the predicate beal_edwards_bad.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_BRIDGE_BAD = prove
 (`!a b c (z:int) (y:int).
        0 < a /\ 0 < b /\ 0 < c /\ coprime(a,c) /\
        MAX (a EXP 3) (MAX (b EXP 4) (c EXP 5)) <= 2 EXP 270 /\
        abs z = &c /\ abs y = &a /\
        z pow 5 + y pow 3 + &b pow 4 = &0
        ==> beal_edwards_bad z y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_edwards_bad; beal_edwards_height] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ONCE_REWRITE_TAC[GSYM INT_COPRIME_LABS] THEN
    ONCE_REWRITE_TAC[GSYM INT_COPRIME_RABS] THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[INT_MAX_LE; INT_OF_NUM_POW; INT_OF_NUM_LE] THEN
    ASM_SMT_TAC[];
    EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[]]);;

let BEAL_EDWARDS_VIA_BAD = prove
 (`(!(z:int) (y:int). ~beal_edwards_bad z y)
   ==> beal_exclude 3 4 5`,
  ASSUME_TAC BEAL_EDWARDS_BOUND THEN DISCH_THEN(LABEL_TAC "contra") THEN
  REWRITE_TAC[beal_exclude] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a EXP 3`; `b EXP 4`; `c EXP 5`]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_primitive_sum]) THEN
  REWRITE_TAC[EXP_LT_0; COPRIME_LEXP; COPRIME_REXP; ARITH_EQ;
              GSYM LT_NZ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_FULL_POW; beal_primitive_sum; EXP_LT_0; COPRIME_LEXP;
    COPRIME_REXP; GSYM LT_NZ] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN MP_TAC o
    check (is_disj o concl)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_POW] THEN
  DISCH_TAC THENL
   [REMOVE_THEN "contra" (MP_TAC o SPECL [`&c:int`; `--(&a):int`]);
    REMOVE_THEN "contra" (MP_TAC o SPECL [`--(&c):int`; `--(&a):int`]);
    REMOVE_THEN "contra" (MP_TAC o SPECL [`--(&c):int`; `&a:int`])] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_EDWARDS_BRIDGE_BAD THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `c:num`] THEN
  ASM_SMT_TAC[]);;
