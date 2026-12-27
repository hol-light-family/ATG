(* ========================================================================= *)
(* The arithmetic half of the criterion of Schneider and Lang: the           *)
(* auxiliary polynomial and the lower bound for a nonzero value.             *)
(*                                                                           *)
(* Purpose: let K = Q(theta) be a number field of degree d, theta = r 1 an   *)
(* algebraic integer given with its minimal polynomial (nf_data d c r), and  *)
(* let f 1, ..., f N be functions on an open set u whose derivatives are     *)
(* integer polynomials in f 1, ..., f N (f i' = P i (f), intpoly). Let       *)
(* w 1, ..., w m be points of u at which all f i take values in K, written   *)
(* with a common denominator D as integer polynomials of degree < d in       *)
(* theta. For integers x a b put                                             *)
(*   F(z) = sum_(a,b < L) x a b (f 1 z)^a (f 2 z)^b.                         *)
(* Then D^e times a derivative of order t <= T of a monomial f 1^a f 2^b     *)
(* (a, b <= T) at a point w k is the value at theta of an integer            *)
(* polynomial of degree <= e1 T and of size <= T^T exp(c T), with e, e1, c   *)
(* depending only on the data (SLA_EQUATIONS). Two consequences:             *)
(* (1) by the lemma of Siegel there are integers x a b, not all zero, of     *)
(*     absolute value <= exp(T log T + c0 T), such that F vanishes to order  *)
(*     >= T at all the points w k, as soon as the number L^2 of unknowns is  *)
(*     at least 2 d m T (SCHNEIDER_LANG_AUXILIARY);                          *)
(* (2) by the inequality of Liouville a derivative of order T of F that is   *)
(*     not zero at a point w k has absolute value at least                   *)
(*     exp(-((d - 1) (log X + T log T) + c1 T)) when the integers x a b are  *)
(*     bounded by X (SCHNEIDER_LANG_LIOUVILLE).                              *)
(*                                                                           *)
(* Main results: SCHNEIDER_LANG_AUXILIARY, SCHNEIDER_LANG_LIOUVILLE;         *)
(*   SLA_COMPOSE (an integer polynomial in integer polynomials), SLA_VALUE   *)
(*   (the value of an integer polynomial at points with a common             *)
(*   denominator), SLA_EQUATIONS, SLA_HIGHER_DERIVATIVE_VSUM2 (higher        *)
(*   derivatives of a finite double sum with constant coefficients).         *)
(*                                                                           *)
(* Sources: S. Lang, Introduction to Transcendental Numbers, and S. Lang,    *)
(*   Algebra, Appendix 1 (the theorem of Schneider and Lang);                *)
(*   M. Waldschmidt, Auxiliary functions in transcendental number theory,    *)
(*   Section 3.1.3 (the criterion of Schneider and Lang, Theorem 3.4, and    *)
(*   the sketch of its proof); A. Baker, Transcendental Number Theory,       *)
(*   Ch. 2, Lemma 1 (the lemma of Siegel).                                   *)
(*                                                                           *)
(* Uses: Baker/intpoly.ml (intpoly and its closure properties),              *)
(*   Baker/siegel.ml (ALGEBRAIC_SIEGEL), Baker/liouville_inequality.ml       *)
(*   (INTPOLY_SCALE, INTPOLY_LIOUVILLE), Baker/nf_defs.ml (nf_data),         *)
(*   Baker/extrap.ml (HIGHER_COMPLEX_DERIVATIVE_VSUM), Baker/delta.ml        *)
(*   (HIGHER_COMPLEX_DERIVATIVE_LMUL), Baker/lemmas.ml (REAL_LE_1_MUL),      *)
(*   Baker/schneider_lang_diff.ml (INTPOLY_HIGHER_DERIVATIVE_MONOMIAL,       *)
(*   SLD_MONOMIAL_12).                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

needs "Baker/siegel.ml";;
needs "Baker/liouville_inequality.ml";;
needs "Baker/nf_defs.ml";;
needs "Baker/extrap.ml";;
needs "Baker/schneider_lang_diff.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Powers of a positive real number as exponentials.                         *)
(* ------------------------------------------------------------------------- *)

let SLA_POW_EXP = prove
 (`!x n. &0 < x ==> x pow n = exp(&n * log x)`,
  SIMP_TAC[REAL_EXP_N; EXP_LOG]);;

(* ------------------------------------------------------------------------- *)
(* The primitive element theta = r 1 of a number field given by nf_data is   *)
(* a root of the integer polynomial sum_(j <= d) c j z^j with leading        *)
(* coefficient 1; the coefficients are cut off beyond the degree and         *)
(* bounded by a common bound h for the abs(c j), j <= d.                     *)
(* ------------------------------------------------------------------------- *)

let SLA_NF_ROOT = prove
 (`!d c (r:num->complex).
        nf_data d c r
        ==> 1 <= d /\
            ?a h. &1 <= h /\ (!j. integer(a j) /\ abs(a j) <= h) /\
                  a d = &1 /\
                  vsum (0..d) (\j. Cx(a j) * r 1 pow j) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_data] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\j. abs((c:num->real) j)`; `0..d`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(X_CHOOSE_TAC `h:real`) THEN
  MAP_EVERY EXISTS_TAC
   [`\j. if j <= d then (c:num->real) j else &0`; `h:real`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN
    ASM_REWRITE_TAC[LE_REFL; REAL_ABS_NUM];
    ASM_SMT_TAC[INTEGER_CLOSED];
    REWRITE_TAC[MESON[]
     `Cx(if p then x else y) = if p then Cx x else Cx y`] THEN
    ASM_SIMP_TAC[COMPLEX_POLYFUN_TRUNCATE; LE_REFL; CPRODUCT_EQ_0;
      FINITE_NUMSEG] THEN
    EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_REFL; COMPLEX_SUB_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial sum_(j <= d) q j x^j with integer coefficients, as an        *)
(* integer polynomial in the one variable x 0.                               *)
(* ------------------------------------------------------------------------- *)

let SLA_UNIVARIATE = prove
 (`!q d B. (!j. integer(q j)) /\ sum (0..d) (\j. abs(q j)) <= B
           ==> intpoly {0} (\r. d) B
                       (\x. vsum (0..d) (\j. Cx(q j) * x 0 pow j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[intpoly] THEN
  MAP_EVERY EXISTS_TAC [`0..d`; `q:num->real`; `\(k:num) (r:num). k`] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; CPRODUCT_SING]);;

(* ------------------------------------------------------------------------- *)
(* Substitution: an integer polynomial g in the variables x r (r IN v), of   *)
(* total degree bound E = sum_r n r and size b, evaluated at integer         *)
(* polynomials Q r of degree <= n' i in the variables of v' and size         *)
(* <= b' (b' >= 1), is an integer polynomial of degree <= E n' i and size    *)
(* <= b b'^E.                                                                *)
(* ------------------------------------------------------------------------- *)

let SLA_COMPOSE = prove
 (`!v n b g v' n' b' (Q:num->(num->complex)->complex).
        FINITE v /\ FINITE v' /\ intpoly v n b g /\ &1 <= b' /\
        (!r. r IN v ==> intpoly v' n' b' (Q r))
        ==> intpoly v' (\i. nsum v n * n' i) (b * b' pow (nsum v n))
                    (\x. g (\r. Q r x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  GEN_REWRITE_TAC LAND_CONV [intpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `c:num->real`
     (X_CHOOSE_THEN `e:num->num->num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTPOLY_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`\i:num. nsum v (n:num->num) * (n':num->num) i`;
    `sum (s:num->bool)
         (\k. abs((c:num->real) k) * b' pow (nsum v (n:num->num)))`] THEN
  REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTPOLY_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTPOLY_CMUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC INTPOLY_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`\i:num. nsum v (\r. (e:num->num->num) k r * (n':num->num) i)`;
      `product v (\r:num. b' pow ((e:num->num->num) k r))`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[INTPOLY_CPRODUCT; INTPOLY_POW; ETA_AX];
      ASM_SMT_TAC[NSUM_RMUL; LE_MULT_RCANCEL; NSUM_LE];
      ASM_SIMP_TAC[GSYM REAL_POW_NSUM] THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[SUM_RMUL] THEN ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Values with a common denominator: if D y r = Q r (z) for integer          *)
(* polynomials Q r (r IN v) and a nonzero integer D, then D^E g(y) is the    *)
(* value at z of an integer polynomial of degree <= E n' i and size          *)
(* <= b (abs D b')^E, E = sum_r n r. (Clear the denominators by              *)
(* INTPOLY_SCALE, then substitute.)                                          *)
(* ------------------------------------------------------------------------- *)

let SLA_VALUE = prove
 (`!v n b g D (y:num->complex) v' n' b'
    (Q:num->(num->complex)->complex) z.
        FINITE v /\ FINITE v' /\ intpoly v n b g /\
        integer D /\ ~(D = &0) /\ &1 <= b' /\
        (!r. r IN v ==> intpoly v' n' b' (Q r) /\ Cx D * y r = Q r z)
        ==> ?g'. intpoly v' (\i. nsum v n * n' i)
                         (b * (abs D * b') pow (nsum v n)) g' /\
                 Cx D pow (nsum v n) * g y = g' z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`v:num->bool`; `n:num->num`; `b:real`;
                 `g:(num->complex)->complex`; `\r:num. D:real`]
        INTPOLY_SCALE) THEN
  ASM_SIMP_TAC[GSYM REAL_POW_NSUM] THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP (ONCE_REWRITE_RULE[TAUT
   `a /\ b /\ c /\ d ==> e <=> c ==> a /\ b /\ d ==> e`] SLA_COMPOSE)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN ASSUME_TAC th) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW_MUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[CX_POW] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INTPOLY_EQ_ON THEN
  MAP_EVERY EXISTS_TAC [`v:num->bool`; `n:num->num`; `b:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  UNDISCH_TAC `~(D = &0)` THEN REWRITE_TAC[GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A common bound, at least 1, for a family of real numbers indexed by       *)
(* 1..m and 1..n.                                                            *)
(* ------------------------------------------------------------------------- *)

let SLA_FINITE_BOUND = prove
 (`!(f:num->num->real) m n.
        ?B. &1 <= B /\ !k i. k IN 1..m /\ i IN 1..n ==> f k i <= B`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\p:num#num. (f:num->num->real) (FST p) (SND p)`;
                 `(1..m) CROSS (1..n)`] UPPER_BOUND_FINITE_SET_REAL) THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FORALL_PAIR_THM; IN_CROSS] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The equations. With sp = sum_r p r and e0 = 2 + sp: for T >= 1, t <= T    *)
(* and a, b <= T the derivative of order t of f 1^a f 2^b is q (f) for an    *)
(* integer polynomial q of degree <= T + T p r in x 1 and x 2, T p r in the  *)
(* other variables (total e0 T), and of size <= (e0 T (1 + s0))^T. At a      *)
(* point w k the values D f i (w k) are integer polynomials in theta of      *)
(* degree <= d - 1 and size <= Bq, so that D^(e0 T) times the derivative is  *)
(* the value at theta of an integer polynomial of degree <= e0 T (d - 1)     *)
(* and of size <= (e0 T (1 + s0))^T (abs D Bq)^(e0 T) = T^T K^T with         *)
(* K = e0 (1 + s0) (abs D Bq)^e0.                                            *)
(* ------------------------------------------------------------------------- *)

let SLA_EQUATIONS = prove
 (`!d c (r:num->complex) N (f:num->complex->complex) u
    p s0 (P:num->(num->complex)->complex) D m (w:num->complex).
     nf_data d c r /\ 2 <= N /\ open u /\
     (!i. i IN 1..N ==> intpoly (1..N) p s0 (P i)) /\
     (!i z. i IN 1..N /\ z IN u
            ==> (f i has_complex_derivative P i (\r. f r z)) (at z)) /\
     integer D /\ ~(D = &0) /\
     (!k. k IN 1..m ==> w k IN u) /\
     (!k i. k IN 1..m /\ i IN 1..N
            ==> ?q. (!j. integer(q j)) /\
                    Cx D * f i (w k) =
                    vsum (0..d - 1) (\j. Cx(q j) * r 1 pow j))
     ==> ?e0 e1 ce G.
            &0 < ce /\
            !T k t a b.
               1 <= T /\ k IN 1..m /\ t <= T /\ a <= T /\ b <= T
               ==> intpoly {0} (\i. e1 * T)
                           (exp(&T * log(&T) + ce * &T)) (G T k t a b) /\
                   Cx D pow (e0 * T) *
                   higher_complex_derivative t
                     (\z. f 1 z pow a * f 2 z pow b) (w k) =
                   G T k t a b (\i. r 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 IN 1..N /\ 2 IN 1..N` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= s0` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTPOLY_BOUND_POS]; ALL_TAC] THEN
  MP_TAC(GENL [`a:num`; `b:num`] (ISPECL
   [`1..N`; `p:num->num`; `s0:real`; `P:num->(num->complex)->complex`;
    `a:num`; `b:num`] INTPOLY_HIGHER_DERIVATIVE_MONOMIAL)) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `qq:num->num->num->(num->complex)->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b t z. z IN u
              ==> higher_complex_derivative t
                    (\w. (f:num->complex->complex) 1 w pow a * f 2 w pow b) z =
                  (qq:num->num->num->(num->complex)->complex) a b t
                    (\r. f r z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPECL [`a:num`; `b:num`]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV)
   [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `qv:num->num->num->real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `Bq:real` STRIP_ASSUME_TAC
   (ISPECL [`\k i. sum (0..d - 1) (\j. abs((qv:num->num->num->real) k i j))`;
            `m:num`; `N:num`] SLA_FINITE_BOUND) THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  ABBREV_TAC `e0 = 2 + nsum (1..N) p` THEN
  ABBREV_TAC `K = &e0 * (&1 + s0) * (abs D * Bq) pow e0` THEN
  SUBGOAL_THEN `&1 <= K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    REPEAT(MATCH_MP_TAC REAL_LE_1_MUL THEN CONJ_TAC) THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN EXPAND_TAC "e0" THEN ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_POW_LE_1; REAL_LE_1_MUL; REAL_ABS_INTEGER_LEMMA]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`e0:num`; `e0 * (d - 1)`; `log K + &1`] THEN
  SUBGOAL_THEN `&0 <= log K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS]; ALL_TAC] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `k:num`; `t:num`; `a:num`; `b:num`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `nT = \r. (if r = 1 then n else if r = 2 then n else 0) + n * p r` THEN
  SUBGOAL_THEN `nsum (1..N) nT = e0 * n` ASSUME_TAC THENL
   [EXPAND_TAC "nT" THEN SIMP_TAC[NSUM_ADD; FINITE_NUMSEG; NSUM_LMUL] THEN
    MP_TAC(ISPECL [`1..N`; `n:num`; `n:num`] SLD_MONOMIAL_12) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN EXPAND_TAC "e0" THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `intpoly (1..N) nT ((&(e0 * n) * (&1 + s0)) pow n)
            ((qq:num->num->num->(num->complex)->complex) a b t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTPOLY_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`\r. (if r = 1 then a else if r = 2 then b else 0) + t * p r`;
      `(&(a + b + t * nsum (1..N) p) * s0) pow t`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "nT" THEN
      MATCH_MP_TAC LE_ADD2 THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_REFL]);
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&(e0 * n) * (&1 + s0)) pow t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      SUBGOAL_THEN `t * nsum (1..N) p <= n * nsum (1..N) p` MP_TAC THENL
       [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
      EXPAND_TAC "e0" THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_1_MUL THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`1..N`; `nT:num->num`; `(&(e0 * n) * (&1 + s0)) pow n`;
    `(qq:num->num->num->(num->complex)->complex) a b t`; `D:real`;
    `\i. (f:num->complex->complex) i (w(k:num))`; `{0}`; `\i:num. d - 1`;
    `Bq:real`;
    `\(i:num) (x:num->complex).
        vsum (0..d - 1) (\j. Cx((qv:num->num->num->real) k i j) * x 0 pow j)`;
    `\i:num. (r:num->complex) 1`] SLA_VALUE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; FINITE_SING] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SLA_UNIVARIATE];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `gg:(num->complex)->complex` THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]] THEN
  DISCH_TAC THEN MATCH_MP_TAC INTPOLY_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`\i:num. (e0 * n) * (d - 1)`;
    `(&(e0 * n) * (&1 + s0)) pow n * (abs D * Bq) pow (e0 * n)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&(e0 * n) * (&1 + s0)) pow n * (abs D * Bq) pow (e0 * n) =
    &n pow n * K pow n`
  SUBST1_TAC THENL
   [EXPAND_TAC "K" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_POW_MUL; GSYM REAL_POW_POW;
      REAL_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SLA_POW_EXP; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  UNDISCH_TAC `&0 < &n` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Higher derivatives of a finite double sum of holomorphic functions with   *)
(* constant coefficients, and the case of the auxiliary function             *)
(* F = sum_(a,b <= L - 1) x a b f1^a f2^b.                                   *)
(* ------------------------------------------------------------------------- *)

let SLA_HIGHER_DERIVATIVE_VSUM2 = prove
 (`!(g:A->B->complex->complex) c u s t n z.
        FINITE s /\ FINITE t /\ open u /\ z IN u /\
        (!a b. a IN s /\ b IN t ==> g a b holomorphic_on u)
        ==> higher_complex_derivative n
              (\w. vsum s (\a. vsum t (\b. c a b * g a b w))) z =
            vsum s (\a. vsum t
              (\b. c a b * higher_complex_derivative n (g a b) z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\a w. vsum t (\b. (c:A->B->complex) a b *
                       (g:A->B->complex->complex) a b w)`;
    `u:complex->bool`; `s:A->bool`; `n:num`; `z:complex`]
   HIGHER_COMPLEX_DERIVATIVE_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\b w. (c:A->B->complex) a b * (g:A->B->complex->complex) a b w`;
    `u:complex->bool`; `t:B->bool`; `n:num`; `z:complex`]
   HIGHER_COMPLEX_DERIVATIVE_VSUM) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; ETA_AX] THEN
  ASM_SMT_TAC[VSUM_EQ; HIGHER_COMPLEX_DERIVATIVE_LMUL]);;

let SLA_AUXILIARY_FUNCTION_DERIVATIVE = prove
 (`!(f1:complex->complex) f2 u (x:num->num->real) L t z.
        open u /\ f1 holomorphic_on u /\ f2 holomorphic_on u /\ z IN u
        ==> higher_complex_derivative t
              (\z. vsum (0..L-1) (\a. vsum (0..L-1)
                    (\b. Cx(x a b) * f1 z pow a * f2 z pow b))) z =
            vsum (0..L-1) (\a. vsum (0..L-1)
              (\b. Cx(x a b) *
                   higher_complex_derivative t
                     (\z. f1 z pow a * f2 z pow b) z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(a:num) (b:num) (w:complex).
        (f1:complex->complex) w pow a * (f2:complex->complex) w pow b`;
    `\(a:num) (b:num). Cx((x:num->num->real) a b)`;
    `u:complex->bool`; `0..L-1`; `0..L-1`; `t:num`; `z:complex`]
   SLA_HIGHER_DERIVATIVE_VSUM2) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_POW]);;

(* ------------------------------------------------------------------------- *)
(* The first two functions of a system f i' = P i (f) on an open set are     *)
(* holomorphic there.                                                        *)
(* ------------------------------------------------------------------------- *)

let SLA_HOLOMORPHIC_12 = prove
 (`!N (f:num->complex->complex) u (P:num->(num->complex)->complex).
        2 <= N /\ open u /\
        (!i z. i IN 1..N /\ z IN u
               ==> (f i has_complex_derivative P i (\r. f r z)) (at z))
        ==> f 1 holomorphic_on u /\ f 2 holomorphic_on u`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_OPEN; IN_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary polynomial. The unknowns are the L^2 integers x a b         *)
(* (a, b < L), the equations the m T conditions that the derivatives of      *)
(* order t < T of F vanish at the points w k; multiplied by D^(e0 T) each    *)
(* equation has as coefficients integer polynomials in theta of degree       *)
(* <= e1 T and size <= exp(T log T + ce T). For 2 d m T <= L^2 the lemma of  *)
(* Siegel for algebraic coefficients (ALGEBRAIC_SIEGEL) gives a solution,    *)
(* not zero, bounded by L^2 exp(T log T + ce T) (2 h)^(e1 T), which is at    *)
(* most exp(T log T + c0 T) for L <= T with c0 = ce + 2 + e1 log(2 h).       *)
(* ------------------------------------------------------------------------- *)

let SCHNEIDER_LANG_AUXILIARY = prove
 (`!d c (r:num->complex) N (f:num->complex->complex) u
   p s0 (P:num->(num->complex)->complex) D m (w:num->complex).
     nf_data d c r /\ 2 <= N /\ open u /\
     (!i. i IN 1..N ==> intpoly (1..N) p s0 (P i)) /\
     (!i z. i IN 1..N /\ z IN u
            ==> (f i has_complex_derivative P i (\r. f r z)) (at z)) /\
     integer D /\ ~(D = &0) /\
     (!k. k IN 1..m ==> w k IN u) /\
     (!k i. k IN 1..m /\ i IN 1..N
            ==> ?q. (!j. integer(q j)) /\
                    Cx D * f i (w k) =
                    vsum (0..d - 1) (\j. Cx(q j) * r 1 pow j))
     ==> ?c0. &0 < c0 /\
              !T L. 1 <= T /\ 1 <= L /\ L <= T /\ 2 * d * m * T <= L * L
                    ==> ?x. (!a b. integer(x a b)) /\
                            (?a b. a < L /\ b < L /\ ~(x a b = &0)) /\
                            (!a b. abs(x a b) <=
                                   exp(&T * log(&T) + c0 * &T)) /\
                            !k t. k IN 1..m /\ t < T
                                  ==> higher_complex_derivative t
                                       (\z. vsum (0..L-1) (\a. vsum (0..L-1)
                                         (\b. Cx(x a b) *
                                              f 1 z pow a * f 2 z pow b)))
                                       (w k) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SLA_EQUATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num` (X_CHOOSE_THEN `e1:num`
   (X_CHOOSE_THEN `ce:real`
     (X_CHOOSE_THEN `G:num->num->num->num->num->(num->complex)->complex`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqn")))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SLA_NF_ROOT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a0:num->real` (X_CHOOSE_THEN `h:real`
      STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL SLA_HOLOMORPHIC_12) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= log(&2 * h)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `ce + &2 + &e1 * log(&2 * h)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < c /\ &0 <= x ==> &0 < c + &2 + x`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `L:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN 0..L-1 <=> a < L` ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{0}`; `\i:num. e1 * n`; `exp(&n * log(&n) + ce * &n)`;
    `\(i:num#num) (j:num#num).
        (G:num->num->num->num->num->(num->complex)->complex)
        n (FST i) (SND i) (FST j) (SND j)`;
    `(1..m) CROSS (0..n-1)`; `(0..L-1) CROSS (0..L-1)`;
    `\i:num. (r:num->complex) 1`; `\i:num. a0:num->real`; `\i:num. d:num`;
    `\i:num. h:real`] ALGEBRAIC_SIEGEL) THEN
  ASM_SIMP_TAC[FINITE_SING; NPRODUCT_SING;
    PRODUCT_SING; FINITE_CROSS; FINITE_NUMSEG; CARD_CROSS; CARD_NUMSEG;
    CROSS_EQ_EMPTY; NUMSEG_EMPTY; FORALL_PAIR_THM; IN_CROSS; LT;
    REAL_OF_NUM_EQ; ARITH_EQ; ADD_SUB; SUB_0; SUB_ADD] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    USE_THEN "eqn" (MP_TAC o SPECL
     [`n:num`; `p1:num`; `p2:num`; `p1':num`; `p2':num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:num#num->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "bd")
     (CONJUNCTS_THEN2 (LABEL_TAC "nz") (LABEL_TAC "van")))) THEN
  EXISTS_TAC
   `\a b. if a < L /\ b < L then (xs:num#num->real)(a,b) else &0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN COND_CASES_TAC THENL
     [ALL_TAC; REWRITE_TAC[REAL_ABS_NUM; REAL_EXP_POS_LE]] THEN
    REMOVE_THEN "bd" (MP_TAC o SPECL [`a:num`; `b:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= (z:real)`) THEN
    SUBGOAL_THEN `(&2 * h) pow (e1 * n) = exp(&(e1 * n) * log(&2 * h))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SLA_POW_EXP THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
    TRANS_TAC REAL_LE_TRANS
     `exp(&n + &n) *
      exp((&n * log(&n) + ce * &n) + &(e1 * n) * log(&2 * h))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[REAL_OF_NUM_MUL;
       REAL_EXP_ADD; REAL_LE_MUL2; REAL_EXP_LE_X; REAL_LE_MUL; LOG_POS];
      REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE;
                  GSYM REAL_OF_NUM_MUL] THEN
      REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:num->complex) k IN u` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SLA_AUXILIARY_FUNCTION_DERIVATIVE; ETA_AX] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `!p. ~(p = Cx(&0)) /\ p * s = Cx(&0) ==> s = Cx(&0)`) THEN
    EXISTS_TAC `Cx D pow (e0 * n)` THEN
    ASM_SIMP_TAC[COMPLEX_POW_EQ_0; CX_INJ; GSYM VSUM_COMPLEX_LMUL;
      FINITE_NUMSEG] THEN
    USE_THEN "van" (MP_TAC o SPECL [`k:num`; `t:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[VSUM_CROSS; FINITE_NUMSEG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MAP_EVERY (fun v -> MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC v THEN
                        STRIP_TAC THEN REWRITE_TAC[]) [`a:num`; `b:num`] THEN
    SUBGOAL_THEN `a < L /\ b < L` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "eqn" (MP_TAC o SPECL
     [`n:num`; `k:num`; `t:num`; `a:num`; `b:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* From exp(-a) <= exp(e) N to a lower bound for N.                          *)
(* ------------------------------------------------------------------------- *)

let SLA_EXP_DIVIDE = prove
 (`!a e t N. exp(--a) <= exp e * N /\ a + e <= t ==> exp(--t) <= N`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp(--a) / exp e` THEN ASM_SMT_TAC[real_div;
    REAL_EXP_NEG; REAL_EXP_ADD; REAL_EXP_MONO_LE; REAL_LE_LDIV_EQ;
    REAL_EXP_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* The lower bound. For integers x a b bounded by X and L <= T, the number   *)
(* D^(e0 T) F^(T)(w k) is the value at theta of an integer polynomial of     *)
(* degree <= e1 T and of size <= T^2 X exp(T log T + ce T), which is at      *)
(* most exp(b) with b = log X + T log T + (ce + 2) T. If it is not zero,     *)
(* the inequality of Liouville (INTPOLY_LIOUVILLE) bounds its absolute       *)
(* value below by the inverse of                                             *)
(*   d! (exp(b) h^(e1 T) (h (1 + d h))^(e1 T))^(d - 1) h^(e1 T),             *)
(* and dividing by abs(D)^(e0 T) gives the bound                             *)
(* exp(-((d - 1) (log X + T log T) + c1 T)) with                             *)
(*   c1 = log(d!) + (d - 1) (ce + 2 + e1 (log h + log(h (1 + d h))))         *)
(*        + e1 log h + e0 log(abs D) + 1.                                    *)
(* ------------------------------------------------------------------------- *)

let SCHNEIDER_LANG_LIOUVILLE = prove
 (`!d c (r:num->complex) N (f:num->complex->complex) u
   p s0 (P:num->(num->complex)->complex) D m (w:num->complex).
     nf_data d c r /\ 2 <= N /\ open u /\
     (!i. i IN 1..N ==> intpoly (1..N) p s0 (P i)) /\
     (!i z. i IN 1..N /\ z IN u
            ==> (f i has_complex_derivative P i (\r. f r z)) (at z)) /\
     integer D /\ ~(D = &0) /\
     (!k. k IN 1..m ==> w k IN u) /\
     (!k i. k IN 1..m /\ i IN 1..N
            ==> ?q. (!j. integer(q j)) /\
                    Cx D * f i (w k) =
                    vsum (0..d - 1) (\j. Cx(q j) * r 1 pow j))
     ==> ?c1. &0 < c1 /\
              !T L x X k.
                 1 <= T /\ L <= T /\ (!a b. integer(x a b)) /\ &1 <= X /\
                 (!a b. abs(x a b) <= X) /\ k IN 1..m /\
                 ~(higher_complex_derivative T
                     (\z. vsum (0..L-1) (\a. vsum (0..L-1)
                       (\b. Cx(x a b) * f 1 z pow a * f 2 z pow b)))
                     (w k) = Cx(&0))
                 ==> exp(--((&d - &1) * (log X + &T * log(&T)) + c1 * &T)) <=
                     norm(higher_complex_derivative T
                           (\z. vsum (0..L-1) (\a. vsum (0..L-1)
                             (\b. Cx(x a b) * f 1 z pow a * f 2 z pow b)))
                           (w k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SLA_EQUATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num` (X_CHOOSE_THEN `e1:num`
   (X_CHOOSE_THEN `ce:real`
     (X_CHOOSE_THEN `G:num->num->num->num->num->(num->complex)->complex`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqn")))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SLA_NF_ROOT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a0:num->real` (X_CHOOSE_THEN `h:real`
      STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL SLA_HOLOMORPHIC_12) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < h /\ &0 < h * (&1 + &d * h) /\ &0 < abs D /\ &0 < &(FACT d) /\
    &1 <= h * (&1 + &d * h) /\ &1 <= abs D /\ &1 <= &(FACT d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_1_MUL; REAL_ABS_INTEGER_LEMMA;
     FACT_LE];
    ALL_TAC] THEN
  ABBREV_TAC `lh = log h` THEN
  ABBREV_TAC `lh2 = log(h * (&1 + &d * h))` THEN
  ABBREV_TAC `lD = log(abs D)` THEN
  ABBREV_TAC `lF = log(&(FACT d))` THEN
  SUBGOAL_THEN `&0 <= lh /\ &0 <= lh2 /\ &0 <= lD /\ &0 <= lF`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_POS];
    ALL_TAC] THEN
  EXISTS_TAC
   `lF + (&d - &1) * (ce + &2 + &e1 * (lh + lh2)) + &e1 * lh + &e0 * lD +
    &1` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `L:num`; `x:num->num->real`; `X:real`; `k:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(f:num->complex->complex) 1`; `(f:num->complex->complex) 2`;
    `u:complex->bool`; `x:num->num->real`; `L:num`; `n:num`;
    `(w:num->complex) k`] SLA_AUXILIARY_FUNCTION_DERIVATIVE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC
   `GG = \y:num->complex.
           vsum (0..L-1) (\a. vsum (0..L-1)
             (\b. Cx(x a b) *
                  (G:num->num->num->num->num->(num->complex)->complex)
                  n k n a b y))` THEN
  SUBGOAL_THEN
   `Cx D pow (e0 * n) *
    vsum (0..L-1) (\a. vsum (0..L-1)
      (\b. Cx(x a b) *
           higher_complex_derivative n
             (\z. (f:num->complex->complex) 1 z pow a * f 2 z pow b)
             ((w:num->complex) k))) =
    GG (\i:num. (r:num->complex) 1)`
  (LABEL_TAC "val") THENL
   [EXPAND_TAC "GG" THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MAP_EVERY (fun v -> MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC v THEN
                        STRIP_TAC THEN REWRITE_TAC[]) [`a:num`; `b:num`] THEN
    USE_THEN "eqn" (MP_TAC o SPECL
     [`n:num`; `k:num`; `n:num`; `a:num`; `b:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X /\ &0 <= log X /\ &0 <= log(&n) /\ &1 <= &n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `intpoly {0} (\i:num. e1 * n)
            (exp(log X + &n * log(&n) + (ce + &2) * &n)) GG`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTPOLY_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`\i:num. e1 * n`;
      `sum (0..L-1) (\a. sum (0..L-1)
          (\b. abs(x a b) * exp(&n * log(&n) + ce * &n)))`] THEN
    REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
     [EXPAND_TAC "GG" THEN
      MAP_EVERY (fun v -> MATCH_MP_TAC INTPOLY_VSUM THEN
        REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC v THEN STRIP_TAC)
       [`a:num`; `b:num`] THEN
      MATCH_MP_TAC INTPOLY_CMUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "eqn" (MP_TAC o SPECL
       [`n:num`; `k:num`; `n:num`; `a:num`; `b:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (0..L-1) (\a:num. sum (0..L-1)
          (\b:num. X * exp(&n * log(&n) + ce * &n)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SUM_LE_NUMSEG; REAL_LE_RMUL; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_CONST_NUMSEG; SUB_0] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_ARITH
     `lx + a + (ce + &2) * n = (n + n) + lx + (a + ce * n)`] THEN
    ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG; GSYM REAL_MUL_ASSOC] THEN
    SUBGOAL_THEN `&(L - 1 + 1) <= exp(&n)` ASSUME_TAC THENL
     [MP_TAC(SPEC `&n` REAL_EXP_LE_X) THEN
      SUBGOAL_THEN `&(L - 1 + 1) <= &n` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{0}`; `\i:num. e1 * n`; `exp(log X + &n * log(&n) + (ce + &2) * &n)`;
    `GG:(num->complex)->complex`; `\i:num. (r:num->complex) 1`;
    `\i:num. a0:num->real`; `\i:num. d:num`; `\i:num. h:real`]
   INTPOLY_LIOUVILLE) THEN
  ASM_REWRITE_TAC[FINITE_SING; NPRODUCT_SING;
    PRODUCT_SING; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REMOVE_THEN "val" (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; CX_INJ; COMPLEX_NORM_MUL;
    COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN
   `h pow (e1 * n) = exp(&(e1 * n) * lh) /\
    (h * (&1 + &d * h)) pow (e1 * n) = exp(&(e1 * n) * lh2) /\
    abs D pow (e0 * n) = exp(&(e0 * n) * lD) /\
    &(FACT d) = exp lF`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [MAP_EVERY EXPAND_TAC ["lh"; "lh2"; "lD"; "lF"] THEN
    ASM_SIMP_TAC[SLA_POW_EXP; EXP_LOG];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
  SUBGOAL_THEN
   `max (&1)
        (exp((log X + &n * log(&n) + (ce + &2) * &n) +
             &(e1 * n) * lh + &(e1 * n) * lh2)) =
    exp((log X + &n * log(&n) + (ce + &2) * &n) +
        &(e1 * n) * lh + &(e1 * n) * lh2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> max (&1) x = x`) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; GSYM REAL_EXP_NEG] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] SLA_EXP_DIVIDE)) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&0 <= lF * (&n - &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&1 <= &n` THEN REAL_ARITH_TAC);;
