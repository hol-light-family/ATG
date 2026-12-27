(* ========================================================================= *)
(* Integer polynomials in the solutions of a polynomial system of            *)
(* differential equations, and their derivatives.                            *)
(*                                                                           *)
(* Purpose: the differential part of the criterion of Schneider and Lang.    *)
(* Let f r (r IN v) be functions of a complex variable with f i' = P i (f)   *)
(* for integer polynomials P i of degree <= p r in x r and coefficient sum   *)
(* <= s0 (intpoly v p s0). The system induces a derivation of the integer    *)
(* polynomials: for g of degree <= n r in x r and coefficient sum <= b the   *)
(* polynomial g' = sum_i (dg / dx i) P i has degree <= n r + p r in x r and  *)
(* coefficient sum <= b (sum_r n r) s0, and the derivative of g(f) is g'(f)  *)
(* for every solution f of the system (INTPOLY_DERIVATION). By iteration     *)
(* the higher derivatives of g(f) on an open set are q t (f) for integer     *)
(* polynomials q t of degree <= n r + t p r in x r and coefficient sum       *)
(* <= b ((sum_r n r + t sum_r p r) s0)^t that depend only on g and on the    *)
(* system, not on the solution (SLD_HIGHER_DERIVATIVE). The case of the      *)
(* monomials x 1^a x 2^b is the form in which this is used for the           *)
(* auxiliary function of the criterion (INTPOLY_HIGHER_DERIVATIVE_MONOMIAL). *)
(*                                                                           *)
(* Main results: INTPOLY_DERIVATION, INTPOLY_HIGHER_DERIVATIVE_MONOMIAL;     *)
(*   SLD_MONOMIAL_DERIVATIVE (the derivative of a product of powers of       *)
(*   differentiable functions), SLD_DERIVATION_SEQUENCE (the iterated        *)
(*   derivation), SLD_HIGHER_DERIVATIVE (higher derivatives of g(f) for any  *)
(*   integer polynomial g).                                                  *)
(*                                                                           *)
(* Sources: S. Lang, Introduction to Transcendental Numbers, and S. Lang,    *)
(*   Algebra, Appendix 1 (the theorem of Schneider and Lang; the lemma on    *)
(*   the derivatives of a polynomial in functions f_1, ..., f_N whose        *)
(*   derivatives lie in the ring K[f_1, ..., f_N]); M. Waldschmidt,          *)
(*   Auxiliary functions in transcendental number theory, Section 3.1.3      *)
(*   (the criterion of Schneider and Lang, Theorem 3.4).                     *)
(*                                                                           *)
(* Uses: Baker/algebraic.ml (HAS_COMPLEX_DERIVATIVE_CPRODUCT,                *)
(*   CPRODUCT_DELETE), Baker/intpoly.ml (intpoly and its closure             *)
(*   properties), Multivariate/canal.ml (higher_complex_derivative,          *)
(*   HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

needs "Baker/intpoly.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The derivative of a monomial prod_r (f r)^(e r) in differentiable         *)
(* functions: sum_i (e i) (f i)^(e i - 1) (f i)' prod_(r <> i) (f r)^(e r).  *)
(* ------------------------------------------------------------------------- *)

let SLD_MONOMIAL_DERIVATIVE = prove
 (`!(v:A->bool) (e:A->num) (f:A->complex->complex) d z.
        FINITE v /\
        (!i. i IN v ==> (f i has_complex_derivative d i) (at z))
        ==> ((\w. cproduct v (\r. f r w pow e r)) has_complex_derivative
             vsum v (\i. Cx(&(e i)) * f i z pow (e i - 1) * d i *
                         cproduct (v DELETE i) (\r. f r z pow e r))) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`v:A->bool`; `\r w. (f:A->complex->complex) r w pow e r`;
    `\i. Cx(&((e:A->num) i)) * (f:A->complex->complex) i z pow (e i - 1) *
         d i`;
    `z:complex`] HAS_COMPLEX_DERIVATIVE_CPRODUCT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_POW_AT];
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* The monomial x i^(e i - 1) prod_(r <> i) x r^(e r), the partial           *)
(* derivative of prod_r x r^(e r) by x i up to the factor e i, has the       *)
(* degrees of the monomial and coefficient sum 1.                            *)
(* ------------------------------------------------------------------------- *)

let SLD_MONOMIAL_LOWER = prove
 (`!v n (e:num->num) i.
        FINITE v /\ i IN v /\ (!r. r IN v ==> e r <= n r)
        ==> intpoly v n (&1)
              (\x. x i pow (e i - 1) *
                   cproduct (v DELETE i) (\r. x r pow e r))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTPOLY_EQ THEN
  EXISTS_TAC `\x:num->complex.
     cproduct v (\r. x r pow (if r = i then e i - 1 else e r))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTPOLY_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`\r:num. if r IN v then (if r = i then e i - 1 else e r) else 0`;
      `&1`] THEN
    REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTPOLY_MONOMIAL; SUBSET_REFL];
      ASM_SMT_TAC[]];
    X_GEN_TAC `x:num->complex` THEN
    ASM_SIMP_TAC[CPRODUCT_DELETE] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE]]);;

(* ------------------------------------------------------------------------- *)
(* The derivation induced by a system f i' = P i (f): for the integer        *)
(* polynomial g = sum_k c k prod_r x r^(e k r) take                          *)
(*   g' = sum_k sum_i c k (e k i) x i^(e k i - 1) prod_(r <> i) x r^(e k r)  *)
(*        P i,                                                               *)
(* of degree <= n r + p r in x r and coefficient sum at most                 *)
(* sum_k abs(c k) (sum_i e k i) s0 <= b (sum_r n r) s0. For every solution f *)
(* of the system at a point z the derivative of g(f) at z is g'(f(z)).       *)
(* ------------------------------------------------------------------------- *)

let INTPOLY_DERIVATION = prove
 (`!v n b g p s0 (P:num->(num->complex)->complex).
     FINITE v /\ intpoly v n b g /\
     (!i. i IN v ==> intpoly v p s0 (P i))
     ==> ?g'. intpoly v (\r. n r + p r) (b * &(nsum v n) * s0) g' /\
              !(f:num->complex->complex) z.
                  (!i. i IN v
                       ==> (f i has_complex_derivative P i (\r. f r z)) (at z))
                  ==> ((\w. g (\r. f r w)) has_complex_derivative
                       g' (\r. f r z)) (at z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [intpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `c:num->real`
     (X_CHOOSE_THEN `e:num->num->num` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC
   `\x:num->complex.
      vsum (s:num->bool)
           (\k. vsum v (\i. Cx((c:num->real) k * &((e:num->num->num) k i)) *
                            (x i pow (e k i - 1) *
                             cproduct (v DELETE i) (\r. x r pow e k r)) *
                            (P:num->(num->complex)->complex) i x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTPOLY_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`\r:num. (n:num->num) r + p r`;
      `sum (s:num->bool)
           (\k. sum (v:num->bool)
                    (\i. abs((c:num->real) k * &((e:num->num->num) k i)) *
                         (&1 * s0)))`] THEN
    REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTPOLY_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTPOLY_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTPOLY_CMUL THEN ASM_SIMP_TAC[INTEGER_CLOSED; INTPOLY_MUL;
        ETA_AX; SLD_MONOMIAL_LOWER];
      ALL_TAC] THEN
    ASM_CASES_TAC `v:num->bool = {}` THENL
     [ASM_REWRITE_TAC[NSUM_CLAUSES; SUM_CLAUSES; SUM_0; REAL_MUL_LZERO;
                      REAL_MUL_RZERO; REAL_LE_REFL];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (s:num->bool) (\k. abs((c:num->real) k)) *
      (&(nsum v (n:num->num)) * s0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_SIMP_TAC[] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_MUL_LID;
                  GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
      ASM_SMT_TAC[SUM_RMUL; REAL_LE_RMUL;
        REAL_OF_NUM_SUM; SUM_LE; INTPOLY_BOUND_POS];
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; INTPOLY_BOUND_POS]];
    REPEAT GEN_TAC THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CX_MUL; COMPLEX_RING `(c * e) * (x * y) * p:complex = c * e *
      x * p * y`; VSUM_COMPLEX_LMUL; HAS_COMPLEX_DERIVATIVE_LMUL_AT;
      SLD_MONOMIAL_DERIVATIVE]]);;

(* ------------------------------------------------------------------------- *)
(* The iterated derivation. Starting from q 0 = g, of degree <= n r in x r   *)
(* and coefficient sum <= b, the derivation gives q (t + 1) = (q t)' of      *)
(* degree <= n r + (t + 1) p r; the sum of the degrees of q t is at most     *)
(* m + t l with m = sum_r n r and l = sum_r p r, so that the coefficient sum *)
(* of q (t + 1) is at most b ((m + t l) s0)^t (m + t l) s0, which is at most *)
(* b ((m + (t + 1) l) s0)^(t + 1).                                           *)
(* ------------------------------------------------------------------------- *)

let SLD_SIZE_STEP = prove
 (`!(b:real) s0 m l t.
        &0 <= b /\ &0 <= s0
        ==> (b * (&(m + t * l) * s0) pow t) * &(m + t * l) * s0 <=
            b * (&(m + SUC t * l) * s0) pow (SUC t)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `b * (&(m + t * l) * s0) pow (SUC t)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE; MULT_CLAUSES] THEN ARITH_TAC]]);;

let SLD_DERIVATION_SEQUENCE = prove
 (`!v n b g p s0 (P:num->(num->complex)->complex).
     FINITE v /\ intpoly v n b g /\
     (!i. i IN v ==> intpoly v p s0 (P i))
     ==> ?q. q 0 = g /\
             (!t. intpoly v (\r. n r + t * p r)
                    (b * (&(nsum v n + t * nsum v p) * s0) pow t) (q t)) /\
             (!t (f:num->complex->complex) z.
                  (!i. i IN v
                       ==> (f i has_complex_derivative P i (\r. f r z)) (at z))
                  ==> ((\w. q t (\r. f r w)) has_complex_derivative
                       q (SUC t) (\r. f r z)) (at z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t (h:(num->complex)->complex).
        intpoly v (\r. n r + t * p r)
                  (b * (&(nsum v n + t * nsum v p) * s0) pow t) h`;
    `\(t:num) (h:(num->complex)->complex) (h':(num->complex)->complex).
        !(f:num->complex->complex) z.
            (!i. i IN v
                 ==> (f i has_complex_derivative
                      (P:num->(num->complex)->complex) i (\r. f r z)) (at z))
            ==> ((\w. h (\r. f r w)) has_complex_derivative
                 h' (\r. f r z)) (at z)`;
    `g:(num->complex)->complex`] DEPENDENT_CHOICE_FIXED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; real_pow; REAL_MUL_RID;
                    ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:num`; `h:(num->complex)->complex`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`v:num->bool`; `\r:num. (n:num->num) r + t * p r`;
    `b * (&(nsum v (n:num->num) + t * nsum v (p:num->num)) * s0) pow t`;
    `h:(num->complex)->complex`; `p:num->num`; `s0:real`;
    `P:num->(num->complex)->complex`] INTPOLY_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h':(num->complex)->complex` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC INTPOLY_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`\r:num. ((n:num->num) r + t * p r) + p r`;
    `(b * (&(nsum v (n:num->num) + t * nsum v (p:num->num)) * s0) pow t) *
     &(nsum v (\r. n r + t * p r)) * s0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES] THEN REPEAT STRIP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `v:num->bool = {}` THENL
   [ASM_REWRITE_TAC[NSUM_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; real_pow;
                    REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_ADD; NSUM_LMUL; SLD_SIZE_STEP; INTPOLY_BOUND_POS]);;

(* ------------------------------------------------------------------------- *)
(* Higher derivatives. If the functions f r satisfy the system on an open    *)
(* set u then the derivative of order t of g(f) is q t (f) on u, by          *)
(* induction on t: the derivative of order t + 1 at z is the derivative at z *)
(* of a function that agrees with q t (f) on the open set u.                 *)
(* ------------------------------------------------------------------------- *)

let SLD_HIGHER_DERIVATIVE = prove
 (`!v n b g p s0 (P:num->(num->complex)->complex).
     FINITE v /\ intpoly v n b g /\
     (!i. i IN v ==> intpoly v p s0 (P i))
     ==> ?q. (!t. intpoly v (\r. n r + t * p r)
                    (b * (&(nsum v n + t * nsum v p) * s0) pow t) (q t)) /\
             !(f:num->complex->complex) u z.
                 open u /\ z IN u /\
                 (!i w. i IN v /\ w IN u
                        ==> (f i has_complex_derivative P i (\r. f r w))
                            (at w))
                 ==> !t. higher_complex_derivative t (\w. g (\r. f r w)) z =
                         q t (\r. f r z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->(num->complex)->complex`
    STRIP_ASSUME_TAC o MATCH_MP SLD_DERIVATION_SEQUENCE) THEN
  EXISTS_TAC `q:num->(num->complex)->complex` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!t w. w IN u
          ==> higher_complex_derivative t
               (\w. (g:(num->complex)->complex)
                    (\r. (f:num->complex->complex) r w)) w =
              q t (\r. f r w)`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  INDUCT_TAC THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[higher_complex_derivative] THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DERIVATIVE;
    HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN]);;

(* ------------------------------------------------------------------------- *)
(* The monomials x 1^a x 2^b: degree a in x 1, b in x 2 and 0 in the other   *)
(* variables, coefficient sum 1. Their higher derivatives along the system   *)
(* are integer polynomials of degree <= a + t p 1, b + t p 2 and t p r in    *)
(* the variables and of coefficient sum <= ((a + b + t sum_r p r) s0)^t.     *)
(* ------------------------------------------------------------------------- *)

let SLD_MONOMIAL_12 = prove
 (`!v a b.
        FINITE v /\ 1 IN v /\ 2 IN v
        ==> intpoly v (\r. if r = 1 then a else if r = 2 then b else 0) (&1)
                    (\x. x 1 pow a * x 2 pow b) /\
            nsum v (\r. if r = 1 then a else if r = 2 then b else 0) = a + b`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC INTPOLY_EQ THEN
    EXISTS_TAC
     `\x:num->complex.
        cproduct {1,2}
          (\r. x r pow (if r = 1 then a else if r = 2 then b else 0))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTPOLY_MONO THEN
      MAP_EVERY EXISTS_TAC
       [`\r. if r IN {1,2}
             then (if r = 1 then a else if r = 2 then b else 0) else 0`;
        `&1`] THEN
      REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[INTPOLY_MONOMIAL; INSERT_SUBSET; EMPTY_SUBSET];
        ASM_SMT_TAC[]];
      GEN_TAC THEN SIMP_TAC[CPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; COMPLEX_MUL_RID]];
    MP_TAC(ISPECL
     [`\r. if r = 1 then a else if r = 2 then b else 0`;
      `{1,2}`; `v:num->bool`] NSUM_SUPERSET) THEN
    ASM_SMT_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY]]);;

let INTPOLY_HIGHER_DERIVATIVE_MONOMIAL = prove
 (`!v p s0 (P:num->(num->complex)->complex) a b.
     FINITE v /\ 1 IN v /\ 2 IN v /\ &0 <= s0 /\
     (!i. i IN v ==> intpoly v p s0 (P i))
     ==> ?q. (!t. intpoly v
                    (\r. (if r = 1 then a else if r = 2 then b else 0) +
                         t * p r)
                    ((&(a + b + t * nsum v p) * s0) pow t) (q t)) /\
             !(f:num->complex->complex) u z.
                 open u /\ z IN u /\
                 (!i w. i IN v /\ w IN u
                        ==> (f i has_complex_derivative P i (\r. f r w))
                            (at w))
                 ==> !t. higher_complex_derivative t
                           (\w. f 1 w pow a * f 2 w pow b) z =
                         q t (\r. f r z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`v:num->bool`; `\r. if r = 1 then a else if r = 2 then b else 0`;
    `&1`; `\x:num->complex. x 1 pow a * x 2 pow b`; `p:num->num`; `s0:real`;
    `P:num->(num->complex)->complex`] SLD_HIGHER_DERIVATIVE) THEN
  ASM_SIMP_TAC[REAL_MUL_LID; GSYM ADD_ASSOC; SLD_MONOMIAL_12]);;
