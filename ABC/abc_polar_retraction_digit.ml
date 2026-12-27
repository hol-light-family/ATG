(* ========================================================================= *)
(* Splicing two rules on polynomials by digits: for t > 0 write a monomial   *)
(* X^d as X^l times the t-expansion of X^h (d = l + t h, all l i < t), and   *)
(* send it to the evaluation of X^l at u times the t-expansion of L (X^h).   *)
(* Unit, kernel, grading and intertwining properties of the spliced map:     *)
(* ABC_POLAR_DIGIT_SPLICE_ONE, _SPLICE_KILL, _SPLICE_HOMOG, _SPLICE_X_MUL.   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials, linear maps and homogeneity as in                          *)
(*   ABC/abc_polar_retraction.ml with variable sets vI:A->bool and           *)
(*   vJ:B->bool.                                                             *)
(* - The t-expansion of f (X i |-> X i ^ t) is                               *)
(*   abc_polar_digit_expand k vs t f, a poly_extend into poly_ring k vs.     *)
(* - The spliced map is abc_polar_digit_splice k vJ t u L f, the ring_sum    *)
(*   over the support of f of f d times the image of X^d; the digits l and   *)
(*   h of d are \i. d i MOD t and \i. d i DIV t. The evaluation at u is      *)
(*   poly_extend (k,poly_ring k vJ) (poly_const k) u.                        *)
(* - Typing hypotheses (L linear, u with values in the polynomials on vJ,    *)
(*   the arguments polynomials on vI) are explicit.                          *)
(* - ABC_POLAR_DIGIT_SPLICE_MUL_EXPAND: the splice of X^l times the          *)
(*   t-expansion of g, with the multi-index l a monomial on vI.              *)
(* - abc_polar_digit_term k vJ t u L d is the image of the basis monomial    *)
(*   X^d: the splice of f is the ring_sum over the support of f of f d       *)
(*   times abc_polar_digit_term k vJ t u L d (ABC_POLAR_DIGIT_SPLICE_TERM,   *)
(*   _SPLICE_SUPERSET, _SPLICE_MONO).                                        *)
(* - Lemmas that other files may reuse: ABC_POLAR_DIGIT_MONO_MUL (product    *)
(*   of monomials), ABC_POLAR_DIGIT_INDUCT (induction over the monomials of  *)
(*   a polynomial), the expansion lemmas ABC_POLAR_DIGIT_EXPAND_HOM,         *)
(*   _EXPAND_OPS, _EXPAND_MONO, _EXPAND_HOMOG (a ring endomorphism; values   *)
(*   on constants, variables and monomials; degrees times t) and             *)
(*   ABC_POLAR_DIGIT_SPLICE_LINEAR_GEN (linearity without hypotheses).       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 44 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_homogeneous.ml";;
needs "ABC/abc_polar_dual_pairing.ml";;
needs "ABC/abc_split_factor.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_polar_digit_expand = new_definition
 `abc_polar_digit_expand (k:K ring) (vs:V->bool) (t:num) (f:(V->num)->K) =
        poly_extend (k,poly_ring k vs) (poly_const k)
          (\i. ring_pow (poly_ring k vs) (poly_var k i) t) f`;;

let abc_polar_digit_splice = new_definition
 `abc_polar_digit_splice (k:K ring) (vJ:B->bool) (t:num)
     (u:A->(B->num)->K) (L:((A->num)->K)->((B->num)->K)) (f:(A->num)->K) =
        ring_sum (poly_ring k vJ) {d | ~(f d = ring_0 k)}
          (\d. poly_mul k (poly_const k (f d))
                 (poly_mul k
                    (poly_extend (k,poly_ring k vJ) (poly_const k) u
                       (tr_mv_polynomial_monomial k (\i. d i MOD t) (ring_1 k)))
                    (abc_polar_digit_expand k vJ t
                       (L (tr_mv_polynomial_monomial k (\i. d i DIV t)
                                                     (ring_1 k))))))`;;

let abc_polar_digit_term = new_definition
 `abc_polar_digit_term (k:K ring) (vJ:B->bool) (t:num)
     (u:A->(B->num)->K) (L:((A->num)->K)->((B->num)->K)) (d:A->num) =
        poly_mul k
          (poly_extend (k,poly_ring k vJ) (poly_const k) u
             (tr_mv_polynomial_monomial k (\i. d i MOD t) (ring_1 k)))
          (abc_polar_digit_expand k vJ t
             (L (tr_mv_polynomial_monomial k (\i. d i DIV t) (ring_1 k))))`;;

let ABC_POLAR_DIGIT_MONO_MUL = prove
 (`!(k:K ring) (m:V->num) n a b.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> poly_mul k (tr_mv_polynomial_monomial k m a)
                       (tr_mv_polynomial_monomial k n b) =
            tr_mv_polynomial_monomial k (monomial_mul m n) (ring_mul k a b)`,
  MATCH_ACCEPT_TAC ABC_SPLIT_FACTOR_MONOMIAL_MUL_LEMMA);;

let ABC_POLAR_DIGIT_CONST_MONO = prove
 (`!(k:K ring) c.
        poly_const k c:(V->num)->K = tr_mv_polynomial_monomial k monomial_1 c`,
  REWRITE_TAC[poly_const; tr_mv_polynomial_monomial]);;

let ABC_POLAR_DIGIT_VAR_MONO = prove
 (`!(k:K ring) (i:V).
        poly_var k i = tr_mv_polynomial_monomial k (monomial_var i) (ring_1 k)`,
  REWRITE_TAC[poly_var; tr_mv_polynomial_monomial]);;

let ABC_POLAR_DIGIT_MONO_SCALE = prove
 (`!(k:K ring) (d:V->num) c.
        c IN ring_carrier k
        ==> poly_mul k (poly_const k c) (tr_mv_polynomial_monomial k d (ring_1 k)) =
            tr_mv_polynomial_monomial k d c`,
  SIMP_TAC[ABC_POLAR_DIGIT_CONST_MONO; ABC_POLAR_DIGIT_MONO_MUL; RING_1;
           RING_MUL_RID; MONOMIAL_MUL_LID]);;

let ABC_POLAR_DIGIT_EXPAND_ALT = prove
 (`!(k:K ring) (vs:V->bool) t.
        abc_polar_digit_expand k vs t =
        poly_extend (k,poly_ring k vs) (poly_const k)
          (\i. ring_pow (poly_ring k vs) (poly_var k i) t)`,
  REWRITE_TAC[FUN_EQ_THM; abc_polar_digit_expand]);;

let ABC_POLAR_DIGIT_EXPAND_HOM = prove
 (`!(k:K ring) (vs:V->bool) t.
        ring_homomorphism (poly_ring k vs,poly_ring k vs)
                          (abc_polar_digit_expand k vs t)`,
  ASM_SMT_TAC[ABC_POLAR_DIGIT_EXPAND_ALT; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; RING_POW; POLY_VAR]);;

let ABC_POLAR_DIGIT_EXPAND_IN = prove
 (`!(k:K ring) (vs:V->bool) t f.
        abc_polar_digit_expand k vs t f IN ring_carrier(poly_ring k vs)`,
  REWRITE_TAC[abc_polar_digit_expand; POLY_EXTEND]);;

let ABC_POLAR_DIGIT_EXPAND_MONO = prove
 (`!(k:K ring) (vs:V->bool) t h c.
        monomial vs h /\ c IN ring_carrier k
        ==> abc_polar_digit_expand k vs t (tr_mv_polynomial_monomial k h c) =
            tr_mv_polynomial_monomial k (\i. t * h i) c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_digit_expand] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPEC `{h:V->num}` POLY_EXTEND_SUPERSET) o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; SUBSET; IN_ELIM_THM; IN_SING;
                TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_SING; TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
  ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; POLY_CONST] THEN
  SUBGOAL_THEN
   `ring_product (poly_ring k vs) (monomial_vars h)
      (\i. ring_pow (poly_ring k vs)
             (ring_pow (poly_ring k vs) (poly_var k i) t) (h i)) =
    ring_product (poly_ring (k:K ring) (vs:V->bool)) (monomial_vars h)
      (\i. ring_pow (poly_ring k vs) (poly_var k i) ((\i. t * h i) i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; RING_POW_POW; POLY_VAR; monomial];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[monomial]) THEN
  ASM_SIMP_TAC[POLY_RING_PRODUCT_VAR_POW] THEN
  SUBGOAL_THEN
   `(\i. if i IN monomial_vars h then t * (h:V->num) i else 0) = (\i. t * h i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; monomial_vars; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM tr_mv_polynomial_monomial; ABC_POLAR_POLY_RING_MUL;
    ABC_POLAR_DIGIT_MONO_SCALE]);;

let ABC_POLAR_DIGIT_SPLICE_TERM = prove
 (`!(k:K ring) (vJ:B->bool) t (u:A->(B->num)->K) L f.
        abc_polar_digit_splice k vJ t u L f =
        ring_sum (poly_ring k vJ) {d | ~(f d = ring_0 k)}
          (\d. poly_mul k (poly_const k (f d))
                          (abc_polar_digit_term k vJ t u L d))`,
  REWRITE_TAC[abc_polar_digit_splice; abc_polar_digit_term]);;

let ABC_POLAR_DIGIT_TERM_IN = prove
 (`!(k:K ring) (vJ:B->bool) t (u:A->(B->num)->K) L d.
        abc_polar_digit_term k vJ t u L d IN ring_carrier(poly_ring k vJ)`,
  SIMP_TAC[abc_polar_digit_term; ABC_POLAR_POLY_CLOSED; POLY_EXTEND;
    ABC_POLAR_DIGIT_EXPAND_IN]);;

let ABC_POLAR_DIGIT_SCALED_TERM_IN = prove
 (`!(k:K ring) (vJ:B->bool) t (u:A->(B->num)->K) L d c.
        c IN ring_carrier k
        ==> poly_mul k (poly_const k c) (abc_polar_digit_term k vJ t u L d) IN
            ring_carrier(poly_ring k vJ)`,
  SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_DIGIT_TERM_IN]);;

let ABC_POLAR_DIGIT_SPLICE_SUPERSET = prove
 (`!(k:K ring) (vJ:B->bool) t (u:A->(B->num)->K) L f TS.
        (!d. f d IN ring_carrier k) /\ {d | ~(f d = ring_0 k)} SUBSET TS
        ==> abc_polar_digit_splice k vJ t u L f =
            ring_sum (poly_ring k vJ) TS
              (\d. poly_mul k (poly_const k (f d))
                      (abc_polar_digit_term k vJ t u L d))`,
  ASM_SMT_TAC[ABC_POLAR_DIGIT_SPLICE_TERM; RING_SUM_SUPERSET; poly_0;
    RING_MUL_LZERO; ABC_POLAR_POLY_RING_0; ABC_POLAR_POLY_RING_MUL;
    ABC_POLAR_DIGIT_TERM_IN]);;

let ABC_POLAR_DIGIT_SPLICE_MONO = prove
 (`!(k:K ring) (vJ:B->bool) t (u:A->(B->num)->K) L d c.
        c IN ring_carrier k
        ==> abc_polar_digit_splice k vJ t u L
              (tr_mv_polynomial_monomial k d c) =
            poly_mul k (poly_const k c) (abc_polar_digit_term k vJ t u L d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vJ:B->bool`; `t:num`; `u:A->(B->num)->K`;
                 `L:((A->num)->K)->((B->num)->K)`;
                 `tr_mv_polynomial_monomial (k:K ring) (d:A->num) c`;
                 `{d:A->num}`] ABC_POLAR_DIGIT_SPLICE_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SING; TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY;
               ABC_POLAR_DIGIT_SCALED_TERM_IN]);;

let ABC_POLAR_DIGIT_SPLICE_IN = prove
 (`!(k:K ring) (vJ:B->bool) t (u:A->(B->num)->K) L f.
        abc_polar_digit_splice k vJ t u L f IN ring_carrier(poly_ring k vJ)`,
  REWRITE_TAC[abc_polar_digit_splice; RING_SUM]);;

let ABC_POLAR_DIGIT_SPLICE_LINEAR_GEN = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) t u L.
        abc_polar_poly_linear k vI vJ (abc_polar_digit_splice k vJ t u L)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`; `vJ:B->bool`;
                 `abc_polar_digit_term k vJ t (u:A->(B->num)->K) L`]
    ABC_POLAR_EXTEND_BASIS_LINEAR) THEN
  REWRITE_TAC[ABC_POLAR_DIGIT_TERM_IN; GSYM ABC_POLAR_DIGIT_SPLICE_TERM; ETA_AX]);;

let ABC_POLAR_DIGIT_SPLICE_ADD = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) t u L x y.
     x IN ring_carrier (poly_ring k vI) /\ y IN ring_carrier (poly_ring k vI)
     ==> abc_polar_digit_splice k vJ t u L (poly_add k x y) =
         poly_add k (abc_polar_digit_splice k vJ t u L x)
                    (abc_polar_digit_splice k vJ t u L y)`,
  SIMP_TAC[REWRITE_RULE[abc_polar_poly_linear]
    ABC_POLAR_DIGIT_SPLICE_LINEAR_GEN]);;

let ABC_POLAR_DIGIT_INDUCT = prove
 (`!(k:K ring) (vs:V->bool) (Q:(V->num)->bool) P.
        P (poly_0 k) /\
        (!x y. x IN ring_carrier(poly_ring k vs) /\
               y IN ring_carrier(poly_ring k vs) /\ P x /\ P y
               ==> P (poly_add k x y)) /\
        (!d c. monomial vs d /\ Q d /\ c IN ring_carrier k
               ==> P (tr_mv_polynomial_monomial k d c))
        ==> !f. f IN ring_carrier(poly_ring k vs) /\
                (!d. ~(f d = ring_0 k) ==> Q d)
                ==> P f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:(V->num)->K` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABC_HOMOGENEOUS_POLY_AS_SUM) THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (vs:V->bool)`;
                 `\x:(V->num)->K. x IN ring_carrier(poly_ring k vs) /\ P x`;
                 `\d:V->num. tr_mv_polynomial_monomial (k:K ring) d (f d)`;
                 `{d | ~((f:(V->num)->K) d = ring_0 k)}`] RING_SUM_CLOSED) THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_RING_0; ABC_POLAR_POLY_RING_ADD; ABC_POLAR_POLY_CLOSED;
    ABC_POLAR_POLY_SUPPORT_MONOMIAL; POLY_MONOMIAL_IN_CARRIER;
    TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; monomial]);;

let ABC_POLAR_DIGIT_LO_HI = prove
 (`!t (l:V->num) h.
        0 < t /\ (!i. l i < t)
        ==> (\i. monomial_mul l (\i. t * h i) i MOD t) = l /\
            (\i. monomial_mul l (\i. t * h i) i DIV t) = h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:V. (l i + t * h i) DIV t = h i /\ (l i + t * h i) MOD t = l i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVMOD_UNIQ];
    ASM_REWRITE_TAC[FUN_EQ_THM; monomial_mul]]);;

let ABC_POLAR_DIGIT_DECOMP = prove
 (`!t (d:V->num).
        monomial_mul (\i. d i MOD t) (\i. t * d i DIV t) = d`,
  REWRITE_TAC[FUN_EQ_THM; monomial_mul] THEN
  MESON_TAC[DIVISION_SIMP; ADD_SYM]);;

let ABC_POLAR_DIGIT_WEIGHT_SPLIT = prove
 (`!(w:V->num) d t.
        FINITE(monomial_vars d)
        ==> abc_homogeneous_weight w d =
            abc_homogeneous_weight w (\i. d i MOD t) +
            t * abc_homogeneous_weight w (\i. d i DIV t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_homogeneous_weight] THEN
  SUBGOAL_THEN
   `nsum (monomial_vars (\i. (d:V->num) i MOD t)) (\i. d i MOD t * w i) =
    nsum (monomial_vars d) (\i. (d i MOD t) * w i) /\
    nsum (monomial_vars (\i. (d:V->num) i DIV t)) (\i. d i DIV t * w i) =
    nsum (monomial_vars d) (\i. (d i DIV t) * w i)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_SUPERSET THEN
    REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[DIV_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_LMUL; NSUM_ADD; NSUM_EQ]);;

let ABC_POLAR_DIGIT_WEIGHT_GE = prove
 (`!(w:V->num) d i.
        FINITE(monomial_vars d) ==> d i * w i <= abc_homogeneous_weight w d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_homogeneous_weight] THEN
  ASM_CASES_TAC `(d:V->num) i = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LE_0] THEN
  MP_TAC(ISPECL [`{i:V}`; `monomial_vars (d:V->num)`; `\i:V. d i * (w:V->num) i`]
    NSUM_SUBSET_SIMPLE) THEN
  ASM_SIMP_TAC[NSUM_SING; SING_SUBSET; monomial_vars; IN_ELIM_THM]);;

let ABC_POLAR_DIGIT_EXPAND_OPS = prove
 (`!(k:K ring) (vs:V->bool) t.
        abc_polar_digit_expand k vs t (poly_0 k) = poly_0 k /\
        abc_polar_digit_expand k vs t (poly_1 k) = poly_1 k /\
        (!c. c IN ring_carrier k
             ==> abc_polar_digit_expand k vs t (poly_const k c) =
                 poly_const k c) /\
        (!i. i IN vs
             ==> abc_polar_digit_expand k vs t (poly_var k i) =
                 ring_pow (poly_ring k vs) (poly_var k i) t) /\
        (!x y. x IN ring_carrier(poly_ring k vs) /\
               y IN ring_carrier(poly_ring k vs)
               ==> abc_polar_digit_expand k vs t (poly_add k x y) =
                   poly_add k (abc_polar_digit_expand k vs t x)
                              (abc_polar_digit_expand k vs t y)) /\
        (!x y. x IN ring_carrier(poly_ring k vs) /\
               y IN ring_carrier(poly_ring k vs)
               ==> abc_polar_digit_expand k vs t (poly_mul k x y) =
                   poly_mul k (abc_polar_digit_expand k vs t x)
                              (abc_polar_digit_expand k vs t y))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_DIGIT_EXPAND_HOM) THEN
  REWRITE_TAC[ring_homomorphism; ABC_POLAR_POLY_RING_0; ABC_POLAR_POLY_RING_1;
              ABC_POLAR_POLY_RING_ADD; ABC_POLAR_POLY_RING_MUL] THEN
  ASM_SMT_TAC[abc_polar_digit_expand; POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST;
    POLY_EXTEND_VAR; RING_POW; POLY_VAR]);;

let ABC_POLAR_DIGIT_EXPAND_CMUL = prove
 (`!(k:K ring) (vs:V->bool) t c x.
        c IN ring_carrier k /\ x IN ring_carrier(poly_ring k vs)
        ==> abc_polar_digit_expand k vs t (poly_mul k (poly_const k c) x) =
            poly_mul k (poly_const k c) (abc_polar_digit_expand k vs t x)`,
  SIMP_TAC[ABC_POLAR_DIGIT_EXPAND_OPS; ABC_POLAR_POLY_CLOSED]);;

let ABC_POLAR_DIGIT_SPLICE_0 = prove
 (`!(k:K ring) (vJ:B->bool) t (u:A->(B->num)->K) L.
        abc_polar_digit_splice k vJ t u L (poly_0 k) = poly_0 k`,
  REWRITE_TAC[abc_polar_digit_splice; TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY;
              EMPTY_GSPEC; RING_SUM_CLAUSES; ABC_POLAR_POLY_RING_0]);;

let ABC_POLAR_DIGIT_SPLICE_MUL_EXPAND = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) t u L l g.
        0 < t /\ abc_polar_poly_linear k vI vJ L /\
        (!i. i IN vI ==> u i IN ring_carrier(poly_ring k vJ)) /\
        monomial vI l /\ (!i. l i < t) /\
        g IN ring_carrier(poly_ring k vI)
        ==> abc_polar_digit_splice k vJ t u L
              (poly_mul k (tr_mv_polynomial_monomial k l (ring_1 k))
                          (abc_polar_digit_expand k vI t g)) =
            poly_mul k
              (poly_extend (k,poly_ring k vJ) (poly_const k) u
                 (tr_mv_polynomial_monomial k l (ring_1 k)))
              (abc_polar_digit_expand k vJ t (L g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(L:((A->num)->K)->((B->num)->K)) (poly_0 k) = poly_0 k`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABC_POLAR_POLY_LINEAR_0]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_mv_polynomial_monomial k l (ring_1 k) IN
                ring_carrier(poly_ring (k:K ring) (vI:A->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_MONO_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend (k,poly_ring k vJ) (poly_const k) (u:A->(B->num)->K)
                 (tr_mv_polynomial_monomial k (l:A->num) (ring_1 k)) IN
                ring_carrier(poly_ring (k:K ring) (vJ:B->bool))`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`; `\d:A->num. T`;
     `\g. abc_polar_digit_splice k vJ t u L
              (poly_mul k (tr_mv_polynomial_monomial k l (ring_1 k))
                          (abc_polar_digit_expand k vI t g)) =
            poly_mul k
              (poly_extend (k,poly_ring k vJ) (poly_const k) u
                 (tr_mv_polynomial_monomial k l (ring_1 k)))
              (abc_polar_digit_expand k vJ t
                 ((L:((A->num)->K)->((B->num)->K)) g))`]
     ABC_POLAR_DIGIT_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_DIGIT_EXPAND_OPS; ABC_POLAR_DIGIT_POLY_MUL_0;
                 ABC_POLAR_DIGIT_SPLICE_0];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(L:((A->num)->K)->((B->num)->K)) x IN ring_carrier(poly_ring k vJ) /\
      L y IN ring_carrier(poly_ring k vJ) /\
      L (poly_add k x y) = poly_add k (L x) (L y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[abc_polar_poly_linear]; ALL_TAC] THEN
    SUBGOAL_THEN
     `abc_polar_digit_expand k vI t (x:(A->num)->K) IN
        ring_carrier(poly_ring k vI) /\
      abc_polar_digit_expand k vI t (y:(A->num)->K) IN
        ring_carrier(poly_ring k vI) /\
      abc_polar_digit_expand k vJ t
        ((L:((A->num)->K)->((B->num)->K)) x) IN ring_carrier(poly_ring k vJ) /\
      abc_polar_digit_expand k vJ t (L y) IN ring_carrier(poly_ring k vJ)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ABC_POLAR_DIGIT_EXPAND_IN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_mul k (tr_mv_polynomial_monomial k l (ring_1 k))
        (abc_polar_digit_expand k vI t (x:(A->num)->K)) IN
        ring_carrier(poly_ring k vI) /\
      poly_mul k (tr_mv_polynomial_monomial k l (ring_1 k))
        (abc_polar_digit_expand k vI t (y:(A->num)->K)) IN
        ring_carrier(poly_ring k vI)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_DIGIT_EXPAND_OPS; ABC_POLAR_DIGIT_POLY_LDISTRIB;
                 ABC_POLAR_DIGIT_SPLICE_ADD];
    MAP_EVERY X_GEN_TAC [`h:A->num`; `c:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_DIGIT_EXPAND_MONO; ABC_POLAR_DIGIT_MONO_MUL; RING_1;
      RING_MUL_LID; ABC_POLAR_DIGIT_SPLICE_MONO; abc_polar_digit_term;
      ABC_POLAR_DIGIT_LO_HI] THEN
    ASM_SMT_TAC[ABC_POLAR_DIGIT_MONO_SCALE; ABC_POLAR_MONO_IN; abc_polar_poly_linear;
      ABC_POLAR_DIGIT_EXPAND_CMUL; ABC_POLAR_DIGIT_POLY_MUL_LCOMM; POLY_CONST;
      ABC_POLAR_DIGIT_EXPAND_IN]]);;

let ABC_POLAR_DIGIT_MONO_1 = prove
 (`!(k:K ring). tr_mv_polynomial_monomial k (\i:V. 0) (ring_1 k) = poly_1 k`,
  REWRITE_TAC[poly_1; poly_const; tr_mv_polynomial_monomial; monomial_1]);;

let ABC_POLAR_DIGIT_SPLICE_ONE = prove
 (`!(k:K ring) (vJ:B->bool) t (u:A->(B->num)->K) L.
        0 < t /\ L (poly_1 k) = poly_1 k
        ==> abc_polar_digit_splice k vJ t u L (poly_1 k) = poly_1 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `poly_1 k = tr_mv_polynomial_monomial (k:K ring) (\i:A. 0) (ring_1 k)`
  SUBST1_TAC THENL [REWRITE_TAC[ABC_POLAR_DIGIT_MONO_1]; ALL_TAC] THEN
  SIMP_TAC[ABC_POLAR_DIGIT_SPLICE_MONO; RING_1; abc_polar_digit_term; MOD_0; DIV_0;
    ABC_POLAR_DIGIT_MONO_1] THEN
  ASM_SMT_TAC[POLY_EXTEND_1; RING_HOMOMORPHISM_POLY_CONST; ABC_POLAR_DIGIT_EXPAND_OPS;
    ABC_POLAR_POLY_RING_1; poly_1; ABC_POLAR_POLY_RING_MUL; RING_MUL_LID; RING_1]);;

let ABC_POLAR_DIGIT_MONOMIAL_LO_HI = prove
 (`!(vs:V->bool) t d.
        monomial vs d
        ==> monomial vs (\i. d i MOD t) /\ monomial vs (\i. d i DIV t)`,
  ASM_SMT_TAC[MONOMIAL_DIVISOR; monomial_divides; DIV_LE]);;

let ABC_POLAR_DIGIT_MONO_SPLIT = prove
 (`!(k:K ring) (vs:V->bool) t d c.
        monomial vs d /\ c IN ring_carrier k
        ==> tr_mv_polynomial_monomial k d c =
            poly_mul k (tr_mv_polynomial_monomial k (\i. d i MOD t) (ring_1 k))
              (abc_polar_digit_expand k vs t
                 (tr_mv_polynomial_monomial k (\i. d i DIV t) c))`,
  ASM_SMT_TAC[ABC_POLAR_DIGIT_MONOMIAL_LO_HI; ABC_POLAR_DIGIT_EXPAND_MONO;
    ABC_POLAR_DIGIT_MONO_MUL; RING_1; RING_MUL_LID; ABC_POLAR_DIGIT_DECOMP]);;

let ABC_POLAR_DIGIT_SPLICE_KILL = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) t u L f g.
        0 < t /\ abc_polar_poly_linear k vI vJ L /\
        (!i. i IN vI ==> u i IN ring_carrier(poly_ring k vJ)) /\
        f IN ring_carrier(poly_ring k vI) /\
        (!h. h IN ring_carrier(poly_ring k vI)
             ==> L (poly_mul k f h) = poly_0 k) /\
        g IN ring_carrier(poly_ring k vI)
        ==> abc_polar_digit_splice k vJ t u L
              (poly_mul k (abc_polar_digit_expand k vI t f) g) = poly_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abc_polar_digit_expand k vI t (f:(A->num)->K) IN
                ring_carrier(poly_ring k vI)`
  ASSUME_TAC THENL [REWRITE_TAC[ABC_POLAR_DIGIT_EXPAND_IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`; `\d:A->num. T`;
     `\g. abc_polar_digit_splice k vJ t (u:A->(B->num)->K)
            (L:((A->num)->K)->((B->num)->K))
            (poly_mul k (abc_polar_digit_expand k vI t f) g) = poly_0 k`]
     ABC_POLAR_DIGIT_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_DIGIT_POLY_MUL_0; ABC_POLAR_DIGIT_SPLICE_0];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_mul k (abc_polar_digit_expand k vI t f) (x:(A->num)->K) IN
        ring_carrier(poly_ring k vI) /\
      poly_mul k (abc_polar_digit_expand k vI t f) (y:(A->num)->K) IN
        ring_carrier(poly_ring k vI)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_DIGIT_POLY_LDISTRIB; ABC_POLAR_DIGIT_SPLICE_ADD;
                 ABC_POLAR_POLY_ADD_0];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `t:num` o
      MATCH_MP ABC_POLAR_DIGIT_MONOMIAL_LO_HI) THEN
    MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`; `t:num`; `d:A->num`; `c:K`]
      ABC_POLAR_DIGIT_MONO_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC `ml = tr_mv_polynomial_monomial (k:K ring)
                       (\i. (d:A->num) i MOD t) (ring_1 k)` THEN
    ABBREV_TAC `mh = tr_mv_polynomial_monomial (k:K ring)
                       (\i. (d:A->num) i DIV t) c` THEN
    SUBGOAL_THEN
     `ml IN ring_carrier(poly_ring k (vI:A->bool)) /\
      mh IN ring_carrier(poly_ring (k:K ring) vI)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ABC_POLAR_MONO_IN; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; monomial];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `abc_polar_digit_expand k vI t (mh:(A->num)->K) IN
      ring_carrier(poly_ring k vI)`
    ASSUME_TAC THENL [REWRITE_TAC[ABC_POLAR_DIGIT_EXPAND_IN]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_DIGIT_POLY_MUL_LCOMM] THEN
    ASM_SMT_TAC[ABC_POLAR_DIGIT_EXPAND_OPS; ABC_POLAR_DIGIT_SPLICE_MUL_EXPAND;
      ABC_POLAR_POLY_CLOSED; POLY_EXTEND; ABC_POLAR_DIGIT_POLY_MUL_0]]);;

let ABC_POLAR_DIGIT_EXPAND_HOMOG = prove
 (`!(k:K ring) (vs:V->bool) (w:V->num) t f a.
        f IN ring_carrier(poly_ring k vs) /\
        abc_is_weighted_homogeneous k w f a
        ==> abc_is_weighted_homogeneous k w
              (abc_polar_digit_expand k vs t f) (t * a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_digit_expand] THEN
  MATCH_MP_TAC ABC_HOMOGENEOUS_BIND1 THEN
  EXISTS_TAC `vs:V->bool` THEN EXISTS_TAC `\i:V. t * (w:V->num) i` THEN
  ASM_SMT_TAC[ABC_HOMOGENEOUS_REWEIGHT; RING_POW; POLY_VAR;
    ABC_IS_WEIGHTED_HOMOGENEOUS_POW; ABC_IS_WEIGHTED_HOMOGENEOUS_VAR]);;

let ABC_POLAR_DIGIT_TERM_HOMOG = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (wI:A->num) (wJ:B->num) t u L d.
        abc_polar_poly_linear k vI vJ L /\
        (!i. i IN vI
             ==> u i IN ring_carrier(poly_ring k vJ) /\
                 abc_is_weighted_homogeneous k wJ (u i) (wI i)) /\
        (!f a. f IN ring_carrier(poly_ring k vI) /\
               abc_is_weighted_homogeneous k wI f a
               ==> abc_is_weighted_homogeneous k wJ (L f) a) /\
        monomial vI d
        ==> abc_is_weighted_homogeneous k wJ
              (abc_polar_digit_term k vJ t u L d)
              (abc_homogeneous_weight wI d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `t:num` o
    MATCH_MP ABC_POLAR_DIGIT_MONOMIAL_LO_HI) THEN
  SUBGOAL_THEN `FINITE(monomial_vars(d:A->num))` ASSUME_TAC THENL
   [ASM_SMT_TAC[monomial]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SPECL [`wI:A->num`; `t:num`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM]
      (ONCE_REWRITE_RULE[SWAP_FORALL_THM] ABC_POLAR_DIGIT_WEIGHT_SPLIT))) THEN
  REWRITE_TAC[abc_polar_digit_term] THEN
  MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_MUL THEN
  EXISTS_TAC `vJ:B->bool` THEN
  REWRITE_TAC[POLY_EXTEND; ABC_POLAR_DIGIT_EXPAND_IN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_HOMOGENEOUS_BIND1 THEN
    MAP_EVERY EXISTS_TAC [`vI:A->bool`; `wI:A->num`] THEN
    ASM_SIMP_TAC[ABC_POLAR_MONO_IN; ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL];
    ASM_SMT_TAC[ABC_POLAR_DIGIT_EXPAND_HOMOG; ABC_POLAR_MONO_IN; abc_polar_poly_linear;
      ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL]]);;

let ABC_POLAR_DIGIT_SPLICE_HOMOG = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (wI:A->num) (wJ:B->num) t u L g b.
        0 < t /\ abc_polar_poly_linear k vI vJ L /\
        (!i. i IN vI
             ==> u i IN ring_carrier(poly_ring k vJ) /\
                 abc_is_weighted_homogeneous k wJ (u i) (wI i)) /\
        (!f a. f IN ring_carrier(poly_ring k vI) /\
               abc_is_weighted_homogeneous k wI f a
               ==> abc_is_weighted_homogeneous k wJ (L f) a) /\
        g IN ring_carrier(poly_ring k vI) /\
        abc_is_weighted_homogeneous k wI g b
        ==> abc_is_weighted_homogeneous k wJ
              (abc_polar_digit_splice k vJ t u L g) b`,
  ASM_SMT_TAC[ABC_POLAR_DIGIT_SPLICE_TERM; ABC_IS_WEIGHTED_HOMOGENEOUS_SUM;
    POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_POLY_SUPPORT_MONOMIAL;
    abc_is_weighted_homogeneous; ABC_POLAR_DIGIT_SCALED_TERM_IN; ABC_HOMOGENEOUS_SMUL;
    ABC_POLAR_DIGIT_TERM_IN; ABC_POLAR_DIGIT_TERM_HOMOG]);;

let ABC_POLAR_DIGIT_CARRY_LOW = prove
 (`!t (d:V->num) i.
        0 < t /\ d i MOD t + 1 < t
        ==> (\k. monomial_mul (monomial_var i) d k MOD t) =
            monomial_mul (monomial_var i) (\k. d k MOD t) /\
            (\k. monomial_mul (monomial_var i) d k DIV t) = (\k. d k DIV t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_var; AND_FORALL_THM] THEN
  X_GEN_TAC `k:V` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC(MESON[] `(a:num = q /\ b:num = r) ==> b = r /\ a = q`) THEN
  MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_SMT_TAC[]);;

let ABC_POLAR_DIGIT_CARRY_HIGH = prove
 (`!t (d:V->num) i.
        0 < t /\ d i MOD t + 1 = t
        ==> (\k. monomial_mul (monomial_var i) d k MOD t) =
            (\k. if k = i then 0 else d k MOD t) /\
            (\k. monomial_mul (monomial_var i) d k DIV t) =
            monomial_mul (monomial_var i) (\k. d k DIV t) /\
            monomial_mul (\k. if k = i then 0 else d k MOD t)
                         (\k. if k = i then t - 1 else 0) =
            (\k. d k MOD t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_var; AND_FORALL_THM] THEN
  X_GEN_TAC `k:V` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[] `(a:num = q /\ b:num = r) ==> b = r /\ a = q`) THEN
    MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_SMT_TAC[];
    UNDISCH_TAC `(d:V->num) i MOD t + 1 = t` THEN ARITH_TAC]);;

let ABC_POLAR_DIGIT_RING_LEMMA = prove
 (`!(r:R ring) a x y e.
        a IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_mul r a (ring_mul r (ring_mul r x y) e) =
            ring_mul r x (ring_mul r (ring_mul r a y) e)`,
  RING_TAC);;

let ABC_POLAR_DIGIT_CARRY_ARITH = prove
 (`!t w wl wh m.
        m + 1 = t /\ m * w <= wl ==> t * (w + wh) <= w + (wl + t * wh)`,
  ASM_SMT_TAC[]);;

let ABC_POLAR_DIGIT_TERM_X_MUL = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (wI:A->num) t u L i j D d b.
        0 < t /\ abc_polar_poly_linear k vI vJ L /\
        (!i. i IN vI ==> u i IN ring_carrier(poly_ring k vJ)) /\
        i IN vI /\ j IN vJ /\ u i = poly_var k j /\
        (!f a. f IN ring_carrier(poly_ring k vI) /\
               abc_is_weighted_homogeneous k wI f a /\ wI i + a <= D
               ==> L (poly_mul k (poly_var k i) f) =
                   poly_mul k (poly_var k j) (L f)) /\
        monomial vI d /\ abc_homogeneous_weight wI d = b /\
        (wI i + b) DIV t <= D
        ==> abc_polar_digit_term k vJ t u L (monomial_mul (monomial_var i) d) =
            poly_mul k (poly_var k j) (abc_polar_digit_term k vJ t u L d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `t:num` o
    MATCH_MP ABC_POLAR_DIGIT_MONOMIAL_LO_HI) THEN
  SUBGOAL_THEN `ring_homomorphism (poly_ring k vI,poly_ring k vJ)
                  (poly_extend (k,poly_ring k vJ) (poly_const k)
                     (u:A->(B->num)->K))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ABC_POLAR_POLY_RING_MUL] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  SUBGOAL_THEN `poly_var k (i:A) IN ring_carrier(poly_ring (k:K ring) vI) /\
                poly_var k (j:B) IN ring_carrier(poly_ring k vJ)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_VAR]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend (k,poly_ring k vJ) (poly_const k)
                  (u:A->(B->num)->K) (poly_var k i) = poly_var k (j:B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial k (\k. (d:A->num) k MOD t) (ring_1 k) IN
      ring_carrier(poly_ring (k:K ring) vI) /\
    tr_mv_polynomial_monomial k (\k. (d:A->num) k DIV t) (ring_1 k) IN
      ring_carrier(poly_ring (k:K ring) vI)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_MONO_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L:((A->num)->K)->((B->num)->K))
      (tr_mv_polynomial_monomial k (\k. (d:A->num) k DIV t) (ring_1 k)) IN
    ring_carrier(poly_ring k vJ)`
  ASSUME_TAC THENL [ASM_SMT_TAC[abc_polar_poly_linear]; ALL_TAC] THEN
  ASM_CASES_TAC `(d:A->num) i MOD t + 1 < t` THENL
   [ASM_SMT_TAC[abc_polar_digit_term; ABC_POLAR_DIGIT_CARRY_LOW; ABC_POLAR_DIGIT_VAR_MONO;
      ABC_POLAR_DIGIT_MONO_MUL; RING_1; RING_MUL_LID; ABC_POLAR_DIGIT_POLY_MUL_ASSOC;
      POLY_EXTEND; ABC_POLAR_DIGIT_EXPAND_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A->num) i MOD t + 1 = t` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `monomial vI (\k. if k = i then 0 else (d:A->num) k MOD t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MONOMIAL_DIVISOR; monomial_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `wI i + abc_homogeneous_weight wI (\k. (d:A->num) k DIV t) <= D`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `(wI (i:A) + b) DIV t` THEN
    ASM_SIMP_TAC[LE_RDIV_EQ; GSYM LT_NZ] THEN
    UNDISCH_TAC `abc_homogeneous_weight wI (d:A->num) = b` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `FINITE(monomial_vars(d:A->num)) /\
                  FINITE(monomial_vars(\k. (d:A->num) k MOD t))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[monomial]; ALL_TAC] THEN
    MP_TAC(ISPECL [`wI:A->num`; `d:A->num`; `t:num`]
      ABC_POLAR_DIGIT_WEIGHT_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ABC_POLAR_DIGIT_CARRY_ARITH THEN
    EXISTS_TAC `(d:A->num) i MOD t` THEN ASM_SMT_TAC[ABC_POLAR_DIGIT_WEIGHT_GE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[abc_polar_digit_term; ABC_POLAR_DIGIT_CARRY_HIGH] THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial k (\k. (d:A->num) k MOD t) (ring_1 k) =
    poly_mul k
      (tr_mv_polynomial_monomial k (\k. if k = i then 0 else d k MOD t)
         (ring_1 k))
      (ring_pow (poly_ring k vI) (poly_var (k:K ring) i) (t - 1))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[POLY_RING_VAR_POW; GSYM tr_mv_polynomial_monomial;
      ABC_POLAR_DIGIT_MONO_MUL; RING_1; RING_MUL_LID; ABC_POLAR_DIGIT_CARRY_HIGH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial k
      (monomial_mul (monomial_var i) (\k. (d:A->num) k DIV t)) (ring_1 k) =
    poly_mul k (poly_var k i)
      (tr_mv_polynomial_monomial k (\k. d k DIV t) (ring_1 (k:K ring)))`
  SUBST1_TAC THENL
   [SIMP_TAC[ABC_POLAR_DIGIT_VAR_MONO; ABC_POLAR_DIGIT_MONO_MUL; RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(L:((A->num)->K)->((B->num)->K))
      (poly_mul k (poly_var k i)
         (tr_mv_polynomial_monomial k (\k. (d:A->num) k DIV t) (ring_1 k))) =
    poly_mul k (poly_var k j)
      (L (tr_mv_polynomial_monomial k (\k. d k DIV t) (ring_1 k)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_DIGIT_EXPAND_OPS; ABC_POLAR_MONO_IN; RING_POW] THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring k vJ) (poly_var k j) t =
    poly_mul k (poly_var k j)
      (ring_pow (poly_ring k vJ) (poly_var (k:K ring) (j:B)) (t - 1))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ring_pow; ABC_POLAR_POLY_RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (vJ:B->bool)`;
    `poly_extend (k,poly_ring k vJ) (poly_const k) (u:A->(B->num)->K)
       (tr_mv_polynomial_monomial k
          (\k. if k = i then 0 else (d:A->num) k MOD t) (ring_1 k))`;
    `poly_var (k:K ring) (j:B)`;
    `ring_pow (poly_ring k vJ) (poly_var (k:K ring) (j:B)) (t - 1)`;
    `abc_polar_digit_expand k vJ t
       ((L:((A->num)->K)->((B->num)->K))
          (tr_mv_polynomial_monomial k (\k. (d:A->num) k DIV t) (ring_1 k)))`]
    ABC_POLAR_DIGIT_RING_LEMMA) THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_RING_MUL; POLY_EXTEND; RING_POW;
               ABC_POLAR_DIGIT_EXPAND_IN]);;

let ABC_POLAR_DIGIT_SPLICE_X_MUL = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (wI:A->num) t u L i j D g b.
        0 < t /\ abc_polar_poly_linear k vI vJ L /\
        (!i. i IN vI ==> u i IN ring_carrier(poly_ring k vJ)) /\
        i IN vI /\ j IN vJ /\ u i = poly_var k j /\
        (!f a. f IN ring_carrier(poly_ring k vI) /\
               abc_is_weighted_homogeneous k wI f a /\ wI i + a <= D
               ==> L (poly_mul k (poly_var k i) f) =
                   poly_mul k (poly_var k j) (L f)) /\
        g IN ring_carrier(poly_ring k vI) /\
        abc_is_weighted_homogeneous k wI g b /\
        (wI i + b) DIV t <= D
        ==> abc_polar_digit_splice k vJ t u L (poly_mul k (poly_var k i) g) =
            poly_mul k (poly_var k j) (abc_polar_digit_splice k vJ t u L g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `poly_var k (i:A) IN ring_carrier(poly_ring (k:K ring) vI) /\
                poly_var k (j:B) IN ring_carrier(poly_ring k vJ)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_VAR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`;
     `\d:A->num. abc_homogeneous_weight wI d = b`;
     `\g. abc_polar_digit_splice k vJ t (u:A->(B->num)->K)
            (L:((A->num)->K)->((B->num)->K))
            (poly_mul k (poly_var k i) g) =
          poly_mul k (poly_var k j) (abc_polar_digit_splice k vJ t u L g)`]
     ABC_POLAR_DIGIT_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[abc_is_weighted_homogeneous]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_DIGIT_POLY_MUL_0;
     ABC_POLAR_DIGIT_SPLICE_0];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_mul k (poly_var k i) (x:(A->num)->K) IN
        ring_carrier(poly_ring k vI) /\
      poly_mul k (poly_var k i) (y:(A->num)->K) IN
        ring_carrier(poly_ring k vI) /\
      abc_polar_digit_splice k vJ t (u:A->(B->num)->K)
        (L:((A->num)->K)->((B->num)->K)) x IN ring_carrier(poly_ring k vJ) /\
      abc_polar_digit_splice k vJ t u L y IN ring_carrier(poly_ring k vJ)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_DIGIT_SPLICE_IN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_DIGIT_POLY_LDISTRIB; ABC_POLAR_DIGIT_SPLICE_ADD];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_mul k (poly_var k (i:A)) (tr_mv_polynomial_monomial k d c) =
      tr_mv_polynomial_monomial k (monomial_mul (monomial_var i) (d:A->num))
        (c:K)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_DIGIT_VAR_MONO; ABC_POLAR_DIGIT_MONO_MUL; RING_1;
        RING_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_DIGIT_SPLICE_MONO] THEN
    MP_TAC(SPEC_ALL ABC_POLAR_DIGIT_TERM_X_MUL) THEN
    ASM_SMT_TAC[ABC_POLAR_DIGIT_POLY_MUL_LCOMM; POLY_CONST; ABC_POLAR_DIGIT_TERM_IN]]);;
