(* ========================================================================= *)
(* Iterating an infinitesimal translation: the finite-difference trick that  *)
(* computes a p-th iterate from a p-fold translation in characteristic p.    *)
(* Over a ring of characteristic p, p forward differences are one forward    *)
(* difference for the p-fold translation (ABC_ZERO_ITERATE_DIFF_P); if a     *)
(* translation expands in powers of X with derivatives as coefficients, the  *)
(* n-fold difference starts with X^n times the n-fold derivative             *)
(* (ABC_ZERO_ITERATE_DIFF_COEFF); comparing with an expansion of the p-fold  *)
(* translation in powers of X^p gives ABC_ZERO_ITERATE_INFINITESIMAL.        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - In place of the translation x to x + h of an additive commutative       *)
(*   monoid there is an arbitrary map tr:M->M; x + n h is ITER n tr x, so    *)
(*   x + p h is ITER p tr x. This is more general: the proofs only use       *)
(*   that the shift by n h is the n-th iterate of the shift by h. Users      *)
(*   instantiate tr with a translation and rewrite ITER p tr x.              *)
(* - The forward difference is the internal constant                         *)
(*   abc_zero_fwd_diff r tr g, the function x to g(tr x) - g(x) in the ring  *)
(*   r of values; it is iterated by ITER.                                    *)
(* - The commutative ring is r:A ring; that it has the prime characteristic  *)
(*   p is prime p /\ ring_char r = p. Univariate polynomials are             *)
(*   poly_ring r (:1), X is poly_var r one and the coefficient of X^m is     *)
(*   coeff m. The families F:B->M->(1->num)->A take values in                *)
(*   poly_ring r (:1) (an explicit hypothesis); a finite set of exponents    *)
(*   is S:num->bool with FINITE S.                                           *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Forward differences (internal).                                           *)
(* ------------------------------------------------------------------------- *)

let abc_zero_fwd_diff = new_definition
 `abc_zero_fwd_diff (r:B ring) (tr:M->M) (g:M->B) =
        \x. ring_sub r (g(tr x)) (g x)`;;

(* ------------------------------------------------------------------------- *)
(* p differences are one difference for the p-fold translation.              *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_FWD_DIFF_ITER_IN = prove
 (`!(r:B ring) (tr:M->M) (g:M->B).
        (!y. g y IN ring_carrier r)
        ==> !k y. ITER k (abc_zero_fwd_diff r tr) g y IN ring_carrier r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[ITER; abc_zero_fwd_diff; RING_SUB]);;

let ABC_ZERO_PASCAL_SUM = prove
 (`!(r:A ring) (b:num->A) n.
        (!k. b k IN ring_carrier r)
        ==> ring_sum r (0..SUC n)
              (\k. ring_mul r (ring_of_num r (binom(SUC n,k))) (b k)) =
            ring_add r
              (ring_sum r (0..n)
                 (\k. ring_mul r (ring_of_num r (binom(n,k))) (b(SUC k))))
              (ring_sum r (0..n)
                 (\k. ring_mul r (ring_of_num r (binom(n,k))) (b k)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `C = \n k. ring_mul r (ring_of_num r (binom(n,k))) ((b:num->A) k)` THEN
  SUBGOAL_THEN `!n k. (C:num->num->A) n k IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n k. ring_mul r (ring_of_num r (binom(n,k))) ((b:num->A) k) =
          (C:num->num->A) n k`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (r:A ring) (0..SUC n) (\k. (C:num->num->A) (SUC n) k) =
    ring_add r ((b:num->A) 0) (ring_sum r (0..n) (\i. C (SUC n) (SUC i)))`
   SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `\k. (C:num->num->A) (SUC n) k`; `0`; `SUC n`]
      RING_SUM_CLAUSES_LEFT) THEN
    ASM_REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(C:num->num->A) (SUC n) 0 = b 0` SUBST1_TAC THENL
     [EXPAND_TAC "C" THEN ASM_SIMP_TAC[binom; RING_OF_NUM_1; RING_MUL_LID];
      AP_TERM_TAC] THEN
    REWRITE_TAC[ADD1; RING_SUM_OFFSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (r:A ring) (0..n) (\i. (C:num->num->A) (SUC n) (SUC i)) =
    ring_add r (ring_sum r (0..n) (\i. C n (SUC i)))
               (ring_sum r (0..n)
                  (\k. ring_mul r (ring_of_num r (binom(n,k)))
                                  ((b:num->A) (SUC k))))`
   SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_ADD; FINITE_NUMSEG; RING_MUL; RING_OF_NUM] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    EXPAND_TAC "C" THEN ASM_SIMP_TAC[binom; RING_OF_NUM_ADD; RING_ADD_RDISTRIB;
      RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (r:A ring) (0..n) (\i. (C:num->num->A) n (SUC i)) =
    ring_sum r (1..n) (\k. C n k)`
   SUBST1_TAC THENL
   [MP_TAC(ISPECL [`1`; `r:A ring`; `\k. (C:num->num->A) n k`; `0`; `n:num`]
      RING_SUM_OFFSET) THEN
    REWRITE_TAC[ADD1; ARITH_RULE `0 + 1 = 1`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[GSYM ADD1; RING_SUM_CLAUSES_NUMSEG;
      ARITH_RULE `1 <= SUC n`] THEN
    ASM_SMT_TAC[BINOM_LT; RING_OF_NUM_0; RING_MUL_LZERO; RING_ADD_RZERO;
      RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (r:A ring) (0..n) (\k. (C:num->num->A) n k) =
    ring_add r ((b:num->A) 0) (ring_sum r (1..n) (\k. C n k))`
   SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES_LEFT; binom; RING_OF_NUM_1;
     RING_MUL_LID];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_ADD_AC; RING_SUM]);;

let ABC_ZERO_SHIFT_EXPANSION = prove
 (`!(r:B ring) (tr:M->M) n (g:M->B) x.
        (!y. g y IN ring_carrier r)
        ==> g(ITER n tr x) =
            ring_sum r (0..n)
              (\k. ring_mul r (ring_of_num r (binom(n,k)))
                     (ITER k (abc_zero_fwd_diff r tr) g x))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[NUMSEG_SING; RING_SUM_SING; ITER; binom; RING_OF_NUM_1;
                 RING_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 ITER] THEN
  SUBGOAL_THEN
   `(g:M->B) (tr(ITER n tr x)) =
    ring_add r (abc_zero_fwd_diff r tr g (ITER n tr x)) (g(ITER n tr x))`
   SUBST1_TAC THENL
   [REWRITE_TAC[abc_zero_fwd_diff] THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[abc_zero_fwd_diff; RING_SUB; ITER_ALT; ABC_ZERO_PASCAL_SUM;
    ABC_ZERO_FWD_DIFF_ITER_IN]);;

let ABC_ZERO_ITERATE_DIFF_P = prove
 (`!(r:B ring) p (tr:M->M) (g:M->B) x.
        prime p /\ ring_char r = p /\ (!y. g y IN ring_carrier r)
        ==> ITER p (abc_zero_fwd_diff r tr) g x =
            ring_sub r (g(ITER p tr x)) (g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `tr:M->M`; `p:num`; `g:M->B`; `x:M`]
    ABC_ZERO_SHIFT_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`r:B ring`;
              `\k. ring_mul r (ring_of_num r (binom(p,k)))
                     (ITER k (abc_zero_fwd_diff (r:B ring) (tr:M->M))
                             (g:M->B) x)`;
              `{0,p}`] RING_SUM_SUPERSET) o
     lhand o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_NUMSEG; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[RING_OF_NUM_EQ_0; DIVIDES_PRIME_BINOM; RING_MUL_LZERO;
      ABC_ZERO_FWD_DIFF_ITER_IN];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
    NOT_IN_EMPTY; ITER; binom; BINOM_REFL; RING_OF_NUM_1; PRIME_IMP_NZ] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_1 r) ((g:M->B) x) = g x /\
    ring_mul r (ring_1 r) (ITER p (abc_zero_fwd_diff r tr) g x) =
    ITER p (abc_zero_fwd_diff r tr) g x`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RING_MUL_LID; ABC_ZERO_FWD_DIFF_ITER_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_ZERO_FWD_DIFF_ITER_IN] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; ABC_ZERO_FWD_DIFF_ITER_IN] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[ABC_ZERO_FWD_DIFF_ITER_IN]);;

(* ------------------------------------------------------------------------- *)
(* The leading coefficient of an iterated difference.                        *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ITER_FWD_DIFF_SUM = prove
 (`!(r:B ring) (tr:M->M) s (c:num->B) n (G:num->M->B) x.
        FINITE s /\ (!j. j IN s ==> c j IN ring_carrier r) /\
        (!j y. j IN s ==> G j y IN ring_carrier r)
        ==> ITER n (abc_zero_fwd_diff r tr)
                 (\y. ring_sum r s (\j. ring_mul r (c j) (G j y))) x =
            ring_sum r s (\j. ring_mul r (c j)
                                 (ITER n (abc_zero_fwd_diff r tr) (G j) x))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ITER_ALT] THEN
  SUBGOAL_THEN
   `abc_zero_fwd_diff r tr
      (\y. ring_sum r s (\j. ring_mul r ((c:num->B) j) ((G:num->M->B) j y))) =
    (\y. ring_sum r s
          (\j. ring_mul r (c j) (abc_zero_fwd_diff r (tr:M->M) (G j) y)))`
   SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; abc_zero_fwd_diff] THEN ASM_SMT_TAC[RING_SUM_SUB;
     RING_MUL; RING_SUM_EQ; RING_SUB_LDISTRIB];
    ALL_TAC] THEN
  ASM_SIMP_TAC[abc_zero_fwd_diff; RING_SUB]);;

let ABC_ZERO_ITERATE_DIFF_COEFF = prove
 (`!(r:A ring) (F:B->M->(1->num)->A) (tr:M->M) (D:num->B->B) x n f m.
        (!g y. F g y IN ring_carrier(poly_ring r (:1))) /\
        (!g. ?S. FINITE S /\ ~(0 IN S) /\ 1 IN S /\
                 !y. ring_sub (poly_ring r (:1)) (F g (tr y)) (F g y) =
                     ring_sum (poly_ring r (:1)) S
                       (\j. ring_mul (poly_ring r (:1))
                              (ring_pow (poly_ring r (:1)) (poly_var r one) j)
                              (F (D j g) y))) /\
        m <= n
        ==> coeff m (ITER n (abc_zero_fwd_diff (poly_ring r (:1)) tr)
                             (F f) x) =
            if m = n then coeff 0 (F (ITER n (D 1) f) x) else ring_0 r`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `FF:B->M->(1->num)->A`; `tr:M->M`;
                       `D:num->B->B`; `x:M`] THEN
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `m = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ITER]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:B`) THEN
  DISCH_THEN(X_CHOOSE_THEN `S:num->bool` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[ITER_ALT; abc_zero_fwd_diff] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_ZERO_ITER_FWD_DIFF_SUM o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_POW; RING_POLYNOMIAL; RING_POLYNOMIAL_VAR];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ETA_AX]] THEN
  REWRITE_TAC[coeff] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR];
      ASM_SMT_TAC[ABC_ZERO_FWD_DIFF_ITER_IN]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(if m = SUC n
     then (FF:B->M->(1->num)->A) (ITER n (D 1) ((D:num->B->B) 1 f)) x (\v. 0)
     else ring_0 r) IN ring_carrier r`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_POLYNOMIAL; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) S
      (\i. if i = 1
           then (if m = SUC n
                 then (FF:B->M->(1->num)->A) (ITER n (D 1) ((D:num->B->B) 1 f))
                        x (\v. 0)
                 else ring_0 r)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[RING_SUM_DELTA]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ABBREV_TAC `Q = ITER n (abc_zero_fwd_diff (poly_ring r (:1)) (tr:M->M))
                    ((FF:B->M->(1->num)->A) ((D:num->B->B) i f)) x` THEN
  SUBGOAL_THEN `ring_powerseries (r:A ring) (Q:(1->num)->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL;
     ABC_ZERO_FWD_DIFF_ITER_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul r (poly_pow r (poly_var r one) i) (Q:(1->num)->A) =
    poly_mul (r:A ring) Q (poly_pow r (poly_var r one) i)`
   SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_MUL_SYM; RING_POLYNOMIAL_IMP_POWERSERIES;
     RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `Q:(1->num)->A`; `one`; `i:num`; `m:num`]
    COEFF_POLY_MUL_VARPOW) THEN
  ASM_REWRITE_TAC[coeff] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[coeff]);;

(* ------------------------------------------------------------------------- *)
(* The p-th iterate of an infinitesimal translation.                         *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ITERATE_INFINITESIMAL = prove
 (`!(r:A ring) p (F:B->M->(1->num)->A) (tr:M->M) (D:num->B->B)
    (E:num->B->B) x f.
        prime p /\ ring_char r = p /\
        (!g y. F g y IN ring_carrier(poly_ring r (:1))) /\
        (!g. ?S. FINITE S /\ ~(0 IN S) /\ 1 IN S /\
                 !y. ring_sub (poly_ring r (:1)) (F g (tr y)) (F g y) =
                     ring_sum (poly_ring r (:1)) S
                       (\j. ring_mul (poly_ring r (:1))
                              (ring_pow (poly_ring r (:1)) (poly_var r one) j)
                              (F (D j g) y))) /\
        (!g. ?S. FINITE S /\ ~(0 IN S) /\ 1 IN S /\
                 !y. ring_sub (poly_ring r (:1)) (F g (ITER p tr y)) (F g y) =
                     ring_sum (poly_ring r (:1)) S
                       (\j. ring_mul (poly_ring r (:1))
                              (ring_pow (poly_ring r (:1))
                                 (ring_pow (poly_ring r (:1))
                                    (poly_var r one) p) j)
                              (F (E j g) y)))
        ==> coeff 0 (F (ITER p (D 1) f) x) = coeff 0 (F (E 1 f) x)`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `p:num`; `FF:B->M->(1->num)->A`;
    `tr:M->M`; `D:num->B->B`; `E:num->B->B`; `x:M`; `f:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FF:B->M->(1->num)->A`; `tr:M->M`; `D:num->B->B`;
                 `x:M`; `p:num`; `f:B`; `p:num`]
         ABC_ZERO_ITERATE_DIFF_COEFF) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ABC_ZERO_ITERATE_DIFF_P; RING_CHAR_POLY_RING] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:B`) THEN
  DISCH_THEN(X_CHOOSE_THEN `S:num->bool` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[coeff] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_POW; RING_POLYNOMIAL; RING_POLYNOMIAL_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) S
      (\j. if j = 1 then (FF:B->M->(1->num)->A) ((E:num->B->B) 1 f) x (\v. 0)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[RING_POLYNOMIAL;
      ring_polynomial; ring_powerseries]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ABBREV_TAC `Q = (FF:B->M->(1->num)->A) ((E:num->B->B) j f) x` THEN
  SUBGOAL_THEN `ring_powerseries (r:A ring) (Q:(1->num)->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_var (r:A ring) one IN ring_carrier(poly_ring r (:1))`
   ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `poly_var (r:A ring) one`;
                 `p:num`; `j:num`] RING_POW_MUL) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `poly_mul r (poly_pow r (poly_var r one) (p * j)) (Q:(1->num)->A) =
    poly_mul (r:A ring) Q (poly_pow r (poly_var r one) (p * j))`
   SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_MUL_SYM; RING_POLYNOMIAL_IMP_POWERSERIES;
     RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `Q:(1->num)->A`; `one`; `p * j`; `p:num`]
    COEFF_POLY_MUL_VARPOW) THEN
  ASM_REWRITE_TAC[coeff] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `j = 1` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT_REFL; SUB_REFL]
  THENL [EXPAND_TAC "Q" THEN REWRITE_TAC[ASSUME `j = 1`]; ALL_TAC] THEN
  SUBGOAL_THEN `p < p * j` (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`p:num`; `1`; `j:num`] LT_MULT_LCANCEL) THEN
  ASM_SMT_TAC[]);;
