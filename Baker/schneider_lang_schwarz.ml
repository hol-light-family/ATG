(* ========================================================================= *)
(* The Schwarz lemma for a holomorphic function with zeros of given          *)
(* multiplicity at finitely many points of a disc.                           *)
(*                                                                           *)
(* Purpose: the analytic estimate of the method of Schneider and Lang (M.    *)
(* Waldschmidt, Auxiliary functions in transcendental number theory, section *)
(* 3.1.3; S. Lang, Algebra, Appendix 1, The transcendence of e and pi). A    *)
(* function f holomorphic on an open set s whose derivatives of order less   *)
(* than n a vanish at the points a of a finite set p is                      *)
(*   f(z) = prod_a (z - a)^(n a) * g(z)        with g holomorphic on s.      *)
(* If s contains the closed disc of radius R about c, the points of p lie    *)
(* inside the disc and |f| <= B on the circle |z - c| = R, then by the       *)
(* maximum principle                                                         *)
(*   |g(z)| <= B / prod_a (R - |a - c|)^(n a)      for |z - c| <= R,         *)
(* hence |f(z)| <= B * prod_a (|z - a| / (R - |a - c|))^(n a) there, and at  *)
(* a point b of p the derivative of f of order n b, which is                 *)
(*   (n b)! * prod_(a /= b) (b - a)^(n a) * g(b),                            *)
(* is bounded accordingly. The form used for the theorem of Schneider and    *)
(* Lang: an entire function with zeros of order T at distinct points w 1,    *)
(* ..., w m of norm at most R / 2 and with |f| <= B on |z| = R has           *)
(*   |f^(T)(w k)| <= T! * B * (2 / R)^(m T) * prod_(i /= k) |w k - w i|^T.   *)
(*                                                                           *)
(* Main results: SCHWARZ_MULTIPLE_ZEROS (the last form),                     *)
(*   HIGHER_COMPLEX_DERIVATIVE_MUL_ZERO (the Leibniz rule at a zero of order *)
(*   n of one factor), MULTZERO_SCHWARZ_DERIVATIVE and                       *)
(*   MULTZERO_SCHWARZ_FACTOR (the general forms: any multiplicities, a disc  *)
(*   in an open set), MULTZERO_FACTOR, MULTZERO_FACTOR_CPRODUCT (division by *)
(*   powers of linear factors), MULTZERO_MUL_POW,                            *)
(*   MULTZERO_CPRODUCT_DERIVATIVE (the first derivative that need not        *)
(*   vanish), MULTZERO_CANCEL (zeros of a product at a point where one       *)
(*   factor is not zero), MULTZERO_POW, MULTZERO_COFACTOR_BOUND.             *)
(*                                                                           *)
(* Uses: Multivariate/cauchy.ml (HIGHER_COMPLEX_DERIVATIVE_MUL,              *)
(*   HIGHER_COMPLEX_DERIVATIVE_POWER_SERIES,                                 *)
(*   HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_OPEN, POLE_THEOREM_OPEN_0,          *)
(*   MAXIMUM_MODULUS_FRONTIER).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

needs "Multivariate/cauchy.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Leibniz rule at a point where one factor has a zero of order at least *)
(* n: the product has a zero of order at least n, and its derivative of      *)
(* order n is the other factor times the derivative of order n. Conversely   *)
(* a factor that is not zero at the point can be cancelled.                  *)
(* ------------------------------------------------------------------------- *)

let HIGHER_COMPLEX_DERIVATIVE_MUL_ZERO = prove
 (`!f g s n z.
     open s /\ f holomorphic_on s /\ g holomorphic_on s /\ z IN s /\
     (!t. t < n ==> higher_complex_derivative t g z = Cx(&0))
     ==> (!t. t < n
              ==> higher_complex_derivative t (\w. f w * g w) z = Cx(&0)) /\
         higher_complex_derivative n (\w. f w * g w) z =
         f z * higher_complex_derivative n g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t <= n
        ==> higher_complex_derivative t (\w. f w * g w) z =
            if t = n then f z * higher_complex_derivative n g z else Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HIGHER_COMPLEX_DERIVATIVE_MUL; VSUM_CLAUSES_LEFT; LE_0; binom;
      SUB_0; higher_complex_derivative; COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN
     `vsum (0 + 1..t)
           (\i. Cx(&(binom(t,i))) * higher_complex_derivative i f z *
                higher_complex_derivative (t - i) g z) = Cx(&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN
      ASM_SMT_TAC[COMPLEX_MUL_RZERO];
      ASM_SMT_TAC[COMPLEX_ADD_RID; COMPLEX_MUL_RZERO]];
    ASM_SIMP_TAC[LE_REFL; LT_IMP_LE; LT_IMP_NE]]);;

let MULTZERO_CANCEL = prove
 (`!f g h s a n.
        open s /\ g holomorphic_on s /\ h holomorphic_on s /\ a IN s /\
        ~(h a = Cx(&0)) /\ (!z. z IN s ==> f z = h z * g z) /\
        (!t. t < n ==> higher_complex_derivative t f a = Cx(&0))
        ==> !t. t < n ==> higher_complex_derivative t g a = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `t:num` THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:complex->complex`; `g:complex->complex`; `s:complex->bool`;
    `t:num`; `a:complex`] HIGHER_COMPLEX_DERIVATIVE_MUL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `higher_complex_derivative t (\w. h w * g w) a = Cx(&0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_OPEN];
    UNDISCH_TAC `~((h:complex->complex) a = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of (z - a)^n at a, and of (z - a)^n g(z) up to order n.   *)
(* ------------------------------------------------------------------------- *)

let MULTZERO_POW = prove
 (`!a n t. higher_complex_derivative t (\z. (z - a) pow n) a =
           if t = n then Cx(&(FACT n)) else Cx(&0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. (z - a) pow n`;
    `\i:num. if i = n then Cx(&1) else Cx(&0)`; `&1`; `t:num`]
   (INST [`a:complex`,`z:complex`; `0..n + t`,`k:num->bool`]
         HIGHER_COMPLEX_DERIVATIVE_POWER_SERIES)) THEN
  REWRITE_TAC[REAL_LT_01; IN_NUMSEG; LE_0; LE_ADDR] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `(w - a) pow n =
      vsum (0..n + t)
           (\i. (if i = n then Cx(&1) else Cx(&0)) * (w - a) pow i)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `!i. (if i = n then Cx(&1) else Cx(&0)) * (w - a) pow i =
            if i = n then (w - a) pow n else vec 0`
       (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
        REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0; LE_ADD]];
      MATCH_MP_TAC SERIES_FINITE THEN REWRITE_TAC[FINITE_NUMSEG]];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPEC `n:num` FACT_NZ); MP_TAC(SPEC `t:num` FACT_NZ)] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD]);;

let MULTZERO_MUL_POW = prove
 (`!f g s a n.
        open s /\ g holomorphic_on s /\ a IN s /\
        (!z. z IN s ==> f z = (z - a) pow n * g z)
        ==> (!t. t < n ==> higher_complex_derivative t f a = Cx(&0)) /\
            higher_complex_derivative n f a = Cx(&(FACT n)) * g a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. higher_complex_derivative t f a =
        higher_complex_derivative t (\z. g z * (z - a) pow n) a`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_OPEN; COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `\z:complex. (z - a) pow n`; `s:complex->bool`;
    `n:num`; `a:complex`] HIGHER_COMPLEX_DERIVATIVE_MUL_ZERO) THEN
  ASM_SIMP_TAC[MULTZERO_POW; LT_IMP_NE; HOLOMORPHIC_ON_POW;
               HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
               HOLOMORPHIC_ON_CONST] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[]) THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

(* ------------------------------------------------------------------------- *)
(* Division by (z - a)^n at a zero of order at least n: the quotient is      *)
(* holomorphic on the whole open set, and its value at a is the derivative   *)
(* of order n divided by n!.                                                 *)
(* ------------------------------------------------------------------------- *)

let MULTZERO_FACTOR = prove
 (`!f s a n.
        open s /\ f holomorphic_on s /\ a IN s /\
        (!t. t < n ==> higher_complex_derivative t f a = Cx(&0))
        ==> ?g. g holomorphic_on s /\
                (!z. z IN s ==> f z = (z - a) pow n * g z) /\
                higher_complex_derivative n f a = Cx(&(FACT n)) * g a`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `open(s:complex->bool)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(f:complex->complex) holomorphic_on s` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(a:complex) IN s` THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[complex_pow; COMPLEX_MUL_LID; higher_complex_derivative];
    DISCH_THEN(LABEL_TAC "Z")] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(g:complex->complex) a = Cx(&0)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `higher_complex_derivative n f a = Cx(&(FACT n)) * g a` THEN
    USE_THEN "Z" (fun th ->
      REWRITE_TAC[MATCH_MP th (ARITH_RULE `n < SUC n`)]) THEN
    MP_TAC(SPEC `n:num` FACT_NZ) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC
   `h = \z. if z = a then complex_derivative g a else g z / (z - a)` THEN
  SUBGOAL_THEN `!z. z IN s ==> g z = (z - a) * (h:complex->complex) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO] THEN
    UNDISCH_TAC `~(z:complex = a)` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN s ==> (f:complex->complex) z = (z - a) pow SUC n * h z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EXISTS_TAC `h:complex->complex` THEN ASM_SMT_TAC[MULTZERO_MUL_POW;
    POLE_THEOREM_OPEN_0]);;

(* ------------------------------------------------------------------------- *)
(* Zeros of order at least n a at the points a of a finite set p: division   *)
(* by the product of the (z - a)^(n a), and the derivative of order n b at a *)
(* point b of p in terms of the quotient.                                    *)
(* ------------------------------------------------------------------------- *)

let MULTZERO_FACTOR_CPRODUCT = prove
 (`!f s p n.
        open s /\ f holomorphic_on s /\ FINITE p /\ p SUBSET s /\
        (!a t. a IN p /\ t < n a
               ==> higher_complex_derivative t f a = Cx(&0))
        ==> ?g. g holomorphic_on s /\
                !z. z IN s
                    ==> f z = cproduct p (\a. (z - a) pow n a) * g z`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `open(s:complex->bool)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `FINITE(p:complex->bool)` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`p:complex->bool`,`p:complex->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:complex`; `p:complex->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `f:complex->complex` THEN
  REWRITE_TAC[INSERT_SUBSET; IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "Z"))) THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `s:complex->bool`; `b:complex`;
    `(n:complex->num) b`] MULTZERO_FACTOR) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `f1:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `a:complex` THEN ASM_CASES_TAC `(a:complex) IN p` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MULTZERO_CANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`f:complex->complex`; `\z:complex. (z - b) pow (n b)`;
      `s:complex->bool`] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST; COMPLEX_POW_EQ_0; COMPLEX_SUB_0] THEN
    ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `g:complex->complex` THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_ASSOC]);;

let MULTZERO_CPRODUCT_DERIVATIVE = prove
 (`!f g s p n b.
        open s /\ g holomorphic_on s /\ FINITE p /\ b IN p /\ b IN s /\
        (!z. z IN s ==> f z = cproduct p (\a. (z - a) pow n a) * g z)
        ==> higher_complex_derivative (n b) f b =
            Cx(&(FACT(n b))) *
            cproduct (p DELETE b) (\a. (b - a) pow n a) * g b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`;
    `\z. cproduct (p DELETE b) (\a. (z - a) pow n a) *
         (g:complex->complex) z`;
    `s:complex->bool`; `b:complex`; `(n:complex->num) b`]
   MULTZERO_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CPRODUCT; FINITE_DELETE; HOLOMORPHIC_ON_POW;
        HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
      ASM_SMT_TAC[COMPLEX_MUL_ASSOC; CPRODUCT_CLAUSES; FINITE_DELETE;
        INSERT_DELETE]];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])]);;

(* ------------------------------------------------------------------------- *)
(* The Schwarz lemma. On the circle |w - c| = R every factor w - a has norm  *)
(* at least R - |a - c|, so the quotient g is bounded there by B divided by  *)
(* the product of the (R - |a - c|)^(n a), and by the maximum principle in   *)
(* the whole closed disc.                                                    *)
(* ------------------------------------------------------------------------- *)

let MULTZERO_COFACTOR_BOUND = prove
 (`!f g p n c R B z.
        g holomorphic_on ball(c,R) /\ g continuous_on cball(c,R) /\
        FINITE p /\ (!a. a IN p ==> norm(a - c) < R) /\
        (!w. norm(w - c) = R
             ==> f w = cproduct p (\a. (w - a) pow n a) * g w /\
                 norm(f w) <= B) /\
        norm(z - c) <= R
        ==> norm(g z) <= B / product p (\a. (R - norm(a - c)) pow n a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `cball(c:complex,R)`;
    `B / product p (\a:complex. (R - norm(a - c)) pow n a)`]
   MAXIMUM_MODULUS_FRONTIER) THEN
  ASM_REWRITE_TAC[BOUNDED_CBALL; INTERIOR_CBALL; CLOSURE_CBALL;
                  FRONTIER_CBALL; IN_SPHERE; IN_CBALL] THEN
  ONCE_REWRITE_TAC[DIST_SYM] THEN REWRITE_TAC[dist] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < product p (\a:complex. (R - norm(a - c)) pow n a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRODUCT_POS_LT; REAL_POW_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `norm((f:complex->complex) w)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_CPRODUCT; COMPLEX_NORM_POW] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_SUB_LE; REAL_LT_IMP_LE];
    DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_SUB_LE; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `norm(w - c:complex) = R` THEN CONV_TAC NORM_ARITH]);;

let MULTZERO_SCHWARZ_FACTOR = prove
 (`!f s p n c R B.
        open s /\ f holomorphic_on s /\ cball(c,R) SUBSET s /\
        FINITE p /\ (!a. a IN p ==> norm(a - c) < R) /\
        (!a t. a IN p /\ t < n a
               ==> higher_complex_derivative t f a = Cx(&0)) /\
        (!w. norm(w - c) = R ==> norm(f w) <= B)
        ==> ?g. g holomorphic_on s /\
                (!z. z IN s
                     ==> f z = cproduct p (\a. (z - a) pow n a) * g z) /\
                (!z. norm(z - c) <= R
                     ==> norm(g z) <=
                         B / product p (\a. (R - norm(a - c)) pow n a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:complex. norm(z - c) <= R ==> z IN s` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CBALL; DIST_SYM; dist];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL MULTZERO_FACTOR_CPRODUCT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MULTZERO_COFACTOR_BOUND THEN
  ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; BALL_SUBSET_CBALL;
    HOLOMORPHIC_ON_IMP_CONTINUOUS_ON]);;

let MULTZERO_SCHWARZ_DERIVATIVE = prove
 (`!f s p n c R B b.
        open s /\ f holomorphic_on s /\ cball(c,R) SUBSET s /\
        FINITE p /\ (!a. a IN p ==> norm(a - c) < R) /\
        (!a t. a IN p /\ t < n a
               ==> higher_complex_derivative t f a = Cx(&0)) /\
        (!w. norm(w - c) = R ==> norm(f w) <= B) /\
        b IN p
        ==> norm(higher_complex_derivative (n b) f b) <=
            &(FACT(n b)) * B *
            product (p DELETE b) (\a. norm(b - a) pow n a) /
            product p (\a. (R - norm(a - c)) pow n a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MULTZERO_SCHWARZ_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `norm(b - c:complex) <= R /\ b IN s` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CBALL; DIST_SYM; dist];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL MULTZERO_CPRODUCT_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_CPRODUCT; COMPLEX_NORM_POW;
               FINITE_DELETE; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; PRODUCT_POS_LE; FINITE_DELETE; REAL_POW_LE;
    NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The form for the theorem of Schneider and Lang: an entire function with   *)
(* zeros of order at least T at distinct points w 1, ..., w m of norm at     *)
(* most R / 2, bounded by B on the circle of radius R about 0; each of the   *)
(* m factors 1 / (R - |w i|)^T is then at most (2 / R)^T.                    *)
(* ------------------------------------------------------------------------- *)

let SCHWARZ_MULTIPLE_ZEROS = prove
 (`!H m (w:num->complex) T R B k.
     H holomorphic_on (:complex) /\ &0 < R /\
     (!i. i IN 1..m ==> norm(w i) <= R / &2) /\
     (!i j. i IN 1..m /\ j IN 1..m /\ w i = w j ==> i = j) /\
     (!i t. i IN 1..m /\ t < T
            ==> higher_complex_derivative t H (w i) = Cx(&0)) /\
     (!z. norm z = R ==> norm(H z) <= B) /\
     k IN 1..m
     ==> norm(higher_complex_derivative T H (w k)) <=
         &(FACT T) * B * (&2 / R) pow (m * T) *
         product ((1..m) DELETE k) (\i. norm(w k - w i)) pow T`,
  MAP_EVERY X_GEN_TAC
   [`H:complex->complex`; `m:num`; `w:num->complex`; `N:num`; `R:real`;
    `B:real`; `k:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`H:complex->complex`; `(:complex)`; `IMAGE (w:num->complex) (1..m)`;
    `\a:complex. (N:num)`; `Cx(&0)`; `R:real`; `B:real`;
    `(w:num->complex) k`] MULTZERO_SCHWARZ_DERIVATIVE) THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; COMPLEX_SUB_RZERO] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; FINITE_NUMSEG; IN_IMAGE];
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z:real`)] THEN
  SUBGOAL_THEN
   `IMAGE (w:num->complex) (1..m) DELETE w k = IMAGE w ((1..m) DELETE k)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product (IMAGE (w:num->complex) ((1..m) DELETE k))
            (\a. norm(w k - a) pow N) =
    product ((1..m) DELETE k) (\i. norm(w k - w i)) pow N`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[PRODUCT_IMAGE; o_DEF; PRODUCT_POW; FINITE_DELETE;
     FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(R / &2) pow (m * N) <=
    product (IMAGE (w:num->complex) (1..m)) (\x. (R - norm x) pow N)`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) PRODUCT_IMAGE o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN
     `(R / &2) pow (m * N) = product (1..m) (\i. (R / &2) pow N)`
    SUBST1_TAC THENL
     [REWRITE_TAC[PRODUCT_CONST_NUMSEG; ADD_SUB; REAL_POW_POW] THEN
      AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM;
      ALL_TAC] THEN
    ASM_SMT_TAC[PRODUCT_LE_NUMSEG; IN_NUMSEG; REAL_POW_LE; REAL_POW_LE2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS; COMPLEX_NORM_CX;
                  REAL_ARITH `&0 < R ==> abs R = R`];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[real_div; REAL_MUL_SYM;
    REAL_LE_LMUL; REAL_POW_LE; PRODUCT_POS_LE; FINITE_DELETE; FINITE_NUMSEG;
    NORM_POS_LE; REAL_INV_POW; REAL_INV_DIV; REAL_LE_INV2; REAL_POW_LT]);;
