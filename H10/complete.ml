(* ========================================================================= *)
(* Hilbert's tenth problem over Q: completeness of the condition and of the  *)
(* test relation.                                                            *)
(*                                                                           *)
(* For points P1 = h10_pt n1 and P2 = h10_pt n2 and a rational xi, the       *)
(* condition h10_cond (P1,P2) xi of H10/defs.ml (M. Bhargava and             *)
(* A. Burungale, "A Diophantine definition of Z in Q", arXiv 2611.16130,     *)
(* Definition 5.3, at precision one) forces the primes at which the sextic   *)
(* G(xi) = (xi^2 - 1)(xi^2 - 9)(xi^2 - 25) has odd positive valuation to     *)
(* divide n1^2 - n2. This file proves the converse for the parameters xi     *)
(* that the test relation uses (Lemma 5.6 of the paper, in the stronger form *)
(* of Proposition 3.1 of "Hilbert's tenth problem over number fields" by the *)
(* same authors, arXiv 2612.08971: a divisibility takes the place of the     *)
(* equation n1^2 = n2).                                                      *)
(*                                                                           *)
(* - H10_COND_COMPLETE: let D be a positive multiple of 14 such that for     *)
(*   every root th of G the number xi - th is q / D for a prime q > D with   *)
(*   q = 1 (mod 8), q = 3 (mod 7) and q dividing n1^2 - n2. Then the         *)
(*   condition holds at xi. Here R = 14 G(xi) = 14 q1 ... q6 / D^6 exceeds   *)
(*   2, has valuation 1 at the six primes and 1 - 6 v(D) at 2 and 7          *)
(*   (H10_R_VALUATION). For each q take a prime ideal P of L = Q(sqrt 2, i)  *)
(*   above q and a triple that passes at P (H10_PASSES_EXISTS). At every     *)
(*   prime of L above q the factors H_R(X) = R / (R + X^2) are integral,     *)
(*   because R has odd valuation there, and R + X^2 is not zero              *)
(*   (H10_W_PINT); for the triple that passes at P the nine factors are      *)
(*   congruent to 1 modulo P (H10_W_CONG_1). So the product of the 1 - W     *)
(*   over the six triples is integral above q and lies in P, its norm is     *)
(*   divisible by q, and w0 is a unit at q (H10_W0_UNIT). Hence              *)
(*   c = 2 R / (R + w0^2)^2 has valuation 1 at the six primes                *)
(*   (H10_C_VALUATION) and at least v(2) - v(R) > 0 at 2 and 7; moreover     *)
(*   0 < c < 1 and c = 7 q1 ... q6 r^2 for a rational r (H10_C_SQDENOM).     *)
(*   These are the hypotheses of the criterion for square denominators       *)
(*   (H10_SQDENOM_SUFFICIENT), which supplies s, t and z; it is the one step *)
(*   that rests on CONGRUENT_TWIST_POINTS of H10/twist7points.ml.            *)
(*                                                                           *)
(* - H10_TEST_COMPLETE: for every list bs of rationals there is N > 0 such   *)
(*   that the test relation h10_test (P1,P2) bs holds whenever N divides     *)
(*   n1^2 - n2. Take a multiple D0 of 14 that clears the denominators of bs, *)
(*   a bound M for the elements of bs, m = D0 M + 7 D0 + 1, and, by the      *)
(*   Green-Tao theorem in a residue class (GREEN_TAO_CLASS_17_MOD_56 of      *)
(*   Sieve/gt_residue_class.ml, which this file needs for it), primes        *)
(*   b0 + j d (j < k) that are 1 modulo 8 and 3 modulo 7, where              *)
(*   k = m + D0 M + 5 D0 + 1. For s = (b0 + m d) / (D0 d), a shift b that is *)
(*   0 or in bs, and a root th of G, D0 d (s + b - th) = b0 + r d with       *)
(*   r = m + D0 (b - th), an integer between 2 D0 and k                      *)
(*   (H10_COND_PROGRESSION). So the condition holds at s and at every s + b  *)
(*   as soon as all the primes b0 + j d divide n1^2 - n2, and N can be any   *)
(*   common multiple of them.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 37 theorems of this file are kept.  *)

needs "Elliptic/h10nonstd.ml";;
needs "Elliptic/nfpmult.ml";;
needs "H10/defs.ml";;
needs "H10/lprimes.ml";;
needs "H10/sqdenom.ml";;
needs "H10/localcomp.ml";;
needs "Sieve/gt_residue_class.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The equation c (R + w^2)^2 = 2 R at a prime where R has odd valuation.    *)
(* R + w^2 is not zero, because v(w^2) is even; its valuation is v(R) when w *)
(* is zero or v(R) < 2 v(w), and 2 v(w) when 2 v(w) < v(R). So v(c) is       *)
(* v(2) - v(R) in the first case and v(2) + v(R) - 4 v(w) in the second.     *)
(* ------------------------------------------------------------------------- *)

let HCM_VAL_SUM_SQUARE = prove
 (`!p R w.
        prime p /\ rational R /\ rational w /\ ~(R = &0) /\
        ~((&2:int) divides
          dedekind_valuation
            (ring_of_integers rational_field,rational_field) I
            (rat_prime p) R)
        ==> ~(R + w pow 2 = &0) /\
            (w = &0 \/
             dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) R <
             &2 * dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I
                    (rat_prime p) w
             ==> dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) (R + w pow 2) =
                 dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) R) /\
            (~(w = &0) /\
             &2 * dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I
                    (rat_prime p) w <
             dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) R
             ==> dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) (R + w pow 2) =
                 &2 * dedekind_valuation
                        (ring_of_integers rational_field,rational_field) I
                        (rat_prime p) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `w = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `R:real`; `w pow 2`] SQDN_VAL_ADD) THEN
  MP_TAC(SPECL [`p:num`; `w pow 2`; `R:real`] SQDN_VAL_ADD) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`w:real`; `2`] o el 2 o CONJUNCTS o
    MATCH_MP SJL_VAL) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `w pow 2 + R = R + w pow 2`] THEN
  ABBREV_TAC
   `a = dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) R` THEN
  ABBREV_TAC
   `b = dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) w` THEN
  SUBGOAL_THEN `(a:int) < &2 * b \/ &2 * b < a` MP_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `~(a:int = &2 * b) ==> a < &2 * b \/ &2 * b < a`) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((&2:int) divides a)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  INT_ARITH_TAC);;

let H10_C_VALUATION = prove
 (`!p R w c.
        prime p /\ rational R /\ rational w /\ ~(R = &0) /\
        ~((&2:int) divides
          dedekind_valuation
            (ring_of_integers rational_field,rational_field) I
            (rat_prime p) R) /\
        c * (R + w pow 2) pow 2 = &2 * R
        ==> rational c /\ ~(c = &0) /\ ~(R + w pow 2 = &0) /\
            (w = &0 \/
             dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) R <
             &2 * dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I
                    (rat_prime p) w
             ==> dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) c =
                 dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) (&2) -
                 dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) R) /\
            (~(w = &0) /\
             &2 * dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I
                    (rat_prime p) w <
             dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) R
             ==> dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) c =
                 dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) (&2) +
                 dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) R -
                 &4 * dedekind_valuation
                        (ring_of_integers rational_field,rational_field) I
                        (rat_prime p) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HCM_VAL_SUM_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = R + w pow 2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN `rational c /\ ~(c = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `c = (&2 * R) / s pow 2` SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`c * s pow 2 = &2 * R`; `~(s = &0)`] THEN
        CONV_TAC REAL_FIELD;
        ASM_SIMP_TAC[RATIONAL_CLOSED]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[SJL_VAL; RATIONAL_CLOSED; REAL_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The product of a list of primes, ITLIST (\p a. p * a) l 1: it is not      *)
(* zero, a prime divides it exactly when it is in the list, it is squarefree *)
(* when the primes are distinct, and it is 1 modulo n when every member is.  *)
(* ------------------------------------------------------------------------- *)

let HCM_PROD_NZ = prove
 (`!l:num list.
        (!p. MEM p l ==> prime p) ==> ~(ITLIST (\p a. p * a) l 1 = 0)`,
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[ITLIST; MEM; MULT_EQ_0; PRIME_0]);;

let HCM_PROD_DIVIDES = prove
 (`!(l:num list) q.
        prime q /\ (!p. MEM p l ==> prime p)
        ==> (q divides ITLIST (\p a. p * a) l 1 <=> MEM q l)`,
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[ITLIST; MEM; DIVIDES_ONE; PRIME_1;
    PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME]);;

let HCM_PROD_SQUAREFREE = prove
 (`!l:num list.
        (!p. MEM p l ==> prime p) /\ PAIRWISE (\a b. ~(a = b)) l
        ==> squarefree(ITLIST (\p a. p * a) l 1)`,
  LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[ITLIST; MEM; PAIRWISE; SQUAREFREE_1; ALL_MEM; SQUAREFREE_MUL;
    PRIME_COPRIME_EQ; HCM_PROD_DIVIDES; PRIME_IMP_SQUAREFREE]);;

let HCM_PROD_CONG = prove
 (`!n (l:num list).
        (!p. MEM p l ==> (p == 1) (mod n))
        ==> (ITLIST (\p a. p * a) l 1 == 1) (mod n)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; MEM] THENL
   [CONV_TAC NUMBER_RULE;
    DISCH_TAC THEN MATCH_MP_TAC(NUMBER_RULE
     `!(n:num) a b. (a == 1) (mod n) /\ (b == 1) (mod n)
                    ==> (a * b == 1) (mod n)`) THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The valuations of R when R D^6 = 14 Q: v_p(R) is the index of p in 14     *)
(* plus its index in Q minus 6 times its index in D. For Q the product of    *)
(* distinct primes that are 1 modulo 8, 3 modulo 7 and prime to D, and D a   *)
(* multiple of 14, this is 1 at the primes of Q and 1 - 6 v(D) at            *)
(* 2 and at 7.                                                               *)
(* ------------------------------------------------------------------------- *)

let HCM_VAL_R = prove
 (`!R D Q p.
        prime p /\ ~(D = 0) /\ ~(Q = 0) /\ R * &D pow 6 = &14 * &Q
        ==> rational R /\ &0 < R /\
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) R =
            (&(index p 14) + &(index p Q)) - &6 * &(index p D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `R = &(14 * Q) / &(D EXP 6)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`R * &D pow 6 = &14 * &Q`; `~(D = 0)`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RATIONAL_CLOSED];
    MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; MULT_EQ_0; EXP_EQ_0; ARITH_EQ];
    MP_TAC(SPECL [`p:num`; `&(14 * Q) / &(D EXP 6)`; `14 * Q`; `D EXP 6`]
      HCT_VAL_RAT) THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; MULT_EQ_0; EXP_EQ_0; ARITH_EQ;
      INDEX_MUL; INDEX_EXP; INT_OF_NUM_ADD; INT_OF_NUM_MUL]]);;

let HCM_INDEX_14 = prove
 (`index 2 14 = 1 /\ index 7 14 = 1`,
  REWRITE_TAC[ARITH_RULE `n = 1 <=> 1 <= n /\ ~(2 <= n)`; LE_INDEX;
              DIVIDES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HCM_PRIME_7 = prove
 (`prime 7`,
  CONV_TAC PRIME_CONV);;

let H10_R_VALUATION = prove
 (`!R D (l:num list).
        0 < D /\ 14 divides D /\
        PAIRWISE (\a b. ~(a = b)) l /\
        (!p. MEM p l
             ==> prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
                 ~(p divides D)) /\
        R * &D pow 6 = &14 * &(ITLIST (\p a. p * a) l 1)
        ==> rational R /\ &0 < R /\
            (!p. MEM p l
                 ==> dedekind_valuation
                       (ring_of_integers rational_field,rational_field) I
                       (rat_prime p) R = &1) /\
            1 <= index 2 D /\
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime 2) R = &1 - &6 * &(index 2 D) /\
            1 <= index 7 D /\
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime 7) R = &1 - &6 * &(index 7 D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = ITLIST (\p a. p * a) (l:num list) 1` THEN
  SUBGOAL_THEN
   `~(Q = 0) /\ squarefree Q /\
    (!q. prime q ==> (q divides Q <=> MEM q (l:num list)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[HCM_PROD_NZ; HCM_PROD_SQUAREFREE; HCM_PROD_DIVIDES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(D = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 divides D /\ 7 divides D` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN TRANS_TAC DIVIDES_TRANS `14` THEN
    ASM_SMT_TAC[DIVIDES_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `index 2 Q = 0 /\ index 7 Q = 0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INDEX_ZERO; PRIME_2; HCM_PRIME_7];
    ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `D:num`; `Q:num`; `2`] HCM_VAL_R) THEN
  DISCH_TAC THEN ASM_SIMP_TAC[HCM_VAL_R; PRIME_2; HCM_PRIME_7; HCM_INDEX_14;
    INT_ADD_RID; LE_INDEX; EXP_1; ARITH_EQ] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `!p. MEM p l
        ==> prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
            ~(p divides D)` THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_SIMP_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `index q 14 = 0 /\ index q Q = 1 /\ index q D = 0`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INDEX_ZERO THEN SUBST1_TAC(ARITH_RULE `14 = 2 * 7`) THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; PRIME_2;
                   HCM_PRIME_7] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[ARITH_RULE `n = 1 <=> 1 <= n /\ n <= 1`] THEN
      ASM_SMT_TAC[LE_INDEX; SQUAREFREE_PRIME_INDEX; PRIME_1];
      MATCH_MP_TAC INDEX_ZERO THEN ASM_SIMP_TAC[]];
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The number c with c (R + w^2)^2 = 2 R meets the hypotheses of the         *)
(* criterion for square denominators, when R is as above, R > 2, and w is a  *)
(* unit at the primes of Q. From R > 2: 0 < c < 1. From R D^6 = 14 Q:        *)
(* c = 7 Q r^2 with r = 2 / (D^3 (R + w^2)), and 7 Q is squarefree and 7     *)
(* modulo 8. At a prime p where R has odd valuation v(c) >= v(2) - v(R),     *)
(* which is at least 6 at 2 and at least 5 at 7. At the primes of Q the      *)
(* valuation of c is 1, and at a prime that does not divide 7 Q it is        *)
(* 2 v(r), an even number.                                                   *)
(* ------------------------------------------------------------------------- *)

let HCM_VAL_TWO = prove
 (`dedekind_valuation
     (ring_of_integers rational_field,rational_field) I
     (rat_prime 2) (&2) = &1 /\
   (!p. prime p /\ ~(p = 2)
        ==> dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (&2) = &0)`,
  ASM_SMT_TAC[SJL_VAL; PRIME_2; INDEX_REFL; INDEX_ZERO;
    DIVIDES_PRIME_PRIME]);;

let HCM_ODD = prove
 (`!n:int. ~(&2 divides &1 - &6 * n)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC SJL_TWO_ODD THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1:int = (&1 - &6 * n) + &2 * (&3 * n)` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[INT_DIVIDES_ADD; INT_DIVIDES_RMUL; INT_DIVIDES_REFL]);;

let HCM_VAL_FORM = prove
 (`!p j r.
        prime p /\ ~(j = 0) /\ rational r /\ ~(r = &0)
        ==> dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (&j * r pow 2) =
            &(index p j) +
            &2 * dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) r`,
  ASM_SMT_TAC[SJL_VAL; RATIONAL_CLOSED; REAL_POW_EQ_0]);;

let HCM_C_BOUNDS = prove
 (`!(R:real) w c. &2 < R /\ c * (R + w pow 2) pow 2 = &2 * R
                  ==> &0 < c /\ c < &1`,
  REPEAT GEN_TAC THEN ABBREV_TAC `s = R + w pow 2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 * R < s pow 2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `R * R` THEN
   ASM_SMT_TAC[REAL_LT_RMUL; REAL_POW_2; REAL_LE_MUL2; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s pow 2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`&0`; `c:real`; `s pow 2`] REAL_LT_RMUL_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`c:real`; `&1`; `s pow 2`] REAL_LT_RMUL_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID]]);;

let HCM_C_FORM = prove
 (`!R D Q s c.
        ~(D = 0) /\ ~(s = &0) /\
        R * &D pow 6 = &14 * &Q /\ c * s pow 2 = &2 * R
        ==> c = &(7 * Q) * (&2 / (&D pow 3 * s)) pow 2`,
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_EQ] THEN
  CONV_TAC REAL_FIELD);;

let HCM_C_VAL_LOWER = prove
 (`!p R w c.
        prime p /\ rational R /\ rational w /\ ~(R = &0) /\
        ~((&2:int) divides
          dedekind_valuation
            (ring_of_integers rational_field,rational_field) I
            (rat_prime p) R) /\
        c * (R + w pow 2) pow 2 = &2 * R
        ==> dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (&2) -
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) R <=
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP H10_C_VALUATION) THEN
  FIRST_X_ASSUM(MP_TAC o el 4 o CONJUNCTS) THEN
  ABBREV_TAC
   `a = dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) R` THEN
  ABBREV_TAC
   `b = dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) w` THEN
  ASM_CASES_TAC `w = &0` THEN ASM_REWRITE_TAC[] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(a:int) < &2 * b \/ &2 * b < a` MP_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `~(a:int = &2 * b) ==> a < &2 * b \/ &2 * b < a`) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((&2:int) divides a)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  INT_ARITH_TAC);;

let H10_C_SQDENOM = prove
 (`!R D (l:num list) w c.
        0 < D /\ 14 divides D /\
        PAIRWISE (\a b. ~(a = b)) l /\
        (!p. MEM p l
             ==> prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
                 ~(p divides D) /\ ~(w = &0) /\
                 dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) w = &0) /\
        R * &D pow 6 = &14 * &(ITLIST (\p a. p * a) l 1) /\
        &2 < R /\ rational w /\
        c * (R + w pow 2) pow 2 = &2 * R
        ==> rational c /\ &0 < c /\ c < &1 /\
            squarefree(7 * ITLIST (\p a. p * a) l 1) /\
            (7 * ITLIST (\p a. p * a) l 1 == 7) (mod 8) /\
            rational(&2 / (&D pow 3 * (R + w pow 2))) /\
            c = &(7 * ITLIST (\p a. p * a) l 1) *
                (&2 / (&D pow 3 * (R + w pow 2))) pow 2 /\
            &3 <= dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I
                    (rat_prime 2) c /\
            (!p. prime p
                 ==> ~(dedekind_valuation
                         (ring_of_integers rational_field,rational_field) I
                         (rat_prime p) c < &0 /\
                       ~((&2:int) divides
                         dedekind_valuation
                           (ring_of_integers rational_field,rational_field)
                           I (rat_prime p) c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM 2 (l:num list) /\ ~MEM 7 l` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL H10_R_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `Q = ITLIST (\p a. p * a) (l:num list) 1` THEN
  SUBGOAL_THEN
   `~(Q = 0) /\ squarefree Q /\
    (!q. prime q ==> (q divides Q <=> MEM q (l:num list))) /\
    (Q == 1) (mod 8)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HCM_PROD_NZ; HCM_PROD_SQUAREFREE; HCM_PROD_DIVIDES;
     HCM_PROD_CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(D = 0) /\ ~(R = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&3 <= dedekind_valuation
            (ring_of_integers rational_field,rational_field) I
            (rat_prime 2) c /\
    &0 <= dedekind_valuation
            (ring_of_integers rational_field,rational_field) I
            (rat_prime 7) c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HCM_C_VAL_LOWER; PRIME_2; HCM_PRIME_7; HCM_ODD; HCM_VAL_TWO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `R:real`; `w:real`; `c:real`] H10_C_VALUATION) THEN
  ASM_REWRITE_TAC[PRIME_2; HCM_ODD] THEN
  DISCH_THEN(MP_TAC o end_itlist CONJ o
             (fun cs -> [el 0 cs; el 1 cs; el 2 cs]) o CONJUNCTS) THEN
  ABBREV_TAC `s = R + w pow 2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
  ABBREV_TAC `r = &2 / (&D pow 3 * s)` THEN
  SUBGOAL_THEN `rational r /\ ~(r = &0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_DIV_EQ_0; REAL_ENTIRE; REAL_POW_EQ_0;
                 REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(7 * Q) * r pow 2 = c` ASSUME_TAC THENL
   [ASM_SMT_TAC[HCM_C_FORM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HCM_C_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SQUAREFREE_MUL; PRIME_COPRIME_EQ; HCM_PRIME_7;
      PRIME_IMP_SQUAREFREE];
    MATCH_MP_TAC(NUMBER_RULE
     `!(n:num) a q. (q == 1) (mod n) ==> (a * q == a) (mod n)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `q divides 7 * Q` THENL
   [UNDISCH_TAC `q divides 7 * Q` THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; HCM_PRIME_7] THEN
    STRIP_TAC THEN MATCH_MP_TAC(TAUT `~a ==> ~(a /\ b)`) THENL
     [ASM_REWRITE_TAC[INT_NOT_LT]; ALL_TAC] THEN
    REWRITE_TAC[INT_NOT_LT] THEN
    EVERY_ASSUM(fun th ->
      try MP_TAC(MATCH_MP th (ASSUME `MEM (q:num) l`))
      with Failure _ -> ALL_TAC) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `R:real`; `w:real`; `c:real`]
      H10_C_VALUATION) THEN
    ASM_SIMP_TAC[SJL_TWO_ODD; HCM_VAL_TWO; INT_MUL_RZERO; INT_OF_NUM_LT;
                 ARITH] THEN
    DISCH_THEN(K ALL_TAC) THEN CONV_TAC INT_REDUCE_CONV;
    MP_TAC(SPECL [`q:num`; `7 * Q`; `r:real`] HCM_VAL_FORM) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INDEX_ZERO; INT_ADD_LID;
      INTEGER_RULE `(&2:int) divides &2 * x`]]);;

(* ------------------------------------------------------------------------- *)
(* The gadget over L = Q(sqrt 2, i) at a prime ideal P above an odd rational *)
(* prime p. A nonzero rational R has the same valuation at P as at p. If     *)
(* that valuation is odd then, for every list of elements X of L, no R + X^2 *)
(* is zero and the product W of the factors R / (R + X^2) is P-integral; if  *)
(* it is 1 and every X is zero or in P, then W is congruent to 1 modulo P.   *)
(* ------------------------------------------------------------------------- *)

let HCM_L_EMB = prove
 (`!p P R.
        prime p /\ ~(p = 2) /\
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P /\
        rational R /\ ~(R = &0)
        ==> number_field sqrt2i_field /\
            prime_ideal (ring_of_integers sqrt2i_field) P /\
            ~(P = {ring_0 sqrt2i_field}) /\
            ((R,&0),(&0,&0)) IN ring_carrier sqrt2i_field /\
            ~(((R,&0),(&0,&0)) = ring_0 sqrt2i_field) /\
            dedekind_valuation
              (ring_of_integers sqrt2i_field,sqrt2i_field) I P
              ((R,&0),(&0,&0)) =
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) R`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[SQRT2I_VALUATION_RATIONAL;
    SQRT2I_FIELD_NUMBER_FIELD; SQRT2I_FIELD_CLAUSES; RATIONAL_NUM;
      NF_PRIME_OVER]);;

let H10_W_PINT = prove
 (`!p P R vals.
        prime p /\ ~(p = 2) /\
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P /\
        rational R /\ ~(R = &0) /\
        ~((&2:int) divides
          dedekind_valuation
            (ring_of_integers rational_field,rational_field) I
            (rat_prime p) R) /\
        (!X. MEM X vals ==> X IN ring_carrier sqrt2i_field)
        ==> (!X. MEM X vals
                 ==> ~(ring_add sqrt2i_field ((R,&0),(&0,&0))
                         (ring_pow sqrt2i_field X 2) =
                       ring_0 sqrt2i_field)) /\
            nf_pint sqrt2i_field P (h10_w R vals)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HCM_L_EMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[NF_PMULT_DIV_ADD_SQUARE]; ALL_TAC] THEN
  ASM_SIMP_TAC[h10_w; NF_PINT_ITLIST_MUL; h10_hr; NF_PMULT_DIV_ADD_SQUARE]);;

let HCM_RING_SUB_NEG = prove
 (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r x y = ring_neg r (ring_sub r y x)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let H10_W_CONG_1 = prove
 (`!p P R vals.
        prime p /\ ~(p = 2) /\
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P /\
        rational R /\ ~(R = &0) /\
        dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) R = &1 /\
        ALL (nf_pmult sqrt2i_field P 1) vals
        ==> nf_pmult sqrt2i_field P 1
              (ring_sub sqrt2i_field (ring_1 sqrt2i_field)
                                     (h10_w R vals))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `h10_w R vals IN ring_carrier sqrt2i_field /\
    nf_pmult sqrt2i_field P 1
      (ring_sub sqrt2i_field (h10_w R vals) (ring_1 sqrt2i_field))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[h10_w] THEN MATCH_MP_TAC NF_PMULT_ITLIST_MUL_ONE THEN
    ASM_SIMP_TAC[HCM_L_EMB] THEN
    X_GEN_TAC `X:(real#real)#(real#real)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(X:(real#real)#(real#real)) IN ring_carrier sqrt2i_field`
    ASSUME_TAC THENL [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
    ASM_SIMP_TAC[h10_hr; RING_DIV; RING_ADD; RING_POW; HCM_L_EMB] THEN
    MP_TAC(ISPECL
     [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`;
      `((R,&0),(&0,&0)):(real#real)#(real#real)`;
      `X:(real#real)#(real#real)`; `1`; `1`]
     NF_PMULT_DIV_ADD_SQUARE_ONE) THEN
    ASM_SIMP_TAC[HCM_L_EMB] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[HCM_RING_SUB_NEG; RING_1; NF_PMULT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The number w0 = 1 - N(prod (1 - W_u)) is a unit at p when R has valuation *)
(* 1 at p, the test values of all the triples u are in L, and one triple     *)
(* passes at one prime P of L above p. Every factor 1 - W_u is integral at   *)
(* every prime above p, and the factor of the passing triple is in P; so the *)
(* norm of the product is zero or divisible by p.                            *)
(* ------------------------------------------------------------------------- *)

let H10_W0_UNIT = prove
 (`!p P R P1 P2 us.
        prime p /\ ~(p = 2) /\
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P /\
        rational R /\ ~(R = &0) /\
        dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) R = &1 /\
        (!u X. MEM u us /\ MEM X (h10_tvals (P1,P2) u)
               ==> X IN ring_carrier sqrt2i_field) /\
        (?u. MEM u us /\
             ALL (nf_pmult sqrt2i_field P 1) (h10_tvals (P1,P2) u))
        ==> nf_pmult rational_field (rat_prime p) 1
              (&1 - h10_w0 R (P1,P2) us) /\
            rational(h10_w0 R (P1,P2) us) /\
            ~(h10_w0 R (P1,P2) us = &0) /\
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (h10_w0 R (P1,P2) us) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[h10_w0] THEN
  ABBREV_TAC
   `prd = ITLIST
          (\u a. ring_mul sqrt2i_field
                   (ring_sub sqrt2i_field (ring_1 sqrt2i_field)
                      (h10_w R (h10_tvals (P1,P2) u))) a)
          us (ring_1 sqrt2i_field)` THEN
  SUBGOAL_THEN
   `!P' u'. prime_ideal (ring_of_integers sqrt2i_field) P' /\
            ring_of_num sqrt2i_field p IN P' /\ MEM u' us
            ==> nf_pint sqrt2i_field P'
                  (ring_sub sqrt2i_field (ring_1 sqrt2i_field)
                     (h10_w R (h10_tvals (P1,P2) u')))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HCM_L_EMB; NFV_PINT_CLOSED; H10_W_PINT; SJL_TWO_ODD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult rational_field (rat_prime p) 1 (sqrt2i_norm prd)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT2I_NORM_PMULT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!P'. prime_ideal (ring_of_integers sqrt2i_field) P' /\
           ring_of_num sqrt2i_field p IN P'
           ==> nf_pint sqrt2i_field P' prd`
    ASSUME_TAC THENL
     [X_GEN_TAC `P':(real#real)#(real#real)->bool` THEN STRIP_TAC THEN
      EXPAND_TAC "prd" THEN ASM_SIMP_TAC[NF_PINT_ITLIST_MUL; HCM_L_EMB];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[nf_pint];
      ASM_REWRITE_TAC[];
      EXISTS_TAC `P:(real#real)#(real#real)->bool` THEN
      ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "prd" THEN MATCH_MP_TAC NF_PMULT_ITLIST_MUL THEN
      ASM_SMT_TAC[H10_W_CONG_1; HCM_L_EMB]];
    ALL_TAC] THEN
  ASM_SMT_TAC[SJL_PRIME; nf_pmult; IN_RATIONAL_FIELD; NF_PMULT_ONE_ADD;
    NF_PMULT_NEG; RATIONAL_FIELD_CLAUSES; real_sub; NF_PINT_UNIT;
    RATIONAL_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Completeness of the condition. First the normal form of the hypothesis:   *)
(* the six primes q = D (xi - th) form a list of distinct primes, since they *)
(* are q5 + 2 i D for i = 0, ..., 5, with 14 G(xi) D^6 = 14 q1 ... q6 and    *)
(* xi > 6, so that 14 G(xi) > 2.                                             *)
(* ------------------------------------------------------------------------- *)

let HCM_EQ_DIV = prove
 (`!d x q. ~(d = &0) /\ x = q / d ==> q = d * x`,
  CONV_TAC REAL_FIELD);;

let HCM_NDIV = prove
 (`!q D. 0 < D /\ D < q ==> ~(q divides D)`,
  ASM_SMT_TAC[DIVIDES_LE]);;

let HCM_REAL_LT_1_MUL = prove
 (`!(x:real) y. &1 < x /\ &1 < y ==> &1 < x * y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `x:real`; `&1`; `y:real`] REAL_LT_MUL2) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_POS]);;

let HCM_SEXTIC_GT = prove
 (`!x. &6 < x ==> &1 < h10_sextic x`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[h10_sextic] THEN
  SUBGOAL_THEN `&36 < x pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MP_TAC(SPECL [`&6`; `x:real`; `&6`; `x:real`] REAL_LT_MUL2) THEN
    ASM_REWRITE_TAC[REAL_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SMT_TAC[HCM_REAL_LT_1_MUL]);;

let HCM_ROOT_PRIMES = prove
 (`!n1 n2 xi D.
        0 < D /\
        (!th. h10_sextic th = &0
              ==> ?q:num. prime q /\ (q == 1) (mod 8) /\
                          (q == 3) (mod 7) /\ D < q /\
                          (&q:int) divides (n1 pow 2 - n2) /\
                          xi - th = &q / &D)
        ==> rational xi /\ &2 < h10_r xi /\
            ?l. LENGTH l = 6 /\ PAIRWISE (\a b. ~(a = b)) l /\
                (!p. MEM p l
                     ==> prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
                         ~(p divides D) /\
                         (&p:int) divides (n1 pow 2 - n2)) /\
                h10_r xi * &D pow 6 = &14 * &(ITLIST (\p a. p * a) l 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun t -> MP_TAC(SPEC t th))
    [`&5`; `&3`; `&1`; `-- &1`; `-- &3`; `-- &5`]) THEN
  REWRITE_TAC[H10_SEXTIC_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `qm5:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `qm3:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `qm1:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `q3:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `q5:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(&D = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN UNDISCH_TAC `0 < D` THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `xi = &q5 / &D + &5` SUBST1_TAC THENL
     [UNDISCH_TAC `xi - &5 = &q5 / &D` THEN REAL_ARITH_TAC;
      SIMP_TAC[RATIONAL_CLOSED]];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(let tm = `~(&D = &0)` in fun th ->
    ASSUME_TAC(MATCH_MP HCM_EQ_DIV (CONJ (ASSUME tm) th)))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[h10_r] THEN MATCH_MP_TAC(REAL_ARITH
     `&1 < x ==> &2 < &14 * x`) THEN
    MATCH_MP_TAC HCM_SEXTIC_GT THEN
    MP_TAC(SPECL [`&1`; `xi - &5`; `&D`] REAL_LT_LMUL_EQ) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `[q5; q3; q1; qm1; qm3; qm5]:num list` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN
     `q3 = q5 + 2 * D /\ q1 = q5 + 4 * D /\ qm1 = q5 + 6 * D /\
      qm3 = q5 + 8 * D /\ qm5 = q5 + 10 * D`
     (fun th -> REWRITE_TAC[th])
    THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[PAIRWISE; ALL] THEN UNDISCH_TAC `0 < D` THEN ARITH_TAC];
    GEN_TAC THEN REWRITE_TAC[MEM] THEN ASM_SMT_TAC[HCM_NDIV];
    ASM_REWRITE_TAC[ITLIST; h10_r; h10_sextic; GSYM REAL_OF_NUM_MUL] THEN
    CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* A list of witnesses: if every member x of a list has some y with R x y,   *)
(* there is a list of the same length whose members are such witnesses and   *)
(* which has a witness for every x. Applied to the primes: a list of         *)
(* triples, each passing at a prime ideal of L above one of the primes, with *)
(* a passing triple above each prime.                                        *)
(* ------------------------------------------------------------------------- *)

let HCM_LIST_CHOICE = prove
 (`!(R:A->B->bool) l.
        (!x. MEM x l ==> ?y. R x y)
        ==> ?m. LENGTH m = LENGTH l /\
                (!y. MEM y m ==> ?x. MEM x l /\ R x y) /\
                (!x. MEM x l ==> ?y. MEM y m /\ R x y)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THENL
   [EXISTS_TAC `[]:B list` THEN REWRITE_TAC[LENGTH; MEM]; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:B`) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CONS (y0:B) m` THEN ASM_REWRITE_TAC[LENGTH; MEM] THEN
  ASM_MESON_TAC[]);;

let HCM_TRIPLES_EXIST = prove
 (`!n1 n2 (l:num list).
        (!q. MEM q l
             ==> prime q /\ (q == 1) (mod 8) /\ (q == 3) (mod 7) /\
                 (&q:int) divides (n1 pow 2 - n2))
        ==> ?us. LENGTH us = LENGTH l /\
                 (!u. MEM u us
                      ==> ?q. MEM q l /\
                              ?P. prime_ideal
                                    (ring_of_integers sqrt2i_field) P /\
                                  ring_of_num sqrt2i_field q IN P /\
                                  h10_passes P (h10_pt n1,h10_pt n2) u) /\
                 (!q. MEM q l
                      ==> ?u. MEM u us /\
                              ?P. prime_ideal
                                    (ring_of_integers sqrt2i_field) P /\
                                  ring_of_num sqrt2i_field q IN P /\
                                  h10_passes P (h10_pt n1,h10_pt n2) u)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HCM_LIST_CHOICE THEN
  ASM_SMT_TAC[SQRT2I_PRIME_OVER_EXISTS; H10_PASSES_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* The condition holds at xi when 14 G(xi) D^6 = 14 q1 ... q6 for six        *)
(* distinct primes that are 1 modulo 8, 3 modulo 7, prime to D and divide    *)
(* n1^2 - n2, D is a positive multiple of 14 and 14 G(xi) > 2; and the       *)
(* theorem.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HCM_COND_COMPLETE_LIST = prove
 (`!n1 n2 xi D (l:num list).
      rational xi /\ 0 < D /\ 14 divides D /\ &2 < h10_r xi /\
      LENGTH l = 6 /\ PAIRWISE (\a b. ~(a = b)) l /\
      (!p. MEM p l
           ==> prime p /\ (p == 1) (mod 8) /\ (p == 3) (mod 7) /\
               ~(p divides D) /\
               (&p:int) divides (n1 pow 2 - n2)) /\
      h10_r xi * &D pow 6 = &14 * &(ITLIST (\p a. p * a) l 1)
      ==> h10_cond (h10_pt n1,h10_pt n2) xi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(h10_sextic xi = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[h10_r];
    ALL_TAC] THEN
  ABBREV_TAC `R = h10_r xi` THEN
  MP_TAC(SPEC_ALL H10_R_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~(R = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 < R` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?q0:num. MEM q0 l` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (l:num list) = 6` THEN
    SPEC_TAC(`l:num list`,`l:num list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; MEM; ARITH_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HCM_TRIPLES_EXIST) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[h10_passes] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!u X. MEM u us /\ MEM X (h10_tvals (h10_pt n1,h10_pt n2) u)
          ==> X IN ring_carrier sqrt2i_field`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALL_MEM; nf_pmult];
    ALL_TAC] THEN
  ABBREV_TAC `w0 = h10_w0 R (h10_pt n1,h10_pt n2) us` THEN
  SUBGOAL_THEN
   `!q. MEM q (l:num list)
        ==> rational w0 /\ ~(w0 = &0) /\
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime q) w0 = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[H10_W0_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `c = &2 * R / (R + w0 pow 2) pow 2` THEN
  SUBGOAL_THEN `c * (R + w0 pow 2) pow 2 = &2 * R` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    SUBGOAL_THEN `&0 < R + w0 pow 2` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_POW_2];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `D:num`; `l:num list`; `w0:real`; `c:real`]
    H10_C_SQDENOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN MP_TAC th) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP H10_SQDENOM_SUFFICIENT th)) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[h10_cond] THEN
  MAP_EVERY EXISTS_TAC
   [rand `h10_w0 R (h10_pt n1,h10_pt n2) us`;
    `c:real`; `s:real`; `t:real`; `z:real`] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EVERY_ASSUM(fun th ->
    try MP_TAC(MATCH_MP th (ASSUME `MEM (q0:num) l`))
    with Failure _ -> ALL_TAC) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(q0 = 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q0:num`; `P:(real#real)#(real#real)->bool`; `R:real`;
    `h10_tvals (h10_pt n1,h10_pt n2) u`] H10_W_PINT) THEN
  ASM_SIMP_TAC[SJL_TWO_ODD]);;

let H10_COND_COMPLETE = prove
 (`!n1 n2 xi D.
      0 < D /\ 14 divides D /\
      (!th. h10_sextic th = &0
            ==> ?q:num. prime q /\ (q == 1) (mod 8) /\
                        (q == 3) (mod 7) /\ D < q /\
                        (&q:int) divides (n1 pow 2 - n2) /\
                        xi - th = &q / &D)
      ==> h10_cond (h10_pt n1,h10_pt n2) xi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HCM_ROOT_PRIMES) THEN
  ASM_SMT_TAC[HCM_COND_COMPLETE_LIST]);;

(* ------------------------------------------------------------------------- *)
(* Completeness of the test relation: a common denominator and a bound for a *)
(* list of rationals, a common multiple of finitely many positive numbers,   *)
(* the condition along a progression of primes, and the theorem.             *)
(* ------------------------------------------------------------------------- *)

let HCM_COMMON_DENOMINATOR = prove
 (`!bs. (!b. MEM b bs ==> rational b)
        ==> ?d. 0 < d /\ 14 divides d /\ !b. MEM b bs ==> integer(&d * b)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THENL
   [EXISTS_TAC `14` THEN REWRITE_TAC[DIVIDES_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `h:real`) THEN
  REWRITE_TAC[RATIONAL_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `integer(&q * h)` ASSUME_TAC THENL
   [REWRITE_TAC[integer] THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    UNDISCH_TAC `~(q = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `q * d:num` THEN ASM_SMT_TAC[LT_MULT; DIVIDES_LMUL;
    REAL_OF_NUM_MUL; INTEGER_CLOSED; REAL_MUL_ASSOC]);;

let HCM_LIST_BOUND = prove
 (`!bs:real list. ?M. !b. MEM b bs ==> abs b <= &M`,
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[MEM; REAL_ARCH_SIMPLE]);;

let HCM_COMMON_MULTIPLE = prove
 (`!(f:num->num) k.
        (!j. j < k ==> 0 < f j)
        ==> ?N. 0 < N /\ !j. j < k ==> (f j) divides N`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THENL
   [EXISTS_TAC `1` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N * (f:num->num) k` THEN ASM_SMT_TAC[LT_MULT; DIVIDES_REFL;
    DIVIDES_RMUL]);;

let H10_COND_PROGRESSION = prove
 (`!n1 n2 D0 m k b0 d beta.
      0 < D0 /\ 14 divides D0 /\ 0 < d /\
      (!j. j < k
           ==> prime(b0 + j * d) /\
               (b0 + j * d == 1) (mod 8) /\
               (b0 + j * d == 3) (mod 7) /\
               (&(b0 + j * d):int) divides (n1 pow 2 - n2)) /\
      integer(&D0 * beta) /\
      &7 * &D0 + abs(&D0 * beta) < &m /\
      &m + abs(&D0 * beta) + &5 * &D0 < &k
      ==> h10_cond (h10_pt n1,h10_pt n2)
                   ((&b0 + &m * &d) / (&D0 * &d) + beta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC H10_COND_COMPLETE THEN
  EXISTS_TAC `D0 * d:num` THEN
  ASM_SIMP_TAC[LT_MULT; DIVIDES_RMUL] THEN
  X_GEN_TAC `th:real` THEN REWRITE_TAC[H10_SEXTIC_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `integer th /\ abs th <= &5` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    (CONJ_TAC THENL [SIMP_TAC[INTEGER_CLOSED]; REAL_ARITH_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&D0 * th) <= &5 * &D0` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(D0 = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`0 < D0`; `0 < d`] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&m + &D0 * beta - &D0 * th` INTEGER_POS) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `D0:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_TAC `r:num`) THEN
  SUBGOAL_THEN `2 * D0 < r /\ r < k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `b0 + r * d:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `(a:num) < c ==> a < b + c`) THEN
    ASM_SMT_TAC[LT_MULT_RCANCEL];
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(D = &0) /\ ~(d = &0)
      ==> ((b + m * d) / (D * d) + beta) - th =
          (b + (m + D * beta - D * th) * d) / (D * d)`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ]]);;

let H10_TEST_COMPLETE = prove
 (`!bs. (!b. MEM b bs ==> rational b)
        ==> ?N. 0 < N /\
                !n1 n2. (&N:int) divides (n1 pow 2 - n2)
                        ==> h10_test (h10_pt n1,h10_pt n2) bs`,
  ASSUME_TAC GREEN_TAO_CLASS_17_MOD_56 THEN
  X_GEN_TAC `bs:real list` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL HCM_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D0:num` STRIP_ASSUME_TAC) THEN
  X_CHOOSE_TAC `M:num` (SPEC_ALL HCM_LIST_BOUND) THEN
  ABBREV_TAC `m = D0 * M + 7 * D0 + 1` THEN
  ABBREV_TAC `k = m + D0 * M + 5 * D0 + 1` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `0`]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:num` (X_CHOOSE_THEN `d:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`\j:num. b0 + j * d`; `k:num`] HCM_COMMON_MULTIPLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!beta. integer(&D0 * beta) /\ abs(&D0 * beta) <= &D0 * &M
           ==> h10_cond (h10_pt n1,h10_pt n2)
                        ((&b0 + &m * &d) / (&D0 * &d) + beta)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC H10_COND_PROGRESSION THEN
    EXISTS_TAC `k:num` THEN ASM_SMT_TAC[INT_DIVIDES_TRANS; num_divides;
      REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[h10_test] THEN
  EXISTS_TAC `(&b0 + &m * &d) / (&D0 * &d)` THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RATIONAL_CLOSED];
    FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    ASM_SMT_TAC[INTEGER_CLOSED;
      REAL_LE_MUL];
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL]]);;
