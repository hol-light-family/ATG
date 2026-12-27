(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the criterion for square denominators.    *)
(*                                                                           *)
(* For a nonzero rational c consider the equation                            *)
(*                                                                           *)
(*        (1 - c) (s^4 - c^2) (t^4 - c^2) = z^2                              *)
(*                                                                           *)
(* in rationals s, t, z. This file proves Lemma 2.2 of M. Bhargava and       *)
(* A. Burungale, "A Diophantine definition of Z in Q" (arXiv 2611.16130),    *)
(* with v_p the valuation of Q at the prime ideal rat_prime p of Z.          *)
(*                                                                           *)
(* - H10_SQDENOM_NECESSARY: if the equation is solvable then c has a square  *)
(*   denominator, that is, no prime p has v_p(c) negative and odd. The       *)
(*   argument holds for any valuation v on Q (SQDN_VALUATION_PARITY): if     *)
(*   v(c) is negative and odd then v(1 - c) = v(c), while s^4 - c^2 and      *)
(*   t^4 - c^2 are nonzero of even valuation, since 4 v(s) is not 2 v(c);    *)
(*   so the product has odd valuation and is not a square.                   *)
(*                                                                           *)
(* - H10_SQDENOM_SUFFICIENT: conversely, the equation is solvable if c has   *)
(*   a square denominator, 0 < c < 1, v_2(c) >= 3 and c = j r^2 with j       *)
(*   squarefree, j = 7 (mod 8), and r rational. This direction cites the     *)
(*   theorem CONGRUENT_TWIST_POINTS of H10/twist7points.ml, which this file  *)
(*   needs for it (the rational-point assertion of Theorem 2.3 of the        *)
(*   paper, from the genus criterion). Write |r| = u/d in lowest             *)
(*   terms. The conditions on c say that d is prime to j and odd and that 4  *)
(*   divides u (SQDN_COPRIME_DENOMINATOR, SQDN_TWO_ADIC). Let k be the       *)
(*   squarefree part of d^2 - j u^2 > 0: then d^2 = j u^2 + k m^2 and        *)
(*   1 - c = k (m/d)^2; moreover k = 1 (mod 8) (SQDN_MOD_8), j and k are     *)
(*   coprime and each is a square modulo every divisor of the other          *)
(*   (SQDN_TWIST_CONDITIONS). If k = 1 take s = t = 0. Otherwise the         *)
(*   theorem gives n > 0 and points (x1,y1) on y^2 = x^3 - n^2 x and         *)
(*   (x2,y2) on y^2 = x^3 - (n k)^2 x with y1, y2 nonzero and x1, x2 in      *)
(*   j Q*^2 = c Q*^2. A point (x,y) of y^2 = x^3 - D^2 x with x = c l^2 and  *)
(*   y nonzero gives s = y / (l (x - D)) with                                *)
(*   s^4 - c^2 = c D (2 c l / (x - D))^2 (SQDN_QUARTIC_POINT). So the three  *)
(*   factors are squares times k, c n and c n k, and their product is a      *)
(*   square.                                                                 *)
(*                                                                           *)
(* The valuation of +-m/n at p is index p m - index p n (SQDN_VAL_FRAC,      *)
(* from SEX_RAT_VAL_RAT of Elliptic/nflocal.ml); the other rules             *)
(* (SQDN_VAL_NEG, SQDN_VAL_MUL, SQDN_VAL_ADD) are those of                   *)
(* ANT/nf_valuation.ml for the rational field.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 23 theorems of this file are kept.  *)

needs "H10/inputs.ml";;
needs "Elliptic/nflocal.ml";;
needs "H10/twist7points.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The valuations of Q at the primes pZ: the value at +-m/n and the rules    *)
(* for negation, product and sum. In the last one                            *)
(* v(x) < v(y) gives v(x + y) = v(x), and x + y is nonzero.                  *)
(* ------------------------------------------------------------------------- *)

let SQDN_PRIME = prove
 (`!p. prime p
       ==> number_field rational_field /\
           prime_ideal (ring_of_integers rational_field) (rat_prime p) /\
           ~(rat_prime p = {ring_0 rational_field})`,
  SIMP_TAC[RAT_PRIME_FACTS; NUMBER_FIELD_RATIONAL_FIELD]);;

let SQDN_VAL_NUM = prove
 (`!p n. prime p /\ ~(n = 0)
         ==> dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) (&n) =
             &(index p n)`,
  REWRITE_TAC[rat_prime; SEX_RAT_VAL_NUM]);;

let SQDN_VAL_FRAC = prove
 (`!p x m n.
        prime p /\ ~(m = 0) /\ ~(n = 0) /\ abs x = &m / &n
        ==> dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) x =
            &(index p m) - &(index p n)`,
  REWRITE_TAC[rat_prime; SEX_RAT_VAL_RAT]);;

let SQDN_VAL_NEG = prove
 (`!p x. rational x
         ==> dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) (--x) =
             dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) x`,
  ASM_SMT_TAC[NUMBER_FIELD_VALUATION_NEG; IN_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES]);;

let SQDN_VAL_MUL = prove
 (`!p x y.
        prime p /\ rational x /\ rational y /\ ~(x = &0) /\ ~(y = &0)
        ==> dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (x * y) =
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) x +
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) y`,
  ASM_SMT_TAC[SQDN_PRIME; NUMBER_FIELD_VALUATION_MUL; IN_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES]);;

let SQDN_VAL_ADD = prove
 (`!p x y.
        prime p /\ rational x /\ rational y /\ ~(x = &0) /\
        dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) x <
        dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) y
        ==> ~(x + y = &0) /\
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (x + y) =
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) x`,
  ASM_SMT_TAC[SQDN_PRIME; SQDN_VAL_NEG; NUMBER_FIELD_VALUATION_ADD_STRICT;
    IN_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Lowest terms.                                                             *)
(* ------------------------------------------------------------------------- *)

let SQDN_LOWEST_TERMS = prove
 (`!x. rational x ==> ?m n. ~(n = 0) /\ coprime(m,n) /\ abs x = &m / &n`,
  GEN_TAC THEN REWRITE_TAC[RATIONAL_ALT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `g = gcd(a:num,b)` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `n:num`] THEN
  UNDISCH_TAC `~(b = 0)` THEN
  ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC(REAL_FIELD
   `~(n = &0) /\ ~(g = &0) ==> (m * g) / (n * g) = m / n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Necessity. Let v be a valuation on Q (multiplicative, with v(x + y) =     *)
(* v(x) when v(x) < v(y)) and suppose that v(c) is negative and odd. Then    *)
(* v(1 - c) = v(c). For rational q the number q^4 - c^2 is nonzero of even   *)
(* valuation: it is -c^2 if q = 0, and otherwise v(q^4) = 4 v(q) differs     *)
(* from v(c^2) = 2 v(c), so that the valuation is the smaller of the two.    *)
(* Hence (1 - c)(s^4 - c^2)(t^4 - c^2) is nonzero of odd valuation, while    *)
(* v(z^2) = 2 v(z).                                                          *)
(* ------------------------------------------------------------------------- *)

let SQDN_VALUATION_PARITY = prove
 (`!v:real->int.
        v(&1) = &0 /\
        (!x. rational x ==> v(--x) = v x) /\
        (!x y. rational x /\ rational y /\ ~(x = &0) /\ ~(y = &0)
               ==> v(x * y) = v x + v y) /\
        (!x y. rational x /\ rational y /\ ~(x = &0) /\ v x < v y
               ==> ~(x + y = &0) /\ v(x + y) = v x)
        ==> !c s t z.
                rational c /\ rational s /\ rational t /\ rational z /\
                ~(c = &0) /\
                (&1 - c) * (s pow 4 - c pow 2) * (t pow 4 - c pow 2) =
                z pow 2
                ==> ~(v c < &0 /\ ~((&2:int) divides v c))`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "add")))) THEN
  SUBGOAL_THEN
   `!x. rational x /\ ~(x = &0) ==> (v:real->int)(x pow 2) = &2 * v x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_POW_2] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rational(c pow 2) /\ ~(c pow 2 = &0) /\
    (v:real->int)(--(c pow 2)) = &2 * v c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. rational q
        ==> rational(q pow 4 - c pow 2) /\
            ~(q pow 4 - c pow 2 = &0) /\
            (&2:int) divides v(q pow 4 - c pow 2)`
  (LABEL_TAC "quartic") THENL
   [X_GEN_TAC `q:real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    ASM_CASES_TAC `q = &0` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_REWRITE_TAC[REAL_SUB_LZERO; REAL_NEG_EQ_0] THEN
      MATCH_ACCEPT_TAC(INTEGER_RULE `!n x:int. n divides n * x`);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `rational(q pow 4) /\ ~(q pow 4 = &0) /\
      (v:real->int)(q pow 4) = &2 * &2 * v q`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0] THEN
      SUBST1_TAC(REAL_RING `q pow 4 = (q pow 2) pow 2`) THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0];
      ALL_TAC] THEN
    STRIP_ASSUME_TAC(INT_ARITH
     `&2 * (v:real->int) c < &2 * &2 * v(q:real) \/
      &2 * &2 * v q < &2 * v c \/
      v c = &2 * v q`)
    THENL
     [USE_THEN "add" (MP_TAC o SPECL [`--(c pow 2)`; `q pow 4`]);
      USE_THEN "add" (MP_TAC o SPECL [`q pow 4`; `--(c pow 2)`]);
      ASM_MESON_TAC[INTEGER_RULE `!n x:int. n divides n * x`]] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_NEG_EQ_0]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[REAL_ARITH `--a + b = b - a /\ b + --a = b - a`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC(INTEGER_RULE `!n x:int. n divides n * x`);
    ALL_TAC] THEN
  USE_THEN "quartic" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `rational s`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `rational t`))) THEN
  USE_THEN "add" (MP_TAC o SPECL [`--c:real`; `&1:real`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_NEG_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `--c + &1 = &1 - c`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(z = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ENTIRE];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(&1 - c) * (s pow 4 - c pow 2) * (t pow 4 - c pow 2) = z pow 2` THEN
  DISCH_THEN(MP_TAC o AP_TERM `v:real->int`) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE] THEN
  ASM_MESON_TAC[INTEGER_RULE
   `!n a b c z:int. n divides a /\ n divides b /\ c + a + b = n * z
                    ==> n divides c`]);;

let H10_SQDENOM_NECESSARY = prove
 (`!c s t z.
        rational c /\ rational s /\ rational t /\ rational z /\ ~(c = &0) /\
        (&1 - c) * (s pow 4 - c pow 2) * (t pow 4 - c pow 2) = z pow 2
        ==> !p. prime p
                ==> ~(dedekind_valuation
                        (ring_of_integers rational_field,rational_field) I
                        (rat_prime p) c < &0 /\
                      ~((&2:int) divides
                        dedekind_valuation
                          (ring_of_integers rational_field,rational_field) I
                          (rat_prime p) c))`,
  ASM_SIMP_TAC[SQDN_VALUATION_PARITY; SQDN_VAL_NEG; SQDN_VAL_MUL; SQDN_VAL_ADD;
    SQDN_VAL_NUM; ARITH_EQ; INDEX_1]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of the converse. If d^2 = j u^2 + k m^2 with d prime to    *)
(* j u, then j and k are coprime and each is a square modulo every divisor   *)
(* of the other: d^2 = k m^2 modulo a divisor of j, where m is invertible,   *)
(* and d^2 = j u^2 modulo a divisor of k, where u is invertible. If          *)
(* moreover d is odd and 4 divides u, then m is odd and k = 1 (mod 8).       *)
(* ------------------------------------------------------------------------- *)

let SQDN_TWIST_CONDITIONS = prove
 (`!j k u m d.
        coprime(j * u EXP 2,d) /\ d EXP 2 = j * u EXP 2 + k * m EXP 2
        ==> coprime(j,k) /\
            (!p. p divides j ==> ?x. (x EXP 2 == k) (mod p)) /\
            (!p. p divides k ==> ?x. (x EXP 2 == j) (mod p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NUMBER_RULE;
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`m:num`; `1`; `p:num`] CONG_SOLVE) THEN
    ANTS_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:num`) THEN EXISTS_TAC `d * w:num` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NUMBER_RULE;
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`u:num`; `1`; `p:num`] CONG_SOLVE) THEN
    ANTS_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:num`) THEN EXISTS_TAC `d * w:num` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NUMBER_RULE]);;

let SQDN_ODD_SQUARE = prove
 (`!n. ODD n ==> (n EXP 2 == 1) (mod 8)`,
  GEN_TAC THEN REWRITE_TAC[ODD_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:num` THEN DISCH_THEN SUBST1_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPEC `m:num` EVEN_OR_ODD) THEN
  REWRITE_TAC[EVEN_EXISTS; ODD_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `k:num` THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD1] THENL
   [SUBST1_TAC(NUM_RING
     `(2 * 2 * k + 1) EXP 2 = 1 + 8 * (2 * k EXP 2 + k)`);
    SUBST1_TAC(NUM_RING
     `(2 * (2 * k + 1) + 1) EXP 2 = 1 + 8 * (2 * k EXP 2 + 3 * k + 1)`)] THEN
  MATCH_ACCEPT_TAC(NUMBER_RULE `!n q. (1 + n * q == 1) (mod n)`));;

let SQDN_MOD_8 = prove
 (`!j k u m d.
        ODD d /\ 4 divides u /\ d EXP 2 = j * u EXP 2 + k * m EXP 2
        ==> (k == 1) (mod 8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w. u = 4 * w` (X_CHOOSE_THEN `w:num` SUBST_ALL_TAC) THENL
   [ASM_REWRITE_TAC[GSYM divides]; ALL_TAC] THEN
  SUBGOAL_THEN `ODD m` ASSUME_TAC THENL
   [ASM_SMT_TAC[ODD_ADD; ODD_MULT; ODD_EXP];
    ALL_TAC] THEN
  MP_TAC(SPEC `d:num` SQDN_ODD_SQUARE) THEN
  MP_TAC(SPEC `m:num` SQDN_ODD_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!n a k x. n divides a
              ==> (x == 1) (mod n) ==> (a + k * x == 1) (mod n)
                  ==> (k == 1) (mod n)`) THEN
  REWRITE_TAC[divides] THEN EXISTS_TAC `2 * j * w EXP 2` THEN
  CONV_TAC NUM_RING);;

(* ------------------------------------------------------------------------- *)
(* The conditions on c = j r^2 in terms of |r| = u/d in lowest terms, for    *)
(* squarefree j. The valuation of c at p is                                  *)
(* index p j + 2 (index p u - index p d). At a common prime of j and d it    *)
(* would be 1 - 2 index p d, negative and odd: so a square denominator       *)
(* makes d prime to j. If j is odd and v_2(c) >= 3 then index 2 u >= 2, so   *)
(* 4 divides u and d is odd.                                                 *)
(* ------------------------------------------------------------------------- *)

let SQDN_VAL_FORM = prove
 (`!p j r u d.
        prime p /\ ~(j = 0) /\ ~(u = 0) /\ ~(d = 0) /\ abs r = &u / &d
        ==> dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (&j * r pow 2) =
            &(index p j) + &2 * (&(index p u) - &(index p d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `&j * r pow 2`; `j * u EXP 2`; `d EXP 2`]
    SQDN_VAL_FRAC) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM;
      GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; REAL_POW_DIV] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    ASM_SMT_TAC[INDEX_MUL; INDEX_EXP; EXP_EQ_0]]);;

let SQDN_COPRIME_DENOMINATOR = prove
 (`!j r u d.
        squarefree j /\ ~(u = 0) /\ ~(d = 0) /\ coprime(u,d) /\
        abs r = &u / &d /\
        (!p. prime p
             ==> ~(dedekind_valuation
                     (ring_of_integers rational_field,rational_field) I
                     (rat_prime p) (&j * r pow 2) < &0 /\
                   ~((&2:int) divides
                     dedekind_valuation
                       (ring_of_integers rational_field,rational_field) I
                       (rat_prime p) (&j * r pow 2))))
        ==> coprime(j,d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  REWRITE_TAC[COPRIME_PRIME_EQ] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
  ASM_SIMP_TAC[SQDN_VAL_FORM] THEN
  SUBGOAL_THEN `index p j = 1 /\ index p u = 0 /\ 1 <= index p d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SQUAREFREE_PRIME_INDEX; LE_INDEX; PRIME_1;
     COPRIME_PRIME_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `!t x:int. t divides &1 + t * x ==> t divides &1`)) THEN
    REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV]);;

let SQDN_TWO_ADIC = prove
 (`!j r u d.
        ODD j /\ ~(u = 0) /\ ~(d = 0) /\ coprime(u,d) /\
        abs r = &u / &d /\
        &3 <= dedekind_valuation
                (ring_of_integers rational_field,rational_field) I
                (rat_prime 2) (&j * r pow 2)
        ==> 4 divides u /\ ODD d`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQDN_VAL_FORM; PRIME_2; INDEX_ZERO; DIVIDES_2; NOT_EVEN] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `4 divides u` ASSUME_TAC THENL
   [SUBGOAL_THEN `2 EXP 2 divides u` MP_TAC THENL
     [ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX; ARITH_EQ] THEN
      ASM_SMT_TAC[];
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT1 COPRIME_2)] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!t u d. t divides u /\ coprime(u,d) ==> coprime(t,d)`) THEN
  ASM_SMT_TAC[DIVIDES_TRANS; DIVIDES_2]);;

(* ------------------------------------------------------------------------- *)
(* From a point to a solution of the quartic. Let y^2 = x^3 - D^2 x with y   *)
(* nonzero and x = c l^2. Then l and x - D are nonzero, and                  *)
(* s = y / (l (x - D)) has s^2 = c (x + D) / (x - D), hence                  *)
(* s^4 - c^2 = 4 c^2 x D / (x - D)^2 = c D (2 c l / (x - D))^2.              *)
(* ------------------------------------------------------------------------- *)

let SQDN_QUARTIC_POINT = prove
 (`!c D x y l.
        rational c /\ rational D /\ rational y /\ rational l /\
        y pow 2 = x pow 3 - D pow 2 * x /\ ~(y = &0) /\
        x = c * l pow 2
        ==> ?s e. rational s /\ rational e /\
                  s pow 4 - c pow 2 = c * D * e pow 2`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(l = &0) /\ ~(c * l pow 2 - D = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~(y = &0)` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC
     `y pow 2 = (c * l pow 2) pow 3 - D pow 2 * c * l pow 2` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`y / (l * (c * l pow 2 - D))`; `&2 * c * l / (c * l pow 2 - D)`] THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN
  SUBST1_TAC(REAL_RING `y pow 4 = (y pow 2) pow 2`) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(c * l pow 2 - D = &0)` THEN
  UNDISCH_TAC `~(l = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Sufficiency, from the theorem CONGRUENT_TWIST_POINTS.                     *)
(* ------------------------------------------------------------------------- *)

let H10_SQDENOM_SUFFICIENT = prove
 (`!c j r.
      rational c /\ &0 < c /\ c < &1 /\
      squarefree j /\ (j == 7) (mod 8) /\ rational r /\
      c = &j * r pow 2 /\
      &3 <= dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime 2) c /\
      (!p. prime p
           ==> ~(dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) c < &0 /\
                 ~((&2:int) divides
                   dedekind_valuation
                     (ring_of_integers rational_field,rational_field) I
                     (rat_prime p) c)))
      ==> ?s t z. rational s /\ rational t /\ rational z /\
                  (&1 - c) * (s pow 4 - c pow 2) * (t pow 4 - c pow 2) =
                  z pow 2`,
  LABEL_TAC "twist" CONGRUENT_TWIST_POINTS THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `c = &j * r pow 2` SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  SUBGOAL_THEN `~(r = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* |r| = u/d in lowest terms; d is prime to j and odd, 4 divides u *)
  MP_TAC(SPEC `r:real` SQDN_LOWEST_TERMS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `d:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(j:num,d)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQDN_COPRIME_DENOMINATOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD j` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_EVEN; GSYM DIVIDES_2] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`j:num`; `7`; `8`; `2`] (NUMBER_RULE
     `!j a n t. (j == a) (mod n) /\ t divides n /\ t divides j
                ==> t divides a`)) THEN
    ASM_SMT_TAC[DIVIDES_2];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SQDN_TWO_ADIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `r pow 2 = (&u / &d) pow 2` ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `abs r = &u / &d`)) THEN
    REWRITE_TAC[REAL_POW2_ABS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&d = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  (* d^2 = j u^2 + k m^2 with k squarefree, since c < 1 *)
  SUBGOAL_THEN `?k m. squarefree k /\ d EXP 2 = j * u EXP 2 + k * m EXP 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `j * u EXP 2 < d EXP 2` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL;
                  GSYM REAL_OF_NUM_POW] THEN
      UNDISCH_TAC `&j * r pow 2 < &1` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&j * (&u / &d) pow 2 = (&j * &u pow 2) / &d pow 2`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_DIV; real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
      ASM_SMT_TAC[REAL_POW_LT; REAL_LT_LDIV_EQ];
      REWRITE_TAC[LT_EXISTS; LEFT_IMP_EXISTS_THM] THEN
      ASM_SMT_TAC[SQUAREFREE_DECOMPOSITION]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k == 1) (mod 8)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQDN_MOD_8];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SQDN_TWIST_CONDITIONS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`coprime(u:num,d)`; `coprime(j:num,d)`] THEN
    CONV_TAC NUMBER_RULE;
    STRIP_TAC] THEN
  (* 1 - c = k (m/d)^2 *)
  SUBGOAL_THEN `&1 - &j * r pow 2 = &k * (&m / &d) pow 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(AP_TERM `real_of_num`
     (ASSUME `d EXP 2 = j * u EXP 2 + k * m EXP 2`)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
                GSYM REAL_OF_NUM_POW] THEN
    UNDISCH_TAC `~(&d = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `a = &j * r pow 2` THEN
  ABBREV_TAC `w = &m / &d` THEN
  SUBGOAL_THEN `rational w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
  (* the case k = 1 *)
  ASM_CASES_TAC `k = 1` THENL
   [MAP_EVERY EXISTS_TAC [`&0:real`; `&0:real`; `a pow 2 * w`] THEN
    REPEAT CONJ_TAC THENL
     [RATIONAL_TAC; RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* the two points, with x1 = c (r1/r)^2 and x2 = c (r2/r)^2 *)
  REMOVE_THEN "twist" (MP_TAC o SPECL [`j:num`; `k:num`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t -> UNDISCH_THEN t SUBST_ALL_TAC)
   [`x1 = &j * r1 pow 2`; `x2 = &j * r2 pow 2`] THEN
  MP_TAC(SPECL [`a:real`; `&n:real`; `&j * r1 pow 2`; `y1:real`; `r1 / r`]
    SQDN_QUARTIC_POINT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED] THEN EXPAND_TAC "a" THEN
    UNDISCH_TAC `~(r = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `e1:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`a:real`; `&n * &k:real`; `&j * r2 pow 2`; `y2:real`;
                `r2 / r`] SQDN_QUARTIC_POINT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED] THEN EXPAND_TAC "a" THEN
    UNDISCH_TAC `~(r = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` (X_CHOOSE_THEN `e2:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`s:real`; `t:real`; `&k * w * a * &n * e1 * e2`] THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC; RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;
