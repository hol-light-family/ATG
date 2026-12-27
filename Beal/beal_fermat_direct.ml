(* ========================================================================= *)
(* Fermat's Last Theorem from the height bound for sums of 4-full numbers,   *)
(* without a search.                                                         *)
(*                                                                           *)
(*   BEAL_FERMAT_DIRECT                                                      *)
(*     |- !n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)               *)
(*                  ==> ~(x EXP n + y EXP n = z EXP n)                       *)
(*                                                                           *)
(* This is, word for word, the statement of BEAL_FERMAT                      *)
(* (Beal/pbeal_fermat.ml). BEAL_FERMAT is a corollary of Beal's conjecture,  *)
(* and so of the whole proof of the conjecture with its finite searches.     *)
(* The proof here takes from that proof one bound only, the first conjunct   *)
(* of BEAL_CYCLIC_RATIONAL_BOUNDS (Beal/beal_cyclic_rational.ml): three      *)
(* pairwise coprime 4-full numbers of which one is the sum of the other two  *)
(* are below 2^74. The rest is FLT3 (Baker/flt3.ml), FLT4                    *)
(* (Library/pythagorean.ml) and elementary number theory: the relations of   *)
(* Barlow and Abel.                                                          *)
(*                                                                           *)
(* The idea of such a proof is D. J. Bernstein's (HOL Light Zulip chat, 23   *)
(* and 24 December 2026): do Fermat's Last Theorem directly, not Beal's      *)
(* conjecture first; a height bound for sums of three pairwise coprime       *)
(* 4-full numbers then leaves only small checks, with none of the finite     *)
(* computations of Beal's conjecture. His remarks were for the bound 2^42    *)
(* of the paper on the conjecture, which has no formal proof; this file      *)
(* has the bound 2^74 and the relations of Barlow and Abel.                  *)
(*                                                                           *)
(* The route.                                                                *)
(* - An exponent n >= 3 is a multiple of 4 or of an odd prime p              *)
(*   (BEAL_FERMAT_DIRECT_DIVISOR), and an n-th power is a fourth or a p-th   *)
(*   power. The exponent 4 is FLT4 and the exponent 3 is FLT3.               *)
(* - Let p >= 5 be a prime and x^p + y^p = z^p with x, y > 0. Dividing by    *)
(*   gcd(x,y) makes x and y coprime (BEAL_FERMAT_DIRECT_PRIME). Then x^p,    *)
(*   y^p and z^p are pairwise coprime and 4-full, and the bound gives        *)
(*   z^p < 2^74 (BEAL_FERMAT_DIRECT_HEIGHT).                                 *)
(* - The relations of Barlow and Abel (BEAL_BARLOW_ABEL): each of z - x,     *)
(*   z - y and x + y is a p-th power e^p, or p^(p-1) f^p (stated as          *)
(*   p * v = e^p with p dividing e).                                         *)
(* - p >= 11 (BEAL_FERMAT_DIRECT_LARGE): z < 2^p, since 74 < p * p. A value  *)
(*   e^p with e >= 2 and a value p^(p-1) f^p with f >= 1 are at least 2^p.   *)
(*   So z - x = z - y = 1, hence x = y, hence x = y = 1 and z = 2 (x and y   *)
(*   are coprime), and 1 + 1 is not 2^p. Nothing is computed.                *)
(* - p = 7 (BEAL_FERMAT_DIRECT_7): z < 1522, so z - x and z - y are 1 or     *)
(*   2^7, and x + y < 3044 is 1, 2^7 or 3^7. p = 5 (BEAL_FERMAT_DIRECT_5):   *)
(*   z < 28527, so z - x and z - y are among the nine numbers e^5, e <= 7,   *)
(*   and 5^4 f^5, f <= 2, and x + y < 57054 is among these or 8^5. The       *)
(*   three values u = z - x, v = z - y, w = x + y determine                  *)
(*   2 x = w + v - u, 2 y = w + u - v, 2 z = u + v + w                       *)
(*   (BEAL_FERMAT_DIRECT_TRIPLE), and for none of the 2 * 2 * 3 = 12 and     *)
(*   9 * 9 * 10 = 810 triples of values do these three numbers satisfy the   *)
(*   equation: this is evaluated, three p-th powers of numbers below 2^17    *)
(*   for each triple. BEAL_FERMAT_DIRECT_LISTS reduces the two cases to the  *)
(*   evaluation; its hypotheses are the bound for z, the lists of values     *)
(*   and the statement that no triple of the lists is a solution.            *)
(* No residue class is searched and no certificate is used.                  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   BEAL_BARLOW_EXPAND          (x + s)^n to the second order in s          *)
(*   BEAL_BARLOW_FACTOR          the step to a k-th power (COPRIME_POW)      *)
(*   BEAL_BARLOW_KEY             one relation, for the base x = a or x = -a  *)
(*   BEAL_BARLOW_ABEL            the three relations                         *)
(*   BEAL_FERMAT_DIRECT_TRIPLE   u, v, w determine 2 x, 2 y, 2 z             *)
(*   BEAL_FERMAT_DIRECT_VALUES   the values of a relation below a bound      *)
(*   BEAL_FERMAT_DIRECT_LISTS    from the triples of two lists to x, y, z    *)
(*   BEAL_FERMAT_DIRECT_5, _7, _LARGE, _BOUNDED   prime exponents from 5 on, *)
(*                               for x, y coprime and z^p < 2^74             *)
(*   BEAL_FERMAT_DIRECT_HEIGHT   z^p < 2^74 for x, y coprime                 *)
(*   BEAL_FERMAT_DIRECT_PRIME    odd prime exponents                         *)
(*   BEAL_FERMAT_DIRECT_DIVISOR  the divisor 4 or p of the exponent          *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml (beal_primitive_sum, beal_full,         *)
(* BEAL_FULL_POW_LE), Beal/beal_cyclic_rational.ml                           *)
(* (BEAL_CYCLIC_RATIONAL_BOUNDS), Baker/flt3.ml (FLT3),                      *)
(* Library/pythagorean.ml (FLT4), Library/prime.ml (COPRIME_POW and the      *)
(* facts on primes and coprime numbers), Library/pocklington.ml              *)
(* (PRIME_CONV).                                                             *)
(* Priority: num (integer quantities are annotated).                         *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/pythagorean.ml";;
needs "Baker/flt3.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_rational.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The relations of Barlow and Abel.                                         *)
(*                                                                           *)
(* Let p be an odd prime, x an integer, s a natural number coprime to x,     *)
(* and (x + s)^p - x^p = c^p. By the expansion                               *)
(*     (x + s)^p = x^p + s (p x^(p-1) + s r),                                *)
(*     2 r = p (p - 1) x^(p-2) + s t                                         *)
(* (BEAL_BARLOW_EXPAND, by induction on the exponent) c^p = s q with         *)
(* q = p x^(p-1) + s r.                                                      *)
(* - If p does not divide s then q is coprime to s (a common prime divides   *)
(*   p x^(p-1)), so s is a p-th power.                                       *)
(* - If p divides s then p divides 2 r, so r = p r1 (p is odd) and           *)
(*   q = p (x^(p-1) + s r1). The second factor is coprime to s and so to     *)
(*   p s, and c^p = (p s) (x^(p-1) + s r1), so p s is a p-th power e^p, and  *)
(*   p divides e.                                                            *)
(* BEAL_BARLOW_FACTOR is the step from the factorization to the p-th power   *)
(* (COPRIME_POW of the library), for both cases: there d = s or d = p s,     *)
(* and m = p x^(p-1) or m = x^(p-1). In BEAL_BARLOW_KEY the base is x = a    *)
(* or x = -a for a natural number a (p - 1 is even, so x^(p-1) = a^(p-1)).   *)
(* With x = a and s = b - a this is the relation for a difference            *)
(* b^p - a^p, with x = -a and s = a + b the relation for a sum a^p + b^p     *)
(* (p is odd). BEAL_BARLOW_ABEL: the three relations of a solution of        *)
(* x^p + y^p = z^p with x, y coprime.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_BARLOW_EXPAND = prove
 (`!n (x:int) (s:int).
        ?r t. (x + s) pow (n + 2) =
              x pow (n + 2) + s * (&(n + 2) * x pow (n + 1) + s * r) /\
              &2 * r = &((n + 2) * (n + 1)) * x pow n + s * t`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:int`; `s:int`]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `t:int`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`&(n + 2) * x pow (n + 1) + (x + s) * r:int`;
    `x * t + &((n + 2) * (n + 1)) * x pow n + s * t:int`] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; INT_POW] THEN
  UNDISCH_TAC `&2 * r:int = &((n + 2) * (n + 1)) * x pow n + s * t` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL;
              INT_POW_ADD] THEN
  CONV_TAC INT_RING);;

let BEAL_BARLOW_FACTOR = prove
 (`!k d s m c (w:int).
        ~(d = 0) /\ coprime(m,d) /\ s divides d /\ d divides s EXP 2 /\
        &d * (&m + &s * w) = &c pow k
        ==> ?e. d = e EXP k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `d divides c EXP k` MP_TAC THENL
   [REWRITE_TAC[num_divides; int_divides; GSYM INT_OF_NUM_POW] THEN
    EXISTS_TAC `&m + &s * w:int` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[divides]] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` ASSUME_TAC) THEN
  SUBGOAL_THEN `&q:int = &m + &s * w` ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_RING
     `!k:int. ~(k = &0) /\ k * x = k * y ==> x = y`) THEN
    EXISTS_TAC `&d:int` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_MUL; INT_OF_NUM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d:num,q)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(q == m) (mod s)` MP_TAC THENL
     [ASM_REWRITE_TAC[num_congruent] THEN CONV_TAC INTEGER_RULE;
      MAP_EVERY UNDISCH_TAC
       [`coprime(m:num,d)`; `(s:num) divides d`; `d divides s EXP 2`] THEN
      REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE];
    MP_TAC(SPECL [`k:num`; `d:num`; `q:num`; `c:num`] COPRIME_POW) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let BEAL_BARLOW_KEY = prove
 (`!p a s c (x:int).
        prime p /\ ODD p /\ (x = &a \/ x = -- &a) /\ coprime(a,s) /\
        (x + &s) pow p - x pow p = &c pow p
        ==> ?e. s = e EXP p \/ p * s = e EXP p /\ p divides e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `?n. p = n + 2` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `p - 2` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `s = 0` THENL
   [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; EXP_ZERO; ADD_EQ_0; ARITH_EQ; DIVIDES_0];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `EVEN(n + 1)` ASSUME_TAC THENL
   [UNDISCH_TAC `ODD(n + 2)` THEN
    REWRITE_TAC[ODD_ADD; EVEN_ADD; ARITH; NOT_EVEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:int) pow (n + 1) = &(a EXP (n + 1))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[INT_POW_NEG; INT_OF_NUM_POW];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `x:int`; `&s:int`] BEAL_BARLOW_EXPAND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `t:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[INT_ARITH `(u + v) - u:int = v`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(n + 2) divides s` THENL
   [SUBGOAL_THEN `(&(n + 2):int) divides &2 * r` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_divides]) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; GSYM num_divides]] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (MP_TAC o MATCH_MP DIVIDES_LE) MP_TAC) THENL
     [REWRITE_TAC[ARITH_RULE `n + 2 <= 2 \/ 2 = 0 <=> n = 0`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `EVEN(0 + 1)` THEN
      REWRITE_TAC[ARITH];
      REWRITE_TAC[int_divides]] THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:int` SUBST_ALL_TAC) THEN
    MP_TAC(SPECL
     [`n + 2`; `(n + 2) * s`; `s:num`; `a EXP (n + 1)`; `c:num`; `r1:int`]
     BEAL_BARLOW_FACTOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0; ADD_EQ_0; ARITH_EQ] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
        MAP_EVERY UNDISCH_TAC [`coprime(a:num,s)`; `(n + 2) divides s`] THEN
        CONV_TAC NUMBER_RULE;
        CONV_TAC NUMBER_RULE;
        UNDISCH_TAC `(n + 2) divides s` THEN REWRITE_TAC[EXP_2] THEN
        CONV_TAC NUMBER_RULE;
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN EXISTS_TAC `e:num` THEN
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `n + 2` THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONV_TAC NUMBER_RULE];
    MP_TAC(SPECL
     [`n + 2`; `s:num`; `s:num`; `(n + 2) * a EXP (n + 1)`; `c:num`; `r:int`]
     BEAL_BARLOW_FACTOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LMUL; COPRIME_LEXP; GSYM INT_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ; EXP_2] THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN EXISTS_TAC `e:num` THEN
      ASM_REWRITE_TAC[]]]);;

let BEAL_BARLOW_ABEL = prove
 (`!p x y z.
        prime p /\ ODD p /\ coprime(x,y) /\ x EXP p + y EXP p = z EXP p
        ==> (?e. z - x = e EXP p \/ p * (z - x) = e EXP p /\ p divides e) /\
            (?e. z - y = e EXP p \/ p * (z - y) = e EXP p /\ p divides e) /\
            (?e. x + y = e EXP p \/ p * (x + y) = e EXP p /\ p divides e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `x <= z /\ y <= z` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:num`; `z:num`; `p:num`] EXP_MONO_LE) THEN
    MP_TAC(SPECL [`y:num`; `z:num`; `p:num`] EXP_MONO_LE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(x:num,z) /\ coprime(y:num,z)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `coprime(x EXP p,z EXP p) /\ coprime(y EXP p,z EXP p)`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      SUBGOAL_THEN `coprime(x EXP p,y EXP p)` MP_TAC THENL
       [ASM_REWRITE_TAC[COPRIME_EXP2]; CONV_TAC NUMBER_RULE];
      ASM_REWRITE_TAC[COPRIME_EXP2]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC BEAL_BARLOW_KEY THENL
   [MAP_EVERY EXISTS_TAC [`x:num`; `y:num`; `&x:int`];
    MAP_EVERY EXISTS_TAC [`y:num`; `x:num`; `&y:int`];
    MAP_EVERY EXISTS_TAC [`x:num`; `z:num`; `-- &x:int`]] THEN
  ASM_REWRITE_TAC[num_coprime] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `x + (z - x):int = z /\ --x + (x + y) = y`;
              INTEGER_RULE `(coprime(x:int,z - x) <=> coprime(x,z)) /\
                            (coprime(x:int,x + y) <=> coprime(x,y))`] THEN
  ASM_REWRITE_TAC[GSYM num_coprime; INT_POW_NEG; GSYM NOT_ODD] THEN
  REWRITE_TAC[INT_OF_NUM_POW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* From the relations to a finite list of triples.                           *)
(*                                                                           *)
(* BEAL_FERMAT_DIRECT_TRIPLE: u = z - x, v = z - y and w = x + y give        *)
(* 2 x = (w + v) - u, 2 y = (w + u) - v and 2 z = u + v + w, and these       *)
(* three numbers satisfy the equation when x, y, z do.                       *)
(* BEAL_FERMAT_DIRECT_VALUES: a positive number v below m^p and below        *)
(* p^(p-1) k^p that is a p-th power e^p, or p^(p-1) f^p (in the form         *)
(* p v = e^p with p dividing e), is i^p with 0 < i < m, or p^(p-1) j^p with  *)
(* 0 < j < k: it is in every list that has these numbers.                    *)
(* BEAL_FERMAT_DIRECT_LISTS: let 2^74 <= n^p (so z < n below the height      *)
(* 2^74), let the list l have these numbers for m^p >= n and the list l'     *)
(* for m'^p >= 2 n, both with p^(p-1) k^p >= 2 n, and let no triple u, v of  *)
(* l and w of l' give a solution; then there is no solution with x, y        *)
(* coprime and positive and z^p < 2^74.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_FERMAT_DIRECT_TRIPLE = prove
 (`!p u v w x y z.
        x < z /\ y < z /\ z - x = u /\ z - y = v /\ x + y = w /\
        x EXP p + y EXP p = z EXP p
        ==> ((w + v) - u) EXP p + ((w + u) - v) EXP p = (u + v + w) EXP p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(w + v) - u = 2 * x /\ (w + u) - v = 2 * y /\ u + v + w = 2 * z`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[MULT_EXP; GSYM LEFT_ADD_DISTRIB]]);;

let BEAL_FERMAT_DIRECT_VALUES = prove
 (`!p m k l v e.
        ~(p = 0) /\ 0 < v /\ v < m EXP p /\ v < p EXP (p - 1) * k EXP p /\
        (!i. 0 < i /\ i < m ==> MEM (i EXP p) l) /\
        (!j. 0 < j /\ j < k ==> MEM (p EXP (p - 1) * j EXP p) l) /\
        (v = e EXP p \/ p * v = e EXP p /\ p divides e)
        ==> MEM v l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC o
    check (is_disj o concl))
  THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`0 < e EXP p`; `e EXP p < m EXP p`] THEN
    ASM_REWRITE_TAC[EXP_LT_0; EXP_MONO_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `f:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `v = p EXP (p - 1) * f EXP p` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `p * v = (p * f) EXP p` THEN
    SUBGOAL_THEN `(p * f) EXP p = p * p EXP (p - 1) * f EXP p`
    SUBST1_TAC THENL
     [REWRITE_TAC[MULT_EXP; MULT_ASSOC; GSYM(CONJUNCT2 EXP)] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[EQ_MULT_LCANCEL]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`0 < p EXP (p - 1) * f EXP p`;
      `p EXP (p - 1) * f EXP p < p EXP (p - 1) * k EXP p`] THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL; EXP_MONO_LT; LT_MULT; EXP_LT_0] THEN
    ARITH_TAC]);;

let BEAL_FERMAT_DIRECT_LISTS = prove
 (`!p n m m' k l l'.
        prime p /\ ODD p /\ 2 EXP 74 <= n EXP p /\
        n <= m EXP p /\ 2 * n <= m' EXP p /\
        2 * n <= p EXP (p - 1) * k EXP p /\
        (!i. 0 < i /\ i < m ==> MEM (i EXP p) l) /\
        (!i. 0 < i /\ i < m' ==> MEM (i EXP p) l') /\
        (!j. 0 < j /\ j < k
             ==> MEM (p EXP (p - 1) * j EXP p) l /\
                 MEM (p EXP (p - 1) * j EXP p) l') /\
        ALL (\u. ALL (\v. ALL (\w.
               ~(((w + v) - u) EXP p + ((w + u) - v) EXP p =
                 (u + v + w) EXP p)) l') l) l
        ==> !x y z. coprime(x,y) /\ ~(x = 0) /\ ~(y = 0) /\
                    z EXP p < 2 EXP 74
                    ==> ~(x EXP p + y EXP p = z EXP p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `x < z /\ y < z /\ z < n` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:num`; `z:num`; `p:num`] EXP_MONO_LT) THEN
    MP_TAC(SPECL [`y:num`; `z:num`; `p:num`] EXP_MONO_LT) THEN
    MP_TAC(SPECL [`z:num`; `n:num`; `p:num`] EXP_MONO_LT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN `0 < x EXP p /\ 0 < y EXP p` MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_LT_0]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (z - x) l /\ MEM (z - y) l /\ MEM (x + y) l'`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `x:num`; `y:num`; `z:num`] BEAL_BARLOW_ABEL) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC MONO_AND THEN CONJ_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    MATCH_MP_TAC BEAL_FERMAT_DIRECT_VALUES THENL
     [MAP_EVERY EXISTS_TAC [`p:num`; `m:num`; `k:num`; `e:num`];
      MAP_EVERY EXISTS_TAC [`p:num`; `m:num`; `k:num`; `e:num`];
      MAP_EVERY EXISTS_TAC [`p:num`; `m':num`; `k:num`; `e:num`]] THEN
    ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z - x`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z - y`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x + y`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_FERMAT_DIRECT_TRIPLE THEN
  MAP_EVERY EXISTS_TAC [`x:num`; `y:num`; `z:num`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exponents 5 and 7: the lists and the evaluation.                      *)
(*                                                                           *)
(* p = 5: 2^74 <= 28527^5, so z < 28527. The differences are below 8^5 and   *)
(* below 5^4 3^5, the sum is below 2 * 28527 <= 9^5: nine values for a       *)
(* difference, ten for the sum, 810 triples.                                 *)
(* p = 7: 2^74 <= 1522^7, so z < 1522. The differences are below 3^7 and     *)
(* below 7^6, the sum is below 2 * 1522 <= 4^7: two values for a             *)
(* difference, three for the sum, 12 triples.                                *)
(* The hypotheses of BEAL_FERMAT_DIRECT_LISTS are closed formulas and are    *)
(* evaluated: the bounded quantifiers are expanded, the membership in the    *)
(* lists is decided, and for each triple the two sides of the equation are   *)
(* computed.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_FERMAT_DIRECT_5 = prove
 (`!x y z. coprime(x,y) /\ ~(x = 0) /\ ~(y = 0) /\ z EXP 5 < 2 EXP 74
           ==> ~(x EXP 5 + y EXP 5 = z EXP 5)`,
  MATCH_MP_TAC BEAL_FERMAT_DIRECT_LISTS THEN
  MAP_EVERY EXISTS_TAC
   [`28527`; `8`; `9`; `3`;
    `[1; 32; 243; 1024; 3125; 7776; 16807; 625; 20000]`;
    `[1; 32; 243; 1024; 3125; 7776; 16807; 32768; 625; 20000]`] THEN
  REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[ALL; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;

let BEAL_FERMAT_DIRECT_7 = prove
 (`!x y z. coprime(x,y) /\ ~(x = 0) /\ ~(y = 0) /\ z EXP 7 < 2 EXP 74
           ==> ~(x EXP 7 + y EXP 7 = z EXP 7)`,
  MATCH_MP_TAC BEAL_FERMAT_DIRECT_LISTS THEN
  MAP_EVERY EXISTS_TAC
   [`1522`; `3`; `4`; `1`; `[1; 128]`; `[1; 128; 2187]`] THEN
  REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[ALL; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The prime exponents from 11 on: z < 2^p <= p^(p-1), so the list of the    *)
(* values of a difference is [1]. BEAL_FERMAT_DIRECT_BOUNDED: all prime      *)
(* exponents from 5 on (a prime p with 5 <= p < 11 is 5 or 7).               *)
(* ------------------------------------------------------------------------- *)

let BEAL_FERMAT_DIRECT_LARGE = prove
 (`!p x y z. prime p /\ 11 <= p /\ coprime(x,y) /\ ~(x = 0) /\ ~(y = 0) /\
             z EXP p < 2 EXP 74
             ==> ~(x EXP p + y EXP p = z EXP p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x < z /\ y < z /\ z < 2 EXP p` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:num`; `z:num`; `p:num`] EXP_MONO_LT) THEN
    MP_TAC(SPECL [`y:num`; `z:num`; `p:num`] EXP_MONO_LT) THEN
    MP_TAC(SPECL [`z:num`; `2 EXP p`; `p:num`] EXP_MONO_LT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN
     `0 < x EXP p /\ 0 < y EXP p /\ 2 EXP 74 <= (2 EXP p) EXP p`
    MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_LT_0; EXP_EXP; LE_EXP; ARITH_EQ] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `11 * 11` THEN
      ASM_SIMP_TAC[LE_MULT2] THEN ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP p <= p EXP (p - 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(2 EXP 2) EXP (p - 1)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXP_EXP; LE_EXP; ARITH_EQ] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (z - x) [1] /\ MEM (z - y) [1]` MP_TAC THENL
   [MP_TAC(SPECL [`p:num`; `x:num`; `y:num`; `z:num`] BEAL_BARLOW_ABEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC(CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))) THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN
    DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    MATCH_MP_TAC BEAL_FERMAT_DIRECT_VALUES THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `2`; `1`; `e:num`] THEN
    ASM_REWRITE_TAC[EXP_ONE; MULT_CLAUSES; MEM] THEN
    REWRITE_TAC[ARITH_RULE `0 < i /\ i < 2 <=> i = 1`;
                ARITH_RULE `~(0 < j /\ j < 1)`] THEN
    SIMP_TAC[EXP_ONE] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MEM] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `x = 1 /\ y = 1 /\ z = 2` MP_TAC THENL
   [SUBGOAL_THEN `y:num = x` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `coprime(x:num,x)` THEN REWRITE_TAC[COPRIME_REFL] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)] THEN
  MP_TAC(SPECL [`2`; `11`; `p:num`] LE_EXP) THEN
  UNDISCH_TAC `1 EXP p + 1 EXP p = 2 EXP p` THEN
  ASM_REWRITE_TAC[EXP_ONE; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let BEAL_FERMAT_DIRECT_BOUNDED = prove
 (`!p x y z. prime p /\ 5 <= p /\ coprime(x,y) /\ ~(x = 0) /\ ~(y = 0) /\
             z EXP p < 2 EXP 74
             ==> ~(x EXP p + y EXP p = z EXP p)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `11 <= p` THENL
   [STRIP_TAC THEN MATCH_MP_TAC BEAL_FERMAT_DIRECT_LARGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `p = 5 \/ p = 7` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [MAP_EVERY UNDISCH_TAC [`prime p`; `5 <= p`; `~(11 <= p)`] THEN
    REWRITE_TAC[NOT_LE] THEN SPEC_TAC(`p:num`,`p:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC BEAL_FERMAT_DIRECT_5 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_FERMAT_DIRECT_7 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The height bound: for x, y coprime and positive and an exponent from 4    *)
(* on, z^p, x^p, y^p is a primitive sum of 4-full numbers.                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_FERMAT_DIRECT_HEIGHT = prove
 (`!p x y z. 4 <= p /\ coprime(x,y) /\ ~(x = 0) /\ ~(y = 0) /\
             x EXP p + y EXP p = z EXP p
             ==> z EXP p < 2 EXP 74`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`z EXP p`; `x EXP p`; `y EXP p`]
    (CONJUNCT1 BEAL_CYCLIC_RATIONAL_BOUNDS)) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[MAX] THEN ARITH_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[EXP_ZERO; ADD_EQ_0; EXP_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_FULL_POW_LE; beal_primitive_sum; LT_NZ; EXP_EQ_0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(x EXP p,y EXP p)` MP_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_EXP2]; CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Odd prime exponents: 3 is FLT3; from 5 on x and y are divided by their    *)
(* greatest common divisor g, and g divides z since g^p divides z^p.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_FERMAT_DIRECT_PRIME = prove
 (`!p x y z. prime p /\ 3 <= p /\ ~(x = 0) /\ ~(y = 0)
             ==> ~(x EXP p + y EXP p = z EXP p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `p = 3` THENL
   [MP_TAC(SPECL [`x:num`; `y:num`; `z:num`] FLT3) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `5 <= p` ASSUME_TAC THENL
   [ASM_CASES_TAC `p = 4` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `y:num`] GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(x:num,y)`,`g:num`) THEN GEN_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(b = 0) /\ ~(g = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(a * g = 0)`; `~(b * g = 0)`] THEN
    REWRITE_TAC[MULT_EQ_0] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `g divides z` MP_TAC THENL
   [MATCH_MP_TAC DIVIDES_EXP2_REV THEN EXISTS_TAC `p:num` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[MULT_EXP] THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[divides]] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `a EXP p + b EXP p = c EXP p` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[MULT_EXP] THEN
    SUBGOAL_THEN `~(g EXP p = 0)` MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_EQ_0]; CONV_TAC NUM_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `c:num`]
    BEAL_FERMAT_DIRECT_BOUNDED) THEN
  MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `c:num`]
    BEAL_FERMAT_DIRECT_HEIGHT) THEN
  ASM_SIMP_TAC[ARITH_RULE `5 <= p ==> 4 <= p`]);;

(* ------------------------------------------------------------------------- *)
(* All exponents from 3 on. n = 2^k m with m odd: if m = 1 then k >= 2 and   *)
(* 4 divides n; otherwise a prime divisor of m is odd and divides n.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_FERMAT_DIRECT_DIVISOR = prove
 (`!n. 3 <= n ==> ?d. d divides n /\ (d = 4 \/ prime d /\ 3 <= d)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` EVEN_ODD_DECOMPOSITION) THEN
  ASM_SIMP_TAC[ARITH_RULE `3 <= n ==> ~(n = 0)`; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  ASM_CASES_TAC `m = 1` THENL
   [EXISTS_TAC `4` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 <= k` MP_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      UNDISCH_TAC `3 <= 2 EXP k * m` THEN
      SUBGOAL_THEN `k = 0 \/ k = 1` (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[LE_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
      REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC NUMBER_RULE];
    FIRST_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o
      MATCH_MP PRIME_FACTOR) THEN
    EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[DIVIDES_LMUL] THEN DISJ2_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    ASM_CASES_TAC `q = 2` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `q divides m` THEN
    ASM_REWRITE_TAC[DIVIDES_2; GSYM NOT_ODD]]);;

let BEAL_FERMAT_DIRECT = prove
 (`!n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
             ==> ~(x EXP n + y EXP n = z EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_FERMAT_DIRECT_DIVISOR) THEN
  REWRITE_TAC[divides; LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM EXP_EXP] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPECL [`x EXP m`; `y EXP m`; `z EXP m`] FLT4) THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    MATCH_MP_TAC BEAL_FERMAT_DIRECT_PRIME THEN
    ASM_REWRITE_TAC[EXP_EQ_0]]);;
