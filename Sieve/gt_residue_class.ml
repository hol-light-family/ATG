(* ========================================================================= *)
(* The Green-Tao theorem in a residue class: for coprime a and q, q > 0,     *)
(* the primes congruent to a modulo q contain arithmetic progressions of     *)
(* every length, with all terms beyond any given bound.                      *)
(*   GREEN_TAO_RESIDUE_CLASS:                                                *)
(*     !a q k n0. coprime(a,q) /\ ~(q = 0)                                   *)
(*                ==> ?b d. 0 < d /\                                         *)
(*                          !j. j < k                                        *)
(*                              ==> prime(b + j * d) /\                      *)
(*                                  (b + j * d == a) (mod q) /\              *)
(*                                  n0 < b + j * d                           *)
(*   GREEN_TAO_CLASS_17_MOD_56: the same for the class 17 modulo 56,         *)
(*   written as the primes that are 1 modulo 8 and 3 modulo 7                *)
(*   (GTRC_CONG_17_MOD_56).                                                  *)
(* The primes of the class have relative density 1 / phi(q) in the primes:   *)
(*   GTRC_PRIMES_RATIO: pi(n;q,a) / pi(n) ---> 1 / phi(q),                   *)
(*   PRIMES_RESIDUE_CLASS_DENSITY: there are delta > 0 and X0 such that      *)
(*   delta pi(X) <= pi(X;q,a) for all X >= X0 (GTRC_PRIMES_DENSITY: every    *)
(*   delta < 1 / phi(q) has such an X0),                                     *)
(* and the theorem of Green and Tao for sets of primes of positive relative  *)
(* upper density applies (GREEN_TAO_DENSE, gt_green_tao.ml).                 *)
(*                                                                           *)
(* * GTRC_PRIMES_RATIO is the quotient of the prime number theorem for       *)
(*   arithmetic progressions (PNT_AP, pnt_ap.ml) by the prime number         *)
(*   theorem (PNT, 100/pnt.ml).                                              *)
(* * GTRC_DENSITY_DIFF_FINITE: a set A of primes with                        *)
(*   |A INTER [0, X]| >= delta pi(X) for arbitrarily large X keeps this      *)
(*   property, with delta / 2, when a finite set B is removed: pi(X) is      *)
(*   unbounded (GTRC_PRIMES_UNBOUNDED, from PRIMES_INFINITE), so that        *)
(*   |B| <= (delta / 2) pi(X) for all large X.                               *)
(* * GTRC_GREEN_TAO_DENSE_BEYOND: hence such a set A contains, for every k   *)
(*   and n0, a k-term progression all of whose terms are greater than n0     *)
(*   (GREEN_TAO_DENSE for A minus [0, n0]).                                  *)
(*                                                                           *)
(* B. Green and T. Tao, "The primes contain arbitrarily long arithmetic      *)
(* progressions", Ann. of Math. 167 (2008), Theorem 1.2; C.-J. de la Vallee  *)
(* Poussin, "Recherches analytiques sur la theorie des nombres premiers"     *)
(* (1896), for the prime number theorem in arithmetic progressions.          *)
(* ========================================================================= *)

needs "Sieve/gt_green_tao.ml";;
needs "Sieve/pnt_ap.ml";;

prioritize_num(); prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The counting function of an infinite set of numbers is unbounded.         *)
(* ------------------------------------------------------------------------- *)

let GTRC_CARD_UNBOUNDED = prove
 (`!s:num->bool.
        INFINITE s
        ==> !m. ?N. !n. N <= n ==> m <= CARD {x | x IN s /\ x <= n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `s:num->bool`] CHOOSE_SUBSET_STRONG) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INFINITE]; REWRITE_TAC[HAS_SIZE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC CARD_SUBSET THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SUBSET; LE_TRANS];
    MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LE]]);;

let GTRC_PRIMES_UNBOUNDED = prove
 (`!m. ?N. !n. N <= n ==> m <= CARD {p | prime p /\ p <= n}`,
  MP_TAC(MATCH_MP GTRC_CARD_UNBOUNDED PRIMES_INFINITE) THEN
  REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The relative density of a residue class in the primes.                    *)
(* ------------------------------------------------------------------------- *)

let GTRC_PRIMES_RATIO = prove
 (`!a q. coprime(a,q) /\ ~(q = 0)
         ==> ((\n. &(CARD {p | prime p /\ (p == a) (mod q) /\ p <= n}) /
                   &(CARD {p | prime p /\ p <= n}))
              ---> inv(&(phi q))) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. {p | prime p /\ (p == a) (mod q) /\ p <= n} =
        {p | prime p /\ p <= n /\ (p == a) (mod q)}`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\n. &(CARD {p | prime p /\ p <= n /\ (p == a) (mod q)}) /
         (&n / log(&n))`;
    `\n. &(CARD {p | prime p /\ p <= n}) / (&n / log(&n))`;
    `inv(&(phi q))`; `&1:real`] REALLIM_DIV) THEN
  ASM_SIMP_TAC[PNT_AP; PNT; LE_1; REAL_DIV_1; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (&n:real) /\ &0 < log(&n)` MP_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC LOG_POS_LT] THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

let GTRC_PRIMES_DENSITY = prove
 (`!a q delta:real.
        coprime(a,q) /\ ~(q = 0) /\ delta < inv(&(phi q))
        ==> ?X0. !X. X0 <= X
                     ==> delta * &(CARD {p | prime p /\ p <= X}) <=
                         &(CARD {p | prime p /\ (p == a) (mod q) /\
                                     p <= X})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GTRC_PRIMES_RATIO) THEN
  ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(&(phi q)) - delta:real`) THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ]);;

let PRIMES_RESIDUE_CLASS_DENSITY = prove
 (`!a q. coprime(a,q) /\ ~(q = 0)
         ==> ?delta:real X0.
                &0 < delta /\
                !X. X0 <= X
                    ==> delta * &(CARD {p | prime p /\ p <= X}) <=
                        &(CARD {p | prime p /\ (p == a) (mod q) /\
                                    p <= X})`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `inv(&2 * &(phi q))` THEN
  MP_TAC(SPEC `q:num` PHI_LOWERBOUND_1_STRONG) THEN ASM_SIMP_TAC[LE_1] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; REAL_LT_INV_EQ] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC GTRC_PRIMES_DENSITY THEN ASM_SMT_TAC[REAL_LT_INV2]);;

(* ------------------------------------------------------------------------- *)
(* Positive upper relative density survives the removal of a finite set, so  *)
(* the progressions of GREEN_TAO_DENSE can be found beyond any bound.        *)
(* ------------------------------------------------------------------------- *)

let GTRC_DENSITY_DIFF_FINITE = prove
 (`!A B:num->bool.
        FINITE B /\
        (?delta:real.
            &0 < delta /\
            !X0. ?X. X0 <= X /\
                     delta * &(CARD {p | prime p /\ p <= X}) <=
                     &(CARD {p | p IN A /\ p <= X}))
        ==> ?delta:real.
               &0 < delta /\
               !X0. ?X. X0 <= X /\
                        delta * &(CARD {p | prime p /\ p <= X}) <=
                        &(CARD {p | p IN A DIFF B /\ p <= X})`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `delta / &2` THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN X_GEN_TAC `X0:num` THEN
  X_CHOOSE_TAC `M:num`
   (SPEC `(&2 * &(CARD(B:num->bool))) / delta` REAL_ARCH_SIMPLE) THEN
  X_CHOOSE_TAC `N:num` (SPEC `M:num` GTRC_PRIMES_UNBOUNDED) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `X:num` STRIP_ASSUME_TAC o
    SPEC `X0 + N:num`) THEN
  EXISTS_TAC `X:num` THEN CONJ_TAC THENL
   [UNDISCH_TAC `(X0:num) + N <= X` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:num`) THEN ANTS_TAC THENL
   [UNDISCH_TAC `(X0:num) + N <= X` THEN ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE])] THEN
  SUBGOAL_THEN
   `CARD {p:num | p IN A /\ p <= X} <=
    CARD {p:num | p IN A DIFF B /\ p <= X} + CARD(B:num->bool)`
  MP_TAC THENL
   [SUBGOAL_THEN `FINITE {p:num | p IN A DIFF B /\ p <= X}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LE];
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS `CARD({p:num | p IN A DIFF B /\ p <= X} UNION B)` THEN
    ASM_SMT_TAC[CARD_UNION_LE; CARD_SUBSET; FINITE_UNION];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_OF_NUM_LE] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_OF_NUM_ADD]] THEN
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LDIV_EQ]);;

let GTRC_GREEN_TAO_DENSE_BEYOND = prove
 (`!A k n0.
        A SUBSET {p | prime p} /\
        (?delta:real.
            &0 < delta /\
            !X0. ?X. X0 <= X /\
                     delta * &(CARD {p | prime p /\ p <= X}) <=
                     &(CARD {p | p IN A /\ p <= X}))
        ==> ?a d. 0 < d /\
                  !j. j < k ==> a + j * d IN A /\ n0 < a + j * d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `{p:num | p <= n0}` o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT] GTRC_DENSITY_DIFF_FINITE)) THEN
  REWRITE_TAC[FINITE_NUMSEG_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`A DIFF {p:num | p <= n0}`; `k:num`] GREEN_TAO_DENSE) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_ELIM_THM; NOT_LE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Green-Tao theorem in a residue class.                                 *)
(* ------------------------------------------------------------------------- *)

let GREEN_TAO_RESIDUE_CLASS = prove
 (`!a q k n0.
        coprime(a,q) /\ ~(q = 0)
        ==> ?b d. 0 < d /\
                  !j. j < k
                      ==> prime(b + j * d) /\ (b + j * d == a) (mod q) /\
                          n0 < b + j * d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`{p | prime p /\ (p == a) (mod q)}`; `k:num`; `n0:num`]
    GTRC_GREEN_TAO_DENSE_BEYOND) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL PRIMES_RESIDUE_CLASS_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The class 17 modulo 56: the primes that are 1 modulo 8 and 3 modulo 7.    *)
(* ------------------------------------------------------------------------- *)

let GTRC_CONG_17_MOD_56 = prove
 (`!n. (n == 17) (mod 56) <=> (n == 1) (mod 8) /\ (n == 3) (mod 7)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`8`; `7`; `n:num`; `17`] CONG_CHINESE_EQ) THEN
  CONV_TAC(LAND_CONV(LAND_CONV COPRIME_CONV)) THEN
  ASM_SMT_TAC[CONG]);;

let GREEN_TAO_CLASS_17_MOD_56 = prove
 (`!k n0. ?b d. 0 < d /\
                !j. j < k
                    ==> prime(b + j * d) /\ n0 < b + j * d /\
                        (b + j * d == 1) (mod 8) /\
                        (b + j * d == 3) (mod 7)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`17`; `56`; `k:num`; `n0:num`] GREEN_TAO_RESIDUE_CLASS) THEN
  ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV COPRIME_CONV) THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[GTRC_CONG_17_MOD_56]);;
