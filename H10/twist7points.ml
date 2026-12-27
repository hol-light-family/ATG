(* ========================================================================= *)
(* Hilbert's tenth problem over Q: rational points on two twists of the      *)
(* congruent number curve, from the genus criterion for congruent numbers    *)
(* D = 7 (mod 8).                                                            *)
(*                                                                           *)
(* This file proves the rational-point assertion of Theorem 2.3 of           *)
(* M. Bhargava and A. Burungale, "A Diophantine definition of Z in Q"        *)
(* (arXiv 2611.16130), from the genus criterion of Y. Tian, X. Yuan and      *)
(* S. Zhang, "Genus periods, genus points and congruent number problem",     *)
(* Asian J. Math. 21 (2017), for squarefree D = 7 (mod 8). The criterion is  *)
(* a theorem, TYZ7_GENUS_CRITERION of Congruent/comparison.ml, which this    *)
(* file needs for it. By Redei's theorem it takes Redei's matrix form        *)
(* (TYZ7_REDEI_CRITERION), and the points are derived from that form:        *)
(*                                                                           *)
(*   CONGRUENT_TWIST_POINTS                                                  *)
(*   |- !j k. squarefree j /\ squarefree k /\ coprime(j,k) /\                *)
(*            (j == 7) (mod 8) /\ (k == 1) (mod 8) /\                        *)
(*            (!p. prime p /\ p divides j ==> ?x. (x EXP 2 == k) (mod p)) /\ *)
(*            (!p. prime p /\ p divides k ==> ?x. (x EXP 2 == j) (mod p))    *)
(*            ==> ?n x1 y1 r1 x2 y2 r2.                                      *)
(*                  0 < n /\                                                 *)
(*                  rational x1 /\ rational y1 /\ rational r1 /\             *)
(*                  rational x2 /\ rational y2 /\ rational r2 /\             *)
(*                  y1 pow 2 = x1 pow 3 - &n pow 2 * x1 /\ ~(y1 = &0) /\     *)
(*                  x1 = &j * r1 pow 2 /\                                    *)
(*                  y2 pow 2 = x2 pow 3 - (&n * &k) pow 2 * x2 /\            *)
(*                  ~(y2 = &0) /\ x2 = &j * r2 pow 2                         *)
(*                                                                           *)
(* Let j = 7 and k = 1 modulo 8 be coprime and squarefree, each a square     *)
(* modulo every prime dividing the other, and let J and K be their sets of   *)
(* prime divisors. Choose c in J and a setup bb_setup J K c p0 l             *)
(* (BB_SETUP_EXISTS of H10/twiststars.ml): a prime l q = 1 (mod 8) for       *)
(* every q in J - c and every q in K, and a prime p0 = 3 (mod 8), with       *)
(* prescribed Legendre symbols. Choose a further prime r = 3 (mod 8) that    *)
(* is a quadratic residue modulo p0, modulo every l q and modulo every       *)
(* prime of J and of K (BBT_PRIME_EXISTS). Let n be the product of r, of     *)
(* the primes of J, of p0 and of all the l q. Then n = 7 (mod 8), n k is     *)
(* squarefree, and for D = n and for D = n k (TYZ7_TWIST_CONSTRUCTION):      *)
(*                                                                           *)
(* - the sum of the genus criterion for D is odd (BB7_GENUS_SUM_ODD of       *)
(*   H10/twist7genus.ml), so that D is a congruent number by the criterion;  *)
(* - every nonzero solution (U,V) of the 2-descent system monsky_cong on     *)
(*   the primes of D has U = J (BB7_DESCENT_LINE of H10/twist7stars.ml), so  *)
(*   that the product of U is j.                                             *)
(*                                                                           *)
(* By the 2-descent on y^2 = x^3 - D^2 x (CONG_POINT_IN_CLASS of             *)
(* Elliptic/congmonsky.ml) the curve then has a rational point with y        *)
(* nonzero and x in j times the squares.                                     *)
(*                                                                           *)
(* BBT_SETUP_NUMBER has the facts on n: n k is squarefree, n = 7 (mod 8),    *)
(* and the prime divisors of n and of n k are r together with the sets       *)
(* bb_qset J {} K c p0 l and bb_qset J K K c p0 l.                           *)
(* ========================================================================= *)

needs "H10/inputs.ml";;
needs "Elliptic/congmonsky.ml";;
needs "Elliptic/monskycon.ml";;
needs "Elliptic/tyzgenus.ml";;
needs "Elliptic/tyzgenus7.ml";;
needs "H10/twiststars.ml";;
needs "H10/twistpoints.ml";;
needs "H10/twist7stars.ml";;
needs "H10/twist7genus.ml";;
needs "Congruent/comparison.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Residues modulo 8.                                                        *)
(* ------------------------------------------------------------------------- *)

let BBT_CONG8_7 = prove
 (`!r n:num. (r == 3) (mod 8) /\ (n == 5) (mod 8)
             ==> (r * n == 7) (mod 8)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `3 * 5` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV]);;

let BBT_CONG8_7_MUL = prove
 (`!n k:num. (n == 7) (mod 8) /\ (k == 1) (mod 8)
             ==> (n * k == 7) (mod 8)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `7 * 1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The additional prime: r = 3 (mod 8), outside the setup, and a quadratic   *)
(* residue modulo each of its primes, the primes of K included. It exists    *)
(* by Dirichlet's theorem with the Chinese remainder theorem                 *)
(* (REALIZE_LEGBITS_MOD8).                                                   *)
(* ------------------------------------------------------------------------- *)

let BBT_PRIME_EXISTS = prove
 (`!J K c p0 l.
        bb_setup J K c p0 l
        ==> ?r. prime r /\ (r == 3) (mod 8) /\
                ~(r IN bb_qset J K K c p0 l) /\
                (!q. q IN bb_qset J K K c p0 l ==> ~legbit q (&r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`bb_qset J K K c p0 l`; `\q:num. F`; `3`; `0`]
    REALIZE_LEGBITS_MOD8) THEN
  ASM_SMT_TAC[BB_QSET_PRIMES]);;

(* ------------------------------------------------------------------------- *)
(* The number n of a setup and such a prime r: the product of r, of the      *)
(* primes of J, of p0 and of the inserted primes, that is r times the        *)
(* number of TZG_SETUP_NUMBER. The primes of n are r and bb_qset J {} K c    *)
(* p0 l, those of n k, k the product of K, are r and bb_qset J K K c p0 l.   *)
(* The residue of n modulo 8 is 3 * 5.                                       *)
(* ------------------------------------------------------------------------- *)

let BBT_SETUP_NUMBER = prove
 (`!J K c p0 l r.
        bb_setup J K c p0 l /\ prime r /\ (r == 3) (mod 8) /\
        ~(r IN bb_qset J K K c p0 l)
        ==> squarefree(nproduct (r INSERT bb_qset J {} K c p0 l) (\q. q) *
                       nproduct K (\q. q)) /\
            (nproduct (r INSERT bb_qset J {} K c p0 l) (\q. q) == 7)
            (mod 8) /\
            {p | prime p /\
                 p divides
                 nproduct (r INSERT bb_qset J {} K c p0 l) (\q. q)} =
            r INSERT bb_qset J {} K c p0 l /\
            {p | prime p /\
                 p divides
                 nproduct (r INSERT bb_qset J {} K c p0 l) (\q. q) *
                 nproduct K (\q. q)} =
            r INSERT bb_qset J K K c p0 l /\
            nproduct (r INSERT bb_qset J K K c p0 l) (\q. q) =
            nproduct (r INSERT bb_qset J {} K c p0 l) (\q. q) *
            nproduct K (\q. q) /\
            bb_qset J {} K c p0 l SUBSET bb_qset J K K c p0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `{}:num->bool`; `c:num`;
                `p0:num`; `l:num->num`] BB_QSET_PRIMES) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TZG_SETUP_NUMBER) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN `bb_qset J {} K c p0 l SUBSET bb_qset J K K c p0 l`
  ASSUME_TAC THENL [REWRITE_TAC[bb_qset] THEN SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[SNC_PRIME_SUPPORT; FINITE_INSERT; NPRODUCT_CLAUSES;
    BB_QSET_PRIMES; BBT_CONG8_7]);;

(* ------------------------------------------------------------------------- *)
(* The construction of n. The sets J and K of the primes of j and k satisfy  *)
(* the conditions of BB_SETUP_EXISTS: they are disjoint sets of odd primes   *)
(* with products j and k, J is not empty, and k is a square modulo the       *)
(* primes of J, j modulo those of K. For D = n the leaves of the second      *)
(* star are absent (K' = {}), for D = n k they are present (K' = K); the     *)
(* prime r is a residue modulo the primes of both sets.                      *)
(* ------------------------------------------------------------------------- *)

let TYZ7_TWIST_CONSTRUCTION = prove
 (`!j k. squarefree j /\ squarefree k /\ coprime(j,k) /\
         (j == 7) (mod 8) /\ (k == 1) (mod 8) /\
         (!p. prime p /\ p divides j ==> ?x. (x EXP 2 == k) (mod p)) /\
         (!p. prime p /\ p divides k ==> ?x. (x EXP 2 == j) (mod p))
         ==> ?n. squarefree(n * k) /\ (n == 7) (mod 8) /\
                 !D. D = n \/ D = n * k
                     ==> ODD(tyz7_genus_sum
                              (\d. if redei_odd d then 1 else 0) D) /\
                         !U V. monsky_cong
                                 {p | prime p /\ p divides D} U V /\
                               ~(U = {} /\ V = {})
                               ==> nproduct U (\p. p) = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD j /\ ODD k /\ ~(j = 1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TZG_CONG8_ODD; TZG_CONG8_GT1];
    ALL_TAC] THEN
  MP_TAC(SPEC `j:num` SQUAREFREE_EXPAND) THEN
  MP_TAC(SPEC `k:num` SQUAREFREE_EXPAND) THEN
  MP_TAC(SPEC `j:num` TZG_ODD_PRIMES) THEN
  MP_TAC(SPEC `k:num` TZG_ODD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `DISJOINT {p | prime p /\ p divides j} {p | prime p /\ p divides k} /\
    (?c. c IN {p | prime p /\ p divides j}) /\
    (!p. p IN {p | prime p /\ p divides j} ==> ~legbit p (&k)) /\
    (!p. p IN {p | prime p /\ p divides k} ==> ~legbit p (&j))`
  MP_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; SET_RULE
     `DISJOINT {x | P x} {x | Q x} <=> !x:num. ~(P x /\ Q x)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[coprime; PRIME_1];
      ASM_MESON_TAC[PRIME_FACTOR];
      ASM_SIMP_TAC[LEGBIT_PRIME; GSYM INT_OF_NUM_POWER_RESIDUE];
      ASM_SIMP_TAC[LEGBIT_PRIME; GSYM INT_OF_NUM_POWER_RESIDUE]];
    ALL_TAC] THEN
  ABBREV_TAC `J = {p | prime p /\ p divides j}` THEN
  ABBREV_TAC `K = {p | prime p /\ p divides k}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `c:num`) STRIP_ASSUME_TAC)) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BB_SETUP_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FORALL_IN_UNION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:num` (X_CHOOSE_THEN `l:num->num`
    ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC o
    MATCH_MP BBT_PRIME_EXISTS) THEN
  MP_TAC(SPEC_ALL BBT_SETUP_NUMBER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = nproduct (r INSERT bb_qset J {} K c p0 l) (\q. q)` THEN
  STRIP_TAC THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `D:num` THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SMT_TAC[BB7_GENUS_SUM_ODD; BB7_DESCENT_LINE]);;

(* ------------------------------------------------------------------------- *)
(* The criterion in Redei's matrix form: by Redei's theorem the two sums of  *)
(* a squarefree D = 7 (mod 8) have the same parity (TYZ7_GENUS_SUM_REDEI).   *)
(* ------------------------------------------------------------------------- *)

let TYZ7_REDEI_CRITERION = prove
 (`!D. squarefree D /\ (D == 7) (mod 8) /\
       ODD(tyz7_genus_sum (\d. if redei_odd d then 1 else 0) D)
       ==> congruent_number(&D)`,
  ASM_SMT_TAC[TYZ7_GENUS_CRITERION; TYZ7_GENUS_SUM_REDEI]);;

(* ------------------------------------------------------------------------- *)
(* The rational points. Both n and n k are squarefree and 7 modulo 8 with    *)
(* an odd sum, hence congruent numbers by the criterion, and the 2-descent   *)
(* puts a point with x in j times the squares on each of the two curves.     *)
(* ------------------------------------------------------------------------- *)

let CONGRUENT_TWIST_POINTS = prove
 (`!j k. squarefree j /\ squarefree k /\ coprime(j,k) /\
       (j == 7) (mod 8) /\ (k == 1) (mod 8) /\
       (!p. prime p /\ p divides j ==> ?x. (x EXP 2 == k) (mod p)) /\
       (!p. prime p /\ p divides k ==> ?x. (x EXP 2 == j) (mod p))
       ==> ?n x1 y1 r1 x2 y2 r2.
             0 < n /\
             rational x1 /\ rational y1 /\ rational r1 /\
             rational x2 /\ rational y2 /\ rational r2 /\
             y1 pow 2 = x1 pow 3 - &n pow 2 * x1 /\ ~(y1 = &0) /\
             x1 = &j * r1 pow 2 /\
             y2 pow 2 = x2 pow 3 - (&n * &k) pow 2 * x2 /\
             ~(y2 = &0) /\ x2 = &j * r2 pow 2`,
  LABEL_TAC "crit" TYZ7_REDEI_CRITERION THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TYZ7_TWIST_CONSTRUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `n * k:num` th) THEN MP_TAC(SPEC `n:num` th)) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n * k:num`; `j:num`] CONG_POINT_IN_CLASS) THEN
  MP_TAC(SPECL [`n:num`; `j:num`] CONG_POINT_IN_CLASS) THEN
  ASM_SMT_TAC[REAL_OF_NUM_MUL; TZG_CONG8_ODD;
    BBT_CONG8_7_MUL; SQUAREFREE_MUL]);;
