(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the number of a setup of two stars of     *)
(* primes, which H10/twist7points.ml uses for the rational points on two     *)
(* twists of the congruent number curve.                                     *)
(*                                                                           *)
(* Let j = 7 and k = 1 modulo 8 be coprime and squarefree, each a square     *)
(* modulo every prime dividing the other, and let J and K be their sets of   *)
(* prime divisors. A setup bb_setup J K c p0 l (Elliptic/tyzgenus.ml;        *)
(* BB_SETUP_EXISTS of H10/twiststars.ml) is a c in J, a prime                *)
(* l q = 1 (mod 8) for every q in J - c and every q in K, and a prime        *)
(* p0 = 3 (mod 8), with prescribed Legendre symbols. Let n be the product of *)
(* the primes of J, of p0 and of all the l q.                                *)
(*                                                                           *)
(* TZG_SETUP_NUMBER has the facts on n: n k is squarefree, n = 5 (mod 8),    *)
(* and the prime divisors of n and of n k are the sets bb_qset J {} K c p0 l *)
(* and bb_qset J K K c p0 l.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 6 theorems of this file are kept.    *)

needs "H10/inputs.ml";;
needs "Elliptic/congmonsky.ml";;
needs "Elliptic/tyzgenus.ml";;
needs "H10/twiststars.ml";;
needs "H10/twistgenus.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Residues modulo 8.                                                        *)
(* ------------------------------------------------------------------------- *)

let TZG_CONG8_ODD = prove
 (`!n a. (n == a) (mod 8) /\ ODD a ==> ODD n /\ ~(n = 0)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[ODD] `(p ==> ODD n) ==> p ==> ODD n /\ ~(n = 0)`) THEN
  REWRITE_TAC[ODD_MOD; CONG] THEN
  MP_TAC(SPECL [`n:num`; `2`; `4`] MOD_MOD) THEN
  MP_TAC(SPECL [`a:num`; `2`; `4`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let TZG_CONG8_5 = prove
 (`!a b c. (a == 7) (mod 8) /\ (b == 3) (mod 8) /\ (c == 1) (mod 8)
           ==> (a * b * c == 5) (mod 8)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `7 * 3 * 1` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[]);
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The number n of a setup: the product of the primes of J, of p0 and of the *)
(* inserted primes. The primes of n are bb_qset J {} K c p0 l and those of   *)
(* n k, k the product of K, are bb_qset J K K c p0 l, the disjoint union of  *)
(* the former set and K. The residue of n modulo 8 is 7 * 3 * 1.             *)
(* ------------------------------------------------------------------------- *)

let TZG_SETUP_NUMBER = prove
 (`!J K c p0 l.
        bb_setup J K c p0 l
        ==> squarefree(nproduct (bb_qset J {} K c p0 l) (\q. q) *
                       nproduct K (\q. q)) /\
            (nproduct (bb_qset J {} K c p0 l) (\q. q) == 5) (mod 8) /\
            {p | prime p /\
                 p divides nproduct (bb_qset J {} K c p0 l) (\q. q)} =
            bb_qset J {} K c p0 l /\
            {p | prime p /\
                 p divides nproduct (bb_qset J {} K c p0 l) (\q. q) *
                           nproduct K (\q. q)} =
            bb_qset J K K c p0 l /\
            nproduct (bb_qset J K K c p0 l) (\q. q) =
            nproduct (bb_qset J {} K c p0 l) (\q. q) * nproduct K (\q. q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `{}:num->bool`; `c:num`;
                `p0:num`; `l:num->num`] BB_QSET_PRIMES) THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K:num->bool`; `c:num`;
                `p0:num`; `l:num->num`] BB_QSET_PRIMES) THEN
  ASM_REWRITE_TAC[EMPTY_SUBSET; SUBSET_REFL] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [bb_setup]) THEN
  SUBGOAL_THEN
   `(nproduct (bb_qset J {} K c p0 l) (\q. q) == 5) (mod 8)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `DISJOINT J ({p0} UNION IMAGE (l:num->num) ((J DELETE c) UNION K)) /\
      DISJOINT {p0} (IMAGE (l:num->num) ((J DELETE c) UNION K))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(p0 IN J UNION K UNION IMAGE (l:num->num) ((J DELETE c) UNION K))`;
        `!q. q IN (J DELETE c) UNION K
             ==> prime(l q) /\ (l q == 1) (mod 8) /\ ~(l q IN J UNION K)`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[bb_qset; UNION_EMPTY; NPRODUCT_UNION; FINITE_UNION;
      FINITE_IMAGE; FINITE_DELETE; FINITE_SING; NPRODUCT_SING; TZG_CONG8_5;
      SNC_NPRODUCT_CONG1; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nproduct (bb_qset J K K c p0 l) (\q. q) =
    nproduct (bb_qset J {} K c p0 l) (\q. q) * nproduct K (\q. q)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `bb_qset J K K c p0 l = bb_qset J {} K c p0 l UNION K`
    SUBST1_TAC THENL [REWRITE_TAC[bb_qset] THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NPRODUCT_UNION THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`DISJOINT (J:num->bool) K`;
      `~(p0 IN J UNION K UNION IMAGE (l:num->num) ((J DELETE c) UNION K))`;
      `!q. q IN (J DELETE c) UNION K
           ==> prime(l q) /\ (l q == 1) (mod 8) /\ ~(l q IN J UNION K)`] THEN
    REWRITE_TAC[bb_qset] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SNC_PRIME_SUPPORT]);;
