(* ========================================================================= *)
(* Two stars of primes and one more prime: the descent systems of the        *)
(* congruent numbers D = 7 (mod 8) built from the construction in the proof  *)
(* of Theorem 2.3 of M. Bhargava and A. Burungale, "A Diophantine            *)
(* definition of Z in Q".                                                    *)
(*                                                                           *)
(* Let bb_setup J K c p0 l hold (Elliptic/tyzgenus.ml, H10/twiststars.ml),   *)
(* let K' be empty or K, and let Q' = bb_qset J K' K c p0 l be the set of    *)
(* the primes of the two stars; its product is 5 modulo 8. Let r = 3         *)
(* (mod 8) be a prime outside Q' that is a quadratic residue modulo every    *)
(* prime of Q'. The product D of Q = r INSERT Q' is 7 modulo 8, and          *)
(*                                                                           *)
(*   BB7_DESCENT_LINE: every nonzero solution (a,b) of the system (2.2) of   *)
(*   the 2-descent on y^2 = x^3 - D^2 x (monsky_cong of                      *)
(*   Elliptic/congmonsky.ml) on the primes Q has for a the indicator vector  *)
(*   of J, so that d(a) = j, the product of J.                               *)
(*                                                                           *)
(* The system of Q restricts to that of Q' (BBT_CONG_INSERT): by             *)
(* reciprocity [q/r] = [-1/q] for q in Q', so the term of r vanishes in the  *)
(* rows of Q', and the row of r counts the primes q = 3 (mod 4) on the       *)
(* other side of the vector; their total number in Q' is even. With          *)
(* [-1/r] = [2/r] = 1 the two rows of r read                                 *)
(*                                                                           *)
(*   b_r = #{q in Q' | a_q = 1, q = 3 (mod 4)},                              *)
(*   b_r + a_r = #{q in Q' | b_q = 1, q = 3 (mod 4)}       (modulo 2).       *)
(*                                                                           *)
(* By BB_DESCENT_LINE the restriction of a nonzero solution to Q' is the     *)
(* nonzero solution of Q', with a the indicator of J; its vector b contains  *)
(* J and, besides, only inserted primes, which are 1 modulo 4                *)
(* (BBT_DESCENT_V). As J has an odd number of primes 3 modulo 4, both        *)
(* counts are odd, so b_r = 1 and a_r = 0.                                   *)
(* ========================================================================= *)

needs "Elliptic/congmonsky.ml";;
needs "Elliptic/monskycon.ml";;
needs "Elliptic/tyzgenus.ml";;
needs "H10/twiststars.ml";;
needs "H10/twistgenus.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Reciprocity for a prime r = 3 (mod 8) and an odd prime q at which r is a  *)
(* quadratic residue: [q/r] = [-1/q].                                        *)
(* ------------------------------------------------------------------------- *)

let BBT_RECIP = prove
 (`!r q. prime r /\ (r == 3) (mod 8) /\ prime q /\ ~(q = 2) /\ ~(q = r) /\
         ~legbit q (&r)
         ==> (legbit r (&q) <=> legbit q (-- &1))`,
  ASM_SMT_TAC[LEGBIT_MOD8_3]);;

(* ------------------------------------------------------------------------- *)
(* The rows of the matrix A of (2.2) when such a prime r is added to a       *)
(* finite set Q of odd primes with product 1 modulo 4. The row of p in Q is  *)
(* its row for Q; the row of r is the number of primes q = 3 (mod 4) of Q    *)
(* in the vector, modulo 2: it counts the q = 3 (mod 4) of Q on the side     *)
(* opposite to r, and Q has an even number of primes 3 modulo 4.             *)
(* ------------------------------------------------------------------------- *)

let BBT_ROW_OLD = prove
 (`!Q r U p.
        FINITE Q /\ ~(r IN Q) /\ p IN Q /\ ~legbit p (&r)
        ==> (monsky_row (r INSERT Q) U p <=> monsky_row Q (U DELETE r) p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MONSKY_ROW_INSERT]);;

let BBT_ROW_NEW = prove
 (`!Q r U.
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q = 2)) /\
        (nproduct Q (\q. q) == 1) (mod 4) /\
        prime r /\ (r == 3) (mod 8) /\ ~(r IN Q) /\
        (!q. q IN Q ==> ~legbit q (&r)) /\
        U SUBSET r INSERT Q
        ==> (monsky_row (r INSERT Q) U r <=>
             ODD(CARD {q | q IN U DELETE r /\ legbit q (-- &1)}))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MONSKY_ROW_INSERT_SELF] THEN
  SUBGOAL_THEN
   `{j | j IN Q /\ legbit r (&j) /\ ~(j IN U <=> r IN U)} =
    {j | j IN Q /\
         ~(legbit j (-- &1) /\ j IN U <=> legbit j (-- &1) /\ r IN U)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BBT_RECIP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SNQ_ODD_CARD_XOR; SNV_ODD_CARD_CONST2] THEN
  SUBGOAL_THEN `~ODD(CARD {q | q IN Q /\ legbit q (-- &1)})` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SNQ_COUNT_MINUS1] THEN ASM_MESON_TAC[TZG_CONG4];
    ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hence a solution (U,V) of the system of r INSERT Q restricts to a         *)
(* solution of the system of Q, and its two rows at r, where [-1/r] =        *)
(* [2/r] = 1, give the membership of r in V and in U from the restriction.   *)
(* ------------------------------------------------------------------------- *)

let BBT_CONG_INSERT = prove
 (`!Q r U V.
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q = 2)) /\
        (nproduct Q (\q. q) == 1) (mod 4) /\
        prime r /\ (r == 3) (mod 8) /\ ~(r IN Q) /\
        (!q. q IN Q ==> ~legbit q (&r)) /\
        monsky_cong (r INSERT Q) U V
        ==> monsky_cong Q (U DELETE r) (V DELETE r) /\
            (r IN V <=>
             ODD(CARD {q | q IN U DELETE r /\ legbit q (-- &1)})) /\
            (~(r IN V <=> r IN U) <=>
             ODD(CARD {q | q IN V DELETE r /\ legbit q (-- &1)}))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[monsky_cong; LEGBIT_MOD8_3; BBT_ROW_NEW;
    BBT_ROW_OLD]);;

(* ------------------------------------------------------------------------- *)
(* The primes of the two stars: a finite set of odd primes whose product is  *)
(* 7 * 3 = 5 modulo 8, hence 1 modulo 4.                                     *)
(* ------------------------------------------------------------------------- *)

let BBT_QSET_MOD4 = prove
 (`!J K K' c p0 l.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K)
        ==> FINITE(bb_qset J K' K c p0 l) /\
            (!q. q IN bb_qset J K' K c p0 l ==> prime q /\ ~(q = 2)) /\
            (nproduct (bb_qset J K' K c p0 l) (\q. q) == 5) (mod 8) /\
            (nproduct (bb_qset J K' K c p0 l) (\q. q) == 1) (mod 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BBG_STARS) THEN
  MP_TAC(SPEC_ALL BB_QSET_PRIMES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `7 * 3` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC(NUMBER_RULE
     `!n a b m k:num.
        (a == b) (mod k) /\ k divides m
        ==> (n == a) (mod m) ==> (n == b) (mod k)`) THEN
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC DIVIDES_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The solution of the system of the two stars with U = J. By the reduced    *)
(* system (BBS_DESCENT_REDUCED, BBS_DESCENT_LABELS) the vector V contains    *)
(* J and neither p0 nor a prime of K'; its other members are inserted        *)
(* primes, which are 1 modulo 4. So the primes 3 modulo 4 of V are those of  *)
(* J, and their number is odd as the product of J is 3 modulo 4.             *)
(* ------------------------------------------------------------------------- *)

let BBT_DESCENT_V = prove
 (`!J K K' c p0 l V.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\
        monsky_cong (bb_qset J K' K c p0 l) J V
        ==> ODD(CARD {q | q IN V /\ legbit q (-- &1)})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_PARITIES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_SETUP_ELEMS) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `K' SUBSET K /\
    (!p. p IN J ==> ~ODD(CARD {q | q IN K' /\ legbit p (&q)})) /\
    ~ODD(CARD {q | q IN K' /\ legbit q (&2)})`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[EMPTY_SUBSET; SUBSET_REFL; NOT_IN_EMPTY; EMPTY_GSPEC;
                    CARD_CLAUSES; ODD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                `p0:num`; `l:num->num`; `J:num->bool`; `V:num->bool`;
                `(c:num) IN J`; `(c:num) IN V`; `(p0:num) IN J`;
                `(p0:num) IN V`] BBS_DESCENT_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                `p0:num`; `l:num->num`; `J:num->bool`; `V:num->bool`;
                `T`; `T`; `F`; `F`] BBS_DESCENT_LABELS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l1") (CONJUNCTS_THEN2
   (LABEL_TAC "l2") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `{q | q IN V /\ legbit q (-- &1)} = {q | q IN J /\ legbit q (-- &1)}`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN
  ASM_CASES_TAC `legbit q (-- &1)` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL [DISCH_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `q IN bb_qset J K' K c p0 l` MP_TAC THENL
   [ASM_SMT_TAC[monsky_cong];
    ALL_TAC] THEN
  REWRITE_TAC[bb_qset; IN_UNION; IN_SING; IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The descent line. A solution (U,V) for r INSERT Q', Q' the primes of the  *)
(* two stars, restricts to a solution (U - r, V - r) for Q'. If the          *)
(* restriction is zero, the rows of r put r outside V and outside U, and     *)
(* the solution is zero. Otherwise U - r = J, the first row of r puts r      *)
(* into V, and the second puts r outside U.                                  *)
(* ------------------------------------------------------------------------- *)

let BB7_DESCENT_LINE = prove
 (`!J K K' c p0 l r U V.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\
        prime r /\ (r == 3) (mod 8) /\
        ~(r IN bb_qset J K' K c p0 l) /\
        (!q. q IN bb_qset J K' K c p0 l ==> ~legbit q (&r)) /\
        monsky_cong (r INSERT bb_qset J K' K c p0 l) U V /\
        ~(U = {} /\ V = {})
        ==> U = J`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`bb_qset J K' K c p0 l`; `r:num`; `U:num->bool`;
                `V:num->bool`] BBT_CONG_INSERT) THEN
  ASM_SIMP_TAC[BBT_QSET_MOD4] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "r1") (LABEL_TAC "r2"))) THEN
  ASM_CASES_TAC `U DELETE (r:num) = {} /\ V DELETE (r:num) = {}` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REMOVE_THEN "r2" MP_TAC THEN REMOVE_THEN "r1" MP_TAC THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES; ODD] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                `p0:num`; `l:num->num`; `U DELETE (r:num)`;
                `V DELETE (r:num)`] BB_DESCENT_LINE) THEN
  ASM_SMT_TAC[BBS_PARITIES; BBT_DESCENT_V]);;
