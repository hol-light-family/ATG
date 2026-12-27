(* ========================================================================= *)
(* Two stars of primes: the construction in the proof of Theorem 2.3 of      *)
(* M. Bhargava and A. Burungale, "A Diophantine definition of Z in Q", and   *)
(* its descent systems.                                                      *)
(*                                                                           *)
(* Let J and K be disjoint finite sets of odd primes with products j = 7     *)
(* and k = 1 (mod 8), each product a square modulo every prime of the other  *)
(* set. Draw a star on J with any centre c and a second star with a new      *)
(* centre p0 = 3 (mod 8) and leaves K, and subdivide every edge by a new     *)
(* prime l q = 1 (mod 8) (q the leaf of the edge) that is a quadratic        *)
(* non-residue exactly at the two ends of its edge, with [p0/p] = deg p +    *)
(* [-1/p] for p in J (degrees before subdivision). This configuration is     *)
(* bb_setup J K c p0 l of Elliptic/tyzgenus.ml; the set of all its primes,   *)
(* with the leaves K' in the place of K, is bb_qset J K' K c p0 l.           *)
(*                                                                           *)
(* - BB_SETUP_EXISTS: the configuration exists. The new primes are chosen    *)
(*   one at a time by Dirichlet's theorem with the Chinese remainder         *)
(*   theorem (REALIZE_LEGBITS_MOD8), and quadratic reciprocity gives the     *)
(*   symbols in the other direction.                                         *)
(* - BB_DESCENT_LINE: for n the product of J, p0 and the inserted primes,    *)
(*   every nonzero solution (a,b) of the system (2.2) of the 2-descent on    *)
(*   y^2 = x^3 - D^2 x (monsky_cong of Elliptic/congmonsky.ml), for D = n    *)
(*   (K' = {}) and for D = n k (K' = K), has for a the indicator vector of   *)
(*   J, so that d(a) = j.                                                    *)
(* ========================================================================= *)

needs "Elliptic/congmonsky.ml";;
needs "Elliptic/tyzgenus.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Existence of the two stars.                                               *)
(* ------------------------------------------------------------------------- *)

let BBS_MOD8_NOT2 = prove
 (`!n:num. (n == 1) (mod 8) \/ (n == 3) (mod 8) ==> ~(n = 2)`,
  ASM_SMT_TAC[CONG]);;

(* One new prime r = 1 (mod 8) for the edge at the leaf a: a non-residue at  *)
(* a, and at c if a is in J, a residue at the other primes of J and K and    *)
(* at the inserted primes l b chosen before; and the same for the symbols    *)
(* of these primes at r, by reciprocity.                                     *)

let BBS_AUX_STEP = prove
 (`!J K c a s (l:num->num).
        FINITE J /\ FINITE K /\ FINITE s /\
        (!q. q IN J UNION K ==> prime q /\ ~(q = 2)) /\
        (!b. b IN s
             ==> prime(l b) /\ (l b == 1) (mod 8) /\ ~(l b IN J UNION K))
        ==> ?r. prime r /\ (r == 1) (mod 8) /\ ~(r IN J UNION K) /\
                (!b. b IN s ==> ~(l b = r)) /\
                (!q. q IN J UNION K
                     ==> (legbit q (&r) <=> q = a \/ a IN J /\ q = c) /\
                         (legbit r (&q) <=> q = a \/ a IN J /\ q = c)) /\
                (!b. b IN s ==> ~legbit (l b) (&r) /\ ~legbit r (&(l b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`J UNION K UNION IMAGE (l:num->num) s`;
                `\q:num. q IN J UNION K /\ (q = a \/ a IN J /\ q = c)`;
                `1`; `0`] REALIZE_LEGBITS_MOD8) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; ARITH; FORALL_IN_UNION;
      FORALL_IN_IMAGE; IN_UNION; BBS_MOD8_NOT2];
    ALL_TAC] THEN
  ASM_SMT_TAC[LEGBIT_MOD8_1; IN_IMAGE; BBS_MOD8_NOT2]);;

(* The inserted primes for any finite set s of leaves, by induction on s.    *)
(* Injectivity is carried as an iff, which the simplifier can use.           *)

let BBS_AUX_PRIMES = prove
 (`!J K c s.
        FINITE J /\ FINITE K /\
        (!q. q IN J UNION K ==> prime q /\ ~(q = 2)) /\
        FINITE s
        ==> ?l:num->num.
              (!b. b IN s
                   ==> prime(l b) /\ (l b == 1) (mod 8) /\
                       ~(l b IN J UNION K)) /\
              (!b b'. b IN s /\ b' IN s ==> (l b = l b' <=> b = b')) /\
              (!b q. b IN s /\ q IN J UNION K
                     ==> (legbit q (&(l b)) <=> q = b \/ b IN J /\ q = c) /\
                         (legbit (l b) (&q) <=> q = b \/ b IN J /\ q = c)) /\
              (!b b'. b IN s /\ b' IN s /\ ~(b = b')
                      ==> ~legbit (l b') (&(l b)))`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `l:num->num` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BBS_AUX_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x:num. if x = a then r else (l:num->num) x` THEN
  ASM_SMT_TAC[]);;

(* The centre p0 = 3 (mod 8) of the second star, and the whole setup.        *)

let BB_SETUP_EXISTS = prove
 (`!J K c.
        FINITE J /\ FINITE K /\ DISJOINT J K /\ c IN J /\
        (!q. q IN J UNION K ==> prime q /\ ~(q = 2)) /\
        (nproduct J (\q. q) == 7) (mod 8) /\
        (nproduct K (\q. q) == 1) (mod 8) /\
        (!p. p IN J ==> ~legbit p (&(nproduct K (\q. q)))) /\
        (!q. q IN K ==> ~legbit q (&(nproduct J (\q. q))))
        ==> ?p0 l. bb_setup J K c p0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `c:num`;
                `(J DELETE (c:num)) UNION K`] BBS_AUX_PRIMES) THEN
  ASM_REWRITE_TAC[FINITE_UNION; FINITE_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`J UNION K UNION IMAGE (l:num->num) ((J DELETE c) UNION K)`;
                `\x:num. if x IN J
                         then ~(legbit x (-- &1) <=>
                                (x = c ==> ODD(CARD(J:num->bool) - 1)))
                         else x IN IMAGE (l:num->num) K`;
                `3`; `0`] REALIZE_LEGBITS_MOD8) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_DELETE; ARITH;
      FORALL_IN_UNION; FORALL_IN_IMAGE; IN_UNION; BBS_MOD8_NOT2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e")))))) THEN
  MAP_EVERY EXISTS_TAC [`p0:num`; `l:num->num`] THEN
  SUBGOAL_THEN
   `(!b. b IN J DELETE c
         ==> b IN J /\ ~(b IN K) /\ b IN (J DELETE c) UNION K) /\
    (!b. b IN K ==> ~(b IN J) /\ b IN (J DELETE c) UNION K) /\
    (!b:num. b IN J ==> b IN J UNION K) /\
    (!b:num. b IN K ==> b IN J UNION K)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!b. b IN (J DELETE c) UNION K
         ==> ~((l:num->num) b IN J) /\ ~(p0 = l b) /\
             l b IN J UNION K UNION IMAGE l ((J DELETE c) UNION K)) /\
    (!b. b IN J DELETE c ==> ~((l:num->num) b IN IMAGE l K)) /\
    (!b. b IN K ==> (l:num->num) b IN IMAGE l K) /\
    ~(p0 = 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; BBS_MOD8_NOT2];
    ALL_TAC] THEN
  ASM_SMT_TAC[bb_setup; LEGBIT_MOD8_1]);;

(* ------------------------------------------------------------------------- *)
(* The setup at each pair of its primes: distinctness, the symbols in both   *)
(* directions, and the symbols [-1/p] and [2/p] at the new primes.           *)
(* ------------------------------------------------------------------------- *)

let BBS_SETUP_ELEMS = prove
 (`!J K c p0 l.
        bb_setup J K c p0 l
        ==> FINITE J /\ FINITE K /\ c IN J /\
            (!q. q IN J ==> ~(q IN K) /\ ~(q = p0) /\ ~(p0 = q)) /\
            (!q. q IN K ==> ~(q IN J) /\ ~(q = p0) /\ ~(p0 = q)) /\
            (!q r. q IN J /\ r IN K ==> ~(q = r) /\ ~(r = q)) /\
            (!b q. b IN J DELETE c /\ q IN J ==> ~(l b = q) /\ ~(q = l b)) /\
            (!b q. b IN J DELETE c /\ q IN K ==> ~(l b = q) /\ ~(q = l b)) /\
            (!b q. b IN K /\ q IN J ==> ~(l b = q) /\ ~(q = l b)) /\
            (!b q. b IN K /\ q IN K ==> ~(l b = q) /\ ~(q = l b)) /\
            (!b. b IN J DELETE c ==> ~(l b = p0) /\ ~(p0 = l b)) /\
            (!b. b IN K ==> ~(l b = p0) /\ ~(p0 = l b)) /\
            (!b b'. b IN J DELETE c /\ b' IN J DELETE c
                    ==> (l b = l b' <=> b = b')) /\
            (!b b'. b IN K /\ b' IN K ==> (l b = l b' <=> b = b')) /\
            (!b b'. b IN J DELETE c /\ b' IN K
                    ==> ~(l b = l b') /\ ~(l b' = l b)) /\
            (!b q. b IN J DELETE c /\ q IN J
                   ==> (legbit q (&(l b)) <=> q = c \/ q = b) /\
                       (legbit (l b) (&q) <=> q = c \/ q = b)) /\
            (!b q. b IN J DELETE c /\ q IN K
                   ==> ~legbit q (&(l b)) /\ ~legbit (l b) (&q)) /\
            (!b q. b IN K /\ q IN J
                   ==> ~legbit q (&(l b)) /\ ~legbit (l b) (&q)) /\
            (!b q. b IN K /\ q IN K
                   ==> (legbit q (&(l b)) <=> q = b) /\
                       (legbit (l b) (&q) <=> q = b)) /\
            (!b b'. b IN J DELETE c /\ b' IN J DELETE c /\ ~(b = b')
                    ==> ~legbit (l b) (&(l b'))) /\
            (!b b'. b IN K /\ b' IN K /\ ~(b = b')
                    ==> ~legbit (l b) (&(l b'))) /\
            (!b b'. b IN J DELETE c /\ b' IN K
                    ==> ~legbit (l b) (&(l b')) /\
                        ~legbit (l b') (&(l b))) /\
            (!b. b IN J DELETE c
                 ==> ~legbit (l b) (&p0) /\ ~legbit p0 (&(l b)) /\
                     ~legbit (l b) (-- &1) /\ ~legbit (l b) (&2)) /\
            (!b. b IN K
                 ==> legbit (l b) (&p0) /\ legbit p0 (&(l b)) /\
                     ~legbit (l b) (-- &1) /\ ~legbit (l b) (&2)) /\
            (!q. q IN J
                 ==> (legbit q (&p0) <=>
                      ~(legbit q (-- &1) <=>
                        (q = c ==> ODD(CARD J - 1)))) /\
                     (legbit p0 (&q) <=> (q = c ==> ODD(CARD J - 1)))) /\
            legbit p0 (-- &1) /\ legbit p0 (&2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bb_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. b IN (J DELETE c) UNION K
        ==> ~legbit ((l:num->num) b) (-- &1) /\ ~legbit (l b) (&2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LEGBIT_MOD8_1];
    ALL_TAC] THEN
  MP_TAC(SPEC `p0:num` LEGBIT_MOD8_3) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_UNION; DE_MORGAN_THM; IN_IMAGE;
    NOT_EXISTS_THM; IN_DELETE;
    SET_RULE `DISJOINT (s:num->bool) t <=> !x. x IN s ==> ~(x IN t)`]) THEN
  ASM_REWRITE_TAC[IN_DELETE] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Parities: an odd number of p in J has [-1/p] = 1 (j = 3 mod 4), an even   *)
(* number of p in J, and of p in K, has [2/p] = 1 (j, k = 7, 1 mod 8), the   *)
(* symbols [k/p], p in J, and [j/q], q in K, vanish, and the sum of the      *)
(* degrees over the first star is even.                                      *)
(* ------------------------------------------------------------------------- *)

let BBS_MOD8 = prove
 (`!n:num. ((n == 7) (mod 8)
            ==> (n == 3) (mod 4) /\ ~((n == 3) (mod 8)) /\
                ~((n == 5) (mod 8))) /\
           ((n == 1) (mod 8)
            ==> ~((n == 3) (mod 8)) /\ ~((n == 5) (mod 8)))`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `4`; `2`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let BBS_PARITIES = prove
 (`!J K c p0 l.
        bb_setup J K c p0 l
        ==> ODD(CARD {q | q IN J /\ legbit q (-- &1)}) /\
            ~ODD(CARD {q | q IN J /\ legbit q (&2)}) /\
            ~ODD(CARD {q | q IN K /\ legbit q (&2)}) /\
            (!p. p IN J ==> ~ODD(CARD {q | q IN K /\ legbit p (&q)})) /\
            (!q. q IN K ==> ~ODD(CARD {p | p IN J /\ legbit q (&p)})) /\
            ~ODD(CARD {q | q IN J /\ (q = c ==> ODD(CARD J - 1))})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bb_setup] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_IN_UNION]) THEN
  MP_TAC(SPEC `nproduct J (\q. q)` BBS_MOD8) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[SNQ_COUNT_MINUS1; LEGBIT_COUNT_TWO; BBS_MOD8] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SJM_LEGBIT_NPRODUCT; SNQ_PRIME_NDIV];
    ASM_SMT_TAC[SJM_LEGBIT_NPRODUCT; SNQ_PRIME_NDIV];
    ASM_CASES_TAC `ODD(CARD(J:num->bool) - 1)` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[SET_RULE `{x:num | x IN s} = s`] THEN
      ASM_SMT_TAC[ODD];
      ASM_SIMP_TAC[SET_RULE `{x | x IN s /\ ~(x = a:num)} = s DELETE a`;
        CARD_DELETE]]]);;

(* ------------------------------------------------------------------------- *)
(* The rows of the matrix A of (2.2) on bb_qset J K' K c p0 l, for K' any    *)
(* set of leaves of the second star that are present.                        *)
(* ------------------------------------------------------------------------- *)

(* A count over the support splits over its five parts.                      *)

let BBS_CARD_SPLIT = prove
 (`!J K' K c p0 (l:num->num) P.
        FINITE J /\ FINITE K /\ K' SUBSET K /\ DISJOINT J K /\
        (!q. q IN (J DELETE c) UNION K ==> ~(l q IN J UNION K)) /\
        (!q q'. q IN (J DELETE c) UNION K /\ q' IN (J DELETE c) UNION K /\
                l q = l q'
                ==> q = q') /\
        ~(p0 IN J UNION K UNION IMAGE l ((J DELETE c) UNION K))
        ==> CARD {j | j IN J UNION K' UNION {p0} UNION
                           IMAGE l ((J DELETE c) UNION K) /\
                      P j} =
            CARD {j | j IN J /\ P j} + CARD {j | j IN K' /\ P j} +
            (if P p0 then 1 else 0) +
            CARD {q | q IN J DELETE c /\ P(l q)} +
            CARD {q | q IN K /\ P(l q)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num->num`; `(J DELETE (c:num)) UNION K`; `P:num->bool`]
    SNW_CARD_IMAGE_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; FINITE_DELETE]; DISCH_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o SPECL [`c:num`; `c:num`]) THEN
  SUBGOAL_THEN
   `DISJOINT J (K' UNION {p0} UNION
                IMAGE (l:num->num) ((J DELETE c) UNION K)) /\
    DISJOINT K' ({p0} UNION IMAGE (l:num->num) ((J DELETE c) UNION K)) /\
    DISJOINT {p0} (IMAGE (l:num->num) ((J DELETE c) UNION K)) /\
    DISJOINT (J DELETE (c:num)) K`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SNW_CARD_UNION_RESTRICT; FINITE_UNION; FINITE_IMAGE;
               FINITE_SING; FINITE_DELETE; SNW_CARD_SING_RESTRICT;
                 FINITE_SUBSET]);;

let BBS_ROW_SPLIT = prove
 (`!J K K' c p0 l W i.
        bb_setup J K c p0 l /\ K' SUBSET K
        ==> (monsky_row (bb_qset J K' K c p0 l) W i <=>
             ODD(CARD {j | j IN J /\ ~(j = i) /\ legbit i (&j) /\
                           ~(j IN W <=> i IN W)} +
                 CARD {j | j IN K' /\ ~(j = i) /\ legbit i (&j) /\
                           ~(j IN W <=> i IN W)} +
                 (if ~(p0 = i) /\ legbit i (&p0) /\ ~(p0 IN W <=> i IN W)
                  then 1 else 0) +
                 CARD {q | q IN J DELETE c /\ ~(l q = i) /\
                           legbit i (&(l q)) /\ ~(l q IN W <=> i IN W)} +
                 CARD {q | q IN K /\ ~(l q = i) /\
                           legbit i (&(l q)) /\ ~(l q IN W <=> i IN W)}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bb_setup; monsky_row; bb_qset] THEN
  STRIP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC BBS_CARD_SPLIT THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* The row of the inserted prime of an edge c -- b of the first star reads   *)
(* a_c + a_b, that of an edge p0 -- b of the second star a_p0 + a_b, or      *)
(* a_p0 + a_(l b) when the leaf b is absent.                                 *)

let BBS_ROW_LJ = prove
 (`!J K K' c p0 l W b.
        bb_setup J K c p0 l /\ K' SUBSET K /\ b IN J DELETE c
        ==> (monsky_row (bb_qset J K' K c p0 l) W (l b) <=>
             ~(c IN W <=> b IN W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BBS_ROW_SPLIT] THEN
  SUBGOAL_THEN `(b:num) IN J /\ ~(b = c) /\ (!q:num. q IN K' ==> q IN K)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_SETUP_ELEMS) THEN
  MATCH_MP_TAC(SMT[ADD_CLAUSES]
   `!a1 a2 a3 a4 a5 r.
        a2 = 0 /\ a3 = 0 /\ a4 = 0 /\ a5 = 0 /\ (ODD a1 <=> r)
        ==> (ODD(a1 + a2 + a3 + a4 + a5) <=> r)`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{q | q IN J /\ ~(q = (l:num->num) b) /\ legbit (l b) (&q) /\
         ~(q IN W <=> l b IN W)} =
    {q | q IN J /\ (q = c \/ q = b) /\ ~(q IN W <=> l b IN W)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SNW_ODD_CARD_PAIR] THEN CONV_TAC TAUT);;

let BBS_ROW_LK = prove
 (`!J K K' c p0 l W b.
        bb_setup J K c p0 l /\ K' SUBSET K /\ b IN K
        ==> (monsky_row (bb_qset J K' K c p0 l) W (l b) <=>
             ~(b IN K' /\ ~(b IN W <=> l b IN W) <=>
               ~(p0 IN W <=> l b IN W)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BBS_ROW_SPLIT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_SETUP_ELEMS) THEN
  MATCH_MP_TAC(SMT[ADD_CLAUSES; ODD_ADD]
   `!a1 a2 a3 a4 a5 r2 r3.
        a1 = 0 /\ (ODD a2 <=> r2) /\ (ODD a3 <=> r3) /\ a4 = 0 /\ a5 = 0
        ==> (ODD(a1 + a2 + a3 + a4 + a5) <=> ~(r2 <=> r3))`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    SUBGOAL_THEN
     `{q | q IN K' /\ ~(q = (l:num->num) b) /\ legbit (l b) (&q) /\
           ~(q IN W <=> l b IN W)} =
      {q | q IN K' /\ b = q /\ ~(q IN W <=> l b IN W)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[SNV_ODD_CARD_EQ]];
    ASM_SIMP_TAC[SNV_ODD_COND];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[]]);;

(* The rows of the original primes and of p0, for a vector W that is         *)
(* constant on J (value w) and on K' and p0. The terms inside a star         *)
(* vanish; those between the stars vanish by the parities above.             *)

let BBS_ROW_J = prove
 (`!J K K' c p0 l W w b.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        (!q. q IN J ==> (q IN W <=> w)) /\
        (!q. q IN K' ==> (q IN W <=> p0 IN W)) /\
        b IN J /\ ~ODD(CARD {q | q IN K' /\ legbit b (&q)})
        ==> (monsky_row (bb_qset J K' K c p0 l) W b <=>
             ~(~(legbit b (-- &1) <=> (b = c ==> ODD(CARD J - 1))) /\
               ~(p0 IN W <=> w) <=>
               ODD(CARD {q | q IN J DELETE c /\ (b = c \/ b = q) /\
                             ~(l q IN W <=> w)})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                `p0:num`; `l:num->num`; `W:num->bool`; `b:num`]
    BBS_ROW_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_SETUP_ELEMS) THEN
  MATCH_MP_TAC(SMT[ADD_CLAUSES; ODD_ADD]
   `!a1 a2 a3 a4 a5 r3 r4.
        a1 = 0 /\ ~ODD a2 /\ (ODD a3 <=> r3) /\ (ODD a4 <=> r4) /\ a5 = 0
        ==> (ODD(a1 + a2 + a3 + a4 + a5) <=> ~(r3 <=> r4))`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    SUBGOAL_THEN
     `{q | q IN K' /\ ~(q = b) /\ legbit b (&q) /\ ~(q IN W <=> b IN W)} =
      {q | q IN K' /\ legbit b (&q) /\ ~(p0 IN W <=> w)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_REWRITE_TAC[SNV_ODD_CARD_CONST2]];
    ASM_SIMP_TAC[SNV_ODD_COND];
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[]]);;

let BBS_ROW_LEAF = prove
 (`!J K K' c p0 l W w b.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        (!q. q IN J ==> (q IN W <=> w)) /\
        (!q. q IN K' ==> (q IN W <=> p0 IN W)) /\
        b IN J DELETE c /\ ~ODD(CARD {q | q IN K' /\ legbit b (&q)})
        ==> (monsky_row (bb_qset J K' K c p0 l) W b <=>
             ~(~legbit b (-- &1) /\ ~(p0 IN W <=> w) <=>
               ~(l b IN W <=> w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BBS_ROW_J) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_DELETE]) THEN
  ASM_SIMP_TAC[SNV_ODD_CARD_EQ]);;

let BBS_ROW_CENTRE = prove
 (`!J K K' c p0 l W w.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        (!q. q IN J ==> (q IN W <=> w)) /\
        (!q. q IN K' ==> (q IN W <=> p0 IN W)) /\
        ~ODD(CARD {q | q IN K' /\ legbit c (&q)})
        ==> (monsky_row (bb_qset J K' K c p0 l) W c <=>
             ~(~(legbit c (-- &1) <=> ODD(CARD J - 1)) /\
               ~(p0 IN W <=> w) <=>
               ODD(CARD {q | q IN J DELETE c /\ ~(l q IN W <=> w)})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                `p0:num`; `l:num->num`; `W:num->bool`; `w:bool`; `c:num`]
    BBS_ROW_J) THEN
  FIRST_ASSUM(ASSUME_TAC o el 2 o CONJUNCTS o MATCH_MP BBS_SETUP_ELEMS) THEN
  ASM_REWRITE_TAC[]);;

let BBS_ROW_K = prove
 (`!J K K' c p0 l W w b.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        (!q. q IN J ==> (q IN W <=> w)) /\
        (!q. q IN K' ==> (q IN W <=> p0 IN W)) /\
        b IN K'
        ==> (monsky_row (bb_qset J K' K c p0 l) W b <=>
             ~(l b IN W <=> p0 IN W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                `p0:num`; `l:num->num`; `W:num->bool`; `b:num`]
    BBS_ROW_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(!q:num. q IN K' ==> q IN K) /\ (b:num) IN K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_SETUP_ELEMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_PARITIES) THEN
  MATCH_MP_TAC(SMT[ADD_CLAUSES; ODD_ADD]
   `!a1 a2 a3 a4 a5 r.
        ~ODD a1 /\ a2 = 0 /\ a3 = 0 /\ a4 = 0 /\ (ODD a5 <=> r)
        ==> (ODD(a1 + a2 + a3 + a4 + a5) <=> r)`) THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{q | q IN J /\ ~(q = b) /\ legbit b (&q) /\ ~(q IN W <=> b IN W)} =
      {q | q IN J /\ legbit b (&q) /\ ~(w <=> p0 IN W)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[SNV_ODD_CARD_CONST2]];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    SUBGOAL_THEN
     `{q | q IN K /\ ~((l:num->num) q = b) /\ legbit b (&(l q)) /\
           ~(l q IN W <=> b IN W)} =
      {q | q IN K /\ b = q /\ ~(l q IN W <=> p0 IN W)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_REWRITE_TAC[SNV_ODD_CARD_EQ]]]);;

let BBS_ROW_P0 = prove
 (`!J K K' c p0 l W w.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        (!q. q IN J ==> (q IN W <=> w)) /\
        (!q. q IN K' ==> (q IN W <=> p0 IN W))
        ==> (monsky_row (bb_qset J K' K c p0 l) W p0 <=>
             ODD(CARD {q | q IN K /\ ~(l q IN W <=> p0 IN W)}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BBS_ROW_SPLIT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_SETUP_ELEMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_PARITIES) THEN
  MATCH_MP_TAC(SMT[ADD_CLAUSES; ODD_ADD]
   `!a1 a2 a3 a4 a5 r.
        ~ODD a1 /\ a2 = 0 /\ a3 = 0 /\ a4 = 0 /\ (ODD a5 <=> r)
        ==> (ODD(a1 + a2 + a3 + a4 + a5) <=> r)`) THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{q | q IN J /\ ~(q = p0) /\ legbit p0 (&q) /\
           ~(q IN W <=> p0 IN W)} =
      {q | q IN J /\ (q = c ==> ODD(CARD J - 1)) /\ ~(w <=> p0 IN W)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[SNV_ODD_CARD_CONST2]];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    REWRITE_TAC[];
    MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The descent line.                                                         *)
(* ------------------------------------------------------------------------- *)

let BBS_QSET_IN = prove
 (`!J K' K c p0 (l:num->num).
        (!q. q IN J ==> q IN bb_qset J K' K c p0 l) /\
        (!q. q IN K' ==> q IN bb_qset J K' K c p0 l) /\
        p0 IN bb_qset J K' K c p0 l /\
        (!q. q IN J DELETE c ==> l q IN bb_qset J K' K c p0 l) /\
        (!q. q IN K ==> l q IN bb_qset J K' K c p0 l)`,
  REWRITE_TAC[bb_qset] THEN SET_TAC[]);;

let BBS_QSET_SUBSET = prove
 (`!J K' K c p0 (l:num->num) W.
        W SUBSET bb_qset J K' K c p0 l /\
        (!q. q IN K' ==> ~(q IN W)) /\ ~(p0 IN W) /\
        (!q. q IN J DELETE c ==> ~(l q IN W)) /\
        (!q. q IN K ==> ~(l q IN W))
        ==> W SUBSET J`,
  REWRITE_TAC[bb_qset] THEN SET_TAC[]);;

let BBS_ODD_CARD_NOT = prove
 (`!s (P:A->bool).
        FINITE s
        ==> (ODD(CARD {x | x IN s /\ ~P x}) <=>
             ~(ODD(CARD s) <=> ODD(CARD {x | x IN s /\ P x})))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:A. T`; `P:A->bool`; `s:A->bool`] SNQ_ODD_CARD_XOR) THEN
  ASM_REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`]);;

(* A solution (U,V) of (2.2) is constant on each star, with labels (a1,b1)   *)
(* on J and (a2,b2) on K' and p0: the rows of the inserted primes, whose     *)
(* symbols [-1/l] and [2/l] vanish. An inserted prime with absent leaf has   *)
(* the labels of p0, and the rows of the leaves give the other inserted      *)
(* labels.                                                                   *)

let BBS_DESCENT_LABELS = prove
 (`!J K K' c p0 l U V a1 b1 a2 b2.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        (!p. p IN J ==> ~ODD(CARD {q | q IN K' /\ legbit p (&q)})) /\
        monsky_cong (bb_qset J K' K c p0 l) U V /\
        (c IN U <=> a1) /\ (c IN V <=> b1) /\
        (p0 IN U <=> a2) /\ (p0 IN V <=> b2)
        ==> (!q. q IN J ==> (q IN U <=> a1) /\ (q IN V <=> b1)) /\
            (!q. q IN K' ==> (q IN U <=> a2) /\ (q IN V <=> b2)) /\
            (!q. q IN K /\ ~(q IN K')
                 ==> (l q IN U <=> a2) /\ (l q IN V <=> b2)) /\
            (!q. q IN J DELETE c
                 ==> (~(l q IN U <=> a1) <=>
                      ~(~legbit q (-- &1) /\ ~(a2 <=> a1) <=>
                        legbit q (-- &1) /\ b1)) /\
                     (~(l q IN V <=> b1) <=>
                      ~(~legbit q (-- &1) /\ ~(b2 <=> b1) <=>
                        ~(legbit q (-- &1) /\ b1 <=> legbit q (&2) /\ a1)))) /\
            (!q. q IN K'
                 ==> (~(l q IN U <=> a2) <=> legbit q (-- &1) /\ b2) /\
                     (~(l q IN V <=> b2) <=>
                      ~(legbit q (-- &1) /\ b2 <=> legbit q (&2) /\ a2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monsky_cong] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "rows" o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`J:num->bool`; `K':num->bool`; `K:num->bool`; `c:num`;
                 `p0:num`; `l:num->num`] BBS_QSET_IN) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!q:num. q IN K' ==> q IN K` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_SETUP_ELEMS) THEN
  SUBGOAL_THEN
   `!q. q IN K
        ==> (q IN K' /\ ~(q IN U <=> (l:num->num) q IN U) <=>
             ~(a2 <=> l q IN U)) /\
            (q IN K' /\ ~(q IN V <=> l q IN V) <=> ~(b2 <=> l q IN V))`
  (LABEL_TAC "lk") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "rows" (MP_TAC o SPEC `(l:num->num) q`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `U:num->bool`; `q:num`]
      BBS_ROW_LK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `V:num->bool`; `q:num`]
      BBS_ROW_LK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `a1 /\ a2 /\ a3 /\ (a1 /\ a2 ==> a4 /\ a5)
    ==> a1 /\ a2 /\ a3 /\ a4 /\ a5`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q:num = c` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(q:num) IN J DELETE c` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_DELETE]; ALL_TAC] THEN
    USE_THEN "rows" (MP_TAC o SPEC `(l:num->num) q`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `U:num->bool`; `q:num`]
      BBS_ROW_LJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `V:num->bool`; `q:num`]
      BBS_ROW_LJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "lk" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "lk" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM;
    TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`]) THEN
  CONJ_TAC THEN X_GEN_TAC `q:num` THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(q:num) IN J` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_DELETE]; ALL_TAC] THEN
    USE_THEN "rows" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `U:num->bool`; `a1:bool`;
                  `q:num`] BBS_ROW_LEAF) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `V:num->bool`; `b1:bool`;
                  `q:num`] BBS_ROW_LEAF) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
    USE_THEN "rows" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `U:num->bool`; `a1:bool`;
                  `q:num`] BBS_ROW_K) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `V:num->bool`; `b1:bool`;
                  `q:num`] BBS_ROW_K) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC TAUT]);;

(* The rows of the two centres, with the inserted labels substituted, are    *)
(* the reduced system: a1 + a2 = b1 and b2 = 0 from the row of c for U and   *)
(* for V, and a2 = 0 from the row of p0 for V.                               *)

let BBS_DESCENT_REDUCED = prove
 (`!J K K' c p0 l U V a1 b1 a2 b2.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        (!p. p IN J ==> ~ODD(CARD {q | q IN K' /\ legbit p (&q)})) /\
        ~ODD(CARD {q | q IN K' /\ legbit q (&2)}) /\
        monsky_cong (bb_qset J K' K c p0 l) U V /\
        (c IN U <=> a1) /\ (c IN V <=> b1) /\
        (p0 IN U <=> a2) /\ (p0 IN V <=> b2)
        ==> (b1 <=> a1) /\ ~a2 /\ ~b2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mc") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPEC_ALL BBS_DESCENT_LABELS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM;
    TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`]) THEN
  USE_THEN "mc" (LABEL_TAC "rows" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [monsky_cong]) THEN
  MP_TAC(SPEC_ALL BBS_QSET_IN) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_SETUP_ELEMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_PARITIES) THEN
  SUBGOAL_THEN
   `ODD(CARD {q | q IN K' /\
                  ~(legbit q (-- &1) /\ b2 <=> legbit q (&2) /\ a2)}) <=>
    ~(b2 <=> a2)`
  (LABEL_TAC "pv") THENL
   [USE_THEN "rows" (MP_TAC o SPEC `p0:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `V:num->bool`; `b1:bool`]
      BBS_ROW_P0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{q | q IN K /\ ~((l:num->num) q IN V <=> b2)} =
      {q | q IN K' /\
           ~(legbit q (-- &1) /\ b2 <=> legbit q (&2) /\ a2)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a1 <=> a2) <=> b1` ASSUME_TAC THENL
   [USE_THEN "rows" (MP_TAC o SPEC `c:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `U:num->bool`; `a1:bool`]
      BBS_ROW_CENTRE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `{q | q IN J DELETE c /\ ~((l:num->num) q IN U <=> a1)} =
      {q | q IN J DELETE c /\
           ~(~legbit q (-- &1) /\ ~(a2 <=> a1) <=> legbit q (-- &1) /\ b1)}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SNW_RESTRICT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`J:num->bool`; `c:num`; `\q:num. legbit q (-- &1)`]
      SNV_ODD_CARD_DELETE) THEN
    ASM_SIMP_TAC[SNQ_ODD_CARD_XOR; FINITE_DELETE; SNV_ODD_CARD_CONST2;
      BBS_ODD_CARD_NOT; CARD_DELETE] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `~b2` ASSUME_TAC THENL
   [USE_THEN "rows" (MP_TAC o SPEC `c:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    MP_TAC(SPECL [`J:num->bool`; `K:num->bool`; `K':num->bool`; `c:num`;
                  `p0:num`; `l:num->num`; `V:num->bool`; `b1:bool`]
      BBS_ROW_CENTRE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `{q | q IN J DELETE c /\ ~((l:num->num) q IN V <=> b1)} =
      {q | q IN J DELETE c /\
           ~(~legbit q (-- &1) /\ ~(b2 <=> b1) <=>
             ~(legbit q (-- &1) /\ b1 <=> legbit q (&2) /\ a1))}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SNW_RESTRICT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`J:num->bool`; `c:num`; `\q:num. legbit q (-- &1)`]
      SNV_ODD_CARD_DELETE) THEN
    MP_TAC(ISPECL [`J:num->bool`; `c:num`; `\q:num. legbit q (&2)`]
      SNV_ODD_CARD_DELETE) THEN
    ASM_SIMP_TAC[SNQ_ODD_CARD_XOR; FINITE_DELETE; SNV_ODD_CARD_CONST2;
      BBS_ODD_CARD_NOT; CARD_DELETE] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `~a2` ASSUME_TAC THENL
   [REMOVE_THEN "pv" MP_TAC THEN ASM_REWRITE_TAC[SNV_ODD_CARD_CONST2];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* Hence U is J or empty, and V is empty if U is. Here K' may be any set     *)
(* of leaves of the second star whose product is a square modulo every       *)
(* prime of J and is 1 or 7 modulo 8.                                        *)

let BBS_DESCENT_LINE_GEN = prove
 (`!J K K' c p0 l U V.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        (!p. p IN J ==> ~ODD(CARD {q | q IN K' /\ legbit p (&q)})) /\
        ~ODD(CARD {q | q IN K' /\ legbit q (&2)}) /\
        monsky_cong (bb_qset J K' K c p0 l) U V /\ ~(U = {} /\ V = {})
        ==> U = J`,
  ASM_SMT_TAC[BBS_DESCENT_REDUCED; BBS_DESCENT_LABELS; monsky_cong;
    BBS_QSET_SUBSET]);;

let BB_DESCENT_LINE = prove
 (`!J K K' c p0 l U V.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\
        monsky_cong (bb_qset J K' K c p0 l) U V /\ ~(U = {} /\ V = {})
        ==> U = J`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BBS_PARITIES) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC BBS_DESCENT_LINE_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`K:num->bool`; `K':num->bool`; `c:num`; `p0:num`; `l:num->num`;
    `V:num->bool`] THEN
  ASM_SIMP_TAC[EMPTY_SUBSET; SUBSET_REFL; NOT_IN_EMPTY; EMPTY_GSPEC;
    CARD_CLAUSES; ODD]);;
