(* ========================================================================= *)
(* The genus sum for 7 modulo 8 of two stars of primes and one further prime *)
(* is odd: the analogue for D = 7 (mod 8) of the computation in the proof of *)
(* Theorem 2.3 of M. Bhargava and A. Burungale, "A Diophantine definition of *)
(* Z in Q", for the genus criterion of Y. Tian, X. Yuan and S. Zhang, "Genus *)
(* periods, genus points and congruent number problem".                      *)
(*                                                                           *)
(* Let bb_setup J K c p0 l hold, let K' be empty or K, and let r = 3 (mod 8) *)
(* be a prime outside bb_qset J K' K c p0 l that is a quadratic residue at   *)
(* every prime of that set. Let h1 be the product of the first star with its *)
(* subdividing primes (7 modulo 8), h2 that of the second (3 modulo 8), and  *)
(* D = h1 * r * h2 the product of all these primes (7 modulo 8; BBH_QSET).   *)
(* The summands of tyz7_genus_sum for the function "1 if redei_odd, else 0"  *)
(* are the factorizations D = d0 d1 ... dk with d0 = 7 and d1, ..., dk = 1   *)
(* modulo 8, the latter unordered and greater than 1, all of whose factors   *)
(* are redei_odd. Their number is odd:                                       *)
(*                                                                           *)
(*   BB7_GENUS_SUM_ODD                                                       *)
(*   |- !J K K' c p0 l r.                                                    *)
(*        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\                      *)
(*        prime r /\ (r == 3) (mod 8) /\                                     *)
(*        ~(r IN bb_qset J K' K c p0 l) /\                                   *)
(*        (!q. q IN bb_qset J K' K c p0 l ==> ~legbit q (&r))                *)
(*        ==> ODD(tyz7_genus_sum (\d. if redei_odd d then 1 else 0)          *)
(*                  (nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q)))     *)
(*                                                                           *)
(* - By reciprocity r is a residue at every subdividing prime l q. So the    *)
(*   non-residues of l q among the other primes of D are the leaf q, if it   *)
(*   is present, and its centre (BBH_LEAF), and the summands in which a      *)
(*   present leaf is separated from its centre cancel modulo 2 (BBH_LINKS,   *)
(*   TYZ7_REDEI_SUM_CANCEL of H10/twist7moves.ml).                           *)
(*                                                                           *)
(* - In the remaining summands each star lies with its subdividing primes    *)
(*   in one factor (BBH_TO_CENTRE). The factor of r is not r alone, which    *)
(*   is 3 modulo 8. If the two stars lie in one factor, the summand is       *)
(*   (D,{}). If not, r lies with the second star, since h1 * r = 5 (mod 8),  *)
(*   and the summand is (h1,{r * h2}) (BBH_UNSPLIT, BBH_SETUP_UNSPLIT).      *)
(*                                                                           *)
(* - D is not redei_odd, the set {r} being in the kernel of its Redei        *)
(*   matrix (BBH_NOT_REDEI, from REDEI_ODD_ISOLATED_3). h1 is redei_odd      *)
(*   (BBG_STAR1 of H10/twistgenus.ml), and so is r * h2 (BBH_STAR2, from     *)
(*   REDEI_ODD_STAR_RESIDUE). So exactly one summand is left.                *)
(* ========================================================================= *)

needs "Elliptic/tyzgenus.ml";;
needs "Elliptic/tyzgenus7.ml";;
needs "H10/twistgenus.ml";;
needs "H10/twist7moves.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A residue modulo 8.                                                       *)
(* ------------------------------------------------------------------------- *)

let BBH_CONG8_5 = prove
 (`!n. (n == 5) (mod 8) ==> (n == 1) (mod 4) /\ 1 < n`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `1 < n <=> ~(n = 0) /\ ~(n = 1)`] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_CASES_TAC `n = 1` THEN
  ASM_REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `4`; `2`] MOD_MOD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The number D. For a prime r = 3 (mod 8) outside bb_qset J K' K c p0 l     *)
(* the product D of r and the primes of that set is odd and squarefree, its  *)
(* primes are r and the elements of the set, and D = h1 * (r * h2), where    *)
(* h1 = 7 and r * h2 = 1 modulo 8.                                           *)
(* ------------------------------------------------------------------------- *)

let BBH_QSET = prove
 (`!J K K' c p0 (l:num->num) r.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\
        prime r /\ (r == 3) (mod 8) /\ ~(r IN bb_qset J K' K c p0 l)
        ==> FINITE(r INSERT bb_qset J K' K c p0 l) /\
            squarefree(nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q)) /\
            ODD(nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q)) /\
            (!p. prime p /\
                 p divides
                 nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q) <=>
                 p IN r INSERT bb_qset J K' K c p0 l) /\
            nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q) =
            r * nproduct (bb_qset J K' K c p0 l) (\q. q) /\
            nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q) =
            nproduct (J UNION IMAGE l (J DELETE c)) (\q. q) *
            r * nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q) /\
            (nproduct (bb_qset J K' K c p0 l) (\q. q) == 5) (mod 8) /\
            (r * nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q) == 1)
            (mod 8) /\
            1 < r * nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(K':num->bool) SUBSET K` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[EMPTY_SUBSET; SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BB_QSET_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BBG_STARS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `r INSERT bb_qset J K' K c p0 (l:num->num)` BBG_PRIME_SET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; BBG_CONG_3];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_SIMP_TAC[FINITE_INSERT; NPRODUCT_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MULT_AC];
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `7 * 3` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONG_MULT THEN ASM_SIMP_TAC[];
      REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `3 * 3` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONG_MULT THEN ASM_SIMP_TAC[];
      REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV];
    ASM_SMT_TAC[BBG_CONG_3]]);;

(* ------------------------------------------------------------------------- *)
(* The non-residues of a subdividing prime. Let r = 3 (mod 8) be a prime     *)
(* outside bb_qset J K' K c p0 l that is a residue at every prime of the     *)
(* set. Then r is a residue at l q, since l q = 1 (mod 8) is one at r. So    *)
(* among r and the primes of the set other than l q, the non-residues of     *)
(* l q are the leaf q and its centre, as they are within the set (BBG_LEAF). *)
(* Moreover r is not the leaf q: a leaf in J is in the set, and a leaf q in  *)
(* K is a non-residue at l q.                                                *)
(* ------------------------------------------------------------------------- *)

let BBH_LEAF = prove
 (`!J K K' c p0 (l:num->num) r q.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        prime r /\ (r == 3) (mod 8) /\
        ~(r IN bb_qset J K' K c p0 l) /\
        (!q. q IN bb_qset J K' K c p0 l ==> ~legbit q (&r)) /\
        q IN (J DELETE c) UNION K
        ==> prime(l q) /\ (l q == 1) (mod 8) /\
            l q IN bb_qset J K' K c p0 l /\ ~(l q = r) /\ ~(q = r) /\
            (!p. p IN r INSERT bb_qset J K' K c p0 l /\ ~(p = l q)
                 ==> (legbit p (&(l q)) <=>
                      p = q \/ p = (if q IN J then c else p0)))`,
  ASM_SMT_TAC[BBG_LEAF; bb_setup; LEGBIT_MOD8_3; TZG_CONG8_1]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the cancellation. A link stays one when a prime is      *)
(* added at which the subdividing prime is a residue; so the leaves that     *)
(* are present, with their centres and their subdividing primes, are links   *)
(* in D as they are in the product of bb_qset J K' K c p0 l.                 *)
(* ------------------------------------------------------------------------- *)

let BBH_LINK_INSERT = prove
 (`!D l q z r.
        bbg_link D l q z /\ prime r /\ ~(r divides D) /\ ~legbit r (&l)
        ==> bbg_link (r * D) l q z`,
  ASM_SMT_TAC[bbg_link; PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME]);;

let BBH_LINKS = prove
 (`!J K K' c p0 (l:num->num) r.
        bb_setup J K c p0 l /\ K' SUBSET K /\
        prime r /\ (r == 3) (mod 8) /\
        ~(r IN bb_qset J K' K c p0 l) /\
        (!q. q IN bb_qset J K' K c p0 l ==> ~legbit q (&r))
        ==> (!q. q IN (J DELETE c) UNION K'
                 ==> bbg_link
                       (nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q))
                       (l q) q (if q IN J then c else p0)) /\
            (!q q'. q IN (J DELETE c) UNION K' /\ q' IN (J DELETE c) UNION K'
                    ==> ~(q' = l q) /\
                        ~((if q' IN J then c else p0) = l q))`,
  ASM_SMT_TAC[BBG_SETUP_LINKS; BBG_QSET; NPRODUCT_CLAUSES; BBH_LINK_INSERT;
    BBH_LEAF; bbg_link]);;

(* ------------------------------------------------------------------------- *)
(* D is not redei_odd: it is r times a number that is 1 modulo 4, at all of  *)
(* whose primes r is a residue. The product of r and of the second star is   *)
(* redei_odd: this is REDEI_ODD_STAR_RESIDUE for the star with centre p0,    *)
(* leaves K and subdividing primes l q, of which the leaves K' are present.  *)
(* ------------------------------------------------------------------------- *)

let BBH_NOT_REDEI = prove
 (`!J K K' c p0 (l:num->num) r.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\
        prime r /\ (r == 3) (mod 8) /\
        ~(r IN bb_qset J K' K c p0 l) /\
        (!q. q IN bb_qset J K' K c p0 l ==> ~legbit q (&r))
        ==> ~redei_odd(nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q))`,
  ASM_SMT_TAC[BBH_QSET; BBH_CONG8_5; BBG_QSET;
    REDEI_ODD_ISOLATED_3; TZG_CONG8_3]);;

let BBH_STAR2 = prove
 (`!J K K' c p0 (l:num->num) r.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\
        prime r /\ (r == 3) (mod 8) /\
        ~(r IN bb_qset J K' K c p0 l) /\
        (!q. q IN bb_qset J K' K c p0 l ==> ~legbit q (&r))
        ==> redei_odd(r * nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BBG_STARS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [bb_setup]) THEN
  SUBGOAL_THEN
   `r * nproduct (p0 INSERT (K' UNION IMAGE (l:num->num) K)) (\q. q) =
    nproduct (r INSERT p0 INSERT (K' UNION IMAGE l K)) (\q. q)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_UNION; FINITE_IMAGE;
      FINITE_EMPTY];
    ALL_TAC] THEN
  ASM_SMT_TAC[REDEI_ODD_STAR_RESIDUE; FUN_IN_IMAGE;
    TZG_CONG8_3; FINITE_EMPTY; NPRODUCT_CLAUSES; CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* A prime l between q and z lies with z in every summand in which q, if it  *)
(* is a prime of D at all, lies with z: the factor of l is redei_odd, so it  *)
(* contains a prime at which l is a non-residue (REDEI_ODD_NEIGHBOUR), and   *)
(* that prime is q or z.                                                     *)
(* ------------------------------------------------------------------------- *)

let BBH_TO_CENTRE = prove
 (`!D d0 s l q z.
        squarefree D /\ ODD D /\ (d0 == 7) (mod 8) /\ FINITE s /\
        (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
        d0 * nproduct s (\d. d) = D /\
        redei_odd d0 /\ (!d. d IN s ==> redei_odd d) /\
        prime l /\ (l == 1) (mod 8) /\ l divides D /\ prime q /\
        (!p. prime p /\ p divides D /\ ~(p = l)
             ==> (legbit p (&l) <=> p = q \/ p = z)) /\
        (q divides D
         ==> ?x. x IN d0 INSERT s /\ q divides x /\ z divides x)
        ==> ?x. x IN d0 INSERT s /\ l divides x /\ z divides x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TYZ7_GENUS_FACTORS) THEN
  ASM_SMT_TAC[BBG_ODD_DIVISOR; REDEI_ODD_NEIGHBOUR; DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* The summands without a separated leaf. A squarefree number is the         *)
(* product of its primes (BBH_PRIMES_NPRODUCT), and primes that all lie      *)
(* with one of them lie in one factor (BBH_GROUP). Now let the primes of D   *)
(* be those of S1, those of S2 and r = 3 (mod 8), the product of S1 being 7  *)
(* and that of S2 being 3 modulo 8, and let every prime of S1 lie with c1    *)
(* in S1 and every prime of S2 with c2 in S2, in factors x1 and x2. The      *)
(* factor of r is x1 or x2, since r is neither 7 nor 1 modulo 8; so there    *)
(* is no further factor. If x1 = x2, the summand is (D,{}). If not, r does   *)
(* not divide x1, since otherwise x2 would be the product of S2, which is 3  *)
(* modulo 8. So x1 is the product of S1, which is 7 modulo 8 and therefore   *)
(* is d0, and x2 is r times the product of S2 (BBH_UNSPLIT).                 *)
(* ------------------------------------------------------------------------- *)

let BBH_PRIMES_NPRODUCT = prove
 (`!x P. squarefree x /\ (!p. prime p /\ p divides x <=> p IN P)
         ==> nproduct P (\q. q) = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC RAND_CONV [SYM(MATCH_MP SQUAREFREE_EXPAND th)]) THEN
  ASM_SMT_TAC[EXTENSION]);;

let BBH_GROUP = prove
 (`!(t:num->bool) S c.
        (!p x y. prime p /\ x IN t /\ y IN t /\ p divides x /\ p divides y
                 ==> x = y) /\
        prime c /\ c IN S /\
        (!p. p IN S ==> ?x. x IN t /\ p divides x /\ c divides x)
        ==> ?x. x IN t /\ c divides x /\ !p. p IN S ==> p divides x`,
  MESON_TAC[]);;

let BBH_UNSPLIT = prove
 (`!D d0 s S1 S2 r c1 c2.
        squarefree D /\ (d0 == 7) (mod 8) /\ FINITE s /\
        (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
        d0 * nproduct s (\d. d) = D /\
        FINITE S2 /\ ~(r IN S2) /\
        (!p. prime p /\ p divides D <=> p IN S1 \/ p IN S2 \/ p = r) /\
        c1 IN S1 /\ c2 IN S2 /\
        (!p. p IN S1
             ==> ?x. x IN d0 INSERT s /\ p divides x /\ c1 divides x) /\
        (!p. p IN S2
             ==> ?x. x IN d0 INSERT s /\ p divides x /\ c2 divides x) /\
        (r == 3) (mod 8) /\
        (nproduct S1 (\q. q) == 7) (mod 8) /\
        (nproduct S2 (\q. q) == 3) (mod 8)
        ==> d0 = D /\ s = {} \/
            d0 = nproduct S1 (\q. q) /\ s = {r * nproduct S2 (\q. q)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TYZ7_GENUS_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 4 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!p. p IN S1 ==> prime p /\ p divides D) /\
    (!p. p IN S2 ==> prime p /\ p divides D) /\
    prime r /\ r divides D`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN d0 INSERT s ==> ~((x == 3) (mod 8))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BBG_CONG_7; TZG_CONG8_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime c1 /\ prime c2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`d0 INSERT (s:num->bool)`; `S1:num->bool`; `c1:num`]
    BBH_GROUP) THEN
  MP_TAC(SPECL [`d0 INSERT (s:num->bool)`; `S2:num->bool`; `c2:num`]
    BBH_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:num` o check
   (is_disj o fst o dest_imp o snd o dest_forall o concl)) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `x3:num = x1 \/ x3 = x2` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~a /\ ~b ==> F) ==> a \/ b`) THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x3:num`; `{r:num}`] BBH_PRIMES_NPRODUCT) THEN
    ASM_SMT_TAC[NPRODUCT_SING; DIVIDES_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:num. y IN d0 INSERT s ==> y = x1 \/ y = x2`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `y:num` PRIME_FACTOR) THEN ASM_SMT_TAC[DIVIDES_TRANS];
    ALL_TAC] THEN
  ASM_CASES_TAC `x1:num = x2` THENL
   [ASM_SMT_TAC[NPRODUCT_CLAUSES];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  UNDISCH_TAC `x3:num = x1 \/ x3 = x2` THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [MP_TAC(SPECL [`x2:num`; `S2:num->bool`] BBH_PRIMES_NPRODUCT) THEN
    ASM_SMT_TAC[DIVIDES_TRANS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x1:num`; `S1:num->bool`] BBH_PRIMES_NPRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[DIVIDES_TRANS];
    DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(SPECL [`x2:num`; `r INSERT (S2:num->bool)`]
    BBH_PRIMES_NPRODUCT) THEN
  ASM_SMT_TAC[NPRODUCT_CLAUSES; BBG_CONG_7; DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* The summands of D in which every present leaf lies with its centre:       *)
(* there is exactly one, with d0 the product of the first star and one       *)
(* further factor, r times the product of the second star. In such a         *)
(* summand every subdividing prime lies with the centre of its leaf          *)
(* (BBH_TO_CENTRE; a leaf q in K is a prime of D only if it is present), so  *)
(* that BBH_UNSPLIT applies, and (D,{}) is not among them because D is not   *)
(* redei_odd.                                                                *)
(* ------------------------------------------------------------------------- *)

let BBH_SETUP_UNSPLIT = prove
 (`!J K K' c p0 (l:num->num) r d0 s.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\
        prime r /\ (r == 3) (mod 8) /\
        ~(r IN bb_qset J K' K c p0 l) /\
        (!q. q IN bb_qset J K' K c p0 l ==> ~legbit q (&r))
        ==> ((d0 == 7) (mod 8) /\ FINITE s /\
             (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
             d0 * nproduct s (\d. d) =
             nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q) /\
             redei_odd d0 /\ (!d. d IN s ==> redei_odd d) /\
             (!q. q IN (J DELETE c) UNION K'
                  ==> ?x. x IN d0 INSERT s /\ q divides x /\
                          (if q IN J then c else p0) divides x) <=>
             d0 = nproduct (J UNION IMAGE l (J DELETE c)) (\q. q) /\
             s = {r * nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q)})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(K':num->bool) SUBSET K` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[EMPTY_SUBSET; SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BBG_SETUP_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BBH_QSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 2 ths) THEN
    STRIP_ASSUME_TAC(MATCH_MP (MESON[IN_INSERT]
     `(!p. prime p /\ p divides n <=> p IN r INSERT s)
      ==> (!p. p IN s ==> prime p /\ p divides n) /\ r divides n /\
          (!p. prime p /\ p divides n ==> p = r \/ p IN s)`) (el 3 ths)) THEN
    ASSUME_TAC(SYM(el 5 ths)) THEN
    ASSUME_TAC(el 7 ths) THEN ASSUME_TAC(el 8 ths)) THEN
  MP_TAC(SPEC_ALL BBG_STARS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP (MESON[IN_UNION]
     `!s t u:num->bool.
        s = t UNION u
        ==> (!x. x IN t ==> x IN s) /\ (!x. x IN u ==> x IN s) /\
            (!x. x IN s ==> x IN t \/ x IN u)`))
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(SPEC_ALL BBG_STAR1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BBH_STAR2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BBH_NOT_REDEI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(p0 INSERT (K' UNION IMAGE (l:num->num) K)) /\
    (!p. p IN J UNION IMAGE (l:num->num) (J DELETE c)
         ==> p divides nproduct (J UNION IMAGE l (J DELETE c)) (\q. q)) /\
    (!p. p IN p0 INSERT (K' UNION IMAGE (l:num->num) K)
         ==> p divides
             r * nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_UNION; FINITE_IMAGE; FINITE_INSERT;
     TZG_DIVIDES_NPRODUCT; FINITE_DELETE; DIVIDES_LMUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = nproduct (r INSERT bb_qset J K' K c p0 (l:num->num)) (\q. q)` THEN
  ABBREV_TAC
   `h1 = nproduct (J UNION IMAGE (l:num->num) (J DELETE c)) (\q. q)` THEN
  ABBREV_TAC
   `h2 = nproduct (p0 INSERT (K' UNION IMAGE (l:num->num) K)) (\q. q)` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPEC_ALL TYZ7_GENUS_FACTORS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS) THEN
    MP_TAC(SPECL
     [`D:num`; `d0:num`; `s:num->bool`;
      `J UNION IMAGE (l:num->num) (J DELETE c)`;
      `p0 INSERT (K' UNION IMAGE (l:num->num) K)`; `r:num`; `c:num`;
      `p0:num`] BBH_UNSPLIT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[];
        ASM_SMT_TAC[];
        ASM_REWRITE_TAC[IN_UNION];
        REWRITE_TAC[IN_INSERT];
        REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `p:num` THEN
        DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `x:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
        THENL
         [ASM_SMT_TAC[];
          MATCH_MP_TAC BBH_TO_CENTRE THEN
          MAP_EVERY EXISTS_TAC [`D:num`; `x:num`] THEN
          ASM_SMT_TAC[BBH_LEAF]];
        X_GEN_TAC `p:num` THEN GEN_REWRITE_TAC LAND_CONV [IN_INSERT] THEN
        REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
        DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `x:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))))
        THENL
         [REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          ASM_SMT_TAC[];
          MATCH_MP_TAC BBH_TO_CENTRE THEN
          MAP_EVERY EXISTS_TAC [`D:num`; `x:num`] THEN
          ASM_SMT_TAC[BBH_LEAF]]];
      ASM_SMT_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2;
                    NPRODUCT_SING] THEN
    X_GEN_TAC `q:num` THEN
    REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY; IN_UNION] THEN
    STRIP_TAC THENL
     [SUBGOAL_THEN `(q:num) IN J` ASSUME_TAC THENL
       [UNDISCH_TAC `(q:num) IN J DELETE c` THEN SIMP_TAC[IN_DELETE];
        ASM_SIMP_TAC[IN_UNION]];
      ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The genus sum of D is odd: its parity is that of the number of summands   *)
(* with all factors redei_odd in which every present leaf lies with its      *)
(* centre (TYZ7_REDEI_SUM_CANCEL), and there is exactly one of these.        *)
(* ------------------------------------------------------------------------- *)

let BB7_GENUS_SUM_ODD = prove
 (`!J K K' c p0 l r.
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K) /\
        prime r /\ (r == 3) (mod 8) /\
        ~(r IN bb_qset J K' K c p0 l) /\
        (!q. q IN bb_qset J K' K c p0 l ==> ~legbit q (&r))
        ==> ODD(tyz7_genus_sum (\d. if redei_odd d then 1 else 0)
                  (nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(K':num->bool) SUBSET K` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[EMPTY_SUBSET; SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BBH_QSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  MP_TAC(SPEC_ALL BBH_LINKS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE((J DELETE c) UNION K':num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BBG_SETUP_BASIC; FINITE_UNION; FINITE_DELETE; FINITE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q)`;
    `\q:num. if q IN J then c else p0:num`; `l:num->num`;
    `(J DELETE c) UNION K':num->bool`] TYZ7_REDEI_SUM_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{(d0,s) |
     (d0 == 7) (mod 8) /\ FINITE s /\
     (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
     d0 * nproduct s (\d. d) =
     nproduct (r INSERT bb_qset J K' K c p0 l) (\q. q) /\
     redei_odd d0 /\ (!d. d IN s ==> redei_odd d) /\
     (!q. q IN (J DELETE c) UNION K'
          ==> ?x. x IN d0 INSERT s /\ q divides x /\
                  (if q IN J then c else p0) divides x)} =
    {(nproduct (J UNION IMAGE l (J DELETE c)) (\q. q),
      {r * nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q)})}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_SMT_TAC[BBH_SETUP_UNSPLIT];
    REWRITE_TAC[CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV]);;
