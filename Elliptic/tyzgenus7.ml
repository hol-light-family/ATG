(* ========================================================================= *)
(* The sum of the genus criterion of Tian, Yuan and Zhang for congruent      *)
(* numbers D = 7 (mod 8) (Y. Tian, X. Yuan and S. Zhang, "Genus periods,     *)
(* genus points and congruent number problem", Asian J. Math. 21 (2017);     *)
(* Theorem 1.2 of the preprint arXiv:1411.4728, the first of its two sums),  *)
(* with the genus class numbers and after Redei's translation of their       *)
(* parities into Legendre symbols. The notions and the rules for             *)
(* D = 5 (mod 8) are in Elliptic/tyzgenus.ml and Elliptic/redei.ml.          *)
(*                                                                           *)
(* tyz7_genus_sum g D is the sum, over the factorizations D = d0 d1 ... dr   *)
(* with d0 = 7 and d1, ..., dr = 1 modulo 8, all factors greater than 1 and  *)
(* d1, ..., dr unordered, of the products of the g(d_i).                     *)
(* The criterion: a squarefree D = 7 (mod 8) for which the sum of the genus  *)
(* class numbers g(d) = #(2 Cl(Q(sqrt(-d)))) is odd is a congruent number.   *)
(* It is not stated in this file: it is the theorem TYZ7_GENUS_CRITERION of  *)
(* Congruent/comparison.ml. The criterion with redei_odd in the place of     *)
(* the parity of the genus class number is TYZ7_REDEI_CRITERION of           *)
(* H10/twist7points.ml, proved there from that theorem.                      *)
(*                                                                           *)
(* - The genus sum: its index set is finite (TYZ7_GENUS_INDEX_FINITE), its   *)
(*   parity depends only on the parities of g at the divisors of D           *)
(*   (TYZ7_GENUS_SUM_PARITY), and for the indicator of redei_odd it is odd   *)
(*   iff the number of factorizations all of whose factors are redei_odd is  *)
(*   odd (TYZ7_REDEI_SUM_ODD). The factors of a summand of a squarefree D    *)
(*   exceed 1, are squarefree and pairwise coprime, and every prime of D     *)
(*   divides exactly one of them (TYZ7_GENUS_FACTORS).                       *)
(* - The two forms of the criterion have equivalent hypotheses: the          *)
(*   divisors d > 1 of a squarefree D = 7 (mod 8) are odd and squarefree, so *)
(*   by Redei's theorem (REDEI_GENUS_PARITY) the sum of the genus class      *)
(*   numbers and the sum of the indicators of redei_odd have the same parity *)
(*   (TYZ7_GENUS_SUM_REDEI).                                                 *)
(* - Rules for redei_odd. The symbol [-1/r] and the reciprocity law for a    *)
(*   prime r = 3 (mod 4) (LEGBIT_MOD4_3). In a redei_odd number a prime      *)
(*   l = 1 (mod 8) is a non-residue at another prime of the number           *)
(*   (REDEI_ODD_NEIGHBOUR). For a prime r = 3 (mod 4) and a squarefree       *)
(*   h = 1 (mod 4), h > 1, prime to r: r h is not redei_odd if r is a        *)
(*   residue at every prime of h (REDEI_ODD_ISOLATED_3). The product of the  *)
(*   primes of a star with centre z = 3 (mod 8) and subdivided edges, of     *)
(*   whose leaves only a subset with product 1 modulo 8 is present, and of   *)
(*   a prime r = 3 (mod 4) that is a residue at each of them, is redei_odd   *)
(*   (REDEI_ODD_STAR_RESIDUE).                                               *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/monskycon.ml";;
needs "Elliptic/tyzgenus.ml";;
needs "Elliptic/redei.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_tyzgenus7_iface = !the_interface;;
let ellport_tyzgenus7_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sum of the criterion.                                                 *)
(* ------------------------------------------------------------------------- *)

let tyz7_genus_sum = new_definition
 `tyz7_genus_sum (g:num->num) (D:num) =
        nsum {(d0,s) | (d0 == 7) (mod 8) /\ FINITE s /\
                       (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
                       d0 * nproduct s (\d. d) = D}
             (\(d0,s). g d0 * nproduct s g)`;;

(* ------------------------------------------------------------------------- *)
(* The parity of the genus sum. Every factor of a summand divides D and      *)
(* exceeds 1; the sum is odd iff the number of summands all of whose         *)
(* factors have an odd value of g is odd.                                    *)
(* ------------------------------------------------------------------------- *)

let TYZ7_GENUS_INDEX_FINITE = prove
 (`!D. ~(D = 0)
       ==> FINITE {(d0,s) |
                   (d0 == 7) (mod 8) /\ FINITE s /\
                   (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
                   d0 * nproduct s (\d. d) = D}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{d | d divides D} CROSS {s | s SUBSET {d | d divides D}}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_POWERSET; FINITE_DIVISORS];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_CROSS; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [CONV_TAC NUMBER_RULE;
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TZG_DIVIDES_NPRODUCT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE]);;

let TZH_GENUS_SUM_ODD = prove
 (`!g D. ~(D = 0)
         ==> (ODD(tyz7_genus_sum g D) <=>
              ODD(CARD {(d0,s) |
                        (d0 == 7) (mod 8) /\ FINITE s /\
                        (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
                        d0 * nproduct s (\d. d) = D /\
                        ODD(g d0) /\ (!d. d IN s ==> ODD(g d))}))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tyz7_genus_sum; TZG_ODD_NSUM; TYZ7_GENUS_INDEX_FINITE] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`d0:num`; `s:num->bool`] THEN
  GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[ODD_MULT; TZG_ODD_NPRODUCT]);;

let TYZ7_GENUS_SUM_PARITY = prove
 (`!g g' D.
        ~(D = 0) /\
        (!d. d divides D /\ 1 < d ==> (ODD(g d) <=> ODD(g' d)))
        ==> (ODD(tyz7_genus_sum g D) <=> ODD(tyz7_genus_sum g' D))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TZH_GENUS_SUM_ODD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`d0:num`; `s:num->bool`] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ c /\ d /\ e ==> (x <=> y))
    ==> (a /\ c /\ d /\ e /\ x <=> a /\ c /\ d /\ e /\ y)`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(ODD(g(d0:num)) <=> ODD(g' d0)) /\
    (!d:num. d IN s ==> (ODD(g d) <=> ODD(g' d)))`
   (fun th -> SIMP_TAC[th]) THEN
  CONJ_TAC THEN TRY(X_GEN_TAC `d:num` THEN DISCH_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[TZG_CONG8_GT1] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THENL
   [CONV_TAC NUMBER_RULE;
    MP_TAC(SPEC_ALL TZG_DIVIDES_NPRODUCT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE]);;

let TYZ7_REDEI_SUM_ODD = prove
 (`!D. ~(D = 0)
       ==> (ODD(tyz7_genus_sum (\d. if redei_odd d then 1 else 0) D) <=>
            ODD(CARD {(d0,s) |
                      (d0 == 7) (mod 8) /\ FINITE s /\
                      (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
                      d0 * nproduct s (\d. d) = D /\
                      redei_odd d0 /\ (!d. d IN s ==> redei_odd d)}))`,
  SIMP_TAC[TZH_GENUS_SUM_ODD; SNV_ODD_COND]);;

(* ------------------------------------------------------------------------- *)
(* The anatomy of a summand (d0,s) of a squarefree D: d0 is not in s; the    *)
(* factors, d0 and the members of s, exceed 1, are squarefree divisors of D  *)
(* and pairwise coprime, their product is D, and every prime of D divides    *)
(* exactly one of them.                                                      *)
(* ------------------------------------------------------------------------- *)

let TYZ7_GENUS_FACTORS = prove
 (`!D d0 s.
        squarefree D /\ (d0 == 7) (mod 8) /\ FINITE s /\
        (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
        d0 * nproduct s (\d. d) = D
        ==> ~(d0 IN s) /\
            (!x. x IN d0 INSERT s ==> 1 < x /\ x divides D /\ squarefree x) /\
            (!x y. x IN d0 INSERT s /\ y IN d0 INSERT s /\ ~(x = y)
                   ==> coprime(x,y)) /\
            nproduct (d0 INSERT s) (\x. x) = D /\
            (!p. prime p /\ p divides D
                 ==> ?x. x IN d0 INSERT s /\ p divides x) /\
            (!p x y. prime p /\ x IN d0 INSERT s /\ y IN d0 INSERT s /\
                     p divides x /\ p divides y
                     ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 < d0 /\ ~(d0 IN s)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!x. x IN d0 INSERT s ==> 1 < x /\ x divides D /\ squarefree x) /\
    (!x y. x IN d0 INSERT s /\ y IN d0 INSERT s /\ ~(x = y)
           ==> coprime(x,y)) /\
    nproduct (d0 INSERT s) (\x. x) = D`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `squarefree D` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[SQUAREFREE_MUL; SQUAREFREE_NPRODUCT; COPRIME_NPRODUCT_EQ;
      pairwise] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:num` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THENL
       [CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC(NUMBER_RULE
         `!x a p:num. x divides p ==> x divides a * p`) THEN
        ASM_SIMP_TAC[TZG_DIVIDES_NPRODUCT]];
      ASM_SMT_TAC[COPRIME_SYM];
      ASM_SIMP_TAC[NPRODUCT_CLAUSES]];
    ALL_TAC] THEN
  ASM_SMT_TAC[COPRIME_NPRODUCT_EQ; PRIME_COPRIME_EQ;
    FINITE_INSERT; COPRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The two criteria. The genus sum of a squarefree D = 7 (mod 8) runs over   *)
(* divisors d > 1 of D, which are odd and squarefree, and its parity depends *)
(* only on the parities of the genus class numbers of these d; by Redei's    *)
(* theorem the genus class number of d is odd iff d is redei_odd. So the     *)
(* hypotheses of the criterion in class group form and in Redei's form are   *)
(* equivalent.                                                               *)
(* ------------------------------------------------------------------------- *)

let TZH_CONG8_ODD = prove
 (`!D d. (D == 7) (mod 8) /\ d divides D ==> ODD d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides])) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ODD(d * k)` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[ODD_MOD; CONG] THEN
    ONCE_REWRITE_TAC[GSYM(SPECL [`d * k:num`; `2`; `4`] MOD_MOD)] THEN
    ASM_SMT_TAC[];
    SIMP_TAC[ODD_MULT]]);;

let TYZ7_GENUS_SUM_REDEI = prove
 (`!D. squarefree D /\ (D == 7) (mod 8)
       ==> (ODD(tyz7_genus_sum genus_class_number D) <=>
            ODD(tyz7_genus_sum (\d. if redei_odd d then 1 else 0) D))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TYZ7_GENUS_SUM_PARITY THEN
  ASM_SMT_TAC[SQUAREFREE_0; REDEI_GENUS_PARITY; SQUAREFREE_DIVISOR;
    TZH_CONG8_ODD]);;

(* ------------------------------------------------------------------------- *)
(* The Legendre bit [-1/r] and the reciprocity law for a prime r = 3         *)
(* (mod 4).                                                                  *)
(* ------------------------------------------------------------------------- *)

let LEGBIT_MOD4_3 = prove
 (`!r. prime r /\ (r == 3) (mod 4)
       ==> legbit r (-- &1) /\
           !q. prime q /\ ~(q = 2) /\ ~(q = r)
               ==> (legbit r (&q) <=> ~(legbit q (&r) <=> legbit q (-- &1)))`,
  ASM_SMT_TAC[CONG; TZG_LEGBIT_MINUS1; LEGBIT_RECIPROCITY]);;

(* ------------------------------------------------------------------------- *)
(* The first deletion rule read backwards: in a redei_odd number x a prime   *)
(* l = 1 (mod 8) of x is a non-residue at another prime of x. Otherwise l    *)
(* is a residue at every prime of x / l, and x is not redei_odd.             *)
(* ------------------------------------------------------------------------- *)

let REDEI_ODD_NEIGHBOUR = prove
 (`!x l. squarefree x /\ ODD x /\ redei_odd x /\
         prime l /\ (l == 1) (mod 8) /\ l divides x
         ==> ?p. prime p /\ p divides x /\ ~(p = l) /\ legbit p (&l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SQUAREFREE_MUL]) THEN
  SUBGOAL_THEN `~(l divides h) /\ ODD h` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_COPRIME_EQ; ODD_MULT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL REDEI_ODD_ISOLATED) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `p divides h` THEN CONV_TAC NUMBER_RULE;
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A prime r = 3 (mod 4) that is a residue at every prime of a squarefree    *)
(* h = 1 (mod 4), h > 1, prime to r: the vector U = {r} is in the kernel of  *)
(* the matrix of r h. The row of a prime q of h is its row for h and the     *)
(* empty set, plus the term [r/q], which vanishes. The row of r is the       *)
(* count of the primes j of h with [j/r] = -1; by reciprocity these are the  *)
(* primes j = 3 (mod 4) of h, and their number is even as h = 1 (mod 4).     *)
(* The vector is not trivial since h has a prime.                            *)
(* ------------------------------------------------------------------------- *)

let REDEI_ODD_ISOLATED_3 = prove
 (`!h r. squarefree h /\ (h == 1) (mod 4) /\ 1 < h /\
         prime r /\ (r == 3) (mod 4) /\ ~(r divides h) /\
         (!q. prime q /\ q divides h ==> ~legbit q (&r))
         ==> ~redei_odd(r * h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD h` ASSUME_TAC THENL
   [UNDISCH_TAC `(h == 1) (mod 4)` THEN REWRITE_TAC[ODD_MOD; CONG] THEN
    ONCE_REWRITE_TAC[GSYM(SPECL [`h:num`; `2`; `2`] MOD_MOD)] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `h:num` TZG_ODD_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`r:num`; `h:num`] TZG_PRIMES_INSERT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `h:num` SQUAREFREE_EXPAND) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(r IN {q | prime q /\ q divides h}) /\
    (!q. q IN {q | prime q /\ q divides h} ==> ~legbit q (&r)) /\
    ~({q | prime q /\ q divides h} = {})`
  MP_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; EXTENSION; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[PRIME_FACTOR; ARITH_RULE `1 < h ==> ~(h = 1)`];
    ALL_TAC] THEN
  ABBREV_TAC `Q = {q | prime q /\ q divides h}` THEN
  POP_ASSUM(K ALL_TAC) THEN STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP TZG_REDEI_ODD_SET th]) THEN
  SUBGOAL_THEN `~monsky_row (r INSERT Q) {r} r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MONSKY_ROW_INSERT_SELF] THEN
    SUBGOAL_THEN
     `{j | j IN Q /\ legbit r (&j) /\ ~(j IN {r} <=> r IN {r})} =
      {j | j IN Q /\ legbit j (-- &1)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[LEGBIT_MOD4_3];
      ASM_SIMP_TAC[SNQ_COUNT_MINUS1] THEN ASM_MESON_TAC[TZG_CONG4]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`{r:num}`; `F`]) THEN
  ASM_SIMP_TAC[FORALL_IN_INSERT; MONSKY_ROW_INSERT;
               SET_RULE `{r:num} DELETE r = {}`; TZG_MONSKY_ROW_EMPTY] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A star with a prime that is a residue at each of its primes. The centre   *)
(* is z = 3 (mod 8), the leaves are L, on the edge from z to the leaf q      *)
(* there is a prime m q = 1 (mod 8) as in REDEI_ODD_STAR, only the leaves    *)
(* of a subset L' with product 1 modulo 8 are present (for the others the    *)
(* prime m q hangs from z), and r = 3 (mod 4) is a prime that is a residue   *)
(* at z, at the leaves of L' and at the primes m q. The product d of all     *)
(* these primes is redei_odd. For a kernel pair (U,e) write x_p for the      *)
(* membership of p in U; then                                                *)
(*                                                                           *)
(* - the row of m q reads (x_z + x_mq) + [q in L'] (x_q + x_mq) = 0, so      *)
(*   x_q = x_z for q in L' and x_mq = x_z for q outside L';                  *)
(* - the row of a leaf q in L' reads x_mq + x_z = e [2/q];                   *)
(* - the row of z is the sum of the x_mq + x_z over all leaves, which is e   *)
(*   times the number of q in L' with [2/q] = -1; this number is even, and   *)
(*   the right-hand side is e [2/z] = e. So e is false, and x_mq = x_z for   *)
(*   all leaves;                                                             *)
(* - the row of r reads (x_z + x_r) (1 + N) = 0, where N, the number of q    *)
(*   in L' with q = 3 (mod 4), is even: by reciprocity the non-residues of   *)
(*   r among the other primes are those that are 3 modulo 4.                 *)
(*                                                                           *)
(* So U is empty or everything. The symbols among z and the leaves are       *)
(* arbitrary.                                                                *)
(* ------------------------------------------------------------------------- *)

(* A count over the primes of the star and r splits over the four parts.     *)

let TZH_STAR_CARD_SPLIT = prove
 (`!z r L L' (m:num->num) P.
        FINITE L /\ L' SUBSET L /\ ~(z IN L) /\
        (!q. q IN L ==> ~(m q = z) /\ ~(m q IN L)) /\
        (!q q'. q IN L /\ q' IN L /\ m q = m q' ==> q = q') /\
        ~(r IN z INSERT (L' UNION IMAGE m L))
        ==> CARD {j | j IN r INSERT z INSERT (L' UNION IMAGE m L) /\ P j} =
            (if P r then 1 else 0) + (if P z then 1 else 0) +
            CARD {j | j IN L' /\ P j} + CARD {q | q IN L /\ P(m q)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num->num`; `L:num->bool`; `P:num->bool`]
    SNW_CARD_IMAGE_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM(K ALL_TAC o SPECL [`z:num`; `z:num`]) THEN
  SUBGOAL_THEN
   `r INSERT z INSERT (L' UNION IMAGE (m:num->num) L) =
    {r} UNION {z} UNION L' UNION IMAGE m L /\
    DISJOINT {r} ({z} UNION L' UNION IMAGE (m:num->num) L) /\
    DISJOINT {z} (L' UNION IMAGE (m:num->num) L) /\
    DISJOINT L' (IMAGE (m:num->num) L)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SNW_CARD_UNION_RESTRICT; FINITE_UNION; FINITE_IMAGE;
               FINITE_SING; SNW_CARD_SING_RESTRICT; FINITE_SUBSET]);;

let TZH_STAR_ROW_SPLIT = prove
 (`!z r L L' (m:num->num) U.
        FINITE L /\ L' SUBSET L /\ ~(z IN L) /\
        (!q. q IN L ==> ~(m q = z) /\ ~(m q IN L)) /\
        (!q q'. q IN L /\ q' IN L /\ m q = m q' ==> q = q') /\
        ~(r IN z INSERT (L' UNION IMAGE m L))
        ==> !i. monsky_row (r INSERT z INSERT (L' UNION IMAGE m L)) U i <=>
                ODD((if ~(r = i) /\ legbit i (&r) /\ ~(r IN U <=> i IN U)
                     then 1 else 0) +
                    (if ~(z = i) /\ legbit i (&z) /\ ~(z IN U <=> i IN U)
                     then 1 else 0) +
                    CARD {j | j IN L' /\ ~(j = i) /\ legbit i (&j) /\
                              ~(j IN U <=> i IN U)} +
                    CARD {q | q IN L /\ ~(m q = i) /\ legbit i (&(m q)) /\
                              ~(m q IN U <=> i IN U)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[monsky_row] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TZH_STAR_CARD_SPLIT THEN ASM_REWRITE_TAC[]);;

(* The parity of a sum of four terms of which some vanish.                   *)

let TZH_ODD_SUM_23 = prove
 (`!a1 a2 a3 a4 r2 r3.
        a1 = 0 /\ (ODD a2 <=> r2) /\ (ODD a3 <=> r3) /\ a4 = 0
        ==> (ODD(a1 + a2 + a3 + a4) <=> ~(r2 <=> r3))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ODD_ADD; ODD]);;

let TZH_ODD_SUM_4 = prove
 (`!a1 a2 a3 a4 r4.
        a1 = 0 /\ a2 = 0 /\ a3 = 0 /\ (ODD a4 <=> r4)
        ==> (ODD(a1 + a2 + a3 + a4) <=> r4)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ODD_ADD; ODD]);;

let TZH_ODD_SUM_2 = prove
 (`!a1 a2 a3 a4 r2.
        a1 = 0 /\ (ODD a2 <=> r2) /\ ~ODD a3 /\ a4 = 0
        ==> (ODD(a1 + a2 + a3 + a4) <=> r2)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ODD_ADD; ODD]);;

let REDEI_ODD_STAR_RESIDUE = prove
 (`!z r L L' (m:num->num).
        FINITE L /\ L' SUBSET L /\
        prime z /\ (z == 3) (mod 8) /\ ~(z IN L) /\
        (!q. q IN L
             ==> prime q /\ ~(q = 2) /\ prime(m q) /\ (m q == 1) (mod 8) /\
                 ~(m q = z) /\ ~(m q IN L)) /\
        (!q q'. q IN L /\ q' IN L /\ m q = m q' ==> q = q') /\
        (!q x. q IN L /\ x IN z INSERT L
               ==> (legbit x (&(m q)) <=> x = z \/ x = q) /\
                   (legbit (m q) (&x) <=> x = z \/ x = q)) /\
        (!q q'. q IN L /\ q' IN L /\ ~(q = q')
                ==> ~legbit (m q') (&(m q))) /\
        (nproduct L' (\q. q) == 1) (mod 8) /\
        prime r /\ (r == 3) (mod 4) /\
        ~(r IN z INSERT (L' UNION IMAGE m L)) /\
        (!x. x IN z INSERT (L' UNION IMAGE m L) ==> ~legbit x (&r))
        ==> redei_odd(nproduct (r INSERT z INSERT (L' UNION IMAGE m L))
                               (\q. q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* The primes are distinct.                                                *)
  SUBGOAL_THEN
   `FINITE(L':num->bool) /\ ~(r = z) /\
    (!q:num. q IN L' ==> q IN L /\ ~(q = r)) /\
    (!q. q IN L ==> ~((m:num->num) q = r) /\ ~(q = z)) /\
    (!q q'. q IN L /\ q' IN L ==> ~((m:num->num) q = q')) /\
    (!q q'. q IN L /\ q' IN L ==> ((m:num->num) q = m q' <=> q = q'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ASM SET_TAC[]];
    ALL_TAC] THEN
  (* The symbols: r is a residue everywhere; [-1/p] and [2/p] at z and at    *)
  (* the primes m q; the residues modulo r; the symbols of the star.         *)
  UNDISCH_TAC
   `!x. x IN z INSERT (L' UNION IMAGE (m:num->num) L) ==> ~legbit x (&r)` THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `z:num` LEGBIT_MOD8_3) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPEC `nproduct (L':num->bool) (\q. q)` TZG_CONG8_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(z = 2) /\
    (!q. q IN L' ==> prime q /\ ~(q = 2)) /\
    (!q. q IN L
         ==> ~legbit ((m:num->num) q) (-- &1) /\ ~legbit (m q) (&2) /\
             ~(m q = 2))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TZG_CONG8_3; LEGBIT_MOD8_1; TZG_CONG8_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `legbit r (&z) /\
    (!q. q IN L' ==> (legbit r (&q) <=> legbit q (-- &1))) /\
    (!q. q IN L ==> ~legbit r (&((m:num->num) q)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LEGBIT_MOD4_3];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q. q IN L
         ==> legbit z (&((m:num->num) q)) /\ legbit (m q) (&z)) /\
    (!q q'. q IN L /\ q' IN L
            ==> (legbit q' (&((m:num->num) q)) <=> q' = q) /\
                (legbit (m q) (&q') <=> q' = q)) /\
    (!q q'. q IN L /\ q' IN L /\ ~(q = q')
            ==> ~legbit ((m:num->num) q) (&(m q')))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  (* The prime support, a kernel pair (U,e), and its rows as counts.         *)
  MP_TAC(SPEC `r INSERT z INSERT (L' UNION IMAGE (m:num->num) L)`
    SNC_PRIME_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_UNION; FINITE_IMAGE; FORALL_IN_INSERT;
                 FORALL_IN_UNION; FORALL_IN_IMAGE];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP TZG_REDEI_ODD_SET th]) THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL TZH_STAR_ROW_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
  ABBREV_TAC `S = r INSERT z INSERT (L' UNION IMAGE (m:num->num) L)` THEN
  DISCH_THEN(LABEL_TAC "split") THEN
  (* The row of m q.                                                         *)
  SUBGOAL_THEN
   `!q. q IN L
        ==> (monsky_row S U ((m:num->num) q) <=>
             ~(~(z IN U <=> m q IN U) <=>
               q IN L' /\ ~(q IN U <=> m q IN U)))`
  (LABEL_TAC "v1") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "split" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC TZH_ODD_SUM_23 THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[SNV_ODD_COND];
      SUBGOAL_THEN
       `{j | j IN L' /\ ~(j = (m:num->num) q) /\ legbit (m q) (&j) /\
             ~(j IN U <=> m q IN U)} =
        {j | j IN L' /\ q = j /\ ~(j IN U <=> m q IN U)}`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[];
        REWRITE_TAC[SNV_ODD_CARD_EQ]];
      MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  (* The rows of a present leaf, of z and of r, for a vector that is         *)
  (* constant on z and the present leaves.                                   *)
  SUBGOAL_THEN
   `(!j:num. j IN L' ==> (j IN U <=> z IN U))
    ==> (!q. q IN L'
             ==> (monsky_row S U q <=>
                  ~((m:num->num) q IN U <=> z IN U))) /\
        (monsky_row S U z <=>
         ODD(CARD {q | q IN L /\ ~((m:num->num) q IN U <=> z IN U)})) /\
        (monsky_row S U r <=> ~(z IN U <=> r IN U))`
  (LABEL_TAC "v") THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      USE_THEN "split" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC TZH_ODD_SUM_4 THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
        SUBGOAL_THEN
         `{q' | q' IN L /\ ~((m:num->num) q' = q) /\ legbit q (&(m q')) /\
                ~(m q' IN U <=> q IN U)} =
          {q' | q' IN L /\ q = q' /\ ~(m q' IN U <=> q IN U)}`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[];
          ASM_SIMP_TAC[SNV_ODD_CARD_EQ]]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "split" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC TZH_ODD_SUM_4 THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        REWRITE_TAC[];
        MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[];
        AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[]];
      USE_THEN "split" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC TZH_ODD_SUM_2 THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[];
        ASM_SIMP_TAC[SNV_ODD_COND];
        SUBGOAL_THEN
         `{j | j IN L' /\ ~(j = r) /\ legbit r (&j) /\
               ~(j IN U <=> r IN U)} =
          {j | j IN L' /\ legbit j (-- &1) /\ ~(z IN U <=> r IN U)}`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[];
          ASM_SIMP_TAC[SNV_ODD_CARD_CONST2; SNQ_COUNT_MINUS1]];
        MATCH_MP_TAC SNW_RESTRICT_EMPTY THEN ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  (* The kernel equations: first the rows of the primes m q.                 *)
  REMOVE_THEN "split" (K ALL_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "rr") (CONJUNCTS_THEN2 (LABEL_TAC "rz")
     (CONJUNCTS_THEN2 (LABEL_TAC "rl") (LABEL_TAC "rm")))))) THEN
  SUBGOAL_THEN
   `!q. q IN L
        ==> (~(z IN U <=> (m:num->num) q IN U) <=>
             q IN L' /\ ~(q IN U <=> m q IN U))`
  (LABEL_TAC "a1") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:num. j IN L' ==> (j IN U <=> z IN U)`
  (LABEL_TAC "c") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "v" (fun th -> USE_THEN "c" (fun c ->
    CONJUNCTS_THEN2 (LABEL_TAC "v2") (CONJUNCTS_THEN2 (LABEL_TAC "v3")
     (LABEL_TAC "v4")) (MATCH_MP th c))) THEN
  (* The row of z, with the rows of the present leaves: e is false.          *)
  SUBGOAL_THEN `~e` ASSUME_TAC THENL
   [REMOVE_THEN "rz" MP_TAC THEN REMOVE_THEN "v3" SUBST1_TAC THEN
    SUBGOAL_THEN
     `{q | q IN L /\ ~((m:num->num) q IN U <=> z IN U)} =
      {q | q IN L' /\ legbit q (&2) /\ e}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[SNV_ODD_CARD_CONST2; LEGBIT_COUNT_TWO]];
    ALL_TAC] THEN
  (* So the vector is constant on the primes m q, and by the row of r also   *)
  (* on r.                                                                   *)
  SUBGOAL_THEN `!q. q IN L ==> ((m:num->num) q IN U <=> z IN U)`
  (LABEL_TAC "d") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:num) IN U <=> z IN U` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
  MATCH_MP_TAC(SET_RULE
   `!U (z:num) r A B.
        U SUBSET r INSERT z INSERT (A UNION B) /\ (r IN U <=> z IN U) /\
        (!j. j IN A ==> (j IN U <=> z IN U)) /\
        (!j. j IN B ==> (j IN U <=> z IN U))
        ==> U = {} \/ U = r INSERT z INSERT (A UNION B)`) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_tyzgenus7_iface;;
type_invention_error := ellport_tyzgenus7_tie;;
