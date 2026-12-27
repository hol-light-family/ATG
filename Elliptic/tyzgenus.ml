(* ========================================================================= *)
(* Notions for the genus criterion of Tian, Yuan and Zhang for congruent     *)
(* numbers ("Genus periods, genus points and congruent number problem",      *)
(* Asian J. Math. 21 (2017)): the genus class numbers, Redei's translation   *)
(* of their parity into Legendre symbols, and the stars of primes of         *)
(* Bhargava and Burungale, "A Diophantine definition of Z in Q".             *)
(*                                                                           *)
(* genus_class_number d = #(2 Cl(Q(sqrt(-d)))), the number of squares in the *)
(* ideal class group.                                                        *)
(*                                                                           *)
(* redei_odd d: the Redei matrix of d (monsky_row of Elliptic/monsky.ml on   *)
(* the primes of d) has only the trivial kernel vectors; for d = 1 (mod 4)   *)
(* with the column of the symbols [2/p] adjoined. By Redei's theorem this    *)
(* says that genus_class_number d is odd.                                    *)
(*                                                                           *)
(* bb_setup J K c p0 l: two stars of primes, one on J with centre c, one     *)
(* with centre p0 = 3 (mod 8) and leaves K, each edge subdivided by a prime  *)
(* l q = 1 (mod 8) (q the leaf of the edge) that is a non-residue exactly    *)
(* at the two ends of its edge; bb_qset J K' K c p0 l is the set of all      *)
(* these primes with the leaves K' in the place of K.                        *)
(*                                                                           *)
(* The file proves the elementary facts about these notions.                 *)
(*                                                                           *)
(* - Primes in a prescribed odd class modulo 8 with prescribed Legendre      *)
(*   symbols at finitely many odd primes, from Dirichlet's theorem           *)
(*   (REALIZE_LEGBITS_MOD8); the symbols [-1/r] and [2/r] and the            *)
(*   reciprocity law for primes r = 1 and r = 3 modulo 8 (LEGBIT_MOD8_1,     *)
(*   LEGBIT_MOD8_3); the parity of the number of primes q of a finite set    *)
(*   at which 2 is a non-residue (LEGBIT_COUNT_TWO).                         *)
(* - The rows of the Redei matrix when a prime is added to the index set     *)
(*   (MONSKY_ROW_INSERT, MONSKY_ROW_INSERT_SELF).                            *)
(* - Rules for redei_odd. For a prime l = 1 (mod 8) and an odd h prime to    *)
(*   l: l h does not have it if l is a residue at every prime of h           *)
(*   (REDEI_ODD_ISOLATED), and l h has it exactly when h has it if l is a    *)
(*   non-residue at exactly one prime of h (REDEI_ODD_PENDANT); these are    *)
(*   the two deletion rules of Bhargava and Burungale. The product of the    *)
(*   primes of a star with subdivided edges has it when it is 3 modulo 4     *)
(*   (REDEI_ODD_STAR).                                                       *)
(* - Parities: a sum of natural numbers over a finite set is odd iff the     *)
(*   number of its odd terms is odd, and a product is odd iff all its        *)
(*   factors are (TZG_ODD_NSUM, TZG_ODD_NPRODUCT).                           *)
(* - The set bb_qset of a setup is a finite set of odd primes                *)
(*   (BB_QSET_PRIMES).                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 43 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/algebra.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/monskycon.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_tyzgenus_iface = !the_interface;;
let ellport_tyzgenus_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The genus class number.                                                   *)
(* ------------------------------------------------------------------------- *)

let genus_class_number = new_definition
 `genus_class_number (d:num) =
        CARD {group_pow
                (class_group(ring_of_integers
                   (quadratic_ring rational_field (&0:real,--(&d:real)))))
                c 2 | c |
              c IN group_carrier
                (class_group(ring_of_integers
                   (quadratic_ring rational_field (&0:real,--(&d:real)))))}`;;

(* ------------------------------------------------------------------------- *)
(* Redei's condition.                                                        *)
(* ------------------------------------------------------------------------- *)

let redei_odd = new_definition
 `redei_odd (d:num) <=>
        !U e. U SUBSET {q | prime q /\ q divides d} /\
              (e ==> (d == 1) (mod 4)) /\
              (!p. prime p /\ p divides d
                   ==> (monsky_row {q | prime q /\ q divides d} U p <=>
                        e /\ legbit p (&2:int)))
              ==> ~e /\ (U = {} \/ U = {q | prime q /\ q divides d})`;;

(* ------------------------------------------------------------------------- *)
(* The two stars of primes.                                                  *)
(* ------------------------------------------------------------------------- *)

let bb_qset = new_definition
 `bb_qset (J:num->bool) (K':num->bool) (K:num->bool) (c:num) (p0:num)
          (l:num->num) =
        J UNION K' UNION {p0} UNION IMAGE l ((J DELETE c) UNION K)`;;

let bb_setup = new_definition
 `bb_setup (J:num->bool) (K:num->bool) (c:num) (p0:num) (l:num->num) <=>
        FINITE J /\ FINITE K /\ DISJOINT J K /\ c IN J /\
        (!q. q IN J UNION K ==> prime q /\ ~(q = 2)) /\
        (nproduct J (\q. q) == 7) (mod 8) /\
        (nproduct K (\q. q) == 1) (mod 8) /\
        (!p. p IN J ==> ~legbit p (&(nproduct K (\q. q)):int)) /\
        (!q. q IN K ==> ~legbit q (&(nproduct J (\q. q)):int)) /\
        (!q. q IN (J DELETE c) UNION K
             ==> prime(l q) /\ (l q == 1) (mod 8) /\ ~(l q IN J UNION K)) /\
        (!q q'. q IN (J DELETE c) UNION K /\ q' IN (J DELETE c) UNION K /\
                l q = l q'
                ==> q = q') /\
        prime p0 /\ (p0 == 3) (mod 8) /\
        ~(p0 IN J UNION K UNION IMAGE l ((J DELETE c) UNION K)) /\
        (!q r. q IN J DELETE c /\ r IN J UNION K
               ==> (legbit r (&(l q):int) <=> r = c \/ r = q) /\
                   (legbit (l q) (&r:int) <=> r = c \/ r = q)) /\
        (!q r. q IN K /\ r IN J UNION K
               ==> (legbit r (&(l q):int) <=> r = q) /\
                   (legbit (l q) (&r:int) <=> r = q)) /\
        (!q q'. q IN (J DELETE c) UNION K /\ q' IN (J DELETE c) UNION K /\
                ~(q = q')
                ==> ~legbit (l q') (&(l q):int)) /\
        (!q. q IN J DELETE c
             ==> ~legbit (l q) (&p0:int) /\ ~legbit p0 (&(l q):int)) /\
        (!q. q IN K ==> legbit (l q) (&p0:int) /\ legbit p0 (&(l q):int)) /\
        (!p. p IN J
             ==> (legbit p (&p0:int) <=>
                  ~(legbit p (-- &1:int) <=>
                    (p = c ==> ODD(CARD J - 1)))))`;;

(* ------------------------------------------------------------------------- *)
(* Residues modulo 4 and 8.                                                  *)
(* ------------------------------------------------------------------------- *)

let TZG_CONG8_1 = prove
 (`!n. (n == 1) (mod 8)
       ==> ~(n = 2) /\ ~((n == 3) (mod 4)) /\
           ~((n == 3) (mod 8)) /\ ~((n == 5) (mod 8))`,
  GEN_TAC THEN ASM_CASES_TAC `n = 2` THEN ASM_REWRITE_TAC[CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `4`; `2`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let TZG_CONG8_3 = prove
 (`!n. (n == 3) (mod 8)
       ==> ~(n = 2) /\ (n == 3) (mod 4) /\ ~((n == 5) (mod 8))`,
  GEN_TAC THEN ASM_CASES_TAC `n = 2` THEN ASM_REWRITE_TAC[CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `4`; `2`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let TZG_CONG8_GT1 = prove
 (`!d. (d == 7) (mod 8) \/ (d == 3) (mod 8) ==> 1 < d`,
  ASM_SMT_TAC[CONG]);;

let TZG_CONG4 = prove
 (`!n. (n == 3) (mod 4) ==> ~((n == 1) (mod 4))`,
  ASM_SMT_TAC[CONG]);;

let TZG_MOD4_MUL1 = prove
 (`!l h. (l == 1) (mod 8) ==> ((l * h == 1) (mod 4) <=> (h == 1) (mod 4))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!l h a m n. (l == 1) (mod m) /\ n divides m
                ==> ((l * h == a) (mod n) <=> (h == a) (mod n))`) THEN
  EXISTS_TAC `8` THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV);;

let TZG_ODD_MOD8 = prove
 (`!n. ODD n
       ==> ((n == 1) (mod 8) \/ (n == 7) (mod 8) <=>
            ~((n == 3) (mod 8) \/ (n == 5) (mod 8)))`,
  GEN_TAC THEN REWRITE_TAC[ODD_MOD; CONG] THEN
  MP_TAC(SPECL [`n:num`; `2`; `4`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let TZG_ODD_SQUARE_MOD8 = prove
 (`!n. ODD n ==> (n * n == 1) (mod 8)`,
  GEN_TAC THEN REWRITE_TAC[ODD_MOD; CONG] THEN
  ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN
  MP_TAC(SPECL [`n:num`; `2`; `4`] MOD_MOD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`n:num`; `8`] MOD_LT_EQ) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`n MOD 8`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* An odd class modulo 8 is its own inverse.                                 *)

let TZG_CONG8_INV = prove
 (`!t p. ODD t /\ (&t * &p == &1:int) (mod &8) ==> (p == t) (mod 8)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TZG_ODD_SQUARE_MOD8) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
  SPEC_TAC(`&8:int`,`n:int`) THEN SPEC_TAC(`&p:int`,`x:int`) THEN
  SPEC_TAC(`&t:int`,`y:int`) THEN CONV_TAC INTEGER_RULE);;

(* The classes 3 and 5 modulo 8, where 2 is a non-residue, form the          *)
(* nontrivial coset of a subgroup of index 2 of the odd classes.             *)

let TZG_MOD8_RES = prove
 (`!a b. a < 8 /\ b < 8 /\ a MOD 2 = 1 /\ b MOD 2 = 1
         ==> ((a * b) MOD 8 = 3 \/ (a * b) MOD 8 = 5 <=>
              ~(a = 3 \/ a = 5 <=> b = 3 \/ b = 5))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TZG_MOD8_MUL = prove
 (`!x y. ODD x /\ ODD y
         ==> ((x * y == 3) (mod 8) \/ (x * y == 5) (mod 8) <=>
              ~((x == 3) (mod 8) \/ (x == 5) (mod 8) <=>
                (y == 3) (mod 8) \/ (y == 5) (mod 8)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONG; ODD_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN
  MP_TAC(SPECL [`x:num`; `2`; `4`] MOD_MOD) THEN
  MP_TAC(SPECL [`y:num`; `2`; `4`] MOD_MOD) THEN
  ASM_SMT_TAC[TZG_MOD8_RES]);;

(* ------------------------------------------------------------------------- *)
(* The Legendre bits [-1/p] and [2/p], and the reciprocity law for a prime   *)
(* r = 1 or r = 3 (mod 8).                                                   *)
(* ------------------------------------------------------------------------- *)

let TZG_LEGBIT_MINUS1 = prove
 (`!p. prime p /\ ~(p = 2) ==> (legbit p (-- &1) <=> (p == 3) (mod 4))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUADRATIC_RESIDUE_MINUS1; LEGBIT_PRIME; SLG_ODD_MOD4;
    INTEGER_RULE
     `!x n:int. (x == --(&1)) (mod n) <=> (x + &1 == &0) (mod n)`]);;

let TZG_LEGBIT_TWO = prove
 (`!p. prime p /\ ~(p = 2)
       ==> (legbit p (&2) <=> (p == 3) (mod 8) \/ (p == 5) (mod 8))`,
  ASM_SMT_TAC[PRIME_ODD; QUADRATIC_RESIDUE_TWO; LEGBIT_PRIME; TZG_ODD_MOD8]);;

let LEGBIT_MOD8_1 = prove
 (`!r. prime r /\ (r == 1) (mod 8)
       ==> ~legbit r (-- &1) /\ ~legbit r (&2) /\
           !q. prime q /\ ~(q = 2) /\ ~(q = r)
               ==> (legbit r (&q) <=> legbit q (&r))`,
  ASM_SMT_TAC[TZG_CONG8_1; TZG_LEGBIT_MINUS1; TZG_LEGBIT_TWO;
    LEGBIT_RECIPROCITY]);;

let LEGBIT_MOD8_3 = prove
 (`!r. prime r /\ (r == 3) (mod 8)
       ==> legbit r (-- &1) /\ legbit r (&2) /\
           !q. prime q /\ ~(q = 2) /\ ~(q = r)
               ==> (legbit r (&q) <=>
                    ~(legbit q (&r) <=> legbit q (-- &1)))`,
  ASM_SMT_TAC[TZG_CONG8_3; TZG_LEGBIT_MINUS1; TZG_LEGBIT_TWO;
    LEGBIT_RECIPROCITY]);;

(* ------------------------------------------------------------------------- *)
(* Primes with prescribed Legendre bits in an odd class modulo 8. For q in   *)
(* s take a class r_q prime to q with the prescribed bit. SDI_PRIME_CONG     *)
(* (the Chinese remainder theorem with Dirichlet's theorem) gives a prime p  *)
(* outside s and greater than N in the classes inverse to r_q modulo q,      *)
(* which have the same bits, and inverse to t modulo 8, which is the class   *)
(* of t.                                                                     *)
(* ------------------------------------------------------------------------- *)

let REALIZE_LEGBITS_MOD8 = prove
 (`!(s:num->bool) (e:num->bool) t N.
        FINITE s /\ (!q. q IN s ==> prime q /\ ~(q = 2)) /\ ODD t
        ==> ?p. prime p /\ N < p /\ ~(p IN s) /\ (p == t) (mod 8) /\
                !q. q IN s ==> (legbit q (&p) <=> e q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?r:num->int. !q. q IN s ==> coprime(r q,&q) /\ (legbit q (r q) <=> e q)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SNR_LEGBIT_EXISTS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p. if p IN s then (r:num->int) p else if p = 2 then &t else &1`;
    `\p:num. if p = 2 then 3 else (1:num)`;
    `(s:num->bool) UNION {p | prime p /\ p <= N + 2}`] SDI_PRIME_CONG) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N+2` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN
      ARITH_TAC;
      ASM_MESON_TAC[];
      ASM_SMT_TAC[INT_COPRIME_1; num_coprime; COPRIME_2]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TZG_CONG8_INV; PRIME_2; INT_POW_1; SNR_LEGBIT_INV]);;

(* ------------------------------------------------------------------------- *)
(* The number of primes q of a finite set of odd primes with [2/q] = -1 is   *)
(* odd iff the product of the set is 3 or 5 modulo 8.                        *)
(* ------------------------------------------------------------------------- *)

let TZG_NPRODUCT_MOD8 = prove
 (`!s. FINITE s /\ (!p. p IN s ==> ODD p)
       ==> ODD(nproduct s (\p. p)) /\
           ((nproduct s (\p. p) == 3) (mod 8) \/
            (nproduct s (\p. p) == 5) (mod 8) <=>
            ODD(CARD {p | p IN s /\
                          ((p == 3) (mod 8) \/ (p == 5) (mod 8))}))`,
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES;
                ODD; CONG] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_IN_INSERT; NPRODUCT_CLAUSES; ODD_MULT; TZG_MOD8_MUL;
    SNQ_ODD_CARD_INSERT]);;

let LEGBIT_COUNT_TWO = prove
 (`!s. FINITE s /\ (!q. q IN s ==> prime q /\ ~(q = 2))
       ==> (ODD(CARD {q | q IN s /\ legbit q (&2)}) <=>
            (nproduct s (\q. q) == 3) (mod 8) \/
            (nproduct s (\q. q) == 5) (mod 8))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TZG_NPRODUCT_MOD8) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SNW_RESTRICT_EQ THEN
  ASM_SIMP_TAC[TZG_LEGBIT_TWO]);;

(* ------------------------------------------------------------------------- *)
(* The rows of the matrix when an index l is added to the index set Q: the   *)
(* old rows gain the term of l, and the new row is a count over Q.           *)
(* ------------------------------------------------------------------------- *)

let MONSKY_ROW_INSERT = prove
 (`!Q U l i.
        FINITE Q /\ ~(l IN Q) /\ i IN Q
        ==> (monsky_row (l INSERT Q) U i <=>
             ~(monsky_row Q (U DELETE l) i <=>
               legbit i (&l) /\ ~(l IN U <=> i IN U)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[monsky_row] THEN
  SUBGOAL_THEN `~(l:num = i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j:num. ~(j = i) /\ legbit i (&j) /\ ~(j IN U <=> i IN U)`;
    `l:num`; `Q:num->bool`] SNQ_ODD_CARD_INSERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{j | j IN Q /\ ~(j = i) /\ legbit i (&j) /\
         ~(j IN U DELETE l <=> i IN U DELETE l)} =
    {j | j IN Q /\ ~(j = i) /\ legbit i (&j) /\ ~(j IN U <=> i IN U)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    CONV_TAC TAUT]);;

let MONSKY_ROW_INSERT_SELF = prove
 (`!Q U l.
        ~(l IN Q)
        ==> (monsky_row (l INSERT Q) U l <=>
             ODD(CARD {j | j IN Q /\ legbit l (&j) /\
                           ~(j IN U <=> l IN U)}))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[monsky_row] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_MESON_TAC[]);;

let TZG_MONSKY_ROW_EMPTY = prove
 (`!Q i. ~monsky_row Q {} i`,
  REWRITE_TAC[monsky_row; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES; ODD]);;

(* The row of a new prime l = 1 (mod 8), with the symbols [l/j] in the       *)
(* place of [j/l].                                                           *)

let TZG_ROW_INSERT_PRIME = prove
 (`!Q U l.
        (!q. q IN Q ==> prime q /\ ~(q = 2)) /\
        prime l /\ (l == 1) (mod 8) /\ ~(l IN Q)
        ==> (monsky_row (l INSERT Q) U l <=>
             ODD(CARD {j | j IN Q /\ legbit j (&l) /\
                           ~(j IN U <=> l IN U)}))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MONSKY_ROW_INSERT_SELF] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[LEGBIT_MOD8_1]);;

(* ------------------------------------------------------------------------- *)
(* redei_odd on an explicit prime support.                                   *)
(* ------------------------------------------------------------------------- *)

let TZG_REDEI_ODD_SET = prove
 (`!d S. {q | prime q /\ q divides d} = S
         ==> (redei_odd d <=>
              !U e. U SUBSET S /\ (e ==> (d == 1) (mod 4)) /\
                    (!p. p IN S
                         ==> (monsky_row S U p <=> e /\ legbit p (&2)))
                    ==> ~e /\ (U = {} \/ U = S))`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[redei_odd; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The two deletion rules, for a prime l = 1 (mod 8) and an odd h prime to   *)
(* l. On the primes of l h the row of l is the count of the primes j of h    *)
(* with [l/j] = -1 and j, l on different sides of U; the row of a prime i    *)
(* of h is its row for h and U - l, plus [l/i] if i, l are on different      *)
(* sides.                                                                    *)
(*                                                                           *)
(* If all [l/j] vanish, the rows of l h for U = {l} are zero; and for h = 1  *)
(* the vector U = {} with e true is a solution, as [2/l] = 0.                *)
(*                                                                           *)
(* If [l/j] = -1 exactly at j = p, the row of l says that l and p are on     *)
(* the same side of U, and then the other rows are the rows of h; so         *)
(* U |-> U - l maps the solutions for l h onto those for h, and the trivial  *)
(* solutions onto the trivial ones.                                          *)
(* ------------------------------------------------------------------------- *)

let TZG_PRIMES_INSERT = prove
 (`!l h. prime l
         ==> {q | prime q /\ q divides l * h} =
             l INSERT {q | prime q /\ q divides h}`,
  ASM_SMT_TAC[PRIME_DIVPROD_EQ;
    DIVIDES_PRIME_PRIME]);;

let TZG_ODD_PRIMES = prove
 (`!h. ODD h
       ==> FINITE {q | prime q /\ q divides h} /\
           !q. q IN {q | prime q /\ q divides h} ==> prime q /\ ~(q = 2)`,
  ASM_SMT_TAC[FINITE_SPECIAL_DIVISORS; DIVIDES_2]);;

let REDEI_ODD_ISOLATED = prove
 (`!h l. squarefree h /\ ODD h /\ prime l /\ (l == 1) (mod 8) /\
         ~(l divides h) /\
         (!r. prime r /\ r divides h ==> ~legbit r (&l))
         ==> ~redei_odd(l * h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:num` TZG_ODD_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TZG_PRIMES_INSERT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(l IN {q | prime q /\ q divides h}) /\
    (!r. r IN {q | prime q /\ q divides h} ==> ~legbit r (&l)) /\
    ({q | prime q /\ q divides h} = {} ==> h = 1)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; EXTENSION; NOT_IN_EMPTY] THEN
    MESON_TAC[PRIME_FACTOR];
    ALL_TAC] THEN
  ABBREV_TAC `Q = {q | prime q /\ q divides h}` THEN
  POP_ASSUM(K ALL_TAC) THEN STRIP_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP TZG_REDEI_ODD_SET th]) THEN
  ASM_CASES_TAC `Q:num->bool = {}` THENL
   [DISCH_THEN(MP_TAC o SPECL [`{}:num->bool`; `T`]) THEN
    ASM_SIMP_TAC[EMPTY_SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY;
                 TZG_MOD4_MUL1; CONG_REFL; LEGBIT_MOD8_1;
                   TZG_ROW_INSERT_PRIME; ODD; SNW_RESTRICT_EMPTY];
    DISCH_THEN(MP_TAC o SPECL [`{l:num}`; `F`]) THEN
    ASM_SIMP_TAC[FORALL_IN_INSERT; SET_RULE `{l:num} DELETE l = {}`;
                 TZG_MONSKY_ROW_EMPTY; MONSKY_ROW_INSERT; TZG_ROW_INSERT_PRIME;
                   ODD; SNW_RESTRICT_EMPTY] THEN
    ASM SET_TAC[]]);;

let REDEI_ODD_PENDANT = prove
 (`!h l p. squarefree h /\ ODD h /\ prime l /\ (l == 1) (mod 8) /\
           ~(l divides h) /\ prime p /\ p divides h /\
           (!r. prime r /\ r divides h ==> (legbit r (&l) <=> r = p))
           ==> (redei_odd(l * h) <=> redei_odd h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:num` TZG_ODD_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TZG_PRIMES_INSERT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(l IN {q | prime q /\ q divides h}) /\
    p IN {q | prime q /\ q divides h} /\
    (!r. r IN {q | prime q /\ q divides h} ==> (legbit r (&l) <=> r = p))`
  MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:num`; `{q | prime q /\ q divides h}`]
    TZG_REDEI_ODD_SET) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `Q = {q | prime q /\ q divides h}` THEN
  POP_ASSUM(K ALL_TAC) THEN STRIP_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP TZG_REDEI_ODD_SET th]) THEN
  SUBGOAL_THEN `~legbit l (&2) /\ ~(p:num = l)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LEGBIT_MOD8_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!U. monsky_row (l INSERT Q) U l <=> ~(p IN U <=> l IN U)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[TZG_ROW_INSERT_PRIME] THEN
    SUBGOAL_THEN
     `{j | j IN Q /\ legbit j (&l) /\ ~(j IN U <=> l IN U)} =
      {j | j IN Q /\ p = j /\ ~(j IN U <=> l IN U)}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SNW_RESTRICT_EQ THEN ASM_SIMP_TAC[] THEN MESON_TAC[];
      ASM_REWRITE_TAC[SNV_ODD_CARD_EQ]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_IN_INSERT; TZG_MOD4_MUL1; MONSKY_ROW_INSERT] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "r") THEN
  REPEAT GEN_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `~((l:num) IN U)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "r" (MP_TAC o SPECL
     [`if p IN U then l INSERT U else U:num->bool`; `e:bool`]) THEN
    ASM_CASES_TAC `(p:num) IN U` THEN
    ASM_SIMP_TAC[IN_INSERT; SET_RULE
      `~(l IN U) ==> (l INSERT U) DELETE l = U /\ U DELETE (l:num) = U`] THEN
    (ANTS_TAC THEN ASM SET_TAC[]);
    ASM_CASES_TAC `(p:num) IN U <=> l IN U` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REMOVE_THEN "r" (MP_TAC o SPECL [`U DELETE (l:num)`; `e:bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THEN ASM SET_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* A star: centre z, leaves L, and on the edge from z to the leaf q a prime  *)
(* m q = 1 (mod 8) that is a non-residue at z and q and a residue at the     *)
(* other leaves and at the other inserted primes; the symbols among z and    *)
(* the leaves are arbitrary. If the product d of all these primes is 3       *)
(* modulo 4, then d is redei_odd: for a kernel vector U the row of m q says  *)
(* that q and z are on the same side of U, and then the row of the leaf q    *)
(* says that m q and q are on the same side.                                 *)
(* ------------------------------------------------------------------------- *)

let REDEI_ODD_STAR = prove
 (`!z L (m:num->num).
        FINITE L /\ prime z /\ ~(z = 2) /\ ~(z IN L) /\
        (!q. q IN L
             ==> prime q /\ ~(q = 2) /\ prime(m q) /\ (m q == 1) (mod 8) /\
                 ~(m q = z) /\ ~(m q IN L)) /\
        (!q q'. q IN L /\ q' IN L /\ m q = m q' ==> q = q') /\
        (!q r. q IN L /\ r IN z INSERT L
               ==> (legbit r (&(m q)) <=> r = z \/ r = q) /\
                   (legbit (m q) (&r) <=> r = z \/ r = q)) /\
        (!q q'. q IN L /\ q' IN L /\ ~(q = q')
                ==> ~legbit (m q') (&(m q))) /\
        (nproduct (z INSERT (L UNION IMAGE m L)) (\q. q) == 3) (mod 4)
        ==> redei_odd(nproduct (z INSERT (L UNION IMAGE m L)) (\q. q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z INSERT (L UNION IMAGE (m:num->num) L)`
    SNC_PRIME_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_UNION; FINITE_IMAGE; FORALL_IN_INSERT;
                 FORALL_IN_UNION; FORALL_IN_IMAGE];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP TZG_REDEI_ODD_SET th]) THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `e:bool` THENL
   [ASM_MESON_TAC[TZG_CONG4]; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
  ABBREV_TAC `S = z INSERT (L UNION IMAGE (m:num->num) L)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!q:num. q IN L ==> (q IN U <=> z IN U)` ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `!x. x IN L ==> ~monsky_row S U ((m:num->num) x)` THEN
    DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[monsky_row] THEN
    SUBGOAL_THEN
     `{j | j IN S /\ ~(j = (m:num->num) q) /\ legbit (m q) (&j) /\
           ~(j IN U <=> m q IN U)} =
      {j | j IN S /\ (j = z \/ j = q) /\ ~(j IN U <=> m q IN U)}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SNW_RESTRICT_EQ THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`S:num->bool`; `z:num`; `q:num`;
                   `\j:num. ~(j IN U <=> (m:num->num) q IN U)`]
      SNW_ODD_CARD_PAIR) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN L ==> ((m:num->num) q IN U <=> q IN U)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `!x. x IN L ==> ~monsky_row S U x` THEN
    DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[monsky_row] THEN
    SUBGOAL_THEN
     `{j | j IN S /\ ~(j = q) /\ legbit q (&j) /\ ~(j IN U <=> q IN U)} =
      {j | j IN S /\ (m:num->num) q = j /\ ~(j IN U <=> q IN U)}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SNW_RESTRICT_EQ THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[SNV_ODD_CARD_EQ] THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_INSERT; IN_UNION; IN_IMAGE] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `(U:num->bool) SUBSET S` THEN EXPAND_TAC "S" THEN
  ASM_CASES_TAC `(z:num) IN U` THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Parities. A sum of natural numbers over a finite set is odd iff the       *)
(* number of its odd terms is odd, and a product is odd iff all its factors  *)
(* are; an element of a finite set of numbers divides their product.         *)
(* ------------------------------------------------------------------------- *)

let TZG_ODD_NSUM = prove
 (`!(f:A->num) s.
        FINITE s ==> (ODD(nsum s f) <=> ODD(CARD {x | x IN s /\ ODD(f x)}))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[NSUM_CLAUSES; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES;
    SNQ_ODD_CARD_INSERT; ODD_ADD]);;

let TZG_ODD_NPRODUCT = prove
 (`!(f:A->num) s.
        FINITE s ==> (ODD(nproduct s f) <=> !x. x IN s ==> ODD(f x))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; FORALL_IN_INSERT; ODD_MULT] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TZG_DIVIDES_NPRODUCT = prove
 (`!s d. FINITE s /\ d IN s ==> d divides nproduct s (\d. d)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM NPRODUCT_DELETE] THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The primes of the two stars.                                              *)
(* ------------------------------------------------------------------------- *)

let BB_QSET_PRIMES = prove
 (`!J K K' c p0 l.
        bb_setup J K c p0 l /\ K' SUBSET K
        ==> FINITE(bb_qset J K' K c p0 l) /\
            !q. q IN bb_qset J K' K c p0 l ==> prime q /\ ~(q = 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bb_setup; bb_qset] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_SING; FINITE_IMAGE; FINITE_DELETE;
    FINITE_SUBSET] THEN
  REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_INSERT; NOT_IN_EMPTY;
              FORALL_IN_IMAGE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_UNION]) THEN
  ASM_MESON_TAC[SUBSET; TZG_CONG8_1; TZG_CONG8_3]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_tyzgenus_iface;;
type_invention_error := ellport_tyzgenus_tie;;
