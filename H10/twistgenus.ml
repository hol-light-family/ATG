(* ========================================================================= *)
(* Two stars of primes (M. Bhargava and A. Burungale, "A Diophantine         *)
(* definition of Z in Q", proof of Theorem 2.3): the set of the primes, the  *)
(* links between a leaf, its centre and the prime that subdivides their      *)
(* edge, and the swap of a prime between two factors. These are the parts of *)
(* the computation of the genus sum that H10/twist7moves.ml,                 *)
(* H10/twist7stars.ml and H10/twist7genus.ml use.                            *)
(*                                                                           *)
(* Let D be the product of the primes of bb_qset J K' K c p0 l, where        *)
(* bb_setup J K c p0 l holds and K' is empty or K: a star with centre c      *)
(* and leaves J - {c}, a star with centre p0 and leaves K', every edge       *)
(* subdivided by a prime l q = 1 (mod 8), and for K' empty the primes l q,   *)
(* q in K, hanging from p0 (bb_setup, bb_qset and redei_odd are defined in   *)
(* Elliptic/tyzgenus.ml).                                                    *)
(*                                                                           *)
(* - The primes of D are the elements of the set, and D is odd and           *)
(*   squarefree (BBG_QSET). The set is the disjoint union of the first star  *)
(*   with its subdividing primes, of product 7 modulo 8, and of the second,  *)
(*   of product 3 modulo 8 (BBG_STARS).                                      *)
(*                                                                           *)
(* - The non-residues of a subdividing prime l q among the other primes of   *)
(*   the set are the leaf q, if it is there, and its centre (BBG_LEAF).      *)
(*   bbg_link D l q z says that among the primes of D other than l the       *)
(*   non-residues of the prime l = 1 (mod 8) are exactly q and z; every leaf *)
(*   that is present is linked in this way to its centre by its subdividing  *)
(*   prime, and no subdividing prime is a leaf or a centre                   *)
(*   (BBG_SETUP_LINKS).                                                      *)
(*                                                                           *)
(* - bbg_sw l e takes the prime l out of a factor that it divides and puts   *)
(*   it into a factor divisible by e; the other primes of a factor do not    *)
(*   change (BBG_SW_DIVIDES).                                                *)
(*                                                                           *)
(* - The product of the first star with its subdividing primes is redei_odd  *)
(*   (BBG_STAR1, by REDEI_ODD_STAR of Elliptic/tyzgenus.ml).                 *)
(*                                                                           *)
(* - Two counting lemmas: a finite set with an involution without fixed      *)
(*   points has an even number of elements (BBG_INVOLUTION_EVEN), and        *)
(*   removing an even part of a finite set does not change the parity of its *)
(*   size (BBG_ODD_CARD_SPLIT).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 52 theorems of this file are kept.  *)

needs "Elliptic/tyzgenus.ml";;
needs "Elliptic/monskycon.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Two counting lemmas: a set with an involution without fixed points has    *)
(* an even number of elements, and removing an even part of a finite set     *)
(* does not change the parity of its size.                                   *)
(* ------------------------------------------------------------------------- *)

let BBG_INVOLUTION_EVEN = prove
 (`!(f:A->A) s.
        FINITE s /\
        (!x. x IN s ==> f x IN s /\ f(f x) = x /\ ~(f x = x))
        ==> EVEN(CARD s)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!n (s:A->bool).
        s HAS_SIZE n /\
        (!x. x IN s ==> (f:A->A) x IN s /\ f(f x) = x /\ ~(f x = x))
        ==> EVEN n`
   (fun th -> MESON_TAC[th; HAS_SIZE]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `s:A->bool` THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [ASM_SMT_TAC[CARD_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:A`) THEN
  SUBGOAL_THEN `CARD((s:A->bool) DELETE a DELETE f a) + 2 = n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_DELETE; FINITE_DELETE; IN_DELETE] THEN
    SUBGOAL_THEN `2 <= CARD(s:A->bool)` MP_TAC THENL
     [MP_TAC(ISPECL [`{a:A,(f:A->A) a}`; `s:A->bool`] CARD_SUBSET) THEN
      ASM_SMT_TAC[CARD_CLAUSES; FINITE_INSERT;
        FINITE_EMPTY];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[HAS_SIZE; FINITE_DELETE; EVEN_ADD]);;

let BBG_ODD_CARD_SPLIT = prove
 (`!(P:A->bool) s.
        FINITE s /\ EVEN(CARD {x | x IN s /\ ~P x})
        ==> (ODD(CARD {x | x IN s /\ P x}) <=> ODD(CARD s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(s:A->bool) =
    CARD {x | x IN s /\ (P:A->bool) x} + CARD {x | x IN s /\ ~P x}`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `CARD({x | x IN s /\ (P:A->bool) x} UNION {x | x IN s /\
      ~P x})` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN SET_TAC[];
      MATCH_MP_TAC CARD_UNION THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      SET_TAC[]];
    ASM_REWRITE_TAC[ODD_ADD; GSYM NOT_EVEN]]);;

(* ------------------------------------------------------------------------- *)
(* Products of finite sets of numbers, and residues modulo 8.                *)
(* ------------------------------------------------------------------------- *)

let BBG_PRIME_DIVIDES_NPRODUCT = prove
 (`!s p. FINITE s /\ prime p /\ p divides nproduct s (\d:num. d)
         ==> ?d. d IN s /\ p divides d`,
  ASM_SMT_TAC[COPRIME_NPRODUCT_EQ; PRIME_COPRIME_EQ]);;

let BBG_CONG_FACTS = prove
 (`!n. ((n == 7) (mod 8) ==> 1 < n /\ ODD n /\ ~((n == 3) (mod 8)) /\
                             ~((n == 1) (mod 8)) /\ (n == 3) (mod 4)) /\
       ((n == 3) (mod 8) ==> 1 < n /\ ODD n /\ ~((n == 7) (mod 8)) /\
                             ~((n == 1) (mod 8)) /\ (n == 3) (mod 4))`,
  GEN_TAC THEN REWRITE_TAC[CONG; ODD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `8`] MOD_LE) THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL [`n:num`; `2`; `4`] MOD_MOD)) THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL [`n:num`; `4`; `2`] MOD_MOD)) THEN
  ASM_SMT_TAC[]);;

let BBG_CONG_7 = prove
 (`!n. (n == 7) (mod 8)
       ==> 1 < n /\ ODD n /\ ~((n == 3) (mod 8)) /\ ~((n == 1) (mod 8)) /\
           (n == 3) (mod 4)`,
  SIMP_TAC[BBG_CONG_FACTS]);;

let BBG_CONG_3 = prove
 (`!n. (n == 3) (mod 8)
       ==> 1 < n /\ ODD n /\ ~((n == 7) (mod 8)) /\ ~((n == 1) (mod 8)) /\
           (n == 3) (mod 4)`,
  SIMP_TAC[BBG_CONG_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* A divisor of an odd number is odd.                                        *)
(* ------------------------------------------------------------------------- *)

let BBG_ODD_DIVISOR = prove
 (`!m n. ODD n /\ m divides n ==> ODD m`,
  ASM_SMT_TAC[divides; ODD_MULT]);;

(* ------------------------------------------------------------------------- *)
(* Moving a prime. bbg_sw l e takes l out of the factor that it divides and  *)
(* puts it into the factor divisible by e.                                   *)
(* ------------------------------------------------------------------------- *)

let bbg_sw = new_definition
 `bbg_sw (l:num) (e:num) (x:num) =
        if l divides x then x DIV l else if e divides x then l * x else x`;;

let BBG_SW_DIVIDES = prove
 (`!l e p x. prime l /\ prime p /\ ~(p = l)
             ==> (p divides bbg_sw l e x <=> p divides x)`,
  ASM_SMT_TAC[bbg_sw; divides; DIV_MULT; PRIME_IMP_NZ; PRIME_DIVPROD_EQ;
    DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by a number l = 1 (mod n) does not change the residue      *)
(* modulo n.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BBG_CONG_LMUL1 = prove
 (`!l h n:num. (l == 1) (mod n)
               ==> (l * h == h) (mod n) /\ (h == l * h) (mod n)`,
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* bbg_link D l q z: among the primes of D other than l, the non-residues    *)
(* of the prime l = 1 (mod 8) are exactly q and z.                           *)
(* ------------------------------------------------------------------------- *)

let bbg_link = new_definition
 `bbg_link (D:num) (l:num) (q:num) (z:num) <=>
        prime l /\ (l == 1) (mod 8) /\ l divides D /\
        prime q /\ q divides D /\ prime z /\ z divides D /\
        ~(q = l) /\ ~(z = l) /\
        (!r. prime r /\ r divides D /\ ~(r = l)
             ==> (legbit r (&l) <=> r = q \/ r = z))`;;

(* ------------------------------------------------------------------------- *)
(* The two stars. For bb_setup J K c p0 l and K' a subset of K: the          *)
(* non-residues of a subdividing prime l q among the other primes of         *)
(* bb_qset J K' K c p0 l are the leaf q (if it is there) and its centre,     *)
(* which is c for q in J and p0 for q in K.                                  *)
(* ------------------------------------------------------------------------- *)

let BBG_LEAF = prove
 (`!J K K' c p0 (l:num->num) q.
        bb_setup J K c p0 l /\ K' SUBSET K /\ q IN (J DELETE c) UNION K
        ==> prime(l q) /\ (l q == 1) (mod 8) /\
            l q IN bb_qset J K' K c p0 l /\
            ~(l q IN J UNION K) /\ ~(l q = p0) /\
            (!r. r IN bb_qset J K' K c p0 l /\ ~(r = l q)
                 ==> (legbit r (&(l q)) <=>
                      r = q \/ r = (if q IN J then c else p0)))`,
  REWRITE_TAC[bb_setup; bb_qset] THEN REPEAT GEN_TAC THEN ASM_SMT_TAC[IN_IMAGE;
    DISJOINT]);;

(* ------------------------------------------------------------------------- *)
(* The primes of the product D of bb_qset J K' K c p0 l are the elements of  *)
(* that set, and D is odd and squarefree. For K' empty or K the set is the   *)
(* disjoint union of the first star with its subdividing primes, of product  *)
(* 7 modulo 8, and of the second, of product 3 modulo 8.                     *)
(* ------------------------------------------------------------------------- *)

let BBG_STARS_DISJOINT = prove
 (`!J K K' c p0 (l:num->num).
        DISJOINT J K /\ K' SUBSET K /\ ~(p0 IN J UNION K) /\
        (!y. y IN (J DELETE c) UNION K
             ==> ~(l y IN J UNION K) /\ ~(l y = p0)) /\
        (!y y'. y IN (J DELETE c) UNION K /\ y' IN (J DELETE c) UNION K /\
                l y = l y'
                ==> y = y')
        ==> DISJOINT (J UNION IMAGE l (J DELETE c))
                     (p0 INSERT (K' UNION IMAGE l K)) /\
            DISJOINT J (IMAGE l (J DELETE c)) /\
            DISJOINT K' (IMAGE l K) /\
            ~(p0 IN K' UNION IMAGE l K)`,
  REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_UNION;
              IN_INSERT; IN_IMAGE; IN_DELETE; SUBSET] THEN
  ASM_SMT_TAC[]);;

let BBG_CONG_MUL1 = prove
 (`!a b c n:num.
        (a == c) (mod n) /\ (b == 1) (mod n) ==> (a * b == c) (mod n)`,
  CONV_TAC NUMBER_RULE);;

let BBG_PRIME_SET = prove
 (`!U. FINITE U /\ (!q. q IN U ==> prime q /\ ~(q = 2))
       ==> squarefree(nproduct U (\q. q)) /\
           ODD(nproduct U (\q. q)) /\
           (!r. prime r /\ r divides nproduct U (\q. q) <=> r IN U)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SNC_PRIME_SUPPORT) THEN
  ASM_SMT_TAC[NOT_EVEN; DIVIDES_2; PRIME_2]);;

let BBG_QSET = prove
 (`!J K K' c p0 (l:num->num).
        bb_setup J K c p0 l /\ K' SUBSET K
        ==> FINITE(bb_qset J K' K c p0 l) /\
            squarefree(nproduct (bb_qset J K' K c p0 l) (\q. q)) /\
            ODD(nproduct (bb_qset J K' K c p0 l) (\q. q)) /\
            (!r. prime r /\
                 r divides nproduct (bb_qset J K' K c p0 l) (\q. q) <=>
                 r IN bb_qset J K' K c p0 l)`,
  ASM_SMT_TAC[BB_QSET_PRIMES; BBG_PRIME_SET]);;

let BBG_STARS = prove
 (`!J K K' c p0 (l:num->num).
        bb_setup J K c p0 l /\ (K' = {} \/ K' = K)
        ==> bb_qset J K' K c p0 l =
            (J UNION IMAGE l (J DELETE c)) UNION
            (p0 INSERT (K' UNION IMAGE l K)) /\
            (nproduct (J UNION IMAGE l (J DELETE c)) (\q. q) == 7) (mod 8) /\
            (nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q) == 3)
            (mod 8) /\
            nproduct (J UNION IMAGE l (J DELETE c)) (\q. q) *
            nproduct (p0 INSERT (K' UNION IMAGE l K)) (\q. q) =
            nproduct (bb_qset J K' K c p0 l) (\q. q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[bb_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(K':num->bool) SUBSET K /\ FINITE K'` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[EMPTY_SUBSET; SUBSET_REFL; FINITE_EMPTY];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BBG_STARS_DISJOINT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `FINITE (J UNION IMAGE (l:num->num) (J DELETE c)) /\
    FINITE (K' UNION IMAGE (l:num->num) K) /\
    FINITE (p0 INSERT (K' UNION IMAGE (l:num->num) K))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_DELETE; FINITE_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN J DELETE c \/ x IN K ==> ((l:num->num) x == 1) (mod 8)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM IN_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `bb_qset J K' K c p0 (l:num->num) =
    (J UNION IMAGE l (J DELETE c)) UNION (p0 INSERT (K' UNION IMAGE l K))`
  SUBST1_TAC THENL
   [REWRITE_TAC[bb_qset; IMAGE_UNION; EXTENSION; IN_UNION; IN_INSERT;
                NOT_IN_EMPTY] THEN
    GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_UNION; FINITE_IMAGE; FINITE_DELETE; BBG_CONG_MUL1;
      SNC_NPRODUCT_CONG1; FORALL_IN_IMAGE];
    ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN
    MATCH_MP_TAC BBG_CONG_MUL1 THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NPRODUCT_UNION; FINITE_IMAGE] THEN
    MATCH_MP_TAC BBG_CONG_MUL1 THEN CONJ_TAC THENL
     [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[NPRODUCT_CLAUSES; CONG_REFL];
      ASM_SIMP_TAC[SNC_NPRODUCT_CONG1; FINITE_IMAGE; FORALL_IN_IMAGE]];
    ASM_SMT_TAC[NPRODUCT_UNION]]);;

(* ------------------------------------------------------------------------- *)
(* The product of the first star with its subdividing primes is redei_odd,   *)
(* by REDEI_ODD_STAR.                                                        *)
(* ------------------------------------------------------------------------- *)

let BBG_STAR1 = prove
 (`!J K c p0 (l:num->num).
        bb_setup J K c p0 l
        ==> redei_odd(nproduct (J UNION IMAGE l (J DELETE c)) (\q. q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`J:num->bool`; `K:num->bool`; `K:num->bool`; `c:num`; `p0:num`;
    `l:num->num`] BBG_STARS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BBG_CONG_7 o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [bb_setup]) THEN
  SUBGOAL_THEN
   `J UNION IMAGE (l:num->num) (J DELETE c) =
    c INSERT ((J DELETE c) UNION IMAGE l (J DELETE c))`
  SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(c:num) IN J` THEN SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[REDEI_ODD_STAR; FINITE_DELETE]);;

(* ------------------------------------------------------------------------- *)
(* The leaves of the two stars that are present, with their centres and      *)
(* their subdividing primes, satisfy the hypotheses of the cancellation of   *)
(* H10/twist7moves.ml.                                                       *)
(* ------------------------------------------------------------------------- *)

let BBG_SETUP_BASIC = prove
 (`!J K K' c p0 (l:num->num).
        bb_setup J K c p0 l /\ K' SUBSET K
        ==> c IN J /\ prime c /\ prime p0 /\ FINITE J /\ FINITE K /\
            (!q. q IN J UNION K ==> prime q) /\
            (!q. q IN K ==> ~(q IN J)) /\
            (!q. q IN (J DELETE c) UNION K'
                 ==> q IN (J DELETE c) UNION K /\ q IN J UNION K /\
                     q IN bb_qset J K' K c p0 l) /\
            c IN bb_qset J K' K c p0 l /\ p0 IN bb_qset J K' K c p0 l /\
            (!q. q IN K /\ q IN bb_qset J K' K c p0 l ==> q IN K')`,
  REWRITE_TAC[bb_setup; bb_qset] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (free_in `legbit` o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_UNION;
              IN_INSERT; IN_IMAGE; IN_DELETE; SUBSET] THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;

let BBG_SETUP_LINKS = prove
 (`!J K K' c p0 (l:num->num).
        bb_setup J K c p0 l /\ K' SUBSET K
        ==> (!q. q IN (J DELETE c) UNION K'
                 ==> bbg_link (nproduct (bb_qset J K' K c p0 l) (\q. q))
                              (l q) q (if q IN J then c else p0)) /\
            (!q q'. q IN (J DELETE c) UNION K' /\ q' IN (J DELETE c) UNION K'
                    ==> ~(q' = l q) /\
                        ~((if q' IN J then c else p0) = l q))`,
  ASM_SMT_TAC[BBG_SETUP_BASIC; BBG_QSET; BBG_LEAF; bbg_link]);;
