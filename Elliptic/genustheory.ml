(* ========================================================================= *)
(* The principal genus theorem for imaginary quadratic fields, in terms of   *)
(* the genus characters. Let n be squarefree, n = 3 (mod 4), k = Q(x) with   *)
(* x^2 = -n, O the ring of integers of k and N the ideal norm; the genus     *)
(* character of a divisor d of n takes the value (N(j) / d), a Jacobi        *)
(* symbol, at the class of a nonzero ideal j of O with N(j) prime to d       *)
(* (genus_character of ANT/genus_characters.ml).                             *)
(*                                                                           *)
(* - The norm of a nonzero ideal prime to 2 n is a residue of the character  *)
(*   of the field: (N(j) / n) = 1 (IMAGINARY_QUADRATIC_NORM_RESIDUE). So the *)
(*   characters of d and of n / d agree (GENUS_CHARACTER_COMPLEMENT).        *)
(* - A class is a square iff every genus character of a divisor d = 1        *)
(*   (mod 4) of n is 1 on it (GENUS_CHARACTER_SQUARE_CLASS), and the sum of  *)
(*   these characters at a class is 2^(omega(n) - 1) or 0, according as the  *)
(*   class is a square or not (GENUS_CHARACTER_SUM); omega(n) is the number  *)
(*   of primes of n.                                                         *)
(* - The class of a nonzero prime ideal whose norm is a prime number l not   *)
(*   dividing n that is a quadratic residue at every prime of n is a square  *)
(*   (GENUS_CLASS_PRIME_SQUARE).                                             *)
(* - For any squarefree n > 1, the number of squares in the class group of   *)
(*   k has the parity of genus_class_number n, which is defined with the     *)
(*   field quadratic_ring rational_field (&0,-- &n)                          *)
(*   (GENUS_CLASS_NUMBER_PARITY).                                            *)
(*                                                                           *)
(* Route. A nonzero prime ideal P of O lies over one prime number p and has  *)
(* norm p or p^2 (PGT_PRIME_IDEAL_NORM); if the norm is p, an odd prime not  *)
(* dividing n, then p is not inert, so -n is a square modulo p               *)
(* (PGT_DEGREE_ONE_RESIDUE, from QUADRATIC_FIELD_ODD_PRIME of                *)
(* ANT/quadratic_split.ml), and (p / n) = (-n / p) = 1 by the reciprocity    *)
(* law, as n = 3 (mod 4) (PGT_JACOBI_NEG_RESIDUE). The norm of an ideal is   *)
(* the product of the norms of its prime factors (IDEAL_NORM_FACTORIZATION   *)
(* of ANT/ideal_norm.ml), which gives the first theorem; and a prime number  *)
(* l with odd exponent in N(j) is the norm of a prime factor of j, so -n is  *)
(* a square modulo l (PGT_ODD_INDEX_RESIDUE). Every class contains an ideal  *)
(* with norm prime to a given number (GNC_CLASS_REPRESENTATIVE of            *)
(* ANT/genus_characters.ml). If all characters of the divisors d = 1         *)
(* (mod 4) are 1 at the class of j, with m = N(j) prime to 2 n, then         *)
(* (m / q) = 1 for every prime q of n (for q = 3 (mod 4) by the characters   *)
(* of n / q and of n), and Legendre's theorem (RDI_LEGENDRE_BITS of          *)
(* Elliptic/redei.ml) for x^2 + n y^2 = m0 z^2, m0 the squarefree part of m, *)
(* shows that m is a norm from k: u^2 + n v^2 = m w^2 with w <> 0            *)
(* (PGT_RESIDUES_IMP_NORM); so the class of j is a square by                 *)
(* IMAGINARY_QUADRATIC_SQUARE_CLASS of ANT/quadratic_genus.ml. The sum: the  *)
(* divisors d = 1 (mod 4) of n are half of the 2^omega(n) divisors of n      *)
(* (PGT_CARD_DIVISORS_MOD_4), and for a class that is not a square, with     *)
(* character -1 at e, the map d -> d e / gcd(d,e)^2 is an involution of      *)
(* these divisors that changes the sign of the character                     *)
(* (PGT_DIVISOR_INVOLUTION). The parity: IMAGINARY_QUADRATIC_GENUS_ODD of    *)
(* ANT/quadratic_ambiguous.ml for k and for the model field, which have the  *)
(* same discriminant.                                                        *)
(*                                                                           *)
(* Sources: D. Hilbert, "Die Theorie der algebraischen Zahlkoerper" (the     *)
(* genera of the quadratic field); E. Hecke, "Vorlesungen ueber die Theorie  *)
(* der algebraischen Zahlen" (the quadratic field); B. Gross and D. Zagier,  *)
(* "Heegner points and derivatives of L-series" (the genus characters of an  *)
(* imaginary quadratic field).                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/redei.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/integer.ml";;
needs "Library/products.ml";;
needs "Library/isum.ml";;
needs "Library/jacobi.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/quadratic_genus.ml";;
needs "ANT/quadratic_ambiguous.ml";;
needs "Elliptic/genocchi.ml";;
needs "Elliptic/legendre.ml";;
needs "Elliptic/monsky.ml";;
needs "Elliptic/monskycon.ml";;
needs "Elliptic/tyzgenus.ml";;
needs "ANT/genus_characters.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_genustheory_iface = !the_interface;;
let ellport_genustheory_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic modulo 4: the classes 1 and 3, and the class of a product of   *)
(* odd numbers.                                                              *)
(* ------------------------------------------------------------------------- *)

let PGT_CONG_3_MOD_4 = prove
 (`!n:num. (n == 3) (mod 4) <=> ?b. n = 4 * b + 3`,
  SIMP_TAC[CONG_CASE; ARITH] THEN MESON_TAC[MULT_SYM]);;

let PGT_CONG_3_MOD_4_ODD = prove
 (`!n. (n == 3) (mod 4) ==> ODD n /\ ~(n = 0) /\ 1 < n`,
  GEN_TAC THEN REWRITE_TAC[PGT_CONG_3_MOD_4] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN ARITH_TAC);;

let PGT_CONG_1_MOD_4 = prove
 (`!n:num. (n == 1) (mod 4) <=> ?b. n = 4 * b + 1`,
  SIMP_TAC[CONG_CASE; ARITH] THEN MESON_TAC[MULT_SYM]);;

let PGT_CONG_1_MOD_4_ODD = prove
 (`!n. (n == 1) (mod 4) ==> ODD n`,
  GEN_TAC THEN REWRITE_TAC[PGT_CONG_1_MOD_4] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The reciprocity law for n = 3 (mod 4) and an odd prime p not dividing n:  *)
(* if -n is a square modulo p then (p / n) = 1.                              *)
(* ------------------------------------------------------------------------- *)

let PGT_JACOBI_NEG_RESIDUE = prove
 (`!n p. (n == 3) (mod 4) /\ prime p /\ ~(p = 2) /\ ~(p divides n) /\
         (?y:int. (y pow 2 == -- &n) (mod &p))
         ==> jacobi(p,n) = &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PGT_CONG_3_MOD_4] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:num`) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`p:num`; `-- &(4 * b + 3):int`] SQR_INT_JACOBI_PRIME) THEN
  ASM_SIMP_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN
  SUBGOAL_THEN `?x:int. (x pow 2 == -- &(4 * b + 3)) (mod &p)`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXISTS_TAC `y:int` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ODD p` MP_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  REWRITE_TAC[ODD_EXISTS; ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC) THEN
  MP_TAC(SPEC `&(2 * c + 1):int`
   (INST [`&(4 * b + 3):int`,`a:int`] INT_JACOBI_LNEG)) THEN
  REWRITE_TAC[GSYM num_divides; DIVIDES_2; EVEN_ADD; EVEN_MULT; ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ABS_NUM; GSYM num_congruent; INT_JACOBI_NUMS; ADD_EQ_0;
              ARITH_EQ] THEN
  MP_TAC(SPECL [`2 * c + 1`; `4 * b + 3`] JACOBI_RECIPROCITY) THEN
  ASM_SIMP_TAC[ODD_ADD; ODD_MULT; ARITH; PRIME_COPRIME_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `((2 * c + 1) - 1) DIV 2 = c /\ ((4 * b + 3) - 1) DIV
    2 = 2 * b + 1`; INT_POW_NEG; INT_POW_ONE; EVEN_MULT; EVEN_ADD; ARITH] THEN
  SIMP_TAC[ARITH_EQ; ARITH_RULE `4 = 2 * 2`; NUMBER_RULE
   `~(t = 0) ==> ((t * n + 1 == 1) (mod (t * t)) <=> t divides n)`] THEN
  ASM_SMT_TAC[DIVIDES_2]);;

(* ------------------------------------------------------------------------- *)
(* Prime ideals of a quadratic field k = Q(x), x^2 = d: a nonzero prime      *)
(* ideal lies over one prime number p and has norm p or p^2; if its norm is  *)
(* an odd prime p not dividing d, then d is a square modulo p (p is not      *)
(* inert).                                                                   *)
(* ------------------------------------------------------------------------- *)

let PGT_PRIME_IDEAL_NORM = prove
 (`!(k:A ring) P.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ?p. prime p /\ ring_of_num k p IN P /\
                (ideal_norm (ring_of_integers k) P = p \/
                 ideal_norm (ring_of_integers k) P = p EXP 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (STRIP_ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`residue_degree (integer_ring,ring_of_integers k)
              (ring_of_int k) (P:A->bool)`,`f:num`) THEN
  SPEC_TAC(`ramification_index (integer_ring,ring_of_integers k)
              (ring_of_int k) (P:A->bool)`,`e:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `f = 1 \/ f = 2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`1`; `e:num`; `f:num`; `f:num`] LE_MULT2) THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[EXP_1];
    ASM_REWRITE_TAC[]]);;

let PGT_DEGREE_ONE_RESIDUE = prove
 (`!(k:A ring) x d p P.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\
        squarefree(num_of_int(abs d)) /\ ~(d = &1) /\
        prime p /\ ~(p = 2) /\ ~(&p divides d) /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P /\
        ideal_norm (ring_of_integers k) P = p
        ==> ?y:int. (y pow 2 == d) (mod &p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL QUADRATIC_FIELD_ODD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_CASES_TAC `?y:int. (y pow 2 == d) (mod &p)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_IDEAL_GENERATED_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `ideal_generated (ring_of_integers k) {ring_of_num k p:A}`]
   DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; maximal_ideal; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
  SUBGOAL_THEN `proper_ideal (ring_of_integers k) (P:A->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[prime_ideal]; ALL_TAC] THEN
  ASM_REWRITE_TAC[PSUBSET] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers k) {ring_of_num k p:A} SUBSET P`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL; PRIME_IMP_RING_IDEAL; SING_SUBSET];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `&p:int`]
    RING_OF_INTEGERS_IDEAL_NORM_INTEGER) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; RING_OF_INT_OF_NUM; INT_ABS_NUM;
                  NUM_OF_INT_OF_NUM; NOT_IMP] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPECL [`2`; `p:num`; `p:num`; `p:num`] LE_MULT2) THEN
  REWRITE_TAC[ARITH_RULE `p EXP 2 = p * p`] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A prime number l, odd and not dividing d, with odd exponent in the norm   *)
(* of an ideal is the norm of a prime factor of the ideal; so d is a square  *)
(* modulo l.                                                                 *)
(* ------------------------------------------------------------------------- *)

let PGT_ODD_INDEX_RESIDUE = prove
 (`!(k:A ring) x d j l.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\
        squarefree(num_of_int(abs d)) /\ ~(d = &1) /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
        prime l /\ ~(l = 2) /\ ~(&l divides d) /\
        ODD(index l (ideal_norm (ring_of_integers k) j))
        ==> ?y:int. (y pow 2 == d) (mod &l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`]
    IDEAL_NORM_FACTORIZATION) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`]
    DEDEKIND_IDEAL_FACTORIZATION) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
  ABBREV_TAC
   `s = {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             (j:A->bool) SUBSET p}` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC
     `ODD(index l (ideal_norm (ring_of_integers k) (j:A->bool)))` THEN
    SUBST1_TAC th) THEN
  SUBGOAL_THEN
   `!P:A->bool. P IN s
                ==> prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k})`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INDEX_NPRODUCT o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; IDEAL_NORM_POS; RING_OF_INTEGERS_FINITE_QUOTIENT;
     PRIME_IMP_RING_IDEAL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TZG_ODD_NSUM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[CARD_CLAUSES; ODD]
   `ODD(CARD(s:(A->bool)->bool)) ==> ~(s = {})`)) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` MP_TAC) THEN
  ASM_SIMP_TAC[INDEX_EXP; ODD_MULT] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PGT_PRIME_IDEAL_NORM) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `ODD(index l (ideal_norm (ring_of_integers k) (P:A->bool)))` THEN
  ASM_SIMP_TAC[INDEX_EXP; INDEX_PRIME; ODD_MULT; ARITH] THEN
  COND_CASES_TAC THEN ASM_SMT_TAC[PGT_DEGREE_ONE_RESIDUE]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a nonzero ideal prime to 2 n: (N(j) / n) = 1, first for a     *)
(* prime ideal, then by the factorization of the ideal.                      *)
(* ------------------------------------------------------------------------- *)

let PGT_PRIME_IDEAL_JACOBI = prove
 (`!(k:A ring) x n P.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ (n == 3) (mod 4) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        coprime(ideal_norm (ring_of_integers k) P,2 * n)
        ==> jacobi(ideal_norm (ring_of_integers k) P,n) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PGT_PRIME_IDEAL_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl) o
    check (free_in `coprime:num#num->bool` o concl)) THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[COPRIME_RMUL] THEN STRIP_TAC THEN
    MATCH_MP_TAC PGT_JACOBI_NEG_RESIDUE THEN
    SUBGOAL_THEN `~(p = 2) /\ ~(p divides n)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[COPRIME_REFL; PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PGT_DEGREE_ONE_RESIDUE; QGN_NEG_SQUAREFREE; INT_DIVIDES_RNEG;
      GSYM num_divides];
    REWRITE_TAC[EXP_2; JACOBI_LMUL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(jacobi(p,n) = &0)` MP_TAC THENL
     [REWRITE_TAC[JACOBI_EQ_0] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `n:num`] JACOBI_CASES) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV]);;

let IMAGINARY_QUADRATIC_NORM_RESIDUE = prove
 (`!(k:A ring) x n j.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ (n == 3) (mod 4) /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
        coprime(ideal_norm (ring_of_integers k) j,2 * n)
        ==> jacobi(ideal_norm (ring_of_integers k) j,n) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`]
    IDEAL_NORM_FACTORIZATION) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`]
    DEDEKIND_IDEAL_FACTORIZATION) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
  ABBREV_TAC
   `s = {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             (j:A->bool) SUBSET p}` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!P:A->bool. P IN s
                ==> jacobi(ideal_norm (ring_of_integers k) P,n) = &1`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC PGT_PRIME_IDEAL_JACOBI THEN EXISTS_TAC `x:A` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`; `P:A->bool`]
      IDEAL_NORM_SUBSET_DIVIDES) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
    UNDISCH_TAC
     `coprime(ideal_norm (ring_of_integers k) (j:A->bool),2 * n)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[JACOBI_NPRODUCT_LEFT; JACOBI_LEXP; IPRODUCT_EQ_1; INT_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The characters of d and of n / d agree: their product is the character    *)
(* of n, which is trivial.                                                   *)
(* ------------------------------------------------------------------------- *)

let GENUS_CHARACTER_COMPLEMENT = prove
 (`!(k:A ring) x n d a.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ (n == 3) (mod 4) /\ d divides n /\
        a IN group_carrier(class_group(ring_of_integers k))
        ==> genus_character k (n DIV d) a = genus_character k d a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PGT_CONG_3_MOD_4_ODD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(A->bool)->bool`; `2 * n`]
    GNC_CLASS_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPEC_ALL IMAGINARY_QUADRATIC_NORM_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(d:num) divides n` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ODD_MULT; MULT_EQ_0; DE_MORGAN_THM]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `d * e:num`; `d:num`; `j:A->bool`]
    GENUS_CHARACTER_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `d * e:num`; `e:num`; `j:A->bool`]
    GENUS_CHARACTER_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `coprime(ideal_norm (ring_of_integers k) (j:A->bool),d) /\
    coprime(ideal_norm (ring_of_integers k) j,e)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `coprime(ideal_norm (ring_of_integers k) (j:A->bool),2 * d * e)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[JACOBI_RMUL; JACOBI_CASES]);;

(* ------------------------------------------------------------------------- *)
(* Legendre's theorem: if N(j) = m is prime to 2 n and (m / q) = 1 for all   *)
(* primes q of n, then m is a norm from k: u^2 + n v^2 = m w^2 with w <> 0.  *)
(* With m = m0 r^2, m0 squarefree, the form x^2 + n y^2 - m0 z^2 has a zero: *)
(* m0 is a square modulo the primes of n, and -n modulo the primes of m0,    *)
(* which have odd exponent in m.                                             *)
(* ------------------------------------------------------------------------- *)

let PGT_RESIDUES_IMP_NORM = prove
 (`!(k:A ring) x n j.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
        coprime(ideal_norm (ring_of_integers k) j,2 * n) /\
        (!q. prime q /\ q divides n
             ==> jacobi(ideal_norm (ring_of_integers k) j,q) = &1)
        ==> ?u v w:int.
                ~(w = &0) /\
                u pow 2 + &n * v pow 2 =
                &(ideal_norm (ring_of_integers k) j) * w pow 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QGN_NEG_SQUAREFREE) THEN
  ABBREV_TAC `m = ideal_norm (ring_of_integers k) (j:A->bool)` THEN
  MP_TAC(SPEC `m:num` SQUAREFREE_DECOMPOSITION) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m0:num`; `r:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(m0 = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_0]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(n:num,m0) /\ coprime(m0,2) /\ ~(r = 0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(m0 * r EXP 2,2 * n)` THEN
    ASM_CASES_TAC `r = 0` THEN
    ASM_REWRITE_TAC[EXP_2; MULT_CLAUSES; COPRIME_0; MULT_EQ_1; ARITH_EQ] THEN
    SPEC_TAC(`2`,`t:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`1`; `n:num`; `m0:num`] RDI_LEGENDRE_BITS) THEN
  ASM_REWRITE_TAC[SQUAREFREE_1; COPRIME_1] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DIVIDES_ONE] THEN MESON_TAC[PRIME_1];
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[legbit; MULT_CLAUSES; INT_JACOBI_NUMS; PRIME_IMP_NZ] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
      ASM_REWRITE_TAC[JACOBI_LMUL; JACOBI_SQUARED] THEN
      COND_CASES_TAC THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[MULT_CLAUSES; SQUARE_MOD_SQUAREFREE; INT_ABS_NUM;
        NUM_OF_INT_OF_NUM; GSYM num_divides] THEN X_GEN_TAC `l:num` THEN
      STRIP_TAC THEN
      MATCH_MP_TAC PGT_ODD_INDEX_RESIDUE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `x:A`; `j:A->bool`] THEN
      ASM_REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN
      REPEAT CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `coprime(m0:num,2)` THEN UNDISCH_TAC `2 divides m0` THEN
        REWRITE_TAC[IMP_IMP] THEN
        DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
         `p divides m /\ coprime(m,p) ==> p divides 1`)) THEN
        REWRITE_TAC[DIVIDES_ONE; ARITH_EQ];
        DISCH_TAC THEN
        SUBGOAL_THEN `l divides 1` MP_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`(l:num) divides n`; `(l:num) divides m0`;
            `coprime(n:num,m0)`] THEN
          CONV_TAC NUMBER_RULE;
          REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]];
        ASM_SIMP_TAC[INDEX_MUL; INDEX_EXP; EXP_EQ_0; ODD_ADD; ODD_MULT;
                     ARITH] THEN
        ASM_SMT_TAC[SQUAREFREE_PRIME_INDEX; INDEX_EQ_0; PRIME_1]]];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`; `w:int`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u * &r:int`; `v * &r:int`; `w:int`] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`&1:int`; `&n:int`; `&1:int`; `u:int`; `v:int`;
                  `&0:int`] SLG_POS_ZERO) THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* The principal genus theorem: a class is a square iff the genus            *)
(* characters of the divisors d = 1 (mod 4) of n are 1 on it. For a prime    *)
(* q = 3 (mod 4) of n the character of q is that of n / q = 1 (mod 4).       *)
(* ------------------------------------------------------------------------- *)

let GENUS_CHARACTER_SQUARE_CLASS = prove
 (`!(k:A ring) x n a.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ (n == 3) (mod 4) /\
        a IN group_carrier(class_group(ring_of_integers k))
        ==> ((?c. c IN group_carrier(class_group(ring_of_integers k)) /\
                  a = group_pow (class_group(ring_of_integers k)) c 2) <=>
             (!d. d divides n /\ (d == 1) (mod 4)
                  ==> genus_character k d a = &1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PGT_CONG_3_MOD_4_ODD) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:(A->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_2] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x:A`; `n:num`; `d:num`; `c:(A->bool)->bool`;
      `c:(A->bool)->bool`] GENUS_CHARACTER_MUL) THEN
    ASM_SMT_TAC[PGT_CONG_1_MOD_4_ODD];
    DISCH_THEN(LABEL_TAC "H")] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(A->bool)->bool`; `2 * n`]
    GNC_CLASS_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[IMAGINARY_QUADRATIC_SQUARE_CLASS] THEN
  MATCH_MP_TAC PGT_RESIDUES_IMP_NORM THEN EXISTS_TAC `x:A` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ODD_MULT]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `m = ideal_norm (ring_of_integers k) (j:A->bool)` THEN
  SUBGOAL_THEN `coprime(m:num,q) /\ coprime(m,e)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(m,2 * q * e)` THEN
    SPEC_TAC(`2`,`t:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d divides q * e /\ ODD d /\ coprime(m,d) /\ (d == 1) (mod 4)
        ==> jacobi(m,d) = &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENUS_CHARACTER_VALUE];
    ALL_TAC] THEN
  ASM_CASES_TAC `(q == 1) (mod 4)` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(e == 1) (mod 4)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SNQ_MOD4_MUL; SLG_ODD_MOD4];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; DISCH_TAC] THEN
  ASM_SMT_TAC[IMAGINARY_QUADRATIC_NORM_RESIDUE; JACOBI_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* Counting: a squarefree n has 2^omega(n) divisors, and for n = 3 (mod 4)   *)
(* half of them are 1 modulo 4 (d -> n / d exchanges the two classes).       *)
(* ------------------------------------------------------------------------- *)

let PGT_CARD_SQUAREFREE_DIVISORS = prove
 (`!n. squarefree n
       ==> CARD {d | d divides n} =
           2 EXP (CARD {p | prime p /\ p divides n})`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_0]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides n}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CARD_POWERSET] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`\U. nproduct U (\p:num. p)`; `\d. {p | prime p /\ p divides d}`] THEN
  ASM_SMT_TAC[FINITE_POWERSET; SNC_PRIME_SUPPORT; FINITE_SUBSET;
    SQUAREFREE_DIVIDES; SQUAREFREE_DIVISOR; SQUAREFREE_EXPAND]);;

let PGT_CARD_DIVISORS_MOD_4 = prove
 (`!n. squarefree n /\ (n == 3) (mod 4)
       ==> CARD {d | d divides n /\ (d == 1) (mod 4)} =
           2 EXP (CARD {p | prime p /\ p divides n} - 1)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PGT_CONG_3_MOD_4_ODD) THEN
  SUBGOAL_THEN
   `FINITE {d | d divides n /\ (d == 1) (mod 4)} /\
    FINITE {d | d divides n /\ (d == 3) (mod 4)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_DIVISORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {d | d divides n /\ (d == 3) (mod 4)} =
    CARD {d | d divides n /\ (d == 1) (mod 4)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
    MAP_EVERY EXISTS_TAC [`\d. n DIV d`; `\d. n DIV d`] THEN
    ASM_SMT_TAC[divides; DIV_MULT; ODD_MULT; SNQ_MOD4_MUL; SLG_ODD_MOD4];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` PGT_CARD_SQUAREFREE_DIVISORS) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `{d | d divides n} =
    {d | d divides n /\ (d == 1) (mod 4)} UNION
    {d | d divides n /\ (d == 3) (mod 4)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[divides; SLG_ODD_MOD4; ODD_MULT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[divides; SLG_ODD_MOD4; ODD_MULT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `~(CARD {p | prime p /\ p divides n} = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; FINITE_SPECIAL_DIVISORS; GSYM MEMBER_NOT_EMPTY;
      IN_ELIM_THM] THEN
    MATCH_MP_TAC PRIME_FACTOR THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[EXP]);;

(* ------------------------------------------------------------------------- *)
(* For divisors d, e = 1 (mod 4) of a squarefree n, the number               *)
(* d e / gcd(d,e)^2 (the product of the primes dividing exactly one of d, e) *)
(* is again a divisor = 1 (mod 4) of n, and d -> d e / gcd(d,e)^2 is an      *)
(* involution.                                                               *)
(* ------------------------------------------------------------------------- *)

let PGT_DIVISOR_INVOLUTION = prove
 (`!n d e.
        squarefree n /\ d divides n /\ e divides n /\
        (d == 1) (mod 4) /\ (e == 1) (mod 4)
        ==> ((d * e) DIV (gcd(d,e) EXP 2)) divides n /\
            ((d * e) DIV (gcd(d,e) EXP 2) == 1) (mod 4) /\
            (((d * e) DIV (gcd(d,e) EXP 2)) * e) DIV
            (gcd((d * e) DIV (gcd(d,e) EXP 2),e) EXP 2) = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `squarefree d /\ squarefree e /\ ODD d /\ ODD e`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_DIVISOR; PGT_CONG_1_MOD_4_ODD]; ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `e:num`] GCD_COPRIME_EXISTS) THEN
  SUBGOAL_THEN `~(gcd(d,e) = 0)` MP_TAC THENL
   [ASM_SMT_TAC[GCD_ZERO];
    ALL_TAC] THEN
  SPEC_TAC(`gcd(d,e)`,`g:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SQUAREFREE_MUL; ODD_MULT]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `((a * g) * (b * g)) DIV (g EXP 2) = a * b` SUBST1_TAC THENL
   [SUBGOAL_THEN `(a * g) * (b * g) = g EXP 2 * (a * b)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_2; MULT_AC];
      MATCH_MP_TAC DIV_MULT THEN ASM_REWRITE_TAC[EXP_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `gcd(a * b,b * g) = b` SUBST1_TAC THENL
   [UNDISCH_TAC `coprime(a:num,g)` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a * g) divides n`; `(b * g) divides n`; `coprime(a:num,b)`] THEN
    CONV_TAC NUMBER_RULE;
    ASM_SMT_TAC[SNQ_MOD4_MUL; SLG_ODD_MOD4; ODD_MULT];
    SUBGOAL_THEN `(a * b) * (b * g) = b EXP 2 * (a * g)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_2; MULT_AC];
      MATCH_MP_TAC DIV_MULT THEN ASM_REWRITE_TAC[EXP_EQ_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the genus characters of the divisors d = 1 (mod 4) at a class: *)
(* all terms are 1 at a square; at a class with character -1 at e the        *)
(* involution above changes the sign of every term.                          *)
(* ------------------------------------------------------------------------- *)

let GENUS_CHARACTER_SUM = prove
 (`!(k:A ring) x n a.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ (n == 3) (mod 4) /\
        a IN group_carrier(class_group(ring_of_integers k))
        ==> isum {d | d divides n /\ (d == 1) (mod 4)}
                 (\d. genus_character k d a) =
            if ?c. c IN group_carrier(class_group(ring_of_integers k)) /\
                   a = group_pow (class_group(ring_of_integers k)) c 2
            then &(2 EXP (CARD {p | prime p /\ p divides n} - 1)) else &0`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GENUS_CHARACTER_SQUARE_CLASS] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PGT_CONG_3_MOD_4_ODD) THEN
  SUBGOAL_THEN `FINITE {d | d divides n /\ (d == 1) (mod 4)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_DIVISORS];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[ISUM_CONST; PGT_CARD_DIVISORS_MOD_4;
      INT_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `genus_character k e (a:(A->bool)->bool) = -- &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x:A`; `n:num`; `e:num`; `a:(A->bool)->bool`;
      `a:(A->bool)->bool`] GENUS_CHARACTER_MUL) THEN
    ASM_SMT_TAC[PGT_CONG_1_MOD_4_ODD];
    ALL_TAC] THEN
  MATCH_MP_TAC(INT_ARITH `s:int = --s ==> s = &0`) THEN
  REWRITE_TAC[GSYM ISUM_NEG] THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`\d. (d * e) DIV (gcd(d,e) EXP 2)`;
    `\d. (d * e) DIV (gcd(d,e) EXP 2)`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PGT_DIVISOR_INVOLUTION] THEN
  MP_TAC(SPEC_ALL GENUS_CHARACTER_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PGT_CONG_1_MOD_4_ODD]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A prime ideal P of norm l, where l is a prime number not dividing n and   *)
(* a quadratic residue at every prime of n: all genus characters are 1 at    *)
(* the class of P, which is therefore a square.                              *)
(* ------------------------------------------------------------------------- *)

let GENUS_CLASS_PRIME_SQUARE = prove
 (`!(k:A ring) x n l P.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ (n == 3) (mod 4) /\
        prime l /\ ~(l divides n) /\
        (!q. prime q /\ q divides n ==> ~legbit q (&l)) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ideal_norm (ring_of_integers k) P = l
        ==> ?c. c IN group_carrier(class_group(ring_of_integers k)) /\
                ideal_class (ring_of_integers k) P =
                group_pow (class_group(ring_of_integers k)) c 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[GENUS_CHARACTER_SQUARE_CLASS; IDEAL_CLASS_IN_CLASS_GROUP;
    RING_OF_INTEGERS] THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PGT_CONG_1_MOD_4_ODD) THEN
  SUBGOAL_THEN `coprime(l:num,d)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[DIVIDES_TRANS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GENUS_CHARACTER_VALUE] THEN
  GEN_REWRITE_TAC LAND_CONV [JACOBI] THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `ODD d` THEN ASM_REWRITE_TAC[ODD]; ALL_TAC] THEN
  MATCH_MP_TAC IPRODUCT_EQ_1 THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `jacobi(l,q) = &1`
   (fun th -> REWRITE_TAC[th; INT_POW_ONE]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  ASM_SIMP_TAC[legbit; INT_JACOBI_NUMS; PRIME_IMP_NZ] THEN
  MP_TAC(SPECL [`l:num`; `q:num`] JACOBI_CASES) THEN
  MP_TAC(SPECL [`l:num`; `q:num`] JACOBI_EQ_0) THEN
  SUBGOAL_THEN `coprime(l:num,q)` (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY UNDISCH_TAC [`coprime(l:num,d)`; `(q:num) divides d`] THEN
    CONV_TAC NUMBER_RULE;
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The parity of the number of squares in the class group, for any           *)
(* squarefree n > 1: it depends only on the discriminant and on n, so it is  *)
(* the parity of genus_class_number n.                                       *)
(* ------------------------------------------------------------------------- *)

let GENUS_CLASS_NUMBER_PARITY = prove
 (`!(k:A ring) x n.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ 1 < n
        ==> (ODD(CARD {group_pow (class_group(ring_of_integers k)) c 2 | c |
                       c IN group_carrier(class_group(ring_of_integers k))})
             <=> ODD(genus_class_number n))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[QUADRATIC_RATIONAL_GENUS_ODD;
    IMAGINARY_QUADRATIC_GENUS_ODD] THEN
  ASM_SMT_TAC[QUADRATIC_FIELD_DISCRIMINANT;
    RDI_MODEL_FIELD]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_genustheory_iface;;
type_invention_error := ellport_genustheory_tie;;
