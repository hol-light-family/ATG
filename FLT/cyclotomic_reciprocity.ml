(* ========================================================================= *)
(* The cyclotomic case of Artin reciprocity and Artin's theorem on the       *)
(* kernel of the Frobenius map, with the fields of Artin's crossing          *)
(* argument. R4: for K = Q(z), z of order m, with prime field Q0 =           *)
(* subfield_generated K {}, the Frobenius map outside the primes over m,     *)
(* idele_frobenius_outside (Q0,K) I S_m of FLT/idele_frobenius.ml, kills     *)
(* the principal idele of every y in Q0 that is positive at the embedding of *)
(* Q0 and congruent to 1 to depth v_P(m) at each prime P over m              *)
(* (CYCLOTOMIC_FIELD_IDELE_FROBENIUS_PRINCIPAL, the elementwise form).       *)
(* Equivalently it kills every principal idele that is an adjuster for (m)   *)
(* over 1 in the sense of FLT/idele_adjusters.ml                             *)
(* (CYCLOTOMIC_FIELD_IDELE_FROBENIUS_ADJUSTER). This is Lang's computation   *)
(* for Q(zeta_m)/Q (ANT X.1), the base case of Artin's crossing argument R5  *)
(* (Lang ANT X.2). R5f, the field side of R5, is Artin's lemma               *)
(* (CYCLOTOMIC_CROSSING_FIELDS). R5 is Artin's theorem on the kernel         *)
(* (IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS, Lang ANT X.2 Theorem 2): for l/k   *)
(* cyclic Galois and unramified outside a finite set S of nonzero primes     *)
(* there is a nonzero ideal m0 of O_k with support in S such that every      *)
(* adjuster x for m0 over 1 with idele_frobenius_outside (k,l) h S x = I     *)
(* lies in NG(k,l), the principal ideles times the norms. The file adds no   *)
(* constants.                                                                *)
(*                                                                           *)
(* Route of R4. The map f = art o adele_map is a homomorphism from the units *)
(* of Q0 to Gal(K/Q0) (IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM; the group is    *)
(* abelian by CYCLOTOMIC_FIELD_GALOIS_GROUP_ABELIAN). At a prime p not       *)
(* dividing m only P0 = (p) has a nonzero valuation, 1, so f(p) is the       *)
(* Frobenius element at the chosen prime over P0, which maps z to z^p        *)
(* (CYCLOTOMIC_FIELD_IDELE_FROBENIUS_PRIME, by                               *)
(* CYCLOTOMIC_FIELD_FROBENIUS_ELEMENT). By induction on the prime factors,   *)
(* f(a) z = z^a for every positive integer a prime to m                      *)
(* (CYCLOTOMIC_FIELD_GALOIS_HOMOMORPHISM_NUM). A positive y in Q0 is a / b   *)
(* with a and b coprime positive integers                                    *)
(* (PRIME_SUBFIELD_POSITIVE_COPRIME_QUOTIENT), and the depth condition makes *)
(* y a unit at the primes over m, so b is prime to m and a == b (mod m)      *)
(* (PRIME_SUBFIELD_NEAR_ONE_CONGRUENT, via DEDEKIND_IDEAL_SUBSET_VALUATION). *)
(* Then f(a) = f(b), as both map z to z^a = z^b                              *)
(* (CYCLOTOMIC_FIELD_GALOIS_GROUP_EQ), and f(a) = f(b) f(y) gives f(y) = I.  *)
(*                                                                           *)
(* Artin's lemma. For l/k abelian Galois of degree N, an embedding j of l    *)
(* into a field om of characteristic 0 with roots of unity of every order,   *)
(* g0 IN Gal(l/k) and a finite nonempty set of nonzero primes P of k, there  *)
(* are a root of unity z of order n > 1 whose prime factors exceed any given *)
(* bound, a subfield e of W = j(l)(z) fixed by some t IN Gal(W/k)            *)
(* restricting to g0, and subfields ee P of e such that j(l) lies in (ee     *)
(* P)(z) and ee P has a prime of residue degree 1 over P                     *)
(* (CYCLOTOMIC_CROSSING_FIELDS). The moduli come from van der Waerden's      *)
(* lemmas: a prime p with ord_p(a) = q^r (ORDER_EQ_PRIME_POWER_EXISTS, Lang  *)
(* X.2 Lemma 1, proved directly) gives, for a = N(P), moduli m_P with b_P    *)
(* such that 2N divides the orders of a and b_P modulo m_P and they are      *)
(* independent (ORDER_INDEPENDENT_MODULUS_EXISTS, Lemma 2), pairwise coprime *)
(* (ORDER_INDEPENDENT_MODULUS_FAMILY), and x == b_P (mod m_P) for all P      *)
(* (CHINESE_REMAINDER_FAMILY). Gal(W/k) is Gal(l/k) x (Z/n)^x                *)
(* (CYCLOTOMIC_COMPOSITUM_GALOIS_ELEMENT, from                               *)
(* CYCLOTOMIC_EXTENSION_DEGREE_UNRAMIFIED: [F(z):F] = phi(n) when the primes *)
(* dividing n are unramified in F, by Minkowski), which gives t with t z =   *)
(* z^x. With z_P = z^(n/m_P) and F_P the Frobenius element at a prime of W   *)
(* over P (F_P z = z^N(P), NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY),    *)
(* H_P is the subgroup of the f whose restriction to l is g0^w F_P^v and     *)
(* with f z_P = z_P^(b_P^w N(P)^v); ee P = Fix(H_P) and e = Fix(INTERS H_P). *)
(* If f IN H_P fixes z then b_P^w N(P)^v == 1 (mod m_P), so N divides v and  *)
(* w and f is trivial on l, whence j(l) lies in (ee P)(z)                    *)
(* (GALOIS_FIXED_FIELD_ADJOIN); F_P IN H_P gives the prime of degree one     *)
(* (FIXED_FIELD_FROBENIUS_RESIDUE_DEGREE_EQ_1, by                            *)
(* NUMBER_FIELD_RESIDUE_DEGREE_EQ_1_POW).                                    *)
(*                                                                           *)
(* Route of R5. R5c is the case of l/k cyclic inside c = k(z), z of order n, *)
(* with S containing the primes over n                                       *)
(* (CYCLOTOMIC_SUBEXTENSION_KERNEL_NORMS). R4 over the base k                *)
(* (CYCLOTOMIC_EXTENSION_IDELE_FROBENIUS_ADJUSTER, from R4 by                *)
(* IDELE_FROBENIUS_OUTSIDE_RESTRICTION for Q0(z)/Q0 along Q0 -> k) puts the  *)
(* principal adjusters for m0 = mS (n), mS supported exactly on S, in the    *)
(* kernel of art_S (IDELE_FROBENIUS_OUTSIDE_TOWER), and the norms are there  *)
(* (IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM); so in the group J of adjusters for *)
(* m0 the subgroup J INTER NG (IDELE_ADJUSTER_NORM_GROUP) lies in J INTER    *)
(* ker, both have index [l:k] in J (IDELE_ADJUSTER_NORM_INDEX,               *)
(* IDELE_ADJUSTER_FROBENIUS_INDEX), and they are equal                       *)
(* (ABELIAN_SUBGROUP_EQ_INDEX). For cyclic l/k with generator g0 and a       *)
(* finite set ps of primes outside S, Artin's crossing                       *)
(* (CYCLIC_PRIME_IDELES_CROSSING) gives one idele c such that each prime     *)
(* idele pi_P at P IN ps is y c^d with y IN NG(k,l) and art(pi_P) = g0^d.    *)
(* Inside an algebraic closure om of l, Artin's lemma gives z, e and the ee  *)
(* P; with E = (e) and E_P = (ee P), R5c applies to j(l)E_P/E_P, which is    *)
(* cyclic (CYCLIC_EXTENSION_COMPOSITUM) and unramified outside the primes    *)
(* over S and n (UNRAMIFIED_COMPOSITUM_OUTSIDE,                              *)
(* NUMBER_FIELD_FINITE_PRIMES_OVER);                                         *)
(* IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE gives an adjuster b over E,   *)
(* for a modulus inside all the m0_P O_E, with art(b) = t on j(l)E, and c =  *)
(* N(b) has art(c) = g0 (IDELE_FROBENIUS_OUTSIDE_RESTRICTION). Each P is     *)
(* then PRIME_IDELE_CROSSING_STEP: with Q the prime of degree one over P in  *)
(* E_P and cp = N_{E/E_P}(b), z = pi_Q cp^(-d) is an adjuster for m0_P whose *)
(* Frobenius map is I, so z IN NG(E_P,j(l)E_P) by R5c and its norm pi_P      *)
(* c^(-d) is in NG(k,l) (IDELIC_NORM_NORM_GROUP_TRANSFER of                  *)
(* FLT/second_inequality.ml). For R5 take m0 admissible for S and [l:k]      *)
(* (ADMISSIBLE_MODULUS_EXISTS); for x in the kernel, with ps its support     *)
(* outside S, IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE_REDUCTION (induction on    *)
(* the sum of |v_P(x)| over ps, ending in a unit outside S, which is a norm  *)
(* by IDELIC_NORM_ADMISSIBLE_UNITS) writes x = y c^e with art(x) = g0^e = I, *)
(* so [l:k] divides e, and c^[l:k] is a norm                                 *)
(* (IDELIC_NORM_POW_EXTENSION_DEGREE).                                       *)
(*                                                                           *)
(* Needs: FLT/second_inequality.ml (NUMBER_FIELD_ADELE_MAP_COMPONENT),       *)
(* FLT/idele_frobenius.ml (the constant,                                     *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP,                       *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE and                             *)
(* GALOIS_GROUP_RESTRICTION_EMBEDDING), ANT/cyclotomic_frobenius.ml and      *)
(* ANT/cyclotomic_split.ml (CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION), and       *)
(* FLT/artin_symbol.ml (PRIME_IDELE_EXISTS, IDELIC_NORM_PRIME_IDELE,         *)
(* ADMISSIBLE_MODULUS_EXISTS, IDELIC_NORM_ADMISSIBLE_UNITS,                  *)
(* IDELE_ADJUSTER_ONE_SUBGROUP, IDELE_NORM_GROUP_SUBGROUP, the index         *)
(* theorems IDELE_ADJUSTER_NORM_GROUP, IDELE_ADJUSTER_NORM_INDEX and         *)
(* IDELE_ADJUSTER_FROBENIUS_INDEX, and                                       *)
(* IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE).                             *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 31 theorems of this file are kept.  *)

needs "FLT/second_inequality.ml";;
needs "FLT/idele_frobenius.ml";;
needs "FLT/artin_symbol.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_split.ml";;

(* ------------------------------------------------------------------------- *)
(* Positive elements of the prime field near 1.                              *)
(* ------------------------------------------------------------------------- *)

(* An element y of the prime field of a number field that is positive at its *)
(* embeddings is a / b with a and b coprime positive integers                *)
(* (PRIME_SUBFIELD_POSITIVE_COPRIME_QUOTIENT): a common denominator          *)
(* (PRIME_SUBFIELD_COMMON_DENOMINATOR), the sign from an embedding           *)
(* (COMPLEX_EMBEDDINGS_NONEMPTY) and the gcd (GCD_COPRIME_EXISTS).           *)

let PRIME_SUBFIELD_POSITIVE_COPRIME_QUOTIENT = prove
 (`!K:A ring y.
        number_field K /\
        y IN ring_carrier(subfield_generated K {}) /\
        ~(y = ring_0 K) /\
        (!g. g IN complex_embeddings(subfield_generated K {})
             ==> &0 < Re(g y))
        ==> ?a b. ~(a = 0) /\ ~(b = 0) /\ coprime(a,b) /\
                  ring_mul K (ring_of_num K b) y = ring_of_num K a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(K:A ring) /\ ring_char K = 0 /\ (y:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; number_field;
     RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  (* a common denominator *)
  MP_TAC(ISPECL [`K:A ring`; `{y:A}`; `I:A->A`]
    PRIME_SUBFIELD_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2;
                  I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `c:int`))) THEN
  (* a positive denominator *)
  SUBGOAL_THEN
   `?d' c'. &0 < d' /\ ring_mul K (ring_of_int K d') y = ring_of_int K c':A`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_IMAGE; RING_OF_INT_NEG; RING_MUL_LNEG; RING_OF_INT];
    ALL_TAC] THEN
  (* the numerator is positive, from an embedding *)
  MP_TAC(ISPEC `subfield_generated (K:A ring) {}`
    COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD; GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:A->complex`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `real_of_int d' * Re(g(y:A)) = real_of_int c'` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A->complex) IN
                 complex_embeddings(subfield_generated K {})` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_OF_INT_SUBFIELD_GENERATED; COMPLEX_RING_OF_INT;
      RING_HOMOMORPHISM_RING_OF_INT; SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES;
      RING_HOMOMORPHISM_MUL; RING_OF_INT_IN_SUBFIELD_GENERATED; RE_MUL_CX;
      RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (c':int)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a0 b0. ~(b0 = 0) /\ ring_mul K (ring_of_num K b0) y = ring_of_num K a0:A`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_IMAGE; RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  (* lowest terms *)
  MP_TAC(SPECL [`a0:num`; `b0:num`] GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `e = gcd(a0:num,b0)` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REWRITE_TAC[GCD_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K (ring_of_num K b) y = ring_of_num K a:A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K:A ring`; `ring_of_num K e:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_MUL;
                 RING_OF_NUM_EQ_0] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(INST [`K:A ring`,`r:A ring`; `ring_of_num K b:A`,`u:A`;
                 `ring_of_num K e:A`,`w:A`; `ring_of_num K a:A`,`v:A`]
     (RING_RULE
       `ring_mul (r:A ring) (ring_mul r u w) y = ring_mul r v w
        ==> ring_mul r w (ring_mul r u y) = ring_mul r w v`)) THEN
    ASM_SMT_TAC[RING_OF_NUM; RING_OF_NUM_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `b:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul K (ring_of_num K b) y = ring_of_num K 0:A` THEN
    ASM_SIMP_TAC[RING_OF_NUM_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* If moreover y is not 1 and v_P(y - 1) >= v_P(m) at the primes P of the    *)
(* integers of the prime field that contain m, then b is prime to m and a == *)
(* b (mod m) (PRIME_SUBFIELD_NEAR_ONE_CONGRUENT). At such P, y is a unit     *)
(* (DEDEKIND_VALUATION_ADD_STRICT), so P contains neither a nor b (they are  *)
(* coprime) and v_P(a - b) = v_P(y - 1); elsewhere v_P(m) = 0, so (m)        *)
(* contains a - b (DEDEKIND_IDEAL_SUBSET_VALUATION).                         *)

let PRIME_SUBFIELD_NEAR_ONE_CONGRUENT = prove
 (`!K:A ring m y a b.
        number_field K /\ ~(m = 0) /\
        y IN ring_carrier(subfield_generated K {}) /\
        ~(y = ring_1 K) /\
        ~(a = 0) /\ ~(b = 0) /\ coprime(a,b) /\
        ring_mul K (ring_of_num K b) y = ring_of_num K a /\
        (!P. prime_ideal (ring_of_integers(subfield_generated K {}))
               P /\
             ring_of_num K m IN P
             ==> &(ideal_valuation
                    (ring_of_integers(subfield_generated K {})) P
                    (ideal_generated
                      (ring_of_integers(subfield_generated K {}))
                      {ring_of_num K m})) <=
                 dedekind_valuation
                  (ring_of_integers(subfield_generated K {}),
                   subfield_generated K {}) I P
                  (ring_sub K y (ring_1 K)))
        ==> coprime(b,m) /\ (a == b) (mod m)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `Q0 = subfield_generated (K:A ring) {}` THEN
  ABBREV_TAC `O0 = ring_of_integers(Q0:A ring)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "depth" o check (is_forall o concl)) THEN
  SUBGOAL_THEN
   `field(K:A ring) /\ ring_char K = 0 /\ (y:A) IN ring_carrier K /\
    number_field(Q0:A ring) /\ field Q0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; number_field;
     RING_CARRIER_SUBFIELD_GENERATED_SUBSET; NUMBER_FIELD_PRIME_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 Q0 = ring_0 K /\ ring_1 Q0 = ring_1 K /\
    ring_add Q0 = ring_add K /\ ring_mul Q0 = ring_mul K /\
    ring_sub Q0 = ring_sub K /\ ring_of_num Q0 = ring_of_num K /\
    ring_of_int Q0 = ring_of_int (K:A ring) /\
    ring_0 O0 = ring_0 K /\ ring_mul O0 = ring_mul K /\
    ring_sub O0 = ring_sub K /\
    ring_of_num O0 = ring_of_num K /\ ring_of_int O0 = ring_of_int K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; SUBFIELD_GENERATED;
     RING_SUB_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
     RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPEC `Q0:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_of_num (K:A ring) n IN ring_carrier O0 /\
        ring_of_num K n IN ring_carrier Q0 /\
        (ring_of_num K n = ring_0 K <=> n = 0)`
  (LABEL_TAC "num") THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`O0:A ring`; `n:num`] RING_OF_NUM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`Q0:A ring`; `n:num`] RING_OF_NUM) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 (K:A ring) IN ring_carrier Q0 /\
    ring_sub K y (ring_1 K) IN ring_carrier Q0 /\
    ~(ring_sub K y (ring_1 K) = ring_0 K) /\
    ~(y = ring_0 K) /\
    ring_add K (ring_1 K) (ring_sub K y (ring_1 K)) = y /\
    ring_sub K (ring_of_num K a) (ring_of_num K b) IN ring_carrier O0 /\
    ~(ring_sub K (ring_of_num K a) (ring_of_num K b) = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `Q0:A ring` RING_1) THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`Q0:A ring`; `y:A`; `ring_1 Q0:A`] RING_SUB) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1];
      ASM_SMT_TAC[RING_MUL_RZERO];
      MP_TAC(INST [`K:A ring`,`r:A ring`] (RING_RULE
       `ring_add (r:A ring) (ring_1 r) (ring_sub r y (ring_1 r)) = y`)) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RING_SUB];
      ASM_SMT_TAC[RING_SUB_EQ_0; INTEGRAL_DOMAIN_MUL_LCANCEL;
        FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL_RID]];
    ALL_TAC] THEN
  (* at the primes over m *)
  SUBGOAL_THEN
   `!P. prime_ideal O0 P /\ ~(P = {ring_0(K:A ring)}) /\
        ring_of_num K m IN P
        ==> ~(ring_of_num K b IN P) /\
            dedekind_valuation (O0,Q0) I P (ring_of_num K m) <=
            dedekind_valuation (O0,Q0) I P
              (ring_sub K (ring_of_num K a) (ring_of_num K b))`
  (LABEL_TAC "F1") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&(ideal_valuation O0 P (ideal_generated O0 {ring_of_num K m:A})) <=
      dedekind_valuation (O0,Q0) I P (ring_sub K y (ring_1 K))`
    ASSUME_TAC THENL
     [REMOVE_THEN "depth" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "depth" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`O0:A ring`; `Q0:A ring`; `I:A->A`; `P:A->bool`;
                   `ring_of_num K m:A`] DEDEKIND_VALUATION_IMAGE) THEN
    MP_TAC(ISPECL [`O0:A ring`; `Q0:A ring`; `I:A->A`; `P:A->bool`;
                   `ring_of_num K m:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `dedekind_valuation (O0,Q0) I P (y:A) = &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[DEDEKIND_VALUATION_ADD_STRICT; FIELD_NONTRIVIAL;
        DEDEKIND_VALUATION_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`O0:A ring`; `Q0:A ring`; `I:A->A`; `P:A->bool`;
                   `ring_of_num K b:A`; `y:A`] DEDEKIND_VALUATION_MUL) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ring_of_num K a IN P <=> ring_of_num K b IN (P:A->bool))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[DEDEKIND_VALUATION_PRIME_IDEAL; I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num K b IN (P:A->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`Q0:A ring`; `P:A->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
      ASM_SMT_TAC[PRIME_1; NUMBER_RULE
       `!a b q. coprime(a,b) /\ q divides a /\ q divides b ==> q = 1`;
         RING_OF_INT_OF_NUM; num_divides; RING_OF_INT_IN_PRIME_IDEAL];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `dedekind_valuation (O0,Q0) I P (ring_of_num K b:A) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`O0:A ring`; `Q0:A ring`; `I:A->A`; `P:A->bool`;
                     `ring_of_num K b:A`] DEDEKIND_VALUATION_IMAGE) THEN
      ASM_SMT_TAC[DEDEKIND_VALUATION_PRIME_IDEAL; I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub K (ring_of_num K a) (ring_of_num K b) =
      ring_mul K (ring_of_num K b) (ring_sub K y (ring_1 K)):A`
    SUBST1_TAC THENL
     [MP_TAC(INST [`K:A ring`,`r:A ring`; `ring_of_num K b:A`,`u:A`;
                   `ring_of_num K a:A`,`v:A`]
       (RING_RULE
         `ring_mul (r:A ring) u y = v
          ==> ring_sub r v u = ring_mul r u (ring_sub r y (ring_1 r))`)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SMT_TAC[DEDEKIND_VALUATION_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* b is prime to m *)
    REWRITE_TAC[COPRIME_PRIME_EQ] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ABBREV_TAC `Pq = ideal_generated O0 {ring_of_num K q:A}` THEN
    SUBGOAL_THEN `!n. ring_of_num K n IN (Pq:A->bool) <=> q divides n`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`O0:A ring`; `Pq:A->bool`; `q:num`]
        RING_OF_INT_IN_PRIME_IDEAL) THEN
      ASM_SMT_TAC[IDEAL_GENERATED_INC; SING_SUBSET; RING_OF_INT_OF_NUM;
        num_divides;
          RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL];
    ALL_TAC] THEN
  (* m divides a - b *)
  MP_TAC(ISPECL [`O0:A ring`;
                 `ideal_generated O0
                   {ring_sub K (ring_of_num K a) (ring_of_num K b):A}`;
                 `ideal_generated O0 {ring_of_num K m:A}`]
    DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `ring_of_num K m IN (P:A->bool)` THENL
     [REMOVE_THEN "F1" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
      MP_TAC(ISPECL [`O0:A ring`; `Q0:A ring`; `I:A->A`; `P:A->bool`;
                     `ring_of_num K m:A`] DEDEKIND_VALUATION_IMAGE) THEN
      MP_TAC(ISPECL [`O0:A ring`; `Q0:A ring`; `I:A->A`; `P:A->bool`;
                     `ring_sub K (ring_of_num K a) (ring_of_num K b):A`]
        DEDEKIND_VALUATION_IMAGE) THEN
      ASM_REWRITE_TAC[I_THM] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[INT_OF_NUM_LE];
      ASM_SMT_TAC[IDEAL_VALUATION_EQ_0; RING_IDEAL_IDEAL_GENERATED;
        SUBSET; IDEAL_GENERATED_INC; SING_SUBSET;
        IN_SING]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_sub K (ring_of_num K a) (ring_of_num K b) IN
    ideal_generated O0 {ring_of_num K m:A}`
  MP_TAC THENL
   [ASM_SMT_TAC[SUBSET; IDEAL_GENERATED_INC; SING_SUBSET; EMPTY_SUBSET; IN_SING;
     NOT_IN_EMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
  REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `K:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    UNDISCH_TAC `(u:A) IN ring_carrier O0` THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST_ALL_TAC) THEN
  UNDISCH_TAC
   `ring_sub K (ring_of_num K a) (ring_of_num K b) =
    ring_mul K (ring_of_num K m) (ring_of_int K n):A` THEN
  ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_SUB;
    GSYM RING_OF_INT_MUL; RING_OF_INT_EQ; num_congruent; int_congruent] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius map outside m in Q(zeta_m)/Q.                               *)
(* ------------------------------------------------------------------------- *)

(* At a rational prime p not dividing m the Frobenius map outside the primes *)
(* over m maps the principal idele of p to the automorphism z |-> z^p        *)
(* (CYCLOTOMIC_FIELD_IDELE_FROBENIUS_PRIME): only P0 = (p) has a nonzero     *)
(* valuation, 1 (DEDEKIND_VALUATION_IMAGE, IDEAL_VALUATION_PRIME), the       *)
(* chosen prime over P0 exists (NUMBER_FIELD_PRIME_IDEALS_ABOVE),            *)
(* and the product has the single factor at P0 (GROUP_SUM_SUPERSET,          *)
(* GROUP_SUM_SING).                                                          *)

let CYCLOTOMIC_FIELD_IDELE_FROBENIUS_PRIME = prove
 (`!K:A ring z m p.
        number_field K /\ z IN ring_carrier K /\ ring_order K z = m /\
        subfield_generated K {z} = K /\ prime p /\ ~(p divides m)
        ==> idele_frobenius_outside (subfield_generated K {},K) I
              {P | prime_ideal
                     (ring_of_integers(subfield_generated K {})) P /\
                   ring_of_num (subfield_generated K {}) m IN P}
              (adele_map (subfield_generated K {})
                 (ring_of_num (subfield_generated K {}) p)) z =
            ring_pow K z p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(K:A ring) /\ ring_char K = 0 /\ ~(m = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[number_field];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((p:num) divides 0)` THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `K:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(subfield_generated (K:A ring) {}) /\
    ring_homomorphism(subfield_generated K {},K) (I:A->A) /\
    galois_extension(subfield_generated K {},K) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
     field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
     CYCLOTOMIC_FIELD_GALOIS_EXTENSION];
    ALL_TAC] THEN
  (* the prime P0 = (p) of the integers of the prime field *)
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated K {}))
          {ring_of_num K p:A}` THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated K {})) P0 /\
    ~(P0 = {ring_0 K:A})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num K p IN (P0:A->bool) /\ ~(ring_of_num K m IN P0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_INC; RING_OF_NUM; RING_OF_INTEGERS;
     RING_OF_INT_IN_PRIME_IDEAL;
       RING_OF_INT_SUBFIELD_GENERATED;
     RING_OF_INT_OF_NUM; num_divides];
    ALL_TAC] THEN
  (* the valuations of p *)
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers(subfield_generated K {})) P /\
        ~(P = {ring_0 K:A})
        ==> finite_adele_valuation
             (ring_of_integers(subfield_generated K {})) P
             (SND(adele_map (subfield_generated K {})
                   (ring_of_num K p))) =
            if P0 = P then &1 else &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[adele_map] THEN
    SUBGOAL_THEN
     `ring_of_num K p IN
      ring_carrier(ring_of_integers(subfield_generated (K:A ring) {})) /\
      ring_of_num K p IN ring_carrier(subfield_generated K {}) /\
      ~(ring_of_num K p = ring_0 K)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS;
         RING_OF_NUM_SUBFIELD_GENERATED];
        ASM_SMT_TAC[RING_OF_NUM; RING_OF_NUM_SUBFIELD_GENERATED];
        ASM_SIMP_TAC[RING_OF_NUM_EQ_0; NUMBER_RULE `((0:num) divides n) <=> n =
          0`] THEN
        ASM_MESON_TAC[PRIME_0]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MAP; RING_OF_INTEGERS;
      CONJUNCT2 SUBFIELD_GENERATED; RING_OF_INTEGERS_FRACTION_FIELD] THEN
    MP_TAC(ISPECL
     [`ring_of_integers(subfield_generated (K:A ring) {})`;
      `subfield_generated (K:A ring) {}`; `I:A->A`; `P:A->bool`;
      `ring_of_num K p:A`] DEDEKIND_VALUATION_IMAGE) THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; SUBFIELD_GENERATED; I_THM;
      IDEAL_VALUATION_PRIME; RING_OF_INTEGERS_FRACTION_FIELD];
    ALL_TAC] THEN
  (* the chosen prime Q over P0 and its Frobenius element *)
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers K)
     (@Q. prime_ideal (ring_of_integers K) Q /\ IMAGE (I:A->A) P0 SUBSET Q) /\
    IMAGE (I:A->A) P0 SUBSET
     (@Q. prime_ideal (ring_of_integers K) Q /\ IMAGE (I:A->A) P0 SUBSET Q)`
  MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
                   `I:A->A`; `P0:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SMT_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = @Q. prime_ideal (ring_of_integers K) Q /\
            IMAGE (I:A->A) P0 SUBSET Q` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (K:A ring) {}`; `K:A ring`;
                 `P0:A->bool`; `Q:A->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (K:A ring) {}`; `K:A ring`;
                 `P0:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num K p IN (Q:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `m:num`; `p:num`; `Q:A->bool`]
    CYCLOTOMIC_FIELD_FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* the product has the single factor at P0 *)
  REWRITE_TAC[idele_frobenius_outside; RING_OF_NUM_SUBFIELD_GENERATED;
              RING_OF_INTEGERS; CONJUNCT2 SUBFIELD_GENERATED] THEN
  AP_THM_TAC THEN
  W(fun (asl,w) ->
    let gg,args = strip_comb(lhand w) in
    MP_TAC(ISPECL [el 0 args; el 1 args; `{P0:A->bool}`; el 2 args]
      GROUP_SUM_SUPERSET)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_SING; GROUP_ZPOW_1]);;

(* A homomorphism f from the units of the prime field to Gal(K/Q0) with f(p) *)
(* z = z^p at the primes p not dividing m has f(a) z = z^a for every         *)
(* positive integer a prime to m (CYCLOTOMIC_FIELD_GALOIS_HOMOMORPHISM_NUM), *)
(* by induction on the prime factors of a: the group multiplies by           *)
(* composition and its elements are ring homomorphisms.                      *)

let CYCLOTOMIC_FIELD_GALOIS_HOMOMORPHISM_NUM = prove
 (`!K:A ring z m f.
        number_field K /\ z IN ring_carrier K /\ ring_order K z = m /\
        subfield_generated K {z} = K /\
        group_homomorphism
         (unit_group(subfield_generated K {}),
          galois_group(subfield_generated K {},K) I) f /\
        (!p. prime p /\ ~(p divides m)
             ==> f(ring_of_num K p) z = ring_pow K z p)
        ==> !a. ~(a = 0) /\ coprime(a,m)
                ==> f(ring_of_num K a) z = ring_pow K z a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "fp" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `field(K:A ring) /\ ring_char K = 0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ~(a = 0)
        ==> ring_of_num K a IN
            group_carrier(unit_group(subfield_generated (K:A ring) {}))`
  (LABEL_TAC "unit") THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
      CONJUNCT2 SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `a:num`]
        RING_OF_NUM) THEN REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; NUMBER_RULE `((0:num) divides n) <=> n =
        0`]];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `a:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN STRIP_TAC THEN
  ASM_CASES_TAC `a = 1` THENL
   [ASM_SIMP_TAC[RING_POW_1; RING_OF_NUM_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_SIMP_TAC[UNIT_GROUP; GALOIS_GROUP; SUBFIELD_GENERATED; I_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC `a:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `~(p = 0) /\ ~(b = 0) /\ b < p * b /\ coprime(b,m) /\ ~(p divides m)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ASM_MESON_TAC[MULT_CLAUSES];
      MP_TAC(SPECL [`1`; `p:num`; `b:num`] LT_MULT_RCANCEL) THEN
      ASM_SMT_TAC[];
      UNDISCH_TAC `coprime(p * b:num,m)` THEN CONV_TAC NUMBER_RULE;
      DISCH_TAC THEN
      MP_TAC(SPECL [`p * b:num`; `m:num`; `p:num`] (NUMBER_RULE
        `!a b q. coprime(a,b) /\ q divides a /\ q divides b ==> q = 1`)) THEN
      ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL] THEN ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `b:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REMOVE_THEN "fp" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:A->A->A)(ring_of_num K p) IN
    group_carrier(galois_group(subfield_generated K {},K) I)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_of_num K p:A`; `ring_of_num K b:A`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP; GALOIS_GROUP; CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_POW;
    GALOIS_GROUP_RING_HOMOMORPHISM; RING_POW_POW]);;

(* R4. The Frobenius map outside the primes over m kills the principal idele *)
(* of every y in the prime field that is positive and near 1 to depth v_P(m) *)
(* at each P over m (CYCLOTOMIC_FIELD_IDELE_FROBENIUS_PRINCIPAL). For m = 0  *)
(* there is no prime outside S_0.                                            *)

let CYCLOTOMIC_FIELD_IDELE_FROBENIUS_PRINCIPAL = prove
 (`!K:A ring z m y.
        number_field K /\ z IN ring_carrier K /\ ring_order K z = m /\
        subfield_generated K {z} = K /\
        y IN ring_carrier(subfield_generated K {}) /\
        ~(y = ring_0(subfield_generated K {})) /\
        (!P. prime_ideal (ring_of_integers(subfield_generated K {}))
               P /\
             ring_of_num (subfield_generated K {}) m IN P
             ==> y = ring_1(subfield_generated K {}) \/
                 &(ideal_valuation
                    (ring_of_integers(subfield_generated K {})) P
                    (ideal_generated
                      (ring_of_integers(subfield_generated K {}))
                      {ring_of_num (subfield_generated K {}) m})) <=
                 dedekind_valuation
                  (ring_of_integers(subfield_generated K {}),
                   subfield_generated K {}) I P
                  (ring_sub (subfield_generated K {}) y
                     (ring_1(subfield_generated K {})))) /\
        (!g. g IN complex_embeddings(subfield_generated K {})
             ==> &0 < Re(g y))
        ==> idele_frobenius_outside (subfield_generated K {},K) I
              {P | prime_ideal
                     (ring_of_integers(subfield_generated K {})) P /\
                   ring_of_num (subfield_generated K {}) m IN P}
              (adele_map (subfield_generated K {}) y) = I`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(K:A ring) /\ ring_char K = 0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [(* no primes outside S_0 *)
    REWRITE_TAC[idele_frobenius_outside] THEN
    ASM_SMT_TAC[GALOIS_GROUP; GROUP_SUM_EQ_ID; RING_OF_NUM_0; RING_OF_INTEGERS;
      SUBFIELD_GENERATED; IN_RING_IDEAL_0;
      PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  (* the Galois side *)
  MP_TAC(ISPEC `K:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated K {},K) (I:A->A) /\
    galois_extension(subfield_generated K {},K) (I:A->A) /\
    abelian_group(galois_group(subfield_generated K {},K) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
     RING_MONOMORPHISM_IMP_HOMOMORPHISM; CYCLOTOMIC_FIELD_GALOIS_EXTENSION;
     CYCLOTOMIC_FIELD_GALOIS_GROUP_ABELIAN];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = idele_frobenius_outside (subfield_generated K {},K) I
         {P | prime_ideal
                (ring_of_integers(subfield_generated K {})) P /\
              ring_of_num K m IN P} o
        adele_map (subfield_generated (K:A ring) {})` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group(subfield_generated K {}),
      galois_group(subfield_generated K {},K) (I:A->A)) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; GROUP_HOMOMORPHISM_UNIT_GROUP;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_ADELE_MAP;
      IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ~(a = 0) /\ coprime(a,m) ==> (f:A->A->A)(ring_of_num K a) z =
                                     ring_pow K z a`
  (LABEL_TAC "num") THENL
   [MATCH_MP_TAC CYCLOTOMIC_FIELD_GALOIS_HOMOMORPHISM_NUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(SPEC_ALL CYCLOTOMIC_FIELD_IDELE_FROBENIUS_PRIME) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ~(x = ring_0 K) /\ x IN ring_carrier(subfield_generated K {})
        ==> x IN group_carrier(unit_group(subfield_generated (K:A ring) {}))`
  (LABEL_TAC "unit") THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
      SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ~(x = ring_0 K) /\ x IN ring_carrier(subfield_generated K {})
        ==> (f:A->A->A) x IN
            group_carrier(galois_group(subfield_generated K {},K) I)`
  (LABEL_TAC "gal") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A->A) y = I` MP_TAC THENL
   [ALL_TAC; EXPAND_TAC "f" THEN REWRITE_TAC[o_THM]] THEN
  ASM_CASES_TAC `y = ring_1(K:A ring)` THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_OF_ID; UNIT_GROUP; GALOIS_GROUP;
     SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* y = a / b with a == b (mod m) *)
  MP_TAC(SPEC_ALL PRIME_SUBFIELD_POSITIVE_COPRIME_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL PRIME_SUBFIELD_NEAR_ONE_CONGRUENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `coprime(a:num,m)` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:num == b) (mod m)` THEN UNDISCH_TAC `coprime(b:num,m)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> ~(ring_of_num K n = ring_0 K) /\
            ring_of_num K n IN ring_carrier(subfield_generated (K:A ring) {})`
  (LABEL_TAC "nz") THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`];
      ASM_SMT_TAC[RING_OF_NUM; RING_OF_NUM_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A->A)(ring_of_num K a) = f(ring_of_num K b)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CYCLOTOMIC_FIELD_GALOIS_GROUP_EQ; RING_POW_EQ_GEN];
    ALL_TAC] THEN
  (* f(a) = f(b y) = f(b) o f(y) *)
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL; UNIT_GROUP; SUBFIELD_GENERATED;
    GROUP_MUL_LCANCEL; GROUP_ID; GROUP_MUL_RID; GALOIS_GROUP]);;

(* R4 in the adjuster form (FLT/idele_adjusters.ml): a principal idele of    *)
(* the prime field that is an adjuster for (m) over 1 is killed              *)
(* (CYCLOTOMIC_FIELD_IDELE_FROBENIUS_ADJUSTER). The adjuster's conditions    *)
(* are R4's: the components of adele_map are injective                       *)
(* (NUMBER_FIELD_ADELE_MAP_COMPONENT), the valuations of principal finite    *)
(* ideles are Dedekind valuations (FINITE_ADELE_VALUATION_MAP), and every    *)
(* embedding of the prime field is real.                                     *)

let CYCLOTOMIC_FIELD_IDELE_FROBENIUS_ADJUSTER = prove
 (`!K:A ring z m y.
        number_field K /\ z IN ring_carrier K /\ ring_order K z = m /\
        subfield_generated K {z} = K /\
        y IN ring_carrier(subfield_generated K {}) /\
        idele_adjuster (subfield_generated K {})
         (ideal_generated (ring_of_integers(subfield_generated K {}))
           {ring_of_num (subfield_generated K {}) m})
         (adele_map (subfield_generated K {}) y)
         (ring_1(subfield_generated K {}))
        ==> idele_frobenius_outside (subfield_generated K {},K) I
              {P | prime_ideal
                     (ring_of_integers(subfield_generated K {})) P /\
                   ring_of_num (subfield_generated K {}) m IN P}
              (adele_map (subfield_generated K {}) y) = I`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `Q0 = subfield_generated (K:A ring) {}` THEN
  ABBREV_TAC `O0 = ring_of_integers(Q0:A ring)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(K:A ring) /\ ring_char K = 0 /\ number_field(Q0:A ring) /\
    field Q0 /\ ring_0 Q0 = ring_0 K /\ ring_1 Q0 = ring_1 K /\
    ring_sub Q0 = ring_sub K /\ ring_of_num Q0 = ring_of_num K /\
    ring_0 O0 = ring_0 K /\ ring_of_num O0 = ring_of_num K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; number_field;
     NUMBER_FIELD_PRIME_SUBFIELD; RING_OF_INTEGERS; SUBFIELD_GENERATED;
     RING_SUB_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [(* no primes outside S_0 *)
    ASM_SMT_TAC[idele_frobenius_outside; GALOIS_GROUP; GROUP_SUM_EQ_ID;
      RING_OF_NUM_0; IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `Q0:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* unpack the adjuster *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "idele_adjuster"
    with Failure _ -> false)) THEN
  REWRITE_TAC[idele_adjuster] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Q0:A ring`; `adele_map Q0 (y:A)`]
    IDELE_ADJUSTER_DIV_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  (* every embedding of Q0 is real, so y is positive at all of them *)
  SUBGOAL_THEN
   `!g. g IN complex_embeddings Q0 ==> &0 < Re(g(y:A))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    ASM_REWRITE_TAC[adele_map; infinite_adele_map; RESTRICTION] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `{x:A}`; `I:A->A`]
      PRIME_SUBFIELD_COMMON_DENOMINATOR) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2;
                    I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `c:int`))) THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings Q0` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[COMPLEX_RING_OF_INT] o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[COMPLEX_RING_CLAUSES] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    SUBGOAL_THEN `ring_mul Q0 = ring_mul (K:A ring) /\
                  ring_of_int Q0 = ring_of_int K /\
                  ring_of_int K d IN ring_carrier Q0`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_GENERATED; RING_OF_INT_SUBFIELD_GENERATED;
       RING_OF_INT_IN_SUBFIELD_GENERATED];
      ASM_REWRITE_TAC[]] THEN
    REPEAT DISCH_TAC THEN
    UNDISCH_TAC `ring_mul K (ring_of_int K d) x = ring_of_int K c:A` THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:A->complex`) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:A->complex) x = Cx(real_of_int c) / Cx(real_of_int d)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(COMPLEX_FIELD
       `~(a = Cx(&0)) /\ a * w = b ==> w = b / a`) THEN
      ASM_SMT_TAC[CX_INJ];
      REWRITE_TAC[GSYM CX_DIV; REAL_CX]];
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["O0"; "Q0"] THEN
  MATCH_MP_TAC(REWRITE_RULE[RING_OF_NUM_SUBFIELD_GENERATED;
                            RING_SUB_SUBFIELD_GENERATED;
                            CONJUNCT2 SUBFIELD_GENERATED]
    CYCLOTOMIC_FIELD_IDELE_FROBENIUS_PRINCIPAL) THEN
  EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* y is nonzero *)
    DISCH_TAC THEN
    MP_TAC(ISPEC `Q0:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:A->complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings Q0` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES; RE_CX];
    (* the depth *)
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `y = ring_1(K:A ring)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(P = {ring_0(K:A ring)})` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_of_num K m IN {ring_0(K:A ring)}` THEN
      ASM_REWRITE_TAC[IN_SING; RING_OF_NUM_EQ_0;
        NUMBER_RULE `((0:num) divides n) <=> n = 0`];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL; SING_SUBSET; PRIME_IMP_RING_IDEAL];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`Q0:A ring`; `P:A->bool`]
      NUMBER_FIELD_ADELE_MAP_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`O0:A ring`; `Q0:A ring`; `I:A->A`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `~(SND(adele_map Q0 (y:A)) P =
        ring_1(fraction_ring(adic_completion_ring O0 P)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
       FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism; RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ideal_generated O0 {ring_of_num K m:A} = {ring_0 K})`
    (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(ISPECL [`O0:A ring`; `ring_of_num K m:A`]
        IDEAL_GENERATED_EQ_0) THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      MP_TAC(ISPECL [`O0:A ring`; `m:num`] RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP; RING_HOMOMORPHISM_1;
      RING_HOMOMORPHISM_SUB; adele_map; FINITE_ADELE_VALUATION_MAP;
      RING_SUB; RING_SUB_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary moduli of Artin's lemma (Lang, ANT X.2 Lemmas 1 and 2).     *)
(* ------------------------------------------------------------------------- *)

(* Van der Waerden's lemma (Lang X.2 Lemma 1): for a >= 2, q prime and r >=  *)
(* 2 there is a prime p modulo which a has order exactly q^r                 *)
(* (ORDER_EQ_PRIME_POWER_EXISTS). With y = a^(q^(r-1)) = z + 1 and t = 1 + y *)
(* + ... + y^(q-1), z t + 1 = y^q = a^(q^r). A prime factor p of t with y == *)
(* 1 (mod p) has t == q, so p = q; and q^2 does not divide t, while t > q.   *)
(* So t has a prime factor other than q, and a^(q^r) == 1 modulo it while    *)
(* a^(q^(r-1)) is not.                                                       *)

let ORDER_EQ_PRIME_POWER_EXISTS = prove
 (`!a q r. 2 <= a /\ prime q /\ 2 <= r
           ==> ?p. prime p /\ order p a = q EXP r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  ABBREV_TAC `y = a EXP (q EXP (r - 1))` THEN
  ABBREV_TAC `t = nsum(0..q-1) (\i. y EXP i)` THEN
  SUBGOAL_THEN `2 <= y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN TRANS_TAC LE_TRANS `a EXP 1` THEN
    ASM_SMT_TAC[LE_EXP; EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z. y = z + 1` (X_CHOOSE_TAC `z:num`) THENL
   [EXISTS_TAC `y - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y EXP q = a EXP (q EXP r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EXP; EXP];
    ALL_TAC] THEN
  (* the geometric sum *)
  SUBGOAL_THEN `z * t + 1 = y EXP q` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!n. z * nsum(0..n) (\i. (z + 1) EXP i) + 1 = (z + 1) EXP (n + 1)`
     (MP_TAC o SPEC `q - 1`)
    THENL
     [INDUCT_TAC THEN
      ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0; EXP; EXP_1; ADD_CLAUSES] THENL
       [ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[EXP_ADD];
      ASM_SIMP_TAC[ARITH_RULE `2 <= q ==> q - 1 + 1 = q`] THEN
      UNDISCH_THEN `y = z + 1` (SUBST_ALL_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* t > q *)
  SUBGOAL_THEN `(q:num) < t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    MP_TAC(ISPECL [`\i:num. 1`; `\i. (y:num) EXP i`; `0..q-1`] NSUM_LT) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; NSUM_CONST_NUMSEG;
      ARITH_RULE `2 <= q ==> ((q - 1) + 1) - 0 = q`; MULT_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0] THEN
      ASM_ARITH_TAC;
      EXISTS_TAC `1` THEN REWRITE_TAC[EXP_1] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* q^2 does not divide t *)
  SUBGOAL_THEN `~((q EXP 2) divides t)` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THENL
     [(* q = 2: t = 1 + w^2 *)
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `t = 1 + y` SUBST1_TAC THENL
       [ASM_SMT_TAC[NSUM_CLAUSES_LEFT; NSUM_SING_NUMSEG];
        ALL_TAC] THEN
      SUBGOAL_THEN `?w. y = w EXP 2` (X_CHOOSE_THEN `w:num` SUBST1_TAC) THENL
       [EXISTS_TAC `a EXP (2 EXP (r - 2))` THEN ASM_SMT_TAC[EXP_EXP; EXP];
        ALL_TAC] THEN
      REWRITE_TAC[divides; NOT_EXISTS_THM] THEN X_GEN_TAC `c:num` THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `v:num` SUBST1_TAC)
        (MESON[EVEN_OR_ODD; EVEN_EXISTS; ODD_EXISTS]
          `(?v. w = 2 * v) \/ (?v. w = SUC(2 * v))`) THENL
       [DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
        REWRITE_TAC[EVEN_ADD; EVEN_MULT; EXP_2; ARITH];
        REWRITE_TAC[EXP_2; ARITH_RULE
         `1 + SUC(2 * v) * SUC(2 * v) = 2 * (1 + 2 * (v * v + v))`] THEN
        REWRITE_TAC[ARITH_RULE `(2 * 2) * c = 2 * (2 * c)`;
                    EQ_MULT_LCANCEL; ARITH] THEN
        DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
        REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(q:num) divides t` THENL
     [ALL_TAC;
      UNDISCH_TAC `~((q:num) divides t)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      CONV_TAC NUMBER_RULE] THEN
    (* q odd and q divides t: y == 1 (mod q), so y = q s + 1 *)
    SUBGOAL_THEN `(q:num) divides z` MP_TAC THENL
     [SUBGOAL_THEN `(y EXP q == 1) (mod q)` ASSUME_TAC THENL
       [UNDISCH_TAC `(q:num) divides t` THEN
        UNDISCH_TAC `z * t + 1 = y EXP q` THEN
        SPEC_TAC(`y EXP q`,`x:num`) THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `y EXP q = y * y EXP (q - 1)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `coprime(y:num,q)` ASSUME_TAC THENL
       [UNDISCH_TAC `(y EXP q == 1) (mod q)` THEN
        REWRITE_TAC[ASSUME `y EXP q = y * y EXP (q - 1)`] THEN
        SPEC_TAC(`y EXP (q - 1)`,`w:num`) THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      MP_TAC(SPECL [`y:num`; `q:num`] FERMAT_LITTLE) THEN
      ASM_SIMP_TAC[PHI_PRIME] THEN
      UNDISCH_TAC `(y EXP q == 1) (mod q)` THEN
      UNDISCH_TAC `y EXP q = y * y EXP (q - 1)` THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `y = z + 1` THEN DISCH_THEN SUBST1_TAC THEN
      SPEC_TAC(`(z + 1) EXP (q - 1)`,`w:num`) THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `!i. ((q * s + 1) EXP i == i * q * s + 1) (mod (q EXP 2))`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN
      REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; CONG_REFL] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `(t == q) (mod (q EXP 2))` MP_TAC THENL
     [EXPAND_TAC "t" THEN UNDISCH_THEN `y = q * s + 1` SUBST1_TAC THEN
      MATCH_MP_TAC CONG_TRANS THEN
      EXISTS_TAC `nsum(0..q-1) (\i. i * q * s + 1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONG_NSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
        ALL_TAC] THEN
      ASM_SIMP_TAC[NSUM_ADD_NUMSEG; NSUM_CONST_NUMSEG; NSUM_RMUL;
        ARITH_RULE `2 <= q ==> ((q - 1) + 1) - 0 = q`; MULT_CLAUSES] THEN
      SUBGOAL_THEN `(q:num) divides nsum(0..q-1) (\i. i)` MP_TAC THENL
       [ASM_SIMP_TAC[NSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES;
          NSUM_NUMSEG_GAUSS_ODD];
        CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q EXP 2) divides q` MP_TAC THENL
     [UNDISCH_TAC `(t == q) (mod (q EXP 2))` THEN
      UNDISCH_TAC `(q EXP 2) divides t` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_SMT_TAC[DIVIDES_LE; EXP_2];
    ALL_TAC] THEN
  (* a prime factor of t other than q *)
  SUBGOAL_THEN `?p. prime p /\ p divides t /\ ~(p = q)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(q:num) divides t` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `u:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      MP_TAC(SPEC `u:num` PRIME_FACTOR) THEN ANTS_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[DIVIDES_LMUL] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((q EXP 2) divides (q * u))` THEN
      UNDISCH_TAC `(q:num) divides u` THEN
      REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE;
      ASM_SMT_TAC[PRIME_FACTOR]];
    ALL_TAC] THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  (* a^(q^r) == 1 and a^(q^(r-1)) is not *)
  SUBGOAL_THEN `(a EXP (q EXP r) == 1) (mod p)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:num) divides t` THEN
    UNDISCH_TAC `z * t + 1 = y EXP q` THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`a EXP (q EXP r)`,`x:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a EXP (q EXP (r - 1)) == 1) (mod p))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `((t:num) == q) (mod p)` MP_TAC THENL
     [EXPAND_TAC "t" THEN
      MATCH_MP_TAC CONG_TRANS THEN
      EXISTS_TAC `nsum(0..q-1) (\i. 1)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[CONG_NSUM; FINITE_NUMSEG; CONG_EXP_1];
        ASM_SIMP_TAC[NSUM_CONST_NUMSEG; ARITH_RULE `2 <= q ==> ((q - 1) + 1) - 0
          = q`; MULT_CLAUSES; CONG_REFL]];
      ALL_TAC] THEN
    UNDISCH_TAC `(p:num) divides t` THEN
    MATCH_MP_TAC(TAUT `(p /\ q ==> r) ==> p ==> q ==> r`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
     `(p:num) divides t /\ (t == q) (mod p) ==> p divides q`)) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  (* the order *)
  MP_TAC(SPECL [`p:num`; `a:num`; `q EXP r`] ORDER_DIVIDES) THEN
  ASM_SMT_TAC[DIVIDES_PRIMEPOW; ORDER_DIVIDES]);;

(* The primes can be taken as large as wanted, with any exponent at least k  *)
(* (ORDER_EQ_PRIME_POWER_EXISTS_LARGE), since q^r = order p a divides p - 1. *)

let ORDER_EQ_PRIME_POWER_EXISTS_LARGE = prove
 (`!a q k B. 2 <= a /\ prime q
             ==> ?p r. prime p /\ B < p /\ k <= r /\ order p a = q EXP r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `q:num`; `k + B + 2`] ORDER_EQ_PRIME_POWER_EXISTS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 <= k + B + 2`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  EXISTS_TAC `k + B + 2` THEN ASM_REWRITE_TAC[ARITH_RULE `k <= k + B + 2`] THEN
  SUBGOAL_THEN `coprime(p:num,a)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ORDER_EQ_0; EXP_EQ_0; PRIME_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `p:num`] ORDER_DIVIDES_PHI) THEN
  ASM_SIMP_TAC[PHI_PRIME] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  MP_TAC(SPEC `k + B + 2` LT_POW2_REFL) THEN
  MP_TAC(SPECL [`2`; `q:num`; `k + B + 2`] EXP_MONO_LE_IMP) THEN
  ASM_SMT_TAC[PRIME_GE_2]);;

(* Lang X.2 Lemma 2: for a >= 2 and n >= 1 there are m, with prime factors   *)
(* above any bound, and b such that a and b are prime to m, n divides their  *)
(* orders modulo m, and a^v b^w == 1 (mod m) forces a^v == 1                 *)
(* (ORDER_INDEPENDENT_MODULUS_EXISTS). For n = q^k take primes p, p' with    *)
(* orders q^s, q^s' (k <= s < s') and b == a (mod p), b == 1 (mod p'); in    *)
(* general combine coprime factors of n by CRT (INDUCT_COPRIME_STRONG).      *)

let ORDER_INDEPENDENT_MODULUS_EXISTS = prove
 (`!a n B. 2 <= a /\ ~(n = 0)
           ==> ?m b. ~(m = 0) /\ (!p. prime p /\ p divides m ==> B < p) /\
                     coprime(m,a) /\ coprime(m,b) /\
                     n divides order m a /\ n divides order m b /\
                     (!v w. (a EXP v * b EXP w == 1) (mod m)
                            ==> (a EXP v == 1) (mod m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d m x. d divides m ==> order d x divides order m x`
  (LABEL_TAC "ord") THENL
   [ASM_SMT_TAC[ORDER_DIVIDES; CONG_DIVIDES_MODULUS; ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 < n
        ==> !B. ?m b. ~(m = 0) /\ (!p. prime p /\ p divides m ==> B < p) /\
                      coprime(m,a) /\ coprime(m,b) /\
                      n divides order m a /\ n divides order m b /\
                      (!v w. (a EXP v * b EXP w == 1) (mod m)
                             ==> (a EXP v == 1) (mod m))`
  (LABEL_TAC "main") THENL
   [MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
     [(* coprime factors *)
      MAP_EVERY X_GEN_TAC [`n1:num`; `n2:num`] THEN
      DISCH_THEN(fun th ->
        let c = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC (butlast(butlast c)) THEN
        LABEL_TAC "P1" (el 3 c) THEN LABEL_TAC "P2" (el 4 c)) THEN
      X_GEN_TAC `B:num` THEN
      REMOVE_THEN "P1" (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `b1:num`
        STRIP_ASSUME_TAC) o SPEC `B:num`) THEN
      REMOVE_THEN "P2" (X_CHOOSE_THEN `m2:num` (X_CHOOSE_THEN `b2:num`
        STRIP_ASSUME_TAC) o SPEC `B + m1:num`) THEN
      SUBGOAL_THEN `coprime(m1:num,m2)` ASSUME_TAC THENL
       [ASM_SMT_TAC[COPRIME_PRIME_EQ; DIVIDES_LE_IMP];
        ALL_TAC] THEN
      MP_TAC(SPECL [`m1:num`; `m2:num`; `b1:num`; `b2:num`]
        CHINESE_REMAINDER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `c1:num`
        (X_CHOOSE_THEN `c2:num` (STRIP_ASSUME_TAC o MATCH_MP (NUMBER_RULE
          `(b:num) = b1 + c1 * m1 /\ b = b2 + c2 * m2
           ==> (b == b1) (mod m1) /\ (b == b2) (mod m2)`))))) THEN
      SUBGOAL_THEN
       `!x. order m1 x divides order (m1 * m2) x /\
            order m2 x divides order (m1 * m2) x`
      ASSUME_TAC THENL
       [GEN_TAC THEN CONJ_TAC THEN USE_THEN "ord" MATCH_MP_TAC THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`m1 * m2:num`; `b:num`] THEN
      ASM_SIMP_TAC[MULT_EQ_0; COPRIME_LMUL] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_DIVPROD];
        UNDISCH_TAC `((b:num) == b1) (mod m1)` THEN
        UNDISCH_TAC `coprime(m1:num,b1)` THEN CONV_TAC NUMBER_RULE;
        UNDISCH_TAC `((b:num) == b2) (mod m2)` THEN
        UNDISCH_TAC `coprime(m2:num,b2)` THEN CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC(NUMBER_RULE
         `coprime(n1:num,n2) /\ n1 divides x /\ n2 divides x
          ==> n1 * n2 divides x`) THEN
        ASM_SMT_TAC[DIVIDES_TRANS];
        MATCH_MP_TAC(NUMBER_RULE
         `coprime(n1:num,n2) /\ n1 divides x /\ n2 divides x
          ==> n1 * n2 divides x`) THEN
        ASM_SMT_TAC[DIVIDES_TRANS; ORDER_CONG];
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC CONG_CHINESE THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `w:num` THENL
         [UNDISCH_TAC `((b:num) == b1) (mod m1)` THEN
          DISCH_THEN(MP_TAC o SPEC `w:num` o MATCH_MP CONG_EXP) THEN
          UNDISCH_TAC `(a EXP v * b EXP w == 1) (mod (m1 * m2))` THEN
          SPEC_TAC(`b EXP w`,`y:num`) THEN SPEC_TAC(`a EXP v`,`x:num`) THEN
          CONV_TAC NUMBER_RULE;
          UNDISCH_TAC `((b:num) == b2) (mod m2)` THEN
          DISCH_THEN(MP_TAC o SPEC `w:num` o MATCH_MP CONG_EXP) THEN
          UNDISCH_TAC `(a EXP v * b EXP w == 1) (mod (m1 * m2))` THEN
          SPEC_TAC(`b EXP w`,`y:num`) THEN SPEC_TAC(`a EXP v`,`x:num`) THEN
          CONV_TAC NUMBER_RULE]];
      (* prime powers *)
      MAP_EVERY X_GEN_TAC [`q:num`; `k:num`] THEN STRIP_TAC THEN
      X_GEN_TAC `B:num` THEN
      MP_TAC(SPEC_ALL ORDER_EQ_PRIME_POWER_EXISTS_LARGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p1:num` (X_CHOOSE_THEN `s:num`
        STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPECL [`a:num`; `q:num`; `s + 1`; `B + p1:num`]
        ORDER_EQ_PRIME_POWER_EXISTS_LARGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p2:num` (X_CHOOSE_THEN `s':num`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `~(p1 = 0) /\ ~(p2 = 0) /\ 2 <= q /\ coprime(p1:num,p2)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[PRIME_GE_2; PRIME_IMP_NZ; COPRIME_PRIME_PRIME] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`p1:num`; `p2:num`; `a:num`; `1`] CHINESE_REMAINDER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `c1:num`
        (X_CHOOSE_THEN `c2:num` (STRIP_ASSUME_TAC o MATCH_MP (NUMBER_RULE
          `b = a + c1 * p1 /\ b = 1 + c2 * p2
           ==> (b == a) (mod p1) /\ (b == 1) (mod p2)`))))) THEN
      SUBGOAL_THEN
       `!x. order p1 x divides order (p1 * p2) x /\
            order p2 x divides order (p1 * p2) x`
      ASSUME_TAC THENL
       [GEN_TAC THEN CONJ_TAC THEN USE_THEN "ord" MATCH_MP_TAC THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `order p1 b = q EXP s` ASSUME_TAC THENL
       [ASM_MESON_TAC[ORDER_CONG]; ALL_TAC] THEN
      SUBGOAL_THEN
       `coprime(p1:num,a) /\ coprime(p2:num,a) /\ coprime(p1:num,b) /\
        coprime(p2:num,b)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[ORDER_EQ_0; EXP_EQ_0];
          ASM_SMT_TAC[ORDER_EQ_0; EXP_EQ_0];
          ASM_SMT_TAC[ORDER_EQ_0; EXP_EQ_0];
          UNDISCH_TAC `(b == 1) (mod p2)` THEN CONV_TAC NUMBER_RULE];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`p1 * p2:num`; `b:num`] THEN
      ASM_REWRITE_TAC[MULT_EQ_0; COPRIME_LMUL] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME];
        TRANS_TAC DIVIDES_TRANS `q EXP s'` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[DIVIDES_EXP_LE] THEN ASM_ARITH_TAC; ASM_MESON_TAC[]];
        TRANS_TAC DIVIDES_TRANS `q EXP s` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[DIVIDES_EXP_LE]; ASM_MESON_TAC[]];
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        SUBGOAL_THEN `(a EXP v == 1) (mod p2)` ASSUME_TAC THENL
         [UNDISCH_TAC `(b == 1) (mod p2)` THEN
          DISCH_THEN(MP_TAC o SPEC `w:num` o MATCH_MP CONG_EXP) THEN
          REWRITE_TAC[EXP_ONE] THEN
          UNDISCH_TAC `(a EXP v * b EXP w == 1) (mod (p1 * p2))` THEN
          SPEC_TAC(`b EXP w`,`y:num`) THEN SPEC_TAC(`a EXP v`,`x:num`) THEN
          CONV_TAC NUMBER_RULE;
          ALL_TAC] THEN
        MATCH_MP_TAC CONG_CHINESE THEN ASM_REWRITE_TAC[ORDER_DIVIDES] THEN
        TRANS_TAC DIVIDES_TRANS `q EXP s'` THEN
        ASM_SMT_TAC[DIVIDES_EXP_LE; ORDER_DIVIDES]]];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 1` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`1`; `1`] THEN
    REWRITE_TAC[DIVIDES_1; CONG_MOD_1; ARITH; DIVIDES_ONE; COPRIME_1] THEN
    MESON_TAC[PRIME_1];
    REMOVE_THEN "main" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(ACCEPT_TAC o SPEC `B:num`)]]);;

(* For a finite family of a_P >= 2 the moduli can be chosen pairwise coprime *)
(* (ORDER_INDEPENDENT_MODULUS_FAMILY): each new m_P has its prime factors    *)
(* above the sum of the earlier ones.                                        *)

let ORDER_INDEPENDENT_MODULUS_FAMILY = prove
 (`!ps (a:X->num) n B.
        FINITE ps /\ (!P. P IN ps ==> 2 <= a P) /\ ~(n = 0)
        ==> ?m b. (!P. P IN ps
                       ==> ~(m P = 0) /\
                           (!p. prime p /\ p divides m P ==> B < p) /\
                           coprime(m P,a P) /\ coprime(m P,b P) /\
                           n divides order (m P) (a P) /\
                           n divides order (m P) (b P) /\
                           (!v w. (a P EXP v * b P EXP w == 1) (mod m P)
                                  ==> (a P EXP v == 1) (mod m P))) /\
                  (!P P'. P IN ps /\ P' IN ps /\ ~(P = P')
                          ==> coprime(m P,m P'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`B:num`,`B:num`) THEN SPEC_TAC(`n:num`,`n:num`) THEN
  SPEC_TAC(`a:X->num`,`a:X->num`) THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`ps:X->bool`,`ps:X->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P0:X`; `ps0:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT DISCH_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`a:X->num`; `n:num`; `B:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:X->num` (X_CHOOSE_THEN `b:X->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "mb") (LABEL_TAC "cop")))) THEN
  MP_TAC(SPECL [`(a:X->num) P0`; `n:num`; `B + nsum ps0 (m:X->num)`]
    ORDER_INDEPENDENT_MODULUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` (X_CHOOSE_THEN `b0:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!P. P IN ps0 ==> coprime(m0,(m:X->num) P)` ASSUME_TAC THENL
   [X_GEN_TAC `P:X` THEN DISCH_TAC THEN
    REWRITE_TAC[COPRIME_PRIME_EQ] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `B + nsum ps0 (m:X->num) < p /\ p <= m P /\
                  m P <= nsum ps0 m`
    MP_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_SMT_TAC[DIVIDES_LE_IMP];
      MP_TAC(ISPECL [`m:X->num`; `nsum ps0 (m:X->num)`; `ps0:X->bool`]
        NSUM_POS_BOUND) THEN
      ASM_SIMP_TAC[LE_REFL]];
    ALL_TAC] THEN
  EXISTS_TAC `\P:X. if P = P0 then m0 else (m:X->num) P` THEN
  EXISTS_TAC `\P:X. if P = P0 then b0 else (b:X->num) P` THEN
  ASM_SMT_TAC[COPRIME_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity over number fields.                                        *)
(* ------------------------------------------------------------------------- *)

(* Adjoining a root of unity z of order m to a number field F inside a field *)
(* of characteristic 0 has degree phi(m) when the primes dividing m are      *)
(* unramified in F (CYCLOTOMIC_EXTENSION_DEGREE_UNRAMIFIED). With C = Q(z),  *)
(* Galois of degree phi(m) over Q (CYCLOTOMIC_FIELD_DEGREE), and D = C INTER *)
(* F, [F(z):F] = [C:D] (GALOIS_COMPOSITUM_DEGREE). D = Q by Minkowski:       *)
(* otherwise a prime q is ramified in D                                      *)
(* (NUMBER_FIELD_RAMIFIED_PRIME_EXISTS), so in F if q divides m and in C if  *)
(* not (NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q), while C is unramified      *)
(* outside m (CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION).                         *)

(* An inclusion of generated subfields of a field is a homomorphism and a    *)
(* field extension.                                                          *)

let SUBFIELD_GENERATED_INCLUSION = prove
 (`!r:A ring t u.
        field r /\
        ring_carrier(subfield_generated r t) SUBSET
        ring_carrier(subfield_generated r u)
        ==> ring_homomorphism
              (subfield_generated r t,subfield_generated r u) I /\
            field_extension
              (subfield_generated r t,subfield_generated r u) I`,
  ASM_SIMP_TAC[ring_homomorphism; SUBFIELD_GENERATED; I_THM; IMAGE_I;
    field_extension; ring_monomorphism; FIELD_SUBFIELD_GENERATED]);;

let CYCLOTOMIC_EXTENSION_DEGREE_UNRAMIFIED = prove
 (`!(k:A ring) s z m.
        field k /\ ring_char k = 0 /\
        s subfield_of k /\ number_field(subfield_generated k s) /\
        z IN ring_carrier k /\ ring_order k z = m /\ ~(m = 0) /\
        (!p P. prime p /\ p divides m /\
               prime_ideal (ring_of_integers(subfield_generated k s)) P /\
               ring_of_num k p IN P
               ==> ramification_index
                     (integer_ring,ring_of_integers(subfield_generated k s))
                     (ring_of_int (subfield_generated k s)) P = 1)
        ==> extension_degree(subfield_generated k s,
                             subfield_generated k (z INSERT s)) I = phi m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow k z m = ring_1 (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  (* C = Q(z) is a number field, Galois of degree phi(m) over Q *)
  SUBGOAL_THEN `number_field(subfield_generated k {z:A})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_SUBFIELD_GENERATED_ALGEBRAIC THEN
    ASM_REWRITE_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                   `z:A`; `m:num`] ALGEBRAIC_OVER_POW_EQ) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                   `ring_1 k:A`] ALGEBRAIC_OVER_IMAGE) THEN
    ASM_SMT_TAC[I_THM; FIELD_EXTENSION_SUBFIELD_GENERATED; RING_1;
      SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:A) IN ring_carrier(subfield_generated k {z}) /\
    ring_order (subfield_generated k {z}) z = m /\
    subfield_generated (subfield_generated k {z}) {z} =
    subfield_generated k {z:A} /\
    subfield_generated (subfield_generated k {z}) {} =
    subfield_generated k {}`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_GENERATED_INC_GEN; RING_ORDER_SUBFIELD_GENERATED;
     PRIME_SUBFIELD_SUBFIELD_GENERATED;
     SUBFIELD_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k {z:A}`; `z:A`; `m:num`]
    CYCLOTOMIC_FIELD_DEGREE) THEN
  MP_TAC(ISPECL [`subfield_generated k {z:A}`; `z:A`; `m:num`]
    CYCLOTOMIC_FIELD_GALOIS_EXTENSION) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k {}) SUBSET
    ring_carrier(subfield_generated k {z:A}) /\
    ring_carrier(subfield_generated k {}) SUBSET (s:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_GENERATED_MINIMAL; SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* [F(z):F] = [C : C INTER F] *)
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `ring_carrier(subfield_generated k {z:A})`; `s:A->bool`]
    GALOIS_COMPOSITUM_DEGREE) THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; IMAGE_I;
               SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
               SUBFIELD_GENERATED_UNION_LEFT] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `number_field(subfield_generated k {z:A})` THEN
    ASM_SIMP_TAC[number_field];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[SET_RULE `{z:A} UNION s = z INSERT s`] THEN
  DISCH_THEN SUBST1_TAC THEN
  (* D = C INTER F *)
  SUBGOAL_THEN
   `(ring_carrier(subfield_generated k {z:A}) INTER s) subfield_of k /\
    ring_carrier(subfield_generated k {}) SUBSET
    ring_carrier(subfield_generated k {z:A}) INTER s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_INTER; SUBFIELD_SUBFIELD_GENERATED; SUBSET_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated k
     (ring_carrier(subfield_generated k {z:A}) INTER s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_SUBFIELD_GENERATED;
     SUBFIELD_GENERATED_SUBFIELD_GENERATED; SUBFIELD_SUBFIELD_GENERATED;
     SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* the carriers of D, C, F and Q *)
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k
     (ring_carrier(subfield_generated k {z:A}) INTER s)) SUBSET
    ring_carrier(subfield_generated k {z:A}) /\
    ring_carrier(subfield_generated k
     (ring_carrier(subfield_generated k {z:A}) INTER s)) SUBSET
    ring_carrier(subfield_generated k s) /\
    ring_carrier(subfield_generated k {}) SUBSET
    ring_carrier(subfield_generated k
     (ring_carrier(subfield_generated k {z:A}) INTER s))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 INTER_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY (fun (t,u) ->
    MP_TAC(ISPECL [`k:A ring`; t; u] SUBFIELD_GENERATED_INCLUSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
   [`ring_carrier(subfield_generated k {z:A}) INTER s`,`{z:A}`;
    `ring_carrier(subfield_generated k {z:A}) INTER s`,`s:A->bool`;
    `{}:A->bool`,`ring_carrier(subfield_generated k {z:A}) INTER s`] THEN
  MAP_EVERY (fun th -> ASSUME_TAC(ISPECL
   [`k:A ring`; `ring_carrier(subfield_generated k {z:A}) INTER s`] th))
   [PRIME_SUBFIELD_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
    CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  ABBREV_TAC
   `D = subfield_generated k
         (ring_carrier(subfield_generated k {z:A}) INTER s)` THEN
  (* D = Q: no prime is ramified in D *)
  SUBGOAL_THEN
   `extension_degree(subfield_generated (k:A ring) {},D:A ring) I = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `D:A ring` NUMBER_FIELD_RAMIFIED_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `PD:A->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(PD = {ring_0(D:A ring)})` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_of_num (k:A ring) q IN {ring_0(D:A ring)}` THEN
      ASM_REWRITE_TAC[IN_SING; RING_OF_NUM_EQ_0;
        NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
      ASM_SMT_TAC[PRIME_0];
      ALL_TAC] THEN
    (* a prime above PD that is unramified over q: in F or in C *)
    SUBGOAL_THEN
     `?L PL. number_field L /\
             ring_homomorphism(D:A ring,L) I /\
             prime_ideal (ring_of_integers L) PL /\
             IMAGE I PD SUBSET PL /\
             ramification_index (integer_ring,ring_of_integers L)
               (ring_of_int L) PL = 1`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `(q:num) divides m` THENL
       [EXISTS_TAC `subfield_generated k (s:A->bool)` THEN
        MP_TAC(ISPECL
         [`D:A ring`;
          `subfield_generated k (s:A->bool)`; `I:A->A`; `PD:A->bool`]
          NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
        ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; IMAGE_I];
        EXISTS_TAC `subfield_generated k {z:A}` THEN
        MP_TAC(ISPECL
         [`D:A ring`; `subfield_generated k {z:A}`; `I:A->A`; `PD:A->bool`]
          NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `PC:A->bool` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`subfield_generated k {z:A}`; `z:A`; `m:num`; `q:num`;
                       `0`; `m:num`] CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION) THEN
        ASM_SMT_TAC[PHI_1; RING_OF_NUM_SUBFIELD_GENERATED;
          IMAGE_I]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`D:A ring`; `L:A ring`; `I:A->A`; `PD:A->bool`; `PL:A->bool`]
      NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
    ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; MULT_EQ_1];
    ALL_TAC] THEN
  (* so [C:D] = [C:Q] = phi m *)
  MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `subfield_generated (k:A ring) {}`;
                 `D:A ring`; `subfield_generated k {z:A}`]
                   EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_SMT_TAC[I_O_ID]);;

(* For l/k Galois, j : l -> om and z of order n > 1 whose prime factors are  *)
(* unramified in K0 = j(l), W = K0(z) is finite Galois over k of degree      *)
(* [l:k] phi(n), and every pair (g,u), u prime to n, comes from an f IN      *)
(* Gal(W/k) with f(j y) = j(g y) and f z = z^u                               *)
(* (CYCLOTOMIC_COMPOSITUM_GALOIS_ELEMENT). Over Q0 = j(h(k)), [K0(z):K0] =   *)
(* phi n and [Q0(z):Q0] <= phi n (CYCLOTOMIC_GALOIS_GROUP_MODMUL), so K0     *)
(* INTER Q0(z) = Q0 (GALOIS_COMPOSITUM_DEGREE, EXTENSION_DEGREE_EQ_1) and    *)
(* GALOIS_COMPOSITUM_PROD_GROUP applies; g is moved to K0 as in              *)
(* ISOMORPHIC_GALOIS_GROUPS.                                                 *)

(* The standard facts about a simple extension s(z) inside a field r.         *)

let SUBFIELD_GENERATED_INSERT_SUBFIELD = prove
 (`!r:A ring s z.
        field r /\ s subfield_of r /\ z IN ring_carrier r
        ==> field(subfield_generated r (z INSERT s)) /\
            ring_carrier(subfield_generated r (z INSERT s)) subfield_of r /\
            z IN ring_carrier(subfield_generated r (z INSERT s)) /\
            s SUBSET ring_carrier(subfield_generated r (z INSERT s)) /\
            ring_order (subfield_generated r (z INSERT s)) z = ring_order r z`,
  ASM_SMT_TAC[FIELD_SUBFIELD_GENERATED; SUBFIELD_SUBFIELD_GENERATED;
    RING_ORDER_SUBFIELD_GENERATED; SUBFIELD_GENERATED_SUBSET_CARRIER;
    SUBFIELD_OF_IMP_SUBSET]);;

let CYCLOTOMIC_COMPOSITUM_GALOIS_ELEMENT = prove
 (`!(k:A ring) (l:B ring) (om:C ring) h j z n.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        field om /\ ring_char om = 0 /\ ring_homomorphism(l,om) j /\
        z IN ring_carrier om /\ ring_order om z = n /\ 1 < n /\
        (!p P. prime p /\ p divides n /\
               prime_ideal (ring_of_integers
                 (subfield_generated om (IMAGE j (ring_carrier l)))) P /\
               ring_of_num om p IN P
               ==> ramification_index
                    (integer_ring,
                     ring_of_integers
                      (subfield_generated om (IMAGE j (ring_carrier l))))
                    (ring_of_int
                      (subfield_generated om (IMAGE j (ring_carrier l)))) P =
                   1)
        ==> finite_extension
              (k,subfield_generated om (z INSERT IMAGE j (ring_carrier l)))
              (j o h) /\
            galois_extension
              (k,subfield_generated om (z INSERT IMAGE j (ring_carrier l)))
              (j o h) /\
            extension_degree
              (k,subfield_generated om (z INSERT IMAGE j (ring_carrier l)))
              (j o h) = extension_degree(k,l) h * phi n /\
            !g u. g IN group_carrier(galois_group(k,l) h) /\ coprime(u,n)
                  ==> ?f. f IN group_carrier
                            (galois_group
                              (k,subfield_generated om
                                  (z INSERT IMAGE j (ring_carrier l)))
                              (j o h)) /\
                          (!y. y IN ring_carrier l ==> f(j y) = j(g y)) /\
                          f z = ring_pow om z u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the images s = j(l) and k0 = j(h(k)) *)
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ finite_extension(k,l) (h:A->B) /\
    ring_homomorphism(k,om) ((j:B->C) o h) /\
    IMAGE (j:B->C) (ring_carrier l) subfield_of om /\
    ring_isomorphism(l,subfield_generated om (IMAGE j (ring_carrier l))) j /\
    IMAGE ((j:B->C) o h) (ring_carrier k) subfield_of om /\
    IMAGE ((j:B->C) o h) (ring_carrier k) SUBSET IMAGE j (ring_carrier l) /\
    ~(n = 0) /\ ~(phi n = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; NUMBER_FIELD_TOWER_LAW;
     RING_HOMOMORPHISM_COMPOSE; RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE; PHI_EQ_0;
     IMAGE_o; IMAGE_SUBSET; ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated om
      (IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))) =
    IMAGE (j o h) (ring_carrier k) /\
    ring_carrier(subfield_generated om (IMAGE (j:B->C) (ring_carrier l))) =
    IMAGE j (ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  (* Q0 = j(h(k)), K0 = j(l), C0 = Q0(z) and W = K0(z), with the inclusions *)
  MP_TAC(ISPECL [`om:C ring`; `IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k)`;
                 `z:C`] SUBFIELD_GENERATED_INSERT_SUBFIELD) THEN
  MP_TAC(ISPECL [`om:C ring`; `IMAGE (j:B->C) (ring_carrier l)`; `z:C`]
    SUBFIELD_GENERATED_INSERT_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MAP_EVERY (fun th -> ASSUME_TAC(ISPECL
   [`om:C ring`; `(z:C) INSERT IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k)`]
   th))
   [SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
    SUBFIELD_GENERATED_IDEMPOT] THEN
  SUBGOAL_THEN
   `(ring_carrier(subfield_generated om
       ((z:C) INSERT IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))) INTER IMAGE
         (j:B->C) (ring_carrier l)) subfield_of om`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_INTER]; ALL_TAC] THEN
  MAP_EVERY (fun (t,u) ->
    MP_TAC(ISPECL [`om:C ring`; t; u] SUBFIELD_GENERATED_INCLUSION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; SUBSET_INTER;
                   INTER_SUBSET];
      STRIP_TAC])
   [`IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k)`,
    `ring_carrier(subfield_generated om
       ((z:C) INSERT IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))) INTER
     IMAGE (j:B->C) (ring_carrier l)`;
    `ring_carrier(subfield_generated om
       ((z:C) INSERT IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))) INTER
     IMAGE (j:B->C) (ring_carrier l)`,
    `(z:C) INSERT IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k)`;
    `IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k)`,
    `IMAGE (j:B->C) (ring_carrier l)`;
    `IMAGE (j:B->C) (ring_carrier l)`,
    `(z:C) INSERT IMAGE (j:B->C) (ring_carrier l)`] THEN
  SUBGOAL_THEN
   `subfield_generated om
     (ring_carrier(subfield_generated om
        ((z:C) INSERT IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))) UNION
      IMAGE j (ring_carrier l)) =
    subfield_generated om (z INSERT IMAGE j (ring_carrier l))`
  (fun th -> ASSUME_TAC th THEN
             ASSUME_TAC(ONCE_REWRITE_RULE[UNION_COMM] th)) THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_UNION_LEFT] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(k,subfield_generated om
                    ((z:C) INSERT IMAGE (j:B->C) (ring_carrier l)))
    ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_INTO_SUBFIELD_GENERATED; field_extension;
     FIELD_RING_HOMOMORPHISM_MONOMORPHISM; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q0 = subfield_generated om
          (IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))` THEN
  ABBREV_TAC
   `K0 = subfield_generated om (IMAGE (j:B->C) (ring_carrier l))` THEN
  ABBREV_TAC
   `C0 = subfield_generated om
          ((z:C) INSERT IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))` THEN
  ABBREV_TAC
   `W = subfield_generated om
         ((z:C) INSERT IMAGE (j:B->C) (ring_carrier l))` THEN
  (* K0 = j(l): finite Galois over k of degree [l:k], a number field *)
  MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `om:C ring`]
    GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `om:C ring`]
    FINITE_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `number_field(K0:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_FINITE_EXTENSION];
    ALL_TAC] THEN
  (* over Q0 = j(h(k)) with I *)
  MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `I:C->C`; `k:A ring`; `Q0:C ring`;
                 `K0:C ring`]
    GALOIS_EXTENSION_EQ_IMAGE) THEN
  ASM_SIMP_TAC[IMAGE_I] THEN STRIP_TAC THEN
  (* C0 = Q0(z) is finite Galois over Q0 *)
  MP_TAC(ISPECL [`om:C ring`; `IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k)`;
                 `z:C`; `n:num`] EXTENSION_DEGREE_ROOT_OF_UNITY_LT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* [K0(z):K0] = phi n *)
  MP_TAC(ISPECL [`om:C ring`; `IMAGE (j:B->C) (ring_carrier l)`; `z:C`;
                 `n:num`] CYCLOTOMIC_EXTENSION_DEGREE_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* K0 INTER Q0(z) = Q0 *)
  MP_TAC(ISPECL [`I:C->C`; `Q0:C ring`; `om:C ring`;
                 `ring_carrier(C0:C ring)`; `IMAGE (j:B->C) (ring_carrier l)`]
    GALOIS_COMPOSITUM_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IMAGE_I]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  (* [Q0(z):Q0] <= phi n *)
  SUBGOAL_THEN `extension_degree(Q0:C ring,C0:C ring) I <= phi n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `Q0:C ring`; `C0:C ring`; `z:C`; `n:num`]
                     CYCLOTOMIC_GALOIS_GROUP_MODMUL) THEN
    ASM_SMT_TAC[IMAGE_I; group_monomorphism; group_homomorphism;
      GALOIS_EXTENSION_EQ_CARD; CARD_GALOIS_GROUP_LE; HAS_SIZE_MODMUL_GROUP;
      HAS_SIZE; CARD_IMAGE_INJ; CARD_SUBSET];
    ALL_TAC] THEN
  (* so D = K0 INTER Q0(z) has degree 1 over Q0 *)
  MP_TAC(ISPECL [`I:C->C`; `I:C->C`; `Q0:C ring`;
                 `subfield_generated om (ring_carrier(C0:C ring) INTER
                    IMAGE (j:B->C) (ring_carrier l))`; `C0:C ring`]
                                         EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `extension_degree
     (Q0:C ring,
      subfield_generated om
       (ring_carrier(C0:C ring) INTER IMAGE (j:B->C) (ring_carrier l))) I = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `Q0:C ring`; `C0:C ring`]
                                         EXTENSION_DEGREE_EQ_0) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
    UNDISCH_TAC `extension_degree(Q0:C ring,C0:C ring) I <= phi n` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_binary "*" (rhs(concl th)))) THEN
    MP_TAC(SPECL
     [`extension_degree
        (Q0:C ring,
         subfield_generated om
          (ring_carrier(C0:C ring) INTER IMAGE (j:B->C) (ring_carrier l))) I`;
      `1`; `phi n`] LE_MULT_RCANCEL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; MULT_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `Q0:C ring`;
                 `subfield_generated om (ring_carrier(C0:C ring) INTER
                    IMAGE (j:B->C) (ring_carrier l))`]
                      EXTENSION_DEGREE_EQ_1) THEN
  ASM_SIMP_TAC[IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN(ASSUME_TAC o ONCE_REWRITE_RULE[INTER_COMM] o SYM) THEN
  SUBGOAL_THEN `extension_degree(Q0:C ring,C0:C ring) I = phi n`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_binary "*" (rhs(concl th)))) THEN
  (* the product decomposition, over Q0 *)
  MP_TAC(ISPECL [`I:C->C`; `Q0:C ring`; `om:C ring`;
                 `IMAGE (j:B->C) (ring_carrier l)`; `ring_carrier(C0:C ring)`]
    GALOIS_COMPOSITUM_PROD_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IMAGE_I]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`I:C->C`; `Q0:C ring`; `om:C ring`;
                 `IMAGE (j:B->C) (ring_carrier l)`; `ring_carrier(C0:C ring)`]
    GALOIS_EXTENSION_COMPOSITUM) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:C->C`; `(j:B->C) o (h:A->B)`; `Q0:C ring`; `k:A ring`;
                 `W:C ring`]
                   GALOIS_EXTENSION_EQ_IMAGE) THEN
  ASM_SIMP_TAC[IMAGE_I] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:C->C`; `I:C->C`; `Q0:C ring`; `K0:C ring`; `W:C ring`]
                   EXTENSION_DEGREE_TOWER_LAW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[I_O_ID] THEN DISCH_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the element *)
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j':C->B` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  SUBGOAL_THEN
   `(\y. if y IN IMAGE (j:B->C) (ring_carrier l)
         then j((g:B->B)((j':C->B) y)) else y)
    IN group_carrier(galois_group(Q0:C ring,K0:C ring) I)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `galois_group(Q0:C ring,K0:C ring) I =
      galois_group(k,K0) ((j:B->C) o (h:A->B))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(g:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))` THEN
    ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
    SUBGOAL_THEN
     `ring_automorphism (K0:C ring) ((j:B->C) o (g:B->B) o (j':C->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_automorphism] THEN
      MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
        ASM_SMT_TAC[ring_automorphism; ring_isomorphism; RING_ISOMORPHISMS_SYM];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RESTRICT_PERMUTES_EQ] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
      ASM_REWRITE_TAC[RING_ISOMORPHISM; o_DEF] THEN MESON_TAC[];
      ASM_SMT_TAC[RING_AUTOMORPHISM_EQ; o_THM];
      ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  (* the cyclotomic component *)
  SUBGOAL_THEN
   `?c. c IN group_carrier(galois_group(Q0:C ring,C0:C ring) I) /\
        c (z:C) = ring_pow om z u`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `Q0:C ring`; `C0:C ring`; `z:C`; `n:num`]
      CYCLOTOMIC_GALOIS_GROUP_MODMUL_ISOMORPHISM) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; IMAGE_I; GROUP_ISOMORPHISM] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(C->C)->num`
      (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `u MOD n`) THEN
    ASM_REWRITE_TAC[MODMUL_GROUP; ARITH_RULE `n <= 1 <=> ~(1 < n)`;
                    IN_ELIM_THM; MOD_LT_EQ; COPRIME_LMOD] THEN
    ASM_SMT_TAC[RING_POW_MOD_ORDER];
    ALL_TAC] THEN
  (* the element of the compositum *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "prod_group"
                             with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; PROD_GROUP; IN_CROSS; FORALL_PAIR_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\y. if y IN IMAGE (j:B->C) (ring_carrier l)
         then j((g:B->B)((j':C->B) y)) else y`; `c:C->C`]) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:C->C` THEN
  SUBGOAL_THEN
   `galois_group(k,W:C ring) ((j:B->C) o (h:A->B)) =
    galois_group(Q0:C ring,W) I`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_EQ_IMAGE; IMAGE_I];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_IN_IMAGE; ring_isomorphisms]);;

(* In a finite Galois extension l/k of number fields the Frobenius element   *)
(* at Q over P maps an n-th root of unity z, n not in P, to z^N(P)           *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY; l need not be generated by *)
(* z): the congruence of the Frobenius element                               *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) and                           *)
(* ROOTS_OF_UNITY_EQ_MOD_IDEAL.                                              *)

let NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY = prove
 (`!(h:A->B) k l P Q z n.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        z IN ring_carrier l /\ ~(n = 0) /\ ring_pow l z n = ring_1 l /\
        ~(ring_of_num k n IN P)
        ==> frobenius_element (k,l) h (ring_of_integers l) Q z =
            ring_pow l z (ideal_norm (ring_of_integers k) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `g = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `g IN group_carrier(galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [UNDISCH_TAC
     `g IN group_carrier(decomposition_group(k,l) (h:A->B) Q)` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (g:B->B)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier(ring_of_integers l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ROOT_OF_UNITY_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC ROOTS_OF_UNITY_EQ_MOD_IDEAL THEN
  MAP_EVERY EXISTS_TAC [`ring_of_integers l:B ring`; `Q:B->bool`; `n:num`] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_RING_OF_INTEGERS; RING_OF_INTEGERS;
               PRIME_IMP_RING_IDEAL] THEN
  REPEAT CONJ_TAC THENL
   [(* n is not in Q *)
    DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k n IN (P:A->bool))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `P:A->bool`)) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; RING_OF_NUM];
    MP_TAC(MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS (ASSUME
     `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    UNDISCH_TAC `(z:B) IN ring_carrier(ring_of_integers l)` THEN SET_TAC[];
    ASM_SMT_TAC[RING_POW; RING_OF_INTEGERS];
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_1];
    ASM_SMT_TAC[RING_POW_MUL; RING_POW_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* Fixed fields and residue degrees.                                         *)
(* ------------------------------------------------------------------------- *)

(* A prime Q of l over P of k has residue degree 1 when x^N(P) == x (mod Q)  *)
(* for every integer x of l (NUMBER_FIELD_RESIDUE_DEGREE_EQ_1_POW): the      *)
(* residue field has N(P)^f elements                                         *)
(* (RING_OF_INTEGERS_IDEAL_NORM_PRIME), and its nonzero elements             *)
(* are roots of x^(N(P) - 1) = 1, at most N(P) - 1 of them                   *)
(* (ROOTS_OF_UNITY_BOUND).                                                   *)

let NUMBER_FIELD_RESIDUE_DEGREE_EQ_1_POW = prove
 (`!(k:A ring) (l:B ring) h P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        (!x. x IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (ring_pow l x (ideal_norm (ring_of_integers k) P))
                   x IN Q)
        ==> residue_degree (ring_of_integers k,ring_of_integers l) h Q = 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `1 < ideal_norm (ring_of_integers k) (P:A->bool) /\
    1 < ideal_norm (ring_of_integers l) (Q:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_NORM_GT_1; RING_OF_INTEGERS_FINITE_QUOTIENT;
     PRIME_IMP_PROPER_IDEAL; proper_ideal;
     PSUBSET];
    ALL_TAC] THEN
  (* every element c of the residue field has c^N(P) = c *)
  SUBGOAL_THEN
   `!c. c IN ring_carrier(quotient_ring (ring_of_integers l) Q)
        ==> ring_pow (quotient_ring (ring_of_integers l) Q) c
              (ideal_norm (ring_of_integers k) (P:A->bool)) = (c:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING; PRIME_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_COSET;
      PRIME_IMP_RING_IDEAL; RING_HOMOMORPHISM_POW; RING_COSET_EQ; RING_POW;
      RING_OF_INTEGERS];
    ALL_TAC] THEN
  (* so the residue field has at most N(P) elements *)
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring (ring_of_integers l) (Q:B->bool))) <=
    ideal_norm (ring_of_integers k) (P:A->bool)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`quotient_ring (ring_of_integers l) (Q:B->bool)`;
                   `ideal_norm (ring_of_integers k) (P:A->bool) - 1`]
      ROOTS_OF_UNITY_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 ARITH_RULE `1 < q ==> 1 <= q - 1`; FIELD_QUOTIENT_RING;
                   PRIME_IMP_RING_IDEAL] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_0(quotient_ring (ring_of_integers l) (Q:B->bool))`;
      `ring_carrier(quotient_ring (ring_of_integers l) (Q:B->bool))`]
      CARD_DELETE) THEN
    ASM_SIMP_TAC[RING_0] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `1 < q /\ c - 1 <= q - 1 ==> c <= q`) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_binary "-" (rhs(concl th)))) THEN
    TRANS_TAC LE_TRANS
     `CARD {x | x IN ring_carrier(quotient_ring (ring_of_integers l) Q) /\
                ring_pow (quotient_ring (ring_of_integers l) Q) x
                  (ideal_norm (ring_of_integers k) (P:A->bool) - 1) =
                ring_1 (quotient_ring (ring_of_integers l) (Q:B->bool))}` THEN
    ASM_SMT_TAC[CARD_SUBSET; INTEGRAL_DOMAIN_MUL_LCANCEL;
      FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_RID; ring_pow;
      FIELD_QUOTIENT_RING; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  (* N(Q) = N(P)^f *)
  ASM_SMT_TAC[ideal_norm; EXP; EXP_1; LE_EXP]);;

(* If a subgroup H of Gal(l/k) contains the Frobenius element at Q, the      *)
(* prime of the fixed field below Q has residue degree 1 over P              *)
(* (FIXED_FIELD_FROBENIUS_RESIDUE_DEGREE_EQ_1): the Frobenius element fixes  *)
(* the integers of the fixed field and raises them to the N(P) modulo Q.     *)

let FIXED_FIELD_FROBENIUS_RESIDUE_DEGREE_EQ_1 = prove
 (`!(h:A->B) k l H P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ H subgroup_of galois_group(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        frobenius_element (k,l) h (ring_of_integers l) Q IN H
        ==> ?Q'. prime_ideal
                  (ring_of_integers(subfield_generated l
                                    (fixed_field l H))) Q' /\
                 IMAGE h P SUBSET Q' /\
                 residue_degree
                  (ring_of_integers k,
                   ring_of_integers(subfield_generated l (fixed_field l H)))
                  h Q' = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_TOWER_LAW] THEN STRIP_TAC THEN
  ABBREV_TAC `e = fixed_field (l:B ring) H` THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l e) = e /\
    number_field(subfield_generated l (e:B->bool)) /\
    field(subfield_generated l (e:B->bool)) /\
    ring_homomorphism(k,subfield_generated l e) (h:A->B) /\
    ring_homomorphism(subfield_generated l e,l) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
     NUMBER_FIELD_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
     ring_homomorphism; SUBFIELD_GENERATED; I_THM; IMAGE_I;
     SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated l (e:B->bool)`; `l:B ring`; `I:B->B`;
                 `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q':B->bool` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`subfield_generated l (e:B->bool)`; `l:B ring`; `I:B->B`;
                 `Q':B->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  EXISTS_TAC `Q':B->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [(* P lies under Q' *)
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `Q':B->bool`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS;
        RING_HOMOMORPHISM_IN_CARRIER; PRIME_IMP_RING_IDEAL;
        RING_IDEAL_IMP_SUBSET];
      UNDISCH_TAC `IMAGE (h:A->B) P SUBSET Q` THEN ASM SET_TAC[]];
    DISCH_TAC] THEN
  MATCH_MP_TAC NUMBER_FIELD_RESIDUE_DEGREE_EQ_1_POW THEN
  EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `Q':B->bool`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier(ring_of_integers l) /\ x IN e`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_POW; RING_OF_INTEGERS];
    ALL_TAC] THEN
  (* the Frobenius element fixes x and raises it to the N(P) mod Q *)
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_SMT_TAC[IN_FIXED_FIELD; IN_RING_IDEAL_NEG;
    PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS; RING_NEG_SUB; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Artin's lemma.                                                            *)
(* ------------------------------------------------------------------------- *)

(* Artin's lemma (Lang ANT X.2), the auxiliary fields of the crossing        *)
(* argument (CYCLOTOMIC_CROSSING_FIELDS), as in the file header. The bound   *)
(* covers the discriminant of j(l) (so the primes of n are unramified there, *)
(* NUMBER_FIELD_UNRAMIFIED_DISCRIMINANT and SPLITTING_TYPES_INTEGER_RING)    *)
(* and the residue characteristics of the P (so n is not in P, by            *)
(* RING_OF_NUM_COPRIME_NOT_IN_PRIME); the restriction to l is                *)
(* GALOIS_GROUP_RESTRICTION_EMBEDDING.                                       *)

let CYCLOTOMIC_CROSSING_FIELDS = prove
 (`!(k:A ring) (l:B ring) (om:C ring) h j g0 ps B.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        g0 IN group_carrier(galois_group(k,l) h) /\
        field om /\ ring_char om = 0 /\ ring_homomorphism(l,om) j /\
        (!n. ~(n = 0) ==> ?z. z IN ring_carrier om /\ ring_order om z = n) /\
        FINITE ps /\ ~(ps = {}) /\
        (!P. P IN ps
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
        ==> ?z n e ee.
              z IN ring_carrier om /\ ring_order om z = n /\ 1 < n /\
              (!p. prime p /\ p divides n ==> B < p) /\
              e subfield_of om /\ IMAGE (j o h) (ring_carrier k) SUBSET e /\
              e SUBSET
              ring_carrier(subfield_generated om
                            (z INSERT IMAGE j (ring_carrier l))) /\
              (?t. t IN group_carrier
                         (galois_group
                           (k,subfield_generated om
                                (z INSERT IMAGE j (ring_carrier l)))
                           (j o h)) /\
                   (!x. x IN e ==> t x = x) /\
                   (!y. y IN ring_carrier l ==> t(j y) = j(g0 y))) /\
              !P. P IN ps
                  ==> ee P subfield_of om /\
                      IMAGE (j o h) (ring_carrier k) SUBSET ee P /\
                      ee P SUBSET e /\
                      IMAGE j (ring_carrier l) SUBSET
                      ring_carrier(subfield_generated om (z INSERT ee P)) /\
                      ?Q. prime_ideal
                           (ring_of_integers(subfield_generated om (ee P))) Q /\
                          IMAGE (j o h) P SUBSET Q /\
                          residue_degree
                           (ring_of_integers k,
                            ring_of_integers(subfield_generated om (ee P)))
                           (j o h) Q = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* basic facts; N = |Gal(l/k)| *)
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ finite_extension(k,l) (h:A->B) /\
    FINITE(group_carrier(galois_group(k,l) h)) /\
    ~(CARD(group_carrier(galois_group(k,l) h)) = 0) /\
    ring_isomorphism(l,subfield_generated om (IMAGE j (ring_carrier l)))
      (j:B->C) /\
    IMAGE (j:B->C) (ring_carrier l) subfield_of om /\
    number_field(subfield_generated om (IMAGE (j:B->C) (ring_carrier l)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(p /\ q /\ r) /\ (p /\ q /\ r ==> s)
                       ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; NUMBER_FIELD_TOWER_LAW];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP; CARD_EQ_0;
                 RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id(galois_group(k:A ring,l:B ring) h)` THEN
      REWRITE_TAC[GROUP_ID];
      MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `om:C ring`]
        FINITE_EXTENSION_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `subfield_generated om (IMAGE (j:B->C) (ring_carrier l))`;
        `(j:B->C) o (h:A->B)`] NUMBER_FIELD_FINITE_EXTENSION) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `K0 = subfield_generated om (IMAGE (j:B->C) (ring_carrier l))` THEN
  SUBGOAL_THEN `ring_of_num (K0:C ring) = ring_of_num om` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* residue characteristics *)
  SUBGOAL_THEN
   `?cp. !P. P IN ps ==> prime(cp P) /\ ring_of_num (k:A ring) (cp P) IN P`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `(P:A->bool) IN ps` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `B' = B + num_of_int(abs(number_field_discriminant(K0:C ring))) +
         nsum ps (cp:(A->bool)->num)` THEN
  (* the moduli m_P and the b_P *)
  MP_TAC(ISPECL [`ps:(A->bool)->bool`;
                 `\P. ideal_norm (ring_of_integers k) (P:A->bool)`;
                 `2 * CARD(group_carrier(galois_group(k:A ring,l:B ring)
                                         (h:A->B)))`; `B':num`]
    ORDER_INDEPENDENT_MODULUS_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `1 < n ==> 2 <= n`) THEN
    MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
    ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; proper_ideal; PSUBSET];
    REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(A->bool)->num` (X_CHOOSE_THEN
    `b:(A->bool)->num`
      (CONJUNCTS_THEN2 (LABEL_TAC "mb") (LABEL_TAC "cop")))) THEN
  ABBREV_TAC `M = nproduct ps (m:(A->bool)->num)` THEN
  SUBGOAL_THEN
   `(!P. P IN ps ==> ~((m:(A->bool)->num) P = 1) /\
                     m P * nproduct (ps DELETE P) m = M) /\
    ~(M = 0) /\ 1 < M /\
    (!p. prime p /\ p divides M ==> B' < p)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r /\ s) ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [DISCH_TAC THEN USE_THEN "mb" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
                   CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `order 1 (ideal_norm (ring_of_integers k) (P:A->bool)) = 1`
        SUBST1_TAC THENL
         [REWRITE_TAC[GSYM DIVIDES_ONE; GSYM ORDER_DIVIDES; CONG_MOD_1];
          REWRITE_TAC[DIVIDES_ONE; MULT_EQ_1] THEN ARITH_TAC];
        EXPAND_TAC "M" THEN MATCH_MP_TAC NPRODUCT_DELETE THEN
        ASM_REWRITE_TAC[]];
      STRIP_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "M" THEN ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN
      USE_THEN "mb" (fun th -> MESON_TAC[th]);
      DISCH_TAC THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `P0:A->bool` o
        GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P0:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun th ->
        UNDISCH_TAC `~(M = 0)` THEN SUBST1_TAC(SYM th))) THEN
      REWRITE_TAC[ARITH_RULE `1 < n <=> ~(n = 0) /\ ~(n = 1)`] THEN
      REWRITE_TAC[MULT_EQ_0; MULT_EQ_1; DE_MORGAN_THM] THEN ARITH_TAC;
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `?P. P IN ps /\ p divides (m:(A->bool)->num) P`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(p:num) divides M` THEN EXPAND_TAC "M" THEN
        ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
        REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `coprime(p,nproduct ps (m:(A->bool)->num))` MP_TAC THENL
         [MATCH_MP_TAC COPRIME_NPRODUCT THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
          ASM_SMT_TAC[COPRIME_PRIME; DIVIDES_REFL]];
        USE_THEN "mb" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `p:num` o CONJUNCT1 o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* z of order M *)
  FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "ring_order"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC) THEN
  (* the primes dividing M are unramified in K0 *)
  SUBGOAL_THEN
   `!p P. prime p /\ p divides M /\
          prime_ideal (ring_of_integers(K0:C ring)) P /\
          ring_of_num om p IN P
          ==> ramification_index
               (integer_ring,ring_of_integers K0) (ring_of_int K0) P = 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(&p divides number_field_discriminant(K0:C ring))`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO; INT_ABS_NUM] THEN
      MP_TAC(ISPEC `abs(number_field_discriminant(K0:C ring))`
       INT_OF_NUM_OF_INT) THEN
      REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[INT_OF_NUM_LE] THEN
      SUBGOAL_THEN `B' < (p:num)` MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "B'" THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(K0:C ring)`; `p:num`]
      SPLITTING_TYPES_INTEGER_RING) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`K0:C ring`; `p:num`]
      NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED_Q) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`K0:C ring`; `p:num`]
      NUMBER_FIELD_UNRAMIFIED_DISCRIMINANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPEC `P:C->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* x == b_P (mod m_P) for all P, and t *)
  MP_TAC(ISPECL [`ps:(A->bool)->bool`; `m:(A->bool)->num`;
                 `b:(A->bool)->num`] CHINESE_REMAINDER_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[pairwise] THEN USE_THEN "cop" (fun th -> MESON_TAC[th]);
    DISCH_THEN(X_CHOOSE_TAC `x:num`)] THEN
  SUBGOAL_THEN `coprime(x:num,M)` ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `nproduct ps (m:(A->bool)->num) = M`)) THEN
    MATCH_MP_TAC COPRIME_NPRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x == (b:(A->bool)->num) P) (mod m P) /\ coprime(m P,b P)`
    MP_TAC THENL
     [ASM_SIMP_TAC[]; CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `om:C ring`; `h:A->B`; `j:B->C`;
                 `z:C`; `M:num`] CYCLOTOMIC_COMPOSITUM_GALOIS_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lift")))) THEN
  REMOVE_THEN "lift" (MP_TAC o SPECL [`g0:B->B`; `x:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C->C` STRIP_ASSUME_TAC) THEN
  (* W is a number field, Galois over k; subfields generated in W and in om *)
  MP_TAC(ISPECL [`om:C ring`; `IMAGE (j:B->C) (ring_carrier l)`; `z:C`]
    SUBFIELD_GENERATED_INSERT_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `W = subfield_generated om
         ((z:C) INSERT IMAGE (j:B->C) (ring_carrier l))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `number_field(W:C ring) /\
    ring_homomorphism(k,W) ((j:B->C) o (h:A->B)) /\
    ring_homomorphism(l,W) j /\
    ring_pow W = ring_pow om /\ ring_1 W = ring_1 om /\
    (!x. x IN ring_carrier W ==> x IN ring_carrier om) /\
    (!X. X SUBSET ring_carrier W
         ==> subfield_generated W X = subfield_generated om X)`
  (fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
             LABEL_TAC "sgeq" (last(CONJUNCTS th))) THENL
   [MATCH_MP_TAC(TAUT `(p /\ q) /\ r ==> p /\ q /\ r`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[NUMBER_FIELD_FINITE_EXTENSION; FINITE_IMP_FIELD_EXTENSION;
                    FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    EXPAND_TAC "W" THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED;
                SUBFIELD_GENERATED_IDEMPOT_GEN; GSYM SUBSET;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[field_extension; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING] THEN
    SET_TAC[];
    ALL_TAC] THEN
  (* the restriction map r : Gal(W/k) -> Gal(l/k), with r t = g0 *)
  MP_TAC(ISPECL [`h:A->B`; `(j:B->C) o (h:A->B)`; `I:A->A`; `j:B->C`;
                 `k:A ring`; `l:B ring`; `k:A ring`; `W:C ring`]
    GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; RING_HOMOMORPHISM_I; o_THM;
               I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(C->C)->B->B` (CONJUNCTS_THEN2 (LABEL_TAC "rh")
    (CONJUNCTS_THEN2 (LABEL_TAC "rj") (LABEL_TAC "rinj")))) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,(W:C ring)) ((j:B->C) o (h:A->B)))
        ==> (r:(C->C)->B->B) f IN
          group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [USE_THEN "rh"
     (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:(C->C)->B->B) t = g0` ASSUME_TAC THENL
   [USE_THEN "rinj" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "rj" (MP_TAC o SPECL [`t:C->C`; `y:B`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "rinj" (K ALL_TAC) THEN
  (* M is not in any P IN ps *)
  SUBGOAL_THEN `!P. P IN ps ==> ~(ring_of_num (k:A ring) M IN P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_OF_NUM_COPRIME_NOT_IN_PRIME THEN
    EXISTS_TAC `(cp:(A->bool)->num) P` THEN ASM_SIMP_TAC[] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `B' < (cp:(A->bool)->num) P /\ cp P <= nsum ps cp`
    MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[];
        MP_TAC(ISPECL [`cp:(A->bool)->num`; `nsum ps (cp:(A->bool)->num)`;
                       `ps:(A->bool)->bool`] NSUM_POS_BOUND) THEN
        ASM_SIMP_TAC[LE_REFL]];
      EXPAND_TAC "B'" THEN ARITH_TAC];
    ALL_TAC] THEN
  (* primes of W over the P IN ps and their Frobenius elements *)
  SUBGOAL_THEN `ring_pow om (z:C) M = ring_1 om` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (let tm = `M:num` in fun th ->
      is_eq(concl th) && rhs(concl th) = tm &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_order"
                               with Failure _ -> false)) (lhs(concl th)))) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  ABBREV_TAC
   `QW = \P:A->bool. @Q:C->bool.
          prime_ideal (ring_of_integers(W:C ring)) Q /\
          IMAGE ((j:B->C) o (h:A->B)) P SUBSET Q` THEN
  SUBGOAL_THEN
   `!P. P IN ps
        ==> prime_ideal (ring_of_integers(W:C ring)) (QW P) /\
            IMAGE ((j:B->C) o (h:A->B)) P SUBSET QW P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN EXPAND_TAC "QW" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `W:C ring`; `(j:B->C) o (h:A->B)`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `frob = \P:A->bool. frobenius_element
    (k,(W:C ring)) ((j:B->C) o (h:A->B)) (ring_of_integers W) (QW P)` THEN
  ABBREV_TAC
   `zp = \P:A->bool. ring_pow om (z:C)
                       (nproduct (ps DELETE P) (m:(A->bool)->num))` THEN
  SUBGOAL_THEN
   `!P. P IN ps
        ==> (frob:(A->bool)->C->C) P IN
          group_carrier(galois_group(k,(W:C ring)) ((j:B->C) o (h:A->B))) /\
            frob P (z:C) = ring_pow om z (ideal_norm (ring_of_integers k) P) /\
            (zp:(A->bool)->C) P IN ring_carrier W /\
            ring_order om (zp P) = (m:(A->bool)->num) P /\
            (!f. f IN group_carrier(galois_group(k,W) ((j:B->C) o (h:A->B)))
                 ==> f (zp P) =
                     ring_pow om (f z) (nproduct (ps DELETE P) m))`
  (LABEL_TAC "fz") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["frob"; "zp"] THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`;
                     `W:C ring`; `P:A->bool`; `(QW:(A->bool)->C->bool) P`]
        NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`;
                     `W:C ring`; `P:A->bool`;
                     `(QW:(A->bool)->C->bool) P`; `z:C`; `M:num`]
        NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`W:C ring`; `z:C`;
                     `nproduct (ps DELETE P) (m:(A->bool)->num)`] RING_POW) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`om:C ring`; `z:C`;
                     `nproduct (ps DELETE P) (m:(A->bool)->num)`]
        RING_ORDER_POW) THEN
      UNDISCH_TAC `~(M = 0)` THEN
      SUBGOAL_THEN `nproduct (ps DELETE P) m * (m:(A->bool)->num) P = M`
      (SUBST_ALL_TAC o SYM) THENL
       [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM; DIV_MULT;
                   NUMBER_RULE `(n:num) divides n * m`];
      X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`z:C`; `nproduct (ps DELETE P) (m:(A->bool)->num)`] o
       MATCH_MP RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Artin's subgroups H_P *)
  ABBREV_TAC
   `H = \P:A->bool.
     {f | f IN group_carrier(galois_group(k,(W:C ring))
                             ((j:B->C) o (h:A->B))) /\
          ?v w. (r:(C->C)->B->B) f =
                group_mul (galois_group(k:A ring,l:B ring) (h:A->B))
                  (group_pow (galois_group(k:A ring,l:B ring) (h:A->B)) g0 w)
                  (group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                   (r((frob:(A->bool)->C->C) P)) v) /\
                f ((zp:(A->bool)->C) P) =
                ring_pow om (zp P)
                 ((b:(A->bool)->num) P EXP w *
                  ideal_norm (ring_of_integers k) P EXP v)}` THEN
  USE_THEN "rh"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  (* H_P is a subgroup *)
  SUBGOAL_THEN
   `!P. P IN ps ==> (H:(A->bool)->(C->C)->bool) P subgroup_of
    galois_group(k,(W:C ring)) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "fz" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let c = CONJUNCTS th in
      ASSUME_TAC(el 0 c) THEN ASSUME_TAC(el 2 c)) THEN
    SUBGOAL_THEN
     `(r:(C->C)->B->B)((frob:(A->bool)->C->C) P) IN
      group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`galois_group(k,(W:C ring))
                    ((j:B->C) o (h:A->B))`; `(H:(A->bool)->(C->C)->bool) P`]
      FINITE_SUBGROUP_OF_SETWISE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
      `group_carrier(galois_group(k,(W:C ring)) ((j:B->C) o (h:A->B)))` THEN
      ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN EXPAND_TAC "H" THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(zp:(A->bool)->C) P IN ring_carrier om` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "H" THEN SET_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `I:C->C` THEN
      EXPAND_TAC "H" THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(I:C->C) IN group_carrier(galois_group(k,(W:C ring))
                                  ((j:B->C) o (h:A->B)))` ASSUME_TAC THENL
       [MP_TAC(ISPEC `galois_group(k,(W:C ring)) ((j:B->C) o (h:A->B))`
               GROUP_ID) THEN REWRITE_TAC[GALOIS_GROUP];
        ASM_REWRITE_TAC[]] THEN
      MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
      REWRITE_TAC[GROUP_POW_0; EXP; MULT_CLAUSES; I_THM] THEN
      ASM_SIMP_TAC[RING_POW_1; GROUP_MUL_LID; GROUP_ID] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_id"
                                 with Failure _ -> false))
                                   (lhs(concl th)))) THEN
      REWRITE_TAC[GALOIS_GROUP];
      REWRITE_TAC[SUBSET; group_setmul; FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`f1:C->C`; `f2:C->C`] THEN
      EXPAND_TAC "H" THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v1:num` (X_CHOOSE_THEN
          `w1:num` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v2:num` (X_CHOOSE_THEN
          `w2:num` STRIP_ASSUME_TAC)))) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      MAP_EVERY EXISTS_TAC [`v1 + v2:num`; `w1 + w2:num`] THEN
      ASM_SIMP_TAC[GROUP_POW_ADD] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_POW];
        REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP)); o_THM] THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) = `(f2:C->C) ((zp:(A->bool)->C) P)`)) THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
          check (fun th ->
                 (is_binary "IN" (concl th) && lhand(concl th) = `f1:C->C` &&
             can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                                      with Failure _ -> false))
                                        (concl th)))) THEN
        DISCH_THEN(MP_TAC o SPECL
         [`(zp:(A->bool)->C) P`;
          `(b:(A->bool)->num) P EXP w2 *
           ideal_norm (ring_of_integers k) (P:A->bool) EXP v2`] o
         MATCH_MP RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) = `(f1:C->C) ((zp:(A->bool)->C) P)`)) THEN
        ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXP_ADD; MULT_AC]]];
    ALL_TAC] THEN
  (* F_P and t lie in H_P *)
  SUBGOAL_THEN
   `!P. P IN ps
        ==> (frob:(A->bool)->C->C) P IN (H:(A->bool)->(C->C)->bool) P /\
            t IN H P`
  (LABEL_TAC "h23") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "fz" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(zp:(A->bool)->C) P IN ring_carrier om` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "H" THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`1`; `0`] THEN
      ASM_SIMP_TAC[GROUP_POW_0; GROUP_POW_1; GROUP_MUL_LID; EXP; EXP_1;
                   MULT_CLAUSES] THEN
      EXPAND_TAC "zp" THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
      REWRITE_TAC[MULT_SYM];
      MAP_EVERY EXISTS_TAC [`0`; `1`] THEN
      ASM_SIMP_TAC[GROUP_POW_0; GROUP_POW_1; GROUP_MUL_RID; EXP; EXP_1;
                   MULT_CLAUSES] THEN
      TRANS_TAC EQ_TRANS `ring_pow om ((zp:(A->bool)->C) P) x` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "zp" THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
        REWRITE_TAC[MULT_SYM];
        MP_TAC(ISPECL [`om:C ring`; `(zp:(A->bool)->C) P`; `x:num`;
                       `(b:(A->bool)->num) P`] RING_POW_EQ_GEN) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "mb" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]]];
    ALL_TAC] THEN
  (* an element of H_P fixing z is trivial on l *)
  SUBGOAL_THEN
   `!P f. P IN ps /\ f IN (H:(A->bool)->(C->C)->bool) P /\ f z = z
          ==> !y. y IN ring_carrier l ==> f((j:B->C) y) = j y`
  (LABEL_TAC "h4") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "fz" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let c = CONJUNCTS th in
      ASSUME_TAC(el 0 c) THEN ASSUME_TAC(el 2 c) THEN ASSUME_TAC(el 3 c)) THEN
    SUBGOAL_THEN `(zp:(A->bool)->C) P IN ring_carrier om` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `f IN (H:(A->bool)->(C->C)->bool) P` THEN
    EXPAND_TAC "H" THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num`
      (X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(f:C->C) ((zp:(A->bool)->C) P) = zp P` ASSUME_TAC THENL
     [EXPAND_TAC "zp" THEN REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
        check (fun th ->
               (is_binary "IN" (concl th) && lhand(concl th) = `f:C->C` &&
             can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                                      with Failure _ -> false))
                                        (concl th)))) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`z:C`; `nproduct (ps DELETE P) (m:(A->bool)->num)`] o
       MATCH_MP RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((b:(A->bool)->num) P EXP w * ideal_norm (ring_of_integers k) P EXP v ==
       1) (mod (m:(A->bool)->num) P)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`om:C ring`; `(zp:(A->bool)->C) P`;
                     `(b:(A->bool)->num) P EXP w *
                      ideal_norm (ring_of_integers k) (P:A->bool) EXP v`;
                     `1`] RING_POW_EQ_GEN) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        lhs(concl th) = `(f:C->C) ((zp:(A->bool)->C) P)` &&
        not(rhs(concl th) = `(zp:(A->bool)->C) P`))) THEN
      ASM_SIMP_TAC[RING_POW_1];
      ALL_TAC] THEN
    USE_THEN "mb" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:num`; `w:num`]) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `((b:(A->bool)->num) P EXP w *
         ideal_norm (ring_of_integers k) (P:A->bool) EXP v == 1)
        (mod (m:(A->bool)->num) P)` THEN
      CONV_TAC NUMBER_RULE;
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `((b:(A->bool)->num) P EXP w == 1) (mod (m:(A->bool)->num) P)`
    ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(ideal_norm (ring_of_integers k) (P:A->bool) EXP v == 1)
         (mod (m:(A->bool)->num) P)`;
        `((b:(A->bool)->num) P EXP w *
          ideal_norm (ring_of_integers k) (P:A->bool) EXP v == 1)
         (mod (m:(A->bool)->num) P)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) divides v /\
      CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) divides w`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ORDER_DIVIDES]) THEN
      CONJ_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `2 * CARD(group_carrier(galois_group(k:A ring,l:B ring)
                                         (h:A->B)))` THEN
      REWRITE_TAC[NUMBER_RULE `(n:num) divides 2 * n`] THEN
      ASM_SMT_TAC[DIVIDES_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:(C->C)->B->B)((frob:(A->bool)->C->C) P) IN
      group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (galois_group(k:A ring,l:B ring) (h:A->B)) g0 w =
      group_id(galois_group(k:A ring,l:B ring) (h:A->B)) /\
      group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
        ((r:(C->C)->B->B)((frob:(A->bool)->C->C) P)) v =
      group_id(galois_group(k:A ring,l:B ring) (h:A->B))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) GROUP_POW_EQ_ID o snd) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `CARD(group_carrier(galois_group(k:A ring,l:B ring)
                                     (h:A->B)))` THEN
      ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:(C->C)->B->B) f = I` (LABEL_TAC "rfI") THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
      REWRITE_TAC[GALOIS_GROUP];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REMOVE_THEN "rj" (MP_TAC o SPECL [`f:C->C`; `y:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "rfI" SUBST1_TAC THEN REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. (!f. f IN X ==> f IN
         group_carrier(galois_group(k,(W:C ring)) ((j:B->C) o (h:A->B))))
        ==> fixed_field W X subfield_of om /\
            IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k) SUBSET
            fixed_field W X`
  (LABEL_TAC "fix") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED_REV THEN
      EXISTS_TAC `(z:C) INSERT IMAGE (j:B->C) (ring_carrier l)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
      ASM_REWRITE_TAC[] THEN
      POP_ASSUM MP_TAC THEN
      SMT_TAC[IN_GALOIS_GROUP; RING_AUTOMORPHISM_IMP_ENDOMORPHISM];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_FIXED_FIELD] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
        SMT_TAC[IN_GALOIS_GROUP]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ps
        ==> !f. f IN (H:(A->bool)->(C->C)->bool) P
                ==> f IN group_carrier(galois_group(k,(W:C ring))
                                       ((j:B->C) o (h:A->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `f0:C->C` THEN
    EXPAND_TAC "H" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  (* the fields e and ee P *)
  USE_THEN "fix" (MP_TAC o SPEC
   `{f | f IN group_carrier(galois_group(k,(W:C ring))
                           ((j:B->C) o (h:A->B))) /\
         !P. P IN ps ==> f IN (H:(A->bool)->(C->C)->bool) P}`) THEN
  ANTS_TAC THENL [SIMP_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`z:C`; `M:num`;
    `fixed_field (W:C ring)
      {f | f IN group_carrier(galois_group(k,W) ((j:B->C) o (h:A->B))) /\
           !P. P IN ps ==> f IN (H:(A->bool)->(C->C)->bool) P}`;
    `\P:A->bool. fixed_field (W:C ring) ((H:(A->bool)->(C->C)->bool) P)`] THEN
  ASM_REWRITE_TAC[FIXED_FIELD_SUBSET] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `B' < (p:num)` MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "B'" THEN ARITH_TAC;
    EXISTS_TAC `t:C->C` THEN ASM_REWRITE_TAC[IN_FIXED_FIELD; IN_ELIM_THM] THEN
    X_GEN_TAC `x':C` THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!f. f IN (H:(A->bool)->(C->C)->bool) P ==> f IN
      group_carrier(galois_group(k,(W:C ring)) ((j:B->C) o (h:A->B)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "fix" (MP_TAC o SPEC `(H:(A->bool)->(C->C)->bool) P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[ASSUME `(P:A->bool) IN ps`];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN USE_THEN "sgeq" (fun th ->
        SIMP_TAC[GSYM th; INSERT_SUBSET; FIXED_FIELD_SUBSET;
                 ASSUME `(z:C) IN ring_carrier W`]) THEN
      MATCH_MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`]
        GALOIS_FIXED_FIELD_ADJOIN) THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[];
        ASM SET_TAC[];
        X_GEN_TAC `f:C->C` THEN STRIP_TAC THEN
        USE_THEN "h4" (MP_TAC o SPECL [`P:A->bool`; `f:C->C`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`;
                     `W:C ring`; `(H:(A->bool)->(C->C)->bool) P`; `P:A->bool`;
                     `(QW:(A->bool)->C->bool) P`]
        FIXED_FIELD_FROBENIUS_RESIDUE_DEGREE_EQ_1) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[];
          ASM_SIMP_TAC[]; ASM_SIMP_TAC[];
          USE_THEN "h23" (MP_TAC o SPEC `P:A->bool`) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; EXPAND_TAC "frob" THEN SIMP_TAC[]]];
        ALL_TAC] THEN
      USE_THEN "sgeq" (fun th -> SIMP_TAC[GSYM th; FIXED_FIELD_SUBSET])]]);;

(* ------------------------------------------------------------------------- *)
(* Idelic norms and Frobenius maps in towers.                                *)
(* ------------------------------------------------------------------------- *)

(* For abelian Galois extensions m/k and l/k with l inside m along I and l/k *)
(* unramified outside S, the Frobenius map of m/k outside S restricts on l   *)
(* to that of l/k (IDELE_FROBENIUS_OUTSIDE_TOWER):                           *)
(* IDELE_FROBENIUS_OUTSIDE_RESTRICTION with j = I and IDELIC_NORM_I of       *)
(* FLT/second_inequality.ml.                                                 *)

let IDELE_FROBENIUS_OUTSIDE_TOWER = prove
 (`!(k:A ring) (l:B ring) m h S u y.
        number_field k /\ number_field l /\ number_field m /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,m) I /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        galois_extension(k,m) h /\ abelian_group(galois_group(k,m) h) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        u IN group_carrier(unit_group(adele_ring k)) /\ y IN ring_carrier l
        ==> idele_frobenius_outside (k,m) h S u y =
            idele_frobenius_outside (k,l) h S u y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,m) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `m:B ring`; `h:A->B`;
                 `h:A->B`; `I:A->A`; `I:B->B`; `S:(A->bool)->bool`;
                 `S:(A->bool)->bool`; `u:adele`]
    IDELE_FROBENIUS_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier(ring_of_integers k) /\ a IN P} = P:A->bool`
    (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IDELIC_NORM_I THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(u:adele) IN group_carrier(unit_group(adele_ring k))` THEN
    SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]]);;

(* One prime of Artin's crossing. E = (ep) is a field over k inside om     *)
(* with a prime Q of degree one over P outside S, L = j(l)E, and m0, SP    *)
(* are as R5c gives them for L/E. If cp is an adjuster for m0 whose norm c *)
(* to k has art(c) = g0, a generator, then the prime idele pv = N(pi_Q) is *)
(* y c^d with y IN NG(k,l) and art(pv) = g0^d. Indeed z = pi_Q cp^(-d) is  *)
(* an adjuster for m0, and its Frobenius map on L restricts to art(pv      *)
(* c^(-d)) = I on j(l) (IDELE_FROBENIUS_OUTSIDE_RESTRICTION, after         *)
(* shrinking SP to the primes over S), so it is I and z IN NG(E,L) by R5c; *)
(* its norm pv c^(-d) is in NG(k,l) (IDELIC_NORM_NORM_GROUP_TRANSFER of    *)
(* FLT/second_inequality.ml).                                              *)

(* ------------------------------------------------------------------------- *)
(* Composita with a cyclic extension.                                        *)
(* ------------------------------------------------------------------------- *)

(* The compositum of a cyclic extension l/k with a number field e over k,    *)
(* inside a field om, is finite, Galois and cyclic over e                    *)
(* (CYCLIC_EXTENSION_COMPOSITUM): j(l) is finite Galois over k with the      *)
(* group of l/k (GALOIS_EXTENSION_HOMOMORPHIC_IMAGE), and by natural         *)
(* irrationalities (GALOIS_COMPOSITUM) Gal(j(l)e/e) is isomorphic to         *)
(* Gal(j(l)/(j(l) INTER e)), a subgroup of a cyclic group                    *)
(* (GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED, SUBGROUP_OF_CYCLIC_GROUP). *)

let CYCLIC_EXTENSION_COMPOSITUM = prove
 (`!(k:A ring) (l:B ring) (om:C ring) h j e.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        field om /\ ring_homomorphism(l,om) j /\
        e subfield_of om /\ IMAGE (j o h) (ring_carrier k) SUBSET e /\
        number_field(subfield_generated om e)
        ==> number_field
             (subfield_generated om (IMAGE j (ring_carrier l) UNION e)) /\
            ring_homomorphism(k,subfield_generated om e) (j o h) /\
            ring_homomorphism
             (l,subfield_generated om (IMAGE j (ring_carrier l) UNION e)) j /\
            ring_homomorphism
             (subfield_generated om e,
              subfield_generated om (IMAGE j (ring_carrier l) UNION e)) I /\
            finite_extension
             (subfield_generated om e,
              subfield_generated om (IMAGE j (ring_carrier l) UNION e)) I /\
            galois_extension
             (subfield_generated om e,
              subfield_generated om (IMAGE j (ring_carrier l) UNION e)) I /\
            cyclic_group
             (galois_group
               (subfield_generated om e,
                subfield_generated om (IMAGE j (ring_carrier l) UNION e)) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,om) ((j:B->C) o (h:A->B)) /\
    ring_monomorphism(k,om) (j o h) /\ ring_monomorphism(l,om) j /\
    IMAGE j (ring_carrier l) subfield_of om /\
    IMAGE (j o h) (ring_carrier k) SUBSET IMAGE j (ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
     FIELD_IMP_NONTRIVIAL_RING; RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE; IMAGE_o;
     IMAGE_SUBSET; ring_homomorphism];
    ALL_TAC] THEN
  (* j(l) is finite Galois over k with a cyclic group *)
  MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `om:C ring`]
    GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `om:C ring`]
    FINITE_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_TOWER_LAW] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cyclic_group(galois_group
     (k,subfield_generated om (IMAGE (j:B->C) (ring_carrier l)))
     ((j:B->C) o (h:A->B)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[ISOMORPHIC_GROUP_CYCLICITY]; ALL_TAC] THEN
  (* natural irrationalities *)
  MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`; `om:C ring`;
                 `IMAGE (j:B->C) (ring_carrier l)`; `e:C->bool`]
    GALOIS_COMPOSITUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subfield_generated om e,
      subfield_generated om (IMAGE (j:B->C) (ring_carrier l) UNION e)) I`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_FINITE_EXTENSION];
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED; field_extension];
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED; field_extension];
    ALL_TAC] THEN
  (* the group is cyclic *)
  FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
  MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`;
                 `subfield_generated om (IMAGE (j:B->C) (ring_carrier l))`;
                 `IMAGE (j:B->C) (ring_carrier l) INTER e`]
    GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED) THEN
  ASM_SMT_TAC[GALOIS_GROUP_INTERMEDIATE_SUBGROUP;
    SUBFIELD_OF_SUBFIELD_GENERATED_EQ; SUBFIELD_OF_INTER;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; SUBFIELD_GENERATED_IDEMPOT_GEN;
    SUBGROUP_OF_CYCLIC_GROUP]);;

(* Unramifiedness passes to a compositum: if l/k is Galois and l' is         *)
(* generated over k' by the image of l, an element of the inertia group at Q *)
(* in l'/k' restricts to the inertia group of l/k at the prime below Q       *)
(* (GALOIS_GROUP_RESTRICTION_EMBEDDING); if that group is trivial the        *)
(* element is the identity on the image of l and on k', so it is I           *)
(* (NUMBER_FIELD_INERTIA_GROUP_COMPOSITUM, by                                *)
(* GALOIS_GROUP_EQ_ON_GENERATORS).                                           *)

let NUMBER_FIELD_INERTIA_GROUP_COMPOSITUM = prove
 (`!(h:A->B) (h':C->D) (j:A->C) (g:B->D) k l k' l' Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ number_field l' /\
        ring_homomorphism(k',l') h' /\
        ring_homomorphism(k,k') j /\ ring_homomorphism(l,l') g /\
        (!a. a IN ring_carrier k ==> g(h a) = h'(j a)) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE g (ring_carrier l)) = l' /\
        prime_ideal (ring_of_integers l') Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l)
                       {y | y IN ring_carrier(ring_of_integers l) /\
                            g y IN Q}) = {I}
        ==> group_carrier(inertia_group(k',l') h' (ring_of_integers l') Q) =
            {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring) /\ field(l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers l,ring_of_integers l') (g:B->D)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers l)
     {y | y IN ring_carrier(ring_of_integers l) /\ (g:B->D) y IN Q}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_HOMOMORPHIC_PREIMAGE; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k',l') h' (ring_of_integers l') Q) =
    {f | f IN group_carrier(galois_group(k',l') (h':C->D)) /\
         IMAGE f Q = Q /\
         !x. x IN ring_carrier(ring_of_integers l')
             ==> ring_sub l' (f x) x IN Q}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[INERTIA_GROUP; RING_OF_INTEGERS_SUBRING; PRIME_IMP_RING_IDEAL;
     DECOMPOSITION_GROUP_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k,l) h (ring_of_integers l)
      {y | y IN ring_carrier(ring_of_integers l) /\ (g:B->D) y IN Q}) =
    {f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
         IMAGE f {y | y IN ring_carrier(ring_of_integers l) /\ g y IN Q} =
         {y | y IN ring_carrier(ring_of_integers l) /\ g y IN Q} /\
         !x. x IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (f x) x IN
                 {y | y IN ring_carrier(ring_of_integers l) /\ g y IN Q}}`
  MP_TAC THENL
   [ASM_SMT_TAC[INERTIA_GROUP; RING_OF_INTEGERS_SUBRING;
     DECOMPOSITION_GROUP_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "Il" o SYM) THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(D->D)->B->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "res")
     (K ALL_TAC)))) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `s:D->D` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
   [STRIP_TAC;
    DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[IMAGE_I; I_THM; GROUP_ID;
      GALOIS_GROUP; RING_OF_INTEGERS; RING_SUB_REFL; IN_RING_IDEAL_0;
        PRIME_IMP_RING_IDEAL]] THEN
  (* the restriction t of s is in the inertia group of l/k, hence I *)
  ABBREV_TAC `t = (r:(D->D)->B->B) s` THEN
  SUBGOAL_THEN `t IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(l:B ring) ==> (s:D->D)((g:B->D) y) = g((t:B->B) y)`
  (LABEL_TAC "st") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers l)
        ==> ring_sub l (t x) x IN
            {y | y IN ring_carrier(ring_of_integers l) /\ (g:B->D) y IN Q}`
  (LABEL_TAC "sub") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `(t:B->B) x IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B->B`]
        GALOIS_GROUP_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUB; RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN `x IN ring_carrier(l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:B->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `g:B->D`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "st" (fun th ->
      SIMP_TAC[GSYM th; ASSUME `(x:B) IN ring_carrier l`]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `ring_homomorphism(ring_of_integers l,ring_of_integers l') (g:B->D)` THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `t = (I:B->B)` ASSUME_TAC THENL
   [USE_THEN "Il" (fun th -> ONCE_REWRITE_TAC[GSYM IN_SING] THEN
      REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (fun th -> REWRITE_TAC[REWRITE_RULE[IN_ELIM_THM] th]) THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(ring_of_integers l)
          ==> (t:B->B) y IN ring_carrier(ring_of_integers l) /\
              inverse t y IN ring_carrier(ring_of_integers l) /\
              y IN ring_carrier l /\ t y IN ring_carrier l /\
              inverse t y IN ring_carrier l`
    (LABEL_TAC "cars") THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B->B`]
        GALOIS_GROUP_RING_OF_INTEGERS) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `inverse(t:B->B)`]
        GALOIS_GROUP_RING_OF_INTEGERS) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
      MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    USE_THEN "cars" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(y:B) IN ring_carrier(ring_of_integers l)`))) THENL
     [SUBGOAL_THEN
       `(t:B->B) y = ring_add l (ring_sub l (t y) y) y`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        RING_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_add l (ring_sub l ((t:B->B) y) y) y IN
        {y | y IN ring_carrier(ring_of_integers l) /\ (g:B->D) y IN Q}`
      MP_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`;
        `{y | y IN ring_carrier(ring_of_integers l) /\ (g:B->D) y IN Q}`;
        `ring_sub l ((t:B->B) y) y`; `y:B`]
        IN_RING_IDEAL_ADD) THEN
      ASM_SMT_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    EXISTS_TAC `inverse (t:B->B) y` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `inverse (t:B->B) y =
      ring_sub l y (ring_sub l (t(inverse t y)) (inverse t y))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l y (ring_sub l ((t:B->B)(inverse t y)) (inverse t y)) IN
      {y | y IN ring_carrier(ring_of_integers l) /\ (g:B->D) y IN Q}`
    MP_TAC THENL [ALL_TAC; SIMP_TAC[IN_ELIM_THM]] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`;
      `{y | y IN ring_carrier(ring_of_integers l) /\ (g:B->D) y IN Q}`;
      `y:B`; `ring_sub l ((t:B->B)(inverse t y)) (inverse t y)`]
      IN_RING_IDEAL_SUB) THEN
    ASM_SMT_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  (* so s is trivial on the image of l and on k' *)
  MATCH_MP_TAC(ISPECL [`h':C->D`; `s:D->D`; `I:D->D`; `k':C ring`;
                       `l':D ring`; `IMAGE (g:B->D) (ring_carrier l)`]
    GALOIS_GROUP_EQ_ON_GENERATORS) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; I_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `galois_group(k',l') (h':C->D)` GROUP_ID) THEN
    REWRITE_TAC[GALOIS_GROUP];
    USE_THEN "st" (fun th -> ASM_SIMP_TAC[I_THM])]);;

(* So the compositum of l/k, unramified outside S, with a field e over k is  *)
(* unramified over e outside any set containing the primes of e over S       *)
(* (UNRAMIFIED_COMPOSITUM_OUTSIDE, by NUMBER_FIELD_PRIME_IDEAL_CONTRACTION). *)

let UNRAMIFIED_COMPOSITUM_OUTSIDE = prove
 (`!(k:A ring) (l:B ring) (om:C ring) h j S e SE.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        field om /\ ring_homomorphism(l,om) j /\
        e subfield_of om /\ IMAGE (j o h) (ring_carrier k) SUBSET e /\
        number_field(subfield_generated om e) /\
        (!Q'. prime_ideal (ring_of_integers(subfield_generated om e)) Q' /\
              ~(Q' = {ring_0(subfield_generated om e)}) /\
              {a | a IN ring_carrier(ring_of_integers k) /\ (j o h) a IN Q'}
              IN S
              ==> Q' IN SE)
        ==> !P Q. prime_ideal (ring_of_integers(subfield_generated om e)) P /\
                  ~(P = {ring_0(subfield_generated om e)}) /\ ~(P IN SE) /\
                  prime_ideal (ring_of_integers(subfield_generated om
                                (IMAGE j (ring_carrier l) UNION e))) Q /\
                  IMAGE I P SUBSET Q
                  ==> group_carrier
                       (inertia_group
                        (subfield_generated om e,
                         subfield_generated om
                          (IMAGE j (ring_carrier l) UNION e)) I
                        (ring_of_integers(subfield_generated om
                          (IMAGE j (ring_carrier l) UNION e))) Q) = {I}`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `E = subfield_generated om (e:C->bool)` THEN
  ABBREV_TAC
   `L = subfield_generated om (IMAGE (j:B->C) (ring_carrier l) UNION e)` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL CYCLIC_EXTENSION_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* Q is nonzero, so its contractions are nonzero primes *)
  SUBGOAL_THEN `~(Q = {ring_0(ring_of_integers(L:C ring))})` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `E:C ring`; `L:C ring`; `P:C->bool`;
                   `Q:C->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `L:C ring`; `j:B->C`; `Q:C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `E:C ring`; `(j:B->C) o (h:A->B)`; `P:C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_INERTIA_GROUP_COMPOSITUM THEN
  MAP_EVERY EXISTS_TAC
   [`h:A->B`; `(j:B->C) o (h:A->B)`; `j:B->C`; `k:A ring`; `l:B ring`] THEN
  ASM_REWRITE_TAC[o_THM; I_THM; IMAGE_I] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; UNION_COMM;
     SUBFIELD_GENERATED_IDEMPOT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC
     `{a | a IN ring_carrier(ring_of_integers k) /\
           ((j:B->C) o (h:A->B)) a IN P}` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(SPEC_ALL RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
        ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
        ASM_SMT_TAC[IMAGE_I; o_THM]]]]);;

(* In an extension F of k there are only finitely many nonzero primes over a *)
(* finite set S of nonzero primes of k or containing a given integer n > 0   *)
(* (NUMBER_FIELD_FINITE_PRIMES_OVER, by                                      *)
(* DEDEKIND_FINITE_MAXIMAL_IDEALS_ABOVE).                                    *)

let NUMBER_FIELD_FINITE_PRIMES_OVER = prove
 (`!(k:A ring) (kf:C ring) f S n.
        number_field k /\ number_field kf /\ ring_homomorphism(k,kf) f /\
        FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        ~(n = 0)
        ==> FINITE {Q | prime_ideal (ring_of_integers kf) Q /\
                        ~(Q = {ring_0 kf}) /\
                        ({a | a IN ring_carrier(ring_of_integers k) /\
                              f a IN Q} IN S \/
                         ring_of_num kf n IN Q)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(kf:C ring) /\ ring_char kf = 0 /\
    dedekind_domain(ring_of_integers kf) /\
    ring_monomorphism(k,kf) (f:A->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; DEDEKIND_RING_OF_INTEGERS; number_field;
     FIELD_RING_HOMOMORPHISM_MONOMORPHISM; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS {{Q | maximal_ideal (ring_of_integers kf) Q /\
                 ideal_generated (ring_of_integers kf) (IMAGE (f:A->C) P)
                 SUBSET Q} | P IN S} UNION
    {Q | maximal_ideal (ring_of_integers kf) Q /\
         ideal_generated (ring_of_integers kf) {ring_of_num kf n} SUBSET Q}`
  THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FINITE_IMAGE;
        FORALL_IN_IMAGE] THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC DEDEKIND_FINITE_MAXIMAL_IDEALS_ABOVE THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `?a:A. a IN P /\ ~(a = ring_0 k)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(f:A->C) a IN {ring_0(ring_of_integers kf)}` MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        MP_TAC(ISPECL [`k:A ring`; `kf:C ring`; `f:A->C`]
          RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
        ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        REWRITE_TAC[IN_SING; RING_OF_INTEGERS] THEN
        ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_INTEGERS_SUBSET;
                      SUBSET; PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET]];
      ASM_SMT_TAC[DEDEKIND_FINITE_MAXIMAL_IDEALS_ABOVE;
        RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0; RING_OF_INTEGERS;
        RING_OF_NUM_EQ_0; DIVIDES_ZERO; RING_OF_NUM]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_UNIONS] THEN
  X_GEN_TAC `Q:C->bool` THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    EXISTS_TAC
     `{Q' | maximal_ideal (ring_of_integers kf) Q' /\
            ideal_generated (ring_of_integers kf)
             (IMAGE (f:A->C)
               {a | a IN ring_carrier(ring_of_integers k) /\ f a IN Q})
            SUBSET Q'}` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM];
    DISJ2_TAC] THEN
  (CONJ_TAC THENL
    [ASM_SIMP_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL; RING_OF_INTEGERS];
     REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
     ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN ASM SET_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The kernel in cyclotomic subextensions (R5c).                             *)
(* ------------------------------------------------------------------------- *)

(* Subgroups n SUBSET h of an abelian group with the same finite index are   *)
(* equal (ABELIAN_SUBGROUP_EQ_INDEX, by ABELIAN_QUOTIENT_INDEX_TOWER).       *)

let ABELIAN_SUBGROUP_EQ_INDEX = prove
 (`!G n h:A->bool.
        abelian_group G /\ n subgroup_of G /\ h subgroup_of G /\ n SUBSET h /\
        FINITE(group_carrier(quotient_group G n)) /\
        CARD(group_carrier(quotient_group G n)) =
        CARD(group_carrier(quotient_group G h))
        ==> n = h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABELIAN_QUOTIENT_INDEX_TOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CARD(IMAGE (right_coset G n) (h:A->bool)) = 1` ASSUME_TAC THENL
   [ASM_SMT_TAC[EQ_MULT_LCANCEL; CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (right_coset G n) (h:A->bool)` CARD_LE_1) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:A->bool`) THEN
  SUBGOAL_THEN `!x:A. x IN h ==> right_coset G n x = n` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `right_coset G n (x:A) = c /\ right_coset G n (group_id G) = c`
    MP_TAC THENL
     [UNDISCH_TAC `IMAGE (right_coset G n) (h:A->bool) SUBSET {c}` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_SING; IN_SUBGROUP_ID];
      ASM_SIMP_TAC[RIGHT_COSET_ID; SUBGROUP_OF_IMP_SUBSET] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBGROUP_OF_IMP_SUBSET]);;

(* R4 over a base: for c = k(z), z of order n, the Frobenius map outside the *)
(* primes over n kills the principal ideles of k that are adjusters for (n)  *)
(* over 1 (CYCLOTOMIC_EXTENSION_IDELE_FROBENIUS_ADJUSTER).                   *)
(* IDELE_FROBENIUS_OUTSIDE_RESTRICTION for the base change of Q0(z)/Q0 along *)
(* Q0 -> k reduces it to R4 for the idelic norm (IDELE_ADJUSTER_IDELIC_NORM, *)
(* IDELIC_NORM_ADELE_MAP), after shrinking S to the contraction set          *)
(* (IDELE_FROBENIUS_OUTSIDE_SUPERSET).                                       *)

let CYCLOTOMIC_EXTENSION_IDELE_FROBENIUS_ADJUSTER = prove
 (`!(k:A ring) (c:A ring) z n y.
        number_field k /\ number_field c /\ ring_homomorphism(k,c) I /\
        z IN ring_carrier c /\ ring_order c z = n /\ ~(n = 0) /\
        subfield_generated c (z INSERT ring_carrier k) = c /\
        y IN ring_carrier k /\
        idele_adjuster k
         (ideal_generated (ring_of_integers k) {ring_of_num k n})
         (adele_map k y) (ring_1 k)
        ==> idele_frobenius_outside (k,c) I
              {P | prime_ideal (ring_of_integers k) P /\
                   ring_of_num k n IN P}
              (adele_map k y) = I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(c:A ring) /\ ring_char k = 0 /\
    ring_char c = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num c n:A = ring_of_num k n` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; I_THM];
    ALL_TAC] THEN
  (* the cyclotomic field K = Q0(z) inside c *)
  SUBGOAL_THEN
   `number_field(subfield_generated c {z:A}) /\
    z IN ring_carrier(subfield_generated c {z}) /\
    ring_order (subfield_generated c {z}) z = n /\
    subfield_generated (subfield_generated c {z}) {z} =
    subfield_generated c {z} /\
    ring_homomorphism(subfield_generated c {z},c) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
     RING_HOMOMORPHISM_SUBFIELD_INCLUSION; RING_ORDER_SUBFIELD_GENERATED;
     SUBFIELD_GENERATED_INC_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated (c:A ring) {}) /\
    ring_homomorphism(subfield_generated c {},
                      subfield_generated c {z}) (I:A->A) /\
    galois_extension(subfield_generated c {},
                     subfield_generated c {z}) (I:A->A) /\
    abelian_group(galois_group(subfield_generated c {},
                               subfield_generated c {z}) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED;
      NUMBER_FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
      CYCLOTOMIC_FIELD_GALOIS_EXTENSION; CYCLOTOMIC_FIELD_GALOIS_GROUP_ABELIAN];
    ALL_TAC] THEN
  (* the prime field lies in k *)
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated c {},k) (I:A->A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_carrier(subfield_generated (c:A ring) {}) SUBSET
      ring_carrier k`
    MP_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_GENERATED_MINIMAL;
       RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE; IMAGE_I];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_homomorphism(k,c) (I:A->A)` THEN
    REWRITE_TAC[ring_homomorphism; I_THM; IMAGE_I;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* c/k is abelian *)
  SUBGOAL_THEN
   `galois_extension(k,c) (I:A->A) /\
    abelian_group(galois_group(k,c) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `c:A ring`; `z:A`; `n:num`]
      CYCLOTOMIC_EXTENSION_ABELIAN) THEN
    ASM_SMT_TAC[IMAGE_I; field_extension; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
      FIELD_IMP_NONTRIVIAL_RING; RING_POW_RING_ORDER];
    ALL_TAC] THEN
  (* Q0(z)/Q0 is unramified outside n *)
  SUBGOAL_THEN
   `!P Q. prime_ideal
           (ring_of_integers(subfield_generated (c:A ring) {})) P /\
          ~(P = {ring_0(subfield_generated c {})}) /\
          ~(P IN {P | prime_ideal
                       (ring_of_integers(subfield_generated c {}))
                       P /\
                      ring_of_num (subfield_generated c {}) n IN
                      P}) /\
          prime_ideal (ring_of_integers(subfield_generated c {z})) Q /\
          IMAGE I P SUBSET Q
          ==> group_carrier(inertia_group(subfield_generated c {},
                                          subfield_generated c {z}) I
                             (ring_of_integers(subfield_generated c {z}))
                             Q) = {I}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(ring_of_num (subfield_generated (c:A ring) {}) n IN P)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NUMBER_FIELD_KUMMER_INERTIA_GROUP THEN
    MAP_EVERY EXISTS_TAC [`{z:A}`; `n:num`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_GENERATED; RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING];
      EXISTS_TAC `ring_1(subfield_generated (c:A ring) {})` THEN
      ASM_SMT_TAC[RING_1; I_THM; NUMBER_FIELD_VALUATION_1;
        FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED; RING_POW_RING_ORDER];
      REWRITE_TAC[IMAGE_I; SUBFIELD_GENERATED_SUPERSET] THEN
      ASM_SMT_TAC[SUBFIELD_GENERATED_MONO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (y:A))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [idele_adjuster]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* shrink the set to the contraction set *)
  SUBGOAL_THEN
   `idele_frobenius_outside (k,c) I
      {P | prime_ideal (ring_of_integers k) P /\ ring_of_num k n IN P}
      (adele_map k (y:A)) =
    idele_frobenius_outside (k,c) I
      {P | prime_ideal (ring_of_integers k) P /\
           {a | a IN ring_carrier
                       (ring_of_integers(subfield_generated c {})) /\
                I a IN P} IN
           {P | prime_ideal
                 (ring_of_integers(subfield_generated (c:A ring) {})) P /\
                ring_of_num (subfield_generated c {}) n IN P}}
      (adele_map k y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_SUPERSET THEN
    REWRITE_TAC[IN_ELIM_THM; I_THM; RING_OF_NUM_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[idele_adjuster; IDEAL_GENERATED_MINIMAL; SING_SUBSET;
      PRIME_IMP_RING_IDEAL; IDELE_ADJUSTER_DIV_ONE];
    ALL_TAC] THEN
  (* R1d for the base change of Q0(z)/Q0 along Q0 -> k *)
  MP_TAC(ISPECL
   [`subfield_generated (c:A ring) {}`; `subfield_generated c {z:A}`;
    `k:A ring`; `c:A ring`; `I:A->A`; `I:A->A`; `I:A->A`; `I:A->A`;
    `{P | prime_ideal
           (ring_of_integers(subfield_generated (c:A ring) {})) P /\
          ring_of_num (subfield_generated c {}) n IN P}`;
    `{P | prime_ideal (ring_of_integers k) P /\
          {a | a IN ring_carrier
                      (ring_of_integers(subfield_generated c {})) /\
               I a IN P} IN
          {P | prime_ideal
                (ring_of_integers(subfield_generated (c:A ring) {})) P /\
               ring_of_num (subfield_generated c {}) n IN P}}`;
    `adele_map k (y:A)`]
   IDELE_FROBENIUS_OUTSIDE_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; UNIT_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDELIC_NORM_ADELE_MAP] THEN
  (* R4 for the norm *)
  MP_TAC(ISPECL [`subfield_generated c {z:A}`; `z:A`; `n:num`;
                 `algebra_norm (subfield_generated c {},k) I (y:A)`]
    CYCLOTOMIC_FIELD_IDELE_FROBENIUS_ADJUSTER) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; IDELE_ADJUSTER_IDELIC_NORM;
     IDELIC_NORM_ADELE_MAP; ALGEBRA_NORM_1; RING_IDEAL_IDEAL_GENERATED;
     IDEAL_GENERATED_IMAGE_IDEAL_GENERATED; RING_HOMOMORPHISM_RING_OF_INTEGERS;
     SING_SUBSET; RING_OF_NUM; RING_OF_INTEGERS; IMAGE_I;
     RING_OF_NUM_SUBFIELD_GENERATED];
    DISCH_THEN SUBST1_TAC] THEN
  (* the Frobenius map of c/k is trivial on z, hence trivial *)
  SUBGOAL_THEN
   `!S x. x IN group_carrier(unit_group(adele_ring k))
          ==> idele_frobenius_outside (k,c) I S x IN
              group_carrier(galois_group(k,c) (I:A->A))`
  (LABEL_TAC "gal") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A ring`; `I:A->A`; `S:(A->bool)->bool`]
      IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
  MAP_EVERY EXISTS_TAC [`I:A->A`; `k:A ring`; `c:A ring`; `{z:A}`] THEN
  REWRITE_TAC[IMAGE_I; IN_SING; FORALL_UNWIND_THM2] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[SET_RULE `s UNION {z:A} = z INSERT s`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    MP_TAC(ISPEC `galois_group(k,c) (I:A->A)` GROUP_ID) THEN
    REWRITE_TAC[GALOIS_GROUP];
    ASM_SIMP_TAC[I_THM]]);;

(* R5c, as in the file header (CYCLOTOMIC_SUBEXTENSION_KERNEL_NORMS).        *)

let CYCLOTOMIC_SUBEXTENSION_KERNEL_NORMS = prove
 (`!(k:A ring) (l:A ring) (c:A ring) z n S.
        number_field k /\ number_field l /\ number_field c /\
        ring_homomorphism(k,l) I /\ ring_homomorphism(l,c) I /\
        galois_extension(k,l) I /\ cyclic_group(galois_group(k,l) I) /\
        z IN ring_carrier c /\ ring_order c z = n /\ ~(n = 0) /\
        subfield_generated c (z INSERT ring_carrier k) = c /\
        FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k n IN P
             ==> P IN S) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE I P SUBSET Q
               ==> group_carrier(inertia_group(k,l) I (ring_of_integers l) Q) =
                   {I})
        ==> ?m0. ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
                 (!P. P IN S ==> m0 SUBSET P) /\
                 (!P. prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ m0 SUBSET P
                      ==> P IN S) /\
                 !x. idele_adjuster k m0 x (ring_1 k) /\
                     idele_frobenius_outside (k,l) I S x = I
                     ==> x IN group_setmul (unit_group(adele_ring k))
                               (principal_ideles k)
                               (IMAGE (idelic_norm (k,l) I)
                                 (group_carrier(unit_group(adele_ring l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(c:A ring) /\ ring_char k = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,c) (I:A->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(galois_group(k,l) (I:A->A))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(k,c) (I:A->A) /\
    abelian_group(galois_group(k,c) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `c:A ring`; `z:A`; `n:num`]
      CYCLOTOMIC_EXTENSION_ABELIAN) THEN
    ASM_SMT_TAC[IMAGE_I; field_extension; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
      FIELD_IMP_NONTRIVIAL_RING; RING_POW_RING_ORDER];
    ALL_TAC] THEN
  (* the modulus m0 = mS (n), supported exactly on S *)
  MP_TAC(ISPECL [`k:A ring`; `1`; `S:(A->bool)->bool`]
    ADMISSIBLE_MODULUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mS:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  ABBREV_TAC
   `nI = ideal_generated (ring_of_integers k) {ring_of_num k n:A}` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k) (nI:A->bool) /\ ~(nI = {ring_0 k}) /\
    ring_of_num k n IN nI`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS; RING_IDEAL_IDEAL_GENERATED;
     IDEAL_GENERATED_EQ_0; RING_OF_NUM_EQ_0; DIVIDES_ZERO; IDEAL_GENERATED_INC;
     SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  EXISTS_TAC `ideal_prod (ring_of_integers k) mS (nI:A->bool)` THEN
  ABBREV_TAC `m0 = ideal_prod (ring_of_integers k) mS (nI:A->bool)` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k) (m0:A->bool) /\ ~(m0 = {ring_0 k}) /\
    m0 SUBSET nI /\ (!P. P IN S ==> m0 SUBSET P) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         m0 SUBSET P
         ==> P IN S)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IDEAL_PROD; RING_IDEAL_IMP_SUBSET; IDEAL_PROD_EQ_ZERO;
     INTEGRAL_DOMAIN_RING_OF_INTEGERS; RING_OF_INTEGERS; IDEAL_PROD_SUBSET_RIGHT;
     IDEAL_PROD_SUBSET_PRIME_IDEAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `NG = group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k:A ring,l:A ring) I)
                 (group_carrier(unit_group(adele_ring l))))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m0:A->bool`] IDELE_ADJUSTER_ONE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = {x | idele_adjuster (k:A ring) m0 x (ring_1 k)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!x. idele_adjuster (k:A ring) m0 x (ring_1 k) <=> x IN J`
  (LABEL_TAC "adjJ") THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN J /\ x IN NG} =
    {x | x IN J /\
         idele_frobenius_outside (k,l) I S x =
         group_id(galois_group(k:A ring,l:A ring) I)}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; GALOIS_GROUP] THEN
    USE_THEN "adjJ" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]] THEN
  (* both have index [l:k] in J, and the first is inside the second *)
  MATCH_MP_TAC ABELIAN_SUBGROUP_EQ_INDEX THEN
  EXISTS_TAC
   `subgroup_generated (unit_group(adele_ring(k:A ring))) (J:adele->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `m0:A->bool`]
    IDELE_ADJUSTER_NORM_INDEX) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `S:(A->bool)->bool`;
                 `m0:A->bool`] IDELE_ADJUSTER_FROBENIUS_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP];
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
      CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      SET_RULE `{x:B | x IN s /\ x IN t} = s INTER t`; INTER_SUBSET] THEN
    ASM_SMT_TAC[SUBGROUP_OF_INTER; IDELE_NORM_GROUP_SUBGROUP];
    SUBGOAL_THEN
     `{x | x IN J /\
           idele_frobenius_outside (k,l) I S x =
           group_id(galois_group(k:A ring,l:A ring) I)} =
      group_kernel (subgroup_generated (unit_group(adele_ring k)) J,
                    galois_group(k,l) I)
                   (idele_frobenius_outside (k,l) I S)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_kernel; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_SMT_TAC[SUBGROUP_GROUP_KERNEL;
        GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
        IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM]];
    ALL_TAC] THEN
  (* J INTER NG is in the kernel: R6b(i), R1c and the principal part *)
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:adele` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `m0:A->bool`]
    IDELE_ADJUSTER_NORM_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:adele` o REWRITE_RULE[EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; group_setmul] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:adele` (X_CHOOSE_THEN
   `q:adele` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `p IN group_carrier(unit_group(adele_ring (k:A ring))) /\
    q IN group_carrier(unit_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `S:(A->bool)->bool`]
    IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[group_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:adele`; `q:adele`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `idele_frobenius_outside (k,l) I S q =
    group_id(galois_group(k:A ring,l:A ring) I)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_frobenius_outside (k,l) I S p =
    group_id(galois_group(k:A ring,l:A ring) I)`
  SUBST1_TAC THENL
   [ALL_TAC; MATCH_MP_TAC GROUP_MUL_LID THEN REWRITE_TAC[GROUP_ID]] THEN
  (* the principal part: tower, superset, R4 over k *)
  UNDISCH_TAC `(p:adele) IN principal_ideles k` THEN
  REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)) THEN
  REWRITE_TAC[GALOIS_GROUP] THEN
  MATCH_MP_TAC PERMUTES_EQ THEN EXISTS_TAC `ring_carrier(l:A ring)` THEN
  REWRITE_TAC[PERMUTES_I; I_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_PERMUTES THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `k:A ring`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `S:(A->bool)->bool`]
      IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `c:A ring`; `I:A->A`;
                 `S:(A->bool)->bool`; `adele_map k (y:A)`; `w:A`]
    IDELE_FROBENIUS_OUTSIDE_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `idele_frobenius_outside (k,c) I S (adele_map k (y:A)) = I`
   (fun th -> REWRITE_TAC[th; I_THM]) THEN
  SUBGOAL_THEN `idele_adjuster k m0 (adele_map k (y:A)) (ring_1 k)`
  ASSUME_TAC THENL
   [USE_THEN "adjJ" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `idele_frobenius_outside (k,c) I
      {P | prime_ideal (ring_of_integers k) P /\ ring_of_num k n IN P}
      (adele_map k (y:A))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IDELE_FROBENIUS_OUTSIDE_SUPERSET; idele_adjuster;
     IDELE_ADJUSTER_DIV_ONE];
    ASM_SIMP_TAC[CYCLOTOMIC_EXTENSION_IDELE_FROBENIUS_ADJUSTER;
      RING_UNIT_IN_CARRIER; IDELE_ADJUSTER_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* Artin's crossing argument and the kernel of the Frobenius map (R5).       *)
(* ------------------------------------------------------------------------- *)

(* The assembly step: if for each P in a finite set ps of primes outside S a *)
(* prime idele pi_P is y_P c^(d_P) with y_P IN NG and art(pi_P) = g0^(d_P),  *)
(* then every adjuster x for an admissible m whose support outside S lies in *)
(* ps is y c^e with y IN NG and art(x) = g0^e                                *)
(* (IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE_REDUCTION). By induction on the sum  *)
(* of the |v_P(x)| over ps: multiply x by pi_P^(-1) or pi_P at a P with      *)
(* v_P(x) > 0 or < 0; when all are 0, x is a unit outside S and so a norm    *)
(* (IDELIC_NORM_ADMISSIBLE_UNITS, IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM).      *)

let IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE_REDUCTION = prove
 (`!k:A ring l:B ring h S m ps c g0.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        ~(m = {ring_0 k}) /\
        (!P. P IN S
             ==> m SUBSET P /\
                 !q. prime q /\ ring_of_num k q IN P
                     ==> 1 + (index q (extension_degree(k,l) h) + 1) *
                             ideal_valuation (ring_of_integers k) P
                              (ideal_generated (ring_of_integers k)
                                {ring_of_num k q})
                         <= ideal_valuation (ring_of_integers k) P m) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             m SUBSET P
             ==> P IN S) /\
        c IN group_carrier(unit_group(adele_ring k)) /\
        g0 IN group_carrier(galois_group(k,l) h) /\
        FINITE ps /\
        (!P. P IN ps
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(P IN S) /\
                 ?pv d y.
                   pv IN group_carrier(unit_group(adele_ring k)) /\
                   FST pv = ring_1(infinite_adele_ring k) /\
                   (!Q. prime_ideal (ring_of_integers k) Q /\
                        ~(Q = {ring_0 k}) /\ ~(Q = P)
                        ==> SND pv Q =
                            ring_1(fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) Q))) /\
                   finite_adele_valuation (ring_of_integers k) P (SND pv) =
                   &1 /\
                   idele_frobenius_outside (k,l) h S pv =
                   group_zpow (galois_group(k,l) h) g0 d /\
                   y IN group_setmul (unit_group(adele_ring k))
                         (principal_ideles k)
                         (IMAGE (idelic_norm (k,l) h)
                           (group_carrier(unit_group(adele_ring l)))) /\
                   pv = group_mul (unit_group(adele_ring k)) y
                         (group_zpow (unit_group(adele_ring k)) c d))
        ==> !x. idele_adjuster k m x (ring_1 k) /\
                (!P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN S) /\
                     ~(finite_adele_valuation (ring_of_integers k) P (SND x) =
                       &0)
                     ==> P IN ps)
                ==> ?e y. y IN group_setmul (unit_group(adele_ring k))
                                (principal_ideles k)
                                (IMAGE (idelic_norm (k,l) h)
                                  (group_carrier(unit_group(adele_ring l)))) /\
                          x = group_mul (unit_group(adele_ring k)) y
                               (group_zpow (unit_group(adele_ring k)) c e) /\
                          idele_frobenius_outside (k,l) h S x =
                          group_zpow (galois_group(k,l) h) g0 e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* group facts, before the abbreviations *)
  SUBGOAL_THEN
   `abelian_group(unit_group(adele_ring(k:A ring))) /\
    group_setmul (unit_group(adele_ring k)) (principal_ideles k)
     (IMAGE (idelic_norm (k:A ring,l:B ring) h)
       (group_carrier(unit_group(adele_ring l)))) subgroup_of
    unit_group(adele_ring k) /\
    {x | idele_adjuster k m x (ring_1 k)} subgroup_of
    unit_group(adele_ring k) /\
    group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
     (idele_frobenius_outside (k,l) h S)`
  (CONJUNCTS_THEN2 (LABEL_TAC "Uab") (CONJUNCTS_THEN2 (LABEL_TAC "NGs")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "arth")))) THENL
   [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; IDELE_ADJUSTER_ONE_SUBGROUP;
                 IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM;
                 IDELE_NORM_GROUP_SUBGROUP];
    ALL_TAC] THEN
  ABBREV_TAC `U = unit_group(adele_ring(k:A ring))` THEN
  POP_ASSUM(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq) THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) h` THEN
  POP_ASSUM(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq) THEN
  ABBREV_TAC
   `NG = group_setmul U (principal_ideles k)
          (IMAGE (idelic_norm (k:A ring,l:B ring) h)
                 (group_carrier(unit_group(adele_ring l))))` THEN
  POP_ASSUM(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq) THEN
  ABBREV_TAC `art = idele_frobenius_outside (k:A ring,l:B ring) h S` THEN
  POP_ASSUM(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq) THEN
  USE_THEN "arth"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `!x:adele. x IN group_carrier U <=> ring_unit (adele_ring k) x`
  (LABEL_TAC "unit") THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:adele P.
        x IN group_carrier U /\ y IN group_carrier U /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P
             (SND(group_mul U x y)) =
            finite_adele_valuation (ring_of_integers k) P (SND x) +
            finite_adele_valuation (ring_of_integers k) P (SND y) /\
            finite_adele_valuation (ring_of_integers k) P
             (SND(group_inv U y)) =
            --(finite_adele_valuation (ring_of_integers k) P (SND y))`
  (LABEL_TAC "val") THENL
   [REPEAT GEN_TAC THEN USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN EXPAND_TAC "U" THEN REWRITE_TAC[UNIT_GROUP] THEN
    MATCH_MP_TAC IDELE_FINITE_VALUATION_MUL_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the prime ideles *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> t = `ps:(A->bool)->bool`)) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "group_zpow"
                             with Failure _ -> false)) (concl th))) THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV
    [RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `pv:(A->bool)->adele`
   (X_CHOOSE_THEN `d:(A->bool)->int` (X_CHOOSE_THEN `yp:(A->bool)->adele`
    (LABEL_TAC "pv")))) THEN
  SUBGOAL_THEN
   `!P. P IN ps
        ==> (pv:(A->bool)->adele) P IN
            {x | idele_adjuster k m x (ring_1 k)} /\
            (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                 ==> finite_adele_valuation (ring_of_integers k) Q
                      (SND(pv P)) =
                     if Q = P then &1 else &0)`
  (LABEL_TAC "pi2") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pv" (fun th -> MAP_EVERY ASSUME_TAC
      (filter (fun c -> not(is_eq(concl c) && lhs(concl c) =
        `(pv:(A->bool)->adele) P`))
        (CONJUNCTS(MATCH_MP th (ASSUME `(P:A->bool) IN ps`))))) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_IDELE_ADJUSTER_ONE];
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[finite_adele_valuation] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC DEDEKIND_VALUATION_1 THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:A->bool`]
        DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   field_of_fractions]];
    ALL_TAC] THEN
  (* induction on the sum of |v_P(x)| over ps *)
  SUBGOAL_THEN
   `!N (x:adele).
          idele_adjuster (k:A ring) m x (ring_1 k) /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               ~(finite_adele_valuation (ring_of_integers k) P (SND x) = &0)
               ==> P IN ps) /\
          nsum ps (\P. num_of_int(abs(finite_adele_valuation
                        (ring_of_integers k) P (SND x)))) <= N
          ==> ?e y. y IN NG /\ x = group_mul U y (group_zpow U c e) /\
                    (art:adele->B->B)
                    x = group_zpow (G:(B->B)group) g0 e`
  (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
             EXISTS_TAC `nsum ps (\P. num_of_int(abs(finite_adele_valuation
                        (ring_of_integers k) P (SND(x:adele)))))` THEN
             ASM_REWRITE_TAC[LE_REFL]) THEN
  INDUCT_TAC THENL
   [(* all valuations outside S vanish: x is a norm *)
    X_GEN_TAC `x:adele` THEN
    REWRITE_TAC[LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN S)
          ==> finite_adele_valuation (ring_of_integers k) P
               (SND(x:adele)) = &0` ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `(P:A->bool) IN ps` THENL
       [UNDISCH_TAC `nsum ps (\P. num_of_int(abs(finite_adele_valuation
                       (ring_of_integers k) P (SND(x:adele))))) = 0`
        THEN ASM_SIMP_TAC[NSUM_EQ_0_IFF] THEN
        DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
        SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> t = `ps:(A->bool)->bool`)) (concl th) &&
          can (find_term (fun t -> t = `x:adele`)) (concl th)))
        THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `x:adele`] THEN
    SUBGOAL_THEN
     `x IN IMAGE (idelic_norm (k:A ring,l:B ring) h)
                 (group_carrier(unit_group(adele_ring l)))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC IDELIC_NORM_ADMISSIBLE_UNITS THEN
      MAP_EVERY EXISTS_TAC [`S:(A->bool)->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_ZPOW_0] THEN
    SUBGOAL_THEN `(x:adele) IN group_carrier U` ASSUME_TAC THENL
     [USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `idele_adjuster k m (x:adele) (ring_1 k)` THEN
      SIMP_TAC[idele_adjuster]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN CONJ_TAC THENL
     [EXPAND_TAC "NG" THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      ASM_SMT_TAC[GROUP_MUL_LID; PRINCIPAL_IDELES_SUBGROUP; IN_SUBGROUP_ID];
      UNDISCH_TAC
       `x IN IMAGE (idelic_norm (k:A ring,l:B ring) h)
                   (group_carrier(unit_group(adele_ring l)))` THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:adele_b` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "art" THEN
      ASM_SIMP_TAC[IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM]];
    ALL_TAC] THEN
  (* the step: remove one factor of a prime idele *)
  X_GEN_TAC `x:adele` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `nsum ps (\P. num_of_int(abs(finite_adele_valuation (ring_of_integers k) P
      (SND(x:adele))))) <= N`
  THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?P. P IN ps /\
        ~(finite_adele_valuation (ring_of_integers k) P
           (SND(x:adele)) = &0)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
      [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    UNDISCH_TAC
     `~(nsum ps (\P. num_of_int(abs(finite_adele_valuation
         (ring_of_integers k) P
         (SND(x:adele)))))
       <= N)` THEN
    ASM_SIMP_TAC[NSUM_EQ_0; INT_ABS_NUM; NUM_OF_INT_OF_NUM; LE_0];
    ALL_TAC] THEN
  USE_THEN "pv" (fun th -> MAP_EVERY ASSUME_TAC
    (filter (fun c -> not(is_eq(concl c) && lhs(concl c) =
      `(pv:(A->bool)->adele) P`))
      (CONJUNCTS(MATCH_MP th (ASSUME `(P:A->bool) IN ps`))))) THEN
  USE_THEN "pi2" (fun th -> STRIP_ASSUME_TAC
    (MATCH_MP th (ASSUME `(P:A->bool) IN ps`))) THEN
  SUBGOAL_THEN
   `x IN group_carrier U /\
    (pv:(A->bool)->adele) P IN
    group_carrier U /\
    yp P IN group_carrier U /\
    group_zpow U c (d(P:A->bool)) IN group_carrier U`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `idele_adjuster k m (x:adele) (ring_1 k)` THEN
      SIMP_TAC[idele_adjuster];
      ASM_REWRITE_TAC[];
      USE_THEN "NGs" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_ZPOW]];
    ALL_TAC] THEN
  ABBREV_TAC `a = finite_adele_valuation (ring_of_integers k) P (SND(x:adele))`
  THEN
  POP_ASSUM(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq) THEN
  (* x' = x pv^-1 if a > 0 and x pv if a < 0 *)
  ABBREV_TAC
   `x' = if &0 < (a:int) then group_mul U x (group_inv U (pv P))
         else group_mul U x ((pv:(A->bool)->adele) P)` THEN
  POP_ASSUM(LABEL_TAC "x'def") THEN
  SUBGOAL_THEN
   `x' IN group_carrier U /\
    x' IN {x | idele_adjuster k m x (ring_1 k)} /\
    (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
         ==> finite_adele_valuation (ring_of_integers k) Q
              (SND(x':adele)) =
             if Q = P then (if &0 < (a:int) then a - &1 else a + &1)
             else finite_adele_valuation (ring_of_integers k) Q
                   (SND(x:adele)))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN
    SUBGOAL_THEN
     `group_inv U ((pv:(A->bool)->adele) P) IN
      group_carrier U /\
      group_inv U (pv P) IN {x | idele_adjuster k m x (ring_1 k)}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV; IN_SUBGROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) Q
               (SND(group_inv U ((pv:(A->bool)->adele) P))) =
              --(if Q = P then &1 else &0)`
    (LABEL_TAC "ivv") THENL
     [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      USE_THEN "val" (MP_TAC o SPECL [`x:adele`; `(pv:(A->bool)->adele) P`;
        `Q:A->bool`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_ELIM_THM];
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      USE_THEN "val" (MP_TAC o SPECL [`x:adele`;
        `group_inv U ((pv:(A->bool)->adele) P)`; `Q:A->bool`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      USE_THEN "ivv" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `prime_ideal (ring_of_integers k) (Q:A->bool)`)
          (ASSUME `~(Q:A->bool = {ring_0 k})`))]) THEN
      REWRITE_TAC[ASSUME `&0 < (a:int)`] THEN
      ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_ELIM_THM];
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      USE_THEN "val" (MP_TAC o SPECL [`x:adele`; `(pv:(A->bool)->adele) P`;
        `Q:A->bool`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      USE_THEN "pi2" (fun th -> REWRITE_TAC[MATCH_MP
        (CONJUNCT2(MATCH_MP th (ASSUME `(P:A->bool) IN ps`)))
        (CONJ (ASSUME `prime_ideal (ring_of_integers k) (Q:A->bool)`)
          (ASSUME `~(Q:A->bool = {ring_0 k})`))]) THEN
      REWRITE_TAC[ASSUME `~(&0 < (a:int))`] THEN
      ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `num_of_int(abs(if &0 < (a:int) then a - &1 else a + &1)) + 1 =
    num_of_int(abs a)`
  ASSUME_TAC THENL
   [SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD; INT_OF_NUM_OF_INT;
      INT_ABS_POS] THEN
    ASM_CASES_TAC `&0 < (a:int)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(a:int = &0)` THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e:int y. y IN NG /\ x' = group_mul U y (group_zpow U c e) /\
          (art:adele->B->B) x' =
          group_zpow (G:(B->B)group) g0 e`
  (X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `y:adele`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eqx" o SYM)
       ASSUME_TAC)))) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(x':adele) IN {x | idele_adjuster k m x (ring_1 k)}` THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `Q:A->bool = P` THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `~(finite_adele_valuation (ring_of_integers k) Q
           (SND(x':adele)) = &0)` THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `ps:(A->bool)->bool`)) (concl th) &&
        can (find_term (fun t -> t = `x:adele`)) (concl th) &&
        is_imp(snd(strip_forall(concl th))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\P. num_of_int(abs(finite_adele_valuation (ring_of_integers k) P
          (SND(x:adele))))`;
      `ps:(A->bool)->bool`; `P:A->bool`] NSUM_DELETE) THEN
    MP_TAC(ISPECL
     [`\P. num_of_int(abs(finite_adele_valuation (ring_of_integers k) P
          (SND(x':adele))))`;
      `ps:(A->bool)->bool`; `P:A->bool`] NSUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `nsum (ps DELETE P) (\P. num_of_int(abs(finite_adele_valuation
          (ring_of_integers k) P
          (SND(x':adele))))) =
      nsum (ps DELETE P) (\P. num_of_int(abs(finite_adele_valuation
          (ring_of_integers k) P
          (SND(x:adele)))))` SUBST1_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[IN_DELETE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `num_of_int(abs(finite_adele_valuation (ring_of_integers k) P
        (SND(x':adele)))) + 1 =
      num_of_int(abs a)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `~(nsum ps (\P. num_of_int(abs(finite_adele_valuation
         (ring_of_integers k) P
         (SND(x:adele)))))
       <= N)` THEN
    UNDISCH_TAC
     `nsum ps (\P. num_of_int(abs(finite_adele_valuation
         (ring_of_integers k) P
         (SND(x:adele))))) <=
      SUC N` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (* x is x' pv or x' pv^-1 *)
  SUBGOAL_THEN
   `x = if &0 < (a:int) then group_mul U x' (pv P)
        else group_mul U x'
              (group_inv U ((pv:(A->bool)->adele) P))` SUBST1_TAC THENL
   [USE_THEN "x'def" (SUBST1_TAC o SYM) THEN COND_CASES_TAC THEN
    SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
             GROUP_MUL_RINV; GROUP_MUL_RID;
             ASSUME `(x:adele) IN group_carrier U`;
             ASSUME `(pv:(A->bool)->adele) P IN group_carrier U`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y IN group_carrier U /\ (yp:(A->bool)->adele) P IN group_carrier U`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "NGs" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`e + (d:(A->bool)->int) P`;
      `group_mul U y ((yp:(A->bool)->adele) P)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
      USE_THEN "eqx" (SUBST1_TAC o SYM) THEN
      USE_THEN "pv" (fun th -> REWRITE_TAC[last(CONJUNCTS(MATCH_MP th
        (ASSUME `(P:A->bool) IN ps`)))]) THEN
      REWRITE_TAC[MATCH_MP GROUP_ZPOW_ADD
        (ASSUME `(c:adele) IN group_carrier U`)] THEN
      MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_ZPOW];
      ASM_SIMP_TAC[GROUP_ZPOW_ADD]];
    MAP_EVERY EXISTS_TAC
     [`e + --((d:(A->bool)->int) P)`;
      `group_mul U y (group_inv U ((yp:(A->bool)->adele) P))`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV];
      USE_THEN "eqx" (SUBST1_TAC o SYM) THEN
      USE_THEN "pv" (fun th -> REWRITE_TAC[last(CONJUNCTS(MATCH_MP th
        (ASSUME `(P:A->bool) IN ps`)))]) THEN
      REWRITE_TAC[MATCH_MP GROUP_ZPOW_ADD
        (ASSUME `(c:adele) IN group_carrier U`);
                  MATCH_MP GROUP_ZPOW_NEG
        (ASSUME `(c:adele) IN group_carrier U`)] THEN
      SUBGOAL_THEN
       `group_inv U (group_mul U ((yp:(A->bool)->adele) P)
         (group_zpow U c (d P))) =
        group_mul U (group_inv U (yp P)) (group_inv U (group_zpow U c (d P)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_ZPOW] THEN
        USE_THEN "Uab" (MP_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_ZPOW];
        MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN
        ASM_SIMP_TAC[GROUP_ZPOW; GROUP_INV]];
      ASM_SIMP_TAC[GROUP_INV; GROUP_ZPOW_ADD; GROUP_ZPOW_NEG]]]);;

(* One prime of Artin's crossing, as in the file header                      *)
(* (PRIME_IDELE_CROSSING_STEP): IDELE_FROBENIUS_OUTSIDE_RESTRICTION          *)
(* restricts the Frobenius map of z on L = j(l)E to that of its norm on l,   *)
(* after shrinking SP to the primes over S                                   *)
(* (IDELE_FROBENIUS_OUTSIDE_SUPERSET).                                       *)

let PRIME_IDELE_CROSSING_STEP = prove
 (`!(k:A ring) (l:B ring) (om:C ring) h j S ep SP m0 cp g0 P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        field om /\ ring_homomorphism(l,om) j /\
        ep subfield_of om /\ IMAGE (j o h) (ring_carrier k) SUBSET ep /\
        number_field(subfield_generated om ep) /\
        (!Q'. prime_ideal (ring_of_integers(subfield_generated om ep)) Q' /\
              ~(Q' = {ring_0(subfield_generated om ep)}) /\
              {a | a IN ring_carrier(ring_of_integers k) /\ (j o h) a IN Q'}
              IN S
              ==> Q' IN SP) /\
        ring_ideal (ring_of_integers(subfield_generated om ep)) m0 /\
        ~(m0 = {ring_0(subfield_generated om ep)}) /\
        (!Q'. Q' IN SP ==> m0 SUBSET Q') /\
        (!Q'. prime_ideal (ring_of_integers(subfield_generated om ep)) Q' /\
              ~(Q' = {ring_0(subfield_generated om ep)}) /\ m0 SUBSET Q'
              ==> Q' IN SP) /\
        (!x. idele_adjuster (subfield_generated om ep) m0 x
              (ring_1(subfield_generated om ep)) /\
             idele_frobenius_outside
              (subfield_generated om ep,
               subfield_generated om (IMAGE j (ring_carrier l) UNION ep)) I
              SP x = I
             ==> x IN group_setmul
                       (unit_group(adele_ring(subfield_generated om ep)))
                       (principal_ideles(subfield_generated om ep))
                       (IMAGE (idelic_norm
                                (subfield_generated om ep,
                                 subfield_generated om
                                  (IMAGE j (ring_carrier l) UNION ep)) I)
                         (group_carrier(unit_group(adele_ring
                           (subfield_generated om
                             (IMAGE j (ring_carrier l) UNION ep))))))) /\
        cp IN group_carrier(unit_group(adele_ring(subfield_generated om ep))) /\
        idele_adjuster (subfield_generated om ep) m0 cp
         (ring_1(subfield_generated om ep)) /\
        idele_frobenius_outside (k,l) h S
         (idelic_norm (k,subfield_generated om ep) (j o h) cp) = g0 /\
        g0 IN group_carrier(galois_group(k,l) h) /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ?d. g = group_zpow (galois_group(k,l) h) g0 d) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN S) /\
        prime_ideal (ring_of_integers(subfield_generated om ep)) Q /\
        IMAGE (j o h) P SUBSET Q /\ ~(Q IN SP) /\
        residue_degree (ring_of_integers k,
                        ring_of_integers(subfield_generated om ep))
                       (j o h) Q = 1
        ==> ?pv d y.
              pv IN group_carrier(unit_group(adele_ring k)) /\
              FST pv = ring_1(infinite_adele_ring k) /\
              (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
                   ~(Q = P)
                   ==> SND pv Q =
                       ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))) /\
              finite_adele_valuation (ring_of_integers k) P (SND pv) = &1 /\
              idele_frobenius_outside (k,l) h S pv =
              group_zpow (galois_group(k,l) h) g0 d /\
              y IN group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                    (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))) /\
              pv = group_mul (unit_group(adele_ring k)) y
                    (group_zpow (unit_group(adele_ring k))
                      (idelic_norm (k,subfield_generated om ep) (j o h) cp)
                      d)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `E = subfield_generated om (ep:C->bool)` THEN
  ABBREV_TAC
   `L = subfield_generated om (IMAGE (j:B->C) (ring_carrier l) UNION ep)` THEN
  ABBREV_TAC
   `c = idelic_norm (k:A ring,E:C ring) ((j:B->C) o (h:A->B)) cp` THEN
  STRIP_TAC THEN
  (* L/E is cyclic *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `om:C ring`; `h:A->B`; `j:B->C`;
                 `ep:C->bool`] CYCLIC_EXTENSION_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(E:C ring) /\ field(L:C ring) /\ ring_carrier E = ep /\
    abelian_group(galois_group(k:A ring,l:B ring) h) /\
    abelian_group(galois_group(E:C ring,L) I)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; CYCLIC_IMP_ABELIAN_GROUP] THEN
    EXPAND_TAC "E" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  (* the prime idele at Q and its norm *)
  SUBGOAL_THEN `~(Q = {ring_0(E:C ring)})` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`; `E:C ring`; `P:A->bool`;
                   `Q:C->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:C ring`; `Q:C->bool`] PRIME_IDELE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `piq:((C->complex)->complex)#
                ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `E:C ring`; `(j:B->C) o (h:A->B)`; `P:A->bool`;
                 `Q:C->bool`; `piq:((C->complex)->complex)#
                ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`]
    IDELIC_NORM_PRIME_IDELE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `pv = idelic_norm (k:A ring,E:C ring) ((j:B->C) o (h:A->B)) piq` THEN
  (* the norm map N from E to k *)
  SUBGOAL_THEN
   `group_homomorphism(unit_group(adele_ring E),unit_group(adele_ring k))
     (idelic_norm (k:A ring,E:C ring) ((j:B->C) o (h:A->B)))`
  (LABEL_TAC "Nhom") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_IDELIC_NORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "Nhom" (fun th -> LABEL_TAC "Nzpow"
    (MATCH_MP GROUP_HOMOMORPHISM_ZPOW th) THEN
    MP_TAC(GEN_REWRITE_RULE I [group_homomorphism] th)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Ncar")
    (LABEL_TAC "Nmul" o CONJUNCT2 o CONJUNCT2)) THEN
  (* the exponent d *)
  SUBGOAL_THEN
   `!S1 x. x IN group_carrier(unit_group(adele_ring k))
           ==> idele_frobenius_outside (k:A ring,l:B ring) h S1 x IN
               group_carrier(galois_group(k,l) h)`
  (LABEL_TAC "galk") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S1:(A->bool)->bool`]
      IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d. idele_frobenius_outside (k:A ring,l:B ring) h S pv =
        group_zpow (galois_group(k,l) h) g0 d`
  (X_CHOOSE_TAC `d:int`) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`pv:adele`; `d:int`;
    `idelic_norm (k:A ring,E:C ring) ((j:B->C) o (h:A->B))
      (group_mul (unit_group(adele_ring E)) piq
        (group_zpow (unit_group(adele_ring E)) cp (--d)))`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `c IN group_carrier(unit_group(adele_ring(k:A ring))) /\
    group_zpow (unit_group(adele_ring E)) cp (--d) IN
    group_carrier(unit_group(adele_ring(E:C ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  (* the norm of z = piq cp^-d is pv c^-d *)
  SUBGOAL_THEN
   `idelic_norm (k:A ring,E:C ring) ((j:B->C) o (h:A->B))
      (group_mul (unit_group(adele_ring E)) piq
        (group_zpow (unit_group(adele_ring E)) cp (--d))) =
    group_mul (unit_group(adele_ring k)) pv
     (group_zpow (unit_group(adele_ring k)) c (--d))`
  (LABEL_TAC "Nz") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    (* pv = (pv c^-d) c^d *)
    ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW; GROUP_ZPOW_ADD; INT_ADD_LINV;
      GROUP_ZPOW_0; GROUP_MUL_RID]] THEN
  (* z is in NG(E,L), and its norm in NG(k,l) *)
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:C ring`; `L:C ring`;
                       `h:A->B`; `(j:B->C) o (h:A->B)`; `I:C->C`; `j:B->C`]
    IDELIC_NORM_NORM_GROUP_TRANSFER) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  ABBREV_TAC
   `z = group_mul (unit_group(adele_ring(E:C ring))) piq
         (group_zpow (unit_group(adele_ring E)) cp (--d))` THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `(z:((C->complex)->complex)#
       ((C->bool)->(num->C->bool)#(num->C->bool)->bool)) IN
    {x | idele_adjuster E m0 x (ring_1 E)}`
  MP_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_SIMP_TAC[IDELE_ADJUSTER_ONE_SUBGROUP] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MATCH_MP_TAC PRIME_IDELE_ADJUSTER_ONE THEN EXISTS_TAC `Q:C->bool` THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[IN_SUBGROUP_ZPOW; IN_ELIM_THM; IDELE_ADJUSTER_ONE_SUBGROUP]];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring E) (z:((C->complex)->complex)#
                  ((C->bool)->(num->C->bool)#(num->C->bool)->bool)) /\
                z IN group_carrier(unit_group(adele_ring E))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[idele_adjuster];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* its Frobenius map on L is I: shrink SP to the primes over S *)
  SUBGOAL_THEN
   `idele_frobenius_outside (E:C ring,L:C ring) I SP z =
    idele_frobenius_outside (E,L) I
     {Q' | prime_ideal (ring_of_integers E) Q' /\
           {a | a IN ring_carrier(ring_of_integers k) /\
                ((j:B->C) o (h:A->B)) a IN Q'} IN S}
     z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_SUPERSET THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `Q':C->bool` THEN STRIP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[idele_adjuster; IDELE_ADJUSTER_DIV_ONE];
    ALL_TAC] THEN
  (* R1d for the square k -> l -> L, k -> E -> L *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:C ring`; `L:C ring`; `h:A->B`;
                 `I:C->C`; `(j:B->C) o (h:A->B)`; `j:B->C`;
                 `S:(A->bool)->bool`;
                 `{Q' | prime_ideal (ring_of_integers E) Q' /\
                        {a | a IN ring_carrier(ring_of_integers k) /\
                             ((j:B->C) o (h:A->B)) a IN Q'} IN S}`;
                 `z:((C->complex)->complex)#
                    ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`]
    IDELE_FROBENIUS_OUTSIDE_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[o_THM; I_THM];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `idele_frobenius_outside (k:A ring,l:B ring) h S
     (idelic_norm (k,E:C ring) ((j:B->C) o h) z) = I`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    MP_TAC(SPEC_ALL IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW; group_homomorphism; GROUP_ZPOW_ADD;
      INT_ADD_RINV; GROUP_ZPOW_0; GALOIS_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`I:C->C`;
    `idele_frobenius_outside (E:C ring,L:C ring) I
      {Q' | prime_ideal (ring_of_integers E) Q' /\
            {a | a IN ring_carrier(ring_of_integers k) /\
                 ((j:B->C) o (h:A->B)) a IN Q'} IN S}
      (z:((C->complex)->complex)#
         ((C->bool)->(num->C->bool)#(num->C->bool)->bool))`;
    `I:C->C`; `E:C ring`; `L:C ring`; `IMAGE (j:B->C) (ring_carrier l)`]
    GALOIS_GROUP_EQ_ON_GENERATORS) THEN
  ASM_REWRITE_TAC[IMAGE_I; FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[UNION_COMM; SUBFIELD_GENERATED_IDEMPOT];
    MP_TAC(ISPECL [`E:C ring`; `L:C ring`; `I:C->C`;
      `{Q' | prime_ideal (ring_of_integers E) Q' /\
             {a | a IN ring_carrier(ring_of_integers k) /\
                  ((j:B->C) o (h:A->B)) a IN Q'} IN S}`]
      IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    MP_TAC(ISPEC `galois_group(E:C ring,L:C ring) I` GROUP_ID) THEN
    REWRITE_TAC[GALOIS_GROUP];
    ASM_SIMP_TAC[I_THM]]);;

(* Artin's crossing for all primes of ps at once                             *)
(* (CYCLIC_PRIME_IDELES_CROSSING), as in the file header; om is an algebraic *)
(* closure of l (ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH), and the bound for      *)
(* Artin's lemma exceeds the residue characteristics of ps, so n is in no P  *)
(* IN ps (RING_OF_NUM_COPRIME_NOT_IN_PRIME).                                 *)

let CYCLIC_PRIME_IDELES_CROSSING = prove
 (`!k:A ring l:B ring h S ps g0.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        g0 IN group_carrier(galois_group(k,l) h) /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ?d. g = group_zpow (galois_group(k,l) h) g0 d) /\
        FINITE ps /\
        (!P. P IN ps
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(P IN S))
        ==> ?c. c IN group_carrier(unit_group(adele_ring k)) /\
                !P. P IN ps
                    ==> ?pv d y.
                          pv IN group_carrier(unit_group(adele_ring k)) /\
                          FST pv = ring_1(infinite_adele_ring k) /\
                          (!Q. prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k}) /\ ~(Q = P)
                               ==> SND pv Q =
                                   ring_1(fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) Q))) /\
                          finite_adele_valuation (ring_of_integers k) P
                           (SND pv) = &1 /\
                          idele_frobenius_outside (k,l) h S pv =
                          group_zpow (galois_group(k,l) h) g0 d /\
                          y IN group_setmul (unit_group(adele_ring k))
                                (principal_ideles k)
                                (IMAGE (idelic_norm (k,l) h)
                                  (group_carrier(unit_group(adele_ring l)))) /\
                          pv = group_mul (unit_group(adele_ring k)) y
                                (group_zpow (unit_group(adele_ring k)) c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "ps") THEN
  ASM_CASES_TAC `ps:(A->bool)->bool = {}` THENL
   [EXISTS_TAC `group_id(unit_group(adele_ring(k:A ring)))` THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_char l = 0 /\
    abelian_group(galois_group(k:A ring,l:B ring) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; CYCLIC_IMP_ABELIAN_GROUP] THEN
    ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  (* an algebraic closure om of l *)
  MP_TAC(ISPEC `l:B ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:(B#num)ring`
    (X_CHOOSE_THEN `j:B->B#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field(om:(B#num)ring) /\ ring_homomorphism(l,om) (j:B->B#num) /\
    ring_monomorphism(l,om) j /\ ring_char om = 0 /\
    (!n. ~(n = 0) ==> ?z. z IN ring_carrier om /\ ring_order om z = n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; DISCH_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`om:(B#num)ring`; `n:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* B above the residue characteristics of ps *)
  SUBGOAL_THEN
   `?cp. !P. P IN ps ==> prime(cp P) /\ ring_of_num (k:A ring) (cp P) IN P`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `(P:A->bool) IN ps` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `om:(B#num)ring`; `h:A->B`;
                 `j:B->B#num`; `g0:B->B`; `ps:(A->bool)->bool`;
                 `nsum ps (cp:(A->bool)->num)`] CYCLOTOMIC_CROSSING_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B#num` (X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `e:B#num->bool` (X_CHOOSE_THEN
     `ee:(A->bool)->B#num->bool` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(LABEL_TAC "tj" o check (is_forall o concl) o
    check (can (find_term ((=) `t:B#num->B#num`)) o concl) o
    check (can (find_term ((=) `g0:B->B`)) o concl)) THEN
  SUBGOAL_THEN
   `!P. P IN ps ==> ~(ring_of_num (k:A ring) n IN P)`
  (LABEL_TAC "nP") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_OF_NUM_COPRIME_NOT_IN_PRIME THEN
    EXISTS_TAC `(cp:(A->bool)->num) P` THEN ASM_SIMP_TAC[] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `nsum ps (cp:(A->bool)->num) < cp P /\ cp P <= nsum ps cp`
    MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[];
        MP_TAC(ISPECL [`cp:(A->bool)->num`; `nsum ps (cp:(A->bool)->num)`;
                       `ps:(A->bool)->bool`] NSUM_POS_BOUND) THEN
        ASM_SIMP_TAC[LE_REFL]];
      ARITH_TAC];
    ALL_TAC] THEN
  (* number fields inside W = j(l)(z) *)
  SUBGOAL_THEN
   `number_field(subfield_generated om (IMAGE (j:B->B#num) (ring_carrier l)))
    /\ IMAGE j (ring_carrier l) subfield_of om /\
    number_field(subfield_generated om
                  ((z:B#num) INSERT IMAGE j (ring_carrier l)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `j:B->B#num`; `k:A ring`; `l:B ring`;
                     `om:(B#num)ring`] FINITE_EXTENSION_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_TOWER_LAW; RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE]
      THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
        `subfield_generated om (IMAGE (j:B->B#num) (ring_carrier l))`;
        `(j:B->B#num) o (h:A->B)`] NUMBER_FIELD_FINITE_EXTENSION) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`om:(B#num)ring`; `IMAGE (j:B->B#num) (ring_carrier l)`;
                   `z:B#num`; `n:num`] EXTENSION_DEGREE_ROOT_OF_UNITY_LT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated om (IMAGE (j:B->B#num) (ring_carrier l))`;
      `subfield_generated om
        ((z:B#num) INSERT IMAGE (j:B->B#num) (ring_carrier l))`;
      `I:B#num->B#num`] NUMBER_FIELD_FINITE_EXTENSION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f SUBSET ring_carrier(subfield_generated om
          ((z:B#num) INSERT IMAGE (j:B->B#num) (ring_carrier l)))
        ==> number_field(subfield_generated om f)`
  (LABEL_TAC "nf") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP SUBFIELD_GENERATED_IDEMPOT_GEN)
    THEN ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t u. ring_carrier(subfield_generated om t) SUBSET
          ring_carrier(subfield_generated om u)
          ==> ring_homomorphism(subfield_generated om t,
                                subfield_generated om (u:B#num->bool)) I`
  (LABEL_TAC "incl") THENL
   [ASM_SIMP_TAC[SUBFIELD_GENERATED_INCLUSION]; ALL_TAC] THEN
  (* E = (e) and the compositum KE = j(l)E, with t restricted *)
  SUBGOAL_THEN `number_field(subfield_generated om (e:B#num->bool))`
  ASSUME_TAC THENL [USE_THEN "nf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  ABBREV_TAC `E = subfield_generated om (e:B#num->bool)` THEN
  POP_ASSUM(LABEL_TAC "Edef") THEN
  SUBGOAL_THEN
   `ring_carrier(E:(B#num)ring) = e /\ field E`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `om:(B#num)ring`; `h:A->B`;
                 `j:B->B#num`; `e:B#num->bool`]
    CYCLIC_EXTENSION_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `KE = subfield_generated om
          (IMAGE (j:B->B#num) (ring_carrier l) UNION e)` THEN
  MP_TAC(ISPECL [`I:B#num->B#num`; `I:B#num->B#num`;
                 `E:(B#num)ring`; `KE:(B#num)ring`; `subfield_generated om
                   ((z:B#num) INSERT IMAGE (j:B->B#num) (ring_carrier l))`;
                 `t:B#num->B#num`] GALOIS_GROUP_RESTRICT_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; FIELD_SUBFIELD_GENERATED;
                 I_THM] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "KE" THEN USE_THEN "incl" MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET] THEN
      TRANS_TAC SUBSET_TRANS
       `(z:B#num) INSERT IMAGE (j:B->B#num) (ring_carrier l)` THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_SIMP_TAC[INSERT_SUBSET; SUBFIELD_OF_IMP_SUBSET];
      UNDISCH_TAC
       `(t:B#num->B#num) IN
        group_carrier(galois_group(k,subfield_generated om
          ((z:B#num) INSERT IMAGE (j:B->B#num) (ring_carrier l)))
          ((j:B->B#num) o (h:A->B)))` THEN
      SIMP_TAC[IN_GALOIS_GROUP]];
    DISCH_THEN(X_CHOOSE_THEN `t':B#num->B#num` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "tt'" o REWRITE_RULE[I_THM])))] THEN
  (* SP K: the primes of K over S or over n *)
  ABBREV_TAC
   `SP (K:(B#num)ring) =
    {Q | prime_ideal (ring_of_integers K) Q /\ ~(Q = {ring_0 K}) /\
         ({a | a IN ring_carrier(ring_of_integers k) /\
               ((j:B->B#num) o (h:A->B)) a IN Q} IN S \/
          ring_of_num K n IN Q)}` THEN
  POP_ASSUM(LABEL_TAC "SP") THEN
  (* the prime sets over S and n in the fields f between k and W *)
  SUBGOAL_THEN
   `!f. f subfield_of om /\
        IMAGE ((j:B->B#num) o (h:A->B)) (ring_carrier k) SUBSET f /\
        f SUBSET ring_carrier(subfield_generated om
                   ((z:B#num) INSERT IMAGE j (ring_carrier l)))
        ==> number_field(subfield_generated om f) /\
            FINITE (SP (subfield_generated om f)) /\
            (!P Q. prime_ideal (ring_of_integers(subfield_generated om f)) P /\
                   ~(P = {ring_0(subfield_generated om f)}) /\
                   ~(P IN SP (subfield_generated om f)) /\
                   prime_ideal (ring_of_integers(subfield_generated om
                                 (IMAGE j (ring_carrier l) UNION f))) Q /\
                   IMAGE I P SUBSET Q
                   ==> group_carrier
                        (inertia_group
                         (subfield_generated om f,
                          subfield_generated om
                           (IMAGE j (ring_carrier l) UNION f)) I
                         (ring_of_integers(subfield_generated om
                           (IMAGE j (ring_carrier l) UNION f))) Q) = {I})`
  (LABEL_TAC "SPf") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "SP" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL [USE_THEN "nf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                    DISCH_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `subfield_generated om (f:B#num->bool)`;
                           `(j:B->B#num) o (h:A->B)`; `S:(A->bool)->bool`;
                           `n:num`] NUMBER_FIELD_FINITE_PRIMES_OVER) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
        MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[field_extension] THEN
        MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
        ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
        UNDISCH_TAC `1 < n` THEN ARITH_TAC];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `om:(B#num)ring`; `h:A->B`;
                     `j:B->B#num`; `S:(A->bool)->bool`; `f:B#num->bool`]
        UNRAMIFIED_COMPOSITUM_OUTSIDE) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "SP" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  (* R5c for each P IN ps *)
  SUBGOAL_THEN
   `!P:A->bool. P IN ps
        ==> ?m0. ring_ideal (ring_of_integers(subfield_generated
                   (om:(B#num)ring) ((ee:(A->bool)->B#num->bool) P))) m0
                 /\ ~(m0 = {ring_0(subfield_generated om (ee P))}) /\
                 (!Q. Q IN SP (subfield_generated om (ee P))
                      ==> m0 SUBSET Q) /\
                 (!Q. prime_ideal
                       (ring_of_integers(subfield_generated om (ee P))) Q /\
                      ~(Q = {ring_0(subfield_generated om (ee P))}) /\
                      m0 SUBSET Q
                      ==> Q IN SP (subfield_generated om (ee P))) /\
                 !x. idele_adjuster (subfield_generated om (ee P)) m0 x
                      (ring_1(subfield_generated om (ee P))) /\
                     idele_frobenius_outside
                      (subfield_generated om (ee P),
                       subfield_generated om
                        (IMAGE (j:B->B#num) (ring_carrier l) UNION ee P)) I
                      (SP (subfield_generated om (ee P))) x = I
                     ==> x IN group_setmul
                               (unit_group(adele_ring
                                 (subfield_generated om (ee P))))
                               (principal_ideles(subfield_generated om (ee P)))
                               (IMAGE (idelic_norm
                                 (subfield_generated om (ee P),
                                  subfield_generated om
                                   (IMAGE j (ring_carrier l) UNION ee P)) I)
                                 (group_carrier(unit_group(adele_ring
                                   (subfield_generated om
                                     (IMAGE j (ring_carrier l) UNION
                                      ee P))))))`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o
      check (can (find_term ((=) `ee:(A->bool)->B#num->bool`)) o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "SPf" (MP_TAC o SPEC `(ee:(A->bool)->B#num->bool) P`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN TRANS_TAC SUBSET_TRANS `e:B#num->bool` THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `om:(B#num)ring`; `h:A->B`;
                   `j:B->B#num`; `(ee:(A->bool)->B#num->bool) P`]
      CYCLIC_EXTENSION_COMPOSITUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_SUBEXTENSION_KERNEL_NORMS THEN
    MAP_EVERY EXISTS_TAC
     [`subfield_generated om ((z:B#num) INSERT ee(P:A->bool))`;
      `z:B#num`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(z:B#num) IN ring_carrier(subfield_generated om (z INSERT ee P)) /\
      ring_carrier(subfield_generated om (ee(P:A->bool))) = ee P`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "nf" MATCH_MP_TAC THEN REWRITE_TAC[INSERT_SUBSET] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT];
        TRANS_TAC SUBSET_TRANS `e:B#num->bool` THEN ASM_REWRITE_TAC[]];
      USE_THEN "incl" MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET] THEN
      TRANS_TAC SUBSET_TRANS `(z:B#num) INSERT ee(P:A->bool)` THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_SIMP_TAC[INSERT_SUBSET; SUBFIELD_OF_IMP_SUBSET];
      UNDISCH_TAC `1 < n` THEN ARITH_TAC;
      USE_THEN "SP" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
      SMT_TAC[];
      USE_THEN "SP" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:(A->bool)->B#num->bool` (LABEL_TAC "m0")) THEN
  (* the modulus m_E of E: exact support SE, inside every m0_P O_E *)
  ABBREV_TAC `(SE:(B#num->bool)->bool) = SP (E:(B#num)ring)` THEN
  USE_THEN "SPf" (MP_TAC o SPEC `e:B#num->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`E:(B#num)ring`; `1`; `SE:((B#num)->bool)->bool`]
    ADMISSIBLE_MODULUS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "SE" THEN
    USE_THEN "SP" (fun th -> SIMP_TAC[GSYM th; IN_ELIM_THM]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mSE:B#num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mSE")
     (K ALL_TAC)))))
  THEN
  ABBREV_TAC
   `mE = ideal_prod (ring_of_integers(E:(B#num)ring)) mSE
          (ideal_product (ring_of_integers E) (ps:(A->bool)->bool)
            (\P. ideal_generated (ring_of_integers E)
                  (IMAGE I ((m0:(A->bool)->B#num->bool) P))))` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers(E:(B#num)ring)) (mE:B#num->bool) /\
    ~(mE = {ring_0 E}) /\
    (!Q. Q IN SE ==> mE SUBSET Q) /\
    (!Q. prime_ideal (ring_of_integers E) Q /\
         ~(Q = {ring_0 E}) /\
         mE SUBSET Q ==> Q IN SE) /\
    (!P. P IN ps
         ==> mE SUBSET ideal_generated (ring_of_integers E)
              (IMAGE I ((m0:(A->bool)->B#num->bool) P)))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `integral_domain(ring_of_integers(E:(B#num)ring))
      /\ (!P. P IN ps
              ==> ring_homomorphism
                   (ring_of_integers(subfield_generated om
                     ((ee:(A->bool)->B#num->bool) P)),
                    ring_of_integers E) I) /\
      mSE SUBSET ring_carrier(ring_of_integers E)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_RING_OF_INTEGERS; FIELD_SUBFIELD_GENERATED;
                   RING_IDEAL_IMP_SUBSET] THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
      EXPAND_TAC "E" THEN USE_THEN "incl" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN ps
          ==> ring_ideal (ring_of_integers(E:(B#num)ring))
               (ideal_generated (ring_of_integers E)
                 (IMAGE I ((m0:(A->bool)->B#num->bool) P))) /\
              ~(ideal_generated (ring_of_integers E) (IMAGE I (m0 P)) =
                {ring_0 E})`
    (LABEL_TAC "fac") THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      USE_THEN "m0" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(P:A->bool) IN ps`))) THEN
      MP_TAC(ISPECL
       [`subfield_generated om ((ee:(A->bool)->B#num->bool) P)`;
        `E:(B#num)ring`; `I:B#num->B#num`; `(m0:(A->bool)->B#num->bool) P`]
       RING_OF_INTEGERS_IDEAL_EXTENSION) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
      ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      EXPAND_TAC "E" THEN USE_THEN "incl" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `pr = ideal_product (ring_of_integers(E:(B#num)ring)) (ps:(A->bool)->bool)
            (\P. ideal_generated (ring_of_integers E)
                  (IMAGE I ((m0:(A->bool)->B#num->bool) P)))` THEN
    POP_ASSUM(fun eq ->
      RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq) THEN
    SUBGOAL_THEN
     `ring_ideal (ring_of_integers(E:(B#num)ring)) (pr:B#num->bool)
      /\ ~(pr = {ring_0 E}) /\
      (!P. P IN ps
           ==> pr SUBSET ideal_generated (ring_of_integers E)
                (IMAGE I ((m0:(A->bool)->B#num->bool) P))) /\
      (!Q. prime_ideal (ring_of_integers E) Q
           ==> (pr SUBSET Q <=>
                ?P. P IN ps /\
                    ideal_generated (ring_of_integers E)
                     (IMAGE I ((m0:(A->bool)->B#num->bool) P)) SUBSET Q))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "pr" THEN REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(E:(B#num)ring)`; `ps:(A->bool)->bool`;
                       `\P. ideal_generated (ring_of_integers(E:(B#num)ring))
                             (IMAGE I ((m0:(A->bool)->B#num->bool) P))`]
          IDEAL_PRODUCT_EQ_ZERO) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `P:A->bool` THEN
        ASM_CASES_TAC `(P:A->bool) IN ps` THEN ASM_SIMP_TAC[];
        X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers(E:(B#num)ring)`; `ps:(A->bool)->bool`;
                       `\P. ideal_generated (ring_of_integers(E:(B#num)ring))
                             (IMAGE I ((m0:(A->bool)->B#num->bool) P))`;
                       `P:A->bool`] IDEAL_PRODUCT_SUBSET) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `Q:B#num->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers(E:(B#num)ring)`; `Q:B#num->bool`;
                       `ps:(A->bool)->bool`;
                       `\P. ideal_generated (ring_of_integers(E:(B#num)ring))
                             (IMAGE I ((m0:(A->bool)->B#num->bool) P))`]
          IDEAL_PRODUCT_SUBSET_PRIME_IDEAL) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    EXPAND_TAC "mE" THEN
    SUBGOAL_THEN `pr SUBSET ring_carrier(ring_of_integers(E:(B#num)ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_PROD];
      MP_TAC(ISPECL [`ring_of_integers(E:(B#num)ring)`; `mSE:B#num->bool`;
                     `pr:B#num->bool`]
        IDEAL_PROD_EQ_ZERO) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `Q:B#num->bool` THEN DISCH_TAC THEN
      TRANS_TAC SUBSET_TRANS `mSE:B#num->bool` THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_PROD_SUBSET_LEFT THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `prime_ideal (ring_of_integers(E:(B#num)ring)) Q /\
          ~(Q = {ring_0 E})`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `(Q:B#num->bool) IN SE` THEN EXPAND_TAC "SE" THEN
          USE_THEN "SP" (fun th -> SIMP_TAC[GSYM th; IN_ELIM_THM]);
          USE_THEN "mSE" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
            (ASSUME `prime_ideal (ring_of_integers(E:(B#num)ring))
                       (Q:B#num->bool)`)
            (ASSUME `~(Q = {ring_0(E:(B#num)ring)})`))]) THEN
          ASM_REWRITE_TAC[]]];
      ALL_TAC;
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      TRANS_TAC SUBSET_TRANS `pr:B#num->bool` THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_PROD_SUBSET_RIGHT THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]] THEN
    (* the support of mE is SE *)
    X_GEN_TAC `Q:B#num->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(E:(B#num)ring)`;
                   `Q:B#num->bool`; `mSE:B#num->bool`; `pr:B#num->bool`]
      IDEAL_PROD_SUBSET_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?P. P IN ps /\
          ideal_generated (ring_of_integers(E:(B#num)ring))
           (IMAGE I ((m0:(A->bool)->B#num->bool) P)) SUBSET (Q:B#num->bool)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "m0" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(P:A->bool) IN ps`))) THEN
    SUBGOAL_THEN
     `ring_homomorphism(subfield_generated om ((ee:(A->bool)->B#num->bool) P),
                        (E:(B#num)ring)) I /\
      number_field(subfield_generated om ((ee:(A->bool)->B#num->bool) P)) /\
      ring_homomorphism
       (k:A ring,subfield_generated om ((ee:(A->bool)->B#num->bool) P))
       ((j:B->B#num) o (h:A->B))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "E" THEN USE_THEN "incl" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN ASM_MESON_TAC[];
        USE_THEN "nf" MATCH_MP_TAC THEN
        TRANS_TAC SUBSET_TRANS `e:B#num->bool` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
        MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[field_extension] THEN
        CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
        MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
        ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated om ((ee:(A->bool)->B#num->bool) P)`;
                   `E:(B#num)ring`; `I:B#num->B#num`; `Q:B#num->bool`]
                     NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    ABBREV_TAC
     `QP = {x | x IN ring_carrier(ring_of_integers(subfield_generated om
                                 ((ee:(A->bool)->B#num->bool) P))) /\
               I x IN (Q:B#num->bool)}` THEN
    POP_ASSUM(fun eq ->
      RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq) THEN
    SUBGOAL_THEN `(QP:B#num->bool) IN
      SP (subfield_generated om ((ee:(A->bool)->B#num->bool) P))`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      EXPAND_TAC "QP" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; I_THM] THEN
      X_GEN_TAC `a:B#num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
        UNDISCH_TAC
         `ideal_generated (ring_of_integers(E:(B#num)ring))
           (IMAGE I ((m0:(A->bool)->B#num->bool) P)) SUBSET
          (Q:B#num->bool)` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
        REWRITE_TAC[IMAGE_I] THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_homomorphism
           (ring_of_integers(subfield_generated om
             ((ee:(A->bool)->B#num->bool) P)),
            ring_of_integers(E:(B#num)ring)) I`
        MP_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
                      ALL_TAC] THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; I_THM] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]];
      ALL_TAC] THEN
    EXPAND_TAC "SE" THEN
    USE_THEN "SP" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC THEN
      SUBGOAL_THEN
       `{a | a IN ring_carrier(ring_of_integers k) /\
             ((j:B->B#num) o (h:A->B)) a IN Q} =
        {a | a IN ring_carrier(ring_of_integers k) /\
             ((j:B->B#num) o (h:A->B)) a IN QP}`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      EXPAND_TAC "QP" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; I_THM] THEN
      X_GEN_TAC `a:A` THEN
      ASM_CASES_TAC `(a:A) IN ring_carrier(ring_of_integers k)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`;
                     `subfield_generated om ((ee:(A->bool)->B#num->bool) P)`;
                     `(j:B->B#num) o (h:A->B)`]
        RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      DISJ2_TAC THEN
      UNDISCH_TAC
       `ring_of_num (subfield_generated om ((ee:(A->bool)->B#num->bool) P)) n
        IN (QP:B#num->bool)` THEN
      MAP_EVERY EXPAND_TAC ["QP"; "E"] THEN
      REWRITE_TAC[IN_ELIM_THM; I_THM; RING_OF_NUM_SUBFIELD_GENERATED] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* b with art(b) = t' on KE (R6a(b)), and c = N(b) *)
  MP_TAC(ISPECL [`E:(B#num)ring`; `KE:(B#num)ring`;
                 `I:B#num->B#num`; `SE:((B#num)->bool)->bool`;
                 `mE:B#num->bool`]
    IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "SE" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t':B#num->B#num` o
    REWRITE_RULE[EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((B#num->complex)->complex)#
     ((B#num->bool)->(num->B#num->bool)#(num->B#num->bool)->bool)`
     STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `idelic_norm (k:A ring,(E:(B#num)ring)) ((j:B->B#num) o (h:A->B)) b` THEN
  SUBGOAL_THEN
   `b IN group_carrier(unit_group(adele_ring (E:(B#num)ring))) /\
    idelic_norm (k:A ring,E) ((j:B->B#num) o (h:A->B)) b IN
    group_carrier(unit_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`E:(B#num)ring`; `mE:B#num->bool`]
        IDELE_ADJUSTER_ONE_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `E:(B#num)ring`; `(j:B->B#num) o (h:A->B)`]
        GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* art(c) = g0: shrink SE to the primes over S, then R1d *)
  SUBGOAL_THEN
   `idele_frobenius_outside ((E:(B#num)ring),
      (KE:(B#num)ring)) I {Q | prime_ideal (ring_of_integers E) Q /\
            {a | a IN ring_carrier(ring_of_integers k) /\
                 ((j:B->B#num) o (h:A->B)) a IN Q} IN S}
     b = t'`
  (LABEL_TAC "artb") THENL
   [TRANS_TAC EQ_TRANS
     `idele_frobenius_outside ((E:(B#num)ring), (KE:(B#num)ring)) I SE b` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_SUPERSET THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `Q:B#num->bool` THEN STRIP_TAC THENL
     [EXPAND_TAC "SE" THEN
      USE_THEN "SP" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `idele_adjuster (E:(B#num)ring) mE (b:((B#num->complex)->complex)#
          ((B#num->bool)->(num->B#num->bool)#(num->B#num->bool)->bool))
       (ring_1 E)` THEN
    REWRITE_TAC[idele_adjuster] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B#num->bool` o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`E:(B#num)ring`; `b:((B#num->complex)->complex)#
         ((B#num->bool)->(num->B#num->bool)#(num->B#num->bool)->bool)`]
      IDELE_ADJUSTER_DIV_ONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(b:((B#num->complex)->complex)#
           ((B#num->bool)->(num->B#num->bool)#(num->B#num->bool)->bool))
        IN group_carrier(unit_group(adele_ring(E:(B#num)ring)))`
      THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:(B#num)ring`; `KE:(B#num)ring`;
                 `h:A->B`; `I:B#num->B#num`; `(j:B->B#num) o (h:A->B)`;
                 `j:B->B#num`; `S:(A->bool)->bool`;
                 `{Q | prime_ideal (ring_of_integers(E:(B#num)ring)) Q /\
            {a | a IN ring_carrier(ring_of_integers k) /\
                 ((j:B->B#num) o (h:A->B)) a IN Q} IN S}`;
                 `b:((B#num->complex)->complex)#
         ((B#num->bool)->(num->B#num->bool)#(num->B#num->bool)->bool)`]
    IDELE_FROBENIUS_OUTSIDE_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM; I_THM] THEN
    ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "artb" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "r1d") THEN
  SUBGOAL_THEN
   `idele_frobenius_outside (k:A ring,l:B ring) h S
     (idelic_norm (k,(E:(B#num)ring)) ((j:B->B#num) o (h:A->B)) b) = g0`
  (LABEL_TAC "artc") THENL
   [MATCH_MP_TAC PERMUTES_EQ THEN EXISTS_TAC `ring_carrier(l:B ring)` THEN
    SUBGOAL_THEN
     `idele_frobenius_outside (k:A ring,l:B ring) h S
       (idelic_norm (k,(E:(B#num)ring)) ((j:B->B#num) o (h:A->B)) b) IN
      group_carrier(galois_group(k,l) h)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
        IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`;
        `idele_frobenius_outside (k:A ring,l:B ring) h S
          (idelic_norm (k,(E:(B#num)ring))
            ((j:B->B#num) o (h:A->B)) b)`; `k:A ring`; `l:B ring`]
        GALOIS_GROUP_PERMUTES) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`h:A->B`; `g0:B->B`; `k:A ring`; `l:B ring`]
        GALOIS_GROUP_PERMUTES) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism])
    THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `(j:B->B#num) y IN ring_carrier(KE:(B#num)ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "KE" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      UNDISCH_TAC `ring_homomorphism(l,om) (j:B->B#num)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`;
        `idele_frobenius_outside (k:A ring,l:B ring) h S
          (idelic_norm (k,(E:(B#num)ring))
            ((j:B->B#num) o (h:A->B)) b)`; `k:A ring`; `l:B ring`]
        GALOIS_GROUP_PERMUTES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`h:A->B`; `g0:B->B`; `k:A ring`; `l:B ring`]
        GALOIS_GROUP_PERMUTES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE) THEN
      ASM_SIMP_TAC[];
      USE_THEN "r1d" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(y:B) IN ring_carrier l`))]) THEN
      USE_THEN "tt'" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(j:B->B#num) y IN ring_carrier(KE:(B#num)ring)`))]) THEN
      USE_THEN "tj" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(y:B) IN ring_carrier l`)])];
    ALL_TAC] THEN
  (* each P IN ps: PRIME_IDELE_CROSSING_STEP with cp = N(b) to E_P *)
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  USE_THEN "ps" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `(P:A->bool) IN ps`))) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(P:A->bool) IN ps`) o
    check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "residue_degree"
                             with Failure _ -> false)) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `Q:B#num->bool` STRIP_ASSUME_TAC))))) THEN
  USE_THEN "SPf" (MP_TAC o SPEC `(ee:(A->bool)->B#num->bool) P`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN TRANS_TAC SUBSET_TRANS `e:B#num->bool` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `om:(B#num)ring`; `h:A->B`;
                 `j:B->B#num`; `(ee:(A->bool)->B#num->bool) P`]
    CYCLIC_EXTENSION_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "m0" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `(P:A->bool) IN ps`))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated om ((ee:(A->bool)->B#num->bool) P),
                      (E:(B#num)ring)) I`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN USE_THEN "incl" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idelic_norm (k:A ring,(E:(B#num)ring)) ((j:B->B#num) o (h:A->B)) b =
    idelic_norm (k,subfield_generated om ((ee:(A->bool)->B#num->bool) P))
     (j o h) (idelic_norm (subfield_generated om (ee P),E) I b)`
  (fun th -> SUBST1_TAC th THEN
             RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `subfield_generated om ((ee:(A->bool)->B#num->bool) P)`;
                   `E:(B#num)ring`;
                   `(j:B->B#num) o (h:A->B)`; `I:B#num->B#num`;
                   `b:((B#num->complex)->complex)#
                      ((B#num->bool)->(num->B#num->bool)#
                       (num->B#num->bool)->bool)`]
      IDELIC_NORM_TOWER) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(b:((B#num->complex)->complex)#
         ((B#num->bool)->(num->B#num->bool)#(num->B#num->bool)->bool))
      IN group_carrier(unit_group(adele_ring(E:(B#num)ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC PRIME_IDELE_CROSSING_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`(SP:(B#num)ring->(B#num->bool)->bool)
      (subfield_generated om ((ee:(A->bool)->B#num->bool) P))`;
    `(m0:(A->bool)->B#num->bool) P`; `Q:B#num->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "SP" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
    MESON_TAC[];
    MP_TAC(ISPECL [`subfield_generated om ((ee:(A->bool)->B#num->bool) P)`;
                   `E:(B#num)ring`; `I:B#num->B#num`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`subfield_generated om ((ee:(A->bool)->B#num->bool) P)`;
                   `E:(B#num)ring`; `I:B#num->B#num`;
                   `(m0:(A->bool)->B#num->bool) P`;
                   `b:((B#num->complex)->complex)#
                      ((B#num->bool)->(num->B#num->bool)#
                       (num->B#num->bool)->bool)`; `ring_1(E:(B#num)ring)`]
      IDELE_ADJUSTER_IDELIC_NORM) THEN
    ASM_SIMP_TAC[ALGEBRA_NORM_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC IDELE_ADJUSTER_SUBSET THEN
    EXISTS_TAC `mE:B#num->bool` THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED];
    (* Q is not in SP *)
    USE_THEN "SP" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `subfield_generated om ((ee:(A->bool)->B#num->bool) P)`;
                   `(j:B->B#num) o (h:A->B)`; `P:A->bool`; `Q:B#num->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN USE_THEN "nP" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(P:A->bool) IN ps`))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `P:A->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:num`] RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      MP_TAC(ISPECL [`k:A ring`;
                     `subfield_generated om ((ee:(A->bool)->B#num->bool) P)`;
                     `(j:B->B#num) o (h:A->B)`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[]]]);;

(* R5, Artin's theorem on the kernel (Lang ANT X.2 Theorem 2), as in the     *)
(* file header (IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS).                       *)

let IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS = prove
 (`!(k:A ring) (l:B ring) h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I})
        ==> ?m0. ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
                 (!P. prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ m0 SUBSET P
                      ==> P IN S) /\
                 !x. idele_adjuster k m0 x (ring_1 k) /\
                     idele_frobenius_outside (k,l) h S x = I
                     ==> x IN group_setmul (unit_group(adele_ring k))
                               (principal_ideles k)
                               (IMAGE (idelic_norm (k,l) h)
                                 (group_carrier(unit_group(adele_ring l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `extension_degree(k:A ring,l:B ring) h`;
                 `S:(A->bool)->bool`] ADMISSIBLE_MODULUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         m SUBSET P
         ==> P IN S) /\
    (!P. P IN S
         ==> m SUBSET P /\
             !q. prime q /\ ring_of_num k q IN P
                 ==> 1 + (index q (extension_degree(k:A ring,l:B ring) h) + 1) *
                         ideal_valuation (ring_of_integers k) P
                          (ideal_generated (ring_of_integers k)
                            {ring_of_num k q})
                     <= ideal_valuation (ring_of_integers k) P m)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:adele` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ abelian_group(galois_group(k:A ring,l:B ring) h) /\
    FINITE(group_carrier(galois_group(k,l) h)) /\
    CARD(group_carrier(galois_group(k,l) h)) = extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; CYCLIC_IMP_ABELIAN_GROUP;
     NUMBER_FIELD_TOWER_LAW; GALOIS_EXTENSION_EQ_CARD; FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  (* a generator g0 *)
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cyclic_group]) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:A ring,l:B ring) h)
        ==> ?d. g = group_zpow (galois_group(k,l) h) g0 d`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o
      RAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; IN_ELIM_THM; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order (galois_group(k:A ring,l:B ring) h) g0 =
    extension_degree(k,l) h`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_CYCLIC_SUBGROUP_ORDER];
    ALL_TAC] THEN
  (* the support ps of x outside S *)
  ABBREV_TAC
   `ps = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S) /\
             ~(finite_adele_valuation (ring_of_integers k) P
                (SND(x:adele)) =
               &0)}` THEN
  SUBGOAL_THEN `FINITE(ps:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\
           ~(P = {ring_0(ring_of_integers k)}) /\
           ~(finite_adele_valuation (ring_of_integers k) P
              (SND(x:adele)) =
             &0)}` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_ADELE_VALUATION_FINITE; DEDEKIND_RING_OF_INTEGERS;
       idele_adjuster; IDELE_FINITE_PART];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_OF_INTEGERS] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* the crossing and the reduction *)
  MP_TAC(SPEC_ALL CYCLIC_PRIME_IDELES_CROSSING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "ps" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:adele` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE_REDUCTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ps:(A->bool)->bool`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "group_zpow"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(P:A->bool) IN ps` THEN EXPAND_TAC "ps" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:adele`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "ps" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `y:adele`
    STRIP_ASSUME_TAC)) THEN
  (* [l:k] divides e, and c^[l:k] is a norm *)
  SUBGOAL_THEN `&(extension_degree(k:A ring,l:B ring) h) divides (e:int)`
  MP_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_EQ_ID; GALOIS_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `NG = group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k:A ring,l:B ring) h)
                 (group_carrier(unit_group(adele_ring l))))` THEN
  SUBGOAL_THEN `NG subgroup_of unit_group(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "NG" THEN ASM_SIMP_TAC[IDELE_NORM_GROUP_SUBGROUP]; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
  MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:adele`]
    IDELIC_NORM_POW_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(c:adele) IN group_carrier(unit_group(adele_ring k))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:adele_b` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GROUP_NPOW; UNIT_GROUP_POW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `IMAGE (idelic_norm (k:A ring,l:B ring) h)
          (group_carrier(unit_group(adele_ring l))) SUBSET NG`
  (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THENL
   [EXPAND_TAC "NG" THEN ASM_SIMP_TAC[IDELE_NORM_GROUP_SUBGROUP]; ALL_TAC] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]);;
