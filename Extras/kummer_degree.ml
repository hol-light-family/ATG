(* ========================================================================= *)
(* The degree of the Kummer fields Q(zeta_k, a^(1/k)) for every integer a    *)
(* and squarefree k, with the theorems of Kummer theory and on cyclotomic    *)
(* fields that give it: the degree of a Kummer extension is the order of the *)
(* root modulo the base field; an odd root of an integer in a cyclotomic     *)
(* field is rational; which square roots of integers lie in a cyclotomic     *)
(* field.                                                                    *)
(*                                                                           *)
(*   KUMMER_DEGREE                                                           *)
(*     |- !(K:A ring) z t k a h s.                                           *)
(*          number_field K /\ z IN ring_carrier K /\ ring_order K z = k /\   *)
(*          t IN ring_carrier K /\ ring_pow K t k = ring_of_int K a /\       *)
(*          subfield_generated K {z,t} = K /\ squarefree k /\                *)
(*          (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\         *)
(*          ODD h /\                                                         *)
(*          squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2)           *)
(*          ==> extension_degree (subfield_generated K {},K) I *             *)
(*              gcd(h,k) *                                                   *)
(*              (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k             *)
(*               then 2 else 1) =                                            *)
(*              k * phi k                                                    *)
(*   KUMMER_POWER_DEGREE                                                     *)
(*     |- !(L:A ring) s t n.                                                 *)
(*          field L /\ s subfield_of L /\                                    *)
(*          {x | x IN s /\ ring_pow L x n = ring_1 L} HAS_SIZE n /\          *)
(*          t IN ring_carrier L /\ ring_pow L t n IN s                       *)
(*          ==> !m. ring_pow L t m IN s <=>                                  *)
(*                  extension_degree                                         *)
(*                   (subfield_generated L s,                                *)
(*                    subfield_generated L (t INSERT s)) I                   *)
(*                  divides m                                                *)
(*   CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL                                      *)
(*     |- !(M:A ring) z k q c b.                                             *)
(*          number_field M /\ z IN ring_carrier M /\ ring_order M z = k /\   *)
(*          ~(k = 0) /\ subfield_generated M {z} = M /\                      *)
(*          ODD q /\ q divides k /\                                          *)
(*          c IN ring_carrier M /\ ring_pow M c q = ring_of_int M b          *)
(*          ==> ?n. b = n pow q                                              *)
(*   CYCLOTOMIC_FIELD_SQRT                                                   *)
(*     |- !(M:A ring) z k s.                                                 *)
(*          field M /\ z IN ring_carrier M /\ ring_order M z = k /\          *)
(*          ~(k = 0) /\ (s == &1) (mod &4) /\ s divides &k                   *)
(*          ==> ?y. y IN ring_carrier M /\ ring_pow M y 2 = ring_of_int M s  *)
(*   CYCLOTOMIC_FIELD_SQRT_CONVERSE                                          *)
(*     |- !(M:A ring) z k s y.                                               *)
(*          number_field M /\ z IN ring_carrier M /\ ring_order M z = k /\   *)
(*          subfield_generated M {z} = M /\ ~(4 divides k) /\                *)
(*          squarefree(num_of_int(abs s)) /\                                 *)
(*          y IN ring_carrier M /\ ring_pow M y 2 = ring_of_int M s          *)
(*          ==> (s == &1) (mod &4) /\ s divides &k                           *)
(*   NUMBER_FIELD_QUADRATIC_EISENSTEIN                                       *)
(*     |- !(L:A ring) y b c p P.                                             *)
(*          number_field L /\ y IN ring_carrier L /\                         *)
(*          ring_pow L y 2 =                                                 *)
(*          ring_add L (ring_mul L (ring_of_int L b) y) (ring_of_int L c) /\ *)
(*          prime p /\ &p divides b /\ &p divides c /\                       *)
(*          ~(&p pow 2 divides c) /\                                         *)
(*          prime_ideal (ring_of_integers L) P /\ ring_of_num L p IN P       *)
(*          ==> 2 divides                                                    *)
(*              ramification_index (integer_ring,ring_of_integers L)         *)
(*                                 (ring_of_int L) P                         *)
(*                                                                           *)
(* In the usual notation. Let k be squarefree, let a be an integer and let   *)
(* K = Q(z, t) be a number field generated by a primitive k-th root of unity *)
(* z and a k-th root t of a, as in Extras/kummer_fields.ml. Let h be a       *)
(* natural number such that the primes q for which a is a q-th power of an   *)
(* integer are exactly the primes that divide h, and let h be odd; so a is   *)
(* not a square, and not 0. Let s be the squarefree part of a with its sign: *)
(* a = s c^2 with an integer c and |s| squarefree. Then                      *)
(*     [K:Q] gcd(h,k) e = k phi(k),                                          *)
(* where e = 2 if k is even, s == 1 (mod 4) and s divides k, and e = 1 if    *)
(* not: the degree is k phi(k) divided by gcd(h,k) e. (For a = 2 one has     *)
(* h = 1, s = 2, e = 1, and the degree is k phi(k), as KUMMER_2_DEGREE of    *)
(* Extras/kummer_fields.ml says for every k not divisible by 4.) This is the *)
(* degree of the fields in C. Hooley's proof of Artin's conjecture on        *)
(* primitive roots for a general base a ("On Artin's conjecture", Journal    *)
(* fuer die reine und angewandte Mathematik 225 (1967), 209-220). The other  *)
(* five theorems are general:                                                *)
(* - KUMMER_POWER_DEGREE. Let L be a field, M a subfield that contains n     *)
(*   n-th roots of unity, and t an element of L with t^n in M. Then t^m lies *)
(*   in M if and only if the degree [M(t):M] divides m: for t not 0 the      *)
(*   degree of M(t) over M is the order of t modulo the multiplicative group *)
(*   of M. (Kummer theory: S. Lang, "Algebra", the chapter on Galois         *)
(*   theory.)                                                                *)
(* - CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL. Let M = Q(z) with z of order k, and *)
(*   let q be odd and divide k. If an integer b is a q-th power in M then it *)
(*   is the q-th power of an integer.                                        *)
(* - CYCLOTOMIC_FIELD_SQRT. In a field with an element of order k every      *)
(*   integer s == 1 (mod 4) that divides k is a square. (By the quadratic    *)
(*   Gauss sums: K. Ireland and M. Rosen, "A Classical Introduction to       *)
(*   Modern Number Theory", 1990, chapter 6.)                                *)
(* - CYCLOTOMIC_FIELD_SQRT_CONVERSE. Let M = Q(z) with z of order k, k not   *)
(*   divisible by 4. If an integer s with |s| squarefree is a square in M    *)
(*   then s == 1 (mod 4) and s divides k.                                    *)
(* - NUMBER_FIELD_QUADRATIC_EISENSTEIN. If a number field L contains a root  *)
(*   of X^2 - (b X + c), where a prime number p divides b and c and p^2 does *)
(*   not divide c, then the ramification index over p of every prime ideal   *)
(*   of the integers of L that contains p is even.                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - K, z, t, number_field, ring_order, ring_of_int, subfield_generated and  *)
(*   extension_degree are as in Extras/kummer_fields.ml: K is any number     *)
(*   field with such z and t, and extension_degree (subfield_generated K     *)
(*   {},K) I is the degree [K:Q].                                            *)
(* - squarefree k says that no square other than 1 divides the natural       *)
(*   number k; it excludes k = 0. num_of_int(abs s) is the natural number    *)
(*   |s|.                                                                    *)
(* - a = n pow q, a = s * c pow 2, (s == &1) (mod &4) and s divides &k are   *)
(*   about integers; q divides h, gcd(h,k), EVEN k and phi k, Euler's        *)
(*   function, about natural numbers.                                        *)
(* - In KUMMER_POWER_DEGREE the subfield M is given by its carrier s, as in  *)
(*   the theorems on Kummer extensions of Library/galois.ml; {x | x IN s /\  *)
(*   ring_pow L x n = ring_1 L} HAS_SIZE n says that it contains n n-th      *)
(*   roots of unity, and subfield_generated L (t INSERT s) is M(t).          *)
(* - ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) P  *)
(*   is the ramification index of the prime ideal P of the integers of L     *)
(*   over the prime number below it.                                         *)
(*                                                                           *)
(* The route. M = Q(z) is the cyclotomic subfield of K, written              *)
(* subfield_generated K {z}, and D = [K:M]; [K:Q] = phi(k) D                 *)
(* (KUMMER_OVER_CYCLOTOMIC of Extras/kummer_fields.ml).                      *)
(* - The degree as an order (KUMMER_POWER_DEGREE). For t = 0 both sides hold *)
(*   for every m, as M(0) = M. Let t not be 0. M(t) is Galois over M with an *)
(*   abelian group G (KUMMER_EXTENSION_ABELIAN_INTERMEDIATE of               *)
(*   Library/galois.ml), of order D = [M(t):M]. An f in G maps t to c t with *)
(*   an n-th root of unity c in M (GALOIS_GROUP_KUMMER_ROOT_OF_UNITY); then  *)
(*   f^D is the identity and maps t to c^D t, so c^D = 1 and f fixes t^D. So *)
(*   t^D is in the fixed field of G, which is M, and t^m is in M when D      *)
(*   divides m. If t^m is in M, let g = gcd(n,m); then t^g is in M (Bezout), *)
(*   M has g g-th roots of unity, and M(t) is cyclic over M of a degree that *)
(*   divides g (KUMMER_EXTENSION_CYCLIC_INTERMEDIATE); so D divides m.       *)
(* - In K (KUMMER_POWER_CYCLOTOMIC): t^m is in M if and only if D divides m, *)
(*   as M has the k k-th roots of unity z^i. So D divides k, and for         *)
(*   squarefree k a prime q that divides k divides D if and only if t^(k/q)  *)
(*   is not in M.                                                            *)
(* - Odd q (CYCLOTOMIC_FIELD_INVERSION_ROOTS, KUMMER_RATIONAL_ROOT_INTEGER,  *)
(*   CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL). The Galois group G of M over Q is  *)
(*   abelian (CYCLOTOMIC_FIELD_GALOIS_GROUP_ABELIAN of                       *)
(*   ANT/cyclotomic_galois.ml) and has an element g with g(z) = 1/z          *)
(*   (CYCLOTOMIC_FIELD_INVERSION_EXISTS of ANT/cyclotomic_subfields.ml); g   *)
(*   commutes with every element of G and, for every q that divides k,       *)
(*   inverts every q-th root of unity of M, these being powers of z          *)
(*   (CYCLOTOMIC_FIELD_INVERSION_ROOTS). Let q be odd, and let c^q = b, c    *)
(*   not 0. An automorphism maps c to c times a q-th root of unity           *)
(*   (KUMMER_ROOT_IMAGE). Let g(c) = c u and v = u^((q + 1)/2), so v^2 = u;  *)
(*   then d = c v has d^q = b and g(d) = d. For f in G, f(d) = d w with      *)
(*   w^q = 1, and g(f(d)) = f(g(d)) = f(d) gives d / w = d w, so w^2 = 1 and *)
(*   w = 1, q being odd (KUMMER_ODD_ROOT_OF_UNITY). So d is fixed by G: it   *)
(*   is rational; and a rational q-th root of an integer is an algebraic     *)
(*   integer, hence an integer n with n^q = b                                *)
(*   (KUMMER_RATIONAL_ROOT_INTEGER).                                         *)
(* - So for an odd prime q that divides k, t^(k/q) is in M if and only if a  *)
(*   is a q-th power of an integer (KUMMER_ROOT_IN_CYCLOTOMIC_ODD): if       *)
(*   a = n^q then t^(k/q) / n is a q-th root of unity, a power of z.         *)
(* - Square roots in M (CYCLOTOMIC_FIELD_SQRT_PRIME, CYCLOTOMIC_FIELD_SQRT). *)
(*   For an odd prime p that divides k the Gauss sum of z^(k/p), an element  *)
(*   of order p, has the square p* = (-1)^((p - 1)/2) p (QUADRATIC_GAUSS_SUM *)
(*   of ANT/gauss_sum.ml), and p* == 1 (mod 4)                               *)
(*   (CYCLOTOMIC_SIGNED_PRIME_MOD_4). An s == 1 (mod 4) that divides k is 1  *)
(*   or has a prime divisor p, which is odd; then s = p* s' with             *)
(*   s' == 1 (mod 4) and |s'| < |s|: induction on |s|.                       *)
(* - The converse (NUMBER_FIELD_QUADRATIC_EISENSTEIN,                        *)
(*   CYCLOTOMIC_FIELD_SQRT_CONVERSE). X^2 - (b X + c) is an Eisenstein       *)
(*   polynomial at p, so a root y of it has 2 v_P(y) = e(P|p)                *)
(*   (NUMBER_FIELD_EISENSTEIN_VALUATION of ANT/eisenstein.ml, with the       *)
(*   quadratic polynomials of ANT/quadratic_split.ml). M is not ramified at  *)
(*   the primes that do not divide k (CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION   *)
(*   of ANT/cyclotomic_split.ml) and, when 4 does not divide k, at 2         *)
(*   (KUMMER_2_CYCLOTOMIC_UNRAMIFIED of Extras/kummer_fields.ml). Let        *)
(*   y^2 = s in M. For a prime p that divides s, X^2 - s is Eisenstein at p, *)
(*   so p divides k and p is not 2; hence s divides k and s is odd. If s     *)
(*   were not 1 modulo 4 then y - 1 would be a root of                       *)
(*   X^2 - (-2 X + (s - 1)), which is Eisenstein at 2.                       *)
(* - So for even k, t^(k/2) is in M if and only if s == 1 (mod 4) and s      *)
(*   divides k (KUMMER_ROOT_IN_CYCLOTOMIC_TWO): t^(k/2) / c is a square root *)
(*   of s, and if y^2 = s in M then t^(k/2) is y c or - y c.                 *)
(* - The degree (KUMMER_BASE_NONZERO, KUMMER_SQUAREFREE_PRODUCT,             *)
(*   KUMMER_DEGREE). a is not 0, as 0 is a square and h is odd. D and        *)
(*   gcd(h,k) e divide the squarefree k, and a prime q that divides k        *)
(*   divides exactly one of them: an odd q divides D if and only if it does  *)
(*   not divide h, and 2 divides D if and only if e = 1, as h is odd. So     *)
(*   D gcd(h,k) e = k.                                                       *)
(*                                                                           *)
(* Everything here is from HOL Light's library and Extras/kummer_fields.ml   *)
(* (KUMMER_OVER_CYCLOTOMIC, KUMMER_2_CYCLOTOMIC_UNRAMIFIED); no other file   *)
(* of this repository is needed. Beside the theorems named above the proofs  *)
(* cite Library/galois.ml (GALOIS_EXTENSION_EQ_CARD, GALOIS_GROUP_FIXES,     *)
(* GALOIS_GROUP_POW_MUL_FIXED, FIXED_FIELD_GALOIS_GROUP,                     *)
(* GALOIS_GROUP_RING_HOMOMORPHISM, CARD_GALOIS_GROUP_LE),                    *)
(* Library/grouptheory.ml (GROUP_POW_GROUP_ORDER), Library/fieldtheory.ml    *)
(* (the IN_SUBFIELD clauses, EXTENSION_DEGREE_REFL,                          *)
(* SUBFIELD_SUBFIELD_GENERATED, CARRIER_SUBFIELD_GENERATED_SUBFIELD,         *)
(* SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED, RING_ORDER_SUBFIELD_GENERATED   *)
(* and the other facts on subfield_generated), Library/ringtheory.ml         *)
(* (ROOTS_OF_UNITY_RING_ORDER_DIVISOR, ROOTS_OF_UNITY_HAS_SIZE_DIVISOR,      *)
(* RING_ORDER_POW, INTEGRAL_DOMAIN_SQUARE_EQ, INTEGRAL_DOMAIN_MUL_EQ_SELF,   *)
(* RING_HOMOMORPHISM_POW, RING_HOMOMORPHISM_RING_OF_INT,                     *)
(* RING_OF_INT_EQ_CHAR_0, the COEFF_POLY clauses, RING_RULE),                *)
(* Library/prime.ml (BEZOUT_GCD_STRONG, PRIME_FACTOR, PRIME_ODD,             *)
(* PRIME_COPRIME_EQ, COPRIME_PRIME_EQ, PRIME_DIVPROD_EQ, DIVIDES_MUL,        *)
(* COPRIME_2), Library/pocklington.ml (SQUAREFREE_PRIME, SQUAREFREE_MUL,     *)
(* SQUAREFREE_DIVIDES, PHI_1), Library/integer.ml (INT_DIVIDES_ZERO,         *)
(* INT_DIVIDES_RNEG), ANT/numfield.ml (NUMBER_FIELD_IMP_FIELD),              *)
(* ANT/integral.ml (INTEGRAL_ELEMENT_ROOT_OF_IMAGE,                          *)
(* INTEGRAL_ELEMENT_PRIME_SUBFIELD), ANT/prime_split.ml                      *)
(* (NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q), ANT/cyclotomic_galois.ml             *)
(* (CYCLOTOMIC_FIELD_GALOIS_EXTENSION), ANT/cyclotomic_subfields.ml          *)
(* (CYCLOTOMIC_SUBFIELD_DEGREE) and ANT/quadratic_split.ml                   *)
(* (QUADRATIC_POLY_IN_CARRIER, QUADRATIC_POLY_DEG, QUADRATIC_POLY_EXTEND).   *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/kummer_fields.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/integer.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/galois.ml";;
needs "ANT/numfield.ml";;
needs "ANT/integral.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/gauss_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* KUMMER_POWER_DEGREE: let L be a field, s a subfield that contains n n-th  *)
(* roots of unity, and t in L with t^n in s. Then t^m is in s if and only if *)
(* the degree D of s(t) over s divides m. If t = 0 then t^m is in s for      *)
(* every m, and s(t) = s has the degree 1 over s (EXTENSION_DEGREE_REFL).    *)
(* Let t not be 0. s(t) is a finite Galois extension of s                    *)
(* (KUMMER_EXTENSION_ABELIAN_INTERMEDIATE), so D is the order of its Galois  *)
(* group G (GALOIS_EXTENSION_EQ_CARD). For f in G there is c in s with       *)
(* c^n = 1 and f(t) = c t (GALOIS_GROUP_KUMMER_ROOT_OF_UNITY); f fixes c, so *)
(* f^D maps t to c^D t (GALOIS_GROUP_POW_MUL_FIXED), and f^D is the identity *)
(* (GROUP_POW_GROUP_ORDER): c^D = 1 and f(t^D) = t^D. So t^D is in the fixed *)
(* field of G, which is s (FIXED_FIELD_GALOIS_GROUP), and t^m is in s when D *)
(* divides m. Let t^m be in s and g = gcd(n,m). Then n x = m y + g for some  *)
(* x, y (BEZOUT_GCD_STRONG), so t^g = (t^n)^x / (t^m)^y is in s; s has g     *)
(* g-th roots of unity (ROOTS_OF_UNITY_HAS_SIZE_DIVISOR); so D divides g     *)
(* (KUMMER_EXTENSION_CYCLIC_INTERMEDIATE), and g divides m.                  *)
(* ------------------------------------------------------------------------- *)

let KUMMER_POWER_DEGREE = prove
 (`!(L:A ring) s t n.
      field L /\ s subfield_of L /\
      {x | x IN s /\ ring_pow L x n = ring_1 L} HAS_SIZE n /\
      t IN ring_carrier L /\ ring_pow L t n IN s
      ==> !m. ring_pow L t m IN s <=>
              extension_degree
               (subfield_generated L s,subfield_generated L (t INSERT s)) I
              divides m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `t:A = ring_0 L` THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP IN_SUBFIELD_0) THEN
    SUBGOAL_THEN `(t:A) INSERT s = s` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[EXTENSION_DEGREE_REFL; FIELD_SUBFIELD_GENERATED; DIVIDES_1;
                 IN_SUBFIELD_POW];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`L:A ring`; `s:A->bool`; `t:A`; `n:num`]
    KUMMER_EXTENSION_ABELIAN_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (L:A ring) s) = s /\
    field(subfield_generated (L:A ring) s) /\
    t IN ring_carrier(subfield_generated (L:A ring) (t INSERT s)) /\
    (!c. c IN s
         ==> c IN ring_carrier(subfield_generated (L:A ring) (t INSERT s))) /\
    ring_1(subfield_generated (L:A ring) s) = ring_1 L /\
    ring_1(subfield_generated (L:A ring) (t INSERT s)) = ring_1 L /\
    ring_0(subfield_generated (L:A ring) (t INSERT s)) = ring_0 L /\
    ring_mul(subfield_generated (L:A ring) (t INSERT s)) = ring_mul L`
  MP_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 FIELD_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL [ALL_TAC; REPEAT STRIP_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `s:A->bool`] RING_POW_SUBFIELD_GENERATED) THEN
  MP_TAC(ISPECL [`L:A ring`; `(t:A) INSERT s`]
    RING_POW_SUBFIELD_GENERATED) THEN
  ABBREV_TAC `k0 = subfield_generated (L:A ring) s` THEN
  ABBREV_TAC `l0 = subfield_generated (L:A ring) (t INSERT s)` THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(k0:A ring,l0) I` THEN
  MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `l0:A ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:(A->A)group)) /\ group_id G = I`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 GALOIS_GROUP)] THEN
    ASM_MESON_TAC[CARD_GALOIS_GROUP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `D = CARD(group_carrier(G:(A->A)group))` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `{x:A | x IN s /\ ring_pow L x 0 = ring_1 L} HAS_SIZE 0` THEN
    REWRITE_TAC[HAS_SIZE_0; ring_pow; EXTENSION; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[IN_SUBFIELD_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow L (t:A) D IN s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `l0:A ring`]
      FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[IMAGE_I; EXTENSION; IN_FIXED_FIELD] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_pow L (t:A) D`) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_POW]; ALL_TAC] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `k0:A ring`; `l0:A ring`; `t:A`;
                   `n:num`] GALOIS_GROUP_KUMMER_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_homomorphism(l0:A ring,l0) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `k0:A ring`; `l0:A ring`; `c:A`]
      GALOIS_GROUP_FIXES) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `k0:A ring`; `l0:A ring`; `t:A`; `c:A`;
                   `D:num`] GALOIS_GROUP_POW_MUL_FIXED) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`G:(A->A)group`; `f:A->A`] GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[I_THM] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier L` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_SELF; RING_POW] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l0:A ring`; `l0:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`t:A`; `D:num`]) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_POW_MUL] THEN MATCH_MP_TAC IN_SUBFIELD_POW THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. ring_pow L (t:A) (n * j) IN s /\ ring_pow L t (m * j) IN s`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_SUBFIELD_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`] BEZOUT_GCD_STRONG) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_pow L (t:A) (gcd(n,m)) IN s` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow L (t:A) (gcd(n,m)) =
      ring_mul L (ring_inv L (ring_pow L t (m * y))) (ring_pow L t (n * x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ADD] THEN
      MP_TAC(ISPECL [`L:A ring`; `ring_pow L (t:A) (m * y)`]
        FIELD_MUL_LINV) THEN
      ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
      MP_TAC(ISPECL [`L:A ring`; `ring_pow L (t:A) (m * y)`] RING_INV) THEN
      ASM_SIMP_TAC[RING_POW] THEN
      SPEC_TAC(`ring_inv L (ring_pow L (t:A) (m * y))`,`w:A`) THEN
      GEN_TAC THEN
      MP_TAC(ISPECL [`L:A ring`; `t:A`; `m * y:num`] RING_POW) THEN
      MP_TAC(ISPECL [`L:A ring`; `t:A`; `gcd(n:num,m)`] RING_POW) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`ring_pow L (t:A) (m * y)`,`u:A`) THEN
      SPEC_TAC(`ring_pow L (t:A) (gcd(n,m))`,`v:A`) THEN
      REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC IN_SUBFIELD_INV THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]];
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `n:num`; `gcd(n:num,m)`]
    ROOTS_OF_UNITY_HAS_SIZE_DIVISOR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; GCD] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `s:A->bool`; `t:A`; `gcd(n:num,m)`]
    KUMMER_EXTENSION_CYCLIC_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MESON_TAC[GCD; DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_POWER_CYCLOTOMIC: in the Kummer field K = Q(z, t) with its         *)
(* cyclotomic subfield M = Q(z), t^m is in M if and only if [K:M] divides m. *)
(* This is KUMMER_POWER_DEGREE for the carrier of M and n = k: t^k = a is in *)
(* M, M contains the k k-th roots of unity z^i                               *)
(* (ROOTS_OF_UNITY_RING_ORDER_DIVISOR), and M(t) = K.                        *)
(* ------------------------------------------------------------------------- *)

let KUMMER_POWER_CYCLOTOMIC = prove
 (`!(K:A ring) z t k a.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = k /\
      ~(k = 0) /\ t IN ring_carrier K /\
      ring_pow K t k = ring_of_int K a /\ subfield_generated K {z,t} = K
      ==> !m. ring_pow K t m IN ring_carrier(subfield_generated K {z}) <=>
              extension_degree (subfield_generated K {z},K) I divides m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_carrier(subfield_generated (K:A ring) {z})`;
                 `t:A`; `k:num`] KUMMER_POWER_DEGREE) THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
               RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
              SUBFIELD_GENERATED_INSERT] THEN
  ONCE_REWRITE_TAC[INSERT_COMM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`K:A ring`; `ring_carrier(subfield_generated (K:A ring) {z})`;
    `z:A`; `k:num`; `k:num`] ROOTS_OF_UNITY_RING_ORDER_DIVISOR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; DIVIDES_REFL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SUBFIELD_SUBFIELD_GENERATED; subfield_of];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_ROOT_IMAGE: let c, not 0, be a q-th root of an integer b in a      *)
(* field M, and f a homomorphism of M into itself. Then f(c) = c u with a    *)
(* q-th root of unity u: u = f(c) / c, as f(c)^q = f(b) = b = c^q            *)
(* (RING_HOMOMORPHISM_POW, RING_HOMOMORPHISM_RING_OF_INT).                   *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOT_IMAGE = prove
 (`!(M:A ring) f c q b.
      field M /\ ring_homomorphism(M,M) f /\ c IN ring_carrier M /\
      ~(c = ring_0 M) /\ ring_pow M c q = ring_of_int M b
      ==> ?u. u IN ring_carrier M /\ ring_pow M u q = ring_1 M /\
              f c = ring_mul M c u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->A) c IN ring_carrier M` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow M ((f:A->A) c) q = ring_pow M c q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:A ring`; `M:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_RING_OF_INT];
    ALL_TAC] THEN
  UNDISCH_THEN `ring_pow M c q = ring_of_int (M:A ring) b` (K ALL_TAC) THEN
  MP_TAC(ISPECL [`M:A ring`; `c:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`M:A ring`; `c:A`] FIELD_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC `ring_mul M (ring_inv M c) ((f:A->A) c)` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; RING_POW_ONE] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_ODD_ROOT_OF_UNITY: if u^q = 1 with q odd and u^2 = 1 then u = 1:   *)
(* for q = 2 m + 1, u^q = (u^2)^m u.                                         *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ODD_ROOT_OF_UNITY = prove
 (`!(M:A ring) u q.
      u IN ring_carrier M /\ ODD q /\ ring_pow M u q = ring_1 M /\
      ring_pow M u 2 = ring_1 M
      ==> u = ring_1 M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_pow M (u:A) q = ring_1 M` THEN
  ASM_SIMP_TAC[ring_pow; RING_POW_MUL; RING_POW_ONE; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_INVERSION_ROOTS: let M be a number field generated by an *)
(* element z of order k, and let q divide k. Then the Galois group G of M    *)
(* over Q has an element g that commutes with every element of G and maps    *)
(* every q-th root of unity of M to its inverse. G is abelian                *)
(* (CYCLOTOMIC_FIELD_GALOIS_GROUP_ABELIAN) and has an element g with         *)
(* g(z) = 1/z (CYCLOTOMIC_FIELD_INVERSION_EXISTS). The q-th roots of unity   *)
(* of M are powers of z (ROOTS_OF_UNITY_RING_ORDER_DIVISOR), and             *)
(* g(z^e) = (1/z)^e = 1/z^e (RING_HOMOMORPHISM_POW, RING_INV_POW).           *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_INVERSION_ROOTS = prove
 (`!(M:A ring) z k q.
      number_field M /\ z IN ring_carrier M /\ ring_order M z = k /\
      ~(k = 0) /\ subfield_generated M {z} = M /\ q divides k
      ==> ?g. g IN group_carrier
                    (galois_group (subfield_generated M {},M) I) /\
              (!f x. f IN group_carrier
                            (galois_group (subfield_generated M {},M) I)
                     ==> g(f x) = f(g x)) /\
              (!u. u IN ring_carrier M /\ ring_pow M u q = ring_1 M
                   ==> g u = ring_inv M u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `k:num`]
    CYCLOTOMIC_FIELD_GALOIS_GROUP_ABELIAN) THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `k:num`]
    CYCLOTOMIC_FIELD_INVERSION_EXISTS) THEN
  ASM_REWRITE_TAC[abelian_group; el 3 (CONJUNCTS GALOIS_GROUP)] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:A->A`; `f:A->A`]) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(M:A ring,M) g` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A ring`; `ring_carrier(M:A ring)`; `z:A`; `k:num`;
                 `q:num`] ROOTS_OF_UNITY_RING_ORDER_DIVISOR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; CARRIER_SUBRING_OF] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN DISCH_TAC THEN
  X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (SUBST1_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN
  SPEC_TAC(`k DIV q * j`,`e:num`) THEN GEN_TAC THEN
  MP_TAC(ISPECL [`M:A ring`; `M:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_INV_POW]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_RATIONAL_ROOT_INTEGER: in a field M of characteristic 0 let d, in  *)
(* the prime field Q, have d^q = b for an integer b, q not 0. Then d is the  *)
(* image of an integer n, and b = n^q. d is an algebraic integer             *)
(* (INTEGRAL_ELEMENT_ROOT_OF_IMAGE), hence the image of an integer n         *)
(* (INTEGRAL_ELEMENT_PRIME_SUBFIELD), and n^q = b (RING_OF_INT_EQ_CHAR_0).   *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_ROOT_INTEGER = prove
 (`!(M:A ring) d q b.
      field M /\ ring_char M = 0 /\
      d IN ring_carrier(subfield_generated M {}) /\
      ~(q = 0) /\ ring_pow M d q = ring_of_int M b
      ==> ?n. d = ring_of_int M n /\ b = n pow q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:A ring`; `d:A`] INTEGRAL_ELEMENT_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `b:int`] THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                    IN_UNIV] THEN
    ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:int` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_pow M (ring_of_int M n) q = ring_of_int (M:A ring) b` THEN
  ASM_SIMP_TAC[GSYM RING_OF_INT_POW; RING_OF_INT_EQ_CHAR_0] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL: let M be a number field generated by  *)
(* an element z of order k, let q be odd and divide k, and let c in M have   *)
(* c^q = b for an integer b. Then b is the q-th power of an integer. For     *)
(* b = 0 this is clear; let b, and so c, not be 0. M is Galois over Q        *)
(* (CYCLOTOMIC_FIELD_GALOIS_EXTENSION), and its group G has an element g     *)
(* that commutes with G and inverts the q-th roots of unity of M             *)
(* (CYCLOTOMIC_FIELD_INVERSION_ROOTS). g(c) = c u with u^q = 1               *)
(* (KUMMER_ROOT_IMAGE). Let v = u^((q + 1)/2): v^q = 1 and v^2 = u^q u = u.  *)
(* Then d = c v has d^q = b and g(d) = c u / v = d. For f in G, f(d) = d w   *)
(* with w^q = 1 (KUMMER_ROOT_IMAGE), and g(f(d)) = f(g(d)) = f(d), that is   *)
(* d / w = d w: w^2 = 1, so w = 1 (KUMMER_ODD_ROOT_OF_UNITY). So d is fixed  *)
(* by G and lies in Q (FIXED_FIELD_GALOIS_GROUP); hence it is the image of   *)
(* an integer n with n^q = b (KUMMER_RATIONAL_ROOT_INTEGER).                 *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL = prove
 (`!(M:A ring) z k q c b.
      number_field M /\ z IN ring_carrier M /\ ring_order M z = k /\
      ~(k = 0) /\ subfield_generated M {z} = M /\ ODD q /\ q divides k /\
      c IN ring_carrier M /\ ring_pow M c q = ring_of_int M b
      ==> ?n. b = n pow q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(M:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  ASM_CASES_TAC `b:int = &0` THENL
   [EXISTS_TAC `&0:int` THEN ASM_REWRITE_TAC[INT_POW_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 M)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow M (ring_0 M) q = ring_of_int (M:A ring) b` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN CONV_TAC(RAND_CONV SYM_CONV) THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `k:num`]
    CYCLOTOMIC_FIELD_GALOIS_EXTENSION) THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `k:num`; `q:num`]
    CYCLOTOMIC_FIELD_INVERSION_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = group_carrier
         (galois_group (subfield_generated (M:A ring) {},M) I)` THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ab") ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!f:A->A. f IN G ==> ring_homomorphism(M,M) f`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(M:A ring,M) g` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A ring`; `g:A->A`; `c:A`; `q:num`; `b:int`]
    KUMMER_ROOT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?v:A. v IN ring_carrier M /\ ring_pow M v q = ring_1 M /\
          ring_pow M v 2 = u`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `?m. (m + 1) * 2 = q + 1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ODD q` THEN REWRITE_TAC[ODD_EXISTS] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_pow M (u:A) (m + 1)` THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_MUL] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
      ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v:A = ring_0 M)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow M (ring_0 M:A) q = ring_1 M` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d:A. d IN ring_carrier M /\ ~(d = ring_0 M) /\
          ring_pow M d q = ring_of_int M b /\ (g:A->A) d = d`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_mul M c v:A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_POW; RING_MUL_RID; RING_OF_INT;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(ISPECL [`M:A ring`; `M:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    UNDISCH_THEN `ring_pow M v 2 = (u:A)` (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`M:A ring`; `v:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`M:A ring`; `v:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv M (v:A)`,`w:A`) THEN GEN_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(c:A) IN ring_carrier M`; `(v:A) IN ring_carrier M`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:A->A. f IN G ==> f d = d` ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:A ring`; `f:A->A`; `d:A`; `q:num`; `b:int`]
      KUMMER_ROOT_IMAGE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "ab" (MP_TAC o SPECL [`f:A->A`; `d:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`M:A ring`; `M:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL_EQ; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_INV] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `w:A = ring_1 M`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RID]) THEN
    MATCH_MP_TAC KUMMER_ODD_ROOT_OF_UNITY THEN EXISTS_TAC `q:num` THEN
    ASM_SIMP_TAC[RING_POW_2] THEN
    SUBGOAL_THEN `~(w:A = ring_0 M)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow M (ring_0 M:A) q = ring_1 M` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:A ring`; `w:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (M:A ring) {}`; `M:A ring`]
    FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[IMAGE_I; EXTENSION; IN_FIXED_FIELD] THEN
  DISCH_THEN(MP_TAC o SPEC `d:A`) THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:A ring`; `d:A`; `q:num`; `b:int`]
    KUMMER_RATIONAL_ROOT_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_ROOT_IN_CYCLOTOMIC_ODD: let t be a k-th root of an integer a, not  *)
(* 0, in a number field K with an element z of order k, and let q be odd and *)
(* divide k. Then t^(k/q) is in M = Q(z) if and only if a is the q-th power  *)
(* of an integer. r = t^(k/q) has r^q = a. If r is in M then                 *)
(* CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL applies to M, a number field generated *)
(* by z (CYCLOTOMIC_SUBFIELD_DEGREE). If a = n^q then r / n is a q-th root   *)
(* of unity of K, hence a power of z (ROOTS_OF_UNITY_RING_ORDER_DIVISOR) and *)
(* in M, and so is r.                                                        *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOT_IN_CYCLOTOMIC_ODD = prove
 (`!(K:A ring) z t k a q.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = k /\
      ~(k = 0) /\ t IN ring_carrier K /\
      ring_pow K t k = ring_of_int K a /\ ~(a = &0) /\
      ODD q /\ q divides k
      ==> (ring_pow K t (k DIV q) IN ring_carrier(subfield_generated K {z}) <=>
           ?n. a = n pow q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(K:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  SUBGOAL_THEN `z IN ring_carrier(subfield_generated (K:A ring) {z})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `k:num`] CYCLOTOMIC_SUBFIELD_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`K:A ring`; `{z:A}`] SUBFIELD_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `r = ring_pow K (t:A) (k DIV q)` THEN
  SUBGOAL_THEN
   `(r:A) IN ring_carrier K /\ ring_pow K r q = ring_of_int K a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[RING_POW; GSYM RING_POW_MUL] THEN
    SUBGOAL_THEN `k DIV q * q = k` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL THEN
    MAP_EVERY EXISTS_TAC
     [`subfield_generated (K:A ring) {z}`; `z:A`; `k:num`; `r:A`] THEN
    ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
                 RING_POW_SUBFIELD_GENERATED; RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(ring_of_int (K:A ring) n = ring_0 K)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&0:int) pow q = &0)` THEN
    ASM_REWRITE_TAC[INT_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K (ring_inv K (ring_of_int K n)) (r:A) IN
    ring_carrier(subfield_generated K {z})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `ring_carrier(K:A ring)`; `z:A`; `k:num`;
                   `q:num`] ROOTS_OF_UNITY_RING_ORDER_DIVISOR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; CARRIER_SUBRING_OF] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_mul K (ring_inv K (ring_of_int K n)) (r:A)`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_INT; RING_MUL_POW;
                 GSYM RING_INV_POW; GSYM RING_OF_INT_POW] THEN
    ASM_SIMP_TAC[FIELD_MUL_LINV; RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (SUBST1_TAC o CONJUNCT1)) THEN
    REPEAT(MATCH_MP_TAC IN_SUBFIELD_POW THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r:A = ring_mul K (ring_of_int K n)
                     (ring_mul K (ring_inv K (ring_of_int K n)) r)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_OF_INT; FIELD_MUL_RINV;
                 RING_MUL_LID];
    MATCH_MP_TAC IN_SUBFIELD_MUL THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_SQRT_PRIME: in a field M with an element z of order k,   *)
(* for an odd prime p that divides k, the number p* = (-1)^((p - 1)/2) p is  *)
(* a square. z^(k/p) has order p (RING_ORDER_POW), and the square of its     *)
(* Gauss sum, the sum of the (a/p) (z^(k/p))^a over a < p with the Jacobi    *)
(* symbol (a/p), is p* (QUADRATIC_GAUSS_SUM).                                *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_SQRT_PRIME = prove
 (`!(M:A ring) z k p.
      field M /\ z IN ring_carrier M /\ ring_order M z = k /\ ~(k = 0) /\
      prime p /\ ~(p = 2) /\ p divides k
      ==> ?y. y IN ring_carrier M /\
              ring_pow M y 2 =
              ring_of_int M (-- &1 pow ((p - 1) DIV 2) * &p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:A ring`; `ring_pow M (z:A) (k DIV p)`; `p:num`]
    QUADRATIC_GAUSS_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    MP_TAC(ISPECL [`M:A ring`; `z:A`; `m:num`] RING_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONV_TAC NUMBER_RULE; DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    DISCH_TAC THEN
    EXISTS_TAC
     `ring_sum M {a | a < p}
        (\a. ring_mul M (ring_of_int M (jacobi(a,p)))
                        (ring_pow M (ring_pow M (z:A) (k DIV p)) a))` THEN
    ASM_REWRITE_TAC[RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_SIGNED_PRIME_MOD_4: for an odd p the number (-1)^((p - 1)/2) p *)
(* is 1 modulo 4. For p = 2 m + 1 it is 4 j + 1 if m = 2 j, and -(4 j + 3)   *)
(* if m = 2 j + 1.                                                           *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_SIGNED_PRIME_MOD_4 = prove
 (`!p. ODD p ==> (-- &1 pow ((p - 1) DIV 2) * &p:int == &1) (mod &4)`,
  GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[SUC_SUB1; ARITH_RULE `(2 * m) DIV 2 = m`] THEN
  REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; GSYM INT_OF_NUM_SUC;
              GSYM INT_OF_NUM_MUL] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [EVEN_EXISTS]);
    FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [ODD_EXISTS] o
      GEN_REWRITE_RULE I [NOT_EVEN])] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_SQRT: in a field M with an element z of order k every    *)
(* integer s == 1 (mod 4) that divides k is a square. By induction on |s|.   *)
(* If |s| = 1 then s = 1. If not, s has a prime divisor p (PRIME_FACTOR); p  *)
(* is not 2, as s is odd, and p divides k. Let u = (-1)^((p - 1)/2), so      *)
(* u^2 = 1, u p == 1 (mod 4) (CYCLOTOMIC_SIGNED_PRIME_MOD_4) and u p is a    *)
(* square in M (CYCLOTOMIC_FIELD_SQRT_PRIME). With s = p d the number u d is *)
(* 1 modulo 4, divides k and is smaller than s in absolute value, as s is    *)
(* not 0; so it is a square in M, and s = (u p) (u d).                       *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_SQRT = prove
 (`!(M:A ring) z k s.
      field M /\ z IN ring_carrier M /\ ring_order M z = k /\ ~(k = 0) /\
      (s == &1) (mod &4) /\ s divides &k
      ==> ?y. y IN ring_carrier M /\ ring_pow M y 2 = ring_of_int M s`,
  MAP_EVERY X_GEN_TAC [`M:A ring`; `z:A`; `k:num`] THEN
  ASM_CASES_TAC `field(M:A ring)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(z:A) IN ring_carrier M` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_order M (z:A) = k` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN WF_INDUCT_TAC `num_of_int(abs(s:int))` THEN STRIP_TAC THEN
  ASM_CASES_TAC `num_of_int(abs(s:int)) = 1` THENL
   [EXISTS_TAC `ring_1 (M:A ring)` THEN
    REWRITE_TAC[RING_1; RING_POW_ONE] THEN
    SUBGOAL_THEN `s:int = &1`
     (fun th -> REWRITE_TAC[th; RING_OF_INT_1]) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num`) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    UNDISCH_TAC `(s:int == &1) (mod &4)` THEN
    REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `d:int` THEN
    MP_TAC(INT_ARITH `(d:int) <= -- &1 \/ &0 <= d`) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  REWRITE_TAC[num_divides] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`s:int`; `&2:int`; `&1:int`] (INTEGER_RULE
     `!s t x:int. (s == x) (mod (t * t)) /\ t divides s ==> t divides x`)) THEN
    ASM_REWRITE_TAC[INT_ARITH `&2 * &2:int = &4`; GSYM num_divides;
                    DIVIDES_ONE; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD p /\ p divides k /\ ~(s:int = &0)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_ODD];
      REWRITE_TAC[num_divides] THEN
      MAP_EVERY UNDISCH_TAC [`(&p:int) divides s`; `(s:int) divides &k`] THEN
      CONV_TAC INTEGER_RULE;
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `(&0:int) divides &k` THEN
      ASM_REWRITE_TAC[INT_DIVIDES_ZERO; INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `k:num`; `p:num`]
    CYCLOTOMIC_FIELD_SQRT_PRIME) THEN
  MP_TAC(SPEC `p:num` CYCLOTOMIC_SIGNED_PRIME_MOD_4) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `abs((-- &1:int) pow ((p - 1) DIV 2)) = &1 /\
    (-- &1:int) pow ((p - 1) DIV 2) * -- &1 pow ((p - 1) DIV 2) = &1`
  MP_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_MUL; INT_ABS_POW; INT_ABS_NEG; INT_ABS_NUM] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_POW_ONE];
    ALL_TAC] THEN
  SPEC_TAC(`(-- &1:int) pow ((p - 1) DIV 2)`,`u:int`) THEN GEN_TAC THEN
  STRIP_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(&p:int) divides s` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u * d:int`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM; INT_MUL_LID] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_LID] THEN
    MATCH_MP_TAC INT_LT_RMUL THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      REWRITE_TAC[GSYM INT_ABS_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(&p * &0:int = &0)` THEN REWRITE_TAC[INT_MUL_RZERO]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`u:int`; `&p:int`; `d:int`; `&4:int`] (INTEGER_RULE
       `!u p d n:int.
          u * u = &1 /\ (u * p == &1) (mod n) /\ (p * d == &1) (mod n)
          ==> (u * d == &1) (mod n)`)) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`(&p * d:int) divides &k`; `u * u:int = &1`] THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul M y1 y2:A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_POW; GSYM RING_OF_INT_MUL] THEN
  AP_TERM_TAC THEN UNDISCH_TAC `u * u:int = &1` THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_QUADRATIC_POLY_COEFF: the coefficients of the polynomial           *)
(* X^2 - (b X + c) over the integers, in the form in which                   *)
(* ANT/quadratic_split.ml writes it: 1, -b, -c in the degrees 2, 1, 0 (the   *)
(* COEFF_POLY clauses of Library/ringtheory.ml).                             *)
(* ------------------------------------------------------------------------- *)

let KUMMER_QUADRATIC_POLY_COEFF = prove
 (`!b c d.
      coeff d
       (ring_sub (poly_ring integer_ring (:1))
         (ring_pow (poly_ring integer_ring (:1))
           (poly_var integer_ring one) 2)
         (ring_add (poly_ring integer_ring (:1))
           (ring_mul (poly_ring integer_ring (:1))
             (poly_const integer_ring b) (poly_var integer_ring one))
           (poly_const integer_ring c))) =
      if d = 2 then &1 else if d = 1 then --b
      else if d = 0 then --c else &0`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `b:int`; `c:int`]
    QUADRATIC_POLY_IN_CARRIER) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_ADD; COEFF_POLY_LMUL;
               COEFF_POLY_VAR; COEFF_POLY_VARPOW; COEFF_POLY_CONST;
               RING_POWERSERIES_VAR; INTEGER_RING; IN_UNIV] THEN
  MAP_EVERY ASM_CASES_TAC [`d = 2`; `d = 1`; `d = 0`] THEN
  ASM_REWRITE_TAC[ARITH_EQ; INTEGER_RING_SUB] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* NUMBER_FIELD_QUADRATIC_EISENSTEIN: let y in a number field L satisfy      *)
(* y^2 = b y + c with integers b and c, and let a prime number p divide b    *)
(* and c while p^2 does not divide c. Then the ramification index over p of  *)
(* every prime ideal P of the integers of L that contains p is even.         *)
(* X^2 - (b X + c) is in Z[X], monic of degree 2 (QUADRATIC_POLY_IN_CARRIER, *)
(* QUADRATIC_POLY_DEG), has the root y (QUADRATIC_POLY_EXTEND) and is an     *)
(* Eisenstein polynomial at p (KUMMER_QUADRATIC_POLY_COEFF); for such a      *)
(* polynomial NUMBER_FIELD_EISENSTEIN_VALUATION gives 2 v_P(y) = e(P|p). It  *)
(* asks nothing of the degree of L.                                          *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_QUADRATIC_EISENSTEIN = prove
 (`!(L:A ring) y b c p P.
      number_field L /\ y IN ring_carrier L /\
      ring_pow L y 2 =
      ring_add L (ring_mul L (ring_of_int L b) y) (ring_of_int L c) /\
      prime p /\ &p divides b /\ &p divides c /\ ~(&p pow 2 divides c) /\
      prime_ideal (ring_of_integers L) P /\ ring_of_num L p IN P
      ==> 2 divides
          ramification_index (integer_ring,ring_of_integers L)
                             (ring_of_int L) P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `b:int`; `c:int`]
    QUADRATIC_POLY_IN_CARRIER) THEN
  MP_TAC(ISPECL [`integer_ring`; `b:int`; `c:int`] QUADRATIC_POLY_DEG) THEN
  MP_TAC(ISPECL [`integer_ring`; `L:A ring`; `ring_of_int (L:A ring)`; `y:A`;
                 `b:int`; `c:int`] QUADRATIC_POLY_EXTEND) THEN
  MP_TAC(SPECL [`b:int`; `c:int`] KUMMER_QUADRATIC_POLY_COEFF) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV; NOT_TRIVIAL_INTEGER_RING;
              RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC
   (`ring_sub (poly_ring integer_ring (:1))
      (ring_pow (poly_ring integer_ring (:1))
        (poly_var integer_ring one) 2)
      (ring_add (poly_ring integer_ring (:1))
        (ring_mul (poly_ring integer_ring (:1))
          (poly_const integer_ring b) (poly_var integer_ring one))
        (poly_const integer_ring c))`,
    `m:(1->num)->int`) THEN
  GEN_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `y:A`; `m:(1->num)->int`; `p:num`; `P:A->bool`]
    NUMBER_FIELD_EISENSTEIN_VALUATION) THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_ADD; RING_MUL; RING_OF_INT] THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_DIVIDES_RNEG] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_DIVIDES_RNEG]) THEN
    ASM_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
    CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_SQRT_CONVERSE: let M be a number field generated by an   *)
(* element z of order k, with k not divisible by 4, and let y in M have      *)
(* y^2 = s for an integer s with |s| squarefree. Then s == 1 (mod 4) and s   *)
(* divides k. Let a prime p divide s and let P be a prime of M above p       *)
(* (NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q). p^2 does not divide s, so e(P|p) is  *)
(* even (NUMBER_FIELD_QUADRATIC_EISENSTEIN with b = 0, c = s). If p did not  *)
(* divide k then e(P|p) = phi(1) = 1 (CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION   *)
(* with k = p^0 k), and if p = 2 then e(P|2) = 1                             *)
(* (KUMMER_2_CYCLOTOMIC_UNRAMIFIED). So p divides k and p is not 2: s        *)
(* divides k (SQUAREFREE_DIVIDES) and s is odd. Let s not be 1 modulo 4.     *)
(* y - 1 is a root of X^2 = -2 X + (s - 1); 2 divides s - 1                  *)
(* (INT_2_DIVIDES_SUB) and 4 does not: e(P|2) is even for a prime P above 2, *)
(* against e(P|2) = 1.                                                       *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_SQRT_CONVERSE = prove
 (`!(M:A ring) z k s y.
      number_field M /\ z IN ring_carrier M /\ ring_order M z = k /\
      subfield_generated M {z} = M /\ ~(4 divides k) /\
      squarefree(num_of_int(abs s)) /\
      y IN ring_carrier M /\ ring_pow M y 2 = ring_of_int M s
      ==> (s == &1) (mod &4) /\ s divides &k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime p /\ (&p:int) divides s ==> p divides k /\ ~(p = 2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:A ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
      CONJUNCT2) THEN
    MP_TAC(ISPECL [`M:A ring`; `y:A`; `&0:int`; `s:int`; `p:num`; `P:A->bool`]
      NUMBER_FIELD_QUADRATIC_EISENSTEIN) THEN
    ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_ADD_LZERO; RING_OF_INT;
                 INT_DIVIDES_0] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `squarefree(num_of_int(abs(s:int)))` THEN
      REWRITE_TAC[SQUAREFREE_PRIME] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
      REWRITE_TAC[num_divides; GSYM INT_OF_NUM_POW] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS];
      DISCH_TAC] THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC `p divides k` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`M:A ring`; `z:A`; `k:num`; `p:num`; `0`; `k:num`]
        CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION) THEN
      ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN
      DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[PHI_1] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `2 divides 1` THEN
      REWRITE_TAC[DIVIDES_ONE] THEN ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`M:A ring`; `z:A`; `k:num`; `P:A->bool`]
        KUMMER_2_CYCLOTOMIC_UNRAMIFIED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `2 divides 1` THEN REWRITE_TAC[DIVIDES_ONE] THEN ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ a ==> a /\ b`) THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_DIVIDES_LABS] THEN
    SUBGOAL_THEN `abs(s:int) = &(num_of_int(abs s))` SUBST1_TAC THENL
     [SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]; ALL_TAC] THEN
    REWRITE_TAC[GSYM num_divides] THEN ASM_SIMP_TAC[SQUAREFREE_DIVIDES] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    UNDISCH_TAC `p divides num_of_int(abs(s:int))` THEN
    REWRITE_TAC[num_divides] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&2:int) divides s)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN
    ASM_REWRITE_TAC[PRIME_2];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:A ring`; `2`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[PRIME_2; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
    CONJUNCT2) THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `k:num`; `P:A->bool`]
    KUMMER_2_CYCLOTOMIC_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:A ring`; `ring_sub M y (ring_1 M):A`; `-- &2:int`; `s - &1:int`; `2`;
    `P:A->bool`] NUMBER_FIELD_QUADRATIC_EISENSTEIN) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; PRIME_2; DIVIDES_ONE; ARITH_EQ] THEN
  REWRITE_TAC[INT_DIVIDES_RNEG; INT_DIVIDES_REFL; INT_2_DIVIDES_SUB] THEN
  ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_ONE; ARITH_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_NEG; RING_OF_INT_1;
                RING_OF_INT_OF_NUM] THEN
    UNDISCH_TAC `ring_pow M y 2 = ring_of_int (M:A ring) s` THEN
    MP_TAC(ISPECL [`M:A ring`; `s:int`] RING_OF_INT) THEN
    UNDISCH_TAC `(y:A) IN ring_carrier M` THEN
    SPEC_TAC(`ring_of_int (M:A ring) s`,`u:A`) THEN GEN_TAC THEN
    CONV_TAC RING_RULE;
    UNDISCH_TAC `~((s:int == &1) (mod &4))` THEN
    REWRITE_TAC[int_congruent; int_divides] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_ROOT_IN_CYCLOTOMIC_TWO: let t be a k-th root of an integer a, not  *)
(* 0, in a number field K with an element z of order k, let k be even and    *)
(* not divisible by 4, and a = s c^2 with |s| squarefree. Then t^(k/2) is in *)
(* M = Q(z) if and only if s == 1 (mod 4) and s divides k. r = t^(k/2) has   *)
(* r^2 = a = s c^2, and c is not 0. If r is in M then (r / c)^2 = s, and     *)
(* CYCLOTOMIC_FIELD_SQRT_CONVERSE applies to M. If s == 1 (mod 4) and s      *)
(* divides k then M has y with y^2 = s (CYCLOTOMIC_FIELD_SQRT), so           *)
(* r^2 = (y c)^2 and r is y c or - y c (INTEGRAL_DOMAIN_SQUARE_EQ).          *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOT_IN_CYCLOTOMIC_TWO = prove
 (`!(K:A ring) z t k a s c.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = k /\
      t IN ring_carrier K /\ ring_pow K t k = ring_of_int K a /\
      ~(a = &0) /\ EVEN k /\ ~(4 divides k) /\
      squarefree(num_of_int(abs s)) /\ a = s * c pow 2
      ==> (ring_pow K t (k DIV 2) IN ring_carrier(subfield_generated K {z}) <=>
           (s == &1) (mod &4) /\ s divides &k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(K:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(4 divides 0)` THEN
    REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `z IN ring_carrier(subfield_generated (K:A ring) {z})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `k:num`] CYCLOTOMIC_SUBFIELD_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`K:A ring`; `{z:A}`] SUBFIELD_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  ABBREV_TAC `r = ring_pow K (t:A) (k DIV 2)` THEN
  SUBGOAL_THEN
   `(r:A) IN ring_carrier K /\
    ring_pow K r 2 =
    ring_mul K (ring_of_int K s) (ring_pow K (ring_of_int K c) 2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_MUL; GSYM RING_OF_INT_POW;
                 GSYM RING_OF_INT_MUL] THEN
    SUBGOAL_THEN `k DIV 2 * 2 = k` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT; DIVIDES_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_int (K:A ring) c = ring_0 K)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(s * (&0:int) pow 2 = &0)` THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC CYCLOTOMIC_FIELD_SQRT_CONVERSE THEN
    MAP_EVERY EXISTS_TAC
     [`subfield_generated (K:A ring) {z}`; `z:A`;
      `ring_mul K (ring_inv K (ring_of_int K c)) (r:A)`] THEN
    ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
                 RING_POW_SUBFIELD_GENERATED; RING_OF_INT_SUBFIELD_GENERATED;
                 IN_SUBFIELD_MUL; IN_SUBFIELD_INV;
                 RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; RING_OF_INT] THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_of_int (K:A ring) c`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_of_int (K:A ring) c`] RING_INV) THEN
    REWRITE_TAC[RING_OF_INT] THEN
    SPEC_TAC(`ring_inv K (ring_of_int (K:A ring) c)`,`w:A`) THEN GEN_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `s:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`K:A ring`; `c:int`] RING_OF_INT) THEN
    SPEC_TAC(`ring_of_int (K:A ring) c`,`v:A`) THEN
    SPEC_TAC(`ring_of_int (K:A ring) s`,`u:A`) THEN
    REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {z}`; `z:A`; `k:num`; `s:int`]
    CYCLOTOMIC_FIELD_SQRT) THEN
  ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
               RING_POW_SUBFIELD_GENERATED;
               RING_OF_INT_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier K` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `r:A`; `ring_mul K y (ring_of_int K c):A`]
    INTEGRAL_DOMAIN_SQUARE_EQ) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_OF_INT;
               RING_MUL_POW] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(MATCH_MP_TAC IN_SUBFIELD_NEG THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC IN_SUBFIELD_MUL THEN
  ASM_REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_BASE_NONZERO: an integer a for which the primes q such that a is a *)
(* q-th power of an integer are the primes that divide an odd number h is    *)
(* not 0: 0 is the square of 0, and 2 does not divide h.                     *)
(* ------------------------------------------------------------------------- *)

let KUMMER_BASE_NONZERO = prove
 (`!a:int h. (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\ ODD h
             ==> ~(a = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `2`) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[PRIME_2; DIVIDES_2; GSYM NOT_ODD] THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `&0:int` THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_SQUAREFREE_PRODUCT: let d and e divide the squarefree number k,    *)
(* and for every prime q that divides k let d divide k/q if and only if q    *)
(* divides e. Then d e = k. For such a q, d divides k/q if and only if q     *)
(* does not divide d: k = q m with q prime to m (SQUAREFREE_MUL), and d      *)
(* divides q m. So q divides exactly one of d and e: they are coprime, d e   *)
(* divides k (DIVIDES_MUL), and k divides d e (SQUAREFREE_DIVIDES).          *)
(* ------------------------------------------------------------------------- *)

let KUMMER_SQUAREFREE_PRODUCT = prove
 (`!k d e. squarefree k /\ d divides k /\ e divides k /\
          (!q. prime q /\ q divides k ==> (d divides k DIV q <=> q divides e))
          ==> d * e = k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides k ==> (q divides d <=> ~(q divides e))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `q divides k` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ] THEN
    UNDISCH_TAC `squarefree(q * m)` THEN REWRITE_TAC[SQUAREFREE_MUL] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN STRIP_TAC THEN
    ASM_CASES_TAC `q divides d` THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[DIVIDES_TRANS];
      MP_TAC(SPECL [`q:num`; `d:num`] PRIME_COPRIME_EQ) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `d divides q * m` THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[COPRIME_PRIME_EQ] THEN
    ASM_MESON_TAC[DIVIDES_TRANS];
    ASM_SIMP_TAC[SQUAREFREE_DIVIDES] THEN SIMP_TAC[PRIME_DIVPROD_EQ] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_DEGREE: the degree of K = Q(z, t) for squarefree k:                *)
(* [K:Q] gcd(h,k) e = k phi(k), where the primes that divide h are the       *)
(* primes q for which a is a q-th power, h is odd, a = s c^2 with |s|        *)
(* squarefree, and e = 2 if k is even, s == 1 (mod 4) and s divides k, e = 1 *)
(* if not. k is not 0 and 4 does not divide it; a is not 0                   *)
(* (KUMMER_BASE_NONZERO). [K:Q] = phi(k) D with D = [K:M], M = Q(z)          *)
(* (KUMMER_OVER_CYCLOTOMIC), and t^m is in M if and only if D divides m      *)
(* (KUMMER_POWER_CYCLOTOMIC); so D divides k, as t^k = a. gcd(h,k) e divides *)
(* k, as gcd(h,k) is odd and e = 2 only for even k. Let a prime q divide k.  *)
(* If q = 2 then D divides k/2 if and only if s == 1 (mod 4) and s divides k *)
(* (KUMMER_ROOT_IN_CYCLOTOMIC_TWO), that is e = 2, that is 2 divides         *)
(* gcd(h,k) e. If q is odd then D divides k/q if and only if a is a q-th     *)
(* power (KUMMER_ROOT_IN_CYCLOTOMIC_ODD), that is q divides h, that is q     *)
(* divides gcd(h,k) e. So D gcd(h,k) e = k (KUMMER_SQUAREFREE_PRODUCT).      *)
(* ------------------------------------------------------------------------- *)

let KUMMER_DEGREE = prove
 (`!(K:A ring) z t k a h s.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = k /\
      t IN ring_carrier K /\ ring_pow K t k = ring_of_int K a /\
      subfield_generated K {z,t} = K /\ squarefree k /\
      (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\ ODD h /\
      squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2)
      ==> extension_degree (subfield_generated K {},K) I * gcd(h,k) *
          (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k then 2 else 1) =
          k * phi k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(k = 0) /\ ~(4 divides k)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SQUAREFREE_0]; ALL_TAC] THEN
    UNDISCH_TAC `squarefree k` THEN REWRITE_TAC[squarefree] THEN
    DISCH_THEN(MP_TAC o SPEC `2`) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 divides h)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_2; NOT_EVEN]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC KUMMER_BASE_NONZERO THEN EXISTS_TAC `h:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `k:num`; `a:int`]
    KUMMER_OVER_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `k:num`; `a:int`]
    KUMMER_POWER_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`extension_degree (subfield_generated (K:A ring) {z},K) I`,
           `d:num`) THEN
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "pow") THEN
  SUBGOAL_THEN
   `d * gcd(h,k) *
        (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k then 2 else 1) = k`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th] THEN
              REWRITE_TAC[MULT_AC]) THEN
  MATCH_MP_TAC KUMMER_SQUAREFREE_PRODUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "pow" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED];
    COND_CASES_TAC THEN REWRITE_TAC[MULT_CLAUSES; GCD] THEN
    MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[GCD; DIVIDES_2] THEN
    MP_TAC(SPEC `h:num` (CONJUNCT2 COPRIME_2)) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`2`,`n:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_GCD] THEN
  ASM_CASES_TAC `q = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `c:int`) THEN
    MP_TAC(ISPECL
     [`K:A ring`; `z:A`; `t:A`; `k:num`; `a:int`; `s:int`; `c:int`]
     KUMMER_ROOT_IN_CYCLOTOMIC_TWO) THEN
    ASM_REWRITE_TAC[GSYM DIVIDES_2] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DIVIDES_REFL; DIVIDES_ONE] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `k:num`; `a:int`; `q:num`]
    KUMMER_ROOT_IN_CYCLOTOMIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[DIVIDES_ONE; DIVIDES_PRIME_PRIME; PRIME_2] THEN
  ASM_MESON_TAC[PRIME_1]);;

prioritize_real();;
prioritize_num();;
