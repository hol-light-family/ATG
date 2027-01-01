(* ========================================================================= *)
(* The degree of the Kummer fields Q(zeta_k, a^(1/k)) for k = q^j a power of *)
(* a prime: for an odd prime q and an integer a that is not a q-th power,    *)
(* with the bases a and a^q, and for q = 2 with the bases 2 and 4; and three *)
(* facts on the cyclotomic fields of 2-power order that give the case of 2:  *)
(* they have a square root of 2 from the order 8 on, none below it, and no   *)
(* fourth root of 2.                                                         *)
(*                                                                           *)
(*   KUMMER_ODD_PRIME_POWER_DEGREE                                           *)
(*     |- !(K:A ring) z t q j a.                                             *)
(*          number_field K /\ z IN ring_carrier K /\                         *)
(*          ring_order K z = q EXP j /\ t IN ring_carrier K /\               *)
(*          ring_pow K t (q EXP j) = ring_of_int K a /\                      *)
(*          subfield_generated K {z,t} = K /\                                *)
(*          prime q /\ ODD q /\ ~(?n. a = n pow q)                           *)
(*          ==> extension_degree (subfield_generated K {},K) I =             *)
(*              q EXP j * phi(q EXP j)                                       *)
(*   KUMMER_ODD_PRIME_POWER_DEGREE_POW                                       *)
(*     |- !(K:A ring) z t q j a.                                             *)
(*          number_field K /\ z IN ring_carrier K /\                         *)
(*          ring_order K z = q EXP j /\ t IN ring_carrier K /\               *)
(*          ring_pow K t (q EXP j) = ring_of_int K (a pow q) /\              *)
(*          subfield_generated K {z,t} = K /\                                *)
(*          prime q /\ ODD q /\ ~(j = 0) /\ ~(?n. a = n pow q)               *)
(*          ==> extension_degree (subfield_generated K {},K) I * q =         *)
(*              q EXP j * phi(q EXP j)                                       *)
(*   KUMMER_2_POWER_DEGREE                                                   *)
(*     |- !(K:A ring) z t j.                                                 *)
(*          number_field K /\ z IN ring_carrier K /\                         *)
(*          ring_order K z = 2 EXP j /\ t IN ring_carrier K /\               *)
(*          ring_pow K t (2 EXP j) = ring_of_num K 2 /\                      *)
(*          subfield_generated K {z,t} = K /\ ~(j = 0)                       *)
(*          ==> extension_degree (subfield_generated K {},K) I =             *)
(*              if j = 1 then 2 else if j = 2 then 8 else 2 EXP (2 * j - 2)  *)
(*   KUMMER_4_POWER_DEGREE                                                   *)
(*     |- !(K:A ring) z t j.                                                 *)
(*          number_field K /\ z IN ring_carrier K /\                         *)
(*          ring_order K z = 2 EXP j /\ t IN ring_carrier K /\               *)
(*          ring_pow K t (2 EXP j) = ring_of_num K 4 /\                      *)
(*          subfield_generated K {z,t} = K /\ ~(j = 0)                       *)
(*          ==> extension_degree (subfield_generated K {},K) I =             *)
(*              if j = 1 then 1 else if j = 2 then 4 else 2 EXP (2 * j - 3)  *)
(*   KUMMER_PRIME_POWER_ORDER                                                *)
(*     |- !(K:A ring) z t q j a i.                                           *)
(*          number_field K /\ z IN ring_carrier K /\                         *)
(*          ring_order K z = q EXP j /\ t IN ring_carrier K /\               *)
(*          ring_pow K t (q EXP j) = ring_of_int K a /\                      *)
(*          subfield_generated K {z,t} = K /\ prime q /\                     *)
(*          ring_pow K t (q EXP i) IN                                        *)
(*          ring_carrier(subfield_generated K {z}) /\                        *)
(*          (~(i = 0)                                                        *)
(*           ==> ~(ring_pow K t (q EXP (i - 1)) IN                           *)
(*                 ring_carrier(subfield_generated K {z})))                  *)
(*          ==> extension_degree (subfield_generated K {},K) I =             *)
(*              q EXP i * phi(q EXP j)                                       *)
(*   CYCLOTOMIC_FIELD_SQRT_2                                                 *)
(*     |- !(M:A ring) z k.                                                   *)
(*          field M /\ z IN ring_carrier M /\ ring_order M z = k /\          *)
(*          ~(k = 0) /\ 8 divides k                                          *)
(*          ==> ?y. y IN ring_carrier M /\ ring_pow M y 2 = ring_of_num M 2  *)
(*   CYCLOTOMIC_FIELD_NO_SQRT_2                                              *)
(*     |- !(M:A ring) z m y.                                                 *)
(*          number_field M /\ z IN ring_carrier M /\                         *)
(*          ring_order M z = 2 EXP m /\ m <= 2 /\                            *)
(*          subfield_generated M {z} = M /\ y IN ring_carrier M              *)
(*          ==> ~(ring_pow M y 2 = ring_of_num M 2)                          *)
(*   CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2                                       *)
(*     |- !(M:A ring) z m w.                                                 *)
(*          number_field M /\ z IN ring_carrier M /\                         *)
(*          ring_order M z = 2 EXP m /\                                      *)
(*          subfield_generated M {z} = M /\ w IN ring_carrier M              *)
(*          ==> ~(ring_pow M w 4 = ring_of_num M 2)                          *)
(*                                                                           *)
(* In the usual notation. Let q be a prime number, k = q^j with j >= 1, and  *)
(* let K = Q(z, t) be a number field generated by a primitive k-th root of   *)
(* unity z and a k-th root t of an integer, as in Extras/kummer_fields.ml.   *)
(* Then                                                                      *)
(* - for q odd and t^k = a, where a is not the q-th power of an integer:     *)
(*   [K:Q] = k phi(k) (also for j = 0, where K = Q), which is                *)
(*   q^(2j-1) (q - 1) for j >= 1;                                            *)
(* - for q odd and t^k = a^q, with such an a: [K:Q] q = k phi(k), that is,   *)
(*   [K:Q] = q^(2j-2) (q - 1);                                               *)
(* - for q = 2 and t^k = 2: [K:Q] is 2 for j = 1, 8 for j = 2 and 2^(2j-2)   *)
(*   for j >= 3;                                                             *)
(* - for q = 2 and t^k = 4: [K:Q] is 1 for j = 1, 4 for j = 2 and 2^(2j-3)   *)
(*   for j >= 3.                                                             *)
(*                                                                           *)
(* Extras/kummer_degree.ml has the degree for squarefree k (KUMMER_DEGREE);  *)
(* the degree for every index k and every base is not proved here. The       *)
(* fields above are those of H. Hasse's computation of the density of the    *)
(* primes p for which a given prime q divides the order of a modulo p        *)
(* (H. Hasse, Mathematische Annalen 162 (1965), 74-76, for q odd, and        *)
(* Mathematische Annalen 166 (1966), 19-23, for q = 2 and the primes that    *)
(* divide a number 2^n + 1): a prime p that does not divide q a splits       *)
(* completely in Q(zeta_(q^j), a^(1/q^j)) if and only if p == 1 (mod q^j)    *)
(* and a^((p-1)/q^j) == 1 (mod p), and in the field of the index q^(j+1) for *)
(* the base a^q if and only if p == 1 (mod q^(j+1)) and the same congruence  *)
(* holds for a (KUMMER_SPLIT of Extras/kummer_fields.ml); the densities are  *)
(* sums and differences of the reciprocals of these degrees.                 *)
(*                                                                           *)
(* The theorems are about number fields alone: they use no hypothesis, and   *)
(* they are proved from HOL Light's library and the two Kummer files named   *)
(* above. In the statements:                                                 *)
(*                                                                           *)
(* - K, z, t, number_field, ring_order, ring_of_int, subfield_generated and  *)
(*   extension_degree are as in Extras/kummer_fields.ml: K is any number     *)
(*   field with such z and t, and                                            *)
(*   extension_degree (subfield_generated K {},K) I is the degree [K:Q].     *)
(*   ring_of_num K 2 and ring_of_num K 4 are the numbers 2 and 4 in K.       *)
(* - q EXP j and phi, Euler's function, are about natural numbers;           *)
(*   a = n pow q is about integers. In KUMMER_ODD_PRIME_POWER_DEGREE_POW the *)
(*   base is a pow q, and the theorem says what the degree times q is.       *)
(* - subfield_generated K {z} is the cyclotomic subfield Q(z) of K. In       *)
(*   KUMMER_PRIME_POWER_ORDER, t^(q^i) is the first of the elements t, t^q,  *)
(*   t^(q^2), ... that lies in it.                                           *)
(* - In the last three theorems M is a field with an element z of the given  *)
(*   order, and in the last two a number field generated by z                *)
(*   (subfield_generated M {z} = M): the field Q(z). ring_order M z = 0 says *)
(*   that z is no root of unity; CYCLOTOMIC_FIELD_SQRT_2 excludes it, since  *)
(*   8 divides 0.                                                            *)
(*                                                                           *)
(* The route. M = Q(z) is the cyclotomic subfield of K and D = [K:M];        *)
(* [K:Q] = phi(k) D (KUMMER_OVER_CYCLOTOMIC of Extras/kummer_fields.ml), and *)
(* t^m lies in M if and only if D divides m (KUMMER_POWER_CYCLOTOMIC of      *)
(* Extras/kummer_degree.ml).                                                 *)
(* - The degree as a first power (KUMMER_PRIME_POWER_ORDER). Let k = q^j. If *)
(*   t^(q^i) lies in M and, for i >= 1, t^(q^(i-1)) does not, then D divides *)
(*   q^i and not q^(i-1), so D = q^i (KUMMER_PRIME_POWER_DIVISOR) and        *)
(*   [K:Q] = q^i phi(q^j). The four degrees are cases of this.               *)
(* - q odd (KUMMER_ODD_PRIME_POWER_DEGREE,                                   *)
(*   KUMMER_ODD_PRIME_POWER_DEGREE_POW). For every odd q' that divides k,    *)
(*   t^(k/q') lies in M if and only if the base is the q'-th power of an     *)
(*   integer (KUMMER_ROOT_IN_CYCLOTOMIC_ODD of Extras/kummer_degree.ml). For *)
(*   the base a, t^(k/q) is not in M: i = j. For the base a^q, t^(k/q) is in *)
(*   M and, for j >= 2, t^(k/q^2) is not, since a^q = n^(q^2) would give     *)
(*   a = n^q, q being odd: i = j - 1.                                        *)
(* - -1 as a power (CYCLOTOMIC_FIELD_HALF_TURN). In an integral domain an    *)
(*   element z of the order 2 e has z^e = -1: the square of z^e is 1 and z^e *)
(*   is not 1.                                                               *)
(* - A square root of 2 (CYCLOTOMIC_FIELD_SQRT_2). If 8 divides the order k  *)
(*   of z then c = z^(k/8) has c^4 = -1, and                                 *)
(*   (c + c^7)^2 = c^2 + 2 c^8 + c^14 = 2.                                   *)
(* - No square root of 2 below the order 8 (CYCLOTOMIC_FIELD_NO_SQRT_2). For *)
(*   the orders 1 and 2 this is CYCLOTOMIC_FIELD_SQRT_CONVERSE of            *)
(*   Extras/kummer_degree.ml, as 2 is not 1 modulo 4. For the order 4,       *)
(*   z^2 = -1 and (1 + z)^2 = 2 z; so if y^2 = 2 then u = (1 + z) / y has    *)
(*   u^2 = z and the order 8, and Q(u), of the degree phi(8) = 4 over Q      *)
(*   (CYCLOTOMIC_SUBFIELD_DEGREE of ANT/cyclotomic_subfields.ml), would lie  *)
(*   in Q(z), of the degree phi(4) = 2.                                      *)
(* - No fourth root of 2 (CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2). Up to the      *)
(*   order 4 the square of such a root would be a square root of 2. From the *)
(*   order 8 on, let w^4 = 2 in M = Q(z). M is Galois over Q                 *)
(*   (CYCLOTOMIC_FIELD_GALOIS_EXTENSION of ANT/cyclotomic_galois.ml), and    *)
(*   its group G has an element g, the inversion that maps z to 1/z, which   *)
(*   commutes with G and inverts the fourth roots of unity of M              *)
(*   (CYCLOTOMIC_FIELD_INVERSION_ROOTS of Extras/kummer_degree.ml). For f in *)
(*   G, g(w) = w u and f(w) = w x with fourth roots of unity u and x         *)
(*   (KUMMER_ROOT_IMAGE of Extras/kummer_degree.ml), and g(f(w)) = f(g(w))   *)
(*   reads w u / x = w x f(u); so f(w^2 u) = w^2 x^2 f(u) = w^2 u. Hence     *)
(*   e = w^2 u is fixed by G: it is rational, and e^4 = w^8 u^4 = 4; so e is *)
(*   an integer n with n^4 = 4 (KUMMER_RATIONAL_ROOT_INTEGER of              *)
(*   Extras/kummer_degree.ml), and there is none                             *)
(*   (KUMMER_FOUR_NOT_FOURTH_POWER). (Q(w) is not normal over Q, and M is    *)
(*   abelian: the proof is the computation with the two automorphisms f and  *)
(*   g that must commute.)                                                   *)
(* - In K (KUMMER_CYCLOTOMIC_SUBFIELD, KUMMER_CYCLOTOMIC_SQRT_2). The        *)
(*   cyclotomic subfield M of K is a number field generated by z, in which z *)
(*   has its order; so the three facts hold for M, with the powers and the   *)
(*   numbers of K.                                                           *)
(* - The base 2 (KUMMER_2_POWER_DEGREE). For j <= 2, t^(2^(j-1)) is a square *)
(*   root of 2 and so not in M: i = j, and [K:Q] = 2^j phi(2^j). For j >= 3, *)
(*   M has a square root r of 2; t^(2^(j-1)) is r or -r and lies in M, and   *)
(*   t^(2^(j-2)) is a fourth root of 2 and does not: i = j - 1, and          *)
(*   [K:Q] = 2^(j-1) phi(2^j), which is 2^(2j-2).                            *)
(* - The base 4 (KUMMER_4_POWER_DEGREE). s = t^(2^(j-1)) has s^2 = 4, so it  *)
(*   is 2 or -2 and lies in M. For j = 1 this is t: i = 0. For j = 2, t is   *)
(*   not in M, since t or z t would be a square root of 2 (z^2 = -1): i = 1. *)
(*   For j >= 3 let e = 1 if s = 2 and e = z^(2^(j-3)) if s = -2, so that    *)
(*   e^4 s = 2 and 2 e^4 = s. With a square root r of 2 in M, t^(2^(j-2))    *)
(*   has the square s = (e^2 r)^2, so it is e^2 r or - e^2 r and lies in M;  *)
(*   and t^(2^(j-3)) does not, since e times it would be a fourth root of 2: *)
(*   i = j - 2, and [K:Q] = 2^(j-2) phi(2^j), which is 2^(2j-3).             *)
(*                                                                           *)
(* Everything here is from HOL Light's library, Extras/kummer_fields.ml      *)
(* (KUMMER_OVER_CYCLOTOMIC) and Extras/kummer_degree.ml                      *)
(* (KUMMER_POWER_CYCLOTOMIC, KUMMER_ROOT_IN_CYCLOTOMIC_ODD,                  *)
(* KUMMER_ROOT_IMAGE, CYCLOTOMIC_FIELD_INVERSION_ROOTS,                      *)
(* KUMMER_RATIONAL_ROOT_INTEGER, CYCLOTOMIC_FIELD_SQRT_CONVERSE); no other   *)
(* file of this repository is needed. Beside the theorems named above the    *)
(* proofs cite Library/prime.ml (DIVIDES_PRIMEPOW, DIVIDES_EXP_LE, PRIME_2,  *)
(* PRIME_IMP_NZ, PRIME_GE_2), Library/pocklington.ml (PHI_PRIMEPOW,          *)
(* PHI_PRIMEPOW_ALT, PRIME_IMP_SQUAREFREE), Library/ringtheory.ml            *)
(* (RING_POW_EQ_1, INTEGRAL_DOMAIN_SQUARE_EQ, RING_OF_NUM_EQ_0,              *)
(* RING_OF_INT_OF_NUM, RING_HOMOMORPHISM_MUL, RING_HOMOMORPHISM_POW,         *)
(* RING_POW_MUL, RING_MUL_POW, RING_INV_POW, FIELD_MUL_RINV,                 *)
(* FIELD_IMP_INTEGRAL_DOMAIN, RING_RULE), Library/fieldtheory.ml             *)
(* (EXTENSION_DEGREE_SUBFIELD_GENERATED_DIVIDES,                             *)
(* FIELD_EXTENSION_SUBFIELD_GENERATED, SUBFIELD_SUBFIELD_GENERATED,          *)
(* SUBFIELD_GENERATED_INC, SUBFIELD_GENERATED_IDEMPOT,                       *)
(* RING_ORDER_SUBFIELD_GENERATED, RING_POW_SUBFIELD_GENERATED,               *)
(* RING_OF_NUM_SUBFIELD_GENERATED, RING_OF_INT_IN_SUBFIELD_GENERATED and the *)
(* IN_SUBFIELD clauses), Library/galois.ml (GALOIS_GROUP_RING_HOMOMORPHISM,  *)
(* FIXED_FIELD_GALOIS_GROUP), ANT/numfield.ml (NUMBER_FIELD_IMP_FIELD),      *)
(* ANT/cyclotomic_galois.ml (SUBFIELD_GENERATED_INSERT_PRIME_SUBFIELD) and   *)
(* ANT/cyclotomic_subfields.ml (CYCLOTOMIC_SUBFIELD_DEGREE). Priority: real. *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/kummer_fields.ml";;
type_invention_error := false;;
needs "Extras/kummer_degree.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_galois.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfields.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* KUMMER_PRIME_POWER_DIVISOR: a divisor d of p^(n+1) that does not divide   *)
(* p^n is p^(n+1). d is p^i with i <= n + 1 (DIVIDES_PRIMEPOW), and i <= n   *)
(* is excluded.                                                              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_PRIME_POWER_DIVISOR = prove
 (`!p d n. prime p /\ d divides p EXP (n + 1) /\ ~(d divides p EXP n)
           ==> d = p EXP (n + 1)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `prime p` THEN ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
    (MP_TAC o SPEC `i:num` o REWRITE_RULE[NOT_EXISTS_THM])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_EXP_PRED: q^(j-1) q = q^j for j not 0.                             *)
(* ------------------------------------------------------------------------- *)

let KUMMER_EXP_PRED = prove
 (`!q j. ~(j = 0) ==> q EXP (j - 1) * q = q EXP j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `j = SUC(j - 1)`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; REWRITE_TAC[EXP] THEN MATCH_ACCEPT_TAC MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_PRIME_POWER_ORDER: let K = Q(z, t) be a number field with z of the *)
(* order q^j, q a prime, and t^(q^j) = a an integer. If t^(q^i) lies in      *)
(* M = Q(z) and, when i is not 0, t^(q^(i-1)) does not, then                 *)
(* [K:Q] = q^i phi(q^j). With D = [K:M], [K:Q] = phi(q^j) D                  *)
(* (KUMMER_OVER_CYCLOTOMIC), and t^m is in M if and only if D divides m      *)
(* (KUMMER_POWER_CYCLOTOMIC). So D divides q^i; for i = 0 it is 1, and for i *)
(* not 0 it does not divide q^(i-1), so it is q^i                            *)
(* (KUMMER_PRIME_POWER_DIVISOR).                                             *)
(* ------------------------------------------------------------------------- *)

let KUMMER_PRIME_POWER_ORDER = prove
 (`!(K:A ring) z t q j a i.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = q EXP j /\
      t IN ring_carrier K /\ ring_pow K t (q EXP j) = ring_of_int K a /\
      subfield_generated K {z,t} = K /\ prime q /\
      ring_pow K t (q EXP i) IN ring_carrier(subfield_generated K {z}) /\
      (~(i = 0)
       ==> ~(ring_pow K t (q EXP (i - 1)) IN
             ring_carrier(subfield_generated K {z})))
      ==> extension_degree (subfield_generated K {},K) I =
          q EXP i * phi(q EXP j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(q EXP j = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `q EXP j`; `a:int`]
    KUMMER_OVER_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  MAP_EVERY UNDISCH_TAC
   [`~(i = 0)
     ==> ~(ring_pow K (t:A) (q EXP (i - 1)) IN
           ring_carrier(subfield_generated K {z}))`;
    `ring_pow K (t:A) (q EXP i) IN
     ring_carrier(subfield_generated K {z})`] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `q EXP j`; `a:int`]
    KUMMER_POWER_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SPEC_TAC(`extension_degree (subfield_generated (K:A ring) {z},K) I`,
           `d:num`) THEN
  GEN_TAC THEN ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[EXP; DIVIDES_ONE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MULT_CLAUSES];
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `d:num`; `i - 1`] KUMMER_PRIME_POWER_DIVISOR) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> i - 1 + 1 = i`] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_ACCEPT_TAC MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_NOT_POWER_NONZERO: an integer that is not a q-th power, q not 0,   *)
(* is not 0, as 0 = 0^q (INT_POW_ZERO).                                      *)
(* ------------------------------------------------------------------------- *)

let KUMMER_NOT_POWER_NONZERO = prove
 (`!q (a:int). ~(q = 0) /\ ~(?n. a = n pow q) ==> ~(a = &0)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(?n:int. a = n pow q)` THEN
  REWRITE_TAC[] THEN EXISTS_TAC `&0:int` THEN
  ASM_REWRITE_TAC[INT_POW_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_ODD_PRIME_POWER_DEGREE: for an odd prime q, k = q^j and an integer *)
(* a that is not a q-th power, [K:Q] = k phi(k) for K = Q(z, t) with z of    *)
(* the order k and t^k = a. a is not 0 (KUMMER_NOT_POWER_NONZERO). t^k = a   *)
(* is in M = Q(z), and for j not 0, t^(q^(j-1)) = t^(k/q) is not             *)
(* (KUMMER_ROOT_IN_CYCLOTOMIC_ODD): the case i = j of                        *)
(* KUMMER_PRIME_POWER_ORDER.                                                 *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ODD_PRIME_POWER_DEGREE = prove
 (`!(K:A ring) z t q j (a:int).
      number_field K /\ z IN ring_carrier K /\ ring_order K z = q EXP j /\
      t IN ring_carrier K /\ ring_pow K t (q EXP j) = ring_of_int K a /\
      subfield_generated K {z,t} = K /\
      prime q /\ ODD q /\ ~(?n. a = n pow q)
      ==> extension_degree (subfield_generated K {},K) I =
          q EXP j * phi(q EXP j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[KUMMER_NOT_POWER_NONZERO; PRIME_IMP_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC KUMMER_PRIME_POWER_ORDER THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `t:A`; `a:int`] THEN
  ASM_REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `q EXP j`; `a:int`; `q EXP 1`]
    KUMMER_ROOT_IN_CYCLOTOMIC_ODD) THEN
  ASM_SIMP_TAC[DIV_EXP; EXP_EQ_0; PRIME_IMP_NZ; ODD_EXP; DIVIDES_EXP_LE;
               PRIME_GE_2; ARITH_RULE `1 <= j <=> ~(j = 0)`] THEN
  ASM_REWRITE_TAC[EXP_1]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_ODD_PRIME_POWER_DEGREE_POW: the same for the base a^q:             *)
(* [K:Q] q = k phi(k). a^q is not 0, as a is not (KUMMER_NOT_POWER_NONZERO). *)
(* t^(k/q) is in M, a^q being a q-th power. For j >= 2, t^(k/q^2) is not in  *)
(* M: if a^q = n^(q^2) = (n^q)^q then a = n^q, as q is odd                   *)
(* (INT_POW_EQ_ODD_EQ). So this is the case i = j - 1 of                     *)
(* KUMMER_PRIME_POWER_ORDER, [K:Q] = q^(j-1) phi(q^j), and q^(j-1) q = q^j   *)
(* (KUMMER_EXP_PRED).                                                        *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ODD_PRIME_POWER_DEGREE_POW = prove
 (`!(K:A ring) z t q j (a:int).
      number_field K /\ z IN ring_carrier K /\ ring_order K z = q EXP j /\
      t IN ring_carrier K /\
      ring_pow K t (q EXP j) = ring_of_int K (a pow q) /\
      subfield_generated K {z,t} = K /\
      prime q /\ ODD q /\ ~(j = 0) /\ ~(?n. a = n pow q)
      ==> extension_degree (subfield_generated K {},K) I * q =
          q EXP j * phi(q EXP j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `extension_degree (subfield_generated (K:A ring) {},K) I =
    q EXP (j - 1) * phi(q EXP j)`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[GSYM KUMMER_EXP_PRED] THEN REWRITE_TAC[MULT_AC]] THEN
  SUBGOAL_THEN `~((a:int) pow q = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_POW_EQ_0; KUMMER_NOT_POWER_NONZERO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC KUMMER_PRIME_POWER_ORDER THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `t:A`; `(a:int) pow q`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `q EXP j`; `(a:int) pow q`;
                 `q EXP 2`] KUMMER_ROOT_IN_CYCLOTOMIC_ODD) THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `q EXP j`; `(a:int) pow q`;
                 `q EXP 1`] KUMMER_ROOT_IN_CYCLOTOMIC_ODD) THEN
  ASM_SIMP_TAC[DIV_EXP; EXP_EQ_0; PRIME_IMP_NZ; ODD_EXP; DIVIDES_EXP_LE;
               PRIME_GE_2; ARITH_RULE `1 <= j <=> ~(j = 0)`] THEN
  REWRITE_TAC[EXP_1; ARITH_RULE `j - 1 - 1 = j - 2`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  CONJ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EXP_2; GSYM INT_POW_POW] THEN
  ASM_SIMP_TAC[INT_POW_EQ_ODD_EQ]);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_HALF_TURN: in an integral domain an element z of the     *)
(* order 2 e, e not 0, has z^e = -1. (z^e)^2 = z^(2 e) = 1, so z^e is 1 or   *)
(* -1 (INTEGRAL_DOMAIN_SQUARE_EQ), and it is not 1, as 2 e does not divide e *)
(* (RING_POW_EQ_1).                                                          *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_HALF_TURN = prove
 (`!(M:A ring) z e.
      integral_domain M /\ z IN ring_carrier M /\
      ring_order M z = 2 * e /\ ~(e = 0)
      ==> ring_pow M z e = ring_neg M (ring_1 M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:A ring`; `ring_pow M (z:A) e`; `ring_1 M:A`]
    INTEGRAL_DOMAIN_SQUARE_EQ) THEN
  ASM_SIMP_TAC[RING_POW; RING_1; GSYM RING_POW_MUL; RING_POW_ONE;
               RING_POW_EQ_1] THEN
  SUBGOAL_THEN `(2 * e) divides (e * 2) /\ ~((2 * e) divides e)`
   (fun th -> SIMP_TAC[th]) THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_SQRT_2: a field M with an element z of an order k that 8 *)
(* divides, k not 0, has a square root of 2. Let k = 8 x and c = z^x. z has  *)
(* the order 2 (4 x), so c^4 = z^(4 x) = -1 (CYCLOTOMIC_FIELD_HALF_TURN),    *)
(* and (c + c^7)^2 = c^2 + 2 c^8 + c^14 = 2 (RING_RULE).                     *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_SQRT_2 = prove
 (`!(M:A ring) z k.
      field M /\ z IN ring_carrier M /\ ring_order M z = k /\ ~(k = 0) /\
      8 divides k
      ==> ?y. y IN ring_carrier M /\ ring_pow M y 2 = ring_of_num M 2`,
  REWRITE_TAC[divides] THEN REPEAT STRIP_TAC THEN
  UNDISCH_THEN `k = 8 * x` SUBST_ALL_TAC THEN
  EXISTS_TAC
   `ring_add M (ring_pow M z x) (ring_pow M (ring_pow M z x) 7):A` THEN
  ASM_SIMP_TAC[RING_ADD; RING_POW] THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `x * 4`] CYCLOTOMIC_FIELD_HALF_TURN) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW_MUL] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `x:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_pow M (z:A) x`,`c:A`) THEN
  CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_NO_SQRT_2: the field M = Q(z) with z of the order 2^m,   *)
(* m <= 2, has no square root of 2. Let y^2 = 2.                             *)
(* - m = 2. z^2 = -1 (CYCLOTOMIC_FIELD_HALF_TURN), so (1 + z)^2 = 2 z, and   *)
(*   u = (1 + z) / y has u^2 = 2 z / 2 = z. Then u^8 = z^4 = 1 and u^4 = z^2 *)
(*   is not 1, so u has the order 8 (KUMMER_PRIME_POWER_DIVISOR). Q(u) has   *)
(*   the degree phi(8) = 4 over Q (CYCLOTOMIC_SUBFIELD_DEGREE), which        *)
(*   divides [M:Q] (EXTENSION_DEGREE_SUBFIELD_GENERATED_DIVIDES, with        *)
(*   SUBFIELD_GENERATED_INSERT_PRIME_SUBFIELD), and [M:Q] = phi(4) = 2.      *)
(*   (That phi of the order of a root of unity of a number field divides the *)
(*   degree of the field is NUMBER_FIELD_ROOT_OF_UNITY_PHI_DIVIDES of        *)
(*   ANT/roots_of_unity.ml in HOL Light's library; that file reads the unit  *)
(*   theorem, which the Kummer files do not need, so the step is made here   *)
(*   from the theorems named.)                                               *)
(* - m <= 1. 4 does not divide the order of z and 2 is squarefree, so 2      *)
(*   would be 1 modulo 4 (CYCLOTOMIC_FIELD_SQRT_CONVERSE).                   *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_NO_SQRT_2 = prove
 (`!(M:A ring) z m y.
      number_field M /\ z IN ring_carrier M /\ ring_order M z = 2 EXP m /\
      m <= 2 /\ subfield_generated M {z} = M /\ y IN ring_carrier M
      ==> ~(ring_pow M y 2 = ring_of_num M 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(M:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 2` THENL
   [UNDISCH_THEN `m = 2` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `?u:A. u IN ring_carrier M /\ ring_pow M u 2 = z`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_mul M (ring_add M (ring_1 M) z) (ring_inv M y):A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1; RING_INV; RING_MUL_POW;
                   GSYM RING_INV_POW] THEN
      SUBGOAL_THEN
       `ring_pow M (ring_add M (ring_1 M) z) 2 =
        ring_mul M (ring_of_num M 2) z:A`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`M:A ring`; `z:A`; `2`] CYCLOTOMIC_FIELD_HALF_TURN) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        UNDISCH_TAC `(z:A) IN ring_carrier M` THEN CONV_TAC RING_RULE;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`M:A ring`; `ring_of_num M 2:A`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO;
                      ARITH_EQ] THEN
      MP_TAC(ISPECL [`M:A ring`; `ring_of_num M 2:A`] RING_INV) THEN
      REWRITE_TAC[RING_OF_NUM] THEN
      SPEC_TAC(`ring_inv M (ring_of_num M 2:A)`,`v:A`) THEN
      UNDISCH_TAC `(z:A) IN ring_carrier M` THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_order M (u:A) = 2 EXP (2 + 1)` ASSUME_TAC THENL
     [MATCH_MP_TAC KUMMER_PRIME_POWER_DIVISOR THEN
      ASM_SIMP_TAC[GSYM RING_POW_EQ_1; PRIME_2] THEN
      REWRITE_TAC[ARITH_RULE `2 EXP (2 + 1) = 2 * 4 /\ 2 EXP 2 = 2 * 2`] THEN
      ASM_SIMP_TAC[RING_POW_MUL] THEN ASM_SIMP_TAC[RING_POW_EQ_1] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIVIDES_REFL] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated (M:A ring) {}`; `M:A ring`;
      `(u:A) INSERT IMAGE I (ring_carrier(subfield_generated (M:A ring) {}))`]
      EXTENSION_DEGREE_SUBFIELD_GENERATED_DIVIDES) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                    SUBFIELD_GENERATED_INSERT_PRIME_SUBFIELD;
                    SET_RULE `s SUBSET (x:A) INSERT s`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`M:A ring`; `z:A`; `2 EXP 2`]
      CYCLOTOMIC_SUBFIELD_DEGREE) THEN
    MP_TAC(ISPECL [`M:A ring`; `u:A`; `2 EXP (2 + 1)`]
      CYCLOTOMIC_SUBFIELD_DEGREE) THEN
    ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[PHI_PRIMEPOW; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC;
    MP_TAC(ISPECL [`M:A ring`; `z:A`; `2 EXP m`; `&2:int`; `y:A`]
      CYCLOTOMIC_FIELD_SQRT_CONVERSE) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
    SIMP_TAC[PRIME_IMP_SQUAREFREE; PRIME_2] THEN
    SUBGOAL_THEN `m = 0 \/ m = 1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM num_congruent; GSYM num_divides; CONG] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_FOUR_NOT_FOURTH_POWER: 4 is not the fourth power of an integer n:  *)
(* n^4 <= 1 for |n| <= 1, and n^4 >= 16 for |n| >= 2.                        *)
(* ------------------------------------------------------------------------- *)

let KUMMER_FOUR_NOT_FOURTH_POWER = prove
 (`!n:int. ~(n pow 4 = &4)`,
  GEN_TAC THEN
  DISJ_CASES_TAC(INT_ARITH `abs(n:int) <= &1 \/ &2 <= abs n`) THENL
   [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (INT_ARITH `abs(n:int) <= &1 ==> n = -- &1 \/ n = &0 \/ n = &1`)) THEN
    CONV_TAC INT_REDUCE_CONV;
    MP_TAC(ISPECL [`4`; `&2:int`; `abs(n:int)`] INT_POW_LE2) THEN
    ASM_REWRITE_TAC[INT_POS] THEN
    REWRITE_TAC[INT_RING `(x:int) pow 4 = (x pow 2) pow 2`; INT_POW2_ABS] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2: the field M = Q(z) with z of the order *)
(* 2^m has no fourth root of 2. Let w^4 = 2. For m <= 2, w^2 would be a      *)
(* square root of 2 (CYCLOTOMIC_FIELD_NO_SQRT_2). Let m >= 3; then 4 divides *)
(* the order of z, and w is not 0. M is Galois over Q                        *)
(* (CYCLOTOMIC_FIELD_GALOIS_EXTENSION), and its group G has an element g     *)
(* that commutes with G and inverts the fourth roots of unity of M           *)
(* (CYCLOTOMIC_FIELD_INVERSION_ROOTS). g(w) = w u with u^4 = 1               *)
(* (KUMMER_ROOT_IMAGE). Let e = w^2 u; e^4 = w^8 u^4 = 4. For f in G,        *)
(* f(w) = w x with x^4 = 1 (KUMMER_ROOT_IMAGE), and g(f(w)) = f(g(w)) reads  *)
(* (w u) / x = (w x) f(u); so f(e) = (w x)^2 f(u) = w^2 u = e. So e is fixed *)
(* by G and lies in Q (FIXED_FIELD_GALOIS_GROUP); hence it is the image of   *)
(* an integer n with n^4 = 4 (KUMMER_RATIONAL_ROOT_INTEGER), and there is    *)
(* none (KUMMER_FOUR_NOT_FOURTH_POWER).                                      *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2 = prove
 (`!(M:A ring) z m w.
      number_field M /\ z IN ring_carrier M /\ ring_order M z = 2 EXP m /\
      subfield_generated M {z} = M /\ w IN ring_carrier M
      ==> ~(ring_pow M w 4 = ring_of_num M 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(M:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  ASM_CASES_TAC `m <= 2` THENL
   [MP_TAC(ISPECL [`M:A ring`; `z:A`; `m:num`; `ring_pow M (w:A) 2`]
      CYCLOTOMIC_FIELD_NO_SQRT_2) THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_MUL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP m = 0) /\ 4 divides 2 EXP m` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    SUBST1_TAC(ARITH_RULE `4 = 2 EXP 2`) THEN
    SIMP_TAC[DIVIDES_EXP_LE; LE_REFL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w:A = ring_0 M)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow M (ring_0 M) 4 = ring_of_num (M:A ring) 2` THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    CONV_TAC(RAND_CONV SYM_CONV) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `2 EXP m`]
    CYCLOTOMIC_FIELD_GALOIS_EXTENSION) THEN
  MP_TAC(ISPECL [`M:A ring`; `z:A`; `2 EXP m`; `4`]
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
  MP_TAC(ISPECL [`M:A ring`; `g:A->A`; `w:A`; `4`; `&2:int`]
    KUMMER_ROOT_IMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?e:A. e IN ring_carrier M /\ ring_pow M e 4 = ring_of_int M (&4) /\
          !f:A->A. f IN G ==> f e = e`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_mul M (ring_pow M w 2) u:A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_pow M u 4 = ring_1 M:A`;
        `ring_pow M w 4 = ring_of_num (M:A ring) 2`;
        `(u:A) IN ring_carrier M`; `(w:A) IN ring_carrier M`] THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:A ring`; `f:A->A`; `w:A`; `4`; `&2:int`]
      KUMMER_ROOT_IMAGE) THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(x:A = ring_0 M)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow M (ring_0 M:A) 4 = ring_1 M` THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    REMOVE_THEN "ab" (MP_TAC o SPECL [`f:A->A`; `w:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`M:A ring`; `M:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`M:A ring`; `M:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`M:A ring`; `M:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_POW] THEN REPLICATE_TAC 3 (DISCH_THEN(K ALL_TAC)) THEN
    MP_TAC(ISPECL [`M:A ring`; `x:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`M:A ring`; `x:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:A->A) u IN ring_carrier M` MP_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv M (x:A)`,`x':A`) THEN
    SPEC_TAC(`(f:A->A) u`,`y:A`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:A) IN ring_carrier M`; `(u:A) IN ring_carrier M`;
      `(w:A) IN ring_carrier M`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (M:A ring) {}`; `M:A ring`]
    FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[IMAGE_I; EXTENSION; IN_FIXED_FIELD] THEN
  DISCH_THEN(MP_TAC o SPEC `e:A`) THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:A ring`; `e:A`; `4`; `&4:int`]
    KUMMER_RATIONAL_ROOT_INTEGER) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[KUMMER_FOUR_NOT_FOURTH_POWER]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_CYCLOTOMIC_SUBFIELD: let z have the order k, not 0, in a number    *)
(* field K. Then M = Q(z), written subfield_generated K {z}, is a number     *)
(* field (CYCLOTOMIC_SUBFIELD_DEGREE), its carrier is a subfield of K        *)
(* (SUBFIELD_SUBFIELD_GENERATED), z lies in it (SUBFIELD_GENERATED_INC) with *)
(* the order k (RING_ORDER_SUBFIELD_GENERATED), and z generates it           *)
(* (SUBFIELD_GENERATED_IDEMPOT). So the theorems on the fields Q(z) above    *)
(* apply to M; the powers and the numbers of M are those of K                *)
(* (RING_POW_SUBFIELD_GENERATED, RING_OF_NUM_SUBFIELD_GENERATED).            *)
(* ------------------------------------------------------------------------- *)

let KUMMER_CYCLOTOMIC_SUBFIELD = prove
 (`!(K:A ring) z k.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = k /\
      ~(k = 0)
      ==> number_field(subfield_generated K {z}) /\
          ring_carrier(subfield_generated K {z}) subfield_of K /\
          z IN ring_carrier(subfield_generated K {z}) /\
          ring_order (subfield_generated K {z}) z = k /\
          subfield_generated (subfield_generated K {z}) {z} =
          subfield_generated K {z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `z IN ring_carrier(subfield_generated (K:A ring) {z})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `k:num`] CYCLOTOMIC_SUBFIELD_DEGREE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; RING_ORDER_SUBFIELD_GENERATED;
               SUBFIELD_GENERATED_IDEMPOT]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_CYCLOTOMIC_SQRT_2: if 8 divides the order k, not 0, of z in a      *)
(* number field K, then M = Q(z) has an element r with r^2 = 2:              *)
(* CYCLOTOMIC_FIELD_SQRT_2 for the field M (KUMMER_CYCLOTOMIC_SUBFIELD).     *)
(* ------------------------------------------------------------------------- *)

let KUMMER_CYCLOTOMIC_SQRT_2 = prove
 (`!(K:A ring) z k.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = k /\
      ~(k = 0) /\ 8 divides k
      ==> ?r. r IN ring_carrier(subfield_generated K {z}) /\
              r IN ring_carrier K /\ ring_pow K r 2 = ring_of_num K 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `k:num`] KUMMER_CYCLOTOMIC_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {z}`; `z:A`; `k:num`]
    CYCLOTOMIC_FIELD_SQRT_2) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_POW_SUBFIELD_GENERATED;
               RING_OF_NUM_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:A` THEN SIMP_TAC[] THEN
  ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_2_POWER_DEGREE: for K = Q(z, t) with z of the order 2^j, j not 0,  *)
(* and t^(2^j) = 2: [K:Q] is 2 for j = 1, 8 for j = 2 and 2^(2j-2) for       *)
(* j >= 3. Let M = Q(z) (KUMMER_CYCLOTOMIC_SUBFIELD).                        *)
(* - j <= 2. t^(2^j) = 2 is in M, and y = t^(2^(j-1)) is not, as y^2 = 2     *)
(*   (CYCLOTOMIC_FIELD_NO_SQRT_2): the case i = j of                         *)
(*   KUMMER_PRIME_POWER_ORDER, [K:Q] = 2^j phi(2^j), which is 2 for j = 1    *)
(*   and 8 for j = 2.                                                        *)
(* - j = n + 3. M has an element r with r^2 = 2 (KUMMER_CYCLOTOMIC_SQRT_2).  *)
(*   s = t^(2^(n+2)) has s^2 = 2 = r^2, so s is r or -r                      *)
(*   (INTEGRAL_DOMAIN_SQUARE_EQ) and lies in M. t^(2^(n+1)) is not in M, as  *)
(*   its fourth power is 2 (CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2). This is the  *)
(*   case i = n + 2: [K:Q] = 2^(n+2) phi(2^(n+3)), and                       *)
(*   phi(2^(n+3)) = 2^(n+2).                                                 *)
(* ------------------------------------------------------------------------- *)

let KUMMER_2_POWER_DEGREE = prove
 (`!(K:A ring) z t j.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = 2 EXP j /\
      t IN ring_carrier K /\ ring_pow K t (2 EXP j) = ring_of_num K 2 /\
      subfield_generated K {z,t} = K /\ ~(j = 0)
      ==> extension_degree (subfield_generated K {},K) I =
          if j = 1 then 2 else if j = 2 then 8 else 2 EXP (2 * j - 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `2 EXP j`] KUMMER_CYCLOTOMIC_SUBFIELD) THEN
  ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j <= 2` THENL
   [SUBGOAL_THEN
     `extension_degree (subfield_generated (K:A ring) {},K) I =
      2 EXP j * phi(2 EXP j)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC KUMMER_PRIME_POWER_ORDER THEN
      MAP_EVERY EXISTS_TAC [`z:A`; `t:A`; `&2:int`] THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; PRIME_2] THEN
      REWRITE_TAC[GSYM RING_OF_INT_OF_NUM;
                  RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated (K:A ring) {z}`; `z:A`; `j:num`;
        `ring_pow K (t:A) (2 EXP (j - 1))`] CYCLOTOMIC_FIELD_NO_SQRT_2) THEN
      ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED;
                      RING_OF_NUM_SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[GSYM RING_POW_MUL; KUMMER_EXP_PRED];
      SUBGOAL_THEN `j = 1 \/ j = 2` (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
      SIMP_TAC[PHI_PRIMEPOW; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. j = n + 3` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - 3` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP (n + 2) * 2 = 2 EXP (n + 3) /\
    2 EXP (n + 1) * 4 = 2 EXP (n + 3) /\
    8 divides 2 EXP (n + 3)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[NUMBER_RULE `(8:num) divides x * 8`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (subfield_generated (K:A ring) {},K) I =
    2 EXP (n + 2) * phi(2 EXP (n + 3))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC KUMMER_PRIME_POWER_ORDER THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `t:A`; `&2:int`] THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; PRIME_2; ADD_EQ_0; ARITH_EQ;
                    ARITH_RULE `(n + 2) - 1 = n + 1`] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`K:A ring`; `z:A`; `2 EXP (n + 3)`]
        KUMMER_CYCLOTOMIC_SQRT_2) THEN
      ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`K:A ring`; `ring_pow K (t:A) (2 EXP (n + 2))`; `r:A`]
        INTEGRAL_DOMAIN_SQUARE_EQ) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW;
                   GSYM RING_POW_MUL] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBFIELD_NEG];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated (K:A ring) {z}`; `z:A`; `n + 3`;
        `ring_pow K (t:A) (2 EXP (n + 1))`]
        CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2) THEN
      ASM_SIMP_TAC[RING_POW_SUBFIELD_GENERATED;
                   RING_OF_NUM_SUBFIELD_GENERATED; GSYM RING_POW_MUL]];
    SIMP_TAC[PHI_PRIMEPOW_ALT; PRIME_2; ADD_EQ_0; ARITH_EQ;
             ARITH_RULE `~(n + 3 = 1) /\ ~(n + 3 = 2)`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MULT_CLAUSES; GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_4_POWER_DEGREE: for K = Q(z, t) with z of the order 2^j, j not 0,  *)
(* and t^(2^j) = 4: [K:Q] is 1 for j = 1, 4 for j = 2 and 2^(2j-3) for       *)
(* j >= 3. Let M = Q(z) (KUMMER_CYCLOTOMIC_SUBFIELD). s = t^(2^(j-1)) has    *)
(* s^2 = 4 = 2^2, so s is 2 or -2 (INTEGRAL_DOMAIN_SQUARE_EQ) and lies in M. *)
(* - j <= 2. This is the case i = j - 1 of KUMMER_PRIME_POWER_ORDER:         *)
(*   [K:Q] = 2^(j-1) phi(2^j), which is 1 for j = 1 and 4 for j = 2. For     *)
(*   j = 2 it has to be shown that t is not in M. t^2 = s. Let e = 1 if      *)
(*   s = 2 and e = z if s = -2, where z^2 = -1 (CYCLOTOMIC_FIELD_HALF_TURN); *)
(*   then (e t)^2 = 2, so e t is not in M (CYCLOTOMIC_FIELD_NO_SQRT_2), and  *)
(*   e is.                                                                   *)
(* - j = n + 3. z^(2^(n+2)) = -1 (CYCLOTOMIC_FIELD_HALF_TURN). Let e = 1 if  *)
(*   s = 2 and e = z^(2^n) if s = -2; e is in M, e^4 s = 2 and 2 e^4 = s. M  *)
(*   has an element r with r^2 = 2 (KUMMER_CYCLOTOMIC_SQRT_2). t^(2^(n+1))   *)
(*   has the square s = 2 e^4 = (e^2 r)^2, so it is e^2 r or - e^2 r         *)
(*   (INTEGRAL_DOMAIN_SQUARE_EQ) and lies in M. t^(2^n) is not in M, as e    *)
(*   times it has the fourth power e^4 s = 2                                 *)
(*   (CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2). This is the case i = n + 1:        *)
(*   [K:Q] = 2^(n+1) phi(2^(n+3)), and phi(2^(n+3)) = 2^(n+2).               *)
(* ------------------------------------------------------------------------- *)

let KUMMER_4_POWER_DEGREE = prove
 (`!(K:A ring) z t j.
      number_field K /\ z IN ring_carrier K /\ ring_order K z = 2 EXP j /\
      t IN ring_carrier K /\ ring_pow K t (2 EXP j) = ring_of_num K 4 /\
      subfield_generated K {z,t} = K /\ ~(j = 0)
      ==> extension_degree (subfield_generated K {},K) I =
          if j = 1 then 1 else if j = 2 then 4 else 2 EXP (2 * j - 3)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `2 EXP j`] KUMMER_CYCLOTOMIC_SUBFIELD) THEN
  ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow K (t:A) (2 EXP (j - 1)) = ring_of_num K 2 \/
    ring_pow K t (2 EXP (j - 1)) = ring_neg K (ring_of_num K 2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`K:A ring`; `ring_pow K (t:A) (2 EXP (j - 1))`; `ring_of_num K 2:A`]
      INTEGRAL_DOMAIN_SQUARE_EQ) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_OF_NUM;
                 GSYM RING_POW_MUL; KUMMER_EXP_PRED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `j <= 2` THENL
   [SUBGOAL_THEN
     `extension_degree (subfield_generated (K:A ring) {},K) I =
      2 EXP (j - 1) * phi(2 EXP j)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC KUMMER_PRIME_POWER_ORDER THEN
      MAP_EVERY EXISTS_TAC [`z:A`; `t:A`; `&4:int`] THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; PRIME_2] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
        REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_NEG;
                    RING_OF_INT_IN_SUBFIELD_GENERATED];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `j = 2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[RING_POW_1] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `?e:A. e IN ring_carrier(subfield_generated K {z}) /\
              ring_pow K (ring_mul K e t) 2 = ring_of_num K 2`
      STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(DISJ_CASES_TAC o CONV_RULE NUM_REDUCE_CONV o
          check (is_disj o concl))
        THENL
         [EXISTS_TAC `ring_1 K:A` THEN
          ASM_SIMP_TAC[IN_SUBFIELD_1; RING_MUL_LID];
          EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`K:A ring`; `z:A`; `2`]
            CYCLOTOMIC_FIELD_HALF_TURN) THEN
          ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
          CONV_TAC NUM_REDUCE_CONV THEN POP_ASSUM MP_TAC THEN
          MAP_EVERY UNDISCH_TAC
           [`(t:A) IN ring_carrier K`; `(z:A) IN ring_carrier K`] THEN
          CONV_TAC RING_RULE];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`subfield_generated (K:A ring) {z}`; `z:A`; `2`; `ring_mul K e t:A`]
        CYCLOTOMIC_FIELD_NO_SQRT_2) THEN
      ASM_SIMP_TAC[RING_POW_SUBFIELD_GENERATED;
                   RING_OF_NUM_SUBFIELD_GENERATED; LE_REFL; IN_SUBFIELD_MUL];
      SUBGOAL_THEN `j = 1 \/ j = 2` (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
      SIMP_TAC[PHI_PRIMEPOW; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. j = n + 3` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - 3` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[ARITH_RULE `(n + 3) - 1 = n + 2`] o
    check (is_disj o concl)) THEN
  SUBGOAL_THEN
   `2 EXP n * 4 = 2 EXP (n + 2) /\
    2 EXP (n + 1) * 2 = 2 EXP (n + 2) /\
    8 divides 2 EXP (n + 3)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[NUMBER_RULE `(8:num) divides x * 8`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `2 EXP (n + 2)`]
    CYCLOTOMIC_FIELD_HALF_TURN) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; EXP_EQ_0; ARITH_EQ] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `?e:A. e IN ring_carrier(subfield_generated K {z}) /\
          ring_mul K (ring_pow K e 4) (ring_pow K t (2 EXP (n + 2))) =
          ring_of_num K 2 /\
          ring_mul K (ring_pow K e 4) (ring_of_num K 2) =
          ring_pow K t (2 EXP (n + 2))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [EXISTS_TAC `ring_1 K:A` THEN
      ASM_SIMP_TAC[IN_SUBFIELD_1; RING_POW_ONE; RING_MUL_LID; RING_OF_NUM];
      EXISTS_TAC `ring_pow K (z:A) (2 EXP n)` THEN
      ASM_SIMP_TAC[IN_SUBFIELD_POW; GSYM RING_POW_MUL] THEN
      CONV_TAC RING_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier K` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (subfield_generated (K:A ring) {},K) I =
    2 EXP (n + 1) * phi(2 EXP (n + 3))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC KUMMER_PRIME_POWER_ORDER THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `t:A`; `&4:int`] THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; PRIME_2; ADD_EQ_0; ARITH_EQ;
                    ARITH_RULE `(n + 1) - 1 = n`] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`K:A ring`; `z:A`; `2 EXP (n + 3)`]
        KUMMER_CYCLOTOMIC_SQRT_2) THEN
      ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`K:A ring`; `ring_pow K (t:A) (2 EXP (n + 1))`;
        `ring_mul K (ring_pow K e 2) r:A`] INTEGRAL_DOMAIN_SQUARE_EQ) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_MUL;
                   RING_MUL_POW; GSYM RING_POW_MUL;
                   ARITH_RULE `2 * 2 = 4`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[IN_SUBFIELD_NEG; IN_SUBFIELD_MUL; IN_SUBFIELD_POW];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated (K:A ring) {z}`; `z:A`; `n + 3`;
        `ring_mul K e (ring_pow K t (2 EXP n)):A`]
        CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2) THEN
      ASM_SIMP_TAC[RING_POW_SUBFIELD_GENERATED;
                   RING_OF_NUM_SUBFIELD_GENERATED; IN_SUBFIELD_MUL;
                   RING_MUL_POW; RING_POW; GSYM RING_POW_MUL]];
    SIMP_TAC[PHI_PRIMEPOW_ALT; PRIME_2; ADD_EQ_0; ARITH_EQ;
             ARITH_RULE `~(n + 3 = 1) /\ ~(n + 3 = 2)`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MULT_CLAUSES; GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
