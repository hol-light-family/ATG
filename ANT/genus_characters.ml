(* ========================================================================= *)
(* Genus characters of the ideal class group of an imaginary quadratic       *)
(* field. Let k be a number field of degree 2 over its prime field with an   *)
(* element x such that x^2 = -n, n a squarefree natural number (k =          *)
(* Q(sqrt(-n))), O its ring of integers, N the ideal norm, [j] the class of  *)
(* a nonzero ideal j of O, Cl the class group of O and (m / d) the Jacobi    *)
(* symbol. For a natural number d and a set c of ideals of O,                *)
(*                                                                           *)
(*   genus_character k d c = 1 if c contains an ideal j with N(j) prime to d *)
(*                           and (N(j) / d) = 1, and -1 otherwise.           *)
(*                                                                           *)
(* For an odd divisor d of n this is a quadratic character of Cl:            *)
(*                                                                           *)
(*   GENUS_CHARACTER_VALUE      its value at [j] is (N(j) / d), for every    *)
(*                              nonzero ideal j with N(j) prime to d         *)
(*   GENUS_CHARACTER_MUL        it is a homomorphism of Cl to {1,-1}         *)
(*   GENUS_CHARACTER_1          the character of d = 1 is trivial (in every  *)
(*                              number field)                                *)
(*   GENUS_CHARACTER_PRODUCT    the product of the characters of d and e is  *)
(*                              the character of d e / gcd(d,e)^2            *)
(*   GENUS_CHARACTER_PRIME_TWO  if n == 7 (mod 8) and d == 1 (mod 4), the    *)
(*                              value at the class of a prime ideal above 2  *)
(*                              is 1 iff d == 1 (mod 8)                      *)
(*                                                                           *)
(* (for d == 1 (mod 4) it is the character of Cl that belongs to the         *)
(* unramified quadratic extension k(sqrt d) of k; that description is not    *)
(* proved here).                                                             *)
(*                                                                           *)
(* Auxiliary results of general use: if j + m r = r for an ideal j of finite *)
(* index in a ring r and a natural number m, the index of j is prime to m    *)
(* (GNC_IDEAL_NORM_COPRIME); every ideal class of a number field contains an *)
(* ideal with norm prime to a given m <> 0 (GNC_CLASS_REPRESENTATIVE); if    *)
(* m O is the product of two ideals of prime norm q in a number field, every *)
(* prime ideal that contains m has norm q (GNC_PRIME_FACTOR_NORM).           *)
(*                                                                           *)
(* Routes. The value: if [i] = [j] then i s(j) is principal, s the           *)
(* conjugation of k, because [s(j)] = [j]^-1 (QGN_CONJ_CLASS of              *)
(* ANT/quadratic_genus.ml), and N(i s(j)) = N(i) N(j). The norm m of a       *)
(* nonzero principal ideal satisfies a^2 + n b^2 = 4 m with integers a, b    *)
(* (QGN_PRINCIPAL_NORM_FORM), so for d = 2 t + 1 dividing n,                 *)
(* (a (t + 1))^2 == m (mod d), and (m / d) = 1 if m is prime to d            *)
(* (GNC_NORM_FORM_JACOBI, GNC_PRINCIPAL_JACOBI). Hence                       *)
(* (N(i) / d) (N(j) / d) = 1, and the two symbols are equal                  *)
(* (GNC_CLASS_JACOBI). Representatives: a class contains an ideal j with     *)
(* j + m O = O (NUMBER_FIELD_IDEAL_CLASS_COPRIME of ANT/classgroup.ml); if a *)
(* prime q divided m and N(j), the additive group of O/j would have an       *)
(* element of order q (Cauchy's theorem), which is 0 because q is a unit     *)
(* modulo j. The prime above 2: for n == 7 (mod 8), 2 O is the product of    *)
(* two prime ideals of norm 2 (QUADRATIC_FIELD_SPLIT_TWO of                  *)
(* ANT/quadratic_split.ml), a prime ideal that contains 2 contains one of    *)
(* them and has norm 2 (GNC_PRIME_TWO_NORM), and (2 / d) = 1 iff             *)
(* d == 1 (mod 8) for d == 1 (mod 4) (GNC_JACOBI_OF_2).                      *)
(*                                                                           *)
(* Sources: D. Hilbert, "Die Theorie der algebraischen Zahlkoerper", part 3  *)
(* (the character system of an ideal class of a quadratic field);            *)
(* D. A. Cox, "Primes of the form x^2 + n y^2", section 3 (genus theory, the *)
(* assigned characters).                                                     *)
(*                                                                           *)
(* Uses: Library/prime.ml (coprimality), Library/pocklington.ml              *)
(* (squarefree), Library/grouptheory.ml (CAUCHY_GROUP_THEOREM),              *)
(* Library/ringtheory.ml (quotient rings), Library/fieldtheory.ml            *)
(* (extension_degree), Library/galois.ml (galois_group),                     *)
(* Library/ring_groups.ml (ring_additive_group), ANT/ideal_arith.ml (ideal   *)
(* products), ANT/dedekind.ml, ANT/dedekind_struct.ml (ideal_class),         *)
(* ANT/ideal_norm.ml (IDEAL_NORM_MUL), ANT/numfield.ml,                      *)
(* ANT/ring_of_integers.ml, ANT/classgroup.ml, ANT/classgroup_group.ml (the  *)
(* class group), ANT/nf_decomposition.ml (the Galois group on the ideals of  *)
(* O), ANT/quadratic_ideals.ml (the conjugation), ANT/quadratic_split.ml,    *)
(* ANT/quadratic_genus.ml and Library/jacobi.ml (the Jacobi symbol).         *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/galois.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/quadratic_genus.ml";;
needs "Library/jacobi.ml";;

(* ------------------------------------------------------------------------- *)
(* The definition.                                                           *)
(* ------------------------------------------------------------------------- *)

let genus_character = new_definition
 `genus_character (k:A ring) (d:num) (c:(A->bool)->bool) =
        if ?j. j IN c /\
               coprime(ideal_norm (ring_of_integers k) j,d) /\
               jacobi(ideal_norm (ring_of_integers k) j,d) = &1
        then (&1:int) else -- &1`;;

(* ------------------------------------------------------------------------- *)
(* In any ring: if j + m r = r for an ideal j of finite index and a natural  *)
(* number m, then the index of j is prime to m.                              *)
(* ------------------------------------------------------------------------- *)

let GNC_IDEAL_NORM_COPRIME = prove
 (`!(r:A ring) (j:A->bool) (m:num).
        ring_ideal r j /\ FINITE(ring_carrier(quotient_ring r j)) /\
        ring_setadd r j (ideal_generated r {ring_of_num r m}) =
        ring_carrier r
        ==> coprime(ideal_norm r j,m)`,
  let lemma = RING_RULE
   `!(r:B ring) (u:B) (v:B) (w:B) (c:B).
        u IN ring_carrier r /\ v IN ring_carrier r /\
        w IN ring_carrier r /\ c IN ring_carrier r /\
        ring_mul r u c = ring_0 r /\
        ring_1 r = ring_mul r (ring_mul r u v) w
        ==> c = ring_0 r` in
  REPEAT STRIP_TAC THEN REWRITE_TAC[COPRIME_PRIME_EQ] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group(quotient_ring r (j:A->bool))`; `q:num`]
    CAUCHY_GROUP_THEOREM) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; GSYM ideal_norm; NOT_EXISTS_THM] THEN
  X_GEN_TAC `c:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group(quotient_ring r (j:A->bool))`;
                 `c:A->bool`] GROUP_POW_ELEMENT_ORDER) THEN
  MP_TAC(ISPECL [`ring_additive_group(quotient_ring r (j:A->bool))`;
                 `c:A->bool`] GROUP_ELEMENT_ORDER_EQ_1) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; GROUP_POW_RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN `~(q = 1)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_THEN `(q:num) divides m`
   (X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN
   `ring_1 r IN
    ring_setadd r (j:A->bool) (ideal_generated r {ring_of_num r (q * t)})`
  MP_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  SIMP_TAC[ring_setadd; IDEAL_GENERATED_SING; RING_OF_NUM; IN_ELIM_THM;
    ring_divides; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(c:A->bool = ring_0 (quotient_ring r j))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`ring_of_num (quotient_ring r (j:A->bool)) q`;
    `ring_of_num (quotient_ring r (j:A->bool)) t`;
    `ring_coset r (j:A->bool) y`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM; GSYM RING_OF_NUM_MUL] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th);
    GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_OF_NUM]) THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_ADD; RING_RULE
   `!(r:A ring) (a:A) (x:A).
        a IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_sub r (ring_add r a x) x = a`]);;

(* ------------------------------------------------------------------------- *)
(* Every ideal class of a number field contains an ideal whose norm is prime *)
(* to a given nonzero natural number.                                        *)
(* ------------------------------------------------------------------------- *)

let GNC_CLASS_REPRESENTATIVE = prove
 (`!(k:A ring) (c:(A->bool)->bool) (m:num).
        number_field k /\
        c IN group_carrier(class_group(ring_of_integers k)) /\ ~(m = 0)
        ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                ideal_class (ring_of_integers k) j = c /\
                coprime(ideal_norm (ring_of_integers k) j,m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  UNDISCH_TAC
   `(c:(A->bool)->bool) IN group_carrier(class_group(ring_of_integers k))` THEN
  ASM_SIMP_TAC[CLASS_GROUP; ideal_classes; IN_ELIM_THM; RING_OF_INTEGERS;
               LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `i:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `i:A->bool`;
    `ideal_generated (ring_of_integers k) {ring_of_num k m:A}`]
   NUMBER_FIELD_IDEAL_CLASS_COPRIME) THEN
  ASM_SMT_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
    RING_OF_INTEGERS; NUMBER_FIELD_RING_OF_NUM_EQ_0; IN_IDEAL_CLASS;
      IDEAL_CLASS_EQ; GNC_IDEAL_NORM_COPRIME;
    RING_OF_INTEGERS_FINITE_QUOTIENT; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* If a^2 + n b^2 = 4 m, d is an odd divisor of n and m is prime to d, then  *)
(* m is a square modulo d, so (m / d) = 1; hence (N(p) / d) = 1 for a        *)
(* nonzero principal ideal p of O with norm prime to d.                      *)
(* ------------------------------------------------------------------------- *)

let GNC_NORM_FORM_JACOBI = prove
 (`!(n:num) (d:num) (m:num) (a:int) (b:int).
        d divides n /\ ODD d /\ coprime(m,d) /\
        a pow 2 + &n * b pow 2 = &4 * &m
        ==> jacobi(m,d) = &1`,
  let lemma = INTEGER_RULE
   `!(a:int) (b:int) (n:int) (m:int) (t:int).
        (&2 * t + &1) divides n /\ a pow 2 + n * b pow 2 = &4 * m
        ==> ((a * (t + &1)) pow 2 == m) (mod (&2 * t + &1))` in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JACOBI_EQ_1 THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ODD d` THEN REWRITE_TAC[ODD_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
  EXISTS_TAC `num_of_int(abs(a * (&t + &1)))` THEN
  SIMP_TAC[num_congruent; GSYM INT_OF_NUM_POW; INT_OF_NUM_OF_INT; INT_ABS_POS;
    INT_POW2_ABS; GSYM INT_OF_NUM_SUC; GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC lemma THEN ASM_SMT_TAC[num_divides]);;

let GNC_PRINCIPAL_JACOBI = prove
 (`!(k:A ring) (x:A) (n:num) (d:num) (p:A->bool).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ d divides n /\ ODD d /\
        principal_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        coprime(ideal_norm (ring_of_integers k) p,d)
        ==> jacobi(ideal_norm (ring_of_integers k) p,d) = &1`,
  ASM_SMT_TAC[principal_ideal; IDEAL_GENERATED_EQ_0; RING_OF_INTEGERS;
    QGN_PRINCIPAL_NORM_FORM;
    GNC_NORM_FORM_JACOBI]);;

(* ------------------------------------------------------------------------- *)
(* The symbol (N(j) / d) depends only on the class of j, for ideals j with   *)
(* norm prime to d: if [i] = [j] and s is the conjugation of k then i s(j)   *)
(* is principal with norm N(i) N(j).                                         *)
(* ------------------------------------------------------------------------- *)

let GNC_CLASS_JACOBI = prove
 (`!(k:A ring) (x:A) (n:num) (d:num) (i:A->bool) (j:A->bool).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ d divides n /\ ODD d /\
        ring_ideal (ring_of_integers k) i /\ ~(i = {ring_0 k}) /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
        ideal_class (ring_of_integers k) i =
        ideal_class (ring_of_integers k) j /\
        coprime(ideal_norm (ring_of_integers k) i,d) /\
        coprime(ideal_norm (ring_of_integers k) j,d)
        ==> jacobi(ideal_norm (ring_of_integers k) i,d) =
            jacobi(ideal_norm (ring_of_integers k) j,d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL QUADRATIC_FIELD_CONJUGATION_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `s:A->A` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `s:A->A`; `j:A->bool`]
    GALOIS_GROUP_RING_OF_INTEGERS_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ABBREV_TAC `j':A->bool = IMAGE (s:A->A) j` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:A`; `n:num`; `d:num`;
    `ideal_prod (ring_of_integers k) (i:A->bool) j'`]
   GNC_PRINCIPAL_JACOBI) THEN
  ASM_SMT_TAC[COPRIME_LMUL; JACOBI_LMUL; JACOBI_CASES; IDEAL_CLASS_EQ_ID;
    RING_OF_INTEGERS; CLASS_GROUP_MUL; GROUP_MUL_RINV;
    IDEAL_CLASS_IN_CLASS_GROUP; NUMBER_FIELD_IDEAL_NORM_GALOIS_IMAGE;
      IDEAL_PROD_EQ_ZERO; IDEAL_NORM_MUL; RING_OF_INTEGERS_FINITE_QUOTIENT;
        QGN_CONJ_CLASS]);;

(* ------------------------------------------------------------------------- *)
(* The value of the character at the class of an ideal with norm prime to d. *)
(* ------------------------------------------------------------------------- *)

let GENUS_CHARACTER_VALUE = prove
 (`!(k:A ring) x n d j.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ d divides n /\ ODD d /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
        coprime(ideal_norm (ring_of_integers k) j,d)
        ==> genus_character k d (ideal_class (ring_of_integers k) j) =
            jacobi(ideal_norm (ring_of_integers k) j,d)`,
  ASM_SMT_TAC[genus_character; DEDEKIND_RING_OF_INTEGERS;
    DEDEKIND_IMP_INTEGRAL_DOMAIN; IN_IDEAL_CLASS; RING_OF_INTEGERS;
    GNC_CLASS_JACOBI; IDEAL_CLASS_EQ; IDEAL_CLASS_REFL; JACOBI_CASES;
    JACOBI_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The characters are homomorphisms of the class group to {1,-1}; the        *)
(* character of d = 1 is trivial; the product of the characters of d and e   *)
(* is the character of d e / gcd(d,e)^2.                                     *)
(* ------------------------------------------------------------------------- *)

let GENUS_CHARACTER_MUL = prove
 (`!(k:A ring) x n d a b.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ d divides n /\ ODD d /\
        a IN group_carrier(class_group(ring_of_integers k)) /\
        b IN group_carrier(class_group(ring_of_integers k))
        ==> (genus_character k d a = &1 \/ genus_character k d a = -- &1) /\
            genus_character k d
              (group_mul (class_group(ring_of_integers k)) a b) =
            genus_character k d a * genus_character k d b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[genus_character] THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  ASM_SMT_TAC[GNC_CLASS_REPRESENTATIVE; DEDEKIND_RING_OF_INTEGERS;
    DEDEKIND_IMP_INTEGRAL_DOMAIN; CLASS_GROUP_MUL; IDEAL_PROD_EQ_ZERO;
    RING_OF_INTEGERS; IDEAL_NORM_MUL; RING_OF_INTEGERS_FINITE_QUOTIENT;
    GENUS_CHARACTER_VALUE; RING_IDEAL_IDEAL_PROD; COPRIME_LMUL; JACOBI_LMUL]);;

let GENUS_CHARACTER_1 = prove
 (`!(k:A ring) a.
        number_field k /\
        a IN group_carrier(class_group(ring_of_integers k))
        ==> genus_character k 1 a = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[genus_character; COPRIME_1; JACOBI_1] THEN
  SUBGOAL_THEN `?j:A->bool. j IN a` (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  UNDISCH_TAC
   `(a:(A->bool)->bool) IN group_carrier(class_group(ring_of_integers k))` THEN
  ASM_SIMP_TAC[CLASS_GROUP; ideal_classes; IN_ELIM_THM;
               LEFT_IMP_EXISTS_THM] THEN
  ASM_SMT_TAC[IDEAL_CLASS_REFL]);;

let GENUS_CHARACTER_PRODUCT = prove
 (`!(k:A ring) x n d e a.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\
        d divides n /\ ODD d /\ e divides n /\ ODD e /\
        a IN group_carrier(class_group(ring_of_integers k))
        ==> genus_character k ((d * e) DIV (gcd(d,e) EXP 2)) a =
            genus_character k d a * genus_character k e a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_0; ODD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(A->bool)->bool`; `n:num`]
    GNC_CLASS_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN EXPAND_TAC "a" THEN
  MP_TAC(SPECL [`d:num`; `e:num`] GCD_COPRIME_EXISTS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d':num`; `e':num`] THEN
  ABBREV_TAC `g = gcd(d:num,e)` THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> UNDISCH_THEN t SUBST_ALL_TAC)
   [`(d:num) = d' * g`; `(e:num) = e' * g`] THEN
  SUBGOAL_THEN `((d' * g) * e' * g) DIV g EXP 2 = d' * e'` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE
     `(d' * g) * e' * g = g EXP 2 * d' * e'`] THEN
    ASM_SMT_TAC[DIV_MULT; EXP_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`ideal_norm (ring_of_integers k) (j:A->bool)`; `n:num`; `d':num`;
    `e':num`; `g:num`]
   (NUMBER_RULE
     `!(m:num) (n:num) (d':num) (e':num) (g:num).
        coprime(m,n) /\ (d' * g) divides n /\ (e' * g) divides n /\
        coprime(d',e')
        ==> (d' * e') divides n /\ coprime(m,d' * g) /\
            coprime(m,e' * g) /\ coprime(m,d' * e') /\ coprime(m,g)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD(d' * e')` ASSUME_TAC THENL
   [ASM_SMT_TAC[ODD_MULT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `n:num`] GENUS_CHARACTER_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPECL [`d' * e':num`; `j:A->bool`] th) THEN
    MP_TAC(SPECL [`e' * g:num`; `j:A->bool`] th) THEN
    MP_TAC(SPECL [`d' * g:num`; `j:A->bool`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[JACOBI_RMUL] THEN
  MP_TAC(SPECL [`ideal_norm (ring_of_integers k) (j:A->bool)`; `g:num`]
   (CONJUNCT2 JACOBI_SQUARED)) THEN
  ASM_REWRITE_TAC[EXP_2; JACOBI_RMUL] THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The prime ideals above 2 for n == 7 (mod 8). In a number field: if m O    *)
(* is the product of two ideals of prime norm q, a prime ideal that          *)
(* contains m has norm q. For d == 1 (mod 4), (2 / d) = 1 iff                *)
(* d == 1 (mod 8).                                                           *)
(* ------------------------------------------------------------------------- *)

let GNC_PRIME_FACTOR_NORM = prove
 (`!(k:A ring) (P:A->bool) (p1:A->bool) (p2:A->bool) (m:num) (q:num).
        ideal_generated (ring_of_integers k) {ring_of_num k m} =
        ideal_prod (ring_of_integers k) p1 p2 /\
        number_field k /\ ~(m = 0) /\
        ring_ideal (ring_of_integers k) p1 /\
        ring_ideal (ring_of_integers k) p2 /\
        ideal_norm (ring_of_integers k) p1 = q /\
        ideal_norm (ring_of_integers k) p2 = q /\ prime q /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k m IN P
        ==> ~(P = {ring_0 k}) /\ ideal_norm (ring_of_integers k) P = q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "prod") STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `m:num`] RING_OF_NUM) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p1:A->bool`; `p2:A->bool`]
    IDEAL_PROD_EQ_ZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  USE_THEN "prod" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` IDEAL_GENERATED_EQ_0) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ideal_prod (ring_of_integers k) (p1:A->bool) p2 SUBSET P`
  MP_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_MINIMAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_PROD_SUBSET_PRIME_IDEAL; RING_IDEAL_IMP_SUBSET] THEN
  ASM_SMT_TAC[IDEAL_NORM_SUBSET_DIVIDES; IDEAL_NORM_GT_1;
    RING_OF_INTEGERS_FINITE_QUOTIENT; prime_ideal; PROPER_IDEAL_ALT; prime]);;

let GNC_PRIME_TWO_NORM = prove
 (`!(k:A ring) (x:A) (n:num) (P:A->bool).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ (n == 7) (mod 8) /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k 2 IN P
        ==> ~(P = {ring_0 k}) /\ ideal_norm (ring_of_integers k) P = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QGN_NEG_SQUAREFREE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:A`; `-- &n:int`;
    `ring_div k (ring_add k (ring_1 k) x) (ring_of_num k 2):A`]
   QUADRATIC_FIELD_SPLIT_TWO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `(n == 7) (mod 8)` THEN
    REWRITE_TAC[num_congruent; int_congruent] THEN
    DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN EXISTS_TAC `--q - &1:int` THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_SMT_TAC[GNC_PRIME_FACTOR_NORM; PRIME_IMP_RING_IDEAL; PRIME_2]);;

let GNC_JACOBI_OF_2 = prove
 (`!d:num. (d == 1) (mod 4)
           ==> ODD d /\ (jacobi(2,d) = &1 <=> (d == 1) (mod 8))`,
  GEN_TAC THEN REWRITE_TAC[JACOBI_OF_2_CASES; CONG; EVEN_MOD; ODD_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`d:num`; `4`; `2`] MOD_MOD) THEN
  MP_TAC(SPECL [`d:num`; `2`; `2`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let GENUS_CHARACTER_PRIME_TWO = prove
 (`!(k:A ring) x n d P.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ (n == 7) (mod 8) /\ d divides n /\
        (d == 1) (mod 4) /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k 2 IN P
        ==> (genus_character k d (ideal_class (ring_of_integers k) P) = &1 <=>
             (d == 1) (mod 8))`,
  ASM_SIMP_TAC[GNC_JACOBI_OF_2; GNC_PRIME_TWO_NORM; GENUS_CHARACTER_VALUE;
    PRIME_IMP_RING_IDEAL; COPRIME_2]);;
