(* ========================================================================= *)
(* Genus points of a Heegner family on y^2 = x^3 - x and points of order 4.  *)
(*                                                                           *)
(* Let y be a family of points of E: y^2 = x^3 - x over the complex numbers, *)
(* indexed by the squarefree numbers d = 7 (mod 8) and the ideal classes a   *)
(* of the field Q(sqrt(-d)), with the property heegner_galois of             *)
(* Congruent/inputs.ml: the points y d a are rational over a finite Galois   *)
(* extension l of Q(sqrt(-d)) inside the algebraic numbers, and for every    *)
(* prime P of Q(sqrt(-d)) of degree one outside a finite set, every prime Q  *)
(* of l above P and every automorphism f of l with f x == x^N(P) (mod Q)     *)
(* for the integers x of l,  f(y d a) = y d (a [P]^-1). The genus point      *)
(* heegner_genus_point y d is the sum of the y d a over the squares a of     *)
(* the class group.                                                          *)
(*                                                                           *)
(*   HEEGNER_GENUS_POINTS_SUBGROUP: if N = 7 (mod 8) is squarefree and y     *)
(*   has this property for the divisors d = 7 (mod 8) of N, there is a       *)
(*   subgroup H of the group of the complex points of E that contains the    *)
(*   genus points of all these d and in which every point of 2-power order   *)
(*   is killed by 2.                                                         *)
(*                                                                           *)
(* Proof. Let F be a finite Galois extension of Q inside the algebraic       *)
(* numbers that contains the fields l of all the d (HGP_GALOIS_CLOSURE),     *)
(* p = 3 (mod 8) a prime that is a square modulo every prime factor of N     *)
(* and exceeds N and the norms of the exceptional primes (HGP_PRIME_EXISTS,  *)
(* from REALIZE_LEGBITS_MOD8), Q a prime of F above p, and sg an             *)
(* automorphism of F with sg x == x^p (mod Q) for the integers x of F        *)
(* (HGP_FROBENIUS_EXISTS, at any prime, ramified or not). H is the group of  *)
(* the points of E over F that sg fixes. If z in F is a square root of an    *)
(* integer a prime to p, then sg z = z or sg z = -z according as a is a      *)
(* square modulo p or not (HGP_FROBENIUS_SQRT). So sg fixes sqrt(-d): -d is  *)
(* a square modulo p by quadratic reciprocity (HGP_EULER_DIVISOR). Then sg   *)
(* restricts to an automorphism of l over Q(sqrt(-d)) with the Frobenius     *)
(* congruence modulo Q INTER l (HGP_FROBENIUS_RESTRICT), and the prime P of  *)
(* Q(sqrt(-d)) below Q has norm p (HGP_QUADRATIC_PRIME_NORM), so sg maps     *)
(* y d a to y d (a [P]^-1). The class of P is a square                       *)
(* (GENUS_CLASS_PRIME_SQUARE of Elliptic/genustheory.ml), and a sum over     *)
(* the squares is invariant under translation by a square: sg fixes the      *)
(* genus point (HGP_GENUS_POINT_FIXED). A point of order 4 of E has first    *)
(* coordinate x with x^2 = -1 or (x - 1)^2 = 2 or (x + 1)^2 = 2              *)
(* (TYZ_CURVE_FOUR_TORSION of Congruent/imqfield.ml), and sg maps a square   *)
(* root of -1 or of 2 to its negative, as -1 and 2 are not squares modulo    *)
(* p: sg fixes no point of order 4 (HGP_FOUR_TORSION), so a point of H of    *)
(* 2-power order is killed by 2 (HGP_TWO_POWER_TORSION).                     *)
(*                                                                           *)
(* Lemmas of general use: HGP_GALOIS_CLOSURE (a finite Galois extension of   *)
(* the prime field containing finitely many number fields), HGP_FROBENIUS_   *)
(* EXISTS, HGP_FROBENIUS_SQRT, HGP_PRIME_BELOW, HGP_FROBENIUS_RESTRICT,      *)
(* HGP_QUADRATIC_PRIME_NORM, HGP_SUM_SUBGROUP_TRANSLATE,                     *)
(* HGP_SUM_SUBGROUP_FIXED, HGP_FIXED_SUBGROUP, HGP_TWO_POWER_TORSION.        *)
(*                                                                           *)
(* Sources: Y. Tian, X. Yuan, S. Zhang, "Genus periods, genus points and     *)
(* congruent number problem", Asian J. Math. 21 (2017) (the genus points and *)
(* the 2-power torsion of E over the field they generate); B. Gross,         *)
(* "Heegner points on X_0(N)" (1984), (4.2) (the Galois action);             *)
(* J. Neukirch, "Algebraic Number Theory", Chap. I, section 9 (Frobenius     *)
(* automorphisms).                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

needs "Congruent/imqfield.ml";;
needs "Elliptic/genustheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/galois.ml";;
needs "Multivariate/complex_field.ml";;
needs "Library/jacobi.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/quadratic_split.ml";;
needs "Elliptic/tyzgenus.ml";;
needs "Congruent/inputs.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A finite Galois extension of the prime field, inside a field c with       *)
(* qbar_setting c, that contains finitely many given number fields and       *)
(* finitely many given elements.                                             *)
(* ------------------------------------------------------------------------- *)

let HGP_GALOIS_CLOSURE_1 = prove
 (`!(c:C ring) l0.
        qbar_setting c /\ l0 subfield_of c /\
        number_field(subfield_generated c l0)
        ==> ?e. e IN finite_galois_subfields(subfield_generated c {},c) I /\
                l0 SUBSET e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated (c:C ring) {}`; `c:C ring`;
                 `l0:C->bool`] FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IMAGE_I; PRIME_SUBFIELD_MINIMAL; number_field;
     PRIME_SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated (c:C ring) {}`; `c:C ring`;
                 `b:C->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[SUBFIELD_GENERATED_MINIMAL;
    IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I]);;

let HGP_GALOIS_CLOSURE = prove
 (`!(c:C ring) u s.
        qbar_setting c /\
        FINITE u /\
        (!l. l IN u
             ==> l subfield_of c /\ number_field(subfield_generated c l)) /\
        FINITE s /\ s SUBSET ring_carrier c
        ==> ?e. e IN finite_galois_subfields(subfield_generated c {},c) I /\
                (!l. l IN u ==> l SUBSET e) /\ s SUBSET e`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  X_GEN_TAC `s:C->bool` THEN
  ASM_CASES_TAC `qbar_setting(c:C ring)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `FINITE(s:C->bool)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(s:C->bool) SUBSET ring_carrier c` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_SUBFIELDS_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l0:C->bool`; `u:(C->bool)->bool`] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HGP_GALOIS_CLOSURE_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated (c:C ring) {}`; `c:C ring`;
                 `e1:C->bool`; `e2:C->bool`]
                FINITE_GALOIS_SUBFIELDS_UPPER_BOUND) THEN
  ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius automorphism at a prime Q above p of a number field that is   *)
(* Galois over its prime field: sg x == x^p (mod Q) for all integers x. No   *)
(* hypothesis on the ramification of Q.                                      *)
(* ------------------------------------------------------------------------- *)

let HGP_FROBENIUS_EXISTS = prove
 (`!(k:A ring) Q p.
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        prime p /\ prime_ideal (ring_of_integers k) Q /\
        ring_of_num k p IN Q
        ==> ?sg. sg IN group_carrier
                        (galois_group (subfield_generated k {},k) I) /\
                 !x. x IN ring_carrier(ring_of_integers k)
                     ==> ring_sub k (sg x) (ring_pow k x p) IN Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(ISPECL [`k:A ring`; `&p:int`]
    PRIME_SUBFIELD_IDEAL_NORM_INTEGER) THEN
  ASM_SIMP_TAC[RING_OF_INT_OF_NUM; INT_OF_NUM_EQ; PRIME_IMP_NZ; INT_ABS_NUM;
               NUM_OF_INT_OF_NUM] THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (k:A ring) {}))
           {ring_of_num k p}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
                 `P0:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; FIELD_SUBFIELD_GENERATED;
    RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED; RING_HOMOMORPHISM_I;
      SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
                 `P0:A->bool`; `Q:A->bool`] IDEAL_NORM_RESIDUE_IMAGE) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; FIELD_SUBFIELD_GENERATED;
    RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED; RING_HOMOMORPHISM_I;
      SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
                 `ring_of_integers k:A ring`; `Q:A->bool`]
    DECOMPOSITION_GROUP_FROBENIUS_EXISTS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The action of such an automorphism on a square root z of an integer a     *)
(* prime to p, p odd: sg z = e z, where e = 1 or -1 is the residue of        *)
(* a^((p-1)/2) modulo p.                                                     *)
(* ------------------------------------------------------------------------- *)

let HGP_FROBENIUS_SQRT = prove
 (`!(k:A ring) Q p sg z a e.
        number_field k /\
        prime_ideal (ring_of_integers k) Q /\
        prime p /\ ~(p = 2) /\ ring_of_num k p IN Q /\
        ring_homomorphism(k,k) sg /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (sg x) (ring_pow k x p) IN Q) /\
        z IN ring_carrier k /\ ring_pow k z 2 = ring_of_int k a /\
        ~(&p divides a) /\ (e = &1 \/ e = -- &1) /\
        (a pow ((p - 1) DIV 2) == e) (mod &p)
        ==> sg z = ring_mul k (ring_of_int k e) z`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `Q:A->bool`; `p:num`; `a:int`; `e:int`;
    `z:A`; `(sg:A->A) z`] QGN_SQRT_CONGRUENCE) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; INTEGRAL_DOMAIN_RING_OF_INTEGERS;
    NUMBER_FIELD_IMP_FIELD; PRIME_IMP_PROPER_IDEAL; QGN_SQRT_INTEGER;
    RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_INT;
    RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The prime below Q in a subfield, and the restriction of a Frobenius       *)
(* automorphism sg at Q that fixes a set s to a subfield l that is normal    *)
(* over the field generated by s: an automorphism of l over that field with  *)
(* the Frobenius congruence modulo the prime below Q.                        *)
(* ------------------------------------------------------------------------- *)

let HGP_PRIME_BELOW = prove
 (`!(k:A ring) s Q p.
        number_field k /\ s subfield_of k /\ prime p /\
        prime_ideal (ring_of_integers k) Q /\ ring_of_num k p IN Q
        ==> prime_ideal (ring_of_integers(subfield_generated k s))
                        (Q INTER s) /\
            ~(Q INTER s = {ring_0 k}) /\
            ring_of_num k p IN Q INTER s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (k:A ring) {}))
           {ring_of_num k p}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `Q:A->bool`))) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
                 `s:A->bool`; `P0:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_INTERMEDIATE) THEN
  ASM_SMT_TAC[FIELD_SUBFIELD_GENERATED; IMAGE_I; PRIME_SUBFIELD_MINIMAL;
    RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED; RING_HOMOMORPHISM_I;
    SUBFIELD_GENERATED; IN_SUBRING_NUM; SUBFIELD_IMP_SUBRING_OF]);;

let HGP_FROBENIUS_RESTRICT = prove
 (`!(k:A ring) s l Q p sg.
        number_field k /\ l subfield_of k /\ s SUBSET l /\
        normal_extension(subfield_generated k s,subfield_generated k l) I /\
        sg IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!x. x IN s ==> sg x = x) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (sg x) (ring_pow k x p) IN Q)
        ==> ?f. f IN group_carrier
                      (galois_group
                        (subfield_generated k s,subfield_generated k l) I) /\
                (!x. x IN l ==> f x = sg x) /\
                (!x. x IN ring_carrier
                           (ring_of_integers(subfield_generated k l))
                     ==> ring_sub k (f x) (ring_pow k x p) IN Q INTER l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(sg:A->A) IN
    group_carrier(galois_group(subfield_generated k s,k) I)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED] THEN
    ASM_MESON_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) s`; `k:A ring`;
                 `l:A->bool`] GALOIS_GROUP_RESTRICTION_NORMAL) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `sg:A->A`)
   (MP_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:A->A` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC `\x. if x IN l then (sg:A->A) x else x` THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED; IN_INTER;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_SUBFIELD_SUB THEN ASM_SIMP_TAC[IN_SUBFIELD_POW] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a quadratic field generated by a square root of d, a prime ideal above *)
(* an odd prime p modulo which d is a nonzero square has norm p.             *)
(* ------------------------------------------------------------------------- *)

let HGP_QUADRATIC_PRIME_NORM = prove
 (`!(k:A ring) x d p y P.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\
        squarefree(num_of_int(abs d)) /\ ~(d = &1) /\
        prime p /\ ~(p = 2) /\ ~(&p divides d) /\
        (y pow 2 == d) (mod &p) /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P
        ==> ideal_norm (ring_of_integers k) P = p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL QUADRATIC_FIELD_SPLIT_ODD_PRIME) THEN
  ASM_SMT_TAC[GNC_PRIME_FACTOR_NORM; PRIME_IMP_RING_IDEAL; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary prime: p = 3 (mod 8), beyond any bound, a square modulo     *)
(* every prime factor of the odd number N. Then -1 and 2 are not squares     *)
(* modulo p, and -d is a nonzero square modulo p for every divisor d = 3     *)
(* (mod 4) of N (quadratic reciprocity), in the form of Euler's criterion.   *)
(* ------------------------------------------------------------------------- *)

let HGP_PRIME_EXISTS = prove
 (`!N B. ODD N
         ==> ?p. prime p /\ B < p /\ (p == 3) (mod 8) /\
                 !q. prime q /\ q divides N ==> ~legbit q (&p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{q | prime q /\ q divides N}`; `\q:num. F`; `3`; `B:num`]
    REALIZE_LEGBITS_MOD8) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SPECIAL_DIVISORS; EVEN_EXISTS; divides];
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

let HGP_EULER_3_MOD_8 = prove
 (`!p. prime p /\ (p == 3) (mod 8)
       ==> ~(p = 2) /\ ODD((p - 1) DIV 2) /\
           ((-- &1:int) pow ((p - 1) DIV 2) == -- &1) (mod &p) /\
           ((&2:int) pow ((p - 1) DIV 2) == -- &1) (mod &p)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` SGA_P3MOD8) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD p /\ ODD((p - 1) DIV 2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD; SRY_ODD_MOD4; TZG_CONG8_3]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_POW_NEG; GSYM NOT_ODD; INT_POW_ONE; INT_CONG_REFL] THEN
  MP_TAC(SPECL [`2`; `p:num`] JACOBI_EULER) THEN
  ASM_REWRITE_TAC[JACOBI_OF_2_CASES; GSYM NOT_ODD] THEN
  CONV_TAC INTEGER_RULE);;

let HGP_CONG_7_MOD_8 = prove
 (`!d. (d == 7) (mod 8) ==> ~(d = 0) /\ ODD d /\ (d == 3) (mod 4)`,
  GEN_TAC THEN REWRITE_TAC[CONG; ODD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`d:num`; `4`; `2`] MOD_MOD) THEN
  MP_TAC(SPECL [`d:num`; `2`; `4`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let HGP_EULER_DIVISOR = prove
 (`!N p d. ~(N = 0) /\ prime p /\ N < p /\ (p == 3) (mod 8) /\
           (!q. prime q /\ q divides N ==> ~legbit q (&p)) /\
           d divides N /\ (d == 3) (mod 4)
           ==> ~((&p:int) divides -- &d) /\
               ((-- &d:int) pow ((p - 1) DIV 2) == &1) (mod &p) /\
               ?y:int. (y pow 2 == -- &d) (mod &p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` HGP_EULER_3_MOD_8) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~(d = 0) /\ d < p /\ ODD d /\ ODD((d - 1) DIV 2) /\ ODD p /\
    ~(p divides d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_LE; PGT_CONG_3_MOD_4_ODD; SRY_ODD_MOD4;
      PRIME_ODD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides d ==> jacobi(p,q) = &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
    ASM_SMT_TAC[legbit; INT_JACOBI_NUMS; PRIME_IMP_NZ; JACOBI_EQ_0;
      JACOBI_CASES; PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME; DIVIDES_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `jacobi(p,d) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{q | prime q /\ q divides d}`; `p:num`; `d:num`]
      JACOBI_ALT) THEN
    ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS; SUBSET_REFL] THEN
    ASM_SMT_TAC[IPRODUCT_EQ_1; INT_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `jacobi(d,p) = -- &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `d:num`] JACOBI_RECIPROCITY) THEN
    ASM_SMT_TAC[PRIME_COPRIME_EQ; INT_POW_NEG; INT_POW_ONE; NOT_ODD; ODD_MULT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides];
    MP_TAC(SPECL [`d:num`; `p:num`] JACOBI_EULER) THEN
    ASM_REWRITE_TAC[INT_POW_NEG; GSYM NOT_ODD] THEN
    CONV_TAC INTEGER_RULE;
    MP_TAC(SPECL [`p:num`; `-- &d:int`] LEGBIT_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p ==> (p <=> ~q) ==> q`) THEN
    REWRITE_TAC[legbit] THEN
    SUBST1_TAC(INT_ARITH `-- &d:int = -- &1 * &d`) THEN
    REWRITE_TAC[INT_JACOBI_LMUL; INT_JACOBI_NUMS] THEN
    ASM_SMT_TAC[TZG_LEGBIT_MINUS1; TZG_CONG8_3; legbit]]);;

(* ------------------------------------------------------------------------- *)
(* Sums and subgroups. A sum over a subgroup h of a group C, with values in  *)
(* an abelian group, is invariant under translation by an element of h; a    *)
(* finite sum over h of elements of a subgroup H lies in H and is fixed by   *)
(* every homomorphism on H that acts on the summands as a translation of the *)
(* index by an element of h; the squares of an abelian group form a          *)
(* subgroup; the fixed points of an endomorphism of a subgroup form a        *)
(* subgroup; if no element of a subgroup has order 4, every element of       *)
(* 2-power order of it is killed by 2.                                       *)
(* ------------------------------------------------------------------------- *)

let HGP_SUM_SUBGROUP_TRANSLATE = prove
 (`!(G:A group) (C:B group) h (f:B->A) b.
        abelian_group G /\ h subgroup_of C /\ b IN h
        ==> group_sum G h (\u. f(group_mul C u b)) = group_sum G h f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated C (h:B->bool)`; `G:A group`; `b:B`;
                 `f:B->A`] GROUP_SUM_RIGHT_TRANSLATE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED]);;

let HGP_SUM_SUBGROUP_FIXED = prove
 (`!(G:A group) (C:B group) H h (y:B->A).
        abelian_group G /\ H subgroup_of G /\ h subgroup_of C /\ FINITE h /\
        (!a. a IN h ==> y a IN H)
        ==> group_sum G h y IN H /\
            !f b. group_homomorphism(subgroup_generated G H,G) f /\ b IN h /\
                  (!a. a IN h ==> f(y a) = y(group_mul C a b))
                  ==> f(group_sum G h y) = group_sum G h y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBGROUP_SUM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `G:A group`; `f:A->A`;
                 `h:B->bool`; `y:B->A`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_RESTRICT;
               GROUP_SUM_SUBGROUP_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `group_sum G h (\u:B. (y:B->A)(group_mul C u b))` THEN
  ASM_SMT_TAC[GROUP_SUM_EQ; o_THM; HGP_SUM_SUBGROUP_TRANSLATE]);;

let HGP_SQUARES_SUBGROUP = prove
 (`!C:B group.
        abelian_group C
        ==> {group_pow C c 2 | c | c IN group_carrier C} subgroup_of C`,
  MATCH_ACCEPT_TAC FND_SQUARES_SUBGROUP);;

let HGP_FIXED_SUBGROUP = prove
 (`!(G:A group) h f.
        h subgroup_of G /\ group_homomorphism(subgroup_generated G h,G) f
        ==> {u | u IN h /\ f u = u} subgroup_of G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  ASM_SIMP_TAC[subgroup_of; IN_ELIM_THM; SUBSET]);;

let HGP_TWO_POWER_TORSION = prove
 (`!(G:A group) h.
        h subgroup_of G /\
        (!u. u IN h /\ group_pow G u 4 = group_id G
             ==> group_pow G u 2 = group_id G)
        ==> !j u. u IN h /\ group_pow G u (2 EXP j) = group_id G
                  ==> group_pow G u 2 = group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "four")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[GROUP_POW_1; GROUP_POW_ID];
    ALL_TAC] THEN
  ASM_SMT_TAC[EXP; GROUP_POW_MUL; IN_SUBGROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* Subfields of the complex numbers: the operations; a finite Galois         *)
(* subfield e of the algebraic numbers over the prime field; the field l of  *)
(* a family with the property heegner_frobenius.                             *)
(* ------------------------------------------------------------------------- *)

let HGP_SUBFIELD_OPS = prove
 (`(!s. ring_0 (subfield_generated complex_ring s) = Cx(&0)) /\
   (!s. ring_1 (subfield_generated complex_ring s) = Cx(&1)) /\
   (!s. ring_neg (subfield_generated complex_ring s) = (--)) /\
   (!s. ring_add (subfield_generated complex_ring s) = (+)) /\
   (!s. ring_mul (subfield_generated complex_ring s) = ( * )) /\
   (!s. ring_sub (subfield_generated complex_ring s) = (-)) /\
   (!s. ring_pow (subfield_generated complex_ring s) = (pow)) /\
   (!s. ring_of_num (subfield_generated complex_ring s) = (\n. Cx(&n))) /\
   (!s. ring_of_int (subfield_generated complex_ring s) =
        (\n. Cx(real_of_int n)))`,
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
              RING_POW_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
              RING_OF_INT_SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES;
              COMPLEX_RING_SUB; COMPLEX_RING_POW; COMPLEX_RING_OF_NUM;
              COMPLEX_RING_OF_INT]);;

let HGP_IMQ_OPS = prove
 (`(!d. ring_0 (imq_field d) = Cx(&0)) /\
   (!d. ring_1 (imq_field d) = Cx(&1)) /\
   (!d. ring_neg (imq_field d) = (--)) /\
   (!d. ring_add (imq_field d) = (+)) /\
   (!d. ring_mul (imq_field d) = ( * )) /\
   (!d. ring_sub (imq_field d) = (-)) /\
   (!d. ring_pow (imq_field d) = (pow)) /\
   (!d. ring_of_num (imq_field d) = (\n. Cx(&n))) /\
   (!d. ring_of_int (imq_field d) = (\n. Cx(real_of_int n)))`,
  REWRITE_TAC[imq_field; HGP_SUBFIELD_OPS]);;

let HGP_GALOIS_SUBFIELD = prove
 (`!e. e IN finite_galois_subfields
             (subfield_generated algebraic_numbers {},algebraic_numbers) I
       ==> e subfield_of complex_ring /\
           ring_carrier(subfield_generated complex_ring e) = e /\
           number_field(subfield_generated complex_ring e) /\
           galois_extension
            (subfield_generated complex_ring {},
             subfield_generated complex_ring e) I`,
  ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; ALGEBRAIC_NUMBERS_SUBFIELD_GENERATED;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; number_field;
    RING_CHAR_SUBFIELD_GENERATED; RING_CHAR_COMPLEX_RING;
    PRIME_SUBFIELD_SUBFIELD_GENERATED]);;

let HGP_HEEGNER_FIELD = prove
 (`!y d l S.
        squarefree d /\ heegner_frobenius y d l S
        ==> l subfield_of algebraic_numbers /\
            number_field(subfield_generated algebraic_numbers l) /\
            l subfield_of complex_ring /\
            subfield_generated algebraic_numbers l =
            subfield_generated complex_ring l /\
            ring_carrier(imq_field d) SUBSET l /\
            galois_extension
             (imq_field d,subfield_generated complex_ring l) I`,
  ASM_SMT_TAC[heegner_frobenius; IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I;
    ALGEBRAIC_NUMBERS_SUBFIELD_GENERATED; NUMBER_FIELD_FINITE_EXTENSION;
    IMQ_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The curve y^2 = x^3 - x over subfields of the complex numbers: the points *)
(* over a subfield are points over every larger subfield, and an             *)
(* endomorphism sg of a subfield acts on its points compatibly with the      *)
(* group law of the complex points.                                          *)
(* ------------------------------------------------------------------------- *)

let HGP_EC_MAP_I = prove
 (`!u:(A#A)option. ec_map I u = u`,
  MATCH_ACCEPT_TAC IMQ_EC_MAP_I);;

let HGP_EC_MAP_EQ = prove
 (`!(f:complex->complex) g l u.
        l subfield_of complex_ring /\
        ec_curve (tyz_curve(subfield_generated complex_ring l)) u /\
        (!z. z IN l ==> f z = g z)
        ==> ec_map f u = ec_map g u`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve; tyz_curve;
    IMP_CONJ; CARRIER_SUBFIELD_GENERATED_SUBFIELD]);;

let HGP_TYZ_SUBFIELD = prove
 (`!l e u. l subfield_of complex_ring /\ e subfield_of complex_ring /\
           l SUBSET e /\
           ec_curve (tyz_curve(subfield_generated complex_ring l)) u
           ==> ec_curve (tyz_curve(subfield_generated complex_ring e)) u`,
  REWRITE_TAC[tyz_curve; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve;
    RIGHT_FORALL_IMP_THM; IMP_CONJ; CONJUNCT2 SUBFIELD_GENERATED;
    RING_POW_SUBFIELD_GENERATED] THEN
  SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN SET_TAC[]);;

let HGP_TYZ_GROUP = prove
 (`abelian_group(ec_group(tyz_curve complex_ring)) /\
   group_id(ec_group(tyz_curve complex_ring)) = NONE /\
   group_inv(ec_group(tyz_curve complex_ring)) =
   ec_neg(tyz_curve complex_ring) /\
   group_mul(ec_group(tyz_curve complex_ring)) =
   ec_add(tyz_curve complex_ring)`,
  REWRITE_TAC[IMQ_TYZ_GROUP]);;

let HGP_TYZ_EC_MAP = prove
 (`!e sg. e subfield_of complex_ring /\
          ring_monomorphism
           (subfield_generated complex_ring e,
            subfield_generated complex_ring e) sg
          ==> (!u. ec_curve (tyz_curve(subfield_generated complex_ring e)) u
                   ==> ec_curve (tyz_curve(subfield_generated complex_ring e))
                                (ec_map sg u)) /\
              (!u v. ec_curve (tyz_curve(subfield_generated complex_ring e))
                              u /\
                     ec_curve (tyz_curve(subfield_generated complex_ring e))
                              v
                     ==> ec_map sg (ec_add (tyz_curve complex_ring) u v) =
                         ec_add (tyz_curve complex_ring)
                                (ec_map sg u) (ec_map sg v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `k = subfield_generated complex_ring e` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tyz_curve; EC_CURVE_MAP; RING_0; RING_NEG; RING_1;
      RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
        SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!u v. ec_curve (tyz_curve k) u /\ ec_curve (tyz_curve k) v
          ==> ec_add (tyz_curve k) u v = ec_add (tyz_curve complex_ring) u v`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[tyz_curve] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:complex ring`; `complex_ring`; `I:complex->complex`;
      `Cx(&0)`; `Cx(&0)`; `Cx(&0)`; `--Cx(&1)`; `Cx(&0)`;
      `u:(complex#complex)option`; `v:(complex#complex)option`]
     EC_ADD_MAP) THEN
    ASM_SMT_TAC[HGP_EC_MAP_I; I_THM; FIELD_EXTENSION_SUBFIELD_GENERATED;
      FIELD_COMPLEX_RING; field_extension; RING_0; RING_NEG; RING_1;
        SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[tyz_curve; EC_ADD_MAP; RING_0; RING_NEG; RING_1;
    RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
      SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES; FIELD_SUBFIELD_GENERATED;
        FIELD_COMPLEX_RING]);;

let HGP_TYZ_EC_MAP_HOMOMORPHISM = prove
 (`!e sg. e subfield_of complex_ring /\
          ring_monomorphism
           (subfield_generated complex_ring e,
            subfield_generated complex_ring e) sg
          ==> group_homomorphism
               (subgroup_generated (ec_group(tyz_curve complex_ring))
                 (ec_curve(tyz_curve(subfield_generated complex_ring e))),
                ec_group(tyz_curve complex_ring))
               (ec_map sg)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HGP_TYZ_EC_MAP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TYZ_CURVE_GROUP o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    CONJUNCT2 SUBGROUP_GENERATED; HGP_TYZ_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; IN]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius automorphism at a prime above p = 3 (mod 8) fixes no point of *)
(* order 4 of y^2 = x^3 - x: the first coordinate x of such a point has      *)
(* x^2 = -1 or (x - 1)^2 = 2 or (x + 1)^2 = 2, and -1 and 2 are not squares  *)
(* modulo p.                                                                 *)
(* ------------------------------------------------------------------------- *)

let HGP_FOUR_TORSION = prove
 (`!e Q p sg u.
        e subfield_of complex_ring /\
        number_field(subfield_generated complex_ring e) /\
        prime_ideal (ring_of_integers(subfield_generated complex_ring e)) Q /\
        prime p /\ (p == 3) (mod 8) /\ Cx(&p) IN Q /\
        ring_homomorphism
         (subfield_generated complex_ring e,
          subfield_generated complex_ring e) sg /\
        (!x. x IN ring_carrier
                   (ring_of_integers(subfield_generated complex_ring e))
             ==> sg x - x pow p IN Q) /\
        ec_curve (tyz_curve(subfield_generated complex_ring e)) u /\
        ec_map sg u = u /\
        group_pow (ec_group(tyz_curve complex_ring)) u 4 = NONE
        ==> group_pow (ec_group(tyz_curve complex_ring)) u 2 = NONE`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[HGP_TYZ_GROUP; GROUP_POW_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
  MP_TAC(end_itlist CONJ
   (map (SPEC `e:complex->bool`) (CONJUNCTS HGP_SUBFIELD_OPS))) THEN
  ABBREV_TAC `k = subfield_generated complex_ring e` THEN
  REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `group_pow (ec_group(tyz_curve complex_ring)) (SOME(x:complex,y)) 2 =
    NONE` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TYZ_CURVE_FOUR_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `e:complex->bool` TYZ_CURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
    CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `SOME(x:complex,y:complex)`) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [IN] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z a. z IN ring_carrier k /\ z pow 2 = Cx(real_of_int a) /\
          ~((&p:int) divides a) /\
          (a pow ((p - 1) DIV 2) == -- &1) (mod &p)
          ==> (sg:complex->complex) z = --z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:complex ring`; `Q:complex->bool`; `p:num`; `sg:complex->complex`;
      `z:complex`; `a:int`; `-- &1:int`] HGP_FROBENIUS_SQRT) THEN
    ASM_SIMP_TAC[HGP_EULER_3_MOD_8; int_neg_th; int_of_num_th; CX_NEG;
      COMPLEX_MUL_LNEG; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:complex) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve (tyz_curve k) (SOME(x:complex,y))` THEN
    SIMP_TAC[tyz_curve; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x - Cx(&1) IN ring_carrier k /\ x + Cx(&1) IN ring_carrier k /\
    (sg:complex->complex) (x - Cx(&1)) = x - Cx(&1) /\
    sg (x + Cx(&1)) = x + Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:complex ring`; `k:complex ring`;
                   `sg:complex->complex`] RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`k:complex ring`; `k:complex ring`;
                   `sg:complex->complex`] RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`k:complex ring`; `k:complex ring`;
                   `sg:complex->complex`] RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`k:complex ring`; `x:complex`; `ring_1 k:complex`]
      RING_SUB) THEN
    MP_TAC(ISPECL [`k:complex ring`; `x:complex`; `ring_1 k:complex`]
      RING_ADD) THEN
    ASM_SMT_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides -- &1) /\ ~((&p:int) divides &2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_RNEG; num_divides; DIVIDES_ONE;
     DIVIDES_PRIME_PRIME; PRIME_2; HGP_EULER_3_MOD_8];
    ALL_TAC] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:complex`; `-- &1:int`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`x - Cx(&1)`; `&2:int`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`x + Cx(&1)`; `&2:int`])] THEN
  ASM_SIMP_TAC[int_neg_th; int_of_num_th; CX_NEG; HGP_EULER_3_MOD_8] THEN
  UNDISCH_TAC `~(group_pow (ec_group(tyz_curve complex_ring))
                  (SOME(x:complex,y)) 2 = NONE)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_binary "complex_pow" (lhand(concl th))))) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The genus point of one d. For a family with the property                  *)
(* heegner_frobenius, a Frobenius automorphism sg at a prime Q above p of a  *)
(* finite Galois extension of the prime field that contains the field of     *)
(* the family fixes heegner_genus_point y d, if p = 3 (mod 8) is a square    *)
(* modulo the primes of d and exceeds d and the norms of the exceptional     *)
(* primes: sg fixes the square root of -d, so it restricts to an             *)
(* automorphism over imq_field d with the Frobenius congruence at the prime  *)
(* P below Q; P has norm p, its class is a square, and the sum over the      *)
(* squares of the class group is invariant under translation by a square.    *)
(* ------------------------------------------------------------------------- *)

let HGP_GENUS_POINT_FIXED = prove
 (`!y d l S e Q p sg.
        squarefree d /\ (d == 7) (mod 8) /\
        heegner_frobenius y d l S /\
        e IN finite_galois_subfields
              (subfield_generated algebraic_numbers {},algebraic_numbers) I /\
        l SUBSET e /\
        prime p /\ d < p /\ (p == 3) (mod 8) /\
        (!q. prime q /\ q divides d ==> ~legbit q (&p)) /\
        (!P. P IN S
             ==> ~(ideal_norm (ring_of_integers(imq_field d)) P = p)) /\
        prime_ideal (ring_of_integers(subfield_generated complex_ring e)) Q /\
        Cx(&p) IN Q /\
        sg IN group_carrier
               (galois_group
                 (subfield_generated complex_ring {},
                  subfield_generated complex_ring e) I) /\
        (!x. x IN ring_carrier
                   (ring_of_integers(subfield_generated complex_ring e))
             ==> sg x - x pow p IN Q)
        ==> ec_curve (tyz_curve(subfield_generated complex_ring e))
                     (heegner_genus_point y d) /\
            ec_map sg (heegner_genus_point y d) = heegner_genus_point y d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HGP_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HGP_HEEGNER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:num` IMQ_FIELD) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x = ii * Cx(sqrt(&d))` THEN STRIP_TAC THEN
  MP_TAC(end_itlist CONJ
   (map (SPEC `e:complex->bool`) (CONJUNCTS HGP_SUBFIELD_OPS))) THEN
  ABBREV_TAC `k = subfield_generated complex_ring e` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [heegner_frobenius]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob")))) THEN
  MP_TAC(SPEC `d:num` HGP_CONG_7_MOD_8) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` HGP_EULER_3_MOD_8) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`d:num`; `p:num`; `d:num`] HGP_EULER_DIVISOR) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `r:int`))) THEN
  SUBGOAL_THEN `(x:complex) IN l /\ x IN e` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(sg:complex->complex) x = x` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:complex ring`; `Q:complex->bool`; `p:num`; `sg:complex->complex`;
      `x:complex`; `-- &d:int`; `&1:int`] HGP_FROBENIUS_SQRT) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[COMPLEX_MUL_LID; GALOIS_GROUP_RING_HOMOMORPHISM;
      HGP_IMQ_OPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `l subfield_of k /\
    subfield_generated k {x} = imq_field d /\
    subfield_generated k l = subfield_generated complex_ring l /\
    subfield_generated k {} = subfield_generated complex_ring {} /\
    ring_carrier(imq_field d) subfield_of k /\
    subfield_generated k (ring_carrier(imq_field d)) = imq_field d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[imq_field; SUBFIELD_OF_SUBFIELD_GENERATED;
     SUBFIELD_GENERATED_IDEMPOT_GEN;
     SUBFIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING;
     SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `{x:complex}`; `l:complex->bool`; `Q:complex->bool`;
    `p:num`; `sg:complex->complex`] HGP_FROBENIUS_RESTRICT) THEN
  ASM_REWRITE_TAC[SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GALOIS_IMP_NORMAL_EXTENSION THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `l:complex->bool`; `Q:complex->bool`; `p:num`]
   HGP_PRIME_BELOW) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `ring_carrier(imq_field d)`; `Q:complex->bool`;
    `p:num`] HGP_PRIME_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = (Q:complex->bool) INTER ring_carrier(imq_field d)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ideal_norm (ring_of_integers(imq_field d)) P = p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HGP_QUADRATIC_PRIME_NORM; HGP_IMQ_OPS];
    ALL_TAC] THEN
  ABBREV_TAC `C = class_group(ring_of_integers(imq_field d))` THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier C
        ==> ec_map (sg:complex->complex) (y d a) =
            (y:num->((complex->bool)->bool)->(complex#complex)option) d
              (group_mul C a
                (group_inv C
                  (ideal_class (ring_of_integers(imq_field d)) P)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(complex->bool)->bool` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ec_map (f:complex->complex)
       ((y:num->((complex->bool)->bool)->(complex#complex)option) d a)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[HGP_EC_MAP_EQ];
      ALL_TAC] THEN
    REMOVE_THEN "frob" MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`imq_field d`; `x:complex`; `d:num`; `p:num`; `P:complex->bool`]
   GENUS_CLASS_PRIME_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HGP_IMQ_OPS; INT_DIVIDES_RNEG; num_divides];
    DISCH_THEN(X_CHOOSE_THEN `c:(complex->bool)->bool` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
   `T2 = {group_pow C c 2 | c | c IN group_carrier C}:
         ((complex->bool)->bool)->bool` THEN
  SUBGOAL_THEN
   `(T2:((complex->bool)->bool)->bool) subgroup_of C /\
    T2 SUBSET group_carrier C /\ FINITE T2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HGP_SQUARES_SUBGROUP; SUBGROUP_OF_IMP_SUBSET; FINITE_SUBSET;
      ABELIAN_CLASS_GROUP; DEDEKIND_RING_OF_INTEGERS; FINITE_CLASS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv C (ideal_class (ring_of_integers(imq_field d)) P) IN
    (T2:((complex->bool)->bool)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "T2" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN T2
        ==> (y:num->((complex->bool)->bool)->(complex#complex)option) d a IN
            ec_curve (tyz_curve k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HGP_TYZ_SUBFIELD; IN];
    ALL_TAC] THEN
  MP_TAC(SPEC `e:complex->bool` TYZ_CURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`ec_group(tyz_curve complex_ring)`; `C:((complex->bool)->bool)group`;
    `ec_curve(tyz_curve k)`; `T2:((complex->bool)->bool)->bool`;
    `(y:num->((complex->bool)->bool)->(complex#complex)option) d`]
   HGP_SUM_SUBGROUP_FIXED) THEN
  ASM_REWRITE_TAC[heegner_genus_point; HGP_TYZ_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[IN]) (MP_TAC o SPECL
   [`ec_map (sg:complex->complex)`;
    `group_inv C (ideal_class (ring_of_integers(imq_field d)) P)`])) THEN
  ASM_SMT_TAC[HGP_TYZ_EC_MAP_HOMOMORPHISM; GALOIS_GROUP_RING_MONOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The theorem: the points over the extension that sg fixes.                 *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_GENUS_POINTS_SUBGROUP = prove
 (`!y N. squarefree N /\ (N == 7) (mod 8) /\
        (!d. d divides N /\ (d == 7) (mod 8) ==> heegner_galois y d)
        ==> ?H. H subgroup_of ec_group(tyz_curve complex_ring) /\
                (!d. d divides N /\ (d == 7) (mod 8)
                     ==> heegner_genus_point y d IN H) /\
                (!u k. u IN H /\
                       group_pow (ec_group(tyz_curve complex_ring)) u
                                 (2 EXP k) = NONE
                       ==> group_pow (ec_group(tyz_curve complex_ring)) u 2 =
                           NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `N:num` HGP_CONG_7_MOD_8) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
   [heegner_galois; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
   check (is_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `lf:num->complex->bool`
   (X_CHOOSE_TAC `Sf:num->(complex->bool)->bool`)) THEN
  SUBGOAL_THEN `FINITE {d | d divides N /\ (d == 7) (mod 8)}` MP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_DIVISORS];
    ALL_TAC] THEN
  ABBREV_TAC `D = {d | d divides N /\ (d == 7) (mod 8)}` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!d. d IN D
        ==> squarefree d /\ (d == 7) (mod 8) /\ d divides N /\
            heegner_frobenius y d (lf d) (Sf d) /\ FINITE(Sf d)`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SMT_TAC[SQUAREFREE_DIVISOR;
     heegner_frobenius];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`algebraic_numbers`; `IMAGE (lf:num->complex->bool) D`;
    `{}:complex->bool`] HGP_GALOIS_CLOSURE) THEN
  ASM_SIMP_TAC[QBAR_SETTING_ALGEBRAIC_NUMBERS; FINITE_IMAGE; FINITE_EMPTY;
               EMPTY_SUBSET; FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HGP_HEEGNER_FIELD];
    DISCH_THEN(X_CHOOSE_THEN `e:complex->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`\d P. ideal_norm (ring_of_integers(imq_field d)) (P:complex->bool)`;
    `D:num->bool`; `Sf:num->(complex->bool)->bool`]
   FINITE_PRODUCT_DEPENDENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[num_FINITE; IN_ELIM_THM]] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:num`) THEN
  MP_TAC(SPECL [`N:num`; `N + B:num`] HGP_PRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HGP_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `e:complex->bool`]
    PRIME_SUBFIELD_SUBFIELD_GENERATED) THEN
  MP_TAC(end_itlist CONJ
   (map (SPEC `e:complex->bool`) (CONJUNCTS HGP_SUBFIELD_OPS))) THEN
  ABBREV_TAC `k = subfield_generated complex_ring e` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:complex ring`; `p:num`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:complex ring`; `Q:complex->bool`; `p:num`]
    HGP_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_monomorphism(k,k) (sg:complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_MONOMORPHISM]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC `e:complex->bool` TYZ_CURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL HGP_TYZ_EC_MAP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `G = ec_group(tyz_curve complex_ring)` THEN
  EXISTS_TAC
   `{u | u IN ec_curve(tyz_curve k) /\
         ec_map (sg:complex->complex) u = u}` THEN
  SUBGOAL_THEN `group_id G:(complex#complex)option = NONE` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[HGP_TYZ_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HGP_FIXED_SUBGROUP THEN ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(d:num) IN D` ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[IN; HGP_GENUS_POINT_FIXED; DIVIDES_LE; DIVIDES_TRANS];
    DISCH_TAC] THEN
  ASM_SMT_TAC[HGP_TWO_POWER_TORSION; IN;
    HGP_FOUR_TORSION]);;
