(* ========================================================================= *)
(* Twisted sums of Heegner points of level 32 over the classes of binary     *)
(* quadratic forms, and the same sums over the ideal class group.            *)
(*                                                                           *)
(* Let A be the curve y^2 = x^3 + 4 x (curve_a32), the modular curve         *)
(* X_0(32), with the map P = x032_point from the upper half-plane to A       *)
(* (Congruent/modparam.ml). A form [a,b,c] is a x^2 + b x y + c y^2 with     *)
(* integers a, b, c; for a > 0 and a negative discriminant its root is the   *)
(* point z of the upper half-plane with a z^2 + b z + c = 0 (form_root of    *)
(* Modular/heegner_forms.ml). For natural numbers d0, d and integers r, h:   *)
(*                                                                           *)
(*   heegner_twisted_point d0 r d h   the sum in the group of A, over the    *)
(*     classes under Gamma_0(32) of the forms of discriminant -d0 d with     *)
(*     a > 0, 32 | a and b = r h (mod 64) (heegner_classes 32 (-d0 d) (r h)),*)
(*     of chi(q) P(root of q), where q is a form of the class (the form      *)
(*     CHOICE of the class) and chi = form_genus_character d0 is the genus   *)
(*     character of d0 on forms (ANT/form_genus_character.ml).               *)
(*                                                                           *)
(* It is the image in A of a twisted Heegner divisor in the sense of Gross,  *)
(* Kohnen and Zagier, and the companion for points of the trace              *)
(* heegner_twisted_trace of Congruent/heegnertraces.ml.                      *)
(*                                                                           *)
(* Let N be squarefree with N = 7 (mod 8), Cl the class group of             *)
(* K = Q(sqrt(-N)) (imq_field N), pp the prime of K above 2 of               *)
(* Congruent/heegnertau.ml, heegner_x0 N c, c in Cl, the Heegner points of   *)
(* level 32 on A (Congruent/heegnerfamily.ml), and b an integer with         *)
(* b^2 = -N (mod 128) and b = 3 (mod 4).                                     *)
(*                                                                           *)
(* - HEEGNER_FORMS_32: heegner_forms 32 (-N) b is the set of the forms       *)
(*   [A,B,C] of discriminant -N with A > 0, 32 | A and B = 3 (mod 4).        *)
(* - HEEGNER_FORM_CHARACTER_CLASS: for a divisor d of N and a form of        *)
(*   discriminant -N with A > 0, the character of d on the form is the       *)
(*   genus character of d, and that of N / d, at the class of the ideal      *)
(*   A (Z z + Z) of the form, z its root.                                    *)
(* - HEEGNER_CLASSES_CLASS_GROUP: there is a bijection phi of                *)
(*   heegner_classes 32 (-N) b onto Cl such that for every form q of a       *)
(*   class k the root of q is a point of level 32 of the ideal class phi k   *)
(*   (heegner_tau N 1 5 (phi k)), P(root of q) = heegner_x0 N (phi k), and   *)
(*   the character of a divisor d of N on q is the genus character of N / d  *)
(*   at phi k.                                                               *)
(* - HEEGNER_TWISTED_POINT_CLASS_GROUP: hence the sum over the classes of    *)
(*   forms of chi_d(q) P(root of q) is the sum over c in Cl of the genus     *)
(*   character of N / d at c times heegner_x0 N c.                           *)
(* - HEEGNER_TWISTED_POINT_CHARACTER, HEEGNER_TWISTED_POINT_TRACE: let       *)
(*   d0 d1 be squarefree, d0 = 7 (mod 8), d1 = 1 (mod 8), r^2 = -d0 and      *)
(*   h^2 = d1 (mod 128), r = 3 and h = 1 (mod 4). Then                       *)
(*   heegner_twisted_point d0 r d1 h is the sum over the class group of      *)
(*   Q(sqrt(-d0 d1)) of the genus character of d1 times heegner_x0 (d0 d1),  *)
(*   and heegner_twisted_point d0 r 1 1 is the sum of the points             *)
(*   heegner_x0 d0 c over the class group of Q(sqrt(-d0)): the two sums of   *)
(*   the comparison statement for the points of level 32                     *)
(*   (HEEGNER_COMPARISON32_X0 of Congruent/comparison.ml).                   *)
(* - HEEGNER_FORM_CHARACTER_PRINCIPAL: the character of d0 is 1 on           *)
(*   heegner_forms 32 (-d0) r.                                               *)
(* - HEEGNER_TWISTED_POINT_CNJ: complex conjugation maps                     *)
(*   Y = heegner_twisted_point d0 r d1 h to -Y + k (2,4) for an integer k;   *)
(*   (2,4) is a point of order 4 of A.                                       *)
(*                                                                           *)
(* Proofs. If 32 | A then B^2 = -N (mod 128), and B = 3 (mod 4) iff          *)
(* B = b (mod 64) (HEEGNER_FORM_BETA of Congruent/heegnerforms32.ml). The    *)
(* root of such a form is a point of level 32 of the class c of the ideal    *)
(* of the form, where P takes the value heegner_x0 N c (HEEGNER_X0_FORM). A  *)
(* form of squarefree discriminant is primitive, so it represents an         *)
(* integer n >= 0 prime to d (HS32_COPRIME_VALUE); the character of d on     *)
(* the form is the Jacobi symbol (n / d) (FORM_GENUS_CHARACTER_REPRESENTS),  *)
(* which is the genus character of d at c (HEEGNER_FORM_GENUS_CHARACTER),    *)
(* and the genus characters of d and of N / d agree                          *)
(* (GENUS_CHARACTER_COMPLEMENT of Elliptic/genustheory.ml). A point          *)
(* determines its ideal class (HEEGNER_TAU_CLASS), the points of an ideal    *)
(* class are stable under Gamma_0(32) (HEEGNER_TAU_ORBIT), and the root of   *)
(* q o g is g^-1 (root of q) (FORM_ROOT_SUBST_INV): all forms of a class of  *)
(* forms have the same ideal class (HS32_CLASS_TAU), which defines phi.      *)
(* Every ideal class has a point of level 32, and the point is the root of   *)
(* a form of heegner_forms 32 (-N) b (HEEGNER_TAU_EXISTS_1,                  *)
(* HEEGNER_X0_FORM_EXISTS): phi is onto. Two points of one ideal class       *)
(* differ by an element g of Gamma_0(32) (HEEGNER_TAU_UNIQUE_1), and if the  *)
(* roots of two forms q, q' of the same set heegner_forms M D b0 differ by   *)
(* g, then q' = q o g^-1 (HS32_ROOT_ORBIT, from FORM_ROOT_INJECTIVE): phi is *)
(* one to one. So the two sums have the same terms (GROUP_SUM_IMAGE). For    *)
(* d = N = d0 the complementary divisor is 1, whose genus character is       *)
(* trivial.                                                                  *)
(*                                                                           *)
(* Conjugation. cnj(heegner_x0 N c) = -heegner_x0 N ([pp]^5 c^-1) + (2,4)    *)
(* (HEEGNER_X0_CNJ of Congruent/heegnerfamily.ml). The genus character chi   *)
(* of a divisor d = 1 (mod 8) of N is 1 at [pp]                              *)
(* (GENUS_CHARACTER_PRIME_TWO), and a character with the values 1, -1 takes  *)
(* the same value at c and at c^-1: chi([pp]^n c^-1) = chi(c)                *)
(* (HS32_CHARACTER_REFLECT). As c |-> [pp]^5 c^-1 permutes Cl, the conjugate *)
(* of the sum Y of the chi(c) heegner_x0 N c is -Y + k (2,4), k the sum of   *)
(* the chi(c) (HS32_SUM_CONJ: for an endomorphism f of an abelian group G, a *)
(* finite group C, an element s of C, a function chi on C with               *)
(* chi(s a^-1) = chi(a) and a family x of elements of G with                 *)
(* f(x a) = -x(s a^-1) + t, the sum Y of the chi(a) x a has                  *)
(* f(Y) = -Y + (sum of chi) t).                                              *)
(*                                                                           *)
(* Sources: B. H. Gross, W. Kohnen, D. Zagier, "Heegner points and           *)
(* derivatives of L-series. II", Math. Ann. 278 (1987) (Heegner points of    *)
(* level M as roots of the forms [a,b,c] with M | a and b in a fixed class   *)
(* modulo 2 M; the genus character; the twisted Heegner divisors);           *)
(* B. H. Gross, "Heegner points on X_0(N)", in: Modular forms, Ellis Horwood *)
(* 1984 (the points (O, n, [a]); complex conjugation and the involution);    *)
(* D. A. Cox, "Primes of the form x^2 + n y^2" (forms and ideals; genus      *)
(* theory); Y. Tian, X. Yuan, S. Zhang, "Genus periods, genus points and     *)
(* congruent number problem", Asian J. Math. 21 (2017) (sums of Heegner      *)
(* points twisted by genus characters).                                      *)
(* ========================================================================= *)

needs "Congruent/heegnerforms32.ml";;
needs "Modular/heegner_classes.ml";;
needs "Elliptic/genustheory.ml";;
needs "Congruent/galois.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The twisted sum of points.                                                *)
(* ------------------------------------------------------------------------- *)

let heegner_twisted_point = new_definition
 `heegner_twisted_point (d0:num) (r:int) (d:num) (h:int) =
        group_sum (ec_group curve_a32)
          (heegner_classes 32 (--(&d0 * &d)) (r * h))
          (\c. group_zpow (ec_group curve_a32)
                 (x032_point(form_root(CHOICE c)))
                 (form_genus_character d0 (CHOICE c)))`;;

(* ------------------------------------------------------------------------- *)
(* The divisors of a squarefree N = 7 (mod 8) are odd and squarefree. A form *)
(* of squarefree discriminant is primitive, so it represents an integer      *)
(* prime to any given d <> 0.                                                *)
(* ------------------------------------------------------------------------- *)

let HS32_DIVISOR = prove
 (`!N d. squarefree N /\ (N == 7) (mod 8) /\ d divides N
         ==> ~(N = 0) /\ ~(d = 0) /\ ODD d /\ squarefree d /\
             (N == 3) (mod 4)`,
  ASM_SMT_TAC[HTAU_MOD4; DIVIDES_ZERO; TZH_CONG8_ODD;
    SQUAREFREE_DIVISOR]);;

let HS32_COPRIME_VALUE = prove
 (`!N d (A:int) (B:int) (C:int).
        squarefree N /\ B pow 2 - &4 * A * C = -- &N /\ ~(d = 0)
        ==> ?x y:int. coprime(A * x pow 2 + B * x * y + C * y pow 2,&d)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FGCH_COPRIME_VALUE] THEN
  ASM_SMT_TAC[HFM_PRIMITIVE; num_divides; DIVIDES_ONE; PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* The forms of level 32 in the class of b, where b^2 = -N (mod 128) and     *)
(* b = 3 (mod 4): the middle coefficient is 3 modulo 4.                      *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_FORMS_32 = prove
 (`!N b A B C.
      (b pow 2 == -- &N) (mod &128) /\ (b == -- &1) (mod &4)
      ==> ((A,B,C) IN heegner_forms 32 (-- &N) b <=>
           &0 < A /\ &32 divides A /\ (B == -- &1) (mod &4) /\
           B pow 2 - &4 * A * C = -- &N)`,
  ASM_SMT_TAC[IN_HEEGNER_FORMS; HEEGNER_FORM_BETA]);;

(* ------------------------------------------------------------------------- *)
(* The genus characters on forms and on ideal classes. For a divisor d of N  *)
(* the character of d on a form of discriminant -N is the symbol (n / d) of  *)
(* a represented integer n >= 0 prime to d, hence the genus character of d   *)
(* at the class of the ideal of the form; and the genus characters of d and  *)
(* of N / d are equal.                                                       *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_FORM_CHARACTER_CLASS = prove
 (`!N d A B C c.
      squarefree N /\ (N == 7) (mod 8) /\ d divides N /\
      &0 < A /\ B pow 2 - &4 * A * C = -- &N /\
      c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
      period_lattice (Cx(real_of_int A) * form_root(A,B,C))
                     (Cx(real_of_int A)) IN c
      ==> form_genus_character d (A,B,C) =
          genus_character (imq_field N) d c /\
          form_genus_character d (A,B,C) =
          genus_character (imq_field N) (N DIV d) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HS32_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`imq_field N`; `ii * Cx(sqrt(&N))`; `N:num`; `d:num`;
                 `c:(complex->bool)->bool`] GENUS_CHARACTER_COMPLEMENT) THEN
  ASM_SIMP_TAC[IMQ_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(B:int) pow 2 - &4 * A * C < &0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_NEG_LT0; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:int`; `B:int`; `C:int`] FORM_ROOT) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `z = form_root(A,B,C)` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HS32_COPRIME_VALUE) THEN
  ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FORM_GENUS_CHARACTER_REPRESENTS; INT_DIVIDES_RNEG;
    GSYM num_divides; HEEGNER_FORM_GENUS_CHARACTER] THEN
  ASM_SMT_TAC[INT_OF_NUM_OF_INT; FORM_POSITIVE_DEFINITE;
    INT_JACOBI_NUMS]);;

(* ------------------------------------------------------------------------- *)
(* Classes of forms of level M: a class is the orbit of each of its forms,   *)
(* which lie in heegner_forms M D b0; CHOICE of a class is a form of the     *)
(* class; and two forms of heegner_forms M D b0 whose roots differ by an     *)
(* element g of Gamma_0(M) differ by the substitution g^-1.                  *)
(* ------------------------------------------------------------------------- *)

let HS32_CLASS_MEMBER = prove
 (`!M D b0 k q.
        D < &0 /\ k IN heegner_classes M D b0 /\ q IN k
        ==> q IN heegner_forms M D b0 /\
            k = {form_subst g q | g | g IN congruence_subgroup_0 M}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_HEEGNER_CLASSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `q0:int#int#int` STRIP_ASSUME_TAC) MP_TAC)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[HEEGNER_FORMS_SUBST; FORM_SUBST_ORBIT_SUBST;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

let HS32_CHOICE = prove
 (`!M D b0 k. D < &0 /\ k IN heegner_classes M D b0 ==> CHOICE k IN k`,
  ASM_SMT_TAC[CHOICE_DEF; HEEGNER_CLASSES_PARTITION]);;

let HS32_ROOT_ORBIT = prove
 (`!M D b0 q q' g.
        D < &0 /\ q IN heegner_forms M D b0 /\ q' IN heegner_forms M D b0 /\
        g IN congruence_subgroup_0 M /\
        form_root q' = fractional_linear g (form_root q)
        ==> q' = form_subst (group_inv modular_group g) q`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `a':int`; `b':int`; `c':int`; `g:int^2^2`] THEN
  STRIP_TAC THEN
  ASSUME_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
  ABBREV_TAC `h = group_inv modular_group g` THEN
  SUBGOAL_THEN
   `g IN group_carrier modular_group /\ h IN congruence_subgroup_0 M /\
    h IN group_carrier modular_group /\ group_inv modular_group h = g`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBGROUP_INV; SUBGROUP_OF_IMP_SUBSET; GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a2 b2 c2:int. form_subst h (a,b,c) = (a2,b2,c2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXISTS_PAIR_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `D:int`; `b0:int`; `h:int^2^2`;
                `(a:int,b:int,c:int)`] HEEGNER_FORMS_SUBST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_HEEGNER_FORMS]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(SPECL [`h:int^2^2`; `a:int`; `b:int`; `c:int`]
    FORM_ROOT_SUBST_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN MATCH_MP_TAC FORM_ROOT_INJECTIVE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Points of level 2^k and forms: a point of the maximal order determines    *)
(* its ideal class, and if the root of a form is a point of a class, so are  *)
(* the roots of the forms of its orbit under Gamma_0(2^k).                   *)
(* ------------------------------------------------------------------------- *)

let HS32_TAU_CLASS = prove
 (`!N k c c' z.
        squarefree N /\ (N == 7) (mod 8) /\
        c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
        c' IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
        heegner_tau N 1 k c z /\ heegner_tau N 1 k c' z
        ==> c' = c`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[HEEGNER_TAU_CLASS; CONDUCTOR_ORDER_1; HTAU_PICARD_1; ARITH]);;

let HS32_TAU_FORM_SUBST = prove
 (`!N n k c g a b c'.
        heegner_tau N n k c (form_root(a,b,c')) /\
        g IN congruence_subgroup_0 (2 EXP k) /\
        &0 < a /\ b pow 2 - &4 * a * c' < &0
        ==> heegner_tau N n k c (form_root(form_subst g (a,b,c')))`,
  ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; IN_SUBGROUP_INV;
    SUBGROUP_OF_IMP_SUBSET; FORM_ROOT_SUBST_INV; HEEGNER_TAU_ORBIT]);;

(* ------------------------------------------------------------------------- *)
(* The ideal class of a form of heegner_forms 32 (-N) b: its root is a point *)
(* of level 32 of the class, where x032_point is the Heegner point of the    *)
(* class, and the characters of the form are the genus characters of the     *)
(* class. For N = d0 and the divisor d0 the complementary divisor is 1: the  *)
(* character of d0 is 1 on the forms of discriminant -d0.                    *)
(* ------------------------------------------------------------------------- *)

let HS32_FORM_CLASS = prove
 (`!N b q.
        squarefree N /\ (N == 7) (mod 8) /\
        (b pow 2 == -- &N) (mod &128) /\ (b == -- &1) (mod &4) /\
        q IN heegner_forms 32 (-- &N) b
        ==> ?c. c IN group_carrier
                      (class_group(ring_of_integers(imq_field N))) /\
                heegner_tau N 1 5 c (form_root q) /\
                x032_point(form_root q) = heegner_x0 N c /\
                !d. d divides N
                    ==> form_genus_character d q =
                        genus_character (imq_field N) (N DIV d) c`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[HEEGNER_FORMS_32; SQUAREFREE_IMP_NZ; FORM_ROOT;
    HEEGNER_X0_FORM; HEEGNER_FORM_CHARACTER_CLASS]);;

let HEEGNER_FORM_CHARACTER_PRINCIPAL = prove
 (`!d0 r q.
      squarefree d0 /\ (d0 == 7) (mod 8) /\
      (r pow 2 == -- &d0) (mod &128) /\ (r == -- &1) (mod &4) /\
      q IN heegner_forms 32 (-- &d0) r
      ==> form_genus_character d0 q = &1`,
  ASM_SMT_TAC[HS32_FORM_CLASS; DIVIDES_REFL; SQUAREFREE_IMP_NZ; DIV_REFL;
    GENUS_CHARACTER_1; IMQ_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* All forms of a class of forms have the same ideal class.                  *)
(* ------------------------------------------------------------------------- *)

let HS32_CLASS_TAU = prove
 (`!N b. squarefree N /\ (N == 7) (mod 8) /\
         (b pow 2 == -- &N) (mod &128) /\ (b == -- &1) (mod &4)
         ==> !k. k IN heegner_classes 32 (-- &N) b
                 ==> ?c. c IN group_carrier
                               (class_group(ring_of_integers(imq_field N))) /\
                         !q. q IN k ==> heegner_tau N 1 5 c (form_root q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IN_HEEGNER_CLASSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:int#int#int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(SPECL [`N:num`; `b:int`; `q0:int#int#int`] HS32_FORM_CLASS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:(complex->bool)->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  UNDISCH_TAC `heegner_tau N 1 5 c (form_root q0)` THEN
  UNDISCH_TAC `q0 IN heegner_forms 32 (-- &N) b` THEN
  SPEC_TAC(`q0:int#int#int`,`q0:int#int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_HEEGNER_FORMS] THEN
  MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `C:int`] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HS32_TAU_FORM_SUBST THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classes of forms of level 32 and the ideal classes: the map from a    *)
(* class of forms to the ideal class of its forms is a bijection onto the    *)
(* class group, with the points and the characters.                          *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_CLASSES_CLASS_GROUP = prove
 (`!N b.
      squarefree N /\ (N == 7) (mod 8) /\
      (b pow 2 == -- &N) (mod &128) /\ (b == -- &1) (mod &4)
      ==> ?phi.
            (!k. k IN heegner_classes 32 (-- &N) b
                 ==> phi k IN group_carrier
                               (class_group(ring_of_integers(imq_field N))) /\
                     !q. q IN k
                         ==> heegner_tau N 1 5 (phi k) (form_root q) /\
                             x032_point(form_root q) =
                             heegner_x0 N (phi k) /\
                             !d. d divides N
                                 ==> form_genus_character d q =
                                     genus_character (imq_field N)
                                                     (N DIV d) (phi k)) /\
            (!c. c IN group_carrier
                       (class_group(ring_of_integers(imq_field N)))
                 ==> ?!k. k IN heegner_classes 32 (-- &N) b /\ phi k = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  SUBGOAL_THEN `-- &N:int < &0` ASSUME_TAC THENL
   [REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASSUME_TAC(SPEC `32` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
  MP_TAC(SPEC_ALL HS32_CLASS_TAU) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:(int#int#int->bool)->(complex->bool)->bool` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `k:int#int#int->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:int#int#int->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:int#int#int` THEN ASM_SMT_TAC[HS32_CLASS_MEMBER;
      HS32_FORM_CLASS; HS32_TAU_CLASS];
    ALL_TAC] THEN
  X_GEN_TAC `c:(complex->bool)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `5`; `c:(complex->bool)->bool`]
      HEEGNER_TAU_EXISTS_1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex` ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HEEGNER_TAU_IN_UPPER_HALFPLANE) THEN
    MP_TAC(SPEC_ALL HEEGNER_X0_FORM_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`A:int`; `B:int`; `C:int`; `z:complex`]
      FORM_ROOT_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ABBREV_TAC
     `k = {form_subst g (A:int,B:int,C:int) | g |
           g IN congruence_subgroup_0 32}` THEN
    SUBGOAL_THEN
     `k IN heegner_classes 32 (-- &N) b /\ (A:int,B:int,C:int) IN k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN ASM_SIMP_TAC[FORM_SUBST_ORBIT_REFL;
        IN_HEEGNER_CLASSES] THEN
      EXISTS_TAC `(A:int,B:int,C:int)` THEN ASM_SIMP_TAC[HEEGNER_FORMS_32];
      ALL_TAC] THEN
    ASM_SMT_TAC[HS32_TAU_CLASS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:int#int#int->bool`; `k':int#int#int->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`32`; `-- &N:int`; `b:int`] HEEGNER_CLASSES_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `k':int#int#int->bool` th) THEN
    MP_TAC(SPEC `k:int#int#int->bool` th)) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `q:int#int#int` THEN DISCH_TAC THEN
  X_GEN_TAC `q':int#int#int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `k':int#int#int->bool` th) THEN
    MP_TAC(SPEC `k:int#int#int->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `q:int#int#int`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `q':int#int#int`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `5`; `c:(complex->bool)->bool`; `form_root q`;
                `form_root q'`] HEEGNER_TAU_UNIQUE_1) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`32`; `-- &N:int`; `b:int`; `k':int#int#int->bool`;
                `q':int#int#int`] HS32_CLASS_MEMBER) THEN
  MP_TAC(SPECL [`32`; `-- &N:int`; `b:int`; `k:int#int#int->bool`;
                `q:int#int#int`] HS32_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(SPECL [`32`; `-- &N:int`; `b:int`; `q:int#int#int`;
                `q':int#int#int`; `g:int^2^2`] HS32_ROOT_ORBIT) THEN
  ASM_SIMP_TAC[FORM_SUBST_ORBIT_SUBST; IN_SUBGROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The sums: the sum over the classes of forms of the points at the roots,   *)
(* twisted by the character of a divisor d of N, is the sum over the class   *)
(* group of the Heegner points twisted by the genus character of N / d.      *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TWISTED_POINT_CLASS_GROUP = prove
 (`!N d b.
      squarefree N /\ (N == 7) (mod 8) /\ d divides N /\
      (b pow 2 == -- &N) (mod &128) /\ (b == -- &1) (mod &4)
      ==> group_sum (ec_group curve_a32) (heegner_classes 32 (-- &N) b)
            (\k. group_zpow (ec_group curve_a32)
                   (x032_point(form_root(CHOICE k)))
                   (form_genus_character d (CHOICE k))) =
          group_sum (ec_group curve_a32)
            (group_carrier(class_group(ring_of_integers(imq_field N))))
            (\c. group_zpow (ec_group curve_a32) (heegner_x0 N c)
                   (genus_character (imq_field N) (N DIV d) c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  MP_TAC(SPEC_ALL HEEGNER_CLASSES_CLASS_GROUP) THEN
  ASM_SIMP_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(int#int#int->bool)->(complex->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (LABEL_TAC "bij"))) THEN
  SUBGOAL_THEN
   `!k. k IN heegner_classes 32 (-- &N) b
        ==> (f:(int#int#int->bool)->(complex->bool)->bool) k IN
            group_carrier(class_group(ring_of_integers(imq_field N)))`
  (LABEL_TAC "mem") THENL
   [GEN_TAC THEN DISCH_THEN(fun th ->
      USE_THEN "val" (fun v -> ACCEPT_TAC(CONJUNCT1(MATCH_MP v th))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(class_group(ring_of_integers(imq_field N))) =
    IMAGE (f:(int#int#int->bool)->(complex->bool)->bool)
          (heegner_classes 32 (-- &N) b)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_SUM_IMAGE; CURVE_A32_GROUP; GROUP_SUM_EQ; o_THM;
    HS32_CHOICE]);;

(* ------------------------------------------------------------------------- *)
(* The two sums of points. For r^2 = -d0 and h^2 = d1 (mod 128), r = 3 and   *)
(* h = 1 (mod 4), the product r h is a class for the discriminant -d0 d1:    *)
(* (r h)^2 = -d0 d1 (mod 128) and r h = 3 (mod 4). The sum for the class     *)
(* r h, with the character of d0 on forms, is the sum over the class group   *)
(* twisted by the genus character of d1; the sum for the discriminant -d0    *)
(* and the class r is the trace.                                             *)
(* ------------------------------------------------------------------------- *)

let HS32_X0_POINT = prove
 (`!N c. squarefree N /\ (N == 7) (mod 8) /\
         c IN group_carrier(class_group(ring_of_integers(imq_field N)))
         ==> heegner_x0 N c IN group_carrier(ec_group curve_a32)`,
  ASM_SMT_TAC[HEEGNER_Y0_CURVE; CURVE_A32_GROUP; IN]);;

let HS32_CONG_PRODUCT = prove
 (`!d0 d1 (r:int) (h:int).
        (d0 == 7) (mod 8) /\ (d1 == 1) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ (r == -- &1) (mod &4) /\
        (h pow 2 == &d1) (mod &128) /\ (h == &1) (mod &4)
        ==> (d0 * d1 == 7) (mod 8) /\
            ((r * h) pow 2 == -- &(d0 * d1)) (mod &128) /\
            (r * h == -- &1) (mod &4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`d0:num`; `d1:num`; `7`; `1`; `8`] (NUMBER_RULE
     `!a b x y n:num. (a == x) (mod n) /\ (b == y) (mod n)
                      ==> (a * b == x * y) (mod n)`)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MAP_EVERY UNDISCH_TAC
     [`((r:int) pow 2 == -- &d0) (mod &128)`;
      `((h:int) pow 2 == &d1) (mod &128)`] THEN
    SPEC_TAC(`&128:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(r:int == -- &1) (mod &4)`; `(h:int == &1) (mod &4)`] THEN
    SPEC_TAC(`&4:int`,`n:int`) THEN CONV_TAC INTEGER_RULE]);;

let HEEGNER_TWISTED_POINT_CHARACTER = prove
 (`!d0 d1 r h.
      squarefree(d0 * d1) /\ (d0 == 7) (mod 8) /\ (d1 == 1) (mod 8) /\
      (r pow 2 == -- &d0) (mod &128) /\ (r == -- &1) (mod &4) /\
      (h pow 2 == &d1) (mod &128) /\ (h == &1) (mod &4)
      ==> heegner_twisted_point d0 r d1 h =
          group_sum (ec_group curve_a32)
            (group_carrier
              (class_group(ring_of_integers(imq_field (d0 * d1)))))
            (\a. group_zpow (ec_group curve_a32) (heegner_x0 (d0 * d1) a)
                   (genus_character (imq_field (d0 * d1)) d1 a))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[heegner_twisted_point; INT_OF_NUM_MUL] THEN
  MP_TAC(SPECL [`d0 * d1:num`; `d0:num`; `r * h:int`]
    HEEGNER_TWISTED_POINT_CLASS_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HS32_CONG_PRODUCT] THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(d0 * d1) DIV d0 = d1` SUBST1_TAC THENL
   [ASM_SMT_TAC[DIV_MULT; CONG];
    REFL_TAC]);;

let HEEGNER_TWISTED_POINT_TRACE = prove
 (`!d0 r.
      squarefree d0 /\ (d0 == 7) (mod 8) /\
      (r pow 2 == -- &d0) (mod &128) /\ (r == -- &1) (mod &4)
      ==> heegner_twisted_point d0 r 1 (&1) =
          group_sum (ec_group curve_a32)
            (group_carrier(class_group(ring_of_integers(imq_field d0))))
            (heegner_x0 d0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[heegner_twisted_point; INT_MUL_RID;
    HEEGNER_TWISTED_POINT_CLASS_GROUP; DIVIDES_REFL] THEN
  ASM_SMT_TAC[GROUP_SUM_EQ; SQUAREFREE_IMP_NZ; DIV_REFL; GENUS_CHARACTER_1;
    IMQ_FIELD; GROUP_ZPOW_1; HS32_X0_POINT]);;

(* ------------------------------------------------------------------------- *)
(* Sums over a finite group C of a family x of elements of an abelian group  *)
(* G, twisted by an integer valued function chi on C. The sum is unchanged   *)
(* by the substitution a |-> s a^-1. Hence, if chi(s a^-1) = chi(a) and an   *)
(* endomorphism f of G satisfies f(x a) = -x(s a^-1) + t for all a, then     *)
(* f(Y) = -Y + (sum of chi) t for the sum Y of the chi(a) x a.               *)
(* ------------------------------------------------------------------------- *)

let HS32_SUM_REFLECT = prove
 (`!(G:A group) (C:K group) (y:K->A) s.
        abelian_group G /\ s IN group_carrier C
        ==> group_sum G (group_carrier C)
              (\a. y(group_mul C s (group_inv C a))) =
            group_sum G (group_carrier C) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `C:K group`; `\b:K. (y:K->A)(group_mul C s b)`;
    `group_carrier(C:K group)`] GROUP_SUM_INV_REINDEX) THEN
  ASM_SIMP_TAC[SUBSET_REFL; GROUP_INV; GROUP_SUM_LEFT_TRANSLATE]);;

let HS32_SUM_CONJ = prove
 (`!(G:A group) (C:K group) (f:A->A) (t:A) (x:K->A) (chi:K->int) (s:K).
        abelian_group G /\ group_homomorphism(G,G) f /\
        t IN group_carrier G /\
        FINITE(group_carrier C) /\ s IN group_carrier C /\
        (!a. a IN group_carrier C ==> x a IN group_carrier G) /\
        (!a. a IN group_carrier C
             ==> chi(group_mul C s (group_inv C a)) = chi a) /\
        (!a. a IN group_carrier C
             ==> f(x a) =
                 group_mul G
                  (group_inv G (x(group_mul C s (group_inv C a)))) t)
        ==> f(group_sum G (group_carrier C)
                (\a. group_zpow G (x a) (chi a))) =
            group_mul G
             (group_inv G
               (group_sum G (group_carrier C)
                  (\a. group_zpow G (x a) (chi a))))
             (group_zpow G t (isum (group_carrier C) chi))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier C
          ==> (x:K->A)(group_mul C s (group_inv C a)) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `G:A group`; `f:A->A`; `group_carrier(C:K group)`;
    `\a:K. group_zpow G ((x:K->A) a) (chi a)`;
    `\a:K. group_inv G
            (group_zpow G ((x:K->A)(group_mul C s (group_inv C a)))
                          (chi(group_mul C s (group_inv C a))))`;
    `\a:K. group_zpow G (t:A) (chi a)`] HYF_SUM_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[GROUP_ZPOW; GROUP_INV; GROUP_HOMOMORPHISM_ZPOW;
               ABELIAN_GROUP_MUL_ZPOW; GROUP_INV_ZPOW] THEN
  DISCH_THEN(K ALL_TAC) THEN BINOP_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_INV o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW] THEN
    ASM_SMT_TAC[HS32_SUM_REFLECT];
    MATCH_MP_TAC GROUP_SUM_ZPOW_EXPONENTS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A character chi of a group with the values 1 and -1 that is 1 at p has    *)
(* chi(p^n a^-1) = chi(a). The genus character of a divisor d = 1 (mod 8) of *)
(* N is 1 at the class of the prime pp above 2.                              *)
(* ------------------------------------------------------------------------- *)

let HS32_SIGN_CHARACTER = prove
 (`!(G:A group) (chi:A->int) p a n.
        (!a. a IN group_carrier G ==> chi a = &1 \/ chi a = -- &1) /\
        (!a b. a IN group_carrier G /\ b IN group_carrier G
               ==> chi(group_mul G a b) = chi a * chi b) /\
        p IN group_carrier G /\ chi p = &1 /\ a IN group_carrier G
        ==> chi(group_mul G (group_pow G p n) (group_inv G a)) = chi a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(chi:A->int)(group_inv G a) = chi a /\
    chi(group_inv G p) = &1 /\
    chi(group_pow G p n) = chi(group_inv G p) pow n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HGA_SIGN_CHARACTER_POW; GROUP_INV; GROUP_POW_1; GROUP_INV_INV];
    ASM_SIMP_TAC[GROUP_INV; GROUP_POW; INT_POW_ONE; INT_MUL_LID]]);;

let HS32_CHARACTER_REFLECT = prove
 (`!N d n a.
        squarefree N /\ (N == 7) (mod 8) /\ d divides N /\
        (d == 1) (mod 8) /\
        a IN group_carrier(class_group(ring_of_integers(imq_field N)))
        ==> genus_character (imq_field N) d
              (group_mul (class_group(ring_of_integers(imq_field N)))
                (group_pow (class_group(ring_of_integers(imq_field N)))
                  (ideal_class (ring_of_integers(imq_field N))
                               (heegner_pp N 1)) n)
                (group_inv (class_group(ring_of_integers(imq_field N))) a)) =
            genus_character (imq_field N) d a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` IMQ_FIELD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d == 1) (mod 4)` ASSUME_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!m n x y:num. (x == y) (mod (m * n)) ==> (x == y) (mod m)`) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HS32_SIGN_CHARACTER THEN
  ASM_SIMP_TAC[HYF_PP_CLASS; GENUS_CHARACTER_MUL; GENUS_CHARACTER_PRIME_TWO;
    HEEGNER_PP_PRIME_1; HGA_IMQ_OPS; HS32_DIVISOR]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation on the twisted sum: Y |-> -Y + k (2,4), where k is    *)
(* the sum of the values of the genus character of d1 over the class group.  *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TWISTED_POINT_CNJ = prove
 (`!d0 d1 r h.
      squarefree(d0 * d1) /\ (d0 == 7) (mod 8) /\ (d1 == 1) (mod 8) /\
      (r pow 2 == -- &d0) (mod &128) /\ (r == -- &1) (mod &4) /\
      (h pow 2 == &d1) (mod &128) /\ (h == &1) (mod &4)
      ==> ?k. ec_map cnj (heegner_twisted_point d0 r d1 h) =
              ec_add curve_a32
                (ec_neg curve_a32 (heegner_twisted_point d0 r d1 h))
                (group_zpow (ec_group curve_a32) (SOME(Cx(&2),Cx(&4))) k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HEEGNER_TWISTED_POINT_CHARACTER) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MP_TAC(SPEC_ALL HS32_CONG_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASSUME_TAC(NUMBER_RULE `(d1:num) divides d0 * d1`) THEN
  ABBREV_TAC `N:num = d0 * d1` THEN
  EXISTS_TAC
   `isum (group_carrier(class_group(ring_of_integers(imq_field N))))
         (genus_character (imq_field N) d1)` THEN
  REWRITE_TAC[GSYM(el 1 (CONJUNCTS MODPARAM_A32_OPERATIONS));
              GSYM(el 2 (CONJUNCTS MODPARAM_A32_OPERATIONS))] THEN
  MATCH_MP_TAC(ISPECL
   [`ec_group curve_a32`; `class_group(ring_of_integers(imq_field N))`;
    `ec_map cnj`; `SOME(Cx(&2),Cx(&4))`; `heegner_x0 N`;
    `genus_character (imq_field N) d1`;
    `group_pow (class_group(ring_of_integers(imq_field N)))
       (ideal_class (ring_of_integers(imq_field N)) (heegner_pp N 1)) 5`]
   HS32_SUM_CONJ) THEN
  ASM_SIMP_TAC[CURVE_A32_GROUP; CURVE_A32_CNJ; CURVE_A32_TORSION;
    HYF_CLASS_GROUP; GROUP_POW; HYF_PP_CLASS; HS32_X0_POINT;
    HS32_CHARACTER_REFLECT; MODPARAM_A32_OPERATIONS; HEEGNER_X0_CNJ]);;
