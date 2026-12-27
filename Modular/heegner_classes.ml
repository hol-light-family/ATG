(* ========================================================================= *)
(* The classes of binary quadratic forms of level M under Gamma_0(M): they   *)
(* are finitely many, and sums over the classes can be taken over any set    *)
(* of representatives.                                                       *)
(*                                                                           *)
(* The forms (a,b,c), the sets heegner_forms M D b0 (a > 0, M | a,           *)
(* b == b0 (mod 2 M), discriminant D), their classes heegner_classes M D b0  *)
(* under the substitutions of congruence_subgroup_0 M and the sum            *)
(* heegner_class_sum M d0 D b0 f of form_genus_character d0 q *              *)
(* f(form_root q) over the classes are defined in Modular/heegner_forms.ml.  *)
(*                                                                           *)
(* Main results:                                                             *)
(*   FORM_SUBST_REDUCED: every positive definite form is carried by a        *)
(*     substitution of the modular group to a reduced form, one with         *)
(*     |b| <= a <= c (the form whose root lies in the fundamental domain of  *)
(*     the modular group). FORM_REDUCED_FINITE: there are finitely many      *)
(*     reduced forms of a given discriminant.                                *)
(*   HEEGNER_CLASSES_FINITE: for M > 0 and D < 0 the set                     *)
(*     heegner_classes M D b0 is finite (every class contains a form         *)
(*     rho o x^-1 with rho reduced and x in a finite set of representatives  *)
(*     of the cosets of Gamma_0(M) in the modular group).                    *)
(*   HEEGNER_CLASSES_REPRESENTATIVES_EXIST,                                  *)
(*     HEEGNER_CLASSES_REPRESENTATIVES_IMAGE,                                *)
(*     HEEGNER_CLASSES_REPRESENTATIVES_FINITE: for D < 0 there is a set of   *)
(*     representatives, a subset R of heegner_forms M D b0 that contains     *)
(*     exactly one form q o g, g in Gamma_0(M), for every q; for such a set  *)
(*     the map from a form to its class is a bijection of R with             *)
(*     heegner_classes M D b0, and R is finite for M > 0.                    *)
(*   HEEGNER_CLASSES_CHOICE, HEEGNER_CLASSES_CHOICE_CHARACTER,               *)
(*     HEEGNER_CLASSES_CHOICE_ROOT: the form CHOICE c of the class c of q is *)
(*     q o g for some g in Gamma_0(M); it has the genus characters of q,     *)
(*     and a function on the upper half-plane that is invariant under        *)
(*     Gamma_0(M) has the same value at its root and at the root of q        *)
(*     (FORM_ROOT_SUBST_INVARIANT).                                          *)
(*   HEEGNER_CLASS_SUM_REPRESENTATIVES: for a function f invariant under     *)
(*     Gamma_0(M), heegner_class_sum M d0 D b0 f is the sum of               *)
(*     form_genus_character d0 q * f(form_root q) over any set of            *)
(*     representatives.                                                      *)
(*   HEEGNER_CLASS_SUM_FLIP: heegner_class_sum M d0 D (-b0) f =              *)
(*     heegner_class_sum M d0 D b0 (\z. f(-cnj z)): the map                  *)
(*     (a,b,c) |-> (a,-b,c) carries representatives for b0 to                *)
(*     representatives for -b0 (FORM_SUBST_FLIP_ORBIT), keeps the genus      *)
(*     characters and reflects the roots.                                    *)
(*                                                                           *)
(* The reduction theory of positive definite forms is that of Lagrange and   *)
(* Gauss; see Cox, "Primes of the form x^2 + n y^2" (the section on          *)
(* quadratic forms). For the classes of forms of level M under Gamma_0(M)    *)
(* see Gross, Kohnen and Zagier, "Heegner points and derivatives of          *)
(* L-series. II".                                                            *)
(* ========================================================================= *)

needs "Modular/heegner_forms.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Reduction. The root of a positive definite form is moved into the         *)
(* fundamental domain by some h in the modular group; the form q o h^-1 has  *)
(* that point as its root, and |Re z| <= 1/2, |z| >= 1 say |b| <= a <= c.    *)
(* ------------------------------------------------------------------------- *)

let FORM_SUBST_REDUCED = prove
 (`!a b c:int.
        &0 < a /\ b pow 2 - &4 * a * c < &0
        ==> ?g a' b' c'.
                g IN group_carrier modular_group /\
                form_subst g (a,b,c) = (a',b',c') /\
                abs b' <= a' /\ a' <= c'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `form_root(a,b,c)` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_SIMP_TAC[FORM_ROOT] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `g = group_inv modular_group h` THEN
  SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a' b' c':int. form_subst g (a,b,c) = (a',b',c')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXISTS_PAIR_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`g:int^2^2`; `a':int`; `b':int`; `c':int`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL FORM_SUBST_POSITIVE) THEN
  MP_TAC(SPEC_ALL FORM_SUBST_DISCRIMINANT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL FORM_ROOT_SUBST_INV) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
  SUBGOAL_THEN `&0 < real_of_int a'` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  REWRITE_TAC[int_le; int_abs_th] THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
   [REWRITE_TAC[FORM_ROOT_RE_IM; REAL_ABS_DIV; REAL_ABS_NEG] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    DISCH_THEN(MP_TAC o SPEC `2` o MATCH_MP REAL_POW_LE_1) THEN
    ASM_SIMP_TAC[FORM_ROOT_NORM; REAL_LE_RDIV_EQ; REAL_MUL_LID]]);;

let FORM_REDUCED_FINITE = prove
 (`!D. FINITE {(a:int,b:int,c:int) |
               &0 < a /\ abs b <= a /\ a <= c /\
               b pow 2 - &4 * a * c = D}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{a:int | D <= a /\ a <= --D} CROSS
    {b:int | D <= b /\ b <= --D} CROSS
    {c:int | D <= c /\ c <= --D}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG; SUBSET; FORALL_PAIR_THM;
    IN_ELIM_TRIPLE_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:int) pow 2 <= a pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_LE_SQUARE_ABS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(a:int) pow 2 <= a * c /\ a * &1 <= a * c /\
                &1 * c <= a * c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_POW_2; INT_LE_RMUL];
    ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness of the set of classes. With q o g = rho reduced and g = g0 x,  *)
(* g0 in Gamma_0(M), x one of finitely many coset representatives, the class *)
(* of q is the class of q o g0 = rho o x^-1.                                 *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_CLASSES_FINITE = prove
 (`!M D b0. ~(M = 0) /\ D < &0 ==> FINITE(heegner_classes M D b0)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
  MP_TAC(ISPECL [`modular_group`; `congruence_subgroup_0 M`]
    RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`modular_group`; `congruence_subgroup_0 M`;
                 `r:int^2^2->bool`] RIGHT_COSET_REPRESENTATIVES_CARD) THEN
  ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\p. {form_subst g
                  (form_subst (group_inv modular_group (FST p)) (SND p)) |
                g | g IN congruence_subgroup_0 M})
          (r CROSS
           {(a:int,b:int,c:int) |
            &0 < a /\ abs b <= a /\ a <= c /\
            b pow 2 - &4 * a * c = D})` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FORM_REDUCED_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_HEEGNER_CLASSES; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `cl:int#int#int->bool` THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN
  REWRITE_TAC[IN_HEEGNER_FORMS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FORM_SUBST_REDUCED) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_mul modular_group g (group_inv modular_group y) IN
    congruence_subgroup_0 M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_TRIPLE_THM] THEN
  MAP_EVERY EXISTS_TAC [`y:int^2^2`; `a':int`; `b':int`; `c':int`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL FORM_SUBST_POSITIVE) THEN
  MP_TAC(SPEC_ALL FORM_SUBST_DISCRIMINANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `form_subst (group_inv modular_group y) (a',b',c') =
    form_subst (group_mul modular_group g (group_inv modular_group y))
               (a,b,c)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[MODULAR_GROUP_MUL; FORM_SUBST_MUL];
    ASM_SMT_TAC[FORM_SUBST_ORBIT_SUBST]]);;

(* ------------------------------------------------------------------------- *)
(* Sets of representatives of the classes.                                   *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_CLASSES_REPRESENTATIVES_EXIST = prove
 (`!M D b0.
        D < &0
        ==> ?R. R SUBSET heegner_forms M D b0 /\
                !q. q IN heegner_forms M D b0
                    ==> ?!q'. q' IN R /\
                              ?g. g IN congruence_subgroup_0 M /\
                                  q' = form_subst g q`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`M:num`; `b0:int`] o
    MATCH_MP (ONCE_REWRITE_RULE[SWAP_FORALL_THM] (ONCE_REWRITE_RULE
     [SWAP_FORALL_THM] HEEGNER_CLASSES_PARTITION))) THEN
  EXISTS_TAC `IMAGE CHOICE (heegner_classes M D b0)` THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[IN_UNIONS; CHOICE_DEF];
    ALL_TAC] THEN
  X_GEN_TAC `q:int#int#int` THEN DISCH_TAC THEN
  ABBREV_TAC `c0 = {form_subst g q | g | g IN congruence_subgroup_0 M}` THEN
  SUBGOAL_THEN `c0 IN heegner_classes M D b0` ASSUME_TAC THENL
   [REWRITE_TAC[IN_HEEGNER_CLASSES] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
   `!q'. (?g. g IN congruence_subgroup_0 M /\ q' = form_subst g q) <=>
         q' IN c0`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "c0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE] THEN
  EXISTS_TAC `CHOICE(c0:int#int#int->bool)` THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; IMP_CONJ; FORALL_IN_IMAGE; CHOICE_DEF] THEN
  ASM_SMT_TAC[DISJOINT; CHOICE_DEF]);;

let HEEGNER_CLASSES_REPRESENTATIVES_IMAGE = prove
 (`!M D b0 R.
        R SUBSET heegner_forms M D b0 /\
        (!q. q IN heegner_forms M D b0
             ==> ?!q'. q' IN R /\
                       ?g. g IN congruence_subgroup_0 M /\
                           q' = form_subst g q)
        ==> heegner_classes M D b0 =
            IMAGE (\q. {form_subst g q | g | g IN congruence_subgroup_0 M})
                  R /\
            (!q q'. q IN R /\ q' IN R /\
                    {form_subst g q | g | g IN congruence_subgroup_0 M} =
                    {form_subst g q' | g | g IN congruence_subgroup_0 M}
                    ==> q = q')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")) THEN
  ASSUME_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_HEEGNER_CLASSES;
      LEFT_IMP_EXISTS_THM] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`c:int#int#int->bool`; `q:int#int#int`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      USE_THEN "rep" (MP_TAC o SPEC `q:int#int#int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(X_CHOOSE_THEN `q':int#int#int` (CONJUNCTS_THEN2 MP_TAC
       (X_CHOOSE_THEN `g:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
          SUBST1_TAC)))) THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `form_subst g (q:int#int#int)` THEN
      ASM_SIMP_TAC[FORM_SUBST_ORBIT_SUBST];
      ASM_SMT_TAC[]];
    MAP_EVERY X_GEN_TAC [`q1:int#int#int`; `q2:int#int#int`] THEN
    STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `q1:int#int#int`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`q1:int#int#int`; `q2:int#int#int`] o
      CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_ID; MODULAR_GROUP; FORM_SUBST_ID];
      MP_TAC(SPECL [`congruence_subgroup_0 M`; `q1:int#int#int`;
                    `q2:int#int#int`] FORM_SUBST_ORBIT_EQ) THEN
      ASM_REWRITE_TAC[]]]);;

let HEEGNER_CLASSES_REPRESENTATIVES_FINITE = prove
 (`!M D b0 R.
        ~(M = 0) /\ D < &0 /\
        R SUBSET heegner_forms M D b0 /\
        (!q. q IN heegner_forms M D b0
             ==> ?!q'. q' IN R /\
                       ?g. g IN congruence_subgroup_0 M /\
                           q' = form_subst g q)
        ==> FINITE R`,
  ASM_SMT_TAC[HEEGNER_CLASSES_REPRESENTATIVES_IMAGE; HEEGNER_CLASSES_FINITE;
    FINITE_IMAGE_INJ_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The form that CHOICE picks in a class: its genus characters, and the      *)
(* values at its root of the functions invariant under Gamma_0(M).           *)
(* ------------------------------------------------------------------------- *)

let FORM_ROOT_SUBST_INVARIANT = prove
 (`!h (f:complex->A) g a b c.
        h SUBSET group_carrier modular_group /\
        (!g z. g IN h /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        g IN h /\ &0 < a /\ b pow 2 - &4 * a * c < &0
        ==> f(form_root(form_subst g (a,b,c))) = f(form_root(a,b,c))`,
  ASM_SMT_TAC[FORM_ROOT_SUBST_IN_UPPER_HALFPLANE; FORM_ROOT_SUBST]);;

let HEEGNER_CLASSES_CHOICE = prove
 (`!M q. ?g. g IN congruence_subgroup_0 M /\
             CHOICE {form_subst g q | g | g IN congruence_subgroup_0 M} =
             form_subst g q`,
  ASM_SMT_TAC[CHOICE_DEF; MEMBER_NOT_EMPTY; FORM_SUBST_ORBIT_REFL;
    SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

let HEEGNER_CLASSES_CHOICE_CHARACTER = prove
 (`!M d q.
        ODD d /\ squarefree d
        ==> form_genus_character d
              (CHOICE {form_subst g q | g | g IN congruence_subgroup_0 M}) =
            form_genus_character d q`,
  ASM_SMT_TAC[HEEGNER_CLASSES_CHOICE; IN_CONGRUENCE_SUBGROUP_0;
    FORM_GENUS_CHARACTER_FORM_SUBST]);;

let HEEGNER_CLASSES_CHOICE_ROOT = prove
 (`!M D b0 (f:complex->A) q.
        D < &0 /\
        (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        q IN heegner_forms M D b0
        ==> f(form_root
               (CHOICE {form_subst g q | g | g IN congruence_subgroup_0 M})) =
            f(form_root q)`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN
  REWRITE_TAC[IN_HEEGNER_FORMS] THEN STRIP_TAC THEN
  X_CHOOSE_THEN `g:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)
   (SPECL [`M:num`; `(a:int,b:int,c:int)`] HEEGNER_CLASSES_CHOICE) THEN
  ASM_SMT_TAC[FORM_ROOT_SUBST_INVARIANT; SUBGROUP_OF_IMP_SUBSET;
    SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the classes is the sum over any set of representatives.      *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_CLASS_SUM_REPRESENTATIVES = prove
 (`!M d0 D b0 f R.
        ~(M = 0) /\ D < &0 /\ ODD d0 /\ squarefree d0 /\
        (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        R SUBSET heegner_forms M D b0 /\
        (!q. q IN heegner_forms M D b0
             ==> ?!q'. q' IN R /\
                       ?g. g IN congruence_subgroup_0 M /\
                           q' = form_subst g q)
        ==> heegner_class_sum M d0 D b0 f =
            vsum R (\q. Cx(real_of_int(form_genus_character d0 q)) *
                        f(form_root q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_CLASSES_REPRESENTATIVES_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL HEEGNER_CLASSES_REPRESENTATIVES_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[heegner_class_sum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `q:int#int#int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `q IN heegner_forms M D b0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HEEGNER_CLASSES_CHOICE_CHARACTER] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC HEEGNER_CLASSES_CHOICE_ROOT THEN
  MAP_EVERY EXISTS_TAC [`D:int`; `b0:int`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classes of the forms (a,-b,c). The substitution y |-> -y, the matrix  *)
(* ring_mat2 (&1) (&0) (&0) (-- &1) of determinant -1, carries (a,b,c) to    *)
(* (a,-b,c) and the class of a form under Gamma_0(M) to a class.             *)
(* ------------------------------------------------------------------------- *)

let FORM_SUBST_FLIP_MATRIX = prove
 (`!a b c:int.
        form_subst (ring_mat2 (&1) (&0) (&0) (-- &1)) (a,b,c) = (a,--b,c)`,
  REWRITE_TAC[FORM_SUBST_MAT2; PAIR_EQ] THEN INT_ARITH_TAC);;

let FORM_SUBST_FLIP_ORBIT = prove
 (`!M a b c a' b' c':int.
        (?g. g IN congruence_subgroup_0 M /\
             (a',b',c') = form_subst g (a,b,c))
        ==> (?g. g IN congruence_subgroup_0 M /\
                 (a',--b',c') = form_subst g (a,--b,c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  ASM_SMT_TAC[CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL; FORM_SUBST_FLIP]);;

let HEEGNER_CLASS_SUM_FLIP = prove
 (`!M d0 D b0 f.
        ~(M = 0) /\ D < &0 /\ ODD d0 /\ squarefree d0 /\
        (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z)
        ==> heegner_class_sum M d0 D (--b0) f =
            heegner_class_sum M d0 D b0 (\z. f(--cnj z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_CLASSES_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:int#int#int->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep"))) THEN
  MP_TAC(SPEC_ALL HEEGNER_CLASSES_REPRESENTATIVES_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `d0:num`; `D:int`; `b0:int`;
    `\z. (f:complex->complex)(--cnj z)`; `R:int#int#int->bool`]
   HEEGNER_CLASS_SUM_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
    ASM_SMT_TAC[IN_UPPER_HALFPLANE; FORM_FLIP_FRACTIONAL_LINEAR;
      CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL; IM_NEG; IM_CNJ];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `d0:num`; `D:int`; `--b0:int`; `f:complex->complex`;
    `IMAGE (form_subst (ring_mat2 (&1) (&0) (&0) (-- &1)))
           (R:int#int#int->bool)`]
   HEEGNER_CLASS_SUM_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                  FORM_SUBST_FLIP_MATRIX; HEEGNER_FORMS_FLIP] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `(a:int,--b:int,c:int)`) THEN
    ANTS_TAC THENL
     [ONCE_REWRITE_TAC[GSYM HEEGNER_FORMS_FLIP] THEN
      ASM_REWRITE_TAC[INT_NEG_NEG];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; EXISTS_PAIR_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "uniq")) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o MATCH_MP FORM_SUBST_FLIP_ORBIT)) THEN
    REWRITE_TAC[INT_NEG_NEG] THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; FORM_SUBST_FLIP_MATRIX];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FORM_SUBST_FLIP_MATRIX] THEN
    MAP_EVERY X_GEN_TAC [`x1:int`; `x2:int`; `x3:int`] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP FORM_SUBST_FLIP_ORBIT) THEN
    REWRITE_TAC[INT_NEG_NEG] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`y1:int`; `y2:int`; `y3:int`] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP FORM_SUBST_FLIP_ORBIT) THEN
    REWRITE_TAC[INT_NEG_NEG] THEN DISCH_TAC THEN
    USE_THEN "uniq" (MP_TAC o SPECL
     [`(x1:int,x2:int,x3:int)`; `(y1:int,y2:int,y3:int)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[PAIR_EQ]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[VSUM_IMAGE; FORALL_PAIR_THM; FORM_SUBST_FLIP_MATRIX; PAIR_EQ;
    INT_EQ_NEG2] THEN
  MATCH_MP_TAC VSUM_EQ THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; o_THM; FORM_SUBST_FLIP_MATRIX; FORM_ROOT_FLIP;
    FORM_GENUS_CHARACTER_FLIP]);;
