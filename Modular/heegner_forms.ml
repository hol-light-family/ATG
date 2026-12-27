(* ========================================================================= *)
(* Binary quadratic forms of level M, their roots in the upper half-plane    *)
(* and the action of the modular group and of Gamma_0(M) on them.            *)
(*                                                                           *)
(* A form a x^2 + b x y + c y^2 with integer coefficients is the triple      *)
(* (a,b,c):int#int#int; its discriminant is b^2 - 4 a c.                     *)
(*                                                                           *)
(*   heegner_forms M D b0   the forms with a > 0, M | a, b == b0 (mod 2 M)   *)
(*                          and discriminant D (positive definite for D < 0) *)
(*   form_root (a,b,c)      (-b + i sqrt(4 a c - b^2)) / (2 a): for a > 0    *)
(*                          and a negative discriminant, the root of         *)
(*                          a z^2 + b z + c in the upper half-plane          *)
(*   form_subst g (a,b,c)   the form (x,y) |-> q(g (x,y)) for q = (a,b,c)    *)
(*                          and an integer matrix g; for the matrix          *)
(*                          g = ring_mat2 p q r s it is the form             *)
(*                          q(p x + q y, r x + s y) (FORM_SUBST_MAT2)        *)
(*   heegner_classes M D b0 the orbits of heegner_forms M D b0 under the     *)
(*                          substitutions of congruence_subgroup_0 M, as     *)
(*                          sets of forms                                    *)
(*   heegner_class_sum M d0 D b0 f                                           *)
(*                          the sum over these classes of                    *)
(*                          form_genus_character d0 q * f(form_root q),      *)
(*                          where q is a form of the class (CHOICE)          *)
(*                                                                           *)
(* Main results:                                                             *)
(*   FORM_ROOT, FORM_ROOT_UNIQUE, FORM_ROOT_INJECTIVE: for a > 0 and         *)
(*     b^2 - 4 a c < 0, form_root(a,b,c) is in the upper half-plane and is   *)
(*     the only root of a z^2 + b z + c there; two such forms with the same  *)
(*     discriminant and the same root are equal. FORM_ROOT_RE_IM,            *)
(*     FORM_ROOT_NORM: the real and imaginary parts of the root, and         *)
(*     |root|^2 = c / a.                                                     *)
(*   FORM_SUBST_MUL, FORM_SUBST_ID, FORM_SUBST_INV: substitution is a right  *)
(*     action, (q o g) o h = q o (g h), q o I = q, and the matrices of the   *)
(*     modular group act by bijections.                                      *)
(*   FORM_SUBST_DISCRIMINANT, FORM_SUBST_POSITIVE: a substitution of the     *)
(*     modular group preserves the discriminant, and the sign of a for a     *)
(*     positive definite form (FORM_POSITIVE_DEFINITE: such a form has       *)
(*     positive values away from (0,0)).                                     *)
(*   FORM_ROOT_SUBST, FORM_ROOT_SUBST_INV: g (root of q o g) = root of q,    *)
(*     that is, root of q o g = g^-1 (root of q), for g in the modular group *)
(*     acting by fractional_linear.                                          *)
(*   FORM_GENUS_CHARACTER_FORM_SUBST: the genus characters of forms are      *)
(*     invariant under the substitutions of the modular group.               *)
(*   HEEGNER_FORMS_SUBST: for D < 0, congruence_subgroup_0 M maps            *)
(*     heegner_forms M D b0 to itself.                                       *)
(*   HEEGNER_FORMS_STABILIZER: for 4 | M and D < 0 only the matrices I and   *)
(*     -I of congruence_subgroup_0 M fix a form of heegner_forms M D b0 (an  *)
(*     element that fixes a definite form and is not I or -I has the trace   *)
(*     0, 1 or -1, which is impossible for a matrix of determinant 1 whose   *)
(*     lower left entry is divisible by 4).                                  *)
(*   FORM_ROOT_FLIP, FORM_SUBST_FLIP, HEEGNER_FORMS_FLIP,                    *)
(*     FORM_FLIP_FRACTIONAL_LINEAR: the form (a,-b,c) has the root           *)
(*     -cnj(root of (a,b,c)); it lies in heegner_forms M D (-b0) iff (a,b,c) *)
(*     lies in heegner_forms M D b0; and the passage to (a,-b,c) and the     *)
(*     reflection z |-> -cnj z commute with substitutions and with the       *)
(*     action on the upper half-plane when the matrix ring_mat2 p q r s is   *)
(*     replaced by ring_mat2 p (-q) (-r) s.                                  *)
(*   FORM_SUBST_ORBIT_REFL, FORM_SUBST_ORBIT_SUBST, FORM_SUBST_ORBIT_EQ,     *)
(*     FORM_SUBST_ORBIT_DISJOINT: the orbits {q o x | x in h} of a subgroup  *)
(*     h of the modular group: q lies in its orbit, the orbits of q and of   *)
(*     q o g are equal for g in h, and two orbits are equal or disjoint.     *)
(*   HEEGNER_CLASSES_PARTITION: for D < 0 the classes are nonempty, pairwise *)
(*     disjoint, and their union is heegner_forms M D b0.                    *)
(*                                                                           *)
(* The sets of forms are those of Gross, Kohnen and Zagier, "Heegner points  *)
(* and derivatives of L-series. II" (the forms [a,b,c] with a divisible by   *)
(* the level and b in a fixed residue class modulo twice the level), used    *)
(* in the same way by Bruinier and Ono, "Heegner divisors, L-functions and   *)
(* harmonic weak Maass forms". For the root of a form and the action of the  *)
(* modular group on forms see Cox, "Primes of the form x^2 + n y^2" (the     *)
(* sections on quadratic forms and on orders and quadratic forms).           *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 37 theorems of this file are kept.  *)

needs "ANT/form_genus_character.ml";;
needs "Modular/congruence.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let heegner_forms = new_definition
 `heegner_forms (M:num) (D:int) (b0:int) =
        {(a:int,b:int,c:int) | &0 < a /\ (&M:int) divides a /\
                               (b == b0) (mod &(2 * M)) /\
                               b pow 2 - &4 * a * c = D}`;;

let form_root = new_definition
 `form_root (a:int,b:int,c:int) =
        (--Cx(real_of_int b) +
         ii * Cx(sqrt(real_of_int(&4 * a * c - b pow 2)))) /
        (Cx(&2) * Cx(real_of_int a))`;;

let form_subst = new_definition
 `form_subst (g:int^2^2) (a:int,b:int,c:int) =
        (a * g$1$1 pow 2 + b * g$1$1 * g$2$1 + c * g$2$1 pow 2,
         &2 * a * g$1$1 * g$1$2 + b * (g$1$1 * g$2$2 + g$1$2 * g$2$1) +
         &2 * c * g$2$1 * g$2$2,
         a * g$1$2 pow 2 + b * g$1$2 * g$2$2 + c * g$2$2 pow 2)`;;

let heegner_classes = new_definition
 `heegner_classes (M:num) (D:int) (b0:int) =
        {{form_subst g q | g | g IN congruence_subgroup_0 M} | q |
         q IN heegner_forms M D b0}`;;

let heegner_class_sum = new_definition
 `heegner_class_sum (M:num) (d0:num) (D:int) (b0:int)
                    (f:complex->complex) =
        vsum (heegner_classes M D b0)
             (\c. Cx(real_of_int(form_genus_character d0 (CHOICE c))) *
                  f(form_root(CHOICE c)))`;;

let IN_HEEGNER_FORMS = prove
 (`!M D b0 a b c:int.
        (a,b,c) IN heegner_forms M D b0 <=>
        &0 < a /\ (&M:int) divides a /\ (b == b0) (mod &(2 * M)) /\
        b pow 2 - &4 * a * c = D`,
  REWRITE_TAC[heegner_forms; IN_ELIM_TRIPLE_THM]);;

let IN_HEEGNER_CLASSES = prove
 (`!M D b0 c.
        c IN heegner_classes M D b0 <=>
        ?q. q IN heegner_forms M D b0 /\
            c = {form_subst g q | g | g IN congruence_subgroup_0 M}`,
  REWRITE_TAC[heegner_classes; IN_ELIM_THM]);;

let FORM_SUBST_MAT2 = prove
 (`!p q r s a b c:int.
        form_subst (ring_mat2 p q r s) (a,b,c) =
        (a * p pow 2 + b * p * r + c * r pow 2,
         &2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s,
         a * q pow 2 + b * q * s + c * s pow 2)`,
  REWRITE_TAC[form_subst; RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* The root of a positive definite form in the upper half-plane.             *)
(* ------------------------------------------------------------------------- *)

let FORM_ROOT_RE_IM = prove
 (`!a b c:int.
        Re(form_root(a,b,c)) = --(real_of_int b) / (&2 * real_of_int a) /\
        Im(form_root(a,b,c)) =
        sqrt(real_of_int(&4 * a * c - b pow 2)) / (&2 * real_of_int a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[form_root; GSYM CX_MUL; GSYM CX_NEG; RE_DIV_CX; IM_DIV_CX;
              RE_ADD; IM_ADD; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

let FORM_ROOT = prove
 (`!a b c. &0 < a /\ b pow 2 - &4 * a * c < &0
          ==> form_root(a,b,c) IN upper_halfplane /\
              Cx(real_of_int a) * form_root(a,b,c) pow 2 +
              Cx(real_of_int b) * form_root(a,b,c) + Cx(real_of_int c) =
              Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < real_of_int a /\ &0 < real_of_int(&4 * a * c - b pow 2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; FORM_ROOT_RE_IM; REAL_LT_DIV; SQRT_POS_LT];
    ALL_TAC] THEN
  REWRITE_TAC[form_root] THEN
  MP_TAC(SPEC `real_of_int(&4 * a * c - b pow 2)` SQRT_POW_2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_pow_th; int_of_num_th; CX_SUB;
    CX_MUL; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(real_of_int a) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let FORM_ROOT_NORM = prove
 (`!a b c. &0 < a /\ b pow 2 - &4 * a * c < &0
           ==> norm(form_root(a,b,c)) pow 2 =
               real_of_int c / real_of_int a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_SQNORM; FORM_ROOT_RE_IM] THEN
  SUBGOAL_THEN
   `&0 < real_of_int a /\ &0 <= real_of_int(&4 * a * c - b pow 2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_DIV; SQRT_POW_2; int_sub_th; int_mul_th; int_pow_th;
    int_of_num_th] THEN
  UNDISCH_TAC `&0 < real_of_int a` THEN CONV_TAC REAL_FIELD);;

let FORM_ROOT_UNIQUE = prove
 (`!a b c z. &0 < a /\ z IN upper_halfplane /\
            Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
            Cx(real_of_int c) = Cx(&0)
            ==> z = form_root(a,b,c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; COMPLEX_EQ; FORM_ROOT_RE_IM; COMPLEX_POW_2;
    RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX; complex_mul; RE; IM;
    REAL_ADD_RID; int_lt; int_sub_th; int_mul_th; int_pow_th;
    int_of_num_th] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`real_of_int c`,`C:real`; `real_of_int b`,`B:real`;
    `real_of_int a`,`A:real`; `Im z`,`y:real`; `Re z`,`x:real`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x = --B / (&2 * A) /\ &4 * A * C - B pow 2 = (&2 * A * y) pow 2`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[POW_2_SQRT_ABS; REAL_ABS_MUL; REAL_ABS_NUM;
    REAL_ARITH `&0 < x ==> abs x = x`; REAL_FIELD `&0 < A ==> (&2 * A * y) /
    (&2 * A) = y`]);;

let FORM_ROOT_INJECTIVE = prove
 (`!a b c a' b' c'.
        &0 < a /\ &0 < a' /\ b pow 2 - &4 * a * c < &0 /\
        b' pow 2 - &4 * a' * c' = b pow 2 - &4 * a * c /\
        form_root(a',b',c') = form_root(a,b,c)
        ==> a' = a /\ b' = b /\ c' = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < real_of_int a /\ &0 < real_of_int a' /\
    &0 < sqrt(real_of_int(&4 * a * c - b pow 2))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SQRT_POS_LT) THEN
    REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPLEX_EQ]) THEN
  REWRITE_TAC[FORM_ROOT_RE_IM] THEN
  SUBGOAL_THEN
   `&4 * (a':int) * c' - b' pow 2 = &4 * a * c - b pow 2`
  SUBST1_TAC THENL [ASM_INT_ARITH_TAC; REWRITE_TAC[IMP_IMP]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_FIELD
   `(--b' / (&2 * a') = --b / (&2 * a) /\ s / (&2 * a') = s / (&2 * a)) /\
    &0 < a /\ &0 < a' /\ &0 < s
    ==> a' = a /\ b' = b`)) THEN
  REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[INT_ARITH `(b:int) pow 2 - &4 * a * c' = b pow 2 - &4 * a * c <=>
    a * (c' - c) = &0`; INT_ENTIRE] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Substitutions: a right action of the integer matrices on the forms. The   *)
(* matrices of the modular group preserve the discriminant and the positive  *)
(* definite forms.                                                           *)
(* ------------------------------------------------------------------------- *)

let FORM_SUBST_MUL = prove
 (`!g h q. form_subst (ring_matrix_mul integer_ring g h) q =
          form_subst h (form_subst g q)`,
  REWRITE_TAC[FORALL_RING_MAT2; FORALL_PAIR_THM; INTEGER_MATRIX_MUL_MAT2;
              FORM_SUBST_MAT2; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

let FORM_SUBST_ID = prove
 (`!q. form_subst (ring_mat2 (&1) (&0) (&0) (&1)) q = q`,
  REWRITE_TAC[FORALL_PAIR_THM; FORM_SUBST_MAT2; PAIR_EQ] THEN
  INT_ARITH_TAC);;

let FORM_SUBST_INV = prove
 (`!g q. g IN group_carrier modular_group
         ==> form_subst (group_inv modular_group g) (form_subst g q) = q /\
             form_subst g (form_subst (group_inv modular_group g) q) = q`,
  ASM_SMT_TAC[FORM_SUBST_MUL; MODULAR_GROUP_MUL; GROUP_MUL_RINV;
    GROUP_MUL_LINV; MODULAR_GROUP; FORM_SUBST_ID]);;

let FORM_SUBST_DISCRIMINANT = prove
 (`!g a b c a' b' c'.
        g IN group_carrier modular_group /\
        form_subst g (a,b,c) = (a',b',c')
        ==> b' pow 2 - &4 * a' * c' = b pow 2 - &4 * a * c`,
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; FORM_SUBST_MAT2; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM))) THEN
  CONV_TAC INT_RING);;

let FORM_POSITIVE_DEFINITE = prove
 (`!a b c x y:int.
        &0 < a /\ b pow 2 - &4 * a * c < &0 /\ ~(x = &0 /\ y = &0)
        ==> &0 < a * x pow 2 + b * x * y + c * y pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < (a:int) * (a * x pow 2 + b * x * y + c * y pow 2)`
  MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[INT_LT_MUL_EQ]] THEN
  ASM_CASES_TAC `y:int = &0` THENL
   [ASM_SMT_TAC[INT_LT_MUL;
     INT_LT_POW_2];
    MP_TAC(SPEC `&2 * a * x + b * y:int` INT_LE_POW_2) THEN
    SUBGOAL_THEN `&0 < (&4 * a * c - b pow 2) * (y:int) pow 2` MP_TAC THENL
     [ASM_SMT_TAC[INT_LT_MUL; INT_LT_POW_2];
      INT_ARITH_TAC]]);;

let FORM_SUBST_POSITIVE = prove
 (`!g a b c a' b' c'.
        g IN group_carrier modular_group /\
        &0 < a /\ b pow 2 - &4 * a * c < &0 /\
        form_subst g (a,b,c) = (a',b',c')
        ==> &0 < a'`,
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  ASM_SMT_TAC[IN_MODULAR_GROUP_MAT2; FORM_SUBST_MAT2;
    FORM_POSITIVE_DEFINITE]);;

(* ------------------------------------------------------------------------- *)
(* The root of q o g is g^-1 (root of q): with z' the root of q o g, the     *)
(* number g z' is in the upper half-plane and is a root of q, because        *)
(* (q o g)(z',1) = (r z' + s)^2 q(g z',1).                                   *)
(* ------------------------------------------------------------------------- *)

let FORM_ROOT_SUBST = prove
 (`!g a b c.
        g IN group_carrier modular_group /\
        &0 < a /\ b pow 2 - &4 * a * c < &0
        ==> fractional_linear g (form_root(form_subst g (a,b,c))) =
            form_root(a,b,c)`,
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`; `a:int`; `b:int`; `c:int`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [IN_MODULAR_GROUP_MAT2]) THEN
  REWRITE_TAC[FORM_SUBST_MAT2] THEN
  MAP_EVERY ABBREV_TAC
   [`a':int = a * p pow 2 + b * p * r + c * r pow 2`;
    `b':int = &2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s`;
    `c':int = a * q pow 2 + b * q * s + c * s pow 2`] THEN
  SUBGOAL_THEN `&0 < (a':int)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FORM_POSITIVE_DEFINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b':int) pow 2 - &4 * a' * c' = b pow 2 - &4 * a * c`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a'"; "b'"; "c'"] THEN
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a':int`; `b':int`; `c':int`] FORM_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = form_root(a',b',c')` THEN STRIP_TAC THEN
  MATCH_MP_TAC FORM_ROOT_UNIQUE THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE] THEN
  MP_TAC(SPECL [`ring_mat2 p q r s:int^2^2`; `z:complex`]
    AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2] THEN
  UNDISCH_TAC
   `Cx(real_of_int a') * z pow 2 + Cx(real_of_int b') * z +
    Cx(real_of_int c') = Cx(&0)` THEN
  MAP_EVERY EXPAND_TAC ["a'"; "b'"; "c'"] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th; CX_ADD;
    CX_MUL; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let FORM_ROOT_SUBST_IN_UPPER_HALFPLANE = prove
 (`!g a b c.
        g IN group_carrier modular_group /\
        &0 < a /\ b pow 2 - &4 * a * c < &0
        ==> form_root(form_subst g (a,b,c)) IN upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?a' b' c':int. form_subst g (a,b,c) = (a',b',c')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXISTS_PAIR_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[FORM_ROOT; FORM_SUBST_POSITIVE;
    FORM_SUBST_DISCRIMINANT]);;

let FORM_ROOT_SUBST_INV = prove
 (`!g a b c.
        g IN group_carrier modular_group /\
        &0 < a /\ b pow 2 - &4 * a * c < &0
        ==> form_root(form_subst g (a,b,c)) =
            fractional_linear (group_inv modular_group g)
                              (form_root(a,b,c))`,
  ASM_SMT_TAC[FORM_ROOT_SUBST; FRACTIONAL_LINEAR_MODULAR_INV;
    FORM_ROOT_SUBST_IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The genus characters are invariant under the modular group.               *)
(* ------------------------------------------------------------------------- *)

let FORM_GENUS_CHARACTER_FORM_SUBST = prove
 (`!d g q. ODD d /\ squarefree d /\ g IN group_carrier modular_group
          ==> form_genus_character d (form_subst g q) =
              form_genus_character d q`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_MODULAR_GROUP_MAT2; FORM_SUBST_MAT2] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FORM_GENUS_CHARACTER_SUBST THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The forms of level M: Gamma_0(M) acts on them.                            *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_FORMS_SUBST = prove
 (`!M D b0 g q.
        D < &0 /\ g IN congruence_subgroup_0 M /\
        q IN heegner_forms M D b0
        ==> form_subst g q IN heegner_forms M D b0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; FORM_SUBST_MAT2;
              IN_HEEGNER_FORMS; GSYM INT_OF_NUM_MUL] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FORM_POSITIVE_DEFINITE];
    MAP_EVERY UNDISCH_TAC
     [`(&M:int) divides a`; `(&M:int) divides r`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(&M:int) divides a`; `(&M:int) divides r`;
      `(b:int == b0) (mod (&2 * &M))`; `p * s - q * r:int = &1`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(b:int) pow 2 - &4 * a * c = D`; `p * s - q * r:int = &1`] THEN
    CONV_TAC INT_RING]);;

let HEEGNER_FORMS_STABILIZER_LEMMA_1 = prove
 (`!p:int. ~((p pow 2 + &1 == &0) (mod &4)) /\
           ~((p pow 2 + p + &1 == &0) (mod &4)) /\
           ~((p pow 2 - p + &1 == &0) (mod &4))`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p:int`; `&4:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`p:int`; `p:int`; `&4:int`] INT_CONG_RREM) THEN
  REWRITE_TAC[INT_CONG_REFL] THEN
  SUBGOAL_THEN
   `p rem &4 = &0 \/ p rem &4 = &1 \/ p rem &4 = &2 \/ p rem &4 = &3`
   (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
  THENL [ASM_INT_ARITH_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (INTEGER_RULE
   `!p j n:int.
      (p == j) (mod n)
      ==> ((p pow 2 + &1 == &0) (mod n) <=>
           (j pow 2 + &1 == &0) (mod n)) /\
          ((p pow 2 + p + &1 == &0) (mod n) <=>
           (j pow 2 + j + &1 == &0) (mod n)) /\
          ((p pow 2 - p + &1 == &0) (mod n) <=>
           (j pow 2 - j + &1 == &0) (mod n))`) th]) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Stabilizers. If q o g = q for g = ring_mat2 p q r s of determinant 1,     *)
(* then a (s - p) = b r and a q = -c r, hence a^2 ((p + s)^2 - 4) = D r^2.   *)
(* For D < 0 this gives r = 0 and g = I or -I, or (p + s)^2 < 4; and the     *)
(* trace p + s of a matrix with p s == 1 (mod 4) is not 0, 1 or -1.          *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_FORMS_STABILIZER = prove
 (`!M D b0 (g:int^2^2) q.
        4 divides M /\ D < &0 /\ g IN congruence_subgroup_0 M /\
        q IN heegner_forms M D b0 /\ form_subst g q = q
        ==> g = ring_mat2 (&1) (&0) (&0) (&1) \/
            g = ring_mat2 (-- &1) (&0) (&0) (-- &1)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; FORM_SUBST_MAT2;
              IN_HEEGNER_FORMS; PAIR_EQ; RING_MAT2_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `a * (s - p):int = b * r /\ a * q = --(c * r) /\
    a pow 2 * ((p + s) pow 2 - &4) = D * r pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `r:int = &0` THENL
   [ASM_SMT_TAC[INT_ENTIRE; INT_MUL_EQ_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:int) * r pow 2 < &0` ASSUME_TAC THENL
   [REWRITE_TAC[INT_ARITH `d * x:int < &0 <=> &0 < --d * x`] THEN
    MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_LT_POW_2] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(p + s:int) pow 2 < &2 pow 2` MP_TAC THENL
   [ASM_SMT_TAC[INT_LE_MUL; INT_LE_POW_2];
    REWRITE_TAC[GSYM INT_LT_SQUARE_ABS] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(p * s:int == &1) (mod &4)` MP_TAC THENL
   [SUBGOAL_THEN `(&4:int) divides r` MP_TAC THENL
     [ASM_SMT_TAC[INT_DIVIDES_TRANS; num_divides];
      UNDISCH_TAC `p * s - q * r:int = &1` THEN
      SPEC_TAC(`&4:int`,`n:int`) THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `s:int = --p \/ s = -- &1 - p \/ s = &1 - p`
   (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
  THENL
   [UNDISCH_TAC `abs(p + s:int) < abs(&2)` THEN INT_ARITH_TAC;
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
  REWRITE_TAC[HEEGNER_FORMS_STABILIZER_LEMMA_1; INTEGER_RULE
   `!p n:int.
        ((p * --p == &1) (mod n) <=> (p pow 2 + &1 == &0) (mod n)) /\
        ((p * (-- &1 - p) == &1) (mod n) <=>
         (p pow 2 + p + &1 == &0) (mod n)) /\
        ((p * (&1 - p) == &1) (mod n) <=>
         (p pow 2 - p + &1 == &0) (mod n))`]);;

(* ------------------------------------------------------------------------- *)
(* The form (a,-b,c). Its root is the image of the root of (a,b,c) under the *)
(* reflection z |-> -cnj z of the upper half-plane, and the passage from     *)
(* ring_mat2 p q r s to ring_mat2 p (-q) (-r) s (a bijection of              *)
(* congruence_subgroup_0 M, CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL) is         *)
(* compatible with both.                                                     *)
(* ------------------------------------------------------------------------- *)

let FORM_ROOT_FLIP = prove
 (`!a b c. form_root(a,--b,c) = --cnj(form_root(a,b,c))`,
  ASM_SMT_TAC[COMPLEX_EQ; RE_NEG; IM_NEG; RE_CNJ; IM_CNJ; FORM_ROOT_RE_IM]);;

let FORM_SUBST_FLIP = prove
 (`!p q r s a b c a' b' c':int.
        form_subst (ring_mat2 p q r s) (a,b,c) = (a',b',c')
        ==> form_subst (ring_mat2 p (--q) (--r) s) (a,--b,c) = (a',--b',c')`,
  ASM_SMT_TAC[FORM_SUBST_MAT2]);;

let HEEGNER_FORMS_FLIP = prove
 (`!M D b0 a b c.
        (a,--b,c) IN heegner_forms M D (--b0) <=>
        (a,b,c) IN heegner_forms M D b0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_HEEGNER_FORMS;
    INT_ARITH `(--b:int) pow 2 = b pow 2`;
    INTEGER_RULE `!b b0 n:int. (--b == --b0) (mod n) <=> (b == b0) (mod n)`]);;

let FORM_FLIP_FRACTIONAL_LINEAR = prove
 (`!p q r s z.
        fractional_linear (ring_mat2 p (--q) (--r) s) (--cnj z) =
        --cnj(fractional_linear (ring_mat2 p q r s) z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; CNJ_DIV; CNJ_ADD; CNJ_MUL; CNJ_CX;
    int_neg_th; CX_NEG; COMPLEX_NEG_MUL2] THEN
  REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_LNEG] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The orbits of a subgroup of the modular group on the forms.               *)
(* ------------------------------------------------------------------------- *)

let FORM_SUBST_ORBIT_REFL = prove
 (`!h q. h subgroup_of modular_group
         ==> q IN {form_subst x q | x | x IN h}`,
  ASM_SMT_TAC[IN_SUBGROUP_ID; MODULAR_GROUP; FORM_SUBST_ID]);;

let FORM_SUBST_ORBIT_SUBST = prove
 (`!h g q. h subgroup_of modular_group /\ g IN h
           ==> {form_subst x (form_subst g q) | x | x IN h} =
               {form_subst x q | x | x IN h}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM FORM_SUBST_MUL; GSYM MODULAR_GROUP_MUL] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN CONJ_TAC THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THENL
   [EXISTS_TAC `group_mul modular_group g x` THEN
    ASM_MESON_TAC[IN_SUBGROUP_MUL];
    EXISTS_TAC `group_mul modular_group (group_inv modular_group g) x` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]; ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G g x:A. g IN group_carrier G /\ x IN group_carrier G
                ==> group_mul G g (group_mul G (group_inv G g) x) = x`) THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]]);;

let FORM_SUBST_ORBIT_EQ = prove
 (`!h q q'.
        h subgroup_of modular_group
        ==> ({form_subst x q | x | x IN h} =
             {form_subst x q' | x | x IN h} <=>
             ?g. g IN h /\ q' = form_subst g q)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`h:int^2^2->bool`; `q':int#int#int`]
      FORM_SUBST_ORBIT_REFL) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[FORM_SUBST_ORBIT_SUBST]]);;

let FORM_SUBST_ORBIT_DISJOINT = prove
 (`!h q q'.
        h subgroup_of modular_group
        ==> {form_subst x q | x | x IN h} =
            {form_subst x q' | x | x IN h} \/
            DISJOINT {form_subst x q | x | x IN h}
                     {form_subst x q' | x | x IN h}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `DISJOINT {form_subst x q | x | x IN h}
             {form_subst x q' | x | x IN h}` THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int#int#int` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `y:int^2^2` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`h:int^2^2->bool`; `x:int^2^2`; `q:int#int#int`]
    FORM_SUBST_ORBIT_SUBST) THEN
  MP_TAC(SPECL [`h:int^2^2->bool`; `y:int^2^2`; `q':int#int#int`]
    FORM_SUBST_ORBIT_SUBST) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classes of the forms of level M under Gamma_0(M) are a partition.     *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_CLASSES_PARTITION = prove
 (`!M D b0.
        D < &0
        ==> UNIONS(heegner_classes M D b0) = heegner_forms M D b0 /\
            (!c. c IN heegner_classes M D b0 ==> ~(c = {})) /\
            (!c c'. c IN heegner_classes M D b0 /\
                    c' IN heegner_classes M D b0 /\ ~(c = c')
                    ==> DISJOINT c c')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASSUME_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[UNIONS_SUBSET; IN_HEEGNER_CLASSES; LEFT_IMP_EXISTS_THM;
        SUBSET; FORALL_IN_GSPEC; HEEGNER_FORMS_SUBST];
      ASM_SMT_TAC[IN_UNIONS; IN_HEEGNER_CLASSES;
        FORM_SUBST_ORBIT_REFL]];
    REWRITE_TAC[IN_HEEGNER_CLASSES; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `q:int#int#int` THEN ASM_SIMP_TAC[FORM_SUBST_ORBIT_REFL];
    REWRITE_TAC[IN_HEEGNER_CLASSES] THEN
    ASM_SMT_TAC[FORM_SUBST_ORBIT_DISJOINT]]);;
