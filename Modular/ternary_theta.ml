(* ========================================================================= *)
(* The Gaussian of a binary quadratic form at a point of the upper           *)
(* half-plane and the function of Kudla and Millson, with the theta kernels  *)
(* that they define on the lattice of the integral binary quadratic forms.   *)
(*                                                                           *)
(* A form a X^2 + b X Y + c Y^2 with integer coefficients is the triple      *)
(* q = (a,b,c):int#int#int, as in Modular/heegner_forms.ml; z = x + i y and  *)
(* w are points of the upper half-plane, and e(u) = exp(2 pi i u).           *)
(*                                                                           *)
(*   form_disc (a,b,c)      D = b^2 - 4 a c, the discriminant                *)
(*   form_qz (a,b,c) z      Q = |a z^2 + b z + c|^2 / y^2                    *)
(*   km_schwartz t q z      ((t / pi) (Q - D) - 1 / (2 pi)) exp(-t Q): the   *)
(*                          function of Kudla and Millson of the form q at   *)
(*                          the point z, with the Gaussian parameter t       *)
(*   km_term m q w z        e(-D w / m) km_schwartz (4 pi Im w / m) q z: the *)
(*                          term of q in the theta kernel of scale m         *)
(*   sg_term m q w z        e(-D w / m) exp(-(4 pi Im w / m) Q): the same    *)
(*                          without the polynomial factor, the term of q in  *)
(*                          Siegel's theta function of the indefinite        *)
(*                          ternary form b^2 - 4 a c                         *)
(*   theta_km_gen m W w z   the sum over all forms q of                      *)
(*                          W q * km_term m q w z, for a weight              *)
(*                          W:int#int#int->complex                           *)
(*   km_coeff W D t z       the sum over the forms q of discriminant D of    *)
(*                          W q * km_schwartz t q z                          *)
(*   sg_coeff W D t z       the same with exp(-t Q) in the place of          *)
(*                          km_schwartz t q z                                *)
(*                                                                           *)
(* The sums are sums of families (Multivariate/family_sums.ml) over all      *)
(* triples of integers and over the triples of one discriminant.             *)
(* The terms of theta_km_gen m W w z with the forms of discriminant D are    *)
(* e(-D w / m) times the terms of km_coeff W D (4 pi Im w / m) z.            *)
(*                                                                           *)
(* One form at a point (&0 < Im z). In the coordinates                       *)
(*     A = a y,   B = 2 a x + b,   C = (a x^2 + b x + c) / y,                *)
(* in which a z^2 + b z + c = y (C - A) + i y B and D = B^2 - 4 A C:         *)
(*   FORM_QZ:           Q = (A - C)^2 + B^2                                  *)
(*   FORM_QZ_SUB_DISC:  Q - D = (A + C)^2                                    *)
(*   FORM_QZ_MAJORANT:  2 Q - D = 2 A^2 + B^2 + 2 C^2                        *)
(* So 2 Q - D is a positive definite quadratic form in (a,b,c): the map      *)
(* (a,b,c) |-> (A,B,C) is linear and invertible. The terms km_term are       *)
(* Gaussians in it, times a polynomial factor (for all m, q, w, z):          *)
(*   KM_TERM_NORM:      |km_term m q w z| =                                  *)
(*                      |(4 Im w / m) (Q - D) - 1 / (2 pi)| *                *)
(*                      exp(-(2 pi Im w / m) (2 Q - D))                      *)
(*                                                                           *)
(* The modular group. Let g be a matrix of the modular group and z a point   *)
(* of the upper half-plane; q o g = form_subst g q is the form               *)
(* (X,Y) |-> q(g (X,Y)), and g z = fractional_linear g z.                    *)
(*   FORM_DISC_SUBST:   D(q o g) = D(q)                                      *)
(*   FORM_QZ_SUBST:     Q(q o g, z) = Q(q, g z)                              *)
(*   KM_SCHWARTZ_SUBST, KM_TERM_SUBST: the same law for km_schwartz and      *)
(*     km_term, for instance                                                 *)
(*         km_term m (q o g) w z = km_term m q w (g z)                       *)
(*   THETA_KM_GEN_SUBST, KM_COEFF_SUBST, SG_COEFF_SUBST: with the weight     *)
(*     W o g = (\q. W(q o g)),                                               *)
(*         theta_km_gen m (W o g) w (g z) = theta_km_gen m W w z,            *)
(*     and the same for km_coeff W D t and sg_coeff W D t                    *)
(*   THETA_KM_GEN_SUBST_INV, KM_COEFF_SUBST_INV, SG_COEFF_SUBST_INV: with    *)
(*     the inverse matrix,                                                   *)
(*         theta_km_gen m W w (g z) = theta_km_gen m (W o g^-1) w z,         *)
(*     and the same for km_coeff W D t and sg_coeff W D t                    *)
(* The laws of the sums need no convergence: the family on one side is the   *)
(* family on the other side re-indexed by the bijection q |-> q o g of the   *)
(* forms, which preserves the discriminant (KMK_FAMILY_SUM_FORM_SUBST). So   *)
(* a weight that is invariant under the substitutions of a subgroup of the   *)
(* modular group gives a kernel that is invariant under that subgroup in z.  *)
(*                                                                           *)
(* FORM_QZ_SUBST rests on KMK_FORM_SUBST_VALUE: for an integer matrix g and  *)
(* a point z with j = automorphy_factor g z not zero, the value of q o g at  *)
(* z is j^2 times the value of q at g z,                                     *)
(*     a' z^2 + b' z + c' = j^2 (a (g z)^2 + b (g z) + c),                   *)
(* and on Im(g z) = Im z / |j|^2 for g in the modular group.                 *)
(*                                                                           *)
(* Sources: S. Kudla and J. Millson, The theta correspondence and harmonic   *)
(* forms I (Mathematische Annalen 274, 1986), for the function; J. H.        *)
(* Bruinier and J. Funke, Traces of CM values of modular functions (Journal  *)
(* fuer die reine und angewandte Mathematik 594, 2006), sections 2 and 3,    *)
(* for the kernel: in the notation there, for the matrix                     *)
(* X = (-b/2, -c; a, b/2) of trace 0 and the quadratic form                  *)
(* q(X) = (4 / m) det X one has q(X) = -D / m,                               *)
(* (X,X(z))^2 = (4 / m) (Q - D), R(X,z) = (2 / m) Q, the majorant (X,X)_z    *)
(* is (2 / m) (2 Q - D), km_term m q w z is the coefficient of               *)
(* dx dy / y^2 in phi(X,w,z), and sg_term m q w z is the exponential of      *)
(* pi i (X,X)_(w,z). C. L. Siegel, Indefinite quadratische Formen und        *)
(* Funktionentheorie I (Mathematische Annalen 124, 1951), for the theta      *)
(* functions of indefinite forms and their majorants.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

needs "Modular/heegner_forms.ml";;
needs "Multivariate/family_sums.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The definitions: the discriminant and the function Q of a form at a       *)
(* point, the function of Kudla and Millson, the terms of the kernels, and   *)
(* the sums over all forms and over the forms of one discriminant.           *)
(* ------------------------------------------------------------------------- *)

let form_disc = new_definition
 `form_disc (a:int,b:int,c:int) = b pow 2 - &4 * a * c`;;

let form_qz = new_definition
 `form_qz (a:int,b:int,c:int) (z:complex) =
        norm(Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
             Cx(real_of_int c)) pow 2 / Im z pow 2`;;

let km_schwartz = new_definition
 `km_schwartz (t:real) (q:int#int#int) (z:complex) =
        (t / pi * (form_qz q z - real_of_int(form_disc q)) - inv(&2 * pi)) *
        exp(--(t * form_qz q z))`;;

let km_term = new_definition
 `km_term (m:real) (q:int#int#int) (w:complex) (z:complex) =
        cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(form_disc q) / m) * w)) *
        Cx(km_schwartz (&4 * pi * Im w / m) q z)`;;

let sg_term = new_definition
 `sg_term (m:real) (q:int#int#int) (w:complex) (z:complex) =
        cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(form_disc q) / m) * w)) *
        Cx(exp(--(&4 * pi * Im w / m * form_qz q z)))`;;

let theta_km_gen = new_definition
 `theta_km_gen (m:real) (W:int#int#int->complex) (w:complex) (z:complex) =
        family_sum (:int#int#int) (\q. W q * km_term m q w z)`;;

let km_coeff = new_definition
 `km_coeff (W:int#int#int->complex) (D:int) (t:real) (z:complex) =
        family_sum {q:int#int#int | form_disc q = D}
                   (\q. W q * Cx(km_schwartz t q z))`;;

let sg_coeff = new_definition
 `sg_coeff (W:int#int#int->complex) (D:int) (t:real) (z:complex) =
        family_sum {q:int#int#int | form_disc q = D}
                   (\q. W q * Cx(exp(--(t * form_qz q z))))`;;

(* ------------------------------------------------------------------------- *)
(* One form at a point of the upper half-plane, in the coordinates           *)
(* A = a y, B = 2 a x + b, C = (a x^2 + b x + c) / y:                        *)
(* Q = (A - C)^2 + B^2, Q - D = (A + C)^2, 2 Q - D = 2 A^2 + B^2 + 2 C^2.    *)
(* ------------------------------------------------------------------------- *)

let KMK_FORM_DISC = prove
 (`!a b c. real_of_int(form_disc(a,b,c)) =
           real_of_int b pow 2 - &4 * real_of_int a * real_of_int c`,
  REWRITE_TAC[form_disc; int_sub_th; int_mul_th; int_pow_th;
              int_of_num_th]);;

let FORM_QZ = prove
 (`!a b c z.
        &0 < Im z
        ==> form_qz (a,b,c) z =
            (real_of_int a * Im z -
             (real_of_int a * Re z pow 2 + real_of_int b * Re z +
              real_of_int c) / Im z) pow 2 +
            (&2 * real_of_int a * Re z + real_of_int b) pow 2`,
  REWRITE_TAC[form_qz; COMPLEX_SQNORM; COMPLEX_POW_2; RE_ADD; IM_ADD;
    RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX; complex_mul; RE; IM] THEN
  CONV_TAC REAL_FIELD);;

let FORM_QZ_SUB_DISC = prove
 (`!a b c z.
        &0 < Im z
        ==> form_qz (a,b,c) z - real_of_int(form_disc(a,b,c)) =
            (real_of_int a * Im z +
             (real_of_int a * Re z pow 2 + real_of_int b * Re z +
              real_of_int c) / Im z) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FORM_QZ; KMK_FORM_DISC] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let FORM_QZ_MAJORANT = prove
 (`!a b c z.
        &0 < Im z
        ==> &2 * form_qz (a,b,c) z - real_of_int(form_disc(a,b,c)) =
            &2 * (real_of_int a * Im z) pow 2 +
            (&2 * real_of_int a * Re z + real_of_int b) pow 2 +
            &2 * ((real_of_int a * Re z pow 2 + real_of_int b * Re z +
                   real_of_int c) / Im z) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FORM_QZ; KMK_FORM_DISC] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The absolute values of the terms: |e(-D w / m)| = exp(2 pi D Im w / m),   *)
(* and with t = 4 pi Im w / m this times exp(-t Q) is                        *)
(* exp(-(2 pi Im w / m) (2 Q - D)). There is no hypothesis on m or w.        *)
(* ------------------------------------------------------------------------- *)

let KM_TERM_NORM = prove
 (`!m q w z.
        norm(km_term m q w z) =
        abs(&4 * Im w / m * (form_qz q z - real_of_int(form_disc q)) -
            inv(&2 * pi)) *
        exp(--(&2 * pi * Im w / m *
               (&2 * form_qz q z - real_of_int(form_disc q))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[km_term; km_schwartz; COMPLEX_NORM_MUL; NORM_CEXP;
              COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_EXP] THEN
  SUBGOAL_THEN
   `!x. (&4 * pi * Im w / m) / pi * x = &4 * Im w / m * x`
   (fun th -> REWRITE_TAC[th])
  THENL [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_RING
   `e1 * e2 = e3 ==> e1 * a * e2 = a * e3:real`) THEN
  ASM_SMT_TAC[REAL_EXP_ADD; RE_NEG; RE_MUL_CX; RE_MUL_II; IM_MUL_CX]);;

(* ------------------------------------------------------------------------- *)
(* Substitutions and one form at a point. The value of q o g at z is         *)
(* j(g,z)^2 times the value of q at g z, for every integer matrix g; for g   *)
(* in the modular group Im(g z) = Im z / |j(g,z)|^2, so Q(q o g, z) =        *)
(* Q(q, g z), and the discriminant of q o g is that of q.                    *)
(* ------------------------------------------------------------------------- *)

let KMK_FORM_SUBST_VALUE = prove
 (`!g a b c a' b' c' z.
        form_subst g (a,b,c) = (a',b',c') /\
        ~(automorphy_factor g z = Cx(&0))
        ==> Cx(real_of_int a') * z pow 2 + Cx(real_of_int b') * z +
            Cx(real_of_int c') =
            automorphy_factor g z pow 2 *
            (Cx(real_of_int a) * fractional_linear g z pow 2 +
             Cx(real_of_int b) * fractional_linear g z + Cx(real_of_int c))`,
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[FORM_SUBST_MAT2; PAIR_EQ; AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) MP_TAC) THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th; CX_ADD;
    CX_MUL; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let FORM_DISC_SUBST = prove
 (`!g q. g IN group_carrier modular_group
         ==> form_disc(form_subst g q) = form_disc q`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a' b' c':int. form_subst g (a,b,c) = (a',b',c')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXISTS_PAIR_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[form_disc; FORM_SUBST_DISCRIMINANT]);;

let FORM_QZ_SUBST = prove
 (`!g q z. g IN group_carrier modular_group /\ z IN upper_halfplane
           ==> form_qz (form_subst g q) z =
               form_qz q (fractional_linear g z)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `z:complex`] THEN
  SUBGOAL_THEN `?a' b' c':int. form_subst g (a,b,c) = (a',b',c')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXISTS_PAIR_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[form_qz] THEN
  ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR; KMK_FORM_SUBST_VALUE;
               IM_FRACTIONAL_LINEAR_MODULAR] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN CONV_TAC REAL_FIELD);;

let KM_SCHWARTZ_SUBST = prove
 (`!t g q z. g IN group_carrier modular_group /\ z IN upper_halfplane
             ==> km_schwartz t (form_subst g q) z =
                 km_schwartz t q (fractional_linear g z)`,
  SIMP_TAC[km_schwartz; FORM_QZ_SUBST; FORM_DISC_SUBST]);;

let KM_TERM_SUBST = prove
 (`!m g q w z. g IN group_carrier modular_group /\ z IN upper_halfplane
               ==> km_term m (form_subst g q) w z =
                   km_term m q w (fractional_linear g z)`,
  SIMP_TAC[km_term; KM_SCHWARTZ_SUBST; FORM_DISC_SUBST]);;

(* ------------------------------------------------------------------------- *)
(* Substitutions and the sums. A matrix g of the modular group permutes the  *)
(* forms, with the inverse permutation given by the inverse matrix; so the   *)
(* sum of a family over a set of forms that g and its inverse map into       *)
(* itself does not change when the family is composed with q |-> q o g.      *)
(* This holds for the sum of every family, summable or not. It applies to    *)
(* the set of all forms and to the forms of one discriminant.                *)
(* ------------------------------------------------------------------------- *)

let KMK_FAMILY_SUM_FORM_SUBST = prove
 (`!g s (f:int#int#int->real^N).
        g IN group_carrier modular_group /\
        (!q. q IN s
             ==> form_subst g q IN s /\
                 form_subst (group_inv modular_group g) q IN s)
        ==> family_sum s (\q. f(form_subst g q)) = family_sum s f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] FAMILY_SUM_BIJECTION) THEN
  ASM_MESON_TAC[EXISTS_UNIQUE; FORM_SUBST_INV]);;

let THETA_KM_GEN_SUBST = prove
 (`!m W g w z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> theta_km_gen m (\q. W(form_subst g q)) w (fractional_linear g z) =
            theta_km_gen m W w z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[theta_km_gen; GSYM KM_TERM_SUBST] THEN
  ASM_SMT_TAC[KMK_FAMILY_SUM_FORM_SUBST]);;

let KM_COEFF_SUBST = prove
 (`!W D t g z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> km_coeff (\q. W(form_subst g q)) D t (fractional_linear g z) =
            km_coeff W D t z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[km_coeff; GSYM KM_SCHWARTZ_SUBST] THEN
  MP_TAC(ISPECL
   [`g:int^2^2`; `{q:int#int#int | form_disc q = D}`;
    `\q:int#int#int. W q * Cx(km_schwartz t q z)`]
   KMK_FAMILY_SUM_FORM_SUBST) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; FORM_DISC_SUBST; GROUP_INV]);;

let SG_COEFF_SUBST = prove
 (`!W D t g z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> sg_coeff (\q. W(form_subst g q)) D t (fractional_linear g z) =
            sg_coeff W D t z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[sg_coeff; GSYM FORM_QZ_SUBST] THEN
  MP_TAC(ISPECL
   [`g:int^2^2`; `{q:int#int#int | form_disc q = D}`;
    `\q:int#int#int. W q * Cx(exp(--(t * form_qz q z)))`]
   KMK_FAMILY_SUM_FORM_SUBST) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; FORM_DISC_SUBST; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The same laws with the inverse matrix on the weight: apply the laws above *)
(* to the weight q |-> W(q o g^-1), since (q o g) o g^-1 = q.                *)
(* ------------------------------------------------------------------------- *)

let THETA_KM_GEN_SUBST_INV = prove
 (`!m W g w z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> theta_km_gen m W w (fractional_linear g z) =
            theta_km_gen m
              (\q. W(form_subst (group_inv modular_group g) q)) w z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:real`;
    `\q:int#int#int.
        (W:int#int#int->complex)(form_subst (group_inv modular_group g) q)`;
    `g:int^2^2`; `w:complex`; `z:complex`] THETA_KM_GEN_SUBST) THEN
  ASM_SIMP_TAC[FORM_SUBST_INV; ETA_AX]);;

let KM_COEFF_SUBST_INV = prove
 (`!W D t g z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> km_coeff W D t (fractional_linear g z) =
            km_coeff (\q. W(form_subst (group_inv modular_group g) q)) D t z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\q:int#int#int.
        (W:int#int#int->complex)(form_subst (group_inv modular_group g) q)`;
    `D:int`; `t:real`; `g:int^2^2`; `z:complex`] KM_COEFF_SUBST) THEN
  ASM_SIMP_TAC[FORM_SUBST_INV; ETA_AX]);;

let SG_COEFF_SUBST_INV = prove
 (`!W D t g z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> sg_coeff W D t (fractional_linear g z) =
            sg_coeff (\q. W(form_subst (group_inv modular_group g) q)) D t z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\q:int#int#int.
        (W:int#int#int->complex)(form_subst (group_inv modular_group g) q)`;
    `D:int`; `t:real`; `g:int^2^2`; `z:complex`] SG_COEFF_SUBST) THEN
  ASM_SIMP_TAC[FORM_SUBST_INV; ETA_AX]);;
