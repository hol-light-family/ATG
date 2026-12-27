(* ========================================================================= *)
(* The coefficients of positive index of the theta lift of the completed     *)
(* zeta function on X_0(32) are its twisted traces over the Heegner forms    *)
(* of level 32.                                                              *)
(*                                                                           *)
(* Notation. H is the upper half-plane, G = Gamma_0(32) is                   *)
(* congruence_subgroup_0 32, and Zs = tyz_zeta_hat is the harmonic function  *)
(* on H, invariant under G, of Congruent/heegnertraces.ml. The integral over *)
(* the quotient of H by G for dx dy / y^2 is modular_quotient_integral G     *)
(* (Modular/quotient_integral.ml). A form is a triple q = (a,b,c) of         *)
(* integers, q o g = form_subst g q, the root in H of a positive definite    *)
(* form is form_root q, and heegner_forms M D b0 are the forms with a > 0,   *)
(* M | a, b = b0 (mod 2 M) and discriminant D (Modular/heegner_forms.ml).    *)
(* km(q,z) = km_schwartz t q z is the function of Kudla and Millson of the   *)
(* form q at the point z with the Gaussian parameter t                       *)
(* (Modular/ternary_theta.ml). For a squarefree d0, chi is the genus         *)
(* character form_genus_character d0, and W = km_weight d0 r h is the weight *)
(* of the kernel of level 32 (Congruent/kmkernel.ml): W(a,b,c) = chi(a,b,c)  *)
(* if 32 | a and b = r h (mod 64), and W(a,b,c) = 0 otherwise.               *)
(*                                                                           *)
(* Main results (always D < 0 and t > 0):                                    *)
(*   KM_ORBIT_SUM: for q0 in heegner_forms M D b0 with 4 | M and z in H the  *)
(*     family km(q0, g z), g in Gamma_0(M), is summable, and its sum is      *)
(*     twice the sum of km(q,z) over the orbit {q0 o g} of q0.               *)
(*   KM_ORBIT_INTEGRAL: for q0 in heegner_forms 32 D b0 the integral over    *)
(*     the quotient of H by G of Zs(z) times the sum of km(q,z) over the     *)
(*     orbit of q0 is Zs(form_root q0). KM_ORBIT_INTEGRABLE: the translates  *)
(*     of the integrand by the matrices of the modular group are absolutely  *)
(*     integrable over its fundamental domain for dx dy / y^2.               *)
(*   HEEGNER_CLASS_SUM_UNFOLD: for odd squarefree d0 the integral over the   *)
(*     quotient of Zs(z) times the sum of chi(q) km(q,z) over                *)
(*     heegner_forms 32 D b0 is heegner_class_sum 32 d0 D b0 Zs, the sum of  *)
(*     chi(q) Zs(form_root q) over the classes of these forms under G.       *)
(*     HEEGNER_FORMS_INTEGRABLE: the integrability of the translates.        *)
(*   KM_COEFF_HEEGNER_FORMS: for squarefree d0 = 3 (mod 4) and z in H the    *)
(*     sum km_coeff W D t z of W(q) km(q,z) over all forms of discriminant   *)
(*     D is the sum of chi(q) km(q,z) over heegner_forms 32 D (r h) minus    *)
(*     the same sum over heegner_forms 32 D (-(r h)).                        *)
(*   HEEGNER_LIFT_COEFF_TRACE_GEN: for squarefree d0 = 3 (mod 4), all        *)
(*     integers r and h, n >= 1 and v > 0,                                   *)
(*         heegner_lift_coeff d0 r h n v = heegner_twisted_trace d0 r n h:   *)
(*     the integral over the quotient of Zs times the part of discriminant   *)
(*     -d0 n of the theta kernel, with the Gaussian parameter                *)
(*     pi v / (32 d0) (Congruent/heegnerlift.ml), is the twisted trace of    *)
(*     index n of Zs (Congruent/heegnertraces.ml).                           *)
(*     HEEGNER_LIFT_COEFF_TRACE: the same statement for d0 = 7 (mod 8) and   *)
(*     r^2 = -d0 (mod 128).                                                  *)
(*                                                                           *)
(* A general fact proved on the way:                                         *)
(*   LTR_FAMILY_SUMS_FIBRES: let f be a summable family on a set k and p a   *)
(*     map of a set s into k all of whose fibres {x in s | p x = i}, i in    *)
(*     k, have n elements. Then the family f o p is summable on s, with the  *)
(*     sum n times the sum of f over k.                                      *)
(*                                                                           *)
(* Proofs. One orbit: km(q0, g z) = km(q0 o g, z) (KM_SCHWARTZ_SUBST), the   *)
(* forms q0 o g have the discriminant D, the family km(q,z) over the forms   *)
(* of one discriminant is summable (KM_SCHWARTZ_SUMMABLE), and the map       *)
(* g |-> q0 o g of Gamma_0(M) onto the orbit is two to one, with the fibres  *)
(* {g,-g} (LTR_ORBIT_FIBRE, from HEEGNER_FORMS_STABILIZER). The function     *)
(* f(w) = Zs(w) km(q0,w) is absolutely integrable over H for dx dy / y^2     *)
(* with the integral Zs(form_root q0): this is the mean value property       *)
(* KM_MEAN_VALUE of Modular/km_mean_value.ml for the function                *)
(* Zs = H1 + cnj H2, H1 and H2 holomorphic, of at most exponential growth    *)
(* in the height (TYZ_ZETA_HAT_SPLIT, TYZ_ZETA_HAT_HALFPLANE_GROWTH). Since  *)
(* Zs is invariant under G, the sum of f(g z) over g in G is 2 Zs(z) times   *)
(* the sum of km(q,z) over the orbit of q0, and the unfolding theorems       *)
(* UNFOLD_MODULAR, UNFOLD_MODULAR_INTEGRABLE of Modular/modular_unfolding.ml *)
(* give the integral 2 Zs(form_root q0) of this sum over the quotient and    *)
(* the integrability of its translates.                                      *)
(* All classes: heegner_forms 32 D b0 is the disjoint union of finitely many *)
(* classes (HEEGNER_CLASSES_PARTITION, HEEGNER_CLASSES_FINITE); a class c is *)
(* the orbit of the form CHOICE c (HEEGNER_CLASS_ORBIT), and chi is constant *)
(* on it (FORM_GENUS_CHARACTER_FORM_SUBST). So the sum over the forms is the *)
(* finite sum over the classes of chi(CHOICE c) times the sum over the orbit *)
(* of CHOICE c (LTR_FORMS_SUM_CLASSES), and the integral is linear.          *)
(* The weight: a form of negative discriminant has a <> 0. If W(q) <> 0,     *)
(* then either a > 0, q lies in heegner_forms 32 D (r h) and W(q) = chi(q),  *)
(* or a < 0 and q = -q' with q' in heegner_forms 32 D (-(r h)); in the       *)
(* second case W(-q') = -chi(q') (KM_WEIGHT_NEG: chi(-q') is the Jacobi      *)
(* symbol (-1 / d0) = -1 times chi(q')) and km(-q',z) = km(q',z)             *)
(* (KM_SCHWARTZ_NEG).                                                        *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, "Traces of CM values of modular     *)
(* functions" (Theorem 4.5: the coefficients of positive index of the lift   *)
(* of a weakly holomorphic function against the kernel of Kudla and Millson  *)
(* are its traces; the decomposition (4.15) of the part of one index of the  *)
(* kernel into orbits, and Proposition 4.10 with its proof in section 5 for  *)
(* one orbit: there the integral over the upper half-plane is found from a   *)
(* Green function, here from the mean value property, which holds for the    *)
(* harmonic function Zs as well); C. Alfes and S. Ehlen, "Twisted traces of  *)
(* CM values of weak Maass forms" (the lift twisted by a genus character,    *)
(* for harmonic functions); S. Kudla and J. Millson, "The theta              *)
(* correspondence and harmonic forms I" (the function km); B. Gross,         *)
(* W. Kohnen and D. Zagier, "Heegner points and derivatives of L-series.     *)
(* II" (the forms of level N with b in a residue class modulo 2 N).          *)
(* ========================================================================= *)

needs "Modular/modular_unfolding.ml";;
needs "Modular/km_mean_value.ml";;
needs "Modular/heegner_classes.ml";;
needs "Congruent/kmkernel.ml";;
needs "Congruent/heegnerlift.ml";;
needs "Congruent/zetahatcusps.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The function of Kudla and Millson is even in the form; a class of forms   *)
(* is the orbit of each of its elements.                                     *)
(* ------------------------------------------------------------------------- *)

let KM_SCHWARTZ_NEG = prove
 (`!t a b c z. km_schwartz t (--a,--b,--c) z = km_schwartz t (a,b,c) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[km_schwartz; form_qz; form_disc; int_neg_th;
    CX_NEG; COMPLEX_RING `--a * x + --b * y + --c = --(a * x + b * y +
    c:complex)`; NORM_NEG; INT_ARITH `(--b:int) pow 2 - &4 * --a * --c = b pow
    2 - &4 * a * c`]);;

let HEEGNER_CLASS_ORBIT = prove
 (`!M D b0 c q0.
      c IN heegner_classes M D b0 /\ q0 IN c
      ==> c = {form_subst g q0 | g | g IN congruence_subgroup_0 M}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_HEEGNER_CLASSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `q:int#int#int` STRIP_ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SMT_TAC[FORM_SUBST_ORBIT_SUBST; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

let LTR_HEEGNER_FORMS_DISC = prove
 (`!M D b0 q. q IN heegner_forms M D b0 ==> form_disc q = D`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_HEEGNER_FORMS; form_disc]);;

(* ------------------------------------------------------------------------- *)
(* A summable family composed with a map all of whose fibres have n          *)
(* elements: the sum is multiplied by n.                                     *)
(* ------------------------------------------------------------------------- *)

let LTR_FAMILY_SUM_FIBRE = prove
 (`!(p:A->B) s (g:B->real^N) i n.
      {x | x IN s /\ p x = i} HAS_SIZE n
      ==> family_sum {x | x IN s /\ p x = i} (\x. g(p x)) = &n % g i`,
  ASM_SMT_TAC[HAS_SIZE; FAMILY_SUM_FINITE; VSUM_EQ; VSUM_CONST]);;

let LTR_FAMILY_SUMS_FIBRES = prove
 (`!(p:A->B) s k (f:B->real^N) n.
      family_summable k f /\
      (!x. x IN s ==> p x IN k) /\
      (!i. i IN k ==> {x | x IN s /\ p x = i} HAS_SIZE n)
      ==> ((\x. f(p x)) family_sums (&n % family_sum k f)) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (\x:A. (f:B->real^N)(p x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`p:A->B`; `s:A->bool`; `k:B->bool`; `\x:A. (f:B->real^N)(p x)`]
     FAMILY_SUMMABLE_PARTITION_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FAMILY_SUMMABLE_FINITE; HAS_SIZE];
      MATCH_MP_TAC FAMILY_SUMMABLE_EQ THEN
      EXISTS_TAC `\i:B. &n % lift(norm((f:B->real^N) i))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`p:A->B`; `s:A->bool`; `\i:B. lift(norm((f:B->real^N) i))`;
          `i:B`; `n:num`] LTR_FAMILY_SUM_FIBRE) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[FAMILY_SUMMABLE_CMUL; FAMILY_SUMMABLE_NORM]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_sum s (\x:A. (f:B->real^N)(p x)) = &n % family_sum k f`
   (SUBST1_TAC o SYM)
  THENL [ALL_TAC; ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]] THEN
  MATCH_MP_TAC(ISPECL [`k:B->bool`; `\i:B. &n % (f:B->real^N) i`]
    FAMILY_SUMS_UNIQUE) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC
     `\i:B. family_sum {x:A | x IN s /\ p x = i}
                       (\x. (f:B->real^N)(p x))` THEN
    ASM_SMT_TAC[LTR_FAMILY_SUM_FIBRE; FAMILY_SUMS_PARTITION];
    ASM_SIMP_TAC[FAMILY_SUMS_CMUL; FAMILY_SUMS_FAMILY_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* The orbit of a form of level M, 4 | M, under Gamma_0(M): the map          *)
(* g |-> q0 o g is two to one. If q0 o g' = q0 o g, then g' g^-1 fixes q0,   *)
(* so it is I or -I; and q0 o (-g) = q0 o g, -g <> g.                        *)
(* ------------------------------------------------------------------------- *)

let LTR_ORBIT_FIBRE = prove
 (`!M D b0 q0 g.
      4 divides M /\ D < &0 /\ q0 IN heegner_forms M D b0 /\
      g IN congruence_subgroup_0 M
      ==> {g' | g' IN congruence_subgroup_0 M /\
                form_subst g' q0 = form_subst g q0} HAS_SIZE 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
  ABBREV_TAC
   `g2 = group_mul modular_group
           (ring_mat2 (-- &1) (&0) (&0) (-- &1)) g` THEN
  SUBGOAL_THEN
   `g2 IN congruence_subgroup_0 M /\ ~(g:int^2^2 = g2) /\
    form_subst g2 q0 = form_subst g q0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g2" THEN UNDISCH_TAC `g IN congruence_subgroup_0 M` THEN
    SPEC_TAC(`q0:int#int#int`,`q0:int#int#int`) THEN
    SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
    REWRITE_TAC[FORALL_PAIR_THM; MODULAR_GROUP_NEG_1_MUL;
                IN_CONGRUENCE_SUBGROUP_0_MAT2; FORM_SUBST_MAT2;
                RING_MAT2_EQ; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`p:int`; `q:int`; `r:int`; `s:int`; `a:int`; `b:int`; `c:int`] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `p * s - q * r:int = &1` THEN INT_ARITH_TAC;
      UNDISCH_TAC `(&M:int) divides r` THEN CONV_TAC INTEGER_RULE;
      STRIP_TAC THEN
      SUBGOAL_THEN `p:int = &0 /\ q:int = &0` STRIP_ASSUME_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[];
      INT_ARITH_TAC; INT_ARITH_TAC; INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{g' | g' IN congruence_subgroup_0 M /\
          form_subst g' q0 = form_subst g q0} = {g,g2}`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[HAS_SIZE; FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES]] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `g':int^2^2` THEN
  EQ_TAC THENL [STRIP_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `g IN group_carrier modular_group /\ g' IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`; `D:int`; `b0:int`;
    `group_mul modular_group g' (group_inv modular_group g)`;
    `q0:int#int#int`] HEEGNER_FORMS_STABILIZER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; MODULAR_GROUP_MUL;
      FORM_SUBST_MUL; FORM_SUBST_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group
      (group_mul modular_group g' (group_inv modular_group g)) g = g'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                ==> group_mul G (group_mul G x (group_inv G y)) y = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[MODULAR_GROUP; GROUP_MUL_LID]);;

let KM_ORBIT_SUM = prove
 (`!M D b0 t q0 z.
      4 divides M /\ D < &0 /\ &0 < t /\ q0 IN heegner_forms M D b0 /\
      z IN upper_halfplane
      ==> ((\g. Cx(km_schwartz t q0 (fractional_linear g z)))
           family_sums
           (Cx(&2) *
            family_sum {form_subst g q0 | g | g IN congruence_subgroup_0 M}
                       (\q. Cx(km_schwartz t q z))))
          (congruence_subgroup_0 M)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC `\g:int^2^2. Cx(km_schwartz t (form_subst g q0) z)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0; KM_SCHWARTZ_SUBST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\g:int^2^2. form_subst g q0`; `congruence_subgroup_0 M`;
    `{form_subst g q0 | g | g IN congruence_subgroup_0 M}`;
    `\q:int#int#int. Cx(km_schwartz t q z)`; `2`]
   LTR_FAMILY_SUMS_FIBRES) THEN
  REWRITE_TAC[COMPLEX_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `{q:int#int#int | form_disc q = D}` THEN
    ASM_SMT_TAC[KM_SCHWARTZ_SUMMABLE; IN_CONGRUENCE_SUBGROUP_0;
      FORM_DISC_SUBST; LTR_HEEGNER_FORMS_DISC];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ASM_SIMP_TAC[FORALL_IN_GSPEC; LTR_ORBIT_FIBRE]]);;

(* ------------------------------------------------------------------------- *)
(* One orbit of forms of level 32. The function Zs km(q0, .) is absolutely   *)
(* integrable over the upper half-plane for dx dy / y^2, with the integral   *)
(* Zs(form_root q0) (the mean value property); its sum over Gamma_0(32) is   *)
(* 2 Zs times the sum of km over the orbit of q0; unfolding.                 *)
(* ------------------------------------------------------------------------- *)

let LTR_ZETA_HAT_MEAN_VALUE = prove
 (`!M D b0 t q0.
      D < &0 /\ &0 < t /\ q0 IN heegner_forms M D b0
      ==> (\z. (tyz_zeta_hat z * Cx(km_schwartz t q0 z)) / Cx(Im z pow 2))
          absolutely_integrable_on upper_halfplane /\
          integral upper_halfplane
            (\z. (tyz_zeta_hat z * Cx(km_schwartz t q0 z)) /
                 Cx(Im z pow 2)) =
          tyz_zeta_hat(form_root q0)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_HEEGNER_FORMS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `H1:complex->complex`
   (X_CHOOSE_THEN `H2:complex->complex` STRIP_ASSUME_TAC)
   TYZ_ZETA_HAT_SPLIT THEN
  MATCH_MP_TAC KM_MEAN_VALUE THEN
  MAP_EVERY EXISTS_TAC [`H1:complex->complex`; `H2:complex->complex`] THEN
  ASM_REWRITE_TAC[TYZ_ZETA_HAT_HALFPLANE_GROWTH; form_disc]);;

let LTR_ORBIT_SUM_ZETA = prove
 (`!D b0 t q0 z.
      D < &0 /\ &0 < t /\ q0 IN heegner_forms 32 D b0 /\
      z IN upper_halfplane
      ==> ((\g. tyz_zeta_hat(fractional_linear g z) *
                Cx(km_schwartz t q0 (fractional_linear g z)))
           family_sums
           (Cx(&2) *
            tyz_zeta_hat z *
            family_sum {form_subst g q0 | g | g IN congruence_subgroup_0 32}
                       (\q. Cx(km_schwartz t q z))))
          (congruence_subgroup_0 32)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\g:int^2^2. tyz_zeta_hat z *
                Cx(km_schwartz t q0 (fractional_linear g z))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TYZ_ZETA_HAT_INVARIANT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
   [COMPLEX_RING `c * w * s = w * c * s:complex`] THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
  MATCH_MP_TAC KM_ORBIT_SUM THEN
  MAP_EVERY EXISTS_TAC [`D:int`; `b0:int`] THEN ASM_REWRITE_TAC[divides] THEN
  EXISTS_TAC `8` THEN CONV_TAC NUM_REDUCE_CONV);;

let KM_ORBIT_INTEGRABLE = prove
 (`!D b0 t q0 x.
      D < &0 /\ &0 < t /\ q0 IN heegner_forms 32 D b0 /\
      x IN group_carrier modular_group
      ==> (\z. (tyz_zeta_hat(fractional_linear x z) *
                family_sum
                  {form_subst g q0 | g | g IN congruence_subgroup_0 32}
                  (\q. Cx(km_schwartz t q (fractional_linear x z)))) /
               Cx(Im z pow 2))
          absolutely_integrable_on modular_fundamental_domain`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_0 32`;
    `\w. tyz_zeta_hat w * Cx(km_schwartz t q0 w)`; `x:int^2^2`]
   UNFOLD_MODULAR_INTEGRABLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; LTR_ZETA_HAT_MEAN_VALUE;
     FAMILY_SUMS_SUMMABLE; LTR_ORBIT_SUM_ZETA];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(inv(&2))` o
    MATCH_MP ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ABSOLUTELY_INTEGRABLE_EQ) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `fractional_linear x z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
     MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`D:int`; `b0:int`; `t:real`; `q0:int#int#int`;
    `fractional_linear x z`] LTR_ORBIT_SUM_ZETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  REWRITE_TAC[CX_INV] THEN CONV_TAC COMPLEX_FIELD);;

let KM_ORBIT_INTEGRAL = prove
 (`!D b0 t q0.
      D < &0 /\ &0 < t /\ q0 IN heegner_forms 32 D b0
      ==> modular_quotient_integral (congruence_subgroup_0 32)
            (\z. tyz_zeta_hat z *
                 family_sum
                   {form_subst g q0 | g | g IN congruence_subgroup_0 32}
                   (\q. Cx(km_schwartz t q z))) =
          tyz_zeta_hat(form_root q0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `Cx(&2) * a = Cx(&2) * b ==> a = b`) THEN
  W(MP_TAC o BETA_RULE o
    PART_MATCH (rand o rand) MODULAR_QUOTIENT_INTEGRAL_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
     FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
       ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; KM_ORBIT_INTEGRABLE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPECL [`32`; `D:int`; `b0:int`; `t:real`; `q0:int#int#int`]
    LTR_ZETA_HAT_MEAN_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_0 32`;
    `\w. tyz_zeta_hat w * Cx(km_schwartz t q0 w)`] UNFOLD_MODULAR) THEN
  ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
    FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; FAMILY_SUMS_SUMMABLE;
    LTR_ORBIT_SUM_ZETA; MODULAR_QUOTIENT_INTEGRAL_EQ; FAMILY_SUM_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* All classes of the forms of level 32 with b in one residue class: the sum *)
(* of chi(q) km(q,z) over the forms is the finite sum over the classes c of  *)
(* chi(CHOICE c) times the sum of km(q,z) over the orbit of CHOICE c.        *)
(* ------------------------------------------------------------------------- *)

let LTR_CHARACTER_SUMMABLE = prove
 (`!d0 D t z s.
      &0 < t /\ z IN upper_halfplane /\ s SUBSET {q | form_disc q = D}
      ==> family_summable s
            (\q. Cx(real_of_int(form_genus_character d0 q)) *
                 Cx(km_schwartz t q z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
  EXISTS_TAC `{q:int#int#int | form_disc q = D}` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC KM_COEFF_SUMMABLE THEN EXISTS_TAC `&1` THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; COMPLEX_NORM_CX] THEN
  ASM_SMT_TAC[FORM_GENUS_CHARACTER_CASES]);;

let LTR_CLASS_CHOICE = prove
 (`!M D b0 c.
      D < &0 /\ c IN heegner_classes M D b0
      ==> CHOICE c IN c /\ CHOICE c IN heegner_forms M D b0 /\
          c SUBSET {q | form_disc q = D}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_CLASSES_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c SUBSET heegner_forms M D b0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[CHOICE_DEF; LTR_HEEGNER_FORMS_DISC]);;

let LTR_FORMS_SUM_CLASSES = prove
 (`!d0 D b0 t z.
      ODD d0 /\ squarefree d0 /\ D < &0 /\ &0 < t /\ z IN upper_halfplane
      ==> family_sum (heegner_forms 32 D b0)
            (\q. Cx(real_of_int(form_genus_character d0 q)) *
                 Cx(km_schwartz t q z)) =
          vsum (heegner_classes 32 D b0)
            (\c. Cx(real_of_int(form_genus_character d0 (CHOICE c))) *
                 family_sum
                  {form_subst g (CHOICE c) | g |
                   g IN congruence_subgroup_0 32}
                  (\q. Cx(km_schwartz t q z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`heegner_classes 32 D b0`;
    `\q. Cx(real_of_int(form_genus_character d0 q)) *
         Cx(km_schwartz t q z)`] FAMILY_SUM_UNIONS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HEEGNER_CLASSES_FINITE; ARITH_EQ; LTR_CHARACTER_SUMMABLE;
      LTR_CLASS_CHOICE; pairwise; HEEGNER_CLASSES_PARTITION];
    ASM_SIMP_TAC[HEEGNER_CLASSES_PARTITION] THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:int#int#int->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`32`; `D:int`; `b0:int`; `c:int#int#int->bool`]
    LTR_CLASS_CHOICE) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `q1 = CHOICE(c:int#int#int->bool)` THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`32`; `D:int`; `b0:int`; `c:int#int#int->bool`; `q1:int#int#int`]
   HEEGNER_CLASS_ORBIT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(SYM th)) THEN
  TRANS_TAC EQ_TRANS
   `family_sum {form_subst g q1 | g | g IN congruence_subgroup_0 32}
               (\q. Cx(real_of_int(form_genus_character d0 q1)) *
                    Cx(km_schwartz t q z))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUM_EQ; IN_CONGRUENCE_SUBGROUP_0;
     FORM_GENUS_CHARACTER_FORM_SUBST];
    ASM_SMT_TAC[FAMILY_SUM_COMPLEX_LMUL; FAMILY_SUMMABLE_SUBSET;
      KM_SCHWARTZ_SUMMABLE]]);;

let HEEGNER_FORMS_INTEGRABLE = prove
 (`!d0 D b0 t x.
      ODD d0 /\ squarefree d0 /\ D < &0 /\ &0 < t /\
      x IN group_carrier modular_group
      ==> (\z. (tyz_zeta_hat(fractional_linear x z) *
                family_sum (heegner_forms 32 D b0)
                  (\q. Cx(real_of_int(form_genus_character d0 q)) *
                       Cx(km_schwartz t q (fractional_linear x z)))) /
               Cx(Im z pow 2))
          absolutely_integrable_on modular_fundamental_domain`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(heegner_classes 32 D b0)` ASSUME_TAC THENL
   [MATCH_MP_TAC HEEGNER_CLASSES_FINITE THEN ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
  EXISTS_TAC
   `\z. vsum (heegner_classes 32 D b0)
          (\c. Cx(real_of_int(form_genus_character d0 (CHOICE c))) *
               (tyz_zeta_hat(fractional_linear x z) *
                family_sum
                  {form_subst g (CHOICE c) | g |
                   g IN congruence_subgroup_0 32}
                  (\q. Cx(km_schwartz t q (fractional_linear x z)))) /
               Cx(Im z pow 2))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `fractional_linear x z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SMT_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
       MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LTR_FORMS_SUM_CLASSES] THEN
    REWRITE_TAC[complex_div] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:int#int#int->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
  MATCH_MP_TAC KM_ORBIT_INTEGRABLE THEN
  ASM_SMT_TAC[LTR_CLASS_CHOICE]);;

let HEEGNER_CLASS_SUM_UNFOLD = prove
 (`!d0 D b0 t.
      ODD d0 /\ squarefree d0 /\ D < &0 /\ &0 < t
      ==> modular_quotient_integral (congruence_subgroup_0 32)
            (\z. tyz_zeta_hat z *
                 family_sum (heegner_forms 32 D b0)
                   (\q. Cx(real_of_int(form_genus_character d0 q)) *
                        Cx(km_schwartz t q z))) =
          heegner_class_sum 32 d0 D b0 tyz_zeta_hat`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `modular_quotient_integral (congruence_subgroup_0 32)
     (\z. vsum (heegner_classes 32 D b0)
           (\c. Cx(real_of_int(form_genus_character d0 (CHOICE c))) *
                tyz_zeta_hat z *
                family_sum
                 {form_subst g (CHOICE c) | g |
                  g IN congruence_subgroup_0 32}
                 (\q. Cx(km_schwartz t q z))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_QUOTIENT_INTEGRAL_EQ THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LTR_FORMS_SUM_CLASSES; GSYM VSUM_COMPLEX_LMUL;
      HEEGNER_CLASSES_FINITE; ARITH_EQ] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) HTL_QUOTIENT_INTEGRAL_COMBINATION o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
     FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; ARITH_EQ;
     ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; KM_ORBIT_INTEGRABLE;
     LTR_CLASS_CHOICE; HEEGNER_CLASSES_FINITE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[heegner_class_sum] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:int#int#int->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC KM_ORBIT_INTEGRAL] THEN
  ASM_SMT_TAC[LTR_CLASS_CHOICE]);;

(* ------------------------------------------------------------------------- *)
(* The weight of the kernel on the forms of a negative discriminant: it is   *)
(* chi on heegner_forms 32 D (r h), -chi(q') at the negative -q' of a form   *)
(* q' of heegner_forms 32 D (-(r h)), and 0 at all other forms.              *)
(* ------------------------------------------------------------------------- *)

let LTR_WEIGHT_POS = prove
 (`!d0 r h D a b c.
      (a,b,c) IN heegner_forms 32 D (r * h)
      ==> km_weight d0 r h (a,b,c) = form_genus_character d0 (a,b,c)`,
  ASM_SMT_TAC[IN_HEEGNER_FORMS; km_weight]);;

let LTR_WEIGHT_NEG = prove
 (`!d0 r h D a b c.
      squarefree d0 /\ (d0 == 3) (mod 4) /\
      (a,b,c) IN heegner_forms 32 D (--(r * h))
      ==> km_weight d0 r h (--a,--b,--c) =
          --(form_genus_character d0 (a,b,c))`,
  ASM_SMT_TAC[KM_WEIGHT_NEG; IN_HEEGNER_FORMS; km_weight]);;

let LTR_WEIGHT_ZERO = prove
 (`!d0 r h D a b c.
      D < &0 /\ form_disc(a,b,c) = D /\
      ~((a,b,c) IN heegner_forms 32 D (r * h)) /\
      ~((--a,--b,--c) IN heegner_forms 32 D (--(r * h)))
      ==> km_weight d0 r h (a,b,c) = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_HEEGNER_FORMS; km_weight; form_disc] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_ARITH
   `(--b:int) pow 2 - &4 * --a * --c = b pow 2 - &4 * a * c`;
   INTEGER_RULE `((--b:int) == --x) (mod n) <=> (b == x) (mod n)`;
   INTEGER_RULE `(n:int) divides --a <=> n divides a`] THEN
  ASM_SMT_TAC[INT_LE_POW_2]);;

let KM_COEFF_HEEGNER_FORMS = prove
 (`!d0 r h D t z.
      squarefree d0 /\ (d0 == 3) (mod 4) /\ D < &0 /\ &0 < t /\
      z IN upper_halfplane
      ==> km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t z =
          family_sum (heegner_forms 32 D (r * h))
            (\q. Cx(real_of_int(form_genus_character d0 q)) *
                 Cx(km_schwartz t q z)) -
          family_sum (heegner_forms 32 D (--(r * h)))
            (\q. Cx(real_of_int(form_genus_character d0 q)) *
                 Cx(km_schwartz t q z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[km_coeff] THEN
  ABBREV_TAC
   `fw = \q. Cx(real_of_int(km_weight d0 r h q)) *
             Cx(km_schwartz t q z)` THEN
  ABBREV_TAC
   `ng = \q:int#int#int. (--(FST q),--(FST(SND q)),--(SND(SND q)))` THEN
  SUBGOAL_THEN `!a:int b:int c:int. ng(a,b,c) = (--a,--b,--c)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ng" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable {q:int#int#int | form_disc q = D}
                    (fw:int#int#int->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fw" THEN MATCH_MP_TAC KM_COEFF_SUMMABLE THEN
    EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[KM_WEIGHT_BOUND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `heegner_forms 32 D (r * h) SUBSET {q | form_disc q = D} /\
    heegner_forms 32 D (--(r * h)) SUBSET {q | form_disc q = D} /\
    IMAGE ng (heegner_forms 32 D (--(r * h))) SUBSET
    {q | form_disc q = D} /\
    DISJOINT (heegner_forms 32 D (r * h))
             (IMAGE ng (heegner_forms 32 D (--(r * h))))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SET_RULE `DISJOINT (s:A->bool) (IMAGE (f:B->A) t) <=> !x. x
      IN t ==> ~(f x IN s)`; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
      FORALL_PAIR_THM; IN_HEEGNER_FORMS; form_disc] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `family_sum
     (heegner_forms 32 D (r * h) UNION
      IMAGE ng (heegner_forms 32 D (--(r * h)))) fw:complex` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUM_SUPERSET; LTR_WEIGHT_ZERO; IN_IMAGE;
     COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FAMILY_SUM_UNION; FAMILY_SUMMABLE_SUBSET] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a = a' /\ b = --b' ==> a + b = a' - b':complex`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_EQ THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SMT_TAC[LTR_WEIGHT_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FAMILY_SUM_REINDEX; FORALL_PAIR_THM; PAIR_EQ; INT_EQ_NEG2] THEN
  MP_TAC(ISPECL
   [`heegner_forms 32 D (--(r * h))`;
    `\q. Cx(real_of_int(form_genus_character d0 q)) *
         Cx(km_schwartz t q z)`] FAMILY_SUM_NEG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LTR_CHARACTER_SUMMABLE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[FAMILY_SUM_EQ; o_THM; LTR_WEIGHT_NEG;
    KM_SCHWARTZ_NEG; CX_NEG; COMPLEX_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of positive index of the lift are the twisted traces.    *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_LIFT_COEFF_TRACE_GEN = prove
 (`!d0 r h n v.
      squarefree d0 /\ (d0 == 3) (mod 4) /\ ~(n = 0) /\ &0 < v
      ==> heegner_lift_coeff d0 r h (&n) v =
          heegner_twisted_trace d0 r n h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ODD d0` ASSUME_TAC THENL
   [REWRITE_TAC[ODD_MOD] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x. x MOD 2`) THEN
    REWRITE_TAC[ARITH_RULE `4 = 2 * 2`; MOD_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < d0 /\ 0 < n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[heegner_lift_coeff; heegner_twisted_trace] THEN
  SUBGOAL_THEN `--(&d0 * &n):int < &0` MP_TAC THENL
   [ASM_SIMP_TAC[INT_NEG_LT0; INT_OF_NUM_MUL; INT_OF_NUM_LT; LT_MULT];
    ALL_TAC] THEN
  SPEC_TAC(`--(&d0 * &n):int`,`D:int`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < pi * v / (&32 * &d0)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; PI_POS; REAL_LT_DIV];
    ALL_TAC] THEN
  SPEC_TAC(`pi * v / (&32 * &d0)`,`t:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d0:num`; `D:int`; `--(r * h):int`; `t:real`]
    HEEGNER_CLASS_SUM_UNFOLD) THEN
  MP_TAC(SPECL [`d0:num`; `D:int`; `r * h:int`; `t:real`]
    HEEGNER_CLASS_SUM_UNFOLD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  W(MP_TAC o BETA_RULE o
    PART_MATCH (rand o rand) MODULAR_QUOTIENT_INTEGRAL_SUB o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
      FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; ARITH_EQ;
      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; HEEGNER_FORMS_INTEGRABLE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC MODULAR_QUOTIENT_INTEGRAL_EQ THEN
  REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[KM_COEFF_HEEGNER_FORMS] THEN CONV_TAC COMPLEX_RING);;

let HEEGNER_LIFT_COEFF_TRACE = prove
 (`!d0 r h n v.
      squarefree d0 /\ (d0 == 7) (mod 8) /\
      (r pow 2 == -- &d0) (mod &128) /\ ~(n = 0) /\ &0 < v
      ==> heegner_lift_coeff d0 r h (&n) v =
          heegner_twisted_trace d0 r n h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HEEGNER_LIFT_COEFF_TRACE_GEN THEN
  ASM_REWRITE_TAC[CONG] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG]) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x. x MOD 4`) THEN
  REWRITE_TAC[ARITH_RULE `8 = 4 * 2`; MOD_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;
