(* ========================================================================= *)
(* Modular forms: the slash operator, modular and cusp forms for subgroups   *)
(* of SL2(Z) with multipliers (characters), and the q-expansion principle.   *)
(*                                                                           *)
(* The slash operator is unnormalized: modular_slash (&k) A f z = f(Az) /    *)
(* (cz+d)^k, which is an exact right action for all integer matrices of      *)
(* positive determinant. A modular form of weight k for a subgroup G with    *)
(* multiplier m is holomorphic on the upper half-plane, satisfies f|A = m(A) *)
(* f for A in G, and every slash by an element of SL2(Z) is bounded as Im z  *)
(* -> oo; cusp forms vanish there instead.                                   *)
(*                                                                           *)
(* The main result is the q-expansion principle QCOEFF: a holomorphic        *)
(* h-periodic function on the upper half-plane that is bounded at infinity   *)
(* is a power series in q = exp(2 pi i z / h), with the coefficients         *)
(* qcoefficient h f. This, the uniqueness of the coefficients                *)
(* (QEXPANSION_UNIQUE) and the limit at infinity (QEXPANSION_LIMIT) are the  *)
(* theorems of Multivariate/periodic_holomorphic.ml about periodic functions *)
(* on the half-plane {z | b < Im z}, read at b = 0. A modular form for       *)
(* Gamma0(N) whose multiplier is 1 at T, and so a form of level one, is the  *)
(* sum of its q-expansion (MODULAR_FORM_MULT_QEXPANSION,                     *)
(* MODULAR_FORM_LEVEL_ONE_QEXPANSION).                                       *)
(*                                                                           *)
(* Strict periods (cusp widths): that 1 is a strict period of Gamma0(N) is   *)
(* the library's CONGRUENCE_SUBGROUP_0_TRANSLATION, loaded by                *)
(* FLT/mf_group.ml.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 104 theorems of this file are kept. *)

needs "FLT/mf_group.ml";;
let mf_forms_saved_interface = !the_interface;;
(* The library's slash operator, its net at the cusp infinity and its spaces *)
(* of modular forms and cusp forms for a subgroup.                           *)
needs "Modular/modular_forms.ml";;
needs "Modular/congruence_forms.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The (unnormalized) slash operator.                                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_NUM = prove
 (`!k f A. modular_slash (&k) A (f:complex->complex) =
        \z. inv(automorphy_factor A z pow k) * f(fractional_linear A z)`,
  REWRITE_TAC[modular_slash; COMPLEX_ZPOW_NUM; complex_div;
    COMPLEX_MUL_SYM]);;

let SLASH_APPLY = prove
 (`!k A f z. modular_slash (&k) A f z =
  inv(automorphy_factor A z pow k) * f(fractional_linear A z)`,
  REWRITE_TAC[MODULAR_SLASH_NUM]);;

let SLASH_ID = prove
 (`!k f. modular_slash (&k) (ring_matrix_1 integer_ring) f = f`,
  ASM_SMT_TAC[FUN_EQ_THM; MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_ID;
    FRACTIONAL_LINEAR_ID; COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID]);;

let SLASH_CMUL = prove
 (`!k A c f. modular_slash (&k) A (\z. c * f z) =
  \z. c * modular_slash (&k) A f z`,
  REWRITE_TAC[MODULAR_SLASH_NUM; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let SLASH_PRODUCT = prove
 (`!k l A f g.
        modular_slash (&(k + l)) A (\z. f z * g z) =
            \z. modular_slash (&k) A f z * modular_slash (&l) A g z`,
  REWRITE_TAC[MODULAR_SLASH_NUM; COMPLEX_POW_ADD; COMPLEX_INV_MUL;
    COMPLEX_MUL_AC]);;

let SLASH_TPOW = prove
 (`!k n f z. modular_slash (&k) (ring_mat2 (&1) n (&0) (&1)) f z =
  f(z + Cx(real_of_int n))`,
  REWRITE_TAC[MODULAR_SLASH_TRANSLATION]);;

let SLASH_T = prove
 (`!k f z. modular_slash (&k) sl2_t f z = f(z + Cx(&1))`,
  REWRITE_TAC[GSYM MAT2_TPOW_1; SLASH_TPOW; int_of_num_th]);;

(* ------------------------------------------------------------------------- *)
(* Behaviour at the cusp infinity.                                           *)
(* ------------------------------------------------------------------------- *)

let bounded_at_infinity = new_definition
 `bounded_at_infinity (f:complex->complex) <=>
        ?B. eventually (\z. norm(f z) <= B) at_im_posinfinity`;;

let BOUNDED_AT_INFINITY_ALT = prove
 (`!f:complex->complex.
        bounded_at_infinity f <=> ?B c. !z. c <= Im z ==> norm(f z) <= B`,
  REWRITE_TAC[bounded_at_infinity; EVENTUALLY_AT_IM_POSINFINITY]);;

let LIM_NULL_AT_IM_POSINFINITY = prove
 (`!f. ((f:complex->complex) --> Cx(&0)) at_im_posinfinity <=>
        !e. &0 < e ==> ?c. !z. c <= Im z ==> norm(f z) <= e`,
  GEN_TAC THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THENL
   [ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `(e:real) / &2`) THEN
    ASM_SMT_TAC[]]);;

let BOUNDED_AT_INFINITY_CONST = prove
 (`!a. bounded_at_infinity (\z. a)`,
  REWRITE_TAC[bounded_at_infinity; EVENTUALLY_BOUNDED_CONST]);;

let BOUNDED_AT_INFINITY_MUL = prove
 (`!f g. bounded_at_infinity f /\ bounded_at_infinity g
         ==> bounded_at_infinity (\z. f z * g z)`,
  REWRITE_TAC[bounded_at_infinity; EVENTUALLY_BOUNDED_COMPLEX_MUL]);;

let BOUNDED_AT_INFINITY_CMUL = prove
 (`!c f. bounded_at_infinity f ==> bounded_at_infinity (\z. c * f z)`,
  ASM_SMT_TAC[BOUNDED_AT_INFINITY_MUL; BOUNDED_AT_INFINITY_CONST]);;

let BOUNDED_AT_INFINITY_POW = prove
 (`!f n. bounded_at_infinity f ==> bounded_at_infinity (\z. f z pow n)`,
  REWRITE_TAC[bounded_at_infinity; EVENTUALLY_BOUNDED_COMPLEX_POW]);;

let VANISHING_IMP_BOUNDED_AT_INFINITY = prove
 (`!f. (f --> Cx(&0)) at_im_posinfinity ==> bounded_at_infinity f`,
  REWRITE_TAC[bounded_at_infinity; LIM_IMP_EVENTUALLY_BOUNDED]);;

let BOUNDED_AT_INFINITY_EQ = prove
 (`!f g. (!z. z IN upper_halfplane ==> f z = g z)
         ==> (bounded_at_infinity f <=> bounded_at_infinity g)`,
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT; IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `c:real`)) THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `max c (&1)`] THEN
  ASM_SMT_TAC[]);;

let VANISHING_AT_INFINITY_EQ = prove
 (`!f g. (!z. z IN upper_halfplane ==> f z = g z)
         ==>
         ((f --> Cx(&0)) at_im_posinfinity
          <=> (g --> Cx(&0)) at_im_posinfinity)`,
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY; IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THEN
  EQ_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Modular forms and cusp forms with a multiplier, for a subgroup G.         *)
(* ------------------------------------------------------------------------- *)

let modular_form_mult = new_definition
 `modular_form_mult k (G:mat2->bool) (m:mat2->complex) f <=>
        f holomorphic_on upper_halfplane /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&k) A f z = m A * f z) /\
        (!A. A IN group_carrier modular_group
         ==> bounded_at_infinity (modular_slash (&k) A f))`;;

let cusp_form_mult = new_definition
 `cusp_form_mult k (G:mat2->bool) (m:mat2->complex) f <=>
        f holomorphic_on upper_halfplane /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&k) A f z = m A * f z) /\
        (!A. A IN group_carrier modular_group
         ==> ((modular_slash (&k) A f) --> Cx(&0)) at_im_posinfinity)`;;

let modular_form = new_definition
 `modular_form k G f <=> f IN modular_forms (&k) G`;;

let MODULAR_FORM_ALT = prove
 (`!k G f. modular_form k G f <=> modular_form_mult k G (\A. Cx(&1)) f`,
  REWRITE_TAC[modular_form; modular_form_mult; IN_MODULAR_FORMS;
              COMPLEX_MUL_LID; bounded_at_infinity]);;

let cusp_form = new_definition
 `cusp_form k G f <=> f IN cusp_forms (&k) G`;;

let CUSP_FORM_ALT = prove
 (`!k G f. cusp_form k G f <=> cusp_form_mult k G (\A. Cx(&1)) f`,
  REWRITE_TAC[cusp_form; cusp_form_mult; IN_CUSP_FORMS; COMPLEX_MUL_LID]);;

let CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT = prove
 (`!k G m f. cusp_form_mult k G m f ==> modular_form_mult k G m f`,
  SIMP_TAC[cusp_form_mult; modular_form_mult;
           VANISHING_IMP_BOUNDED_AT_INFINITY]);;

let MODULAR_FORM = prove
 (`!k G f. modular_form k G f <=>
           f holomorphic_on upper_halfplane /\
           (!A z. A IN G /\ z IN upper_halfplane
            ==> modular_slash (&k) A f z = f z) /\
           (!A. A IN group_carrier modular_group
            ==> bounded_at_infinity (modular_slash (&k) A f))`,
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID]);;

let CUSP_FORM = prove
 (`!k G f. cusp_form k G f <=>
           f holomorphic_on upper_halfplane /\
           (!A z. A IN G /\ z IN upper_halfplane
            ==> modular_slash (&k) A f z = f z) /\
           (!A. A IN group_carrier modular_group
            ==> ((modular_slash (&k) A f) --> Cx(&0)) at_im_posinfinity)`,
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID]);;

let MODULAR_FORM_MULT_CMUL = prove
 (`!k G m c f. modular_form_mult k G m f
               ==> modular_form_mult k G m (\z. c * f z)`,
  REWRITE_TAC[modular_form_mult; SLASH_CMUL] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN ASM_SIMP_TAC[ETA_AX]]);;

let MODULAR_FORM_MULT_PRODUCT = prove
 (`!k l G m1 m2 f g.
        modular_form_mult k G m1 f /\ modular_form_mult l G m2 g
        ==> modular_form_mult (k + l) G (\A. m1 A * m2 A) (\z. f z * g z)`,
  REWRITE_TAC[modular_form_mult; SLASH_PRODUCT] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL];
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_SIMP_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Level one: only the behaviour of f itself at infinity matters.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_LEVEL_ONE = prove
 (`!k f. modular_form k (group_carrier modular_group) f <=>
         f holomorphic_on upper_halfplane /\
         (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&k) A f z = f z) /\
         bounded_at_infinity f`,
  ASM_SMT_TAC[MODULAR_FORM; MAT2_ID_IN_SL2Z; BOUNDED_AT_INFINITY_EQ]);;

let CUSP_FORM_LEVEL_ONE = prove
 (`!k f. cusp_form k (group_carrier modular_group) f <=>
         f holomorphic_on upper_halfplane /\
         (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&k) A f z = f z) /\
         (f --> Cx(&0)) at_im_posinfinity`,
  ASM_SMT_TAC[CUSP_FORM; MAT2_ID_IN_SL2Z; VANISHING_AT_INFINITY_EQ]);;

(* Strict periods. For a set G of integer matrices, the integer m is a       *)
(* strict period of G when ring_mat2 (&1) m (&0) (&1) IN G. Every m is one   *)
(* for Gamma0(N) (CONGRUENCE_SUBGROUP_0_TRANSLATION).                        *)

let MODULAR_FORM_MULT_PERIODIC_1 = prove
 (`!k N m f z.
        modular_form_mult k (congruence_subgroup_0 N) m f /\
            m sl2_t = Cx(&1) /\ z IN upper_halfplane
        ==> f(z + Cx(&1)) = f z`,
  ASM_SMT_TAC[modular_form_mult; SLASH_T; COMPLEX_MUL_LID; MAT2_TPOW_1;
    CONGRUENCE_SUBGROUP_0_TRANSLATION]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion principle.                                                *)
(* ------------------------------------------------------------------------- *)

let QNOME_IN_BALL = prove
 (`!h z. &0 < h /\ z IN upper_halfplane ==> nome h z IN ball(Cx(&0),&1)`,
  ASM_SMT_TAC[COMPLEX_IN_BALL_0; NORM_NOME; IN_UPPER_HALFPLANE; REAL_EXP_0;
    REAL_EXP_MONO_LT; REAL_LT_MUL; PI_POS; REAL_LT_DIV]);;

let QNOME_ADD_PERIOD = prove
 (`!h z. &0 < h ==> nome h (z + Cx h) = nome h z`,
  REWRITE_TAC[NOME_ADD_PERIOD]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of q-expansions, the coefficient function, limit at infinity.  *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_UNIQUE = prove
 (`!h f a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums f z) (from 0))
        ==> a = b`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; QSERIES_UNIQUE]);;

let QEXPANSION_LIMIT = prove
 (`!h f a.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !e. &0 < e ==> ?c. &0 < c /\
                               !z. c <= Im z ==> norm(f z - a 0) < e`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP QSERIES_LIMIT) THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist] THEN MATCH_MP_TAC MONO_FORALL THEN
  ASM_SMT_TAC[]);;

let QCOEFF_UNIQUE = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> qcoefficient h f = a`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; QCOEFFICIENT_UNIQUE]);;

let QCOEFF = prove
 (`!h f. &0 < h /\ f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
         bounded_at_infinity f
         ==> !z. z IN upper_halfplane
                 ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                     (from 0)`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM; bounded_at_infinity;
              HOLOMORPHIC_PERIODIC_QCOEFFICIENT]);;

let QEXPANSION_BOUNDED = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> bounded_at_infinity f`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; bounded_at_infinity; QSERIES_IMP_BOUNDED]);;

let QEXPANSION_VANISHING = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> ((f --> Cx(&0)) at_im_posinfinity <=> a 0 = Cx(&0))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; QSERIES_LIM_NULL]);;

(* ------------------------------------------------------------------------- *)
(* q-expansions of modular forms.                                            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_MULT_BOUNDED = prove
 (`!k G m f. modular_form_mult k G m f ==> bounded_at_infinity f`,
  ASM_SMT_TAC[modular_form_mult; MAT2_ID_IN_SL2Z; SLASH_ID]);;

let MODULAR_FORM_MULT_QEXPANSION = prove
 (`!k N m f. modular_form_mult k (congruence_subgroup_0 N) m f /\
  m sl2_t = Cx(&1)
             ==> !z. z IN upper_halfplane
                     ==>
                     ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                         (from 0)`,
  ASM_SMT_TAC[QCOEFF; REAL_LT_01; modular_form_mult;
    MODULAR_FORM_MULT_PERIODIC_1; MODULAR_FORM_MULT_BOUNDED]);;

let MODULAR_FORM_LEVEL_ONE_QEXPANSION = prove
 (`!k f. modular_form k (group_carrier modular_group) f
         ==> !z. z IN upper_halfplane
                 ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                     (from 0)`,
  ASM_SMT_TAC[GAMMA0_1; MODULAR_FORM_ALT; MODULAR_FORM_MULT_QEXPANSION]);;

the_interface := mf_forms_saved_interface;;
