(* ========================================================================= *)
(* The modular functions of Gamma_0(64) in the theta coordinates of the      *)
(* Fermat quartic: the decomposition under two substitutions of order four   *)
(* and the normal form.                                                      *)
(*                                                                           *)
(* The functions s = fermat_s and t = fermat_t of Modular/fermat_theta.ml    *)
(* satisfy s^4 + t^4 = 1, have no zeros on the upper half-plane and are      *)
(* invariant under Gamma_0(64) = congruence_subgroup_0 64. Two substitutions *)
(* act on them by fourth roots of unity:                                     *)
(*                                                                           *)
(*   A z = z + 1/4:           s(A z) = i s(z),  t(A z) = t(z),               *)
(*   B z = z / (1 - 16 z):    s(B z) = s(z),    t(B z) = i t(z).             *)
(*                                                                           *)
(* Both normalize Gamma_0(64), their fourth powers z + 1 and z / (1 - 64 z)  *)
(* belong to it, and they commute modulo it. So the functions on the upper   *)
(* half-plane that are invariant under Gamma_0(64) split into sixteen parts  *)
(* by the characters of the group of order sixteen that A and B generate     *)
(* modulo Gamma_0(64), and the part on which A acts by i^a and B by i^b is   *)
(* s^a t^b times a function that is invariant under A and B.                 *)
(*                                                                           *)
(* Main results. Let G be holomorphic on the upper half-plane, invariant     *)
(* under Gamma_0(64) and of at most exponential growth in the height         *)
(* (halfplane_growth of Modular/halfplane_growth.ml).                        *)
(*   FERMAT_ISOTYPIC: G is the sum over a, b = 0..3 of s^a t^b H a b, where  *)
(*     every H a b is holomorphic on the upper half-plane, of the same       *)
(*     growth, and invariant under A and under B.                            *)
(*   FERMAT_FUNCTIONS_NORMAL_FORM: for some k and d and complex numbers      *)
(*     c a i, on the upper half-plane                                        *)
(*       (s t)^(4 k) G = the sum over a = 0..3 of s^a P_a(1 - t),            *)
(*     P_a(x) = the sum over i = 0..d of c a i x^i. So after multiplication  *)
(*     by a power of s t the function G is a polynomial in s and t, of       *)
(*     degree at most 3 in s.                                                *)
(*                                                                           *)
(* The steps:                                                                *)
(*   CYCLIC_AVERAGE: let f map a set into itself, let u be a function        *)
(*     without zeros on the set with u(f x) = i u(x), and h a function with  *)
(*     h(f(f(f(f x)))) = h(x). Then h is the sum over a = 0..3 of u^a K a,   *)
(*     where K a = (the sum over k = 0..3 of i^(-a k) h o f^k) / (4 u^a) is  *)
(*     unchanged by f.                                                       *)
(*   CONGRUENCE_SUBGROUP_0_64_QUARTER: the translations by k/4 normalize     *)
(*     Gamma_0(64): for g in it, g z + k/4 = g'(z + k/4) with g' in it. The  *)
(*     entries of g' are integers because the diagonal entries of g are      *)
(*     congruent modulo 4 (FFUN_DIAGONAL_MOD_4).                             *)
(*   FFUN_UNIPOTENT_HALFPLANE, FFUN_UNIPOTENT_COMPOSE: for real x the map    *)
(*     z |-> z / (1 - x z) takes the upper half-plane to itself, and these   *)
(*     maps compose by adding the parameters; B^l z = z / (1 - 16 l z).      *)
(*   FERMAT_COMMUTATOR: B^l A = g A B^l on the upper half-plane, where g is  *)
(*     the matrix of Gamma_0(64) with the rows (1 + 4 l, -l) and             *)
(*     (-64 l^2, 1 - 4 l + 16 l^2).                                          *)
(*   FFUN_QUARTER_INVARIANT, FFUN_UNIPOTENT_QUARTER: if h is invariant under *)
(*     Gamma_0(64), so is h o A; if moreover h o A = h, then h o B^l o A =   *)
(*     h o B^l.                                                              *)
(*   FFUN_AVERAGE_HOLOMORPHIC, FFUN_AVERAGE_GROWTH: the functions K a of     *)
(*     CYCLIC_AVERAGE are holomorphic, and of the growth above, when h, u,   *)
(*     1 / u and the substitution f are.                                     *)
(*   FFUN_FIRST_AVERAGE, FFUN_SECOND_AVERAGE: the averages of G over A       *)
(*     against s, and of a function that is invariant under Gamma_0(64) and  *)
(*     A over B against t.                                                   *)
(*   FFUN_POLYFUN_CONST, FFUN_POLYFUN_ADD,                                   *)
(*     FFUN_POLYFUN_SUB, FFUN_POLYFUN_LMUL, FFUN_POLYFUN_MUL,                *)
(*     FFUN_POLYFUN_POW, FFUN_POLYFUN_VSUM: the functions on a set that are  *)
(*     polynomials c 0 + c 1 u + ... + c d u^d in a given function u, with   *)
(*     complex coefficients, form a ring;                                    *)
(*     FFUN_POLYFUN_UNIFORM: finitely many of them can be written with a     *)
(*     common d.                                                             *)
(*   FFUN_LAMBDA_LINE_POLYFUN: if H is holomorphic, of the growth above and  *)
(*     invariant under A and B, then (s t)^(4 k) H is a polynomial in 1 - t  *)
(*     for all large k.                                                      *)
(*                                                                           *)
(* Method. The averages of CYCLIC_AVERAGE are the projections on the         *)
(* isotypic parts for a cyclic group of order four. The first one is taken   *)
(* over A against s; its parts K a are again invariant under Gamma_0(64),    *)
(* because A normalizes the group. The second one is taken over B against    *)
(* t; its parts are still invariant under A, by the commutator relation.     *)
(* The sixteen functions H a b satisfy the hypotheses of FERMAT_LAMBDA_LINE  *)
(* of Modular/fermat_lambda.ml, so that (s t)^(4 k) H a b is a polynomial in *)
(* s^4 = 1 - t^4 for some k, hence in 1 - t, and one k serves for all of     *)
(* them since (s t)^4 = (1 - t^4) t^4 is such a polynomial too.              *)
(*                                                                           *)
(* Sources: for the projections on the isotypic parts, J.-P. Serre, Linear   *)
(* Representations of Finite Groups, section 2.6; for the normalizer of      *)
(* Gamma_0(N), J. H. Conway and S. P. Norton, Monstrous Moonshine,           *)
(* section 3.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 32 theorems of this file are kept.  *)

needs "Modular/fermat_lambda.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The isotypic parts of a function under a map of order four: algebra.      *)
(* Here f^4 need not be the identity; it is enough that it fixes h.          *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_AVERAGE = prove
 (`!(h:A->complex) u f s.
        (!z. z IN s ==> f z IN s) /\
        (!z. z IN s ==> ~(u z = Cx(&0))) /\
        (!z. z IN s ==> u(f z) = ii * u z) /\
        (!z. z IN s ==> h(f(f(f(f z)))) = h z)
        ==> ?K. (!a z. K a z =
                       (h z + inv ii pow a * h(f z) +
                        inv ii pow (2 * a) * h(f(f z)) +
                        inv ii pow (3 * a) * h(f(f(f z)))) /
                       (Cx(&4) * u z pow a)) /\
                (!a z. z IN s ==> K a (f z) = K a z) /\
                (!z. z IN s ==> h z = vsum (0..3) (\a. u z pow a * K a z))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\a z. ((h:A->complex) z + inv ii pow a * h(f z) +
           inv ii pow (2 * a) * h(f(f z)) +
           inv ii pow (3 * a) * h(f(f(f z)))) /
          (Cx(&4) * u z pow a)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_POW_MUL] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `2 * a = a * 2 /\ 3 * a = a * 3`] THEN
    REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    SUBGOAL_THEN
     `inv ii pow a * ii pow a = Cx(&1) /\
      (inv ii pow a) pow 4 = Cx(&1) /\
      ~((u:A->complex) z pow a = Cx(&0))`
    MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; GSYM COMPLEX_POW_MUL; COMPLEX_MUL_LINV;
                   II_NZ; COMPLEX_POW_ONE] THEN
      ONCE_REWRITE_TAC[COMPLEX_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
      SUBGOAL_THEN `inv ii pow 4 = Cx(&1)`
       (fun th -> REWRITE_TAC[th; COMPLEX_POW_ONE]) THEN
      REWRITE_TAC[COMPLEX_INV_II] THEN MP_TAC COMPLEX_POW_II_2 THEN
      CONV_TAC COMPLEX_RING;
      SPEC_TAC(`(u:A->complex) z pow a`,`x:complex`) THEN
      SPEC_TAC(`inv ii pow a`,`w:complex`) THEN
      SPEC_TAC(`ii pow a`,`j:complex`) THEN
      CONV_TAC COMPLEX_FIELD];
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_INV_II] THEN
    SUBGOAL_THEN `~((u:A->complex) z = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The translations by quarters normalize Gamma_0(64). For g with the rows   *)
(* (a,b) and (c,d), c = 64 m and d = a + 4 e, the matrix g' has the rows     *)
(* (a + 16 k m, b + k e - 4 k^2 m) and (c, d - 16 k m).                      *)
(* ------------------------------------------------------------------------- *)

let FFUN_DIAGONAL_MOD_4 = prove
 (`!a b c d:int.
        a * d - b * c = &1 /\ &4 divides c ==> &4 divides (d - a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&2 divides (a:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&2:int) divides &1` MP_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!n m a b c d:int.
            n divides a /\ (n * m) divides c /\ a * d - b * c = &1
            ==> n divides &1`) THEN
      MAP_EVERY EXISTS_TAC [`&2:int`; `a:int`; `b:int`; `c:int`; `d:int`] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV];
    MATCH_MP_TAC(INTEGER_RULE
     `!p a b c d:int.
          (a * a == &1) (mod p) /\ a * d - b * c = &1 /\ p divides c
          ==> p divides (d - a)`) THEN
    MAP_EVERY EXISTS_TAC [`b:int`; `c:int`] THEN
    ASM_SIMP_TAC[INT_ODD_SQUARE_MOD_4]]);;

let CONGRUENCE_SUBGROUP_0_64_QUARTER = prove
 (`!g k z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
           ==> ?g'. g' IN congruence_subgroup_0 64 /\
                    fractional_linear g z + Cx(real_of_int k / &4) =
                    fractional_linear g' (z + Cx(real_of_int k / &4))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL FFUN_DIAGONAL_MOD_4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!n m c:int. (n * m) divides c ==> n divides c`) THEN
    EXISTS_TAC `&16:int` THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `&64 divides (c:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (SUBST_ALL_TAC o MATCH_MP (INT_ARITH
   `d - a:int = &4 * e ==> d = a + &4 * e`))) THEN
  EXISTS_TAC
   `ring_mat2 (a + &16 * k * m) (b + k * e - &4 * k pow 2 * m)
              (&64 * m) (a + &4 * e - &16 * k * m):int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * (a + &4 * e) - b * &64 * m:int = &1` THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ring_mat2 a b (&64 * m) (a + &4 * e):int^2^2`; `z:complex`]
    AUTOMORPHY_FACTOR_NONZERO) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; GSYM IN_UPPER_HALFPLANE] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2; int_add_th;
              int_sub_th; int_mul_th; int_pow_th; int_of_num_th; CX_ADD;
              CX_SUB; CX_MUL; CX_DIV; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let FFUN_QUARTER_INVARIANT = prove
 (`!h:complex->A.
        (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
               ==> h(fractional_linear g z) = h z)
        ==> !g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
                  ==> h(fractional_linear g z + Cx(&1 / &4)) =
                      h(z + Cx(&1 / &4))`,
  ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0_64_QUARTER; int_of_num_th;
    IN_UPPER_HALFPLANE; IM_ADD; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The substitutions z |-> z / (1 - x z) for real x: they map the upper      *)
(* half-plane to itself and compose by addition of the parameters.           *)
(* ------------------------------------------------------------------------- *)

let FFUN_UNIPOTENT_HALFPLANE = prove
 (`!x z. z IN upper_halfplane
         ==> ~(Cx(&1) - Cx x * z = Cx(&0)) /\
             z / (Cx(&1) - Cx x * z) IN upper_halfplane`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_CX; IM_MUL_CX;
     REAL_ENTIRE];
    REWRITE_TAC[IM_COMPLEX_DIV_GT_0; CNJ_SUB; CNJ_CX; CNJ_MUL;
      COMPLEX_RING `z * (Cx(&1) - Cx x * cnj z) = z - Cx x * (z * cnj z)`] THEN
    ASM_SMT_TAC[COMPLEX_MUL_CNJ; CX_POW; CX_MUL; IM_SUB; IM_CX]]);;

let FFUN_UNIPOTENT_COMPOSE = prove
 (`!x y z. z IN upper_halfplane
           ==> (z / (Cx(&1) - Cx y * z)) /
               (Cx(&1) - Cx x * z / (Cx(&1) - Cx y * z)) =
               z / (Cx(&1) - Cx(x + y) * z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y:real`; `z:complex`] FFUN_UNIPOTENT_HALFPLANE) THEN
  MP_TAC(SPECL [`x + y:real`; `z:complex`] FFUN_UNIPOTENT_HALFPLANE) THEN
  ASM_REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The translation by 1/4 and the substitutions z |-> z / (1 - 16 l z), l an *)
(* integer, commute modulo Gamma_0(64).                                      *)
(* ------------------------------------------------------------------------- *)

let FERMAT_COMMUTATOR = prove
 (`!l z. z IN upper_halfplane
         ==> ring_mat2 (&1 + &4 * l) (--l) (-- &64 * l pow 2)
                       (&1 - &4 * l + &16 * l pow 2)
             IN congruence_subgroup_0 64 /\
             (z + Cx(&1 / &4)) /
             (Cx(&1) - Cx(&16) * Cx(real_of_int l) * (z + Cx(&1 / &4))) =
             fractional_linear
               (ring_mat2 (&1 + &4 * l) (--l) (-- &64 * l pow 2)
                          (&1 - &4 * l + &16 * l pow 2))
               (z / (Cx(&1) - Cx(&16) * Cx(real_of_int l) * z) +
                Cx(&1 / &4))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; int_divides] THEN
    CONJ_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
    EXISTS_TAC `--(l pow 2):int` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&16 * real_of_int l`; `z:complex`]
    FFUN_UNIPOTENT_HALFPLANE) THEN
  MP_TAC(SPECL [`&16 * real_of_int l`; `z + Cx(&1 / &4)`]
    FFUN_UNIPOTENT_HALFPLANE) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID] THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_add_th; int_sub_th; int_mul_th;
              int_neg_th; int_pow_th; int_of_num_th; CX_ADD; CX_SUB; CX_MUL;
              CX_NEG; CX_DIV; CX_POW; GSYM COMPLEX_MUL_ASSOC] THEN
  CONV_TAC COMPLEX_FIELD);;

let FFUN_UNIPOTENT_QUARTER = prove
 (`!(h:complex->A) l z.
        (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
               ==> h(fractional_linear g z) = h z) /\
        (!z. z IN upper_halfplane ==> h(z + Cx(&1 / &4)) = h z) /\
        z IN upper_halfplane
        ==> h((z + Cx(&1 / &4)) /
              (Cx(&1) - Cx(&16) * Cx(real_of_int l) * (z + Cx(&1 / &4)))) =
            h(z / (Cx(&1) - Cx(&16) * Cx(real_of_int l) * z))`,
  ASM_SMT_TAC[FERMAT_COMMUTATOR; FFUN_UNIPOTENT_HALFPLANE; CX_MUL;
    COMPLEX_MUL_ASSOC; IN_UPPER_HALFPLANE; IM_ADD; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The averages of CYCLIC_AVERAGE are holomorphic and of at most exponential *)
(* growth in the height when their ingredients are.                          *)
(* ------------------------------------------------------------------------- *)

let FFUN_AVERAGE_HOLOMORPHIC = prove
 (`!h u f s a.
        h holomorphic_on s /\ u holomorphic_on s /\ f holomorphic_on s /\
        (!z. z IN s ==> f z IN s) /\
        (!z. z IN s ==> ~(u z = Cx(&0)))
        ==> (\z. (h z + inv ii pow a * h(f z) +
                  inv ii pow (2 * a) * h(f(f z)) +
                  inv ii pow (3 * a) * h(f(f(f z)))) /
                 (Cx(&4) * u z pow a)) holomorphic_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k:complex->complex.
        k holomorphic_on s
        ==> (\z. k((f:complex->complex) z)) holomorphic_on s`
  (LABEL_TAC "c") THENL
   [ASM_SMT_TAC[HOLOMORPHIC_ON_COMPOSE_GEN; o_DEF];
    ALL_TAC] THEN
  USE_THEN "c" (MP_TAC o SPEC `h:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "c" (MP_TAC o SPEC
   `\z. (h:complex->complex)((f:complex->complex) z)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "c" (MP_TAC o SPEC
   `\z. (h:complex->complex)((f:complex->complex)(f z))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ;
               ARITH_EQ] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
      HOLOMORPHIC_ON_POW]]);;

let FFUN_AVERAGE_GROWTH = prove
 (`!h u f a.
        halfplane_growth h /\ halfplane_growth (\z. inv(u z)) /\
        (!k. halfplane_growth k ==> halfplane_growth (\z. k(f z)))
        ==> halfplane_growth
             (\z. (h z + inv ii pow a * h(f z) +
                   inv ii pow (2 * a) * h(f(f z)) +
                   inv ii pow (3 * a) * h(f(f(f z)))) /
                  (Cx(&4) * u z pow a))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c"))) THEN
  USE_THEN "c" (MP_TAC o SPEC `h:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "c" (MP_TAC o SPEC
   `\z. (h:complex->complex)((f:complex->complex) z)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "c" (MP_TAC o SPEC
   `\z. (h:complex->complex)((f:complex->complex)(f z))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[complex_div; COMPLEX_INV_MUL; GSYM COMPLEX_POW_INV] THEN
  MATCH_MP_TAC HALFPLANE_GROWTH_MUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC HALFPLANE_GROWTH_ADD THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[HALFPLANE_GROWTH_MUL; HALFPLANE_GROWTH_CONST];
    ASM_SIMP_TAC[HALFPLANE_GROWTH_MUL; HALFPLANE_GROWTH_CONST;
      HALFPLANE_GROWTH_POW]]);;

let FFUN_GROWTH_QUARTER = prove
 (`!k. halfplane_growth k ==> halfplane_growth (\z. k(z + Cx(&1 / &4)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:complex->complex`; `&1`; `&1 / &4`]
    HALFPLANE_GROWTH_AFFINE) THEN
  ASM_REWRITE_TAC[REAL_LT_01; COMPLEX_MUL_LID]);;

let FFUN_GROWTH_UNIPOTENT = prove
 (`!k. halfplane_growth k
       ==> halfplane_growth (\z. k(z / (Cx(&1) - Cx(&16) * z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:complex->complex`;
                 `ring_mat2 (&1) (&0) (-- &16) (&1):int^2^2`]
    HALFPLANE_GROWTH_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; FRACTIONAL_LINEAR_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; COMPLEX_MUL_LID;
    COMPLEX_ADD_RID; COMPLEX_RING `--a * z + Cx(&1) = Cx(&1) - a * z`]);;

(* ------------------------------------------------------------------------- *)
(* The first average: over z |-> z + 1/4, against s. Its parts are again     *)
(* invariant under Gamma_0(64).                                              *)
(* ------------------------------------------------------------------------- *)

let FFUN_FIRST_AVERAGE = prove
 (`!G. G holomorphic_on upper_halfplane /\
       (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
              ==> G(fractional_linear g z) = G z) /\
       halfplane_growth G
       ==> ?K. (!a. K a holomorphic_on upper_halfplane /\
                    (!g z. g IN congruence_subgroup_0 64 /\
                           z IN upper_halfplane
                           ==> K a (fractional_linear g z) = K a z) /\
                    halfplane_growth (K a) /\
                    (!z. z IN upper_halfplane
                         ==> K a (z + Cx(&1 / &4)) = K a z)) /\
               (!z. z IN upper_halfplane
                    ==> G z = vsum (0..3) (\a. fermat_s z pow a * K a z))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane ==> z + Cx(&1 / &4) IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:complex->complex`; `fermat_s`; `\z. z + Cx(&1 / &4)`;
    `upper_halfplane`] CYCLIC_AVERAGE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FERMAT_THETA_QUARTIC; FERMAT_THETA_QUARTER_SHIFT;
     COMPLEX_ADD_ASSOC; CX_ADD; FRACTIONAL_LINEAR_T;
     SL2_T_IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `K:num->complex->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d")
   (CONJUNCTS_THEN (fun th -> REWRITE_TAC[th]))) THEN
  X_GEN_TAC `a:num` THEN
  SUBGOAL_THEN `(K:num->complex->complex) a = \z. K a z` SUBST1_TAC THENL
   [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "d" (K ALL_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`G:complex->complex`; `fermat_s`; `\z. z + Cx(&1 / &4)`;
      `upper_halfplane`; `a:num`] FFUN_AVERAGE_HOLOMORPHIC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_FERMAT_THETA; FERMAT_THETA_QUARTIC;
                 HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST];
    MP_TAC(ISPEC `G:complex->complex` FFUN_QUARTER_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `\z. (G:complex->complex)(z + Cx(&1 / &4))`
      FFUN_QUARTER_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC
     `\z. (G:complex->complex)((z + Cx(&1 / &4)) + Cx(&1 / &4))`
      FFUN_QUARTER_INVARIANT) THEN
    ASM_SMT_TAC[FERMAT_THETA_INVARIANT];
    MP_TAC(ISPECL
     [`G:complex->complex`; `fermat_s`; `\z. z + Cx(&1 / &4)`; `a:num`]
      FFUN_AVERAGE_GROWTH) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FERMAT_HALFPLANE_GROWTH; FFUN_GROWTH_QUARTER]]);;

(* ------------------------------------------------------------------------- *)
(* The second average: over z |-> z / (1 - 16 z), against t, of a function   *)
(* that is invariant under Gamma_0(64) and under z |-> z + 1/4. Its parts    *)
(* keep the period 1/4.                                                      *)
(* ------------------------------------------------------------------------- *)

let FFUN_SECOND_AVERAGE = prove
 (`!K. K holomorphic_on upper_halfplane /\
       (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
              ==> K(fractional_linear g z) = K z) /\
       halfplane_growth K /\
       (!z. z IN upper_halfplane ==> K(z + Cx(&1 / &4)) = K z)
       ==> ?H. (!b. H b holomorphic_on upper_halfplane /\
                    halfplane_growth (H b) /\
                    (!z. z IN upper_halfplane
                         ==> H b (z + Cx(&1 / &4)) = H b z) /\
                    (!z. z IN upper_halfplane
                         ==> H b (z / (Cx(&1) - Cx(&16) * z)) = H b z)) /\
               (!z. z IN upper_halfplane
                    ==> K z = vsum (0..3) (\b. fermat_t z pow b * H b z))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`K:complex->complex`; `fermat_t`; `\z. z / (Cx(&1) - Cx(&16) * z)`;
    `upper_halfplane`] CYCLIC_AVERAGE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[FERMAT_THETA_LOWER_UNIPOTENT; FERMAT_THETA_QUARTIC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FFUN_UNIPOTENT_COMPOSE; FFUN_UNIPOTENT_HALFPLANE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBGOAL_THEN
     `z / (Cx(&1) - Cx(&64) * z) =
      fractional_linear (ring_mat2 (&1) (&0) (-- &64) (&1)) z`
    SUBST1_TAC THENL
     [REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_neg_th; int_of_num_th; CX_NEG;
                  COMPLEX_MUL_LID; COMPLEX_ADD_RID] THEN
      AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_RNEG;
        INT_DIVIDES_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `H:num->complex->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d")
   (CONJUNCTS_THEN (fun th -> REWRITE_TAC[th]))) THEN
  X_GEN_TAC `b:num` THEN
  SUBGOAL_THEN `(H:num->complex->complex) b = \z. H b z` SUBST1_TAC THENL
   [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "d" (K ALL_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`K:complex->complex`; `fermat_t`; `\z. z / (Cx(&1) - Cx(&16) * z)`;
      `upper_halfplane`; `b:num`] FFUN_AVERAGE_HOLOMORPHIC) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_FERMAT_THETA; FERMAT_THETA_QUARTIC;
      HOLOMORPHIC_ON_DIV; HOLOMORPHIC_ON_ID;
      HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_MUL;
      FFUN_UNIPOTENT_HALFPLANE];
    MP_TAC(ISPECL
     [`K:complex->complex`; `fermat_t`; `\z. z / (Cx(&1) - Cx(&16) * z)`;
      `b:num`] FFUN_AVERAGE_GROWTH) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FERMAT_HALFPLANE_GROWTH; FFUN_GROWTH_UNIPOTENT];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z + Cx(&1 / &4) IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID] THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FFUN_UNIPOTENT_COMPOSE; FFUN_UNIPOTENT_HALFPLANE;
                 FERMAT_THETA_QUARTER_SHIFT] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MAP_EVERY (fun l ->
      MP_TAC(CONV_RULE REAL_RAT_REDUCE_CONV (REWRITE_RULE
       [int_of_num_th; COMPLEX_MUL_ASSOC; GSYM CX_MUL]
       (ISPECL [`K:complex->complex`; l; `z:complex`]
          FFUN_UNIPOTENT_QUARTER))))
     [`&1:int`; `&2:int`; `&3:int`] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sixteen parts.                                                        *)
(* ------------------------------------------------------------------------- *)

let FERMAT_ISOTYPIC = prove
 (`!G. G holomorphic_on upper_halfplane /\
       (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
              ==> G(fractional_linear g z) = G z) /\
       halfplane_growth G
       ==> ?H. (!a b. H a b holomorphic_on upper_halfplane /\
                      halfplane_growth (H a b) /\
                      (!z. z IN upper_halfplane
                           ==> H a b (z + Cx(&1 / &4)) = H a b z) /\
                      (!z. z IN upper_halfplane
                           ==> H a b (z / (Cx(&1) - Cx(&16) * z)) =
                               H a b z)) /\
               (!z. z IN upper_halfplane
                    ==> G z = vsum (0..3) (\a. vsum (0..3)
                                (\b. fermat_s z pow a * fermat_t z pow b *
                                     H a b z)))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FFUN_FIRST_AVERAGE) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num->complex->complex`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o GEN `a:num` o MATCH_MP FFUN_SECOND_AVERAGE o
    SPEC `a:num`) THEN
  ASM_SMT_TAC[VSUM_EQ_NUMSEG;
    VSUM_COMPLEX_LMUL; FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials in a function u: the functions on a set s that are given      *)
(* there by c 0 + c 1 u + ... + c d u^d, with complex numbers c i, form a    *)
(* ring. Sums, differences and products are those of the polynomial          *)
(* functions of a complex variable (Modular/fermat_lambda.ml) composed with  *)
(* u (FFUN_POLYFUN_BINARY).                                                  *)
(* ------------------------------------------------------------------------- *)

let FFUN_POLYFUN_PAD = prove
 (`!(c:num->complex) d e.
        d <= e
        ==> ?c'. !x. vsum (0..d) (\i. c i * x pow i) =
                     vsum (0..e) (\i. c' i * x pow i)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\i. if i <= d then (c:num->complex) i else Cx(&0)` THEN
  X_GEN_TAC `x:complex` THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC);;

let FFUN_POLYFUN_HORNER = prove
 (`!(c:num->complex) d x.
        vsum (0..SUC d) (\i. c i * x pow i) =
        c 0 + x * vsum (0..d) (\i. c (i + 1) * x pow i)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [MATCH_MP VSUM_CLAUSES_LEFT (SPEC_ALL LE_0)] THEN
  REWRITE_TAC[ADD1; VSUM_OFFSET; complex_pow; COMPLEX_MUL_RID] THEN
  AP_TERM_TAC THEN SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let FFUN_POLYFUN_CONST = prove
 (`!(s:A->bool) (u:A->complex) a.
        ?d c. !z. z IN s ==> a = vsum (0..d) (\i. c i * u z pow i)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`0`; `\i:num. (a:complex)`] THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID]);;

let FFUN_POLYFUN_BINARY = prove
 (`!op. (!p q:complex->complex.
          (?n c. !x. p x = vsum (0..n) (\i. c i * x pow i)) /\
          (?n c. !x. q x = vsum (0..n) (\i. c i * x pow i))
          ==> ?n c. !x. op (p x) (q x) = vsum (0..n) (\i. c i * x pow i))
        ==> !(s:A->bool) (u:A->complex) f g.
              (?d c. !z. z IN s ==> f z = vsum (0..d) (\i. c i * u z pow i)) /\
              (?d c. !z. z IN s ==> g z = vsum (0..d) (\i. c i * u z pow i))
              ==> ?d c. !z. z IN s
                            ==> op (f z) (g z) =
                                vsum (0..d) (\i. c i * u z pow i)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d1:num` (X_CHOOSE_TAC `c1:num->complex`))
   (X_CHOOSE_THEN `d2:num` (X_CHOOSE_TAC `c2:num->complex`))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\x. vsum (0..d1) (\i. (c1:num->complex) i * x pow i)`;
    `\x. vsum (0..d2) (\i. (c2:num->complex) i * x pow i)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN ASM_SIMP_TAC[]);;

let FFUN_POLYFUN_ADD = prove
 (`!(s:A->bool) (u:A->complex) f g.
        (?d c. !z. z IN s ==> f z = vsum (0..d) (\i. c i * u z pow i)) /\
        (?d c. !z. z IN s ==> g z = vsum (0..d) (\i. c i * u z pow i))
        ==> ?d c. !z. z IN s
                      ==> f z + g z = vsum (0..d) (\i. c i * u z pow i)`,
  MATCH_ACCEPT_TAC(MATCH_MP FFUN_POLYFUN_BINARY FLAM_POLY_ADD));;

let FFUN_POLYFUN_LMUL = prove
 (`!(s:A->bool) (u:A->complex) a f.
        (?d c. !z. z IN s ==> f z = vsum (0..d) (\i. c i * u z pow i))
        ==> ?d c. !z. z IN s
                      ==> a * f z = vsum (0..d) (\i. c i * u z pow i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_TAC `c:num->complex`)) THEN
  MAP_EVERY EXISTS_TAC [`d:num`; `\i. a * (c:num->complex) i`] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_MUL_ASSOC]);;

let FFUN_POLYFUN_MUL = prove
 (`!(s:A->bool) (u:A->complex) f g.
        (?d c. !z. z IN s ==> f z = vsum (0..d) (\i. c i * u z pow i)) /\
        (?d c. !z. z IN s ==> g z = vsum (0..d) (\i. c i * u z pow i))
        ==> ?d c. !z. z IN s
                      ==> f z * g z = vsum (0..d) (\i. c i * u z pow i)`,
  MATCH_ACCEPT_TAC(MATCH_MP FFUN_POLYFUN_BINARY FLAM_POLY_MUL));;

let FFUN_POLYFUN_SUB = prove
 (`!(s:A->bool) (u:A->complex) f g.
        (?d c. !z. z IN s ==> f z = vsum (0..d) (\i. c i * u z pow i)) /\
        (?d c. !z. z IN s ==> g z = vsum (0..d) (\i. c i * u z pow i))
        ==> ?d c. !z. z IN s
                      ==> f z - g z = vsum (0..d) (\i. c i * u z pow i)`,
  MATCH_ACCEPT_TAC(MATCH_MP FFUN_POLYFUN_BINARY FLAM_POLY_SUB));;

let FFUN_POLYFUN_POW = prove
 (`!(s:A->bool) (u:A->complex) f n.
        (?d c. !z. z IN s ==> f z = vsum (0..d) (\i. c i * u z pow i))
        ==> ?d c. !z. z IN s
                      ==> f z pow n = vsum (0..d) (\i. c i * u z pow i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow; FFUN_POLYFUN_CONST] THEN
  MATCH_MP_TAC FFUN_POLYFUN_MUL THEN ASM_REWRITE_TAC[]);;

let FFUN_POLYFUN_VSUM = prove
 (`!(s:A->bool) (u:A->complex) (f:B->A->complex) k.
        FINITE k /\
        (!j. j IN k
             ==> ?d c. !z. z IN s
                           ==> f j z = vsum (0..d) (\i. c i * u z pow i))
        ==> ?d c. !z. z IN s
                      ==> vsum k (\j. f j z) =
                          vsum (0..d) (\i. c i * u z pow i)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; FFUN_POLYFUN_CONST;
    FFUN_POLYFUN_ADD]);;

let FFUN_POLYFUN_UNIFORM = prove
 (`!(s:A->bool) (u:A->complex) (f:num->A->complex) n.
        (!a. a <= n
             ==> ?d c. !z. z IN s
                           ==> f a z = vsum (0..d) (\i. c i * u z pow i))
        ==> ?d c. !a z. a <= n /\ z IN s
                        ==> f a z = vsum (0..d) (\i. c a i * u z pow i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->num`
   (X_CHOOSE_TAC `c:num->num->complex`)) THEN
  MP_TAC(ISPECL [`d:num->num`; `{a:num | a <= n}`]
    UPPER_BOUND_FINITE_SET) THEN
  REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. ?b. a <= n
            ==> !x. vsum (0..d a) (\i. (c:num->num->complex) a i * x pow i) =
                    vsum (0..m) (\i. b i * x pow i)`
  MP_TAC THENL
   [X_GEN_TAC `a:num` THEN ASM_CASES_TAC `a:num <= n` THEN
    ASM_SIMP_TAC[FFUN_POLYFUN_PAD];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function that is invariant under z |-> z + 1/4 and z |-> z / (1 - 16 z) *)
(* is, after multiplication by (s t)^(4 k) for any large k, a polynomial in  *)
(* 1 - t: it is one in s^4 = 1 - t^4 for some k, and (s t)^4 is one too.     *)
(* ------------------------------------------------------------------------- *)

let FFUN_POLYFUN_FERMAT_T = prove
 (`?d c. !z. z IN upper_halfplane
             ==> fermat_t z =
                 vsum (0..d) (\i. c i * (Cx(&1) - fermat_t z) pow i)`,
  MAP_EVERY EXISTS_TAC [`1`; `\i. if i = 0 then Cx(&1) else --Cx(&1)`] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  REWRITE_TAC[ARITH_EQ] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let FFUN_LAMBDA_LINE_POLYFUN = prove
 (`!H. H holomorphic_on upper_halfplane /\ halfplane_growth H /\
       (!z. z IN upper_halfplane ==> H(z + Cx(&1 / &4)) = H z) /\
       (!z. z IN upper_halfplane
            ==> H(z / (Cx(&1) - Cx(&16) * z)) = H z)
       ==> ?k0. !k. k0 <= k
                    ==> ?d c. !z. z IN upper_halfplane
                                  ==> (fermat_s z * fermat_t z) pow (4 * k) *
                                      H z =
                                      vsum (0..d)
                                       (\i. c i *
                                            (Cx(&1) - fermat_t z) pow i)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FERMAT_LAMBDA_LINE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k0:num`; `n:num`; `c:num->complex`] THEN
  DISCH_TAC THEN EXISTS_TAC `k0:num` THEN X_GEN_TAC `k:num` THEN
  GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
  SUBGOAL_THEN
   `?d b. !z. z IN upper_halfplane
              ==> ((Cx(&1) - fermat_t z pow 4) * fermat_t z pow 4) pow e *
                  vsum (0..n)
                       (\i. c i * (Cx(&1) - fermat_t z pow 4) pow i) =
                  vsum (0..d) (\i. b i * (Cx(&1) - fermat_t z) pow i)`
  MP_TAC THENL
   [MATCH_MP_TAC FFUN_POLYFUN_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC FFUN_POLYFUN_POW THEN
      MATCH_MP_TAC FFUN_POLYFUN_MUL THEN CONJ_TAC;
      MATCH_MP_TAC FFUN_POLYFUN_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC FFUN_POLYFUN_LMUL THEN
      MATCH_MP_TAC FFUN_POLYFUN_POW] THEN
    ASM_SIMP_TAC[FFUN_POLYFUN_SUB; FFUN_POLYFUN_CONST; FFUN_POLYFUN_POW;
      FFUN_POLYFUN_FERMAT_T];
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    MP_TAC(SPEC_ALL FERMAT_THETA_QUARTIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP (COMPLEX_RING
     `s + t = Cx(&1) ==> Cx(&1) - t = s`) o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_POW_POW; GSYM COMPLEX_POW_MUL; LEFT_ADD_DISTRIB;
                COMPLEX_POW_ADD] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* The normal form.                                                          *)
(* ------------------------------------------------------------------------- *)

let FERMAT_FUNCTIONS_NORMAL_FORM = prove
 (`!G. G holomorphic_on upper_halfplane /\
       (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
              ==> G(fractional_linear g z) = G z) /\
       halfplane_growth G
       ==> ?k d c.
             !z. z IN upper_halfplane
                 ==> (fermat_s z * fermat_t z) pow (4 * k) * G z =
                     vsum (0..3) (\a. fermat_s z pow a *
                        vsum (0..d)
                          (\i. c a i * (Cx(&1) - fermat_t z) pow i))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FERMAT_ISOTYPIC) THEN
  DISCH_THEN(X_CHOOSE_THEN `H:num->num->complex->complex`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o GEN `a:num` o GEN `b:num` o
    MATCH_MP FFUN_LAMBDA_LINE_POLYFUN o SPECL [`a:num`; `b:num`]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `k0:num->num->num`) THEN
  MP_TAC(ISPECL
   [`\(a:num,b:num). (k0:num->num->num) a b`; `(0..3) CROSS (0..3)`]
   UPPER_BOUND_FINITE_SET) THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FORALL_PAIR_THM; IN_CROSS;
           IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`upper_halfplane`; `\z. Cx(&1) - fermat_t z`;
    `\a z. vsum (0..3)
            (\b. fermat_t z pow b *
                 (fermat_s z * fermat_t z) pow (4 * k) *
                 (H:num->num->complex->complex) a b z)`;
    `3`] FFUN_POLYFUN_UNIFORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC FFUN_POLYFUN_VSUM THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; FFUN_POLYFUN_MUL;
      FFUN_POLYFUN_POW; FFUN_POLYFUN_FERMAT_T];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->num->complex` THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..3)
       (\a. fermat_s z pow a *
            vsum (0..3)
             (\b. fermat_t z pow b *
                  (fermat_s z * fermat_t z) pow (4 * k) *
                  (H:num->num->complex->complex) a b z))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_MUL_AC];
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN ASM_SIMP_TAC[th]]));;
