(* ========================================================================= *)
(* The action of the modular group on the upper half-plane: the maps         *)
(* fractional_linear g, the fundamental domain, its equivalent points and    *)
(* its images, and the Cayley transform.                                     *)
(*                                                                           *)
(* Throughout, g z stands for fractional_linear g z with g in                *)
(* group_carrier modular_group, I is ring_matrix_1 integer_ring and -I is    *)
(* ring_mat2 (-- &1) (&0) (&0) (-- &1). The point rho is written out as      *)
(* Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2); by MODULAR_RHO it is a root of  *)
(* z^2 + z + 1 = 0.                                                          *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR_MODULAR,                       *)
(*     HOLOMORPHIC_ON_FRACTIONAL_LINEAR_MODULAR: each g is holomorphic on    *)
(*     the upper half-plane, with derivative 1 / (c z + d)^2.                *)
(*   MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT (Serre, A Course in Arithmetic,   *)
(*     VII.1, Theorem 1): if z and g z lie in modular_fundamental_domain and *)
(*     g is not I or -I, then Re z = -1/2 and g z = z + 1, or Re z = 1/2 and *)
(*     g z = z - 1, or |z| = 1 and g z = -1/z, or z is rho or rho + 1 and    *)
(*     g z = z. A consequence: MODULAR_FUNDAMENTAL_DOMAIN_INTERIOR.          *)
(*   MODULAR_GROUP_UPPER_TRIANGULAR, IM_FRACTIONAL_LINEAR_MODULAR_LE_INV:    *)
(*     the g with c = 0 are plus or minus the translation matrices, and      *)
(*     Im(g z) <= 1 / Im z for the others.                                   *)
(*   FRACTIONAL_LINEAR_INJECTIVE,                                            *)
(*     LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE,                          *)
(*     NEGLIGIBLE_FRACTIONAL_LINEAR_IMAGE: every integer matrix of nonzero   *)
(*     determinant acts injectively on the upper half-plane, and the images  *)
(*     of its measurable and of its negligible subsets are measurable and    *)
(*     negligible.                                                           *)
(*   INTERIOR_MODULAR_FUNDAMENTAL_DOMAIN,                                    *)
(*     FRONTIER_MODULAR_FUNDAMENTAL_DOMAIN,                                  *)
(*     NEGLIGIBLE_FRONTIER_MODULAR_FUNDAMENTAL_DOMAIN: the interior of the   *)
(*     fundamental domain is given by the strict inequalities, and its       *)
(*     frontier is negligible.                                               *)
(*   NEGLIGIBLE_UNIONS_MODULAR_IMAGES_FRONTIER,                              *)
(*     MODULAR_FUNDAMENTAL_DOMAIN_IMAGES: the translates of the frontier of  *)
(*     the fundamental domain form a negligible set, and a point z of the    *)
(*     upper half-plane outside it lies in the image of the fundamental      *)
(*     domain under exactly two g, a matrix h and its negative.              *)
(*   CAYLEY_DISC_IN_UPPER_HALFPLANE, CAYLEY_UPPER_HALFPLANE_IN_DISC: the     *)
(*     Cayley transform: for z0 in the upper half-plane,                     *)
(*     t |-> (z0 - cnj z0 t) / (1 - t) maps the unit disc into the upper     *)
(*     half-plane, and z |-> (z - z0) / (z - cnj z0) maps the upper          *)
(*     half-plane into the unit disc and is inverse to it.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 96 theorems of this file are kept.  *)

needs "Modular/modular_group.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The matrix -I, and differences, derivatives and inverses of the maps      *)
(* fractional_linear g: each element of the modular group gives a            *)
(* holomorphic map of the upper half-plane, with derivative                  *)
(* 1 / (c z + d)^2.                                                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_NEG_1_NE = prove
 (`~(ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2 =
     ring_matrix_1 integer_ring)`,
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_EQ] THEN INT_ARITH_TAC);;

let FRACTIONAL_LINEAR_NEG_1 = prove
 (`!z. fractional_linear (ring_mat2 (-- &1) (&0) (&0) (-- &1)) z = z`,
  ASM_SMT_TAC[FRACTIONAL_LINEAR_NEG; INTEGER_MATRIX_1_MAT2;
    FRACTIONAL_LINEAR_ID]);;

let FRACTIONAL_LINEAR_SUB = prove
 (`!g z w.
        ~(automorphy_factor g z = Cx(&0)) /\
        ~(automorphy_factor g w = Cx(&0))
        ==> fractional_linear g z - fractional_linear g w =
            Cx(real_of_int(ring_matrix_det integer_ring g)) * (z - w) /
            (automorphy_factor g z * automorphy_factor g w)`,
  REWRITE_TAC[FORALL_RING_MAT2; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
    INTEGER_MATRIX_DET_MAT2; int_sub_th; int_mul_th; CX_SUB; CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR = prove
 (`!g z. ~(automorphy_factor g z = Cx(&0))
         ==> (fractional_linear g has_complex_derivative
              Cx(real_of_int(ring_matrix_det integer_ring g)) /
              automorphy_factor g z pow 2) (at z)`,
  REWRITE_TAC[FORALL_RING_MAT2; AUTOMORPHY_FACTOR_MAT2;
              INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2] THEN COMPLEX_DIFF_TAC THEN
  ASM_REWRITE_TAC[int_sub_th; int_mul_th; CX_SUB; CX_MUL] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR_MODULAR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> (fractional_linear g has_complex_derivative
              inv(automorphy_factor g z pow 2)) (at z)`,
  ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR;
    AUTOMORPHY_FACTOR_NONZERO_MODULAR; IN_MODULAR_GROUP; complex_div;
      COMPLEX_MUL_LID]);;

let HOLOMORPHIC_ON_FRACTIONAL_LINEAR_MODULAR = prove
 (`!g. g IN group_carrier modular_group
       ==> (fractional_linear g) holomorphic_on upper_halfplane`,
  ASM_SMT_TAC[IN_MODULAR_GROUP; HOLOMORPHIC_ON_FRACTIONAL_LINEAR]);;

let AUTOMORPHY_FACTOR_MODULAR_INV = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> automorphy_factor (group_inv modular_group g)
                               (fractional_linear g z) =
             inv(automorphy_factor g z)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `x * y = Cx(&1) ==> x = inv y`) THEN
  ASM_SMT_TAC[AUTOMORPHY_FACTOR_MUL; AUTOMORPHY_FACTOR_NONZERO_MODULAR;
    MODULAR_GROUP_MUL; GROUP_MUL_LINV; MODULAR_GROUP_ID;
      AUTOMORPHY_FACTOR_ID]);;

(* ------------------------------------------------------------------------- *)
(* The points rho = -1/2 + i sqrt(3)/2 and rho + 1: their real and           *)
(* imaginary parts, their norm 1, and rho^2 + rho + 1 = 0.                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_RHO = prove
 (`Re(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) = --(&1 / &2) /\
   Im(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) = sqrt(&3) / &2 /\
   norm(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) = &1 /\
   (Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) pow 2 +
   (Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) + Cx(&1) = Cx(&0)`,
  SUBGOAL_THEN `sqrt(&3) pow 2 = &3` ASSUME_TAC THENL
   [SIMP_TAC[SQRT_POW_2; REAL_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ abs x = abs(&1) ==> x = &1`) THEN
    REWRITE_TAC[NORM_POS_LE; REAL_EQ_SQUARE_ABS; COMPLEX_SQNORM; RE_ADD; RE_CX;
      RE_MUL_II; IM_CX; IM_ADD; IM_MUL_II] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    FIRST_X_ASSUM(MP_TAC o AP_TERM `Cx`) THEN
    REWRITE_TAC[CX_POW; CX_NEG; CX_DIV] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD]);;

let MODULAR_RHO_TRANSLATE = prove
 (`Re((Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) + Cx(&1)) = &1 / &2 /\
   Im((Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) + Cx(&1)) =
   sqrt(&3) / &2 /\
   norm((Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) + Cx(&1)) = &1`,
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; MODULAR_RHO] THEN
  REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ abs x = abs(&1) ==> x = &1`) THEN
  REWRITE_TAC[NORM_POS_LE; REAL_EQ_SQUARE_ABS; COMPLEX_SQNORM; RE_ADD; IM_ADD;
    RE_CX; IM_CX; MODULAR_RHO] THEN
  MP_TAC(SPEC `&3` SQRT_POW_2) THEN CONV_TAC REAL_FIELD);;

let MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_STRIP = prove
 (`!x n. abs x <= &1 / &2 /\ abs(x + real_of_int n) <= &1 / &2
         ==> n = &0 \/
             n = &1 /\ x = --(&1 / &2) \/
             n = -- &1 /\ x = &1 / &2`,
  ASM_SMT_TAC[]);;

let MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_Q = prove
 (`!c d:int.
        real_of_int c pow 2 + real_of_int c * real_of_int d +
        real_of_int d pow 2 = &1 <=>
        c pow 2 + c * d + d pow 2 = &1`,
  REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_pow_th; int_of_num_th]);;

let MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_CASES = prove
 (`!p q c d:int.
        &0 < c /\ ~(p /\ q) /\
        (p \/ c pow 2 + c * d + d pow 2 = &1) /\
        (q \/ c pow 2 + c * --d + (--d) pow 2 = &1)
        ==> d = &0 /\ c = &1 \/
            p /\ c = &1 /\ d = &1 \/
            q /\ c = &1 /\ d = -- &1`,
  ASM_SMT_TAC[INT_QUADRATIC_FORM_EQ_1]);;

let MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_CORE = prove
 (`!a b c d z.
        a * d - b * c = &1 /\ (&0 < c \/ c = &0 /\ &0 < d) /\
        z IN modular_fundamental_domain /\
        fractional_linear (ring_mat2 a b c d) z IN
        modular_fundamental_domain /\
        norm(automorphy_factor (ring_mat2 a b c d) z) <= &1
        ==> a = &1 /\ b = &0 /\ c = &0 /\ d = &1 \/
            Re z = --(&1 / &2) /\
            fractional_linear (ring_mat2 a b c d) z = z + Cx(&1) \/
            Re z = &1 / &2 /\
            fractional_linear (ring_mat2 a b c d) z = z - Cx(&1) \/
            norm z = &1 /\
            fractional_linear (ring_mat2 a b c d) z = --inv z \/
            norm z = &1 /\ abs(Re z) = &1 / &2 /\
            fractional_linear (ring_mat2 a b c d) z = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  STRIP_TAC THENL
   [ALL_TAC;
    UNDISCH_THEN `c:int = &0` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `a:int = &1 /\ d:int = &1`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL
     [ASM_SMT_TAC[INT_MUL_EQ_1];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FRACTIONAL_LINEAR_TRANSLATION]) THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION] THEN
    MP_TAC(SPECL [`Re z`; `b:int`]
      MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_STRIP) THEN ANTS_TAC THENL
     [UNDISCH_TAC `abs(Re(z + Cx(real_of_int b))) <= &1 / &2` THEN
      ASM_REWRITE_TAC[RE_ADD; RE_CX];
      ALL_TAC] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN CONV_TAC COMPLEX_RING] THEN
  SUBGOAL_THEN
   `&1 <= real_of_int c /\
    &1 <= real_of_int c pow 2 + real_of_int c * real_of_int d +
          real_of_int d pow 2 /\
    &1 <= real_of_int c pow 2 + real_of_int c * --real_of_int d +
          (--real_of_int d) pow 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_neg_th; GSYM int_pow_th; GSYM int_mul_th;
                GSYM int_add_th; GSYM int_of_num_th; GSYM int_le] THEN
    ASM_SMT_TAC[INT_QUADRATIC_FORM_GE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Re z pow 2 + Im z pow 2 = &1 /\
    (Re z = --(&1 / &2) \/
     real_of_int c pow 2 + real_of_int c * real_of_int d +
     real_of_int d pow 2 = &1) /\
    (Re z = &1 / &2 \/
     real_of_int c pow 2 + real_of_int c * --real_of_int d +
     (--real_of_int d) pow 2 = &1)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `&1 <= Re z pow 2 + Im z pow 2 /\
      (real_of_int c * Re z + real_of_int d) pow 2 +
      (real_of_int c * Im z) pow 2 <= &1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_SQNORM;
                  GSYM NORM_AUTOMORPHY_FACTOR_POW_2] THEN
      ASM_SMT_TAC[REAL_POW_LE_1; REAL_POW_1_LE; NORM_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_of_int c pow 2 * (Re z pow 2 + Im z pow 2 - &1) = &0 /\
      (&1 + &2 * Re z) *
      (real_of_int c pow 2 + real_of_int c * real_of_int d +
       real_of_int d pow 2 - &1) = &0 /\
      (&1 - &2 * Re z) *
      (real_of_int c pow 2 + real_of_int c * --real_of_int d +
       (--real_of_int d) pow 2 - &1) = &0`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[GSYM int_neg_th; MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_Q]
    THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Re z = --(&1 / &2)`; `Re z = &1 / &2`; `c:int`; `d:int`]
    MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_CASES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `norm(z:complex) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ abs x = abs(&1) ==> x = &1`) THEN
    ASM_REWRITE_TAC[NORM_POS_LE; REAL_EQ_SQUARE_ABS; COMPLEX_SQNORM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `z:complex` (CONJUNCT1 COMPLEX_ADD_CNJ)) THEN
  MP_TAC(CONJUNCT2(SPEC_ALL COMPLEX_MUL_CNJ)) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ONE] THEN
  SUBGOAL_THEN `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))`
  MP_TAC THENL
   [ASM_SMT_TAC[AUTOMORPHY_FACTOR_NONZERO; INTEGER_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2] THEN
  UNDISCH_TAC
   `abs(Re(fractional_linear (ring_mat2 a b c d) z)) <= &1 / &2` THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2] THEN
  SPEC_TAC(`cnj z`,`w:complex`) THEN GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "re") THEN REPLICATE_TAC 3 DISCH_TAC THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `c:int = &1 /\ real_of_int d * (&2 * Re z + real_of_int d) = &0`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "d"))
    THENL
     [STRIP_ASSUME_TAC th THEN
      ASM_REWRITE_TAC[int_of_num_th; int_neg_th] THEN REAL_ARITH_TAC;
      ALL_TAC]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP (INT_ARITH
   `a * d - b * &1:int = &1 ==> b = a * d - &1`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [int_of_num_th; int_sub_th; int_mul_th; COMPLEX_MUL_LID]) THEN
  REWRITE_TAC[int_of_num_th; int_sub_th; int_mul_th; COMPLEX_MUL_LID;
              INT_OF_NUM_EQ; ARITH_EQ] THEN
  SUBGOAL_THEN
   `(Cx(real_of_int a) * z + Cx(real_of_int a * real_of_int d - &1)) /
    (z + Cx(real_of_int d)) =
    z + Cx(real_of_int a - real_of_int d - &2 * Re z) /\
    --inv z = z - Cx(&2 * Re z)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
  THENL
   [USE_THEN "d" (MP_TAC o AP_TERM `Cx`) THEN
    MAP_EVERY UNDISCH_TAC
     [`z * w = Cx(&1)`; `z + w = Cx(&2 * Re z)`;
      `~(z + Cx(real_of_int d) = Cx(&0))`] THEN
    REWRITE_TAC[CX_SUB; CX_MUL; CX_ADD] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`--Re z`; `a - d:int`]
    MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_STRIP) THEN
  REMOVE_THEN "re" MP_TAC THEN
  ASM_REWRITE_TAC[int_eq; int_sub_th; int_of_num_th; int_neg_th; COMPLEX_EQ;
    RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
  ASM_REAL_ARITH_TAC);;

let MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_HALF = prove
 (`!g z. g IN group_carrier modular_group /\
         z IN modular_fundamental_domain /\
         fractional_linear g z IN modular_fundamental_domain /\
         norm(automorphy_factor g z) <= &1
         ==> g = ring_matrix_1 integer_ring \/
             g = ring_mat2 (-- &1) (&0) (&0) (-- &1) \/
             Re z = --(&1 / &2) /\ fractional_linear g z = z + Cx(&1) \/
             Re z = &1 / &2 /\ fractional_linear g z = z - Cx(&1) \/
             norm z = &1 /\ fractional_linear g z = --inv z \/
             norm z = &1 /\ abs(Re z) = &1 / &2 /\
             fractional_linear g z = z`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_1_MAT2;
              RING_MAT2_EQ] THEN
  ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_CORE;
    FRACTIONAL_LINEAR_NEG; AUTOMORPHY_FACTOR_NEG; NORM_NEG; INT_NEG_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Equivalent points of the fundamental domain (Serre, A Course in           *)
(* Arithmetic, VII.1, Theorem 1). If z and g z both lie in the domain and    *)
(* Im(g z) >= Im z, that is |c z + d| <= 1, then |c z + d|^2 - 1 is a sum of *)
(* three nonnegative terms, which forces c = 0 or |z| = 1 and (c,d) =        *)
(* +-(1,0), or z = rho and (c,d) = +-(1,1), or z = rho + 1 and (c,d) =       *)
(* +-(1,-1); the general case follows by passing to the inverse of g.        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT = prove
 (`!g z. g IN group_carrier modular_group /\
         z IN modular_fundamental_domain /\
         fractional_linear g z IN modular_fundamental_domain /\
         ~(g = ring_matrix_1 integer_ring) /\
         ~(g = ring_mat2 (-- &1) (&0) (&0) (-- &1))
         ==> Re z = --(&1 / &2) /\ fractional_linear g z = z + Cx(&1) \/
             Re z = &1 / &2 /\ fractional_linear g z = z - Cx(&1) \/
             norm z = &1 /\ fractional_linear g z = --inv z \/
             (z = Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2) \/
              z = (Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) + Cx(&1)) /\
             fractional_linear g z = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `Re z = --(&1 / &2) /\ fractional_linear g z = z + Cx(&1) \/
    Re z = &1 / &2 /\ fractional_linear g z = z - Cx(&1) \/
    norm z = &1 /\ fractional_linear g z = --inv z \/
    norm z = &1 /\ abs(Re z) = &1 / &2 /\ fractional_linear g z = z`
  MP_TAC THENL
   [ASM_CASES_TAC `norm(automorphy_factor g z) <= &1` THENL
     [MP_TAC(SPEC_ALL MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_HALF) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`group_inv modular_group (g:int^2^2)`;
                  `fractional_linear g z`]
                    MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT_LEMMA_HALF) THEN
    ASM_SIMP_TAC[GROUP_INV; FRACTIONAL_LINEAR_MODULAR_INV;
                 AUTOMORPHY_FACTOR_MODULAR_INV; COMPLEX_NORM_INV] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`modular_group`; `g:int^2^2`] GROUP_INV_INV) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `w = fractional_linear g z` THEN
    DISCH_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
     [ASM_SMT_TAC[MODULAR_GROUP_ID; GROUP_INV_ID];
      ASM_SMT_TAC[MODULAR_GROUP];
      STRIP_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[RE_ADD; RE_CX] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; CONV_TAC COMPLEX_RING];
      STRIP_TAC THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; CONV_TAC COMPLEX_RING];
      STRIP_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
       [ASM_SMT_TAC[COMPLEX_NORM_CX];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_INV; REAL_INV_1] THEN
      UNDISCH_TAC `~(w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      STRIP_TAC THEN REPEAT DISJ2_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(s ==> s') ==> p \/ q \/ r \/ s ==> p \/ q \/ r \/ s'`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `z IN modular_fundamental_domain` THEN
  REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Im z = sqrt(&3) / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `sqrt(&3) = &2 * y ==> y = sqrt(&3) / &2`) THEN
    ASM_SMT_TAC[SQRT_UNIQUE; COMPLEX_SQNORM; REAL_POW2_ABS];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; MODULAR_RHO] THEN
  ASM_REAL_ARITH_TAC);;

let MODULAR_FUNDAMENTAL_DOMAIN_INTERIOR = prove
 (`!g z. g IN group_carrier modular_group /\
         &0 < Im z /\ abs(Re z) < &1 / &2 /\ &1 < norm z /\
         fractional_linear g z IN modular_fundamental_domain
         ==> g = ring_matrix_1 integer_ring \/
             g = ring_mat2 (-- &1) (&0) (&0) (-- &1)`,
  ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_EQUIVALENT;
    IN_MODULAR_FUNDAMENTAL_DOMAIN; MODULAR_RHO; MODULAR_RHO_TRANSLATE]);;

(* ------------------------------------------------------------------------- *)
(* The neighbourhood Im z > 1 of the cusp: the matrices with c = 0 are plus  *)
(* or minus the translations, and Im(g z) <= 1 / Im z for the others.        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_UPPER_TRIANGULAR = prove
 (`!g. g IN group_carrier modular_group /\ g$2$1 = &0 <=>
       ?n. g = ring_mat2 (&1) n (&0) (&1) \/
           g = ring_mat2 (-- &1) n (&0) (-- &1)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
              RING_MAT2_EQ] THEN
  ASM_SMT_TAC[INT_MUL_EQ_1]);;

let IM_FRACTIONAL_LINEAR_MODULAR_LE_INV = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane /\
         ~(g$2$1 = &0)
         ==> Im(fractional_linear g z) <= inv(Im z)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
              IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IM_FRACTIONAL_LINEAR_MODULAR; IN_MODULAR_GROUP_MAT2;
    NORM_AUTOMORPHY_FACTOR_POW_2] THEN
  SUBGOAL_THEN `&1 <= real_of_int c pow 2` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    MP_TAC(INT_ARITH `~(c:int = &0) ==> &1 <= abs c`) THEN
    ASM_REWRITE_TAC[int_le; int_abs_th; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Im z pow 2 <=
    (real_of_int c * Re z + real_of_int d) pow 2 +
    (real_of_int c * Im z) pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC(REAL_ARITH
     `&0 <= x /\ &1 * y <= c * y ==> y <= x + c * y`) THEN
    ASM_SMT_TAC[REAL_LE_POW_2; REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im z pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (real_of_int c * Re z + real_of_int d) pow 2 +
         (real_of_int c * Im z) pow 2`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `inv(Im z) * Im z pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < Im z` THEN
    CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_INV; REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* For z0 in the upper half-plane, |z - z0| < |z - cnj z0| if and only if    *)
(* z is in the upper half-plane.                                             *)
(* ------------------------------------------------------------------------- *)

let UPPER_HALFPLANE_DIST_CNJ = prove
 (`!z0 z. &0 < Im z0
          ==> (norm(z - z0) < norm(z - cnj z0) <=> &0 < Im z)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [GSYM REAL_ABS_NORM] THEN
  REWRITE_TAC[REAL_LT_SQUARE_ABS; COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CNJ;
              IM_CNJ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(&0 < x * y <=> &0 < x)
    ==> (a + (x - y) pow 2 < a + (x - --y) pow 2 <=> &0 < x)`) THEN
  ASM_SIMP_TAC[REAL_LT_MUL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Fractional linear maps of nonzero determinant are injective and           *)
(* differentiable on the upper half-plane; images of measurable and of       *)
(* negligible sets.                                                          *)
(* ------------------------------------------------------------------------- *)

let FRACTIONAL_LINEAR_INJECTIVE = prove
 (`!g z w.
        ~(ring_matrix_det integer_ring g = &0) /\
        z IN upper_halfplane /\ w IN upper_halfplane /\
        fractional_linear g z = fractional_linear g w
        ==> z = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) = Cx(&0)) /\
    ~(automorphy_factor g z = Cx(&0)) /\
    ~(automorphy_factor g w = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO; CX_INJ; REAL_OF_INT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FRACTIONAL_LINEAR_SUB) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD);;

let FRACTIONAL_LINEAR_DIFFERENTIABLE_ON = prove
 (`!g s. ~(ring_matrix_det integer_ring g = &0) /\ s SUBSET upper_halfplane
         ==> fractional_linear g differentiable_on s`,
  ASM_SMT_TAC[differentiable_on; DIFFERENTIABLE_AT_WITHIN;
    COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE; complex_differentiable;
    HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR; AUTOMORPHY_FACTOR_NONZERO;
    IN_UPPER_HALFPLANE]);;

let LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE = prove
 (`!g s. ~(ring_matrix_det integer_ring g = &0) /\
         s SUBSET upper_halfplane /\ lebesgue_measurable s
         ==> lebesgue_measurable(IMAGE (fractional_linear g) s)`,
  ASM_SMT_TAC[LEBESGUE_MEASURABLE_DIFFERENTIABLE_IMAGE;
    FRACTIONAL_LINEAR_DIFFERENTIABLE_ON]);;

let NEGLIGIBLE_FRACTIONAL_LINEAR_IMAGE = prove
 (`!g s. ~(ring_matrix_det integer_ring g = &0) /\
         s SUBSET upper_halfplane /\ negligible s
         ==> negligible(IMAGE (fractional_linear g) s)`,
  ASM_SMT_TAC[NEGLIGIBLE_DIFFERENTIABLE_IMAGE_NEGLIGIBLE;
    FRACTIONAL_LINEAR_DIFFERENTIABLE_ON]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental domain is measurable; its interior and its frontier.      *)
(* ------------------------------------------------------------------------- *)

let LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`lebesgue_measurable modular_fundamental_domain`,
  SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_MODULAR_FUNDAMENTAL_DOMAIN]);;

let INTERIOR_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`interior modular_fundamental_domain =
   {z | &0 < Im z /\ abs(Re z) < &1 / &2 /\ &1 < norm z}`,
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [MODULAR_FUNDAMENTAL_DOMAIN_HALFSPACES] THEN
  SIMP_TAC[INTERIOR_INTER; INTERIOR_COMPLEMENT; RE_DEF; IM_DEF;
    INTERIOR_HALFSPACE_COMPONENT_LE; INTERIOR_HALFSPACE_COMPONENT_GE;
    CLOSURE_BALL; REAL_LT_01] THEN
  REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; EXTENSION; IN_INTER; IN_ELIM_THM;
    IN_DIFF; IN_UNIV; IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
  X_GEN_TAC `z:complex` THEN
  MP_TAC(SPEC_ALL MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2) THEN
  MP_TAC(SPECL [`2`; `Im z`; `&1 / &2`] REAL_POW_LE2) THEN
  ASM_SMT_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN]);;

let FRONTIER_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`frontier modular_fundamental_domain =
   {z | z IN modular_fundamental_domain /\
        (abs(Re z) = &1 / &2 \/ norm z = &1)}`,
  REWRITE_TAC[frontier; INTERIOR_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  ASM_SMT_TAC[CLOSURE_CLOSED; CLOSED_MODULAR_FUNDAMENTAL_DOMAIN;
    IN_MODULAR_FUNDAMENTAL_DOMAIN]);;

let NEGLIGIBLE_FRONTIER_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`negligible(frontier modular_fundamental_domain)`,
  MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `{z:complex | z$1 = &1 / &2} UNION {z:complex | z$1 = --(&1 / &2)} UNION
    sphere(vec 0,&1)` THEN
  REWRITE_TAC[NEGLIGIBLE_UNION_EQ; NEGLIGIBLE_SPHERE;
    NEGLIGIBLE_STANDARD_HYPERPLANE; FRONTIER_MODULAR_FUNDAMENTAL_DOMAIN;
    SUBSET; IN_ELIM_THM; IN_UNION; IN_SPHERE_0; GSYM RE_DEF] THEN
  GEN_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The translates of the frontier of the fundamental domain form a           *)
(* negligible set, and a point of the upper half-plane outside it lies in    *)
(* the images of the fundamental domain under exactly two matrices, h and    *)
(* -h.                                                                       *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_MODULAR_GROUP = prove
 (`COUNTABLE(group_carrier modular_group)`,
  ASM_SMT_TAC[FINITELY_GENERATED_IMP_COUNTABLE_GROUP; finitely_generated_group;
    MODULAR_GROUP_GENERATED; FINITE_INSERT; FINITE_EMPTY]);;

let NEGLIGIBLE_UNIONS_MODULAR_IMAGES = prove
 (`!s. negligible s /\ s SUBSET upper_halfplane
       ==> negligible
            (UNIONS {IMAGE (fractional_linear g) s |
                     g IN group_carrier modular_group})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NEGLIGIBLE_COUNTABLE_UNIONS_GEN THEN
  REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[COUNTABLE_IMAGE; COUNTABLE_MODULAR_GROUP; IN_MODULAR_GROUP;
    NEGLIGIBLE_FRACTIONAL_LINEAR_IMAGE]);;

let NEGLIGIBLE_UNIONS_MODULAR_IMAGES_FRONTIER = prove
 (`negligible
    (UNIONS {IMAGE (fractional_linear g)
                   (frontier modular_fundamental_domain) |
             g IN group_carrier modular_group})`,
  ASM_SMT_TAC[NEGLIGIBLE_UNIONS_MODULAR_IMAGES;
    NEGLIGIBLE_FRONTIER_MODULAR_FUNDAMENTAL_DOMAIN; FRONTIER_SUBSET_EQ;
      CLOSED_MODULAR_FUNDAMENTAL_DOMAIN;
    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

let MODULAR_FUNDAMENTAL_DOMAIN_IMAGES_LEMMA_1 = prove
 (`!g h z. g IN group_carrier modular_group /\
           h IN group_carrier modular_group /\ z IN upper_halfplane
           ==> fractional_linear (group_mul modular_group g h) z =
               fractional_linear g (fractional_linear h z)`,
  SMT_TAC[GROUP_ACTION_FRACTIONAL_LINEAR; group_action]);;

let MODULAR_FUNDAMENTAL_DOMAIN_IMAGES = prove
 (`!z. z IN upper_halfplane /\
       ~(z IN UNIONS {IMAGE (fractional_linear g)
                            (frontier modular_fundamental_domain) |
                      g IN group_carrier modular_group})
       ==> ?h. h IN group_carrier modular_group /\
               {g | g IN group_carrier modular_group /\
                    z IN IMAGE (fractional_linear g)
                               modular_fundamental_domain} =
               {h, group_mul modular_group
                     (ring_mat2 (-- &1) (&0) (&0) (-- &1)) h}`,
  X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[SIMPLE_IMAGE; IN_UNIONS; EXISTS_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `w = fractional_linear m z` THEN
  ABBREV_TAC `h = group_inv modular_group (m:int^2^2)` THEN
  SUBGOAL_THEN
   `h IN group_carrier modular_group /\ w IN upper_halfplane /\
    fractional_linear h w = z`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; FRACTIONAL_LINEAR_MODULAR_INV;
     FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im w /\ abs(Re w) < &1 / &2 /\ &1 < norm w`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:int^2^2` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[IN_IMAGE; FRONTIER_MODULAR_FUNDAMENTAL_DOMAIN;
                    IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN];
    ALL_TAC] THEN
  EXISTS_TAC `h:int^2^2` THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM;
    IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `g:int^2^2` THEN EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v:complex` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `v IN upper_halfplane` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                    SUBSET];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`group_mul modular_group (group_inv modular_group g) (h:int^2^2)`;
      `w:complex`] MODULAR_FUNDAMENTAL_DOMAIN_INTERIOR) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
      MODULAR_FUNDAMENTAL_DOMAIN_IMAGES_LEMMA_1; FRACTIONAL_LINEAR_MODULAR_INV;
      GSYM MODULAR_GROUP_ID] THEN STRIP_TAC THENL
     [ASM_SMT_TAC[GROUP_LINV_EQ; GROUP_INV; GROUP_INV_INV];
      DISJ2_TAC THEN
      SUBGOAL_THEN
       `h = group_mul modular_group g (ring_mat2 (-- &1) (&0) (&0) (-- &1))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
        SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
        REWRITE_TAC[FORALL_RING_MAT2; MODULAR_GROUP; RING_MAT2_EQ] THEN
        INT_ARITH_TAC]];
    ASM_SMT_TAC[IN_IMAGE; GROUP_MUL; MODULAR_GROUP_NEG_1;
      MODULAR_FUNDAMENTAL_DOMAIN_IMAGES_LEMMA_1; FRACTIONAL_LINEAR_NEG_1]]);;

(* ------------------------------------------------------------------------- *)
(* The Cayley transform. For z0 in the upper half-plane the map              *)
(* t |-> (z0 - cnj z0 t) / (1 - t) carries the unit disc into the upper      *)
(* half-plane, and z |-> (z - z0) / (z - cnj z0) carries the upper           *)
(* half-plane into the unit disc and is inverse to it.                       *)
(* ------------------------------------------------------------------------- *)

let CAYLEY_DISC_IN_UPPER_HALFPLANE = prove
 (`!z0 t. z0 IN upper_halfplane /\ norm t < &1
          ==> (z0 - cnj z0 * t) / (Cx(&1) - t) IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM UPPER_HALFPLANE_DIST_CNJ] THEN
  SUBGOAL_THEN `~(Cx(&1) - t = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SUB_0; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z0 - cnj z0 = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SUB_0; IM_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z0 - cnj z0 * t) / (Cx(&1) - t) - z0 =
    t * (z0 - cnj z0) / (Cx(&1) - t) /\
    (z0 - cnj z0 * t) / (Cx(&1) - t) - cnj z0 =
    (z0 - cnj z0) / (Cx(&1) - t)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN UNDISCH_TAC `~(Cx(&1) - t = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ; complex_div;
    COMPLEX_ENTIRE; COMPLEX_INV_EQ_0]);;

let CAYLEY_UPPER_HALFPLANE_IN_DISC = prove
 (`!z0 z. z0 IN upper_halfplane /\ z IN upper_halfplane
          ==> norm((z - z0) / (z - cnj z0)) < &1 /\
              (z0 - cnj z0 * (z - z0) / (z - cnj z0)) /
              (Cx(&1) - (z - z0) / (z - cnj z0)) = z`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(z - cnj z0 = Cx(&0)) /\ ~(z0 - cnj z0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SUB_0; IM_CNJ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_NORM_DIV; REAL_LT_LDIV_EQ; COMPLEX_NORM_NZ;
                 REAL_MUL_LID; UPPER_HALFPLANE_DIST_CNJ];
    MAP_EVERY UNDISCH_TAC
     [`~(z - cnj z0 = Cx(&0))`; `~(z0 - cnj z0 = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD]);;
