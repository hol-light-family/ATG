(* ========================================================================= *)
(* The modular group SL_2(Z) acting on the upper half-plane.                 *)
(*                                                                           *)
(*   modular_group      = special_linear_group integer_ring as a group of    *)
(*                        matrices of type int^2^2 (Algebra/matrix_groups.ml *)
(*                        and Library/sl2z.ml, which has the generators      *)
(*                        sl2_s and sl2_t and the congruence subgroups).     *)
(*   upper_halfplane    = {z | &0 < Im z}.                                   *)
(*   fractional_linear g z = (a z + b) / (c z + d) and                       *)
(*   automorphy_factor g z = c z + d for g = ring_mat2 a b c d, any integer  *)
(*                        matrix (matrices of positive determinant map the   *)
(*                        upper half-plane to itself).                       *)
(*   modular_fundamental_domain = {z | &0 < Im z /\ abs(Re z) <= &1 / &2 /\  *)
(*                        &1 <= norm z}.                                     *)
(*                                                                           *)
(* Main results:                                                             *)
(*   IM_FRACTIONAL_LINEAR: Im(g z) = det(g) Im(z) / |c z + d|^2.             *)
(*   AUTOMORPHY_FACTOR_MUL, FRACTIONAL_LINEAR_MUL: the cocycle relation      *)
(*     j(g h,z) = j(g,h z) j(h,z) and (g h) z = g(h z), for products of      *)
(*     integer matrices; GROUP_ACTION_FRACTIONAL_LINEAR: the modular group   *)
(*     acts on the upper half-plane.                                         *)
(*   MODULAR_GROUP_INDUCT: induction over the modular group from the         *)
(*     generators S and T (SL2_INTEGER_GENERATED_BY_S_T in Library/sl2z.ml), *)
(*     with FRACTIONAL_LINEAR_S (z |-> -1/z), FRACTIONAL_LINEAR_T            *)
(*     (z |-> z + 1) and FRACTIONAL_LINEAR_TRANSLATION.                      *)
(*   MODULAR_FUNDAMENTAL_DOMAIN_EXISTS: every orbit meets the fundamental    *)
(*     domain (by maximizing Im over the orbit, Serre, A Course in           *)
(*     Arithmetic, VII.1.2); MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2: Im z is at  *)
(*     least sqrt(3)/2 there.                                                *)
(*   CLOSED_MODULAR_FUNDAMENTAL_DOMAIN,                                      *)
(*     COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE: the fundamental domain is   *)
(*     closed, and its part Im z <= t is compact.                            *)
(*   NORM_AUTOMORPHY_FACTOR_LOWER_BOUND: the automorphy factor of a matrix   *)
(*     of the modular group has norm at least min(1, Im z).                  *)
(*   IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE,                         *)
(*     IMAGE_FRACTIONAL_LINEAR_MUL: images of subsets of the upper           *)
(*     half-plane under integer matrices of positive determinant lie in the  *)
(*     upper half-plane, and the image under a product is the image of the   *)
(*     image.                                                                *)
(*   MODULAR_GROUP_MUL_COMPONENT: the entries of products in the modular     *)
(*     group; MODULAR_GROUP_NEG_1, MODULAR_GROUP_NEG_1_MUL: -I is in the     *)
(*     group, and the product with it negates all entries.                   *)
(*   GROUP_HOMOMORPHISM_MODULAR_TRANSLATION, MODULAR_GROUP_ZPOW_T,           *)
(*     MODULAR_GROUP_POW_T: n |-> ring_mat2 (&1) n (&0) (&1) is a            *)
(*     homomorphism of the integers into the modular group, and these        *)
(*     matrices are the powers of sl2_t.                                     *)
(*   HAS_COMPLEX_DERIVATIVE_AUTOMORPHY_FACTOR: the derivative of c z + d is  *)
(*     c.                                                                    *)
(*   MODULAR_GROUP_CONJUGATION_MUL, FRACTIONAL_LINEAR_MODULAR_INV: for g and *)
(*     x in the modular group, (g x g^-1) g = g x as matrices, and g and     *)
(*     g^-1 cancel in the action on the upper half-plane.                    *)
(*   MODULAR_GROUP_ZPOW_LOWER_TRIANGULAR: the n-th power of the matrix with  *)
(*     the rows (1,0), (c,1) has the rows (1,0), (c n,1), for every integer  *)
(*     n.                                                                    *)
(*   TRANSLATION_IN_UPPER_HALFPLANE: real translations map the upper         *)
(*     half-plane to itself.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 81 of the 97 theorems of this file are kept.  *)

needs "Library/sl2z.ml";;
needs "Multivariate/cauchy.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integer 2x2 matrices: products and determinants in terms of the entries.  *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MATRIX_MUL_MAT2 = prove
 (`!a b c d a' b' c' d':int.
        ring_matrix_mul integer_ring
          (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (a * a' + b * c') (a * b' + b * d')
                  (c * a' + d * c') (c * b' + d * d')`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV]);;

let INTEGER_MATRIX_DET_MAT2 = prove
 (`!a b c d:int.
        ring_matrix_det integer_ring (ring_mat2 a b c d) = a * d - b * c`,
  SIMP_TAC[RING_MATRIX_DET_MAT2; INTEGER_RING; IN_UNIV; INTEGER_RING_SUB]);;

let INTEGER_MATRIX_1_MAT2 = prove
 (`ring_matrix_1 integer_ring:int^2^2 = ring_mat2 (&1) (&0) (&0) (&1)`,
  REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_RING]);;

let INTEGER_MATRIX_DET_MUL = prove
 (`!g h:int^2^2.
        ring_matrix_det integer_ring (ring_matrix_mul integer_ring g h) =
        ring_matrix_det integer_ring g * ring_matrix_det integer_ring h`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_RING);;

let INTEGER_MATRIX_MUL_ASSOC = prove
 (`!(g:int^2^2) (h:int^2^2) (k:int^2^2).
        ring_matrix_mul integer_ring g (ring_matrix_mul integer_ring h k) =
        ring_matrix_mul integer_ring (ring_matrix_mul integer_ring g h) k`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The modular group SL_2(Z), as a group of matrices of type int^2^2.        *)
(* ------------------------------------------------------------------------- *)

let modular_group = new_definition
 `modular_group = special_linear_group integer_ring:(int^2^2)group`;;

let IN_MODULAR_GROUP_MAT2 = prove
 (`!a b c d:int.
        ring_mat2 a b c d IN group_carrier modular_group <=>
        a * d - b * c = &1`,
  REWRITE_TAC[modular_group; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2]);;

let IN_MODULAR_GROUP = prove
 (`!g:int^2^2.
        g IN group_carrier modular_group <=>
        ring_matrix_det integer_ring g = &1`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              INTEGER_MATRIX_DET_MAT2]);;

let MODULAR_GROUP = prove
 (`group_id modular_group = ring_mat2 (&1) (&0) (&0) (&1) /\
   (!a b c d.
        a * d - b * c = &1
        ==> group_inv modular_group (ring_mat2 a b c d) =
            ring_mat2 d (--b) (--c) a) /\
   (!a b c d a' b' c' d'.
        group_mul modular_group (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (a * a' + b * c') (a * b' + b * d')
                  (c * a' + d * c') (c * b' + d * d'))`,
  REWRITE_TAC[modular_group; SPECIAL_LINEAR_GROUP_INTEGER_MAT2]);;

let MODULAR_GROUP_MUL = prove
 (`group_mul modular_group = ring_matrix_mul integer_ring`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_RING_MAT2; MODULAR_GROUP;
              INTEGER_MATRIX_MUL_MAT2]);;

let MODULAR_GROUP_ID = prove
 (`group_id modular_group = ring_matrix_1 integer_ring`,
  REWRITE_TAC[MODULAR_GROUP; INTEGER_MATRIX_1_MAT2]);;

let MODULAR_GROUP_GENERATORS = prove
 (`sl2_s IN group_carrier modular_group /\
   sl2_t IN group_carrier modular_group`,
  REWRITE_TAC[modular_group; SL2_S_T]);;

let MODULAR_GROUP_GENERATED = prove
 (`subgroup_generated modular_group {sl2_s,sl2_t} = modular_group`,
  REWRITE_TAC[modular_group; SUBGROUP_GENERATED_SL2_S_T]);;

let MODULAR_GROUP_INDUCT = prove
 (`!P. P sl2_s /\ P sl2_t /\
       (!g. g IN group_carrier modular_group /\ P g
            ==> P(group_inv modular_group g)) /\
       (!g h. g IN group_carrier modular_group /\
              h IN group_carrier modular_group /\ P g /\ P h
              ==> P(group_mul modular_group g h))
       ==> !g. g IN group_carrier modular_group ==> P g`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`modular_group`; `P:int^2^2->bool`; `{sl2_s,sl2_t}`]
    SUBGROUP_GENERATED_INDUCT_STRONG) THEN
  ASM_SMT_TAC[MODULAR_GROUP_GENERATED; GROUP_MUL_RINV;
    MODULAR_GROUP_GENERATORS; GROUP_INV]);;

let MODULAR_GROUP_TRANSLATION = prove
 (`!n:int. ring_mat2 (&1) n (&0) (&1) IN group_carrier modular_group`,
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

let MODULAR_GROUP_NEG = prove
 (`!a b c d:int.
        ring_mat2 (--a) (--b) (--c) (--d) IN group_carrier modular_group <=>
        ring_mat2 a b c d IN group_carrier modular_group`,
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The upper half-plane.                                                     *)
(* ------------------------------------------------------------------------- *)

let upper_halfplane = new_definition
 `upper_halfplane = {z:complex | &0 < Im z}`;;

let IN_UPPER_HALFPLANE = prove
 (`!z. z IN upper_halfplane <=> &0 < Im z`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM]);;

let OPEN_UPPER_HALFPLANE = prove
 (`open upper_halfplane`,
  REWRITE_TAC[upper_halfplane; GSYM real_gt; OPEN_HALFSPACE_IM_GT]);;

let CONVEX_UPPER_HALFPLANE = prove
 (`convex upper_halfplane`,
  REWRITE_TAC[upper_halfplane; GSYM real_gt; CONVEX_HALFSPACE_IM_GT]);;

let CONNECTED_UPPER_HALFPLANE = prove
 (`connected upper_halfplane`,
  SIMP_TAC[CONVEX_CONNECTED; CONVEX_UPPER_HALFPLANE]);;

let II_IN_UPPER_HALFPLANE = prove
 (`ii IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]);;

let UPPER_HALFPLANE_NONZERO = prove
 (`!z. z IN upper_halfplane ==> ~(z = Cx(&0))`,
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The action of integer matrices by fractional linear transformations and   *)
(* the automorphy factor c z + d.                                            *)
(* ------------------------------------------------------------------------- *)

let automorphy_factor = new_definition
 `automorphy_factor (g:int^2^2) z =
        Cx(real_of_int(g$2$1)) * z + Cx(real_of_int(g$2$2))`;;

let fractional_linear = new_definition
 `fractional_linear (g:int^2^2) z =
        (Cx(real_of_int(g$1$1)) * z + Cx(real_of_int(g$1$2))) /
        (Cx(real_of_int(g$2$1)) * z + Cx(real_of_int(g$2$2)))`;;

let AUTOMORPHY_FACTOR_MAT2 = prove
 (`!a b c d z.
        automorphy_factor (ring_mat2 a b c d) z =
        Cx(real_of_int c) * z + Cx(real_of_int d)`,
  REWRITE_TAC[automorphy_factor; RING_MAT2_COMPONENT]);;

let FRACTIONAL_LINEAR_MAT2 = prove
 (`!a b c d z.
        fractional_linear (ring_mat2 a b c d) z =
        (Cx(real_of_int a) * z + Cx(real_of_int b)) /
        (Cx(real_of_int c) * z + Cx(real_of_int d))`,
  REWRITE_TAC[fractional_linear; RING_MAT2_COMPONENT]);;

let FRACTIONAL_LINEAR_AUTOMORPHY_FACTOR = prove
 (`!g z. fractional_linear g z =
         (Cx(real_of_int(g$1$1)) * z + Cx(real_of_int(g$1$2))) /
         automorphy_factor g z`,
  REWRITE_TAC[fractional_linear; automorphy_factor]);;

let AUTOMORPHY_FACTOR_NONZERO = prove
 (`!g z. ~(ring_matrix_det integer_ring g = &0) /\ &0 < Im z
         ==> ~(automorphy_factor g z = Cx(&0))`,
  REWRITE_TAC[FORALL_RING_MAT2; AUTOMORPHY_FACTOR_MAT2;
              INTEGER_MATRIX_DET_MAT2; COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX;
              IM_MUL_CX; RE_CX; IM_CX; REAL_ADD_RID; REAL_ENTIRE; int_eq;
              int_sub_th; int_mul_th; int_of_num_th] THEN
  ASM_SMT_TAC[REAL_MUL_LZERO; REAL_ADD_LID]);;

let AUTOMORPHY_FACTOR_NONZERO_MODULAR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> ~(automorphy_factor g z = Cx(&0))`,
  ASM_SMT_TAC[IN_MODULAR_GROUP; IN_UPPER_HALFPLANE;
    AUTOMORPHY_FACTOR_NONZERO]);;

let IM_FRACTIONAL_LINEAR = prove
 (`!g z. Im(fractional_linear g z) =
         real_of_int(ring_matrix_det integer_ring g) * Im z /
         norm(automorphy_factor g z) pow 2`,
  REWRITE_TAC[FORALL_RING_MAT2; FRACTIONAL_LINEAR_MAT2;
              AUTOMORPHY_FACTOR_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[COMPLEX_DIV_CNJ] THEN
  ASM_SMT_TAC[CX_POW; IM_DIV_CX; real_div; complex_mul; cnj; RE; IM; RE_ADD;
    IM_ADD; RE_CX; IM_CX]);;

let IM_FRACTIONAL_LINEAR_MODULAR = prove
 (`!g z. g IN group_carrier modular_group
         ==> Im(fractional_linear g z) =
             Im z / norm(automorphy_factor g z) pow 2`,
  SIMP_TAC[IN_MODULAR_GROUP; IM_FRACTIONAL_LINEAR; int_of_num_th;
           REAL_MUL_LID]);;

let FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE = prove
 (`!g z. &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane
         ==> fractional_linear g z IN upper_halfplane`,
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_FRACTIONAL_LINEAR; REAL_LT_MUL;
    REAL_LT_DIV; REAL_POW_LT; COMPLEX_NORM_NZ;
    AUTOMORPHY_FACTOR_NONZERO]);;

let FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> fractional_linear g z IN upper_halfplane`,
  ASM_SMT_TAC[IN_MODULAR_GROUP; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let AUTOMORPHY_FACTOR_MUL = prove
 (`!g h z.
        ~(automorphy_factor h z = Cx(&0))
        ==> automorphy_factor (ring_matrix_mul integer_ring g h) z =
            automorphy_factor g (fractional_linear h z) *
            automorphy_factor h z`,
  REWRITE_TAC[FORALL_RING_MAT2; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
    INTEGER_MATRIX_MUL_MAT2; int_add_th; int_mul_th; CX_ADD; CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let FRACTIONAL_LINEAR_MUL = prove
 (`!g h z.
        ~(automorphy_factor h z = Cx(&0)) /\
        ~(automorphy_factor g (fractional_linear h z) = Cx(&0))
        ==> fractional_linear (ring_matrix_mul integer_ring g h) z =
            fractional_linear g (fractional_linear h z)`,
  REWRITE_TAC[FORALL_RING_MAT2; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
    INTEGER_MATRIX_MUL_MAT2; int_add_th; int_mul_th; CX_ADD; CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let AUTOMORPHY_FACTOR_MUL_POS = prove
 (`!g h z.
        ~(ring_matrix_det integer_ring g = &0) /\
        &0 < ring_matrix_det integer_ring h /\ z IN upper_halfplane
        ==> automorphy_factor (ring_matrix_mul integer_ring g h) z =
            automorphy_factor g (fractional_linear h z) *
            automorphy_factor h z`,
  ASM_SMT_TAC[AUTOMORPHY_FACTOR_MUL; AUTOMORPHY_FACTOR_NONZERO;
    IN_UPPER_HALFPLANE]);;

let FRACTIONAL_LINEAR_MUL_POS = prove
 (`!g h z.
        ~(ring_matrix_det integer_ring g = &0) /\
        &0 < ring_matrix_det integer_ring h /\ z IN upper_halfplane
        ==> fractional_linear (ring_matrix_mul integer_ring g h) z =
            fractional_linear g (fractional_linear h z)`,
  ASM_SMT_TAC[FRACTIONAL_LINEAR_MUL; AUTOMORPHY_FACTOR_NONZERO;
    IN_UPPER_HALFPLANE; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let FRACTIONAL_LINEAR_ID = prove
 (`!z. fractional_linear (ring_matrix_1 integer_ring) z = z`,
  ASM_SMT_TAC[INTEGER_MATRIX_1_MAT2; FRACTIONAL_LINEAR_MAT2; COMPLEX_MUL_LID;
    COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_ADD_LID;
    COMPLEX_DIV_1]);;

let AUTOMORPHY_FACTOR_ID = prove
 (`!z. automorphy_factor (ring_matrix_1 integer_ring) z = Cx(&1)`,
  ASM_SMT_TAC[INTEGER_MATRIX_1_MAT2; AUTOMORPHY_FACTOR_MAT2; COMPLEX_MUL_LZERO;
    COMPLEX_ADD_LID]);;

let FRACTIONAL_LINEAR_NEG = prove
 (`!a b c d z.
        fractional_linear (ring_mat2 (--a) (--b) (--c) (--d)) z =
        fractional_linear (ring_mat2 a b c d) z`,
  ASM_SMT_TAC[FRACTIONAL_LINEAR_MAT2; int_neg_th; CX_NEG; complex_div;
    COMPLEX_MUL_LNEG; COMPLEX_NEG_ADD; COMPLEX_INV_NEG; COMPLEX_MUL_RNEG]);;

let AUTOMORPHY_FACTOR_NEG = prove
 (`!a b c d z.
        automorphy_factor (ring_mat2 (--a) (--b) (--c) (--d)) z =
        --(automorphy_factor (ring_mat2 a b c d) z)`,
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; int_neg_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let FRACTIONAL_LINEAR_TRANSLATION = prove
 (`!n z. fractional_linear (ring_mat2 (&1) n (&0) (&1)) z =
         z + Cx(real_of_int n)`,
  ASM_SMT_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; COMPLEX_MUL_LID;
    COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_DIV_1]);;

let AUTOMORPHY_FACTOR_TRANSLATION = prove
 (`!n z. automorphy_factor (ring_mat2 (&1) n (&0) (&1)) z = Cx(&1)`,
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; int_of_num_th; COMPLEX_MUL_LZERO;
    COMPLEX_ADD_LID]);;

let FRACTIONAL_LINEAR_T = prove
 (`!z. fractional_linear sl2_t z = z + Cx(&1)`,
  REWRITE_TAC[sl2_t; FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th]);;

let FRACTIONAL_LINEAR_S = prove
 (`!z. fractional_linear sl2_s z = --inv z`,
  ASM_SMT_TAC[sl2_s; FRACTIONAL_LINEAR_MAT2; int_neg_th; CX_NEG;
    COMPLEX_MUL_LZERO; COMPLEX_MUL_LID; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
    complex_div; COMPLEX_MUL_LNEG]);;

let AUTOMORPHY_FACTOR_S = prove
 (`!z. automorphy_factor sl2_s z = z`,
  REWRITE_TAC[sl2_s; AUTOMORPHY_FACTOR_MAT2; int_of_num_th; COMPLEX_MUL_LID;
    COMPLEX_ADD_RID]);;

let GROUP_ACTION_FRACTIONAL_LINEAR = prove
 (`group_action modular_group upper_halfplane fractional_linear`,
  ASM_SMT_TAC[group_action; MODULAR_GROUP_MUL; MODULAR_GROUP_ID;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE; FRACTIONAL_LINEAR_ID;
    IN_MODULAR_GROUP; FRACTIONAL_LINEAR_MUL_POS]);;

let NORM_AUTOMORPHY_FACTOR_POW_2 = prove
 (`!a b c d z.
        norm(automorphy_factor (ring_mat2 a b c d) z) pow 2 =
        (real_of_int c * Re z + real_of_int d) pow 2 +
        (real_of_int c * Im z) pow 2`,
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; COMPLEX_SQNORM; RE_ADD; IM_ADD;
              RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX; REAL_ADD_RID]);;

let HOLOMORPHIC_ON_AUTOMORPHY_FACTOR = prove
 (`!g s. (automorphy_factor g) holomorphic_on s`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  ASM_SIMP_TAC[automorphy_factor; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL;
    HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID]);;

let HOLOMORPHIC_ON_FRACTIONAL_LINEAR = prove
 (`!g. ~(ring_matrix_det integer_ring g = &0)
       ==> (fractional_linear g) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[fractional_linear] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
    HOLOMORPHIC_ON_ID; GSYM automorphy_factor; IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[AUTOMORPHY_FACTOR_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* The pairs of integers of absolute value at most n are finitely many.      *)
(* ------------------------------------------------------------------------- *)

let FINITE_INT_BOX = prove
 (`!n. FINITE {(c:int,d:int) | abs c <= &n /\ abs d <= &n}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{c:int | --(&n) <= c /\ c <= &n} CROSS
              {d:int | --(&n) <= d /\ d <= &n}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG] THEN
  ASM_SMT_TAC[IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* The standard fundamental domain: every orbit meets it.                    *)
(* ------------------------------------------------------------------------- *)

let modular_fundamental_domain = new_definition
 `modular_fundamental_domain =
        {z | &0 < Im z /\ abs(Re z) <= &1 / &2 /\ &1 <= norm z}`;;

let IN_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`!z. z IN modular_fundamental_domain <=>
       &0 < Im z /\ abs(Re z) <= &1 / &2 /\ &1 <= norm z`,
  REWRITE_TAC[modular_fundamental_domain; IN_ELIM_THM]);;

let MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE = prove
 (`modular_fundamental_domain SUBSET upper_halfplane`,
  SIMP_TAC[SUBSET; IN_MODULAR_FUNDAMENTAL_DOMAIN; IN_UPPER_HALFPLANE]);;

let MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2 = prove
 (`!z. z IN modular_fundamental_domain ==> &3 / &4 <= Im z pow 2`,
  GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `&1`; `norm(z:complex)`] REAL_POW_LE2) THEN
  MP_TAC(SPECL [`2`; `abs(Re z)`; `&1 / &2`] REAL_POW_LE2) THEN
  ASM_SMT_TAC[COMPLEX_SQNORM; REAL_POW2_ABS]);;

let MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF = prove
 (`!z. z IN modular_fundamental_domain ==> &1 / &2 <= Im z`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
  MP_TAC(SPECL [`2`; `Im z`; `&1 / &2`] REAL_POW_LE2) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let FINITE_AUTOMORPHY_FACTOR_NORMS = prove
 (`!z. &0 < Im z
       ==> FINITE {norm(automorphy_factor g z) | g |
                   g IN group_carrier modular_group /\
                   norm(automorphy_factor g z) <= &1}`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_TAC `N:num`
   (SPEC `max (&1 / Im z) (&1 + abs(Re z) / Im z)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\(c,d). norm(Cx(real_of_int c) * z + Cx(real_of_int d)))
          {(c:int,d:int) | abs c <= &N /\ abs d <= &N}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_INT_BOX; SUBSET; IN_ELIM_THM; IN_IMAGE;
    EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  X_GEN_TAC `r:real` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:int`; `d:int`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Cx(real_of_int c) * z + Cx(real_of_int d)`
    COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX;
              REAL_ADD_RID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `abs(real_of_int c) <= &1 / Im z` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_ABS_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(real_of_int d) <= &1 + abs(Re z) / Im z` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(real_of_int c) * abs(Re z) <= abs(Re z) / Im z`
    MP_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_LE_LMUL];
      MP_TAC(SPECL [`real_of_int c`; `Re z`] REAL_ABS_MUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[int_le; int_abs_th; int_of_num_th] THEN ASM_REAL_ARITH_TAC);;

let MODULAR_FUNDAMENTAL_DOMAIN_EXISTS = prove
 (`!z. z IN upper_halfplane
       ==> ?g. g IN group_carrier modular_group /\
               fractional_linear g z IN modular_fundamental_domain`,
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `{norm(automorphy_factor g z) | g |
     g IN group_carrier modular_group /\
     norm(automorphy_factor g z) <= &1}`
   INF_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_AUTOMORPHY_FACTOR_NORMS; AUTOMORPHY_FACTOR_ID;
      COMPLEX_NORM_CX; MODULAR_GROUP_ID; GROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g0:int^2^2` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier modular_group
        ==> norm(automorphy_factor g0 z) <= norm(automorphy_factor g z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier modular_group
        ==> Im(fractional_linear g z) <= Im(fractional_linear g0 z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_FRACTIONAL_LINEAR_MODULAR; real_div; REAL_LE_LMUL;
     REAL_LE_INV2; REAL_POW_LT; REAL_POW_LE2; COMPLEX_NORM_NZ;
       AUTOMORPHY_FACTOR_NONZERO_MODULAR; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ABBREV_TAC `w = fractional_linear g0 z` THEN
  ABBREV_TAC `n = floor(Re w + &1 / &2)` THEN
  SUBGOAL_THEN `integer n /\ n <= Re w + &1 / &2 /\ Re w + &1 / &2 < n + &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[FLOOR]; ALL_TAC] THEN
  ABBREV_TAC
   `h:int^2^2 =
    ring_matrix_mul integer_ring
     (ring_mat2 (&1) (--(int_of_real n)) (&0) (&1)) g0` THEN
  SUBGOAL_THEN `h IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_GROUP_MUL; GROUP_MUL; MODULAR_GROUP_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Im(fractional_linear h z) = Im w /\
    abs(Re(fractional_linear h z)) <= &1 / &2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `fractional_linear h z = w - Cx n` SUBST1_TAC THENL
     [EXPAND_TAC "h" THEN EXPAND_TAC "w" THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FRACTIONAL_LINEAR_MUL_POS o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[IN_UPPER_HALFPLANE; INTEGER_MATRIX_DET_MAT2;
         IN_MODULAR_GROUP];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_TRANSLATION; int_neg_th;
        REAL_OF_INT_OF_REAL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; REAL_SUB_RZERO] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im w` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE;
     FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= norm(fractional_linear h z)` THENL
   [EXISTS_TAC `h:int^2^2` THEN
    ASM_REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(fractional_linear h z)` ASSUME_TAC THENL
   [MP_TAC(SPEC `fractional_linear h z` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(fractional_linear h z) pow 2 < &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_1_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_matrix_mul integer_ring sl2_s (h:int^2^2)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear (ring_matrix_mul integer_ring sl2_s h) z =
    fractional_linear sl2_s (fractional_linear h z)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FRACTIONAL_LINEAR_MUL_POS; IN_UPPER_HALFPLANE;
     MODULAR_GROUP_GENERATORS; IN_MODULAR_GROUP];
    ALL_TAC] THEN
  SIMP_TAC[IM_FRACTIONAL_LINEAR_MODULAR; MODULAR_GROUP_GENERATORS;
           AUTOMORPHY_FACTOR_S] THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN ASM_SIMP_TAC[REAL_NOT_LE;
    REAL_LT_RDIV_EQ; REAL_POW_LT] THEN
  SUBGOAL_THEN `Im w * norm(fractional_linear h z) pow 2 < Im w * &1`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The identity matrix and cancellation for the multiplication of integer    *)
(* matrices.                                                                 *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MATRIX_MUL_LID = prove
 (`!g:int^2^2.
        ring_matrix_mul integer_ring (ring_matrix_1 integer_ring) g = g`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_1_MAT2;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let INTEGER_MATRIX_MUL_RID = prove
 (`!g:int^2^2.
        ring_matrix_mul integer_ring g (ring_matrix_1 integer_ring) = g`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_1_MAT2;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let INTEGER_MATRIX_MUL_LCANCEL = prove
 (`!(g:int^2^2) (g':int^2^2) (h:int^2^2).
        ~(ring_matrix_det integer_ring h = &0)
        ==> (ring_matrix_mul integer_ring h g =
             ring_matrix_mul integer_ring h g' <=> g = g')`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let INTEGER_MATRIX_MUL_RCANCEL = prove
 (`!(g:int^2^2) (g':int^2^2) (h:int^2^2).
        ~(ring_matrix_det integer_ring h = &0)
        ==> (ring_matrix_mul integer_ring g h =
             ring_matrix_mul integer_ring g' h <=> g = g')`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The automorphy factor of a matrix of the modular group has norm at least  *)
(* min(1, Im z).                                                             *)
(* ------------------------------------------------------------------------- *)

let NORM_AUTOMORPHY_FACTOR_LOWER_BOUND = prove
 (`!g z. g IN group_carrier modular_group /\ &0 < Im z
         ==> min (&1) (Im z) <= norm(automorphy_factor g z)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `Cx(real_of_int c) * z + Cx(real_of_int d)`
    COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX;
              REAL_ADD_RID] THEN
  ASM_CASES_TAC `c:int = &0` THENL
   [ASM_SMT_TAC[INT_MUL_EQ_1];
    SUBGOAL_THEN `&1 <= abs(real_of_int c)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
      ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; GSYM int_of_num_th; GSYM int_eq];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < y ==> abs y = y`] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&1 * y <= c * y ==> r <= n /\ c * y <= n ==> min (&1) y <= n`) THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental domain is closed, and its part Im z <= t is compact.      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNDAMENTAL_DOMAIN_HALFSPACES = prove
 (`modular_fundamental_domain =
   {z | Re z <= &1 / &2} INTER {z | Re z >= --(&1 / &2)} INTER
   {z | Im z >= &1 / &2} INTER ((:complex) DIFF ball(Cx(&0),&1))`,
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_BALL;
              dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
  ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF;
    IN_MODULAR_FUNDAMENTAL_DOMAIN]);;

let CLOSED_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`closed modular_fundamental_domain`,
  ONCE_REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_HALFSPACES] THEN
  ASM_SMT_TAC[CLOSED_INTER; CLOSED_HALFSPACE_RE_LE; CLOSED_HALFSPACE_RE_GE;
    CLOSED_HALFSPACE_IM_GE; OPEN_CLOSED; OPEN_BALL]);;

let COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE = prove
 (`!t. compact {z | z IN modular_fundamental_domain /\ Im z <= t}`,
  GEN_TAC THEN REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
   [REWRITE_TAC[bounded; IN_ELIM_THM; IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    EXISTS_TAC `&1 / &2 + abs t` THEN ASM_SMT_TAC[COMPLEX_NORM_LE_RE_IM];
    SUBGOAL_THEN
     `{z | z IN modular_fundamental_domain /\ Im z <= t} =
      modular_fundamental_domain INTER {z | Im z <= t}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_INTER THEN
    REWRITE_TAC[CLOSED_MODULAR_FUNDAMENTAL_DOMAIN; CLOSED_HALFSPACE_IM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Images of subsets of the upper half-plane under integer matrices of       *)
(* positive determinant: they lie in the upper half-plane, and the image     *)
(* under a product is the image of the image.                                *)
(* ------------------------------------------------------------------------- *)

let IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE = prove
 (`!g s. &0 < ring_matrix_det integer_ring g /\ s SUBSET upper_halfplane
         ==> IMAGE (fractional_linear g) s SUBSET upper_halfplane`,
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let IMAGE_FRACTIONAL_LINEAR_MUL = prove
 (`!g h s. ~(ring_matrix_det integer_ring g = &0) /\
           &0 < ring_matrix_det integer_ring h /\ s SUBSET upper_halfplane
           ==> IMAGE (fractional_linear (ring_matrix_mul integer_ring g h)) s =
               IMAGE (fractional_linear g) (IMAGE (fractional_linear h) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SMT_TAC[o_THM; FRACTIONAL_LINEAR_MUL_POS]);;

(* ------------------------------------------------------------------------- *)
(* Entries of products in the modular group; the matrix -I, which is         *)
(* ring_mat2 (-- &1) (&0) (&0) (-- &1), and the product with it.             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_MUL_COMPONENT = prove
 (`!g h:int^2^2.
        (group_mul modular_group g h)$1$1 = g$1$1 * h$1$1 + g$1$2 * h$2$1 /\
        (group_mul modular_group g h)$1$2 = g$1$1 * h$1$2 + g$1$2 * h$2$2 /\
        (group_mul modular_group g h)$2$1 = g$2$1 * h$1$1 + g$2$2 * h$2$1 /\
        (group_mul modular_group g h)$2$2 = g$2$1 * h$1$2 + g$2$2 * h$2$2`,
  REWRITE_TAC[FORALL_RING_MAT2; MODULAR_GROUP; RING_MAT2_COMPONENT]);;

let MODULAR_GROUP_NEG_1 = prove
 (`ring_mat2 (-- &1) (&0) (&0) (-- &1) IN group_carrier modular_group`,
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

let MODULAR_GROUP_NEG_1_MUL = prove
 (`!a b c d:int.
        group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1))
                                (ring_mat2 a b c d) =
        ring_mat2 (--a) (--b) (--c) (--d)`,
  REWRITE_TAC[MODULAR_GROUP; RING_MAT2_EQ] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The translations T^n = ring_mat2 (&1) n (&0) (&1): they are a             *)
(* homomorphism of the integers into the modular group, hence the powers of  *)
(* sl2_t.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_MODULAR_TRANSLATION = prove
 (`group_homomorphism (integer_group,modular_group)
                      (\n. ring_mat2 (&1) n (&0) (&1))`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET; FORALL_IN_IMAGE;
    IN_UNIV; MODULAR_GROUP_TRANSLATION; MODULAR_GROUP; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let MODULAR_GROUP_ZPOW_T = prove
 (`!n. group_zpow modular_group sl2_t n = ring_mat2 (&1) n (&0) (&1)`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW; GROUP_HOMOMORPHISM_MODULAR_TRANSLATION;
    INTEGER_GROUP; GROUP_ZPOW_INTEGER_GROUP; sl2_t]);;

let MODULAR_GROUP_POW_T = prove
 (`!n. group_pow modular_group sl2_t n = ring_mat2 (&1) (&n) (&0) (&1)`,
  REWRITE_TAC[GSYM MODULAR_GROUP_ZPOW_T; GROUP_ZPOW_POW]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the automorphy factor c z + d is c.                     *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_AUTOMORPHY_FACTOR = prove
 (`!g z. (automorphy_factor g has_complex_derivative
          Cx(real_of_int(g$2$1))) (at z)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[automorphy_factor] THEN COMPLEX_DIFF_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* For g and x in the modular group, the conjugate g x g^-1 satisfies        *)
(* (g x g^-1) g = g x as matrices; g and its inverse cancel in the action    *)
(* on the upper half-plane; and the powers of the matrix with the rows       *)
(* (1,0), (c,1).                                                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_CONJUGATION_MUL = prove
 (`!g x. g IN group_carrier modular_group /\
         x IN group_carrier modular_group
         ==> ring_matrix_mul integer_ring
               (group_conjugation modular_group g x) g =
             ring_matrix_mul integer_ring g x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_MUL; group_conjugation] THEN
  MATCH_MP_TAC(GROUP_RULE
   `!M g x:A.
        g IN group_carrier M /\ x IN group_carrier M
        ==> group_mul M (group_mul M g (group_mul M x (group_inv M g))) g =
            group_mul M g x`) THEN
  ASM_REWRITE_TAC[]);;

let FRACTIONAL_LINEAR_MODULAR_INV = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> fractional_linear (group_inv modular_group g)
                               (fractional_linear g z) = z /\
             fractional_linear g
                (fractional_linear (group_inv modular_group g) z) = z`,
  SMT_TAC[GROUP_ACTION_FRACTIONAL_LINEAR; GROUP_ACTION_LINV;
            GROUP_ACTION_RINV]);;

let MODULAR_GROUP_ZPOW_LOWER_TRIANGULAR = prove
 (`!c n. group_zpow modular_group (ring_mat2 (&1) (&0) c (&1)) n =
         ring_mat2 (&1) (&0) (c * n) (&1)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (integer_group,modular_group)
                       (\n. ring_mat2 (&1) (&0) (c * n) (&1))`
  MP_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET; FORALL_IN_IMAGE;
      IN_UNIV; IN_MODULAR_GROUP_MAT2; MODULAR_GROUP; RING_MAT2_EQ] THEN
    INT_ARITH_TAC;
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW; INTEGER_GROUP;
      GROUP_ZPOW_INTEGER_GROUP; INT_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* More on the upper half-plane: real translations map it to itself.         *)
(* ------------------------------------------------------------------------- *)

let ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX = prove
 (`!f g. f holomorphic_on upper_halfplane /\
         g holomorphic_on upper_halfplane /\
         (!t. &0 < t ==> f(ii * Cx t) = g(ii * Cx t))
         ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z - g z`;
    `upper_halfplane`; `{ii * Cx t | &0 < t}`; `ii`]
   ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
              II_IN_UPPER_HALFPLANE; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UPPER_HALFPLANE; IM_MUL_II;
                RE_CX];
    REWRITE_TAC[LIMPT_APPROACHABLE; EXISTS_IN_GSPEC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&1 + e / &2` THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN REWRITE_TAC[dist] THEN
    REWRITE_TAC[COMPLEX_RING `ii * x - ii = ii * (x - Cx(&1))`;
                GSYM CX_SUB] THEN
    REWRITE_TAC[COMPLEX_ENTIRE; II_NZ; CX_INJ; COMPLEX_NORM_MUL;
                COMPLEX_NORM_II; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[COMPLEX_SUB_REFL]]);;

let TRANSLATION_IN_UPPER_HALFPLANE = prove
 (`(!z x. z + Cx x IN upper_halfplane <=> z IN upper_halfplane) /\
   (!z x. z - Cx x IN upper_halfplane <=> z IN upper_halfplane)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_SUB; IM_CX; REAL_ADD_RID;
              REAL_SUB_RZERO]);;
