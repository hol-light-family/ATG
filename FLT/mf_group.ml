(* ========================================================================= *)
(* The modular group SL2(Z) and the congruence subgroups Gamma0(N).          *)
(*                                                                           *)
(* Integer 2x2 matrices are the library's int^2^2 under the name `mat2`,     *)
(* with ring_mat2 a b c d for the matrix of the four entries; matrix         *)
(* identities reduce to integer ring identities. SL2(Z) is a `group` in the  *)
(* sense of Library/grouptheory.ml, acting on the upper half-plane           *)
(* upper_halfplane = {z | Im z > 0} by Moebius transformations, with the     *)
(* automorphy factor automorphy_factor (ring_mat2 a b c d) z = c z + d       *)
(* satisfying the usual cocycle relation. The main results are:              *)
(*                                                                           *)
(*   every orbit meets the standard fundamental domain                       *)
(*   {z | |Re z| <= 1/2, |z| >= 1}: this is the library's theorem            *)
(*   MODULAR_FUNDAMENTAL_DOMAIN_EXISTS (Serre, A Course in Arithmetic,       *)
(*   VII.1.2), used here as it stands;                                       *)
(*                                                                           *)
(*   Gamma0(N) as a subset of SL2(Z), with Gamma0(1) = SL2(Z).               *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 67 theorems of this file are kept.  *)

needs "Multivariate/cauchy.ml";;
let mf_group_saved_interface = !the_interface;;
(* The library's modular group, its action on the upper half-plane, the     *)
(* fundamental domain and the congruence subgroups.                         *)
needs "Modular/modular_group.ml";;
needs "Modular/congruence.ml";;
(* The library's matrices are loaded behind the saved interface, so that    *)
(* a numeral priority set in their files does not outlast this file.        *)
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integer 2x2 matrices.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The type of integer 2x2 matrices is the library's int^2^2 under the       *)
(* abbreviation mat2. The induction and recursion theorems of a type with    *)
(* the one constructor ring_mat2 hold for it and are entered in the stores   *)
(* of such theorems, so that definitions by the pattern ring_mat2 a b c d,   *)
(* injectivity "mat2" and cases "mat2" serve as for a datatype.              *)

new_type_abbrev("mat2",`:int^2^2`);;

let mat2_INDUCT = prove
 (`!P. (!a0 a1 a2 a3. P(ring_mat2 a0 a1 a2 a3)) ==> !x:mat2. P x`,
  REWRITE_TAC[] THEN MESON_TAC[RING_MAT2_EXPAND]);;

let mat2_RECURSION = prove
 (`!f:int->int->int->int->Z.
        ?fn. !a0 a1 a2 a3. fn(ring_mat2 a0 a1 a2 a3) = f a0 a1 a2 a3`,
  GEN_TAC THEN
  EXISTS_TAC `\A:mat2. (f:int->int->int->int->Z)
                        (A$1$1) (A$1$2) (A$2$1) (A$2$2)` THEN
  REWRITE_TAC[RING_MAT2_COMPONENT]);;

inductive_type_store :=
 ("mat2",(1,mat2_INDUCT,mat2_RECURSION))::(!inductive_type_store);;

extend_rectype_net ("mat2",(1,mat2_INDUCT,mat2_RECURSION));;

let MAT2_EQ = prove
 (`!a b c d a' b' c' d'.
        (ring_mat2 a b c d:mat2) = (ring_mat2 a' b' c' d':mat2) <=>
        a = a' /\ b = b' /\ c = c' /\ d = d'`,
  REWRITE_TAC[injectivity "mat2"]);;

let FORALL_MAT2 = prove
 (`!P. (!(A:mat2). P A) <=> (!a b c d. P(ring_mat2 a b c d))`,
  MESON_TAC[cases "mat2"]);;

let EXISTS_MAT2 = prove
 (`!P. (?(A:mat2). P A) <=> (?a b c d. P(ring_mat2 a b c d))`,
  MESON_TAC[cases "mat2"]);;


let mat2_adj = define
 `(mat2_adj:mat2->mat2) (ring_mat2 a b c d) = ring_mat2 d (--b) (--c) a`;;

let MAT2_DET_ADJ = prove
 (`!A. ring_matrix_det integer_ring(mat2_adj A) =
  ring_matrix_det integer_ring A`,
  REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_DET_MAT2] THEN
  CONV_TAC INT_RING);;

let MAT2_DET_ID = prove
 (`(ring_matrix_det integer_ring:mat2->int) (ring_matrix_1 integer_ring:mat2) =
  &1`,
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
  INT_ARITH_TAC);;

let MAT2_MUL_ADJ_LEFT = prove
 (`!A. ring_matrix_det integer_ring A = &1
  ==> ring_matrix_mul integer_ring (mat2_adj A) A =
      ring_matrix_1 integer_ring`,
  REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_1_MAT2; MAT2_EQ] THEN
  ASM_SMT_TAC[]);;

let MAT2_MUL_ADJ_RIGHT = prove
 (`!A. ring_matrix_det integer_ring A = &1
  ==> ring_matrix_mul integer_ring A (mat2_adj A) =
      ring_matrix_1 integer_ring`,
  REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_1_MAT2; MAT2_EQ] THEN
  ASM_SMT_TAC[]);;

let MAT2_TPOW_1 = prove
 (`ring_mat2 (&1) (&1) (&0) (&1) = sl2_t`,
  REWRITE_TAC[sl2_t]);;

(* ------------------------------------------------------------------------- *)
(* The modular group SL2(Z).                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_CARRIER = prove
 (`group_carrier modular_group =
     {A:mat2 | ring_matrix_det integer_ring A = &1}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              INTEGER_MATRIX_DET_MAT2]);;

let MAT2_ID_IN_SL2Z = prove
 (`ring_matrix_1 integer_ring IN group_carrier modular_group`,
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; MAT2_DET_ID]);;

let MAT2_T_IN_SL2Z = prove
 (`sl2_t IN group_carrier modular_group`,
  REWRITE_TAC[sl2_t; IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

let MAT2_MUL_IN_SL2Z = prove
 (`!A B. A IN group_carrier modular_group /\ B IN group_carrier modular_group
  ==> ring_matrix_mul integer_ring A B IN group_carrier modular_group`,
  SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MUL;
           INT_MUL_LID]);;

let MAT2_ADJ_IN_SL2Z = prove
 (`!A. mat2_adj A IN group_carrier modular_group
  <=> A IN group_carrier modular_group`,
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; MAT2_DET_ADJ]);;

(* ------------------------------------------------------------------------- *)
(* The congruence subgroups Gamma0(N).                                       *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_ALT = prove
 (`!N. congruence_subgroup_0 N =
     {A | A IN group_carrier modular_group /\ (&N:int) divides A$2$1}`,
  REWRITE_TAC[congruence_subgroup_0; modular_group]);;

let GAMMA0_1 = prove
 (`congruence_subgroup_0 1 = group_carrier modular_group`,
  REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; INTEGER_RULE `!x:int. &1 divides x`]
  THEN SET_TAC[]);;

let FINITE_IMAGE_FACTOR = prove
 (`!(f:A->B) (r:A->C) s.
        FINITE(IMAGE r s) /\
        (!x y. x IN s /\ y IN s /\ r x = r y ==> f x = f y)
        ==> FINITE(IMAGE f s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[]
   (ISPEC `\x:A. x IN s` FUNCTION_FACTORS_LEFT_GEN)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `h:C->B`)) THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s = IMAGE h (IMAGE (r:A->C) s)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[FINITE_IMAGE]]);;

the_interface := mf_group_saved_interface;;
