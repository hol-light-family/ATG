(* ========================================================================= *)
(* Hermite normal forms of integer matrices, and Ramanujan's tau function.   *)
(*                                                                           *)
(* hecke_matrices n is the set of Hermite normal forms [a b; 0 d] with ad =  *)
(* n and 0 <= b < d. Every integer matrix of determinant n > 0 is h M with h *)
(* in SL2(Z) and a unique M in hecke_matrices n (HNF_EXISTS; existence and   *)
(* uniqueness are HECKE_MATRICES_EXISTS and HECKE_MATRICES_UNIQUE of         *)
(* Modular/hecke.ml); hnfrep n X is this M. For A in SL2(Z) the map M ->     *)
(* hact n A M, the normal form of M A, takes hecke_matrices n into itself    *)
(* (HACT) and is injective (HACT_INJ). The slash by a matrix of              *)
(* hecke_matrices n keeps a function bounded at infinity, or vanishing there *)
(* (BOUNDED_VANISHING_SLASH_HNF). The sum of the b-th powers of exp(2 pi i m *)
(* / d) over b < d is d if d divides m and 0 otherwise (ROOT_UNITY_SUM).     *)
(* rtau n is the n-th q-coefficient of Delta, with rtau 0 = 0 and rtau 1 = 1 *)
(* (RTAU_0_1). The function is called rtau since HOL already has a constant  *)
(* tau.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 41 theorems of this file are kept.  *)

needs "FLT/mf_gamma0.ml";;
let mf_hecke_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Hermite normal forms of integer matrices of positive determinant.         *)
(* ------------------------------------------------------------------------- *)

let HNF_EXISTS = prove
 (`!X n. ring_matrix_det integer_ring X = &n /\ ~(n = 0)
         ==> ?h M. h IN group_carrier modular_group /\ M IN hecke_matrices n /\
             X = ring_matrix_mul integer_ring h M`,
  MESON_TAC[HECKE_MATRICES_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* The right action of SL2(Z) on Hermite normal forms.                       *)
(* ------------------------------------------------------------------------- *)

let HNF_DET_POS = prove
 (`!n M. ~(n = 0) /\ M IN hecke_matrices n
  ==> &0 < ring_matrix_det integer_ring M`,
  SIMP_TAC[HECKE_MATRICES_DET; INT_OF_NUM_LT] THEN ARITH_TAC);;

let SL2Z_DET_POS = prove
 (`!A. A IN group_carrier modular_group
  ==> &0 < ring_matrix_det integer_ring A`,
  SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01]);;

let hnfrep = new_definition
 `hnfrep n X = @M. M IN hecke_matrices n /\
     ?h. h IN group_carrier modular_group /\
         X = ring_matrix_mul integer_ring h M`;;

let HNFREP = prove
 (`!n X. ring_matrix_det integer_ring X = &n /\ ~(n = 0)
         ==> hnfrep n X IN hecke_matrices n /\
             ?h. h IN group_carrier modular_group /\
                 X = ring_matrix_mul integer_ring h (hnfrep n X)`,
  ASM_SMT_TAC[hnfrep; HNF_EXISTS]);;

let HNFREP_UNIQUE = prove
 (`!n X h M. ~(n = 0) /\ h IN group_carrier modular_group /\
  M IN hecke_matrices n /\ X = ring_matrix_mul integer_ring h M
             ==> hnfrep n X = M`,
  ASM_SMT_TAC[hnfrep; HECKE_MATRICES_UNIQUE]);;

let hact = new_definition
 `hact n (A:mat2) M = hnfrep n (ring_matrix_mul integer_ring M A)`;;

let HACT = prove
 (`!n A M. ~(n = 0) /\ A IN group_carrier modular_group /\
  M IN hecke_matrices n
           ==> hact n A M IN hecke_matrices n /\
               ?h. h IN group_carrier modular_group /\
                   ring_matrix_mul integer_ring M A =
                       ring_matrix_mul integer_ring h (hact n A M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hact] THEN
  MATCH_MP_TAC HNFREP THEN ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
  UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
  ASM_SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; HECKE_MATRICES_DET;
               INT_MUL_RID]);;

let HACT_INJ = prove
 (`!n A M1 M2. ~(n = 0) /\ A IN group_carrier modular_group /\
  M1 IN hecke_matrices n /\ M2 IN hecke_matrices n /\
               hact n A M1 = hact n A M2
               ==> M1 = M2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`] HECKE_MATRICES_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:mat2->mat2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p"))) THEN
  SUBGOAL_THEN `!M. M IN hecke_matrices n ==> hact n A M = p M`
  ASSUME_TAC THENL
   [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL HACT) THEN
    REMOVE_THEN "p" (MP_TAC o SPEC `M:mat2`) THEN
    ASM_MESON_TAC[HECKE_MATRICES_UNIQUE; PERMUTES_IN_IMAGE];
    ASM_MESON_TAC[PERMUTES_INJECTIVE]]);;

(* ------------------------------------------------------------------------- *)
(* Behaviour at infinity of f|M for M upper triangular.                      *)
(* ------------------------------------------------------------------------- *)

let IM_HNF_MOEBIUS = prove
 (`!a b d z. Im((Cx(&a) * z + Cx(&b)) / Cx(&d)) = (&a * Im z) / &d`,
  REWRITE_TAC[IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID]);;

let BOUNDED_VANISHING_SLASH_HNF = prove
 (`!n k M f. ~(n = 0) /\ M IN hecke_matrices n
             ==> (bounded_at_infinity f
                  ==> bounded_at_infinity (modular_slash (&k) M f)) /\
                 ((f --> Cx(&0)) at_im_posinfinity
                  ==> ((modular_slash (&k) M f) --> Cx(&0))
                      at_im_posinfinity)`,
  REWRITE_TAC[IN_HECKE_MATRICES; bounded_at_infinity] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:num`
   (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 < (&a:int) /\ &0 < (&d:int)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN ASM_MESON_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`(&k):int`; `(&a):int`; `(&b):int`; `(&d):int`;
                 `f:complex->complex`; `Cx(&0)`]
    LIM_MODULAR_SLASH_UPPER_TRIANGULAR) THEN
  ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Sums of roots of unity.                                                   *)
(* ------------------------------------------------------------------------- *)

let CEXP_2PI_RATIONAL_EQ_1 = prove
 (`!m d. ~(d = 0)
         ==> (cexp(Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&d)) = Cx(&1) <=>
              d divides m)`,
  SIMP_TAC[GSYM CX_DIV; COMPLEX_ROOT_UNITY_EQ_1]);;

let ROOT_UNITY_SUM = prove
 (`!d m. ~(d = 0)
         ==> vsum {b | b < d}
                  (\b. cexp(Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&d)) pow b) =
             if d divides m then Cx(&d) else Cx(&0)`,
  REWRITE_TAC[GSYM CX_DIV; VSUM_COMPLEX_ROOT_UNITY]);;

(* ------------------------------------------------------------------------- *)
(* Ramanujan's tau function.                                                 *)
(* ------------------------------------------------------------------------- *)

let rtau = new_definition
 `rtau n = qcoefficient (&1) modular_discriminant n`;;

let RTAU_0_1 = prove
 (`rtau 0 = Cx(&0) /\ rtau 1 = Cx(&1)`,
  REWRITE_TAC[rtau; QCOEFF_DELTA_0_1]);;

let MODULAR_FORM_DELTA = prove
 (`modular_form 12 (group_carrier modular_group) modular_discriminant`,
  SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM]);;

the_interface := mf_hecke_saved_interface;;
