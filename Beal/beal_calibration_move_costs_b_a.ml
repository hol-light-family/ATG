(* ========================================================================= *)
(* SUPPORT FILE of Beal/beal_calibration_move_costs_b.ml (the archimedean    *)
(* costs of the moves, part 2): the lemmas of the proofs of part 2 that do   *)
(* not depend on its theorems. No definition.                                *)
(*                                                                           *)
(* Lemmas (names with the prefix BEAL_CAL_GS_).                              *)
(*   _H_COMPONENT, _PROJ_COMPONENT   the entries of beal_cal_gs_h s sg and   *)
(*                                   beal_cal_gs_proj s sg                   *)
(*   _IXNUMS_2, _SUM_IXNUMS_2,       the elements of ixnums 2; sums and      *)
(*     _MUL_IXNUMS_2                   matrix products over them written out *)
(*   _VSUM_LIN2                      a sum of products whose left factor is  *)
(*                                   a combination of two functions          *)
(*   _DET_I                          the determinant of a complex unit       *)
(*                                   matrix                                  *)
(*   _VSUM_DELTA_GEN                 a sum against the entries of a scalar   *)
(*                                   matrix                                  *)
(*   BEAL_CAL_GS_VSUM_RING_TAC       COMPLEX_RING after the sums that are    *)
(*                                   atoms of the goal have become variables *)
(*   _INT_HOM, _INT_SUM, _INT_DET,   the integers of a number field inside   *)
(*     _INT_MUL                        C: sums, determinants and matrix      *)
(*                                     products in ring_of_integers k are    *)
(*                                     the complex ones                      *)
(*   _BACKWARD_FACTOR_DET,           the first factor of                     *)
(*     _BACKWARD_FACTOR,               beal_cal_gs_backward k s n B:         *)
(*     _BACKWARD_ROW                   determinant 1 by a factorization, its *)
(*                                     integer entries; the last two rows of *)
(*                                     beal_cal_gs_backward k s n B (the row *)
(*                                     condition of beal_cal_trans)          *)
(*   _HOM_VSUM                       a complex embedding commutes with       *)
(*                                   finite sums                             *)
(*   _GRAM_LIM, _VOL_LIM             the Gram matrix and beal_cal_gs_vol of  *)
(*                                   a limit of matrices, for every net (the *)
(*                                   sequential form of the continuity of    *)
(*                                   beal_cal_gs_vol)                        *)
(* Inputs: Beal/beal_calibration_move_costs.ml and what it needs.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_move_costs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The entries of beal_cal_gs_h s sg and beal_cal_gs_proj s sg (unfoldings   *)
(* of the definitions).                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_H_COMPONENT = prove
 (`!s sg i x.
        i IN ixnums 2 /\ x IN beal_cal_x_coord (beal_spectral_input_m s)
        ==> beal_cal_gs_h s sg i x =
            vsum (ixnums 2)
              (\a. rmatrix_inv complex_ring (ixnums 2)
                     (beal_cal_gs_xi s sg) i a *
                   cnj (beal_cal_gs_linear s sg x a))`,
  ASM_SIMP_TAC[beal_cal_gs_h; BEAL_HERMITIAN_MUL_COMPONENT;
    TR_BASIC_FINITE_IXNUMS; RMATRIX_ADJOINT_COMPONENT]);;

let BEAL_CAL_GS_PROJ_COMPONENT = prove
 (`!s sg i j.
        i IN ixnums 2 /\ j IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_cal_gs_proj s sg i j =
            beal_cal_gs_y i j +
            vsum (beal_cal_x_coord (beal_spectral_input_m s))
                 (\l. beal_cal_gs_h s sg i l * beal_cal_gs_c s sg l j)`,
  SIMP_TAC[beal_cal_gs_proj; RMATRIX_ADD_COMPONENT; COMPLEX_RING_CLAUSES;
           BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_X_COORD_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Matrices and sums over ixnums 2; small tools.                             *)
(* ------------------------------------------------------------------------- *)

(* The elements of ixnums 2                                                  *)
let BEAL_CAL_GS_IXNUMS_2 = prove
 (`(!j. j IN ixnums 2 <=> j = Ixn 0 \/ j = Ixn 1) /\
   ~(Ixn 0 = Ixn 1) /\ ~(Ixn 1 = Ixn 0)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]);;

(* A sum of reals over ixnums 2                                              *)
let BEAL_CAL_GS_SUM_IXNUMS_2 = prove
 (`!f:idx->real. sum (ixnums 2) f = f (Ixn 0) + f (Ixn 1)`,
  GEN_TAC THEN SIMP_TAC[ixnums; SUM_IMAGE; TR_BASIC_IDX_INJ; o_DEF; NUMSEG_LT;
    ARITH_RULE `~(2 = 0) /\ 2 - 1 = 1`] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  ASM_SMT_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY]);;

(* The entries of a matrix product over ixnums 2                             *)
let BEAL_CAL_GS_MUL_IXNUMS_2 = prove
 (`!(s:idx->bool) (u:idx->bool) (a:idx->idx->complex) b i j.
        i IN s /\ j IN u
        ==> rmatrix_mul complex_ring s (ixnums 2) u a b i j =
            a i (Ixn 0) * b (Ixn 0) j + a i (Ixn 1) * b (Ixn 1) j`,
  SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT; TR_BASIC_FINITE_IXNUMS;
           BEAL_HERMITIAN_VSUM_IXNUMS_2]);;

(* A sum of products whose left factor is a combination of two functions     *)
let BEAL_CAL_GS_VSUM_LIN2 = prove
 (`!(s:idx->bool) (f0:idx->complex) f1 g a0 a1.
        FINITE s
        ==> vsum s (\l. (a0 * f0 l + a1 * f1 l) * g l) =
            a0 * vsum s (\l. f0 l * g l) + a1 * vsum s (\l. f1 l * g l)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* The determinant of a complex unit matrix                                  *)
let BEAL_CAL_GS_DET_I = prove
 (`!s:idx->bool.
        FINITE s
        ==> ring_det complex_ring s (\i j. if i = j then Cx(&1) else Cx(&0)) =
            Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s:idx->bool`] RING_DET_I) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]);;

(* A sum against the entries of a scalar matrix                              *)
let BEAL_CAL_GS_VSUM_DELTA_GEN = prove
 (`(!(s:idx->bool) a z (f:idx->complex).
        vsum s (\l. (if a = l then z else Cx(&0)) * f l) =
        if a IN s then z * f a else Cx(&0)) /\
   (!(s:idx->bool) a z (f:idx->complex).
        vsum s (\l. (if l = a then z else Cx(&0)) * f l) =
        if a IN s then z * f a else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VSUM_COMPLEX_DELTA] THEN
  ASM_SMT_TAC[FUN_EQ_THM; COMPLEX_MUL_LZERO]);;

(* COMPLEX_RING after every sum that is an atom of the goal has become a     *)
(* variable (the ring procedure does not identify alpha-equivalent atoms)    *)
let BEAL_CAL_GS_VSUM_RING_TAC : tactic =
  let gen_tac : tactic =
    fun (asl,w) ->
      let fvs = frees w in
      let ok t =
        (match t with
           Comb(Comb(Const("vsum",_),_),_) -> true
         | _ -> false) && subset (frees t) fvs in
      let t = find_term ok w in
      let x = genvar (type_of t) in
      (SPEC_TAC(t,x) THEN GEN_TAC) (asl,w) in
  REPEAT gen_tac THEN CONV_TAC COMPLEX_RING;;

(* ------------------------------------------------------------------------- *)
(* The integers of a number field inside C: the ring operations, sums,       *)
(* determinants and matrix products are the complex ones.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_INT_HOM = prove
 (`!k. beal_spectral_field k
       ==> ring_homomorphism (ring_of_integers k,complex_ring) (\x. x)`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_INT_CLAUSES; ring_homomorphism;
    COMPLEX_RING_CLAUSES]);;

let BEAL_CAL_GS_INT_SUM = prove
 (`!k (s:idx->bool) f.
        beal_spectral_field k /\ FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier (ring_of_integers k))
        ==> ring_sum (ring_of_integers k) s f = vsum s f`,
  ASM_SMT_TAC[BEAL_CAL_GS_INT_HOM; RING_HOMOMORPHISM_SUM; COMPLEX_RING_SUM;
    o_DEF; ETA_AX]);;

let BEAL_CAL_GS_INT_DET = prove
 (`!k (s:idx->bool) M.
        beal_spectral_field k /\ FINITE s /\
        (!i j. i IN s /\ j IN s
               ==> M i j IN ring_carrier (ring_of_integers k))
        ==> ring_det (ring_of_integers k) s M = ring_det complex_ring s M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:complex ring)`; `complex_ring`;
    `\x:complex. x`; `s:idx->bool`; `M:idx->idx->complex`]
   RING_DET_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[BEAL_CAL_GS_INT_HOM; ETA_AX]);;

let BEAL_CAL_GS_INT_MUL = prove
 (`!k (s:idx->bool) (t:idx->bool) (u:idx->bool) a b i j.
        beal_spectral_field k /\ FINITE t /\
        (!l. l IN t ==> a i l IN ring_carrier (ring_of_integers k) /\
                        b l j IN ring_carrier (ring_of_integers k)) /\
        i IN s /\ j IN u
        ==> rmatrix_mul (ring_of_integers k) s t u a b i j =
            vsum t (\l. a i l * b l j)`,
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; BEAL_SPECTRAL_FIELD_INT_CLAUSES;
    BEAL_SPECTRAL_FIELD_INT_CLOSED; BEAL_CAL_GS_INT_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The first factor of beal_cal_gs_backward k s n B, with its entries        *)
(* written in complex constants: determinant 1 (by a factorization),         *)
(* beal_cal_gs_backward as a product with this factor, the integer entries   *)
(* of the factor, and the last two rows of beal_cal_gs_backward k s n B.     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_BACKWARD_FACTOR_DET = prove
 (`!(m:num) (n:num) (B:idx->idx->complex).
        ring_det complex_ring (beal_cal_coord m)
          (beal_cal_mat_from_blocks
             (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))
             (ixcase (\(i:idx) (j:idx). Cx(&0))
                     (\(i:idx) (j:idx).
                        if i = j then Cx(&n) - Cx(&1) else Cx(&0)))
             (\(i:idx). ixcase (B i)
                          (\j:idx. if i = j then Cx(&1) else Cx(&0)))
             (\(i:idx) (j:idx). if i = j then Cx(&n) else Cx(&0))) =
        Cx(&1)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `S = ixcase (\(i:idx) (j:idx). Cx(&0))
               (\(i:idx) (j:idx).
                  if i = j then Cx(&n) - Cx(&1) else Cx(&0))` THEN
  ABBREV_TAC
   `E = \(i:idx). ixcase ((B:idx->idx->complex) i)
                         (\j:idx. if i = j then Cx(&1) else Cx(&0))` THEN
  ABBREV_TAC
   `P1 = beal_cal_mat_from_blocks
           (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))
           (\(i:idx) (j:idx). Cx(&0))
           (E:idx->idx->complex)
           (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))` THEN
  ABBREV_TAC
   `P2 = beal_cal_mat_from_blocks
           (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))
           (S:idx->idx->complex)
           (\(i:idx) (j:idx). Cx(&0))
           (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))` THEN
  TRANS_TAC EQ_TRANS
   `ring_det complex_ring (beal_cal_coord m)
      (rmatrix_mul complex_ring (beal_cal_coord m) (beal_cal_coord m)
         (beal_cal_coord m) (P1:idx->idx->complex) P2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN
    REWRITE_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["P1"; "P2"] THEN
    ASM_SIMP_TAC[BEAL_HERMITIAN_FROM_BLOCKS_MUL; BEAL_CAL_X_COORD_FINITE;
                 TR_BASIC_FINITE_IXNUMS; BEAL_CAL_MAT_FROM_BLOCKS;
                 COMPLEX_RING_CLAUSES; BEAL_HERMITIAN_MUL_COMPONENT;
                 BEAL_CAL_GS_VSUM_DELTA; COMPLEX_MUL_LZERO;
                 COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_ADD_RID] THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    MAP_EVERY EXPAND_TAC ["E"; "S"] THEN SIMP_TAC[beal_cal_x_coord;
      BEAL_HERMITIAN_VSUM_IXSUM; TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXCASE;
      COMPLEX_MUL_RZERO; BEAL_CAL_GS_VSUM_DELTA] THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_ADD_LID] THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SIMP_TAC[BEAL_HERMITIAN_DET_MUL; BEAL_CAL_COORD_FINITE;
           COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MAP_EVERY EXPAND_TAC ["P1"; "P2"] THEN SIMP_TAC[beal_cal_coord;
    BEAL_HERMITIAN_FROM_BLOCKS_DET_LOWER; BEAL_CAL_MAT_FROM_BLOCKS_DET;
    BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS; COMPLEX_RING_CLAUSES;
    IN_UNIV; BEAL_CAL_GS_DET_I] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_CAL_GS_BACKWARD_FACTOR = prove
 (`!k emb s (n:num) B.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
               ==> B i j IN ring_carrier (ring_of_integers k))
        ==> beal_cal_gs_backward k s n B =
            rmatrix_mul (ring_of_integers k)
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_mat_from_blocks
                 (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))
                 (ixcase (\(i:idx) (j:idx). Cx(&0))
                         (\(i:idx) (j:idx).
                            if i = j then Cx(&n) - Cx(&1) else Cx(&0)))
                 (\(i:idx). ixcase (B i)
                              (\j:idx. if i = j then Cx(&1) else Cx(&0)))
                 (\(i:idx) (j:idx). if i = j then Cx(&n) else Cx(&0)))
              (beal_cal_cipher k s) /\
            (!i j. i IN beal_cal_coord (beal_spectral_input_m s) /\
                   j IN beal_cal_coord (beal_spectral_input_m s)
                   ==> beal_cal_mat_from_blocks
                         (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))
                         (ixcase (\(i:idx) (j:idx). Cx(&0))
                                 (\(i:idx) (j:idx).
                                    if i = j then Cx(&n) - Cx(&1)
                                    else Cx(&0)))
                         (\(i:idx). ixcase (B i)
                              (\j:idx. if i = j then Cx(&1) else Cx(&0)))
                         (\(i:idx) (j:idx).
                            if i = j then Cx(&n) else Cx(&0)) i j IN
                       ring_carrier (ring_of_integers k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLOSED) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_cal_gs_backward; beal_cal_gs_shear_col];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cal_coord; beal_cal_x_coord; TR_BASIC_IN_IXSUM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[BEAL_CAL_MAT_FROM_BLOCKS; TR_BASIC_IXCASE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[]);;

let BEAL_CAL_GS_BACKWARD_ROW = prove
 (`!k emb s (n:num) B.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
               ==> B i j IN ring_carrier (ring_of_integers k))
        ==> !a j. a IN ixnums 2 /\
                  j IN beal_cal_coord (beal_spectral_input_m s)
                  ==> beal_cal_gs_backward k s n B (ixinr a) j =
                      vsum (beal_cal_x_coord (beal_spectral_input_m s))
                           (\x. ixcase (B a)
                                  (\q. if a = q then Cx(&1) else Cx(&0)) x *
                                beal_cal_cipher k s (ixinl x) j) +
                      Cx(&n) * beal_cal_cipher k s (ixinr a) j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_BACKWARD_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_CAL_GS_INT_MUL; BEAL_CAL_COORD_FINITE; BEAL_CAL_IN_COORD;
    BEAL_CAL_CIPHER; beal_cal_coord; BEAL_HERMITIAN_VSUM_IXSUM;
    BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS; BEAL_CAL_MAT_FROM_BLOCKS;
    BEAL_CAL_GS_VSUM_DELTA_GEN]);;

(* ------------------------------------------------------------------------- *)
(* A complex embedding of a number field inside C commutes with finite sums. *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_HOM_VSUM = prove
 (`!k g (s:idx->bool) f.
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) g /\
        FINITE s /\ (!x. x IN s ==> f x IN ring_carrier k)
        ==> vsum s f IN ring_carrier k /\
            g (vsum s f) = vsum s (\x. g (f x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  SPEC_TAC(`s:idx->bool`,`s:idx->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* The Gram matrix and vol of a limit of matrices, for every net (the        *)
(* sequential form of the continuity of vol).                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_GRAM_LIM = prove
 (`!(net:A net) X Y (B:A->idx->idx->complex) A0.
        FINITE Y /\
        (!i j. i IN X /\ j IN Y ==> ((\n. B n i j) --> A0 i j) net)
        ==> !x x'. x IN X /\ x' IN X
                   ==> ((\n. beal_cal_gs_gram X Y (B n) x x') -->
                        beal_cal_gs_gram X Y A0 x x') net`,
  ASM_SIMP_TAC[BEAL_CAL_GS_GRAM_COMPONENT; LIM_VSUM; LIM_COMPLEX_MUL;
    LIM_CNJ]);;

let BEAL_CAL_GS_VOL_LIM = prove
 (`!(net:A net) X Y (B:A->idx->idx->complex) A0.
        FINITE X /\ FINITE Y /\
        ~(ring_det complex_ring X (beal_cal_gs_gram X Y A0) = Cx(&0)) /\
        (!i j. i IN X /\ j IN Y ==> ((\n. B n i j) --> A0 i j) net)
        ==> ((\n. beal_cal_gs_vol X Y (B n)) ---> beal_cal_gs_vol X Y A0)
            net`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_gs_vol; real_div] THEN
  MATCH_MP_TAC REALLIM_RMUL THEN
  SUBGOAL_THEN
   `((\n. norm (ring_det complex_ring X
                  (beal_cal_gs_gram X Y ((B:A->idx->idx->complex) n)))) --->
     norm (ring_det complex_ring X (beal_cal_gs_gram X Y A0))) (net:A net)`
  ASSUME_TAC THENL
   [REWRITE_TAC[TENDSTO_REAL; o_DEF] THEN MATCH_MP_TAC LIM_NORM THEN
    MATCH_MP_TAC BEAL_HERMITIAN_DET_LIM THEN ASM_SMT_TAC[BEAL_CAL_GS_GRAM_LIM];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n:A. log (norm (ring_det complex_ring X
                 (beal_cal_gs_gram X Y ((B:A->idx->idx->complex) n))))` THEN
  ASM_SMT_TAC[REALLIM_EVENTUALLY_LBOUND; EVENTUALLY_MONO;
    LIB_RLOG_POS; REALLIM_REAL_CONTINUOUS_FUNCTION; REAL_CONTINUOUS_AT_LOG;
      COMPLEX_NORM_NZ]);;

type_invention_error := false;;
