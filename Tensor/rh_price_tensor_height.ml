(* ========================================================================= *)
(* A tensor profile with a height obstruction. The diagonal estimates        *)
(* (assembled into RH_PRICE_HEIGHT_NO_CROSSING) give, with the geometric     *)
(* price bounds and transference, the planar price over every number field   *)
(* (TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE); cube amplification of these       *)
(* estimates provides the tensor height obstruction                          *)
(* (RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION).                                     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_schanuel_tensor_height_obstruction.ml, *)
(* Tensor/tr_schanuel_cube_amplification.ml and                              *)
(* Tensor/tr_schanuel_tensor_height_existence.ml).                           *)
(* - No proposition names the tensor height obstruction: it is the           *)
(*   statement of RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION.                        *)
(* - RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION is proved here, behind     *)
(*   that theorem, which it cites instead of having the obstruction as a     *)
(*   hypothesis; for its lemmas this file also needs                         *)
(*   Tensor/rh_price_height_profile.ml.                                      *)
(* - RH_PRICE_HEIGHT_NO_CROSSING is the assembly of the diagonal steps. It   *)
(*   states the formula ~tr_tensor_diagonal_crossing_rule, which no          *)
(*   proposition names, and it has no hypothesis: its proof cites            *)
(*   TR_TENSOR_DIAGONAL_DIAGONAL_IMPOSSIBLE                                  *)
(*   (Tensor/tr_tensor_diagonal_final.ml),                                   *)
(*   TR_TENSOR_DIAGONAL_COMPRESSION_IMPLIES_PHASE_A_ASSEMBLY_STEP            *)
(*   (Tensor/tr_tensor_diagonal_phase_a.ml),                                 *)
(*   TR_TENSOR_DIAGONAL_PATCH_IMPLIES_COMPRESSION_ASSEMBLY_STEP              *)
(*   (Tensor/tr_tensor_diagonal_grammar_step.ml),                            *)
(*   TR_TENSOR_DIAGONAL_CROSSING_IMPLIES_PATCH_ASSEMBLY_STEP                 *)
(*   (Tensor/tr_tensor_diagonal_patch_finish.ml) and                         *)
(*   TR_TENSOR_DIAGONAL_RECUT_ASSEMBLY_STEP                                  *)
(*   (Tensor/tr_tensor_diagonal_phase_b_output.ml). This file loads the      *)
(*   files of the facts that its proof cites.                                *)
(* - TR_TENSOR_TROPICAL_SQUARE_NON_TREE and                                  *)
(*   TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK are proved here, behind          *)
(*   RH_PRICE_HEIGHT_NO_CROSSING and in front of their use. They have no     *)
(*   hypothesis for it: TR_TENSOR_TROPICAL_SQUARE_NON_TREE cites it.         *)
(* - No proposition names the block obstruction: it is the statement of      *)
(*   TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK.                                 *)
(* - TR_TENSOR_ROBUST_FORBID_TILE_TABLE,                                     *)
(*   TR_TENSOR_ROBUST_NOT_READY_OF_DISCOUNT and                              *)
(*   TR_TENSOR_ROBUST_ROBUST_PRICE are proved here, behind the block         *)
(*   obstruction. They have no hypothesis for it:                            *)
(*   TR_TENSOR_ROBUST_FORBID_TILE_TABLE cites                                *)
(*   TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK. The robust price itself is      *)
(*   RH_PRICE_HEIGHT_TENSOR_ROBUST. For the lemmas of these proofs this      *)
(*   file also needs Tensor/tr_tensor_robust_amplify_price.ml.               *)
(* - TR_SCHANUEL_TENSOR_PRICE_SQUARE_FAR, _SQUARE_NON_TREE and               *)
(*   TR_SCHANUEL_TENSOR_PRICE_PLANE are proved here, behind the robust       *)
(*   price and in front of their use. They have no hypothesis for it:        *)
(*   TR_SCHANUEL_TENSOR_PRICE_SQUARE_FAR cites                               *)
(*   RH_PRICE_HEIGHT_TENSOR_ROBUST. No proposition names the robust price:   *)
(*   that theorem states it (encoding: Tensor/tr_tensor_robust_spec.ml).     *)
(* - The planar price over every number field is the theorem                 *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE, proved here from                  *)
(*   TR_SCHANUEL_TENSOR_PRICE_PLANE; TR_SCHANUEL_CUBE_BASE and               *)
(*   TR_SCHANUEL_CUBE_OF_ESTIMATES are proved here, behind it and in front   *)
(*   of their use: they do not have the planar price as a hypothesis.        *)
(* - The wire laws over the arithmetic field are the theorem                 *)
(*   TR_SCHANUEL_TENSOR_PRICE_WIRELAWS of                                    *)
(*   Tensor/tr_schanuel_tensor_price_mask.ml, cited by                       *)
(*   TR_SCHANUEL_CUBE_PLANE_GEOMETRY (Tensor/tr_schanuel_cube_geodesic.ml):  *)
(*   TR_SCHANUEL_CUBE_OF_ESTIMATES has no price law as a hypothesis.         *)
(* - No proposition names the cube amplification: it is the statement of     *)
(*   TR_SCHANUEL_CUBE_OF_ESTIMATES (encoding:                                *)
(*   Tensor/tr_schanuel_cube_basic.ml).                                      *)
(* - RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION has no hypothesis for the cube       *)
(*   amplification: it cites TR_SCHANUEL_CUBE_OF_ESTIMATES at the type       *)
(*   complex. The lemma of its proof is TR_SCHANUEL_CUBE_GEODESIC_PULL_ID    *)
(*   of Tensor/tr_schanuel_cube_geodesic.ml.                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_obstruction.ml";;
needs "Tensor/tr_arith_geometry_transference.ml";;
needs "Tensor/tr_schanuel_tensor_price_square.ml";;
needs "Tensor/tr_schanuel_tensor_height_existence.ml";;
needs "Tensor/tr_schanuel_cube_amplification.ml";;
needs "Tensor/tr_tensor_diagonal_disk_panel.ml";;
needs "Tensor/tr_tensor_diagonal_disk_routing.ml";;
needs "Tensor/tr_tensor_diagonal_final.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_step.ml";;
needs "Tensor/tr_tensor_diagonal_host_simulate.ml";;
needs "Tensor/tr_tensor_diagonal_patch_finish.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a.ml";;
needs "Tensor/tr_tensor_diagonal_phase_b_output.ml";;
needs "Tensor/tr_tensor_diagonal_separator_construction.ml";;
needs "Tensor/tr_tensor_diagonal_separator_meso.ml";;
needs "Tensor/tr_tensor_diagonal_separator_numeric.ml";;
needs "Tensor/tr_tensor_diagonal_separator_tree.ml";;
needs "Tensor/tr_tensor_robust_final.ml";;
needs "Tensor/tr_tensor_tropical_crossing.ml";;
needs "Tensor/tr_tensor_wire_geometry_crossing.ml";;
needs "Tensor/tr_tensor_wire_geometry_kirsz.ml";;
needs "Tensor/rh_price_height_profile.ml";;
needs "Tensor/tr_tensor_robust_amplify_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_HEIGHT_NO_CROSSING = prove
 (`~tr_tensor_diagonal_crossing_rule`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_COMPRESSION_IMPLIES_PHASE_A_ASSEMBLY_STEP;
    TR_TENSOR_DIAGONAL_PATCH_IMPLIES_COMPRESSION_ASSEMBLY_STEP;
    TR_TENSOR_DIAGONAL_RECUT_ASSEMBLY_STEP; TR_TENSOR_DIAGONAL_CROSSING_IMPLIES_PATCH_ASSEMBLY_STEP;
    TR_TENSOR_DIAGONAL_DIAGONAL_IMPOSSIBLE]);;

let TR_TENSOR_TROPICAL_SQUARE_NON_TREE = prove
 (`?d. tr_tensor_tropical_wire_family tr_tensor_tropical_mode_mod
             {0,1,2,3} d /\
           tr_tensor_wire_geometry_non_tree {0,1,2,3} d`,
  MP_TAC RH_PRICE_HEIGHT_NO_CROSSING THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM;
                                       tr_tensor_tropical_wire_family]) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_crossing_rule` (fun th -> ASM_SMT_TAC[th]) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SQUARE_CROSSING_RULE THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_SQUARE_TX]);;

(* ------------------------------------------------------------------------- *)
(* The block obstruction.                                                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK = prove
 (`!(W:(real^2)wires) delta.
     &0 < delta
     ==> ~(!p ent. &0 < ent ==> tr_tensor_block_discount W delta p ent)`,
  MP_TAC TR_TENSOR_TROPICAL_SQUARE_NON_TREE THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->num->real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:I`] TR_TENSOR_TROPICAL_OBSTRUCTION) THEN
  ASM_REWRITE_TAC[num_INFINITE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:num`,`:A`; `:num`,`:I`]
    TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SMT_TAC[num_INFINITE; TR_TENSOR_TROPICAL_WIRE_FAMILY; FINITE_INSERT; FINITE_EMPTY]);;

let TR_TENSOR_ROBUST_FORBID_TILE_TABLE = prove
 (`!(Ir:B->bool) (J:C->bool) (L:(real^2)layout) Y w r al be delta.
        FINITE Ir /\ ~(Ir = {}) /\ FINITE J /\ ~(J = {}) /\
        tr_tensor_robust_amplifies L Y r w /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
               ~(Y x = Cx(&0)) /\ ~(Y y = Cx(&0)) ==> r x y) /\
        &0 <= al /\ &0 <= be /\ &0 < delta
        ==> ?N. !n. N <= n
                    ==> !Tb. tr_tensor_robust_table_ready Ir J Tb
                               (tr_tensor_layout_pow L n)
                               (\x. ~(tr_tensor_tpow complex_ring Y n x = Cx(&0)))
                               (\x y. !i. i < n
                                          ==> r (ixapp {i | i < n} x i)
                                                (ixapp {i | i < n} y i))
                             ==> ~tr_tensor_robust_table_plan Ir J Tb
                                    (tr_tensor_layout_pow L n)
                                    (\x. ~(tr_tensor_tpow complex_ring Y n x =
                                           Cx(&0)))
                                    ((w - &3 * delta) * &n) al be`,
REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["fi";"ine";"fj";"jne";"amp";"hr";"al";"be";"dl"] (CONJUNCTS th))) THEN
  USE_THEN "amp" (MP_TAC o SPEC `delta:real` o REWRITE_RULE[tr_tensor_robust_amplifies]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(real^2)wires` (X_CHOOSE_THEN `N0:num` (LABEL_TAC "ampW"))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `ent:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "ent") (LABEL_TAC "nodisc")))) THEN
  MP_TAC(SPEC `(al * (&p + &2 * ent + tr_tensor_bits (tr_tensor_wires_index (W:(real^2)wires))) +
                be * &p) / delta` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (LABEL_TAC "m")) THEN
  USE_THEN "ampW" (MP_TAC o SPEC `N0 + m + 1`) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_robust_amplifier] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:idx->bool` (X_CHOOSE_THEN `H:idx->bool`
    (X_CHOOSE_THEN `place:idx->real^2->real^2` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC `tr_tensor_bits (cartesian_product (U:idx->bool) (\k. Ir:B->bool) CROSS
                               cartesian_product U (\k. J:C->bool)) /
               (ent * &(CARD (H:idx->bool)))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:num` (LABEL_TAC "m2")) THEN
  EXISTS_TAC `m2 + 1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `Tb:(B,C)tr_tensor_robust_table` THEN REPEAT DISCH_TAC THEN
  USE_THEN "nodisc" MP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_AMPLIFY_FORBID_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`Ir:B->bool`; `J:C->bool`; `L:(real^2)layout`; `Y:idx->complex`; `w:real`;
    `r:idx->idx->bool`; `al:real`; `be:real`; `N0 + m + 1`; `U:idx->bool`;
    `H:idx->bool`; `place:idx->real^2->real^2`; `n:num`;
    `Tb:(B,C)tr_tensor_robust_table`] THEN
  ASM_REWRITE_TAC[] THEN
REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    REMOVE_THEN "m" MP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE] THEN ARITH_TAC;
    UNDISCH_TAC `m2 + 1 <= n` THEN ARITH_TAC;
    SUBGOAL_THEN `&0 < ent * &(CARD (H:idx->bool))` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LT_MUL; CARD_EQ_0]; ALL_TAC] THEN
    REMOVE_THEN "m2" MP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC(REAL_ARITH
     `a * (e * h) <= b * (e * h) ==> a * (e * h) <= e * b * h`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL]]);;

let TR_TENSOR_ROBUST_NOT_READY_OF_DISCOUNT = prove
 (`!(L:(real^2)layout) Y w r u v g h.
        tr_tensor_is_target L Y w /\ tr_tensor_tp dist L Y w /\
        tr_tensor_robust_amplifies L Y r w /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
               ~(Y x = Cx(&0)) /\ ~(Y y = Cx(&0)) ==> r x y) /\
        &0 < g /\ &0 <= h /\ &u * h < &v * g
        ==> ?N. !n. N <= n
                    ==> !Z D.
                          tr_tensor_tp dist (tr_tensor_layout_pow L n) Z
                            ((w - g) * &n) /\
                          tr_tensor_tp dist (tr_tensor_layout_pow L n) D
                            ((w + h) * &n) /\
                          (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
                               ==> tr_tensor_robust_div_by (Z x) (--(&(u * n)))) /\
                          (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
                               ==> tr_tensor_robust_div_by (D x) (&(v * n)))
                          ==> ~tr_tensor_robust_table_ready (:bool) (:bool option)
                                 (tr_tensor_robust_table_split_table
                                    (tr_tensor_tpow complex_ring Y n) Z D n
                                    (--(&(u * n))) (&(v * n)))
                                 (tr_tensor_layout_pow L n)
                                 (\x. ~(tr_tensor_tpow complex_ring Y n x = Cx(&0)))
                                 (\x y. !i. i < n
                                            ==> r (ixapp {i | i < n} x i)
                                                  (ixapp {i | i < n} y i))`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:real`; `h:real`; `&u`; `&v`] TR_TENSOR_ROBUST_SLOPE) THEN
  ASM_REWRITE_TAC[REAL_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`(:bool)`; `(:bool option)`; `L:(real^2)layout`; `Y:idx->complex`;
                 `w:real`; `r:idx->idx->bool`; `a:real`; `b:real`; `a / &4`]
    TR_TENSOR_ROBUST_FORBID_TILE_TABLE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_ROBUST_TABLE_UNIV_BOOL_OPTION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN EXISTS_TAC `N0 + 8` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `tr_tensor_robust_table_split_table (tr_tensor_tpow complex_ring (Y:idx->complex) n)
      Z D n (--(&(u * n))) (&(v * n))`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tr_tensor_is_target (tr_tensor_layout_pow (L:(real^2)layout) n)
                  (tr_tensor_tpow complex_ring Y n) (w * &n)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_IS_TARGET_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_robust_table_plan] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_TOTAL; TR_TENSOR_ROBUST_TARGET_IND];
    ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_DIVISIBLE; TR_TENSOR_IS_TARGET_ZERO_OR_ONE];
    MATCH_MP_TAC TR_TENSOR_ROBUST_TABLE_PRICED_MONO THEN
    EXISTS_TAC `(w - a) * &n + &2 * a` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_PRICED THEN
      MAP_EVERY EXISTS_TAC [`g:real`; `h:real`] THEN
      ASM_SMT_TAC[TR_TENSOR_TP_TPOW];
      SUBGOAL_THEN `&8 <= &n` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `a * &8 <= a * &n` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      REAL_ARITH_TAC]]);;

let TR_TENSOR_ROBUST_ROBUST_PRICE = prove
 (`(!(L:(real^2)layout) Y w.
       tr_tensor_is_target L Y w ==> tr_tensor_tp dist L Y w)
   ==>
    !(L:(real^2)layout) Y w u v g h.
      tr_tensor_is_target L Y w /\ &0 < g /\ &0 <= h /\ &u * h < &v * g
      ==> ?N. !n. N <= n
                  ==> ~(?Z D.
                          tr_tensor_tp dist (tr_tensor_layout_pow L n) Z
                            ((w - g) * &n) /\
                          tr_tensor_tp dist (tr_tensor_layout_pow L n) D
                            ((w + h) * &n) /\
                          (!x. x IN ixpow (tr_tensor_layout_fmt L) n
                               ==> ?c:int. Z x = Cx(real_of_int c) /
                                                 Cx(&2) pow (u * n)) /\
                          (!x. x IN ixpow (tr_tensor_layout_fmt L) n
                               ==> ?c:int. D x = Cx(&2) pow (v * n) *
                                                 Cx(real_of_int c)) /\
                          sum (ixpow (tr_tensor_layout_fmt L) n)
                              (\x. norm(tr_tensor_tpow complex_ring Y n x -
                                        Z x - D x))
                          <= inv(&2 pow n))`,
STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`L:(real^2)layout`; `Y:idx->complex`; `w:real`;
                 `tr_tensor_robust_confusable (\x. ~((Y:idx->complex) x = Cx(&0)))`;
                 `u:num`; `v:num`; `g:real`; `h:real`]
    TR_TENSOR_ROBUST_NOT_READY_OF_DISCOUNT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_HAS_AMPLIFIERS; tr_tensor_robust_confusable]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Z:idx->complex`; `D:idx->complex`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_ROBUST_AMPLIFY_DIV_BY_NEG;
     TR_TENSOR_ROBUST_AMPLIFY_DIV_BY_POS];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_TABLE_CONTROLLED_READY THEN
  REWRITE_TAC[FINITE_BOOL;
              CONJUNCT1(CONJUNCT2 TR_TENSOR_ROBUST_TABLE_UNIV_BOOL_OPTION)] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_AMPLIFY_CONTROLLED_MONO THEN
  EXISTS_TAC `tr_tensor_robust_confusable
                (\x. ~(tr_tensor_tpow complex_ring (Y:idx->complex) n x = Cx(&0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_CONTROLLED THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_IS_TARGET_POW;
      TR_TENSOR_IS_TARGET_ZERO_OR_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_robust_confusable] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISJ2_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_tpow]) THEN
    RULE_ASSUM_TAC(SIMP_RULE[TR_TENSOR_ROBUST_TPI_NE_ZERO; FINITE_NUMSEG_LT;
                             IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[]]);;

let RH_PRICE_HEIGHT_TENSOR_ROBUST = prove
 (`!(L:(real^2)layout) Y w u v g h.
      tr_tensor_is_target L Y w /\ &0 < g /\ &0 <= h /\ &u * h < &v * g
      ==> ?N. !n. N <= n
                  ==> ~(?Z D.
                          tr_tensor_tp dist (tr_tensor_layout_pow L n) Z
                            ((w - g) * &n) /\
                          tr_tensor_tp dist (tr_tensor_layout_pow L n) D
                            ((w + h) * &n) /\
                          (!x. x IN ixpow (tr_tensor_layout_fmt L) n
                               ==> ?c:int. Z x = Cx(real_of_int c) /
                                                 Cx(&2) pow (u * n)) /\
                          (!x. x IN ixpow (tr_tensor_layout_fmt L) n
                               ==> ?c:int. D x = Cx(&2) pow (v * n) *
                                                 Cx(real_of_int c)) /\
                          sum (ixpow (tr_tensor_layout_fmt L) n)
                              (\x. norm(tr_tensor_tpow complex_ring Y n x -
                                        Z x - D x))
                          <= inv(&2 pow n))`,
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_ROBUST_PRICE; TR_TENSOR_IS_TARGET_TP]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_FAR = prove
 (`?N. !n V.
          N <= n /\
          tr_tensor_dual_subspace
            (ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n) V /\
          tr_schanuel_tensor_price_square_good_space n V
          ==> tr_schanuel_tensor_price_square_gap n V`,
  MP_TAC RH_PRICE_HEIGHT_TENSOR_ROBUST THEN
  DISCH_THEN(MP_TAC o SPECL
   [`tr_schanuel_tensor_price_square_layout`;
    `tr_schanuel_tensor_price_square_y`; `&10`; `22`; `400`; `&1`; `&18`]) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_TARGET] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_square_gap] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:idx->int` (X_CHOOSE_THEN `d:idx->int`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `\i. Cx(real_of_int((z:idx->int) i)) / Cx(&2) pow (22 * n)` THEN
  EXISTS_TAC `\i. Cx(&2) pow (400 * n) * Cx(real_of_int((d:idx->int) i))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o
      REWRITE_RULE[tr_schanuel_tensor_price_square_good_space]) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [tr_tensor_dual_subspace]) THEN
    DISCH_THEN(MP_TAC o SPECL [`inv(Cx(&2) pow (22 * n))`;
                               `\i. Cx(real_of_int((z:idx->int) i))`]) THEN
    ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_SYM];
    MP_TAC(ISPECL [`dist:real^2#real^2->real`;
                   `tr_tensor_layout_pow tr_schanuel_tensor_price_square_layout n`;
                   `&7`;
                   `\i. Cx(&2) pow (400 * n) * Cx(real_of_int((d:idx->int) i))`]
      TR_TENSOR_TP_FORMAT) THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_WIDTH; TR_TENSOR_LAYOUT_REL_POW;
      TR_SCHANUEL_TENSOR_PRICE_SQUARE_BITS_I];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_LE; TR_SCHANUEL_TENSOR_PRICE_SQUARE_CARD_I; TR_SCHANUEL_TENSOR_PRICE_SQUARE_YNC;
    CX_POW; CX_DIV; CX_MUL; CX_SUB; COMPLEX_NORM_CX; SUM_CONST;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_FAR_ARITH]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_NON_TREE = prove
 (`?p. tr_schanuel_tensor_price_is_price rational_field p /\
           tr_tensor_wire_geometry_non_tree tr_schanuel_tensor_price_square_s
             (tr_schanuel_tensor_price_price_d rational_field p)`,
  X_CHOOSE_THEN `N1:num` (LABEL_TAC "far")
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_FAR THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_SQUARE_BUY) THEN
  MP_TAC(ISPECL [`rational_field`; `tr_schanuel_tensor_price_square_alphabet`;
                 `tr_schanuel_tensor_price_square_cross`;
                 `tr_schanuel_tensor_price_square_stock`]
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MASK) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; TR_SCHANUEL_TENSOR_PRICE_SQUARE_ALPHABET_OBJ;
    CONJUNCT2(CONJUNCT2 TR_SCHANUEL_TENSOR_PRICE_SQUARE_CROSS_EQ);
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_LIVE; TR_SCHANUEL_TENSOR_PRICE_SQUARE_RECEIVES;
    tr_schanuel_tensor_price_rate] THEN
  DISCH_THEN(MP_TAC o SPECL [`&413`; `&1 / &8`]) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((num)layout#(idx->real))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N:num` (LABEL_TAC "db"))))) THEN
  ABBREV_TAC `n = N + N1 + 1` THEN
  SUBGOAL_THEN `0 < n /\ N <= n /\ N1 <= n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "db" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[tr_schanuel_tensor_price_dual_bound]
    THEN
  DISCH_THEN(MP_TAC o SPECL
   [`FST (tr_schanuel_tensor_price_raw_power rational_field
            tr_schanuel_tensor_price_square_diagonal n)`;
    `SND (tr_schanuel_tensor_price_raw_power rational_field
            tr_schanuel_tensor_price_square_diagonal n)`]) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_POWER_FACTS; tr_schanuel_tensor_price_tests] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(idx->real)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "test"))))) THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> (!i. i IN ixpow (tr_tensor_layout_fmt
                               tr_schanuel_tensor_price_square_layout) n
                 ==> w i IN ring_carrier rational_field /\
                     tr_schanuel_tensor_price_short_entry rational_field
                       (&4 * &n) (w i)) /\
            tr_tensor_tp dist
              (tr_tensor_layout_pow tr_schanuel_tensor_price_square_layout n)
              (\i. Cx(w i)) (&8 * &n)`
  (LABEL_TAC "wf") THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_W_FACTS];
    ALL_TAC] THEN
  ABBREV_TAC
   `V = {x | ?c. !i. i IN ixpow (tr_tensor_layout_fmt
                                   tr_schanuel_tensor_price_square_layout) n
                     ==> x i = vsum (W:(idx->real)->bool)
                                    (\w. c w * Cx(w i))}` THEN
  SUBGOAL_THEN
   `tr_tensor_dual_subspace
      (ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n)
      (V:(idx->complex)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_SPAN_SUBSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_square_gap n (V:(idx->complex)->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_SPAN_GOOD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_SQUARE_NEEDLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:idx->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "ann")))) THEN
  REWRITE_TAC[] THEN
  REMOVE_THEN "test" (MP_TAC o SPEC `f:idx->real`) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN
  SUBGOAL_THEN
   `!g:idx->real.
        (!i. i IN ixpow (tr_tensor_layout_fmt
                           tr_schanuel_tensor_price_square_layout) n
             ==> g i IN ring_carrier rational_field)
        ==> ring_sum rational_field
              (ixpow (tr_tensor_layout_fmt
                        tr_schanuel_tensor_price_square_layout) n)
              (\x. f x * g x) =
            sum (ixpow (tr_tensor_layout_fmt
                          tr_schanuel_tensor_price_square_layout) n)
              (\x. f x * g x)`
  (LABEL_TAC "rs") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RATIONAL_FIELD_SUM THEN
    REWRITE_TAC[IN_RATIONAL_FIELD] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS RATIONAL_CLOSED)) THEN
    ASM_SIMP_TAC[GSYM IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a /\ (b ==> c)) ==> ((a ==> b) ==> c)`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:idx->real` THEN DISCH_TAC THEN
    USE_THEN "wf" (MP_TAC o SPEC `w:idx->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "rs" (MP_TAC o SPEC `w:idx->real`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ann" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "V" THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_SPAN_MEM];
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_SQUARE_POWER_FACTS]]);;

let TR_SCHANUEL_TENSOR_PRICE_PLANE = prove
 (`!k:A ring.
        field k /\ ring_char k = 0
        ==> ?q:(real^2)layout#(idx->A)->real.
                tr_schanuel_tensor_price_is_price k q /\
                !a b. tr_schanuel_tensor_price_price_d k q a b = dist(a,b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC TR_SCHANUEL_TENSOR_PRICE_SQUARE_NON_TREE THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(num)layout#(idx->real)->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rational_field`; `p:(num)layout#(idx->real)->real`;
                 `tr_schanuel_tensor_price_square_s`]
    TR_SCHANUEL_CUBE_GEODESIC_PLANE) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_GEOMETRY; tr_schanuel_tensor_price_square_s;
    FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:(real^2)layout#(idx->real)->real`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_SQUARE_RAT_EMBED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `sg:real->A`) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `sg:real->A`;
                 `q0:(real^2)layout#(idx->real)->real`]
    TR_SCHANUEL_TENSOR_PRICE_EXTEND_FIELD) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENDED_D; FIELD_RATIONAL_FIELD]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE = prove
 (`!k:A ring.
        number_field k
        ==> ?p:(real^2)layout#(idx->A)->real.
                tr_schanuel_tensor_price_is_price k p /\
                !a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PLANE; NUMBER_FIELD_IMP_FIELD; number_field]);;

let TR_SCHANUEL_CUBE_BASE = prove
 (`!k:A ring.
        number_field k /\
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2)
        ==> ?H. tr_schanuel_cube_base k H`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_PLANE_MINIMAL; TR_SCHANUEL_CUBE_COMPACT_PLANE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE; MEMBER_NOT_EMPTY; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
    tr_schanuel_cube_base]);;

let TR_SCHANUEL_CUBE_OF_ESTIMATES = prove
 (`!(k:A ring) (sg:A->complex).
      number_field k /\ ring_homomorphism (k,complex_ring) sg
      ==> ?H:(real^2)layout#(idx->A)->real.
            tr_schanuel_tensor_price_is_price k H /\
            (!a b. tr_schanuel_tensor_price_price_d k H a b = dist(a,b)) /\
            tr_schanuel_cube_square (:real^2) (:(real^2->num)+((real^2)option))
              (:real^2->num) (:real^2->num) k H /\
            ?rho:(real^2)layout->(idx->complex)->real.
              tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho /\
              tr_period_relations_score_conic rho /\
              !(L:(real^2)layout) (TT:idx->A).
                ~(tr_tensor_layout_fmt L = {}) /\
                (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
                ==> rho L (\x. sg (TT x)) =
                    tr_schanuel_tensor_price_price_rho k H
                      (tr_schanuel_tensor_price_raw_obj k (L,TT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `tr_schanuel_cube_geodesic_geometry (k:A ring) (:real^2) (:real^2) /\
    tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+real^2) /\
    tr_schanuel_cube_geodesic_geometry k
      (:(((real^2->num)+((real^2)option))+(real^2->num)) tr_schanuel_cube_geodesic_term) (:(((real^2->num)+((real^2)option))+(real^2->num)) tr_schanuel_cube_geodesic_term) /\
    tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
    tr_schanuel_cube_geodesic_geometry k
      (:(((real^2->num)+((real^2)option))+(real^2->num)) tr_schanuel_cube_geodesic_term->bool)
      (:((((real^2->num)+((real^2)option))+(real^2->num)) tr_schanuel_cube_geodesic_term->bool)+real^2) /\
    tr_schanuel_cube_geodesic_geometry k
      (:(idx)tr_schanuel_cube_geodesic_term) (:(idx)tr_schanuel_cube_geodesic_term) /\
    tr_schanuel_cube_geodesic_geometry k
      (:(idx)tr_schanuel_cube_geodesic_term->bool)
      (:((idx)tr_schanuel_cube_geodesic_term->bool)+real^2) /\
    tr_schanuel_cube_geodesic_geometry k
      (:(idx)tr_schanuel_cube_geodesic_term->bool)
      (:((idx)tr_schanuel_cube_geodesic_term->bool)+(((real^2->num)+((real^2)option))+(real^2->num)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_PLANE_GEOMETRY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_cube_geodesic_geometry complex_ring (:real^2) (:real^2) /\
    tr_schanuel_cube_geodesic_geometry complex_ring (:real^2) (:real^2+real^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_PLANE_GEOMETRY; FIELD_COMPLEX_RING; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_BASE; tr_schanuel_cube_base; TR_SCHANUEL_CUBE_REDUCTION;
    TR_SCHANUEL_CUBE_AMPLIFICATION_WINS; TR_SCHANUEL_CUBE_BASE_PROFILE]);;

let RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION = prove
 (`!Kc:complex->bool.
       number_field (subfield_generated complex_ring Kc) /\
       ii IN ring_carrier (subfield_generated complex_ring Kc)
       ==> ?rho:(real^2)layout->(idx->complex)->real.
             tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho /\
             tr_period_relations_score_conic rho /\
             tr_schanuel_thermal_price_height
               (subfield_generated complex_ring Kc) rho`,
  MP_TAC(INST_TYPE [`:complex`,`:A`] TR_SCHANUEL_CUBE_OF_ESTIMATES) THEN
  DISCH_TAC THEN X_GEN_TAC `Kc:complex->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`subfield_generated complex_ring Kc`; `I:complex->complex`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(real^2)layout#(idx->complex)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `rho:(real^2)layout->(idx->complex)->real`
          STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `rho:(real^2)layout->(idx->complex)->real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_HEIGHT_OF_FENCE THEN
  EXISTS_TAC `H:(real^2)layout#(idx->complex)->real` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`L:(real^2)layout`; `v:idx->complex`]) THEN
    ASM_REWRITE_TAC[I_THM; ETA_AX];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_FENCE_PLANE; TR_SCHANUEL_TENSOR_HEIGHT_FENCE_SQUARE;
    TR_SCHANUEL_CUBE_GEODESIC_PULL_ID]);;

let RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION = prove
 (`!Kc:complex->bool.
        number_field (subfield_generated complex_ring Kc) /\
        ii IN ring_carrier (subfield_generated complex_ring Kc)
        ==> ?H:(real^2)layout->(idx->complex)->real option.
              rh_cold_price (subfield_generated complex_ring Kc) H /\
              rh_price_height_arch_only (subfield_generated complex_ring Kc) H /\
              rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H`,
  REPEAT STRIP_TAC THEN
  MP_TAC RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION THEN
  DISCH_THEN(MP_TAC o SPEC `Kc:complex->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:(real^2)layout->(idx->complex)->real`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rh_price_height_profile_fee rho` THEN
  ASM_SIMP_TAC[RH_PRICE_HEIGHT_PROFILE_ARCH_ONLY;
               RH_PRICE_HEIGHT_PROFILE_TP_UPPER] THEN
  SUBGOAL_THEN
   `rh_price_restrict (rh_price_height_profile_fee rho) (I:complex->complex) =
    rh_price_height_profile_fee rho`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_PRICE_RESTRICT_VAL; I_THM; ETA_AX]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_COLD_PRICE_RESTRICT; RH_PRICE_HEIGHT_PROFILE_COLD;
    RING_HOMOMORPHISM_SUBFIELD_INCLUSION; NUMBER_FIELD_IMP_FIELD]);;
