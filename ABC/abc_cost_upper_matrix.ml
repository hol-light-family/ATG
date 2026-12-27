(* ========================================================================= *)
(* An upper price of a matrix placed on two sites is at most the distance    *)
(* times the log of its rank (left and right multiplication give a layout    *)
(* restriction of a wire of the rank).                                       *)
(*                                                                           *)
(*   ABC_COST_UPPER_PRICE_MATRIX_OF_RANK_LE     the bound                    *)
(*                                                                           *)
(* Encoding (that of ABC/abc_cost_upper_defs.ml and                          *)
(* Tensor/tr_matrix_approx_defs.ml).                                         *)
(* - An upper price is its predicate cheap with                              *)
(*   abc_cost_upper_price k cheap; that the tensor TT on the layout L is     *)
(*   cheap at the cost b is cheap L TT b.                                    *)
(* - The matrix is TT:idx->idx->A on the formats X, Y (FINITE sets of idx);  *)
(*   the placed tensor is \p. TT (ixfst p) (ixsnd p) on the layout           *)
(*   tr_tensor_layout_prod (tr_tensor_layout_atom pa X)                      *)
(*   (tr_tensor_layout_atom pb Y).                                           *)
(* - The hypothesis that the rank is at most exp r is                        *)
(*   tr_matrix_approx_low_rank k X Y (exp r) TT                              *)
(*   (Tensor/tr_matrix_approx_defs.ml); over the field k it is               *)
(*   &(tr_matrix_rank k X Y TT) <= exp r for TT in rmatrix k X Y. It is      *)
(*   also the form of the rank bounds where the theorem is used              *)
(*   (ABC/abc_cost_tail_cuts.ml gives tr_matrix_approx_low_rank).            *)
(* - Lemmas: ABC_COST_UPPER_MATRIX_DEC (the number of a code Ixn j) and      *)
(*   ABC_COST_UPPER_MATRIX_RES_LEMMA (a matrix factored through d columns    *)
(*   is a restriction of the wire on ixnums d).                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_upper_cold.ml";;
needs "Tensor/tr_matrix_approx_factor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A factored matrix is a restriction of a wire of its inner dimension.      *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_UPPER_MATRIX_DEC = prove
 (`!j. (@i. Ixn j = Ixn i) = j`,
  REWRITE_TAC[TR_BASIC_IXN_SELECT]);;
let ABC_COST_UPPER_MATRIX_RES_LEMMA = prove
 (`!(k:A ring) (pa:real^2) (pb:real^2) (X:idx->bool) (Y:idx->bool) d
    (b:idx->num->A) (c:num->idx->A) (TT:idx->idx->A).
        FINITE X /\ FINITE Y /\
        (!x i. x IN X /\ i < d ==> b x i IN ring_carrier k) /\
        (!i y. i < d /\ y IN Y ==> c i y IN ring_carrier k) /\
        (!x y. x IN X /\ y IN Y
               ==> TT x y = ring_sum k {i | i < d}
                              (\i. ring_mul k (b x i) (c i y)))
        ==> tr_tensor_layout_res k
              (tr_tensor_layout_wire pa pb (ixnums d)) (tr_tensor_wire k)
              (tr_tensor_layout_prod (tr_tensor_layout_atom pa X)
                                     (tr_tensor_layout_atom pb Y))
              (\p. TT (ixfst p) (ixsnd p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_LAYOUT_RES_IFF] THEN
  EXISTS_TAC
   `\q. ring_mul (k:A ring)
          ((b:idx->num->A) (ixfst(ixsnd q)) (@i. ixfst(ixfst q) = Ixn i))
          ((c:num->idx->A) (@i. ixsnd(ixfst q) = Ixn i) (ixsnd(ixsnd q)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXNUMS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THENL
     [EXISTS_TAC `pa:real^2`; EXISTS_TAC `pb:real^2`] THEN
    ASM_SIMP_TAC[tr_tensor_layout_at; tr_tensor_layout_wire;
                 TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
                 TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
                   TR_BASIC_FINITE_IXNUMS] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    (ISPECL [`k:A ring`; `ixnums d`; `ixnums d`]
       TR_TENSOR_LAYOUT_RING_SUM_IXPROD) (rand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_MUL; TR_TENSOR_WIRE_APPLY; RING_0;
     RING_1; TR_BASIC_IN_IXNUMS; TR_BASIC_FINITE_IXNUMS];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_TENSOR_WIRE_APPLY; TR_BASIC_IXPAIR] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (ixnums d)
      (\w. ring_mul k ((b:idx->num->A) (x:idx) (@i. w = Ixn i))
                      ((c:num->idx->A) (@i. w = Ixn i) (y:idx)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ixnums d`; `w:idx`;
      `\y'. ring_mul (k:A ring) ((b:idx->num->A) (x:idx) (@i. w = Ixn i))
                     ((c:num->idx->A) (@i. y' = Ixn i) (y:idx))`]
      RING_SUM_DELTA_MUL) THEN
    ASM_SMT_TAC[RING_MUL; TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ixnums; RING_SUM_IMAGE; TR_BASIC_IDX_INJ; o_DEF;
    ABC_COST_UPPER_MATRIX_DEC]);;

(* ------------------------------------------------------------------------- *)
(* The upper price of a placed matrix.                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_UPPER_PRICE_MATRIX_OF_RANK_LE = prove
 (`!(k:A ring) cheap (pa:real^2) (pb:real^2) (X:idx->bool) (Y:idx->bool)
    (TT:idx->idx->A) (r:real).
        abc_cost_upper_price k cheap /\ FINITE X /\ FINITE Y /\
        tr_matrix_approx_low_rank k X Y (exp r) TT
        ==> cheap (tr_tensor_layout_prod (tr_tensor_layout_atom pa X)
                                         (tr_tensor_layout_atom pb Y))
                  (\p. TT (ixfst p) (ixsnd p)) (dist(pa,pb) * r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN X /\ y IN Y
          ==> (TT:idx->idx->A) x y =
              ring_sum k {i:num | i < d}
                (\i. ring_mul k ((b:idx->num->A) x i) ((c:num->idx->A) i y))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[rmatrix_mul; RESTRICTION];
    ALL_TAC] THEN
  ASM_CASES_TAC `d = 0` THENL
   [TR_ASM_MATCH_MP_TAC ABC_COST_UPPER_PRICE_CHEAP_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`tr_tensor_layout_prod (tr_tensor_layout_atom (pa:real^2) X)
                             (tr_tensor_layout_atom pb Y)`;
      `\x:idx. ring_0 (k:A ring)`; `dist(pa:real^2,pb) * r`] THEN
    ASM_SIMP_TAC[ABC_COST_UPPER_PRICE_ZERO; RING_0; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      rmatrix_mul; RESTRICTION; LT; EMPTY_GSPEC; RING_SUM_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_COST_UPPER_PRICE_MONO_PRIME THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `dist(pa:real^2,pb) * lib_rlog(&d)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COST_UPPER_PRICE_RES_PRIME THEN
    ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; RING_0; RING_1; ABC_COST_UPPER_PRICE_WIRE;
      TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS;
      ABC_COST_UPPER_MATRIX_RES_LEMMA; RMATRIX_ENTRY];
    ASM_SMT_TAC[REAL_LE_LMUL; DIST_POS_LE; LIB_RLOG_POS;
      LOG_EXP; LOG_MONO_LE_IMP]]);;
