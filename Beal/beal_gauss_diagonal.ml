(* ========================================================================= *)
(* Joint convexity of a plane price including diagonal (local                *)
(* multiplicative) penalties: the price at an interpolated placement of the  *)
(* sites is at most the interpolation of the prices of the tensor multiplied *)
(* by two pure tensors whose log absolute values interpolate to zero. The    *)
(* proof passes to tensor powers and splits them into sectors.               *)
(*                                                                           *)
(*   BEAL_GAUSS_DIAGONAL_PURE_SAME    a power of a pure tensor is constant   *)
(*                                    on the words of one sector             *)
(*   BEAL_GAUSS_DIAGONAL_PIECE_BOUND  the bound for the piece of one sector  *)
(*   BEAL_GAUSS_DIAGONAL_BOUND        the joint convexity                    *)
(*   BEAL_CONE_PM_DIAG                the joint convexity for a price model  *)
(*                                                                           *)
(* Encoding (Tensor/rh_price_defs.ml,                                        *)
(* Tensor/tr_period_relations_score_sectors.ml).                             *)
(* - The field is k:A ring; a layout is L:(S)layout with format              *)
(*   tr_tensor_layout_fmt L; tensors are functions idx->A with values in     *)
(*   the carrier on the format; that d is a pure tensor is                   *)
(*   tr_tensor_layout_pure k L d (it contains the typing of d); the product  *)
(*   of the tensors TT and d is \x. ring_mul k (TT x) (d x); that a tensor   *)
(*   is not 0 is existential on the format.                                  *)
(* - Words of length n are codes in ixpow (fmt L) n, read by ixapp over the  *)
(*   numbers below n; the sector of a word, the set of the sectors, the      *)
(*   sample and the piece of a sector q are                                  *)
(*   tr_period_relations_score_sect L n x, _sector L n (q IN it), _sample L  *)
(*   n q, _piece k L n q TT; a sum over the positions of a word is the sum   *)
(*   over {i | i < n}.                                                       *)
(* - A plane price is its value function P with rh_plane_price k v P; the    *)
(*   layout placed by f:S->real^2 is tr_tensor_layout_map L f; the           *)
(*   interpolated placement is \s. (&1 - t) % f s + t % g s, with            *)
(*   &0 <= t /\ t <= &1.                                                     *)
(* - In log (v (d x)), d x is a nonzero element of the carrier on the        *)
(*   format, so the argument is positive.                                    *)
(* - BEAL_CONE_PM_DIAG: the price model is p:beal_pm with                    *)
(*   beal_cone_price_model p; the sites of the layout are pairs of points    *)
(*   of the plane, the type real^2#real^2, placed by FST and by SND.         *)
(* - Typing hypotheses: field k in BEAL_GAUSS_DIAGONAL_PURE_SAME; tensors    *)
(*   in the carrier; the words in ixpow (fmt L) n; q a sector.               *)
(* Inputs: Beal/beal_cone_price_model.ml, Beal/beal_gauss_power.ml;          *)
(* Tensor/tr_period_relations_score_sectors.ml,                              *)
(* Tensor/rh_price_joint_convex.ml, Tensor/rh_price_sum.ml through           *)
(* Beal/beal_prelude.ml. Used in Beal/beal_cone_slide.ml and                 *)
(* Beal/beal_degree_tensor.ml (both use BEAL_CONE_PM_DIAG).                  *)
(* Lemmas: BEAL_GAUSS_DIAGONAL_WORD_TYPE, _PRODUCT_PERM, _REAL_ZERO,         *)
(* _SAMPLE_SECT (the sample of an attained sector is a word of the sector),  *)
(* _SAMPLE, _CARD_SECTOR.                                                    *)
(* Proofs. BEAL_GAUSS_DIAGONAL_PURE_SAME is the multiplicative form of       *)
(* TR_PERIOD_RELATIONS_SCORE_IS_SCORE_TOTAL_EQ: a pure tensor is             *)
(* factored over the finite set of sites of its definition; at a site        *)
(* outside the support the factor is constant on the format, at a site of    *)
(* the support the product over a word depends on the word type only.        *)
(* BEAL_GAUSS_DIAGONAL_PIECE_BOUND: RH_FLEX_PRICE_VAL_LE_OF_PULL_MUL with    *)
(* the mask, TR_PERIOD_RELATIONS_SCORE_MASK_PURE; the comparison of the      *)
(* values is made real by RH_PRICE_JOINT_CONVEX_REAL_LE and rewritten by     *)
(* BEAL_GAUSS_REAL_SMUL, _REAL_TPOW.                                         *)
(* BEAL_GAUSS_DIAGONAL_BOUND: BEAL_GAUSS_LE_OF_POWER,                        *)
(* RH_PRICE_EXISTS_TERM_REAL, TR_PERIOD_RELATIONS_SCORE_SUM_PIECE,           *)
(* RH_PRICE_CONVEX_ON_REAL, TR_TENSOR_LAYOUT_SUPP_POW; the number of         *)
(* sectors is computed exactly (TR_BASIC_CARD_IXPI).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_price_model.ml";;
needs "Beal/beal_gauss_power.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The word types of two words of one sector agree at every site of the      *)
(* support (the second half of the proof of                                  *)
(* TR_PERIOD_RELATIONS_SCORE_IS_SCORE_TOTAL_EQ)                              *)
let BEAL_GAUSS_DIAGONAL_WORD_TYPE = prove
 (`!(L:(S)layout) (n:num) x y a.
        x IN ixpow (tr_tensor_layout_fmt L) n /\
        y IN ixpow (tr_tensor_layout_fmt L) n /\
        a IN tr_tensor_layout_supp L /\
        tr_period_relations_score_sect L n x =
        tr_period_relations_score_sect L n y
        ==> tr_tensor_word_type n
              (\i. tr_tensor_layout_coord L a (ixapp {i | i < n} x i)) =
            tr_tensor_word_type n
              (\i. tr_tensor_layout_coord L a (ixapp {i | i < n} y i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:idx` THEN
  ASM_CASES_TAC `(z:idx) IN tr_tensor_layout_leg (L:(S)layout) a` THENL
   [UNDISCH_TAC `tr_period_relations_score_sect (L:(S)layout) n x =
                 tr_period_relations_score_sect L n y` THEN
    SIMP_TAC[tr_period_relations_score_sect; TR_BASIC_IXFUN_EQ;
      TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE] THEN
    DISCH_THEN(MP_TAC o SPEC `(a:S,z:idx)`) THEN
    REWRITE_TAC[tr_period_relations_score_keys; IN_ELIM_THM;
      TR_BASIC_IDX_INJ] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_word_type] THEN
  SUBGOAL_THEN
   `!w. w IN ixpow (tr_tensor_layout_fmt (L:(S)layout)) n
        ==> {j | j < n /\
                 tr_tensor_layout_coord L a (ixapp {i | i < n} w j) = z} = {}`
    (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_COORD_IN_LEG;
    TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS]);;

(* The product over a word of a function of the leg at one site depends on   *)
(* the word type only (the multiplicative                                    *)
(* TR_PERIOD_RELATIONS_SCORE_SECTORS_SUM_PERM)                               *)
let BEAL_GAUSS_DIAGONAL_PRODUCT_PERM = prove
 (`!(k:A ring) (L:(S)layout) a (g:idx->A) (n:num) x y.
        tr_tensor_layout_at L a g /\
        x IN ixpow (tr_tensor_layout_fmt L) n /\
        y IN ixpow (tr_tensor_layout_fmt L) n /\
        tr_tensor_word_type n
          (\i. tr_tensor_layout_coord L a (ixapp {i | i < n} x i)) =
        tr_tensor_word_type n
          (\i. tr_tensor_layout_coord L a (ixapp {i | i < n} y i))
        ==> ring_product k {i | i < n} (\i. g (ixapp {i | i < n} x i)) =
            ring_product k {i | i < n} (\i. g (ixapp {i | i < n} y i))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
  MP_TAC(ISPECL [`L:(S)layout`; `n:num`; `y:idx`]
    TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `BIJ (e:num->num) {j | (j:num) < n} {j | j < n}` THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product k {i | (i:num) < n}
      (\j. (g:idx->A) (ixapp {i | i < n} y ((e:num->num) j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; TR_TENSOR_LAYOUT_AT_LIFT_COORD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:num->num`;
                 `\i. (g:idx->A) (ixapp {i | (i:num) < n} y i)`;
                 `{i | (i:num) < n}`] RING_PRODUCT_IMAGE) THEN
  REWRITE_TAC[IN_ELIM_THM; o_DEF] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[IN_IMAGE]);;

(* A power of a pure tensor is constant on the words of one sector           *)
let BEAL_GAUSS_DIAGONAL_PURE_SAME = prove
 (`!(k:A ring) (L:(S)layout) (n:num) d x y.
        field k /\ tr_tensor_layout_pure k L d /\
        x IN ixpow (tr_tensor_layout_fmt L) n /\
        y IN ixpow (tr_tensor_layout_fmt L) n /\
        tr_period_relations_score_sect L n x =
        tr_period_relations_score_sect L n y
        ==> tr_tensor_tpow k d n x = tr_tensor_tpow k d n y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
    (X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
  MP_TAC(ISPECL [`L:(S)layout`; `n:num`; `y:idx`]
    TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN ixpow (tr_tensor_layout_fmt (L:(S)layout)) n
        ==> tr_tensor_tpow k (d:idx->A) n w =
            ring_mul k (ring_product k {i | (i:num) < n} (\i. c))
              (ring_product k s
                 (\a. ring_product k {i | (i:num) < n}
                        (\i. (f:S->idx->A) a (ixapp {i | (i:num) < n} w i))))`
   (fun th -> ASM_SIMP_TAC[th])
  THENL
   [X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
    REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN
    TRANS_TAC EQ_TRANS
     `ring_product k {i | (i:num) < n}
        (\i. ring_mul k (c:A)
               (ring_product k s
                  (\a. (f:S->idx->A) a (ixapp {i | (i:num) < n} w i))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; RING_PRODUCT] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\(i:num) (a:S). (f:S->idx->A) a (ixapp {i | (i:num) < n} w i)`;
      `{i | (i:num) < n}`; `s:S->bool`] RING_PRODUCT_SWAP) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SMT_TAC[BEAL_GAUSS_DIAGONAL_PRODUCT_PERM; BEAL_GAUSS_DIAGONAL_WORD_TYPE;
    RING_PRODUCT_EQ; tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_OF_NOT_MEM]);;

(* The sample of an attained sector is a word of the sector *)
let BEAL_GAUSS_DIAGONAL_SAMPLE_SECT = prove
 (`!(k:A ring) (L:(S)layout) (n:num) q TT.
        (?x. x IN ixpow (tr_tensor_layout_fmt L) n /\
             ~(tr_period_relations_score_piece k L n q TT x = ring_0 k))
        ==> tr_period_relations_score_sample L n q IN
            ixpow (tr_tensor_layout_fmt L) n /\
            tr_period_relations_score_sect L n
              (tr_period_relations_score_sample L n q) = q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_period_relations_score_piece; tr_period_relations_score_mask;
              tr_period_relations_score_sample] THEN
  ASM_SMT_TAC[RING_MUL_RZERO; TR_TENSOR_TPOW_APPLY; RING_PRODUCT]);;

let BEAL_GAUSS_DIAGONAL_PIECE_BOUND = prove
 (`!(k:A ring) v (P:plane_price) (L:(S)layout)
    (n:num) TT d (f:S->real^2) q.
        rh_plane_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)) /\
        tr_tensor_layout_pure k L d /\
        (!x. x IN tr_tensor_layout_fmt L ==> ~(d x = ring_0 k)) /\
        q IN tr_period_relations_score_sector L n /\
        (?x. x IN ixpow (tr_tensor_layout_fmt L) n /\
             ~(tr_period_relations_score_piece k L n q TT x = ring_0 k))
        ==> sum {i | i < n}
              (\i. log (v (d (ixapp {i | i < n}
                               (tr_period_relations_score_sample L n q) i)))) +
            rh_flex_price_real P
              (tr_tensor_layout_map (tr_tensor_layout_pow L n) f)
              (tr_period_relations_score_piece k L n q TT) <=
            &n * rh_flex_price_real P (tr_tensor_layout_map L f)
                   (\x. ring_mul k (TT x) (d x))`,
  INTRO_TAC "!k v P L n TT d f q; price tt (@x1. x1 nz1) pure dnz qs pcnz" THEN
  USE_THEN "price" (ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
    REWRITE_RULE[rh_plane_price]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  USE_THEN "pure" (ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] TR_TENSOR_LAYOUT_PURE_IN_CARRIER)) THEN
  USE_THEN "pcnz" (MP_TAC o MATCH_MP BEAL_GAUSS_DIAGONAL_SAMPLE_SECT) THEN
  ABBREV_TAC `smp = tr_period_relations_score_sample (L:(S)layout) n q` THEN
  STRIP_TAC THEN
  MP_TAC(INST [`smp:idx`,`x:idx`]
   (SPEC_ALL TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `z = tr_tensor_tpow k (d:idx->A) n smp` THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k /\ ~(z = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT] THEN
    ASM_SIMP_TAC[FIELD_PRODUCT_EQ_0; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {i | (i:num) < n}
      (\i. log ((v:A->real) (d (ixapp {i | (i:num) < n} (smp:idx) i)))) =
    log (v (z:A))`
  SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_RING_PRODUCT; FINITE_NUMSEG_LT;
                 IN_ELIM_THM] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_PRODUCT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT];
    ALL_TAC] THEN
  ABBREV_TAC
   `pc = tr_period_relations_score_piece (k:A ring) (L:(S)layout) n q TT` THEN
  SUBGOAL_THEN `!x. (pc:idx->A) x IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "pc" THEN
    REWRITE_TAC[tr_period_relations_score_piece;
                tr_period_relations_score_mask] THEN
    ASM_SMT_TAC[RING_MUL; TR_TENSOR_TPOW_APPLY; RING_PRODUCT; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. x IN tr_tensor_layout_fmt (L:(S)layout) /\
        ~(ring_mul k ((TT:idx->A) x) (d x) = ring_0 k)`
  ASSUME_TAC THENL
   [EXISTS_TAC `x1:idx` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_flex_price_real (P:plane_price)
      (tr_tensor_layout_map (tr_tensor_layout_pow (L:(S)layout) n)
                            (f:S->real^2))
      (\x. ring_mul k z (pc x)) <=
    rh_flex_price_real P (tr_tensor_layout_map (tr_tensor_layout_pow L n) f)
      (tr_tensor_tpow k (\x. ring_mul k ((TT:idx->A) x) (d x)) n)`
  MP_TAC THENL
   [MATCH_MP_TAC RH_PRICE_JOINT_CONVEX_REAL_LE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_REL_POW; RING_MUL;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RH_TPOW_NE_ZERO] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT]; ALL_TAC] THEN
    MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `v:A->real`; `\x:idx. x`;
      `tr_period_relations_score_mask (k:A ring) (L:(S)layout) n q`] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_PURE_MAP;
                 TR_PERIOD_RELATIONS_SCORE_MASK_PURE; TR_TENSOR_TPOW_APPLY;
                 RING_PRODUCT; TR_TENSOR_LAYOUT_REL_MAP;
                 TR_TENSOR_LAYOUT_REL_POW] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[tr_period_relations_score_mask];
      ALL_TAC] THEN
    X_GEN_TAC `y:idx` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC
     (MATCH_MP TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS th)) THEN
    EXPAND_TAC "pc" THEN
    REWRITE_TAC[tr_period_relations_score_piece;
                tr_period_relations_score_mask] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `z = tr_tensor_tpow k (d:idx->A) n y` SUBST1_TAC THENL
       [ASM_SMT_TAC[BEAL_GAUSS_DIAGONAL_PURE_SAME];
        ALL_TAC] THEN
      ASM_SIMP_TAC[TR_TENSOR_TPOW_APPLY; RING_MUL_RID; RING_PRODUCT;
        RING_PRODUCT_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      REWRITE_TAC[RING_PRODUCT];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_PRODUCT; TR_TENSOR_TPOW_APPLY]];
    ASM_SIMP_TAC[BEAL_GAUSS_REAL_SMUL; BEAL_GAUSS_REAL_TPOW; RING_MUL;
                 TR_TENSOR_LAYOUT_MAP_POW; TR_TENSOR_LAYOUT_REL_MAP;
                 TR_TENSOR_LAYOUT_REL_POW]]);;

(* The real value of a zero tensor *)
let BEAL_GAUSS_DIAGONAL_REAL_ZERO = prove
 (`!(k:A ring) v (P:flex_price) L TT.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 k)
        ==> rh_flex_price_real P L TT = &0`,
  ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_VAL_EQ_BOT; RING_0;
    rh_bot_unbot]);;

(* The sample of an attained sector is a word *)
let BEAL_GAUSS_DIAGONAL_SAMPLE = prove
 (`!(k:A ring) (L:(S)layout) (n:num) q TT x0.
        x0 IN ixpow (tr_tensor_layout_fmt L) n /\
        ~(tr_period_relations_score_piece k L n q TT x0 = ring_0 k)
        ==> tr_period_relations_score_sample L n q IN
            ixpow (tr_tensor_layout_fmt L) n`,
  MESON_TAC[BEAL_GAUSS_DIAGONAL_SAMPLE_SECT]);;

(* The logarithm of the number of sectors *)
let BEAL_GAUSS_DIAGONAL_CARD_SECTOR = prove
 (`!(L:(S)layout) (n:num).
        log (&(CARD (tr_period_relations_score_sector L n))) =
        &(CARD (tr_period_relations_score_keys L)) * log (&n * &1 + &1)`,
  REPEAT GEN_TAC THEN SIMP_TAC[tr_period_relations_score_sector;
    TR_BASIC_CARD_IXPI; TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; NPRODUCT_CONST] THEN
  ASM_SMT_TAC[REAL_OF_NUM_POW; LOG_POW]);;

let BEAL_GAUSS_DIAGONAL_BOUND = prove
 (`!(k:A ring) v (P:plane_price) (L:(S)layout)
    (f:S->real^2) (g:S->real^2) TT d0 d1 t.
        rh_plane_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        &0 <= t /\ t <= &1 /\
        tr_tensor_layout_pure k L d0 /\ tr_tensor_layout_pure k L d1 /\
        (!x. x IN tr_tensor_layout_fmt L ==> ~(d0 x = ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> ~(d1 x = ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> (&1 - t) * log (v (d0 x)) + t * log (v (d1 x)) = &0)
        ==> rh_flex_price_real P
              (tr_tensor_layout_map L (\s. (&1 - t) % f s + t % g s)) TT <=
            (&1 - t) * rh_flex_price_real P (tr_tensor_layout_map L f)
                         (\x. ring_mul k (TT x) (d0 x)) +
            t * rh_flex_price_real P (tr_tensor_layout_map L g)
                  (\x. ring_mul k (TT x) (d1 x))`,
  INTRO_TAC "!k v P L f g TT d0 d1 t; price tt t0 t1 p0 p1 nz0 nz1 hlog" THEN
  USE_THEN "price" (STRIP_ASSUME_TAC o MATCH_MP RH_PLANE_PRICE_SETTING) THEN
  MAP_EVERY (fun l -> USE_THEN l (ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] TR_TENSOR_LAYOUT_PURE_IN_CARRIER))) ["p0"; "p1"] THEN
  ASM_CASES_TAC
   `?x. x IN tr_tensor_layout_fmt (L:(S)layout) /\ ~((TT:idx->A) x = ring_0 k)`
  THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_GAUSS_DIAGONAL_REAL_ZERO; TR_TENSOR_LAYOUT_REL_MAP;
     RING_MUL_LZERO]] THEN
  ABBREV_TAC `h = \s. (&1 - t) % (f:S->real^2) s + t % g s` THEN
  ABBREV_TAC `M = tr_tensor_layout_map (L:(S)layout) (h:S->real^2)` THEN
  ABBREV_TAC
   `s = (vec 0:real^2) INSERT tr_tensor_layout_supp (M:(real^2)layout)` THEN
  SUBGOAL_THEN
   `FINITE (s:real^2->bool) /\ ~(s = {}) /\
    tr_tensor_layout_supp (M:(real^2)layout) SUBSET s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt (M:(real^2)layout) =
    tr_tensor_layout_fmt (L:(S)layout)`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_GAUSS_LE_OF_POWER THEN
  MAP_EVERY EXISTS_TAC
   [`&1`;
    `tr_tensor_flat_width (s:real^2->bool) *
     &(CARD (tr_period_relations_score_keys (L:(S)layout)))`] THEN
  REWRITE_TAC[REAL_POS] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`; `P:plane_price`;
    `tr_period_relations_score_sector (L:(S)layout) n`;
    `s:real^2->bool`; `tr_tensor_layout_pow (M:(real^2)layout) n`;
    `\q. tr_period_relations_score_piece (k:A ring) (L:(S)layout) n q TT`]
   RH_PRICE_EXISTS_TERM_REAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_PERIOD_RELATIONS_SCORE_SECTORS_BITS_SECTOR;
                    TR_TENSOR_LAYOUT_REL_POW] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
      REWRITE_TAC[tr_period_relations_score_piece;
                  tr_period_relations_score_mask] THEN
      ASM_SMT_TAC[RING_MUL; TR_TENSOR_TPOW_APPLY; RING_PRODUCT; RING_0; RING_1];
      MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (L:(S)layout)`;
                     `TT:idx->A`; `n:num`] RH_TPOW_NE_ZERO) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:idx` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[TR_PERIOD_RELATIONS_SCORE_SUM_PIECE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:idx` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN
   `rh_flex_price_real (P:plane_price)
      (tr_tensor_layout_pow (M:(real^2)layout) n)
      (\x. ring_sum k (tr_period_relations_score_sector (L:(S)layout) n)
             (\j. tr_period_relations_score_piece k L n j TT x)) =
    &n * rh_flex_price_real P M TT`
  SUBST1_TAC THENL
   [MP_TAC(INST [`M:(real^2)layout`,`L:(real^2)layout`]
     (SPEC_ALL(INST_TYPE [`:real^2`,`:S`] BEAL_GAUSS_REAL_TPOW))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[rh_flex_price_real] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_TPOW_APPLY; RING_PRODUCT;
      TR_PERIOD_RELATIONS_SCORE_SUM_PIECE];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_GAUSS_DIAGONAL_CARD_SECTOR] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
    `tr_tensor_layout_pow (L:(S)layout) n`;
    `tr_period_relations_score_piece (k:A ring) (L:(S)layout) n q TT`]
   RH_PRICE_CONVEX_ON_REAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tr_period_relations_score_piece;
                    tr_period_relations_score_mask] THEN
    ASM_SMT_TAC[RING_MUL; TR_TENSOR_TPOW_APPLY; RING_PRODUCT; RING_0; RING_1];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`f:S->real^2`; `g:S->real^2`; `&1 - t`; `t:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_MAP_POW] THEN
  MAP_EVERY (fun (d,f,c) ->
    MP_TAC(INST [d,`d:idx->A`; f,`f:S->real^2`]
     (SPEC_ALL BEAL_GAUSS_DIAGONAL_PIECE_BOUND)) THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_MAP_POW] THEN
    DISCH_THEN(MP_TAC o SPEC c o MATCH_MP (MESON[REAL_LE_LMUL]
     `!y z x. y <= z ==> &0 <= x ==> x * y <= x * z`)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC])
   [`d0:idx->A`,`f:S->real^2`,`&1 - t`; `d1:idx->A`,`g:S->real^2`,`t:real`] THEN
  SUBGOAL_THEN
   `(&1 - t) *
    sum {i | (i:num) < n}
      (\i. log ((v:A->real)
             (d0 (ixapp {i | (i:num) < n}
                    (tr_period_relations_score_sample (L:(S)layout) n q) i)))) +
    t *
    sum {i | (i:num) < n}
      (\i. log (v (d1 (ixapp {i | (i:num) < n}
                         (tr_period_relations_score_sample L n q) i)))) =
    &0`
  MP_TAC THENL
   [SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[SUM_EQ_0; TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS;
      BEAL_GAUSS_DIAGONAL_SAMPLE];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Joint convexity including diagonal (local multiplicative) penalties, for  *)
(* a price model (from the previous statement)                               *)
let BEAL_CONE_PM_DIAG = prove
 (`!(p:beal_pm) (D:(real^2#real^2)layout) TT d0 d1 t.
        beal_cone_price_model p /\
        (!x. x IN tr_tensor_layout_fmt D
             ==> TT x IN ring_carrier (beal_cone_pm_ring p)) /\
        &0 <= t /\ t <= &1 /\
        tr_tensor_layout_pure (beal_cone_pm_ring p) D d0 /\
        tr_tensor_layout_pure (beal_cone_pm_ring p) D d1 /\
        (!x. x IN tr_tensor_layout_fmt D
             ==> ~(d0 x = ring_0 (beal_cone_pm_ring p))) /\
        (!x. x IN tr_tensor_layout_fmt D
             ==> ~(d1 x = ring_0 (beal_cone_pm_ring p))) /\
        (!x. x IN tr_tensor_layout_fmt D
             ==> (&1 - t) * log (beal_cone_pm_av p (d0 x)) +
                 t * log (beal_cone_pm_av p (d1 x)) = &0)
        ==> rh_flex_price_real (beal_cone_pm_price p)
              (tr_tensor_layout_map D (\a. (&1 - t) % FST a + t % SND a)) TT <=
            (&1 - t) *
            rh_flex_price_real (beal_cone_pm_price p)
              (tr_tensor_layout_map D FST)
              (\x. ring_mul (beal_cone_pm_ring p) (TT x) (d0 x)) +
            t *
            rh_flex_price_real (beal_cone_pm_price p)
              (tr_tensor_layout_map D SND)
              (\x. ring_mul (beal_cone_pm_ring p) (TT x) (d1 x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (p:beal_pm)`; `beal_cone_pm_av (p:beal_pm)`;
    `beal_cone_pm_price (p:beal_pm)`; `D:(real^2#real^2)layout`;
    `FST:real^2#real^2->real^2`; `SND:real^2#real^2->real^2`;
    `TT:idx->A`; `d0:idx->A`; `d1:idx->A`; `t:real`]
   BEAL_GAUSS_DIAGONAL_BOUND) THEN
  ASM_SIMP_TAC[BEAL_CONE_PM_PLANE_PRICE]);;

type_invention_error := false;;
