(* ========================================================================= *)
(* Polynomial degeneration for log prices                                    *)
(* (tr_schanuel_tensor_price_is_price). If an object u restricts to the      *)
(* tensors of a polynomial curve at infinitely many parameters, then the     *)
(* tensor of the curve at 0 costs at most u                                  *)
(* (RH_SPECTRAL_PRICE_POLYNOMIAL_CURVE; by Lagrange interpolation of the     *)
(* n-th tensor power from polynomially many nodes and the sum inequality,    *)
(* whose cost is logarithmic in the number of nodes).                        *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml and                    *)
(* Tensor/tr_schanuel_tensor_price_labels.ml).                               *)
(* - The field is a ring k:A ring with field k; a price is p with            *)
(*   tr_schanuel_tensor_price_is_price k p; an object is                     *)
(*   u IN tr_schanuel_tensor_price_obj k; restriction of objects is          *)
(*   tr_schanuel_tensor_price_obj_res k.                                     *)
(* - Polynomials are the carrier of poly_ring k (:1), with evaluation        *)
(*   poly_eval k (as in RH/rh_spectral_price_specialization.ml); the curve   *)
(*   is f:idx->(1->num)->A with polynomial values on the format of M. Its    *)
(*   tensor at the parameter t is the pair (M,\x. poly_eval k (f x) t), and  *)
(*   the object of that is given by tr_schanuel_tensor_price_raw_obj k. The  *)
(*   parameters are elements of the carrier of k, and the set of them is     *)
(*   INFINITE.                                                               *)
(* - RH_SPECTRAL_PRICE_POLYNOMIAL_INTERPOLATE is internal.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_SPECTRAL_PRICE_POLYNOMIAL_DEG_PRODUCT = prove
 (`!(r:A ring) (f:W->(1->num)->A) s.
     FINITE s /\ (!a. a IN s ==> f a IN ring_carrier (poly_ring r (:1)))
     ==> poly_deg r (ring_product (poly_ring r (:1)) s f) <=
         nsum s (\a. poly_deg r (f a))`,
  MATCH_ACCEPT_TAC POLY_DEG_RING_PRODUCT_LE);;

let RH_SPECTRAL_PRICE_POLYNOMIAL_LAGRANGE = prove
 (`!(r:A ring) (x:num->A) m.
     field r /\ (!t. t < m ==> x t IN ring_carrier r) /\
     (!s t. s < m /\ t < m /\ x s = x t ==> s = t)
     ==> ?mm. (!t. t < m ==> mm t IN ring_carrier r) /\
              !p. p IN ring_carrier(poly_ring r (:1)) /\ poly_deg r p < m
                  ==> poly_eval r p (ring_0 r) =
                      ring_sum r {t | t < m}
                        (\t. ring_mul r (poly_eval r p (x t)) (mm t))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\t. ring_mul r
          (ring_inv r (ring_product r ({s | s < m} DELETE t)
                         (\s. ring_sub r ((x:num->A) t) (x s))))
          (poly_eval r (ring_product (poly_ring r (:1))
                          ({s | s < m} DELETE t)
                          (\s. poly_sub r (poly_var r one)
                                          (poly_const r (x s))))
                       (ring_0 r))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_MUL; RING_INV; RING_PRODUCT; POLY_EVAL]; ALL_TAC] THEN
  X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL POLY_LAGRANGE_INTERPOLATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_NONTRIVIAL_RING) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_0; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; RING_DIV;
      POLY_EVAL; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; POLY_EVAL_MUL; RING_0; RING_POLYNOMIAL_CONST; POLY_EVAL;
    RING_PRODUCT; RING_POLYNOMIAL; ring_div; POLY_EVAL_CONST; RING_MUL_ASSOC;
    RING_INV; RING_MUL]);;

let RH_SPECTRAL_PRICE_POLYNOMIAL_INTERPOLATE = prove
 (`!(r:A ring) (x:num->A) m (mm:num->A) (ff:B->(1->num)->A) (J:B->bool) D.
     (!p. p IN ring_carrier(poly_ring r (:1)) /\ poly_deg r p < m
          ==> poly_eval r p (ring_0 r) =
              ring_sum r {t | t < m}
                (\t. ring_mul r (poly_eval r p (x t)) (mm t))) /\
     (!t. t < m ==> x t IN ring_carrier r) /\
     FINITE J /\ CARD J * D < m /\
     (!i. i IN J ==> ff i IN ring_carrier(poly_ring r (:1)) /\
                     poly_deg r (ff i) <= D)
     ==> ring_product r J (\i. poly_eval r (ff i) (ring_0 r)) =
         ring_sum r {t | t < m}
           (\t. ring_mul r (ring_product r J (\i. poly_eval r (ff i) (x t)))
                           (mm t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_product r J (\i. poly_eval r ((ff:B->(1->num)->A) i) (ring_0 r)) =
    poly_eval r (ring_product (poly_ring r (:1)) J ff) (ring_0 r)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_EVAL_RING_PRODUCT; RING_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `ring_product (poly_ring r (:1)) J (ff:B->(1->num)->A)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT; RH_SPECTRAL_PRICE_POLYNOMIAL_DEG_PRODUCT; LE_TRANS;
     NSUM_LE; NSUM_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; POLY_EVAL_RING_PRODUCT]);;

let RH_SPECTRAL_PRICE_POLYNOMIAL_CURVE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) u (M:(S)layout)
    (f:idx->(1->num)->A).
        field k /\ tr_schanuel_tensor_price_is_price k p /\
        u IN tr_schanuel_tensor_price_obj k /\
        (!x. x IN tr_tensor_layout_fmt M
             ==> f x IN ring_carrier (poly_ring k (:1))) /\
        INFINITE {t | t IN ring_carrier k /\
                      tr_schanuel_tensor_price_obj_res k u
                        (tr_schanuel_tensor_price_raw_obj k
                           (M,\x. poly_eval k (f x) t))} /\
        ~(tr_schanuel_tensor_price_raw_obj k
            (M,\x. poly_eval k (f x) (ring_0 k)) =
          tr_schanuel_tensor_price_obj_zero k)
        ==> ~(u = tr_schanuel_tensor_price_obj_zero k) /\
            p (tr_schanuel_tensor_price_raw_obj k
                 (M,\x. poly_eval k (f x) (ring_0 k))) <= p u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w = tr_schanuel_tensor_price_price_width (k:A ring)
                    (p:(S)layout#(idx->A)->real)
                    (tr_tensor_layout_supp (M:(S)layout)) (\i:S. i)` THEN
  SUBGOAL_THEN `&0 <= w` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG];
    ALL_TAC] THEN
  ABBREV_TAC `r0 = tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (M:(S)layout,
                     \x. poly_eval k ((f:idx->(1->num)->A) x) (ring_0 k))` THEN
  SUBGOAL_THEN `(r0:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN THEN
    REWRITE_TAC[tr_schanuel_tensor_price_raw; POLY_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> ~(u = tr_schanuel_tensor_price_obj_zero (k:A ring)) /\
            (p:(S)layout#(idx->A)->real) r0 <= p u + w * e`
  ASSUME_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL [ASM_SMT_TAC[REAL_LT_01]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `((p:(S)layout#(idx->A)->real) r0 - p u) / (w + &1)`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT;
                 REAL_ARITH `&0 <= w ==> &0 < w + &1`] THEN
    SUBGOAL_THEN
     `w * (((p:(S)layout#(idx->A)->real) r0 - p u) / (w + &1)) <
      p r0 - p u`
    MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_LT_LDIV_EQ]] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?D. !z. z IN tr_tensor_layout_fmt (M:(S)layout)
                       ==> poly_deg (k:A ring) ((f:idx->(1->num)->A) z) <= D`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (\z. poly_deg (k:A ring) ((f:idx->(1->num)->A) z))
                        (tr_tensor_layout_fmt (M:(S)layout))` num_FINITE) THEN
    SIMP_TAC[FINITE_IMAGE; TR_TENSOR_LAYOUT_FINITE; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `e:real`] TR_TENSOR_EVENTUALLY_POLY_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  ABBREV_TAC `n = (N0:num) + (D:num) + 1` THEN
  ABBREV_TAC `m = (n + 1) EXP 2` THEN
  SUBGOAL_THEN `0 < (n:num) /\ 0 < (m:num) /\ (n:num) * (D:num) < m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    (fst(EQ_IMP_RULE(SPEC_ALL INFINITE_ENUMERATE_SUBSET)))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:num->A`; `m:num`]
    RH_SPECTRAL_PRICE_POLYNOMIAL_LAGRANGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:num->A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `tj = \(j:idx) (y:idx).
     ring_mul (k:A ring)
       (tr_tensor_tpow k
          (\z. poly_eval k ((f:idx->(1->num)->A) z)
                 ((x:num->A) (@t. Ixn t = j))) n y)
       ((mm:num->A) (@t. Ixn t = j))` THEN
  SUBGOAL_THEN
   `!t y. tj (Ixn t) y =
          ring_mul (k:A ring)
            (tr_tensor_tpow k
               (\z. poly_eval k ((f:idx->(1->num)->A) z) ((x:num->A) t)) n y)
            ((mm:num->A) t)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tj" THEN REWRITE_TAC[TR_BASIC_IDX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj k
      (tr_tensor_layout_pow (M:(S)layout) n,
       (\y. ring_sum k (ixnums m) (\j. (tj:idx->idx->A) j y))) =
    tr_schanuel_tensor_price_obj_pow k r0 n`
  ASSUME_TAC THENL
  [EXPAND_TAC "r0" THEN
    SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ;
      tr_schanuel_tensor_price_raw; POLY_EVAL; tr_schanuel_tensor_price_raw_power;
      tr_schanuel_tensor_price_raw_pi; tr_tensor_layout_pow] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
    SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ixnums; RING_SUM_IMAGE; TR_BASIC_IDX_INJ; o_DEF] THEN
  REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `x:num->A`; `m:num`; `mm:num->A`;
                 `\i:num. (f:idx->(1->num)->A) (ixapp {i | i < n} y i)`;
                 `{i:num | i < n}`; `D:num`]
    RH_SPECTRAL_PRICE_POLYNOMIAL_INTERPOLATE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; TR_BASIC_IXAPP_IN_IXPI];
   ALL_TAC] THEN
  SUBGOAL_THEN `!j y. j IN ixnums m /\
                      y IN tr_tensor_layout_fmt (tr_tensor_layout_pow (M:(S)layout) n)
                      ==> (tj:idx->idx->A) j y IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; tr_tensor_tpow; tr_tensor_tpi; RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                 `tr_tensor_layout_pow (M:(S)layout) n`; `ixnums m`;
                 `tj:idx->idx->A`; `tr_tensor_layout_supp (M:(S)layout)`;
                 `\i:S. i`] TR_SCHANUEL_TENSOR_PRICE_PRICE_SUM_HIT) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP; TR_BASIC_FINITE_IXNUMS;
                  IMAGE_ID; TR_TENSOR_LAYOUT_SUPP_POW] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS;
     TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `t0:num` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  UNDISCH_THEN `j:idx = Ixn t0` SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw (k:A ring)
      (tr_tensor_layout_pow (M:(S)layout) n,(tj:idx->idx->A) (Ixn t0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_res (k:A ring)
      (tr_schanuel_tensor_price_obj_pow k u n)
      (tr_schanuel_tensor_price_raw_obj k
         (tr_tensor_layout_pow (M:(S)layout) n,(tj:idx->idx->A) (Ixn t0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS THEN
    EXISTS_TAC
     `tr_schanuel_tensor_price_obj_pow (k:A ring)
        (tr_schanuel_tensor_price_raw_obj k
           (M:(S)layout,
            \z. poly_eval k ((f:idx->(1->num)->A) z) ((x:num->A) t0))) n` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_POW; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; tr_schanuel_tensor_price_raw;
      POLY_EVAL; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
      tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
      tr_tensor_tpi; RING_PRODUCT; GSYM tr_tensor_layout_pow] THEN
    MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_pow (M:(S)layout) n`;
                   `tr_tensor_tpow (k:A ring)
                      (\z. poly_eval k ((f:idx->(1->num)->A) z) ((x:num->A) t0)) n`;
                   `\y:idx. (mm:num->A) t0`] TR_TENSOR_LAYOUT_RES_MUL) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; tr_tensor_tpow; tr_tensor_tpi;
                 RING_PRODUCT] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; tr_tensor_tpow; tr_tensor_tpi];
    ALL_TAC] THEN
  ABBREV_TAC `rj = tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (tr_tensor_layout_pow (M:(S)layout) n,(tj:idx->idx->A) (Ixn t0))`
                      THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE;
     TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_bits (ixnums m) <= e * &n` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; TR_TENSOR_BITS_LE_IFF;
     TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; REAL_OF_NUM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(S)layout#(idx->A)->real) rj <= &n * p u` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW;
     TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(p:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_obj_pow k r0 n) <=
    p (rj:(S)layout#(idx->A)) + w * tr_tensor_bits (ixnums m)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ w * tr_tensor_bits (ixnums m) <= w * (e * &n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_LE_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&n * (p:(S)layout#(idx->A)->real) r0 <= &n * (p u + w * e)`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;
