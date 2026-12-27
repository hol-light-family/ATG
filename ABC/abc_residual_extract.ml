(* ========================================================================= *)
(* Getting the power savings in the formal expansion. One application of     *)
(* the stability lemma (section 3 of the abc paper) for each factor          *)
(* variable gives a lower bound, in the weight charging the base slot of     *)
(* that factor plus a penalty times the increment weight, on the whole       *)
(* expansion (ABC_RESIDUAL_LOW_PENALIZED_LEMMA); so every kept term is       *)
(* divisible by each power of a base slot separately, and the simultaneous   *)
(* division by the product of these powers is exact                          *)
(* (ABC_RESIDUAL_EXTRACT).                                                   *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_residual_formal.ml and                   *)
(* ABC/abc_vanishing_statement.ml).                                          *)
(* - The stability lemma is the theorem ABC_VANISHING_STABILITY of           *)
(*   ABC/abc_vanishing_stability.ml (which this file therefore needs):       *)
(*   ABC_RESIDUAL_LOW_PENALIZED_LEMMA cites it at the coefficient type A     *)
(*   and at the slot variables of the expansion,                             *)
(*   (:(I)abc_residual_var#num).                                             *)
(* - The prime p is odd: prime p /\ ~(p = 2) (the convention of the Witt     *)
(*   ring, ABC/abc_witt_vec.ml); the Witt length is not zero, ~(s = 0); the  *)
(*   characteristic is ring_char r = p; the index set is FINITE t and the    *)
(*   quantifiers over the factors range over t. f is typed: f IN             *)
(*   ring_carrier(poly_ring r (abc_count_slot s)) (the stability lemma       *)
(*   needs it).                                                              *)
(* - The divisibility of f by powers of the base slot after putting          *)
(*   X = G^(e i) is the hypothesis abc_witt_low r abc_count_x_base (ord i)   *)
(*   (abc_count_pow_x p s r (e i) f); the powers extracted satisfy           *)
(*   &(b i) <= max (&0) (ord i - (&(e i) * &s) * rho), rho the truncation    *)
(*   weight. The conclusion is the exact division in the form of             *)
(*   ABC_WITT_PROD_MUL_DIV_AXES (product over t in poly_ring r of the slot   *)
(*   variables, poly_mul r).                                                 *)
(* - The penalized weight is written out in                                  *)
(*   ABC_RESIDUAL_LOW_PENALIZED_LEMMA; further lemmas                        *)
(*   ABC_RESIDUAL_PRODUCT_DELETE_LEMMA, ABC_RESIDUAL_INC_WT_NONNEG_LEMMA     *)
(*   and ABC_RESIDUAL_WEIGHT_DELTA_LEMMA.                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_residual_formal.ml";;
needs "ABC/abc_vanishing_statement.ml";;
needs "ABC/abc_witt_weights_basic.ml";;
needs "ABC/abc_vanishing_stability.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Extracting the powers.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_PRODUCT_DELETE_LEMMA = prove
 (`!(r:A ring) (s:K->bool) f a.
        FINITE s /\ a IN s /\ f a IN ring_carrier r
        ==> ring_product r s f =
            ring_mul r (f a) (ring_product r (s DELETE a) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s:K->bool = a INSERT (s DELETE a)`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE]);;

let ABC_RESIDUAL_INC_WT_NONNEG_LEMMA = prove
 (`!p (v:(I)abc_residual_var#num). &0 <= abc_residual_inc_wt p v`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; abc_residual_inc_wt;
    abc_witt_scaled_wt; abc_witt_wt] THEN
  MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
  SIMP_TAC[abc_residual_var_assign; REAL_MUL_LZERO; REAL_MUL_LID;
    REAL_POW_LE; REAL_POS]);;

let ABC_RESIDUAL_WEIGHT_DELTA_LEMMA = prove
 (`!(a:V) (m:V->num).
        abc_witt_weight (\v. if v = a then &1 else &0) m = &(m a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_witt_weight; COND_RAND; REAL_MUL_RID;
    REAL_MUL_RZERO] THEN
  SUBGOAL_THEN
   `(\v:V. if v = a then &((m:V->num) v) else &0) =
    (\v. if v = a then &(m a) else &0)`
  SUBST1_TAC THENL
   [ABS_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUM_DELTA; monomial_vars; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let ABC_RESIDUAL_LOW_PENALIZED_LEMMA = prove
 (`!p s (r:A ring) (t:I->bool) e f i d.
     prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\ FINITE t /\
     f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
     i IN t /\ 0 < e i /\ e i < p /\
     abc_witt_low r abc_count_x_base d (abc_count_pow_x p s r (e i) f)
     ==> abc_witt_low r
           (\v. (if v = abc_residual_var_base i then &1 else &0) +
                (&(e i) * &s) * abc_residual_inc_wt p v)
           d (abc_residual_formal p s r t e f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:(I)abc_residual_var#num`,`:V`]
    ABC_VANISHING_STABILITY) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p:num`; `s:num`; `r:A ring`;
    `\v. (if v = abc_residual_var_base (i:I) then &1 else &0) +
         (&((e:I->num) i) * &s) * abc_residual_inc_wt p v`;
    `(e:I->num) i`; `d:real`; `f:(num#num->num)->A`;
    `abc_witt_wx (r:A ring) s (abc_residual_var_factor (i:I))`;
    `ring_product (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)))
       ((t:I->bool) DELETE i)
       (\j. ring_pow (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)))
              (abc_witt_wx (r:A ring) s (abc_residual_var_factor j))
              ((e:I->num) j))`;
    `abc_witt_wx (r:A ring) s
       (abc_residual_var_inc:(I)abc_residual_var)`;
    `abc_witt_wx (r:A ring) s
       (abc_residual_var_other:(I)abc_residual_var)`]) THEN
  ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; RING_PRODUCT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; ABC_RESIDUAL_INC_WT_NONNEG_LEMMA];
      ASM_SIMP_TAC[abc_witt_wx; ARITH_RULE `~(s = 0) ==> 0 < s`] THEN
      MATCH_MP_TAC ABC_WITT_LOW_X THEN
      REWRITE_TAC[abc_residual_var_base; abc_residual_inc_wt;
                  abc_witt_scaled_wt; abc_residual_var_assign] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[abc_witt_w_low; abc_witt_wx] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ABC_WITT_LOW_X THEN
      REWRITE_TAC[abc_residual_var_base; abc_residual_inc_wt;
                  abc_witt_scaled_wt; abc_residual_var_assign; abc_witt_wt;
                  PAIR_EQ; distinctness "abc_residual_var"] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_residual_formal; ABC_RESIDUAL_PRODUCT_DELETE_LEMMA; RING_POW;
    ABC_WITT_WX_IN_CARRIER]);;

let ABC_RESIDUAL_EXTRACT = prove
 (`!p s (r:A ring) (t:I->bool) e f ord rho b.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\ FINITE t /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        (!i. i IN t ==> 0 < e i /\ e i < p) /\
        (!i. i IN t
             ==> abc_witt_low r abc_count_x_base (ord i)
                   (abc_count_pow_x p s r (e i) f)) /\
        (!i. i IN t ==> &(b i) <= max (&0) (ord i - (&(e i) * &s) * rho))
        ==> poly_mul r
              (ring_product (poly_ring r (:(I)abc_residual_var#num)) t
                 (\i. poly_pow r (poly_var r (abc_residual_var_base i)) (b i)))
              (abc_residual_residual p s r t rho e b f) =
            abc_residual_kept p s r t rho e f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_polynomial r
      (abc_residual_formal p s (r:A ring) (t:I->bool) e f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; abc_witt_wp;
      ABC_RESIDUAL_FORMAL_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[abc_residual_residual] THEN
  MATCH_MP_TAC ABC_WITT_PROD_MUL_DIV_AXES THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; abc_witt_wp;
      ABC_RESIDUAL_KEPT_IN_CARRIER];
    REWRITE_TAC[abc_residual_var_base; PAIR_EQ;
                injectivity "abc_residual_var"] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:(I)abc_residual_var#num->num` THEN
  REWRITE_TAC[abc_residual_kept; ABC_WITT_MEM_SUPPORT_KEEP] THEN STRIP_TAC THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(m:(I)abc_residual_var#num->num))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `t:I->bool`; `e:I->num`;
                 `f:(num#num->num)->A`; `i:I`; `(ord:I->real) i`]
                ABC_RESIDUAL_LOW_PENALIZED_LEMMA) THEN
  ASM_SIMP_TAC[abc_witt_low; abc_witt_on_supp] THEN
  DISCH_THEN(MP_TAC o SPEC `m:(I)abc_residual_var#num->num`) THEN
  ASM_SIMP_TAC[ABC_WITT_WEIGHT_ADD; ABC_WITT_WEIGHT_SMUL;
    ABC_RESIDUAL_WEIGHT_DELTA_LEMMA] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(&((e:I->num) i) * &s) *
    abc_witt_weight (abc_residual_inc_wt p) (m:(I)abc_residual_var#num->num)
    <= (&(e i) * &s) * rho`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[ETA_AX]);;
