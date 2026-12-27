(* ========================================================================= *)
(* The coefficient identity for exchanging rows with taps: a power-d tap of  *)
(* the remaining share against I row variables equals, coefficientwise and   *)
(* up to explicit scalars, a fresh single row variable with an exponential   *)
(* phase and powers of the row (RH_PRESSURE_EXCHANGE_EXCHANGE_COEFF).        *)
(*                                                                           *)
(* Encoding. Power series are those of Library/ringtheory.ml as in           *)
(* RH/rh_pressure_split.ml: over a field k:K ring the series in the          *)
(* variables of type V are powser_ring k (:V), the coefficient of f at the   *)
(* monomial m is f m, the variables are poly_var, products and powers of     *)
(* series are poly_mul and poly_pow, subtraction is poly_sub, finite sums    *)
(* and products of series are ring_sum and ring_product of powser_ring; two  *)
(* monomials s and r are glued to one in the sum of their variable types by  *)
(* rh_series_blocks_sum_index (s,r); a series in the variables S is taken    *)
(* to the sum type by rh_mv_rename k INL. The fresh single variable has the  *)
(* type 1 (element one), and its monomial of degree d is (\u. d).            *)
(* Substitution, rescaling and the exponential series are rh_powser_subst    *)
(* of RH/rh_pressure_tag_exp.ml, rh_powser_rescale and rh_powser_exp of      *)
(* RH/rh_pressure_tag_data.ml. The scalar q^d / d! is                        *)
(* ring_div k (ring_pow k q d) (ring_of_num k (FACT d)).                     *)
(*  - The rows are a finite index set Is:I->bool; the row degree is          *)
(*    r:I->num with monomial_vars r SUBSET Is; the sum of the row variables  *)
(*    and the product over the rows are over Is.                             *)
(*                                                                           *)
(* Hypotheses. ring_char k = 0 and field k; x, g are series and q is in the  *)
(* carrier; s is a finitely supported monomial. The other theorems of the    *)
(* file are internal: RH_EXCHANGE_MULTINOMIAL (the coefficients of a power   *)
(* of the sum of the variables), RH_EXCHANGE_SHARE_COEFF with                *)
(* RH_EXCHANGE_LHS_VALUE (the left-hand side), RH_EXCHANGE_RIGHT_EXP and     *)
(* RH_EXCHANGE_VAR_POW_MUL with RH_EXCHANGE_RHS_VALUE (the right-hand        *)
(* side), and RH_EXCHANGE_SCALAR with RH_EXCHANGE_PRODUCT_DIV (the           *)
(* scalars). The coefficients of the series in S+I and S+1 are computed      *)
(* through the ring isomorphism rh_series_blocks_sum_equiv_right onto        *)
(* series in I (resp. 1) over the series in S (RH_EXCHANGE_RIGHT_HOM).       *)
(*                                                                           *)
(* Priority: prioritize_num (monomials); ring elements are typed.            *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_split.ml";;
needs "RH/rh_pressure_tag_exp.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let RH_EXCHANGE_DIV_VAR = prove
 (`!(m:I->num) i j.
        monomial_div m (monomial_var i) j = if j = i then m j - 1 else m j`,
  ASM_SMT_TAC[monomial_div; monomial_var]);;

let RH_EXCHANGE_FACT_PRODUCT = prove
 (`!(m:I->num) i.
        FINITE(monomial_vars m) /\ ~(m i = 0)
        ==> nproduct (monomial_vars m) (\j. FACT(m j)) =
            m i * nproduct (monomial_vars (monomial_div m (monomial_var i)))
                    (\j. FACT(monomial_div m (monomial_var i) j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(i:I) IN monomial_vars m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nproduct (monomial_vars (monomial_div m (monomial_var i)))
      (\j. FACT(monomial_div m (monomial_var i) j)) =
    nproduct (monomial_vars (m:I->num))
      (\j. FACT(monomial_div m (monomial_var i) j))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NPRODUCT_SUPERSET THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; RH_EXCHANGE_DIV_VAR] THEN
    CONJ_TAC THENL [GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[FACT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM NPRODUCT_DELETE] THEN
  SUBGOAL_THEN
   `nproduct (monomial_vars (m:I->num) DELETE i)
      (\j. FACT(monomial_div m (monomial_var i) j)) =
    nproduct (monomial_vars m DELETE i) (\j. FACT(m j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NPRODUCT_EQ THEN
    SIMP_TAC[IN_DELETE; RH_EXCHANGE_DIV_VAR];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_EXCHANGE_DIV_VAR; FACT]);;

let RH_EXCHANGE_DEG_DIV = prove
 (`!(m:I->num) i.
        FINITE(monomial_vars m) /\ ~(m i = 0)
        ==> monomial_deg m = monomial_deg (monomial_div m (monomial_var i)) + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `monomial_mul (monomial_var i)
                  (monomial_div m (monomial_var (i:I))) = m`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THENL
   [ASM_SIMP_TAC[MONOMIAL_DIV_LMUL; MONOMIAL_VAR_DIVIDES; monomial_vars; IN_ELIM_THM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MONOMIAL_DEG_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[monomial; SUBSET_UNIV; MONOMIAL_VARS_VAR; FINITE_SING] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars (m:I->num)` THEN
    ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; RH_EXCHANGE_DIV_VAR] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MONOMIAL_DEG_VAR] THEN ARITH_TAC]);;

let RH_EXCHANGE_POLY_1_APPLY = prove
 (`!(r:A ring) (m:V->num).
        poly_1 r m = if monomial_1 = m then ring_1 r else ring_0 r`,
  REWRITE_TAC[poly_1; poly_const; EQ_SYM_EQ]);;

let RH_EXCHANGE_POLY_SUM_APPLY = prove
 (`!(r:A ring) (s:V->bool) (k:I->bool) f m.
        FINITE k /\ (!i. i IN k ==> f i IN ring_carrier(poly_ring r s))
        ==> ring_sum (poly_ring r s) k f m = ring_sum r k (\i. f i m)`,
  SIMP_TAC[POLY_SUM]);;

let RH_EXCHANGE_VAR_MUL_APPLY = prove
 (`!(r:A ring) (s:V->bool) i p m.
        p IN ring_carrier(poly_ring r s)
        ==> poly_mul r (poly_var r i) p m =
            if ~(m i = 0) then p (monomial_div m (monomial_var i))
            else ring_0 r`,
  SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; POLY_VAR_MUL] THEN
  ASM_SMT_TAC[monomial_divides; monomial_var]);;

let RH_EXCHANGE_MULTINOMIAL = prove
 (`!(r:A ring) (Is:I->bool) n (m:I->num).
        FINITE Is /\ FINITE(monomial_vars m)
        ==> ring_mul r
              (poly_pow r (ring_sum (poly_ring r (:I)) Is (\i. poly_var r i)) n m)
              (ring_of_num r (nproduct (monomial_vars m) (\i. FACT(m i)))) =
            if monomial_vars m SUBSET Is /\ monomial_deg m = n
            then ring_of_num r (FACT n) else ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [X_GEN_TAC `m:I->num` THEN STRIP_TAC THEN
    REWRITE_TAC[POLY_POW; RH_EXCHANGE_POLY_1_APPLY] THEN
    ASM_SMT_TAC[MONOMIAL_VARS_EQ_EMPTY; NPRODUCT_CLAUSES; RING_MUL_LID; RING_OF_NUM;
      MONOMIAL_DEG_EQ_0;
      monomial; RING_MUL_LZERO];
    X_GEN_TAC `m:I->num` THEN STRIP_TAC THEN
  ABBREV_TAC `Y = ring_sum (poly_ring (r:A ring) (:I)) Is (\i:I. poly_var r i)` THEN
  ABBREV_TAC `Z = poly_pow (r:A ring) (Y:(I->num)->A) n` THEN
  SUBGOAL_THEN `(Z:(I->num)->A) IN ring_carrier(poly_ring r (:I))` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_POW_ALT; RING_POW; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:I. poly_var (r:A ring) i IN ring_carrier(poly_ring r (:I))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[POLY_POW] THEN
  SUBGOAL_THEN
   `poly_mul (r:A ring) (Y:(I->num)->A) Z =
    ring_sum (poly_ring r (:I)) Is (\i. poly_mul r (poly_var r i) Z)`
  SUBST1_TAC THENL
   [EXPAND_TAC "Y" THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:I)`; `\i:I. poly_var (r:A ring) i`;
                   `Z:(I->num)->A`; `Is:I->bool`] RING_SUM_RMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_EXCHANGE_POLY_SUM_APPLY o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; POLY_RING_CLAUSES];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_EXCHANGE_VAR_MUL_APPLY] THEN
  SUBGOAL_THEN `!m'. (Z:(I->num)->A) m' IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(Z:(I->num)->A) IN ring_carrier(poly_ring r (:I))` THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\a:I. if ~((m:I->num) a = 0)
                        then (Z:(I->num)->A) (monomial_div m (monomial_var a))
                        else ring_0 r`;
                 `ring_of_num (r:A ring)
                    (nproduct (monomial_vars (m:I->num)) (\i. FACT(m i)))`;
                 `Is:I->bool`] RING_SUM_RMUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i:I. i IN Is
          ==> ring_mul (r:A ring)
                (if ~((m:I->num) i = 0)
                 then (Z:(I->num)->A) (monomial_div m (monomial_var i))
                 else ring_0 r)
                (ring_of_num r (nproduct (monomial_vars m) (\i. FACT(m i)))) =
              if monomial_vars m SUBSET Is /\ monomial_deg m = SUC n
              then ring_of_num r (m i * FACT n) else ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(m:I->num) i = 0` THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; RING_OF_NUM_0; COND_ID; RING_MUL_LZERO; RING_OF_NUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_EXCHANGE_FACT_PRODUCT; RING_OF_NUM_MUL] THEN
    ABBREV_TAC `m' = monomial_div (m:I->num) (monomial_var i)` THEN
    SUBGOAL_THEN `FINITE(monomial_vars(m':I->num))` ASSUME_TAC THENL
     [EXPAND_TAC "m'" THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `monomial_vars (m:I->num)` THEN
      ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM;
                      RH_EXCHANGE_DIV_VAR] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(Z:(I->num)->A) m'`;
                   `ring_of_num (r:A ring) ((m:I->num) i)`;
                   `ring_of_num (r:A ring)
                      (nproduct (monomial_vars (m':I->num))
                         (\j. FACT(m' j)))`]
      (CONJUNCT2(CONJUNCT2(SPEC_ALL RING_MUL_AC)))) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `m':I->num` o check (let tm = `n:num` in fun th ->
      is_forall (concl th) && free_in tm (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RH_EXCHANGE_DEG_DIV] THEN
    SUBGOAL_THEN `monomial_vars (m:I->num) SUBSET Is <=>
                  monomial_vars (m':I->num) SUBSET Is`
    SUBST1_TAC THENL
     [EXPAND_TAC "m'" THEN
      REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; RH_EXCHANGE_DIV_VAR] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum (r:A ring) Is (\i:I. if monomial_vars (m:I->num) SUBSET
    Is /\ monomial_deg m = SUC n then ring_of_num r (m i * FACT n) else ring_0 r)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_SUM_0] THEN
  ASM_SIMP_TAC[GSYM RING_OF_NUM_NSUM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[NSUM_RMUL] THEN
  SUBGOAL_THEN `nsum Is (m:I->num) = monomial_deg m` SUBST1_TAC THENL
   [REWRITE_TAC[monomial_deg] THEN MATCH_MP_TAC NSUM_SUPERSET THEN
    ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM];
    ASM_REWRITE_TAC[FACT]]]);;

let RH_EXCHANGE_SYMM_RIGHT = prove
 (`!(f:((A+B)->num)->K).
        rh_series_blocks_sum_equiv_right_symm
          (rh_series_blocks_sum_equiv_right f) = f`,
  MATCH_ACCEPT_TAC RH_SLICES_SYMM_RIGHT);;

let RH_EXCHANGE_RIGHT_HOM = prove
 (`!k:K ring.
        ring_homomorphism(powser_ring k (:A+B),
                          powser_ring (powser_ring k (:A)) (:B))
                         (rh_series_blocks_sum_equiv_right:
                            (((A+B)->num)->K)->(B->num)->(A->num)->K)`,
  GEN_TAC THEN
  SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    RH_PRESSURE_SPLIT_RIGHT_CARRIER] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[POWSER_RING; RH_PRESSURE_SPLIT_RIGHT_EXT;
     RH_PRESSURE_SPLIT_RIGHT_COEFF; poly_0; poly_const];
    ASM_SIMP_TAC[POWSER_RING; poly_1; RH_PRESSURE_SPLIT_RIGHT_CONST];
    REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_RING] THEN
    MATCH_MP_TAC RH_PRESSURE_SPLIT_RIGHT_EXT THEN
    REWRITE_TAC[RH_PRESSURE_SPLIT_RIGHT_COEFF; poly_neg; POWSER_RING];
    REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_RING] THEN
    MATCH_MP_TAC RH_PRESSURE_SPLIT_RIGHT_EXT THEN
    REWRITE_TAC[RH_PRESSURE_SPLIT_RIGHT_COEFF; poly_add; POWSER_RING];
    ASM_SMT_TAC[POWSER_RING; RH_PRESSURE_SPLIT_RIGHT_MUL]]);;

let RH_EXCHANGE_RIGHT_RENAME = prove
 (`!(k:K ring) (Q:(A->num)->K).
        Q IN ring_carrier(powser_ring k (:A))
        ==> rh_series_blocks_sum_equiv_right (rh_mv_rename k (INL:A->A+B) Q) =
            poly_const (powser_ring k (:A)) Q /\
            rh_mv_rename k (INL:A->A+B) Q IN ring_carrier(powser_ring k (:A+B))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_series_blocks_sum_equiv_right (rh_mv_rename k (INL:A->A+B) Q) =
    poly_const (powser_ring k (:A)) (Q:(A->num)->K)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRESSURE_SPLIT_RIGHT_EXT; RH_PRESSURE_SPLIT_RIGHT_COEFF;
     RH_PRESSURE_SPLIT_RENAME_INL_COEFF; poly_const; POWSER_RING; poly_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM RH_EXCHANGE_SYMM_RIGHT] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_PRESSURE_SPLIT_RIGHT_SYMM_CARRIER THEN
  ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_IMP_POWERSERIES;
    RING_POLYNOMIAL_CONST]);;

let RH_EXCHANGE_RIGHT_VAR = prove
 (`!(k:K ring) (b:B).
        rh_series_blocks_sum_equiv_right (poly_var k (INR b:A+B)) =
        poly_var (powser_ring k (:A)) b`,
  MATCH_ACCEPT_TAC RH_SERIES_BLOCKS_SUM_EQUIV_RIGHT_X_INR);;

let RH_EXCHANGE_LHS_RIGHT = prove
 (`!(k:K ring) (Is:I->bool) (x:(S->num)->K) g d.
        FINITE Is /\
        x IN ring_carrier(powser_ring k (:S)) /\
        g IN ring_carrier(powser_ring k (:S))
        ==> rh_series_blocks_sum_equiv_right
              (poly_mul k (rh_mv_rename k (INL:S->S+I) g)
                 (poly_pow k
                    (poly_sub k (rh_mv_rename k (INL:S->S+I) x)
                       (ring_sum (powser_ring k (:S+I)) Is
                          (\i. poly_var k (INR i))))
                    d)) =
            poly_mul (powser_ring k (:S))
              (poly_const (powser_ring k (:S)) g)
              (poly_pow (powser_ring k (:S))
                 (poly_sub (powser_ring k (:S))
                    (poly_const (powser_ring k (:S)) x)
                    (ring_sum (powser_ring (powser_ring k (:S)) (:I)) Is
                       (\i. poly_var (powser_ring k (:S)) i)))
                 d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:K ring` (INST_TYPE [`:S`,`:A`; `:I`,`:B`]
    RH_EXCHANGE_RIGHT_HOM)) THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun lem ->
    ASSUME_TAC(REWRITE_RULE (tl(CONJUNCTS POWSER_RING_CLAUSES))
                 (MATCH_MP lem th)))
    [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_SUB]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (INST_TYPE [`:J`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  MP_TAC(ISPECL [`k:K ring`; `g:(S->num)->K`]
    (INST_TYPE [`:S`,`:A`; `:I`,`:B`] RH_EXCHANGE_RIGHT_RENAME)) THEN
  MP_TAC(ISPECL [`k:K ring`; `x:(S->num)->K`]
    (INST_TYPE [`:S`,`:A`; `:I`,`:B`] RH_EXCHANGE_RIGHT_RENAME)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i:I. poly_var (k:K ring) (INR i:S+I) IN
                     ring_carrier(powser_ring k (:S+I))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
   ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC(RING_SUM :: RH_EXCHANGE_RIGHT_VAR :: o_DEF ::
    map (REWRITE_RULE (tl(CONJUNCTS POWSER_RING_CLAUSES)))
     [ISPEC `powser_ring (k:K ring) (:S+I)` RING_SUB;
      ISPEC `powser_ring (k:K ring) (:S+I)` RING_POW]) THEN
  REWRITE_TAC[ETA_AX]);;

let RH_EXCHANGE_VARSUM = prove
 (`!(r:A ring) (Is:I->bool).
        FINITE Is
        ==> ring_sum (powser_ring r (:I)) Is (\i. poly_var r i) =
            ring_sum (poly_ring r (:I)) Is (\i. poly_var r i)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; POWSER_RING_CLAUSES; POLY_RING_CLAUSES] THEN
  ASM_SMT_TAC[RING_POLYNOMIAL_VAR;
    RING_POLYNOMIAL_IMP_POWERSERIES]);;

let RH_EXCHANGE_POW_NSUM = prove
 (`!(r:A ring) x (f:J->num) s.
        FINITE s /\ x IN ring_carrier r
        ==> ring_product r s (\i. ring_pow r x (f i)) = ring_pow r x (nsum s f)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; RING_POW_0; RING_POW_ADD; RING_POW]);;

let RH_EXCHANGE_SHARE_COEFF = prove
 (`!(R:A ring) (Is:I->bool) z d (r:I->num).
        FINITE Is /\ z IN ring_carrier R /\ monomial_vars r SUBSET Is
        ==> ring_mul R
              (poly_pow R
                 (poly_sub R (poly_const R z)
                    (ring_sum (powser_ring R (:I)) Is (\i. poly_var R i)))
                 d r)
              (ring_of_num R (nproduct (monomial_vars r) (\i. FACT(r i)))) =
            if monomial_deg r <= d
            then ring_mul R
                   (ring_of_num R (binom(d,d - monomial_deg r) *
                                   FACT(monomial_deg r)))
                   (ring_mul R (ring_pow R (ring_neg R (ring_1 R))
                                  (monomial_deg r))
                      (ring_pow R z (d - monomial_deg r)))
            else ring_0 R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(r:I->num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_EXCHANGE_VARSUM] THEN
  ABBREV_TAC `Y = ring_sum (poly_ring R (:I)) Is
                    (\i:I. poly_var (R:A ring) i)` THEN
  SUBGOAL_THEN `(Y:(I->num)->A) IN ring_carrier(poly_ring R (:I))`
  ASSUME_TAC THENL [EXPAND_TAC "Y" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries (R:A ring) (Y:(I->num)->A) /\
                ring_powerseries R (poly_neg R Y) /\
                ring_powerseries R (poly_const R z:(I->num)->A)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(Y:(I->num)->A) IN ring_carrier(poly_ring R (:I))` THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES;
      RING_POLYNOMIAL_NEG; RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_sub R (poly_const R z) (Y:(I->num)->A) =
    poly_add R (poly_const R z) (poly_neg R Y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[poly_sub; poly_add; poly_neg; ring_sub];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_POWSER_BINOMIAL_COEFF] THEN
  SUBGOAL_THEN
   `!j. ring_mul R (ring_of_num R (binom (d,j)))
          (poly_mul R (poly_pow R (poly_const R z) j)
             (poly_pow R (poly_neg R Y) (d - j)) (r:I->num)) =
        ring_mul R (ring_of_num R (binom (d,j)))
          (ring_mul R (ring_pow R z j)
             (if EVEN(d - j) then poly_pow R (Y:(I->num)->A) (d - j) r
              else ring_neg R (poly_pow R Y (d - j) r)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RH_POLY_POW_CONST] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POWSER_MUL_CONST o rator o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_POWERSERIES_POW]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`poly_ring (R:A ring) (:I)`; `Y:(I->num)->A`; `d - j:num`]
      RING_POW_NEG) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[poly_neg];
    ALL_TAC] THEN
  ABBREV_TAC `pf = ring_of_num (R:A ring) (nproduct (monomial_vars (r:I->num))
                                     (\i. FACT(r i)))` THEN
  SUBGOAL_THEN `(pf:A) IN ring_carrier R` ASSUME_TAC THENL
   [EXPAND_TAC "pf" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG; RING_MUL; RING_OF_NUM; RING_POW; RING_NEG;
      RH_POWSER_POW_COEFF_IN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `!j. ring_mul R
          (ring_mul R (ring_of_num R (binom (d,j)))
             (ring_mul R (ring_pow R z j)
                (if EVEN(d - j) then poly_pow R (Y:(I->num)->A) (d - j) r
                 else ring_neg R (poly_pow R Y (d - j) r))))
          pf =
        if d - j = monomial_deg (r:I->num)
        then ring_mul R (ring_of_num R (binom(d,j) * FACT(monomial_deg r)))
               (ring_mul R (ring_pow R (ring_neg R (ring_1 R)) (monomial_deg r))
                  (ring_pow R z j))
        else ring_0 R`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`R:A ring`; `Is:I->bool`; `d - j:num`; `r:I->num`]
      RH_EXCHANGE_MULTINOMIAL) THEN
    ASM_SIMP_TAC[RING_POW_NEG; RING_1; RING_POW_ONE;
      RING_OF_NUM_MUL] THEN
    ASM_CASES_TAC `d - j = monomial_deg (r:I->num)` THEN
    ASM_SIMP_TAC[] THEN
    DISCH_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[] THENL
       [MATCH_MP_TAC(RING_RULE
         `!(R:A ring) b z v p f.
            b IN ring_carrier R /\ z IN ring_carrier R /\
            v IN ring_carrier R /\ p IN ring_carrier R /\
            f IN ring_carrier R /\ ring_mul R v p = f
            ==> ring_mul R (ring_mul R b (ring_mul R z v)) p =
                ring_mul R (ring_mul R b f) (ring_mul R (ring_1 R) z)`);
        MATCH_MP_TAC(RING_RULE
         `!(R:A ring) b z v p f.
            b IN ring_carrier R /\ z IN ring_carrier R /\
            v IN ring_carrier R /\ p IN ring_carrier R /\
            f IN ring_carrier R /\ ring_mul R v p = f
            ==> ring_mul R (ring_mul R b (ring_mul R z (ring_neg R v))) p =
                ring_mul R (ring_mul R b f)
                  (ring_mul R (ring_neg R (ring_1 R)) z)`)] THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_POW; RH_POWSER_POW_COEFF_IN];
      COND_CASES_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!(R:A ring) b z v p.
            b IN ring_carrier R /\ z IN ring_carrier R /\
            v IN ring_carrier R /\ p IN ring_carrier R /\
            ring_mul R v p = ring_0 R
            ==> ring_mul R (ring_mul R b (ring_mul R z v)) p = ring_0 R`);
        MATCH_MP_TAC(RING_RULE
         `!(R:A ring) b z v p.
            b IN ring_carrier R /\ z IN ring_carrier R /\
            v IN ring_carrier R /\ p IN ring_carrier R /\
            ring_mul R v p = ring_0 R
            ==> ring_mul R (ring_mul R b (ring_mul R z (ring_neg R v))) p =
                ring_0 R`)] THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_POW; RH_POWSER_POW_COEFF_IN]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_sum R (0..d) (\x. if x = d - monomial_deg (r:I->num) then
      ring_mul R (ring_of_num R (binom (d,d - monomial_deg r) * FACT (monomial_deg r)))
      (ring_mul R (ring_pow R (ring_neg R (ring_1 R)) (monomial_deg r)) (ring_pow R
      (z:A) (d - monomial_deg r))) else ring_0 R)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[];
      REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG] THEN
      MATCH_MP_TAC(MESON[] `p ==> (if p then a else b:A) = a`) THEN
      CONJ_TAC THENL [ARITH_TAC; RING_CARRIER_TAC]];
    ASM_SMT_TAC[RING_SUM_EQ_0]]);;

let RH_EXCHANGE_CONST_MUL_APPLY = prove
 (`!(k:A ring) (s:V->bool) c w m.
        c IN ring_carrier k /\ w IN ring_carrier(powser_ring k s)
        ==> ring_mul (powser_ring k s) (poly_const k c) w m =
            ring_mul k c (w m)`,
  ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; POWSER_MUL_CONST]);;

let RH_EXCHANGE_SIGN_CONST = prove
 (`!(k:A ring) (s:V->bool) n.
        ring_pow (powser_ring k s)
          (ring_neg (powser_ring k s) (ring_1 (powser_ring k s))) n =
        poly_const k (ring_pow k (ring_neg k (ring_1 k)) n)`,
  ASM_SMT_TAC[POWSER_RING_CLAUSES; poly_1; POLY_CONST_NEG; RH_POLY_POW_CONST; RING_NEG;
    RING_1]);;

let RH_EXCHANGE_CONST_IN = prove
 (`!(k:A ring) (s:V->bool) c.
        c IN ring_carrier k ==> poly_const k c IN ring_carrier(powser_ring k s)`,
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_CONST;
    POLY_VARS_CONST]);;

let RH_EXCHANGE_LHS_VALUE = prove
 (`!(k:K ring) (Is:I->bool) (x:(S->num)->K) g d (r:I->num) (s:S->num).
        FINITE Is /\
        x IN ring_carrier(powser_ring k (:S)) /\
        g IN ring_carrier(powser_ring k (:S)) /\
        monomial_vars r SUBSET Is
        ==> ring_mul k
              (ring_of_num k (nproduct (monomial_vars r) (\i. FACT(r i))))
              (poly_mul k (rh_mv_rename k (INL:S->S+I) g)
                 (poly_pow k
                    (poly_sub k (rh_mv_rename k (INL:S->S+I) x)
                       (ring_sum (powser_ring k (:S+I)) Is
                          (\i. poly_var k (INR i))))
                    d)
                 (rh_series_blocks_sum_index (s,r))) =
            if monomial_deg r <= d
            then ring_mul k
                   (ring_of_num k (binom(d,d - monomial_deg r) *
                                   FACT(monomial_deg r)))
                   (ring_mul k (ring_pow k (ring_neg k (ring_1 k))
                                  (monomial_deg r))
                      (poly_mul k g (poly_pow k x (d - monomial_deg r)) s))
            else ring_0 k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RH_PRESSURE_SPLIT_RIGHT_COEFF] THEN
  ASM_SIMP_TAC[RH_EXCHANGE_LHS_RIGHT] THEN
  ABBREV_TAC `R = powser_ring (k:K ring) (:S)` THEN
  SUBGOAL_THEN `(x:(S->num)->K) IN ring_carrier R /\
                (g:(S->num)->K) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "R" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries (R:((S->num)->K)ring)
      (poly_pow R (poly_sub R (poly_const R x)
          (ring_sum (powser_ring R (:I)) Is (\i:I. poly_var R i))) d)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POWERSERIES_POW THEN
    MP_TAC(ISPECL [`powser_ring (R:((S->num)->K)ring) (:I)`;
                   `poly_const R (x:(S->num)->K):(I->num)->(S->num)->K`;
                   `ring_sum (powser_ring R (:I)) Is
                      (\i:I. poly_var (R:((S->num)->K)ring) i)`] RING_SUB) THEN
    REWRITE_TAC[RING_SUM] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST] THEN
  ABBREV_TAC
   `P = poly_pow R (poly_sub R (poly_const R x)
          (ring_sum (powser_ring R (:I)) Is
             (\i:I. poly_var (R:((S->num)->K)ring) i))) d
        :(I->num)->(S->num)->K` THEN
  SUBGOAL_THEN `(P:(I->num)->(S->num)->K) r IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (k:K ring)
      (ring_of_num k (nproduct (monomial_vars (r:I->num)) (\i. FACT(r i))))
      (ring_mul R g ((P:(I->num)->(S->num)->K) r) s) =
    ring_mul R g (ring_mul R (P r)
      (ring_of_num R (nproduct (monomial_vars r) (\i. FACT(r i))))) s`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_mul R g (ring_mul R ((P:(I->num)->(S->num)->K) r)
        (ring_of_num R (nproduct (monomial_vars (r:I->num))
                          (\i. FACT(r i))))) =
      ring_mul R (ring_of_num R (nproduct (monomial_vars r) (\i. FACT(r i))))
        (ring_mul R g (P r))`
    SUBST1_TAC THENL
     [RING_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_OF_NUM_POWSER_RING; RH_EXCHANGE_CONST_MUL_APPLY; RING_OF_NUM;
      RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:((S->num)->K)ring`; `Is:I->bool`; `x:(S->num)->K`;
                 `d:num`; `r:I->num`] RH_EXCHANGE_SHARE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RING_MUL_RZERO; POWSER_RING_CLAUSES; POLY_0]] THEN
  REWRITE_TAC[] THEN EXPAND_TAC "R" THEN
  REWRITE_TAC[RING_OF_NUM_POWSER_RING; RH_EXCHANGE_SIGN_CONST] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = ring_of_num (k:K ring)
                    (binom (d,d - monomial_deg (r:I->num)) *
                     FACT (monomial_deg r))` THEN
  ABBREV_TAC `e = ring_pow (k:K ring) (ring_neg k (ring_1 k))
                    (monomial_deg (r:I->num))` THEN
  SUBGOAL_THEN `(c:K) IN ring_carrier k /\ (e:K) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_POW; RING_NEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow R (x:(S->num)->K) (d - monomial_deg (r:I->num)) IN
                ring_carrier R`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier (k:K ring)
                    ==> (poly_const k a:(S->num)->K) IN ring_carrier R`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[RH_EXCHANGE_CONST_IN]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_mul R (poly_const k (c:K))
                (ring_mul R (poly_const k e)
                   (ring_mul R g (ring_pow R (x:(S->num)->K)
                      (d - monomial_deg (r:I->num))))) s` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN
    RING_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_EXCHANGE_CONST_MUL_APPLY; RING_MUL; POWSER_RING_CLAUSES]);;

let RH_EXCHANGE_VAR_POW_MUL = prove
 (`!(R:A ring) (p:(1->num)->A) D t.
        ring_powerseries R p
        ==> poly_mul R (poly_pow R (poly_var R one) D) p t =
            if D <= t one then p (\u. t one - D) else ring_0 R`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[POLY_POW; POLY_MUL_LID; LE_0; SUB_0] THEN
    ASM_SMT_TAC[FUN_EQ_THM; one];
    ALL_TAC] THEN
  X_GEN_TAC `t:1->num` THEN REWRITE_TAC[POLY_POW] THEN
  ASM_SIMP_TAC[GSYM POLY_MUL_ASSOC; RING_POWERSERIES_VAR; POWSER_VAR_MUL;
    RING_POWERSERIES_MUL; MONOMIAL_DIVIDES_VAR; RH_EXCHANGE_DIV_VAR;
      RING_POWERSERIES_POW] THEN
  ASM_CASES_TAC `SUC D <= (t:1->num) one` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `1 <= (t:1->num) one /\ D <= t one - 1 /\
                  t one - 1 - D = t one - SUC D`
    (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[]]);;

let RH_EXCHANGE_RIGHT_EXP = prove
 (`!(k:K ring) (x:(S->num)->K) q n.
        x IN ring_carrier(powser_ring k (:S)) /\ q IN ring_carrier k
        ==> rh_series_blocks_sum_equiv_right
              (rh_powser_subst k
                 (poly_mul k (rh_mv_rename k (INL:S->S+1) x)
                             (poly_var k (INR one)))
                 (rh_powser_rescale k q (rh_powser_exp k))) (\u. n) =
            ring_mul (powser_ring k (:S))
              (poly_const k (ring_mul k (ring_pow k q n)
                               (ring_inv k (ring_of_num k (FACT n)))))
              (ring_pow (powser_ring k (:S)) x n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:K ring` (INST_TYPE [`:S`,`:A`; `:1`,`:B`]
    RH_EXCHANGE_RIGHT_HOM)) THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun lem ->
    ASSUME_TAC(REWRITE_RULE (tl(CONJUNCTS POWSER_RING_CLAUSES))
                 (MATCH_MP lem th)))
    [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW]) THEN
  MP_TAC(ISPECL [`k:K ring`; `x:(S->num)->K`]
    (INST_TYPE [`:S`,`:A`; `:1`,`:B`] RH_EXCHANGE_RIGHT_RENAME)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `poly_var (k:K ring) (INR one:S+1) IN
                ring_carrier(powser_ring k (:S+1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
      RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_mul k (rh_mv_rename k (INL:S->S+1) x)
                  (poly_var (k:K ring) (INR one:S+1)) IN
                ring_carrier(powser_ring k (:S+1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `R = powser_ring (k:K ring) (:S)` THEN
  SUBGOAL_THEN
   `!j. rh_series_blocks_sum_equiv_right
          (poly_pow (k:K ring)
             (poly_mul k (rh_mv_rename k (INL:S->S+1) (x:(S->num)->K))
                         (poly_var k (INR one))) j) (\u:1. n) =
        if j = n then ring_pow (R:((S->num)->K)ring) x n else ring_0 R`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RH_EXCHANGE_RIGHT_VAR; RH_POWSER_POW_CONST_MUL;
      POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RING_POWERSERIES_VAR] THEN
    ASM_SIMP_TAC[POWSER_MUL_CONST; RING_POW; RING_POWERSERIES_POW;
                 RING_POWERSERIES_VAR] THEN
    MP_TAC(ISPECL [`R:((S->num)->K)ring`; `(:1)`; `one`; `j:num`]
      POWSER_VAR_POW_INDICATOR) THEN
    ASM_SMT_TAC[poly_pow; one; RING_MUL_RID; RING_MUL_RZERO; RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:S->num` THEN
  MP_TAC(ISPECL [`k:K ring`; `(:S)`] RH_EXCHANGE_CONST_MUL_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; RING_OF_NUM;
    RH_PRESSURE_SPLIT_RIGHT_COEFF] THEN
  REWRITE_TAC[rh_powser_subst; coeff; rh_powser_rescale; rh_powser_exp] THEN
  SUBGOAL_THEN
   `!j. poly_pow k (poly_mul k (rh_mv_rename k (INL:S->S+1) x)
                      (poly_var k (INR one))) j
          (rh_series_blocks_sum_index (s,(\u:1. n))) =
        if j = n then ring_pow (R:((S->num)->K)ring) x n s else ring_0 k`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SMT_TAC[RH_PRESSURE_SPLIT_RIGHT_COEFF; POWSER_RING_CLAUSES;
     POLY_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum (k:K ring) (:num) (\j. if j = n then ring_mul k
    (ring_mul k (ring_pow k q n) (ring_inv k (ring_of_num k (FACT n)))) (ring_pow
    (R:((S->num)->K)ring) x n s) else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RZERO; RING_MUL; RING_POW; RING_INV;
     RING_OF_NUM];
    REWRITE_TAC[RING_SUM_DELTA; IN_UNIV] THEN
    MATCH_MP_TAC(MESON[] `p ==> (if p then a else b:A) = a`) THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; RING_OF_NUM];
      SUBGOAL_THEN `ring_pow R (x:(S->num)->K) n IN ring_carrier R` MP_TAC THENL
       [ASM_SIMP_TAC[RING_POW];
        EXPAND_TAC "R" THEN
        ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries]]]]);;

let RH_EXCHANGE_RHS_VALUE = prove
 (`!(k:K ring) (Is:I->bool) (x:(S->num)->K) g q d (r:I->num) (s:S->num).
        FINITE Is /\
        x IN ring_carrier(powser_ring k (:S)) /\
        g IN ring_carrier(powser_ring k (:S)) /\
        q IN ring_carrier k /\ monomial_vars r SUBSET Is
        ==> poly_mul k (rh_mv_rename k (INL:S->S+1) g)
              (poly_mul k
                 (rh_powser_subst k
                    (poly_mul k (rh_mv_rename k (INL:S->S+1) x)
                                (poly_var k (INR one)))
                    (rh_powser_rescale k q (rh_powser_exp k)))
                 (ring_product (powser_ring k (:S+1)) Is
                    (\i. poly_pow k (poly_var k (INR one)) (r i))))
              (rh_series_blocks_sum_index (s,(\u:1. d))) =
            if monomial_deg r <= d
            then ring_mul k
                   (ring_mul k (ring_pow k q (d - monomial_deg r))
                      (ring_inv k (ring_of_num k (FACT(d - monomial_deg r)))))
                   (poly_mul k g (poly_pow k x (d - monomial_deg r)) s)
            else ring_0 k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RH_PRESSURE_SPLIT_RIGHT_COEFF] THEN
  MP_TAC(ISPEC `k:K ring` (INST_TYPE [`:S`,`:A`; `:1`,`:B`]
    RH_EXCHANGE_RIGHT_HOM)) THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun lem ->
    ASSUME_TAC(REWRITE_RULE (tl(CONJUNCTS POWSER_RING_CLAUSES))
                 (MATCH_MP lem th)))
    [RING_HOMOMORPHISM_MUL]) THEN
  MP_TAC(ISPECL [`k:K ring`; `g:(S->num)->K`]
    (INST_TYPE [`:S`,`:A`; `:1`,`:B`] RH_EXCHANGE_RIGHT_RENAME)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (k:K ring) (:S+1)`;
                 `powser_ring (powser_ring (k:K ring) (:S)) (:1)`;
                 `rh_series_blocks_sum_equiv_right
                    :(((S+1)->num)->K)->(1->num)->(S->num)->K`;
                 `Is:I->bool`; `\i:I. poly_var (k:K ring) (INR one:S+1)`;
                 `r:I->num`]
    (INST_TYPE [`:J`,`:K`] RING_HOMOMORPHISM_PRODUCT_POW)) THEN
  ASM_SIMP_TAC[RH_EXCHANGE_RIGHT_VAR; POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
    RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_VAR] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_product (powser_ring (powser_ring k (:S)) (:1)) Is
      (\i:I. poly_pow (powser_ring (k:K ring) (:S))
               (poly_var (powser_ring k (:S)) one) (r i)) =
    poly_pow (powser_ring k (:S)) (poly_var (powser_ring k (:S)) one)
      (monomial_deg r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[poly_pow] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (INST_TYPE [`:I`,`:J`] RH_EXCHANGE_POW_NSUM) o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                      RING_POWERSERIES_VAR];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[monomial_deg] THEN
    MATCH_MP_TAC NSUM_SUPERSET THEN
    ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_powser_subst k
      (poly_mul k (rh_mv_rename k (INL:S->S+1) x) (poly_var k (INR one)))
      (rh_powser_rescale k q (rh_powser_exp (k:K ring))) IN
    ring_carrier(powser_ring k (:S+1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    MATCH_MP_TAC RH_POWSER_SUBST_POWERSERIES THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POWERSERIES_MUL THEN
      MP_TAC(ISPECL [`k:K ring`; `x:(S->num)->K`]
        (INST_TYPE [`:S`,`:A`; `:1`,`:B`] RH_EXCHANGE_RIGHT_RENAME)) THEN
      ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; RING_POWERSERIES_VAR];
      ASM_SIMP_TAC[coeff; rh_powser_rescale; rh_powser_exp; RING_MUL; RING_POW;
        RING_INV; RING_OF_NUM]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `rh_powser_subst k
      (poly_mul k (rh_mv_rename k (INL:S->S+1) x) (poly_var k (INR one)))
      (rh_powser_rescale k q (rh_powser_exp (k:K ring)))` o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    REWRITE_RULE[ring_homomorphism]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT; REWRITE_RULE (tl(CONJUNCTS POWSER_RING_CLAUSES))
                 (ISPEC `powser_ring (k:K ring) (:S+1)` RING_MUL)] THEN
  ABBREV_TAC `R = powser_ring (k:K ring) (:S)` THEN
  MP_TAC(ISPECL [`k:K ring`; `x:(S->num)->K`; `q:K`;
                 `d - monomial_deg(r:I->num)`] RH_EXCHANGE_RIGHT_EXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `RE = rh_series_blocks_sum_equiv_right
          (rh_powser_subst k
             (poly_mul k (rh_mv_rename k (INL:S->S+1) x)
                         (poly_var k (INR one)))
             (rh_powser_rescale k q (rh_powser_exp (k:K ring))))` THEN
  SUBGOAL_THEN `ring_powerseries (R:((S->num)->K)ring)
                  (RE:(1->num)->(S->num)->K)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(RE:(1->num)->(S->num)->K) IN ring_carrier(powser_ring R (:1))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; RING_POWERSERIES_MUL; RING_POWERSERIES_POW;
               RING_POWERSERIES_VAR] THEN
  MP_TAC(ISPECL [`R:((S->num)->K)ring`; `RE:(1->num)->(S->num)->K`;
                 `poly_pow R (poly_var (R:((S->num)->K)ring) one)
                    (monomial_deg(r:I->num))`] POLY_MUL_SYM) THEN
  ASM_SIMP_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_VAR] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_EXCHANGE_VAR_POW_MUL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    ASM_SMT_TAC[RING_MUL_RZERO; POWSER_RING_CLAUSES; POLY_0]] THEN
  ABBREV_TAC `c = ring_mul (k:K ring) (ring_pow k q (d - monomial_deg (r:I->num)))
                    (ring_inv k (ring_of_num k (FACT (d - monomial_deg r))))` THEN
  SUBGOAL_THEN `(poly_const k (c:K):(S->num)->K) IN ring_carrier R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_EXCHANGE_CONST_IN; RING_POW; RING_MUL; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul R (poly_const k (c:K)) (ring_mul R g (ring_pow R
    (x:(S->num)->K) (d - monomial_deg (r:I->num)))) s` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN
    W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_SMT_TAC[RH_EXCHANGE_CONST_MUL_APPLY; RING_MUL; POWSER_RING_CLAUSES;
      RING_POW; RING_INV; RING_OF_NUM]]);;

let RH_EXCHANGE_SCALAR = prove
 (`!(f:A ring) L P ph V m a b sg Q1 Q2.
        field f /\
        L IN ring_carrier f /\ P IN ring_carrier f /\
        ph IN ring_carrier f /\ V IN ring_carrier f /\ m IN ring_carrier f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ sg IN ring_carrier f /\
        Q1 IN ring_carrier f /\ Q2 IN ring_carrier f /\
        ~(ph = ring_0 f) /\ ~(ring_mul f (ring_mul f m a) b = ring_0 f) /\
        ring_mul f L ph = ring_mul f (ring_mul f m a) (ring_mul f sg V) /\
        ring_mul f P ph = ring_mul f sg Q1
        ==> ring_mul f (ring_div f (ring_mul f Q1 Q2)
                          (ring_mul f (ring_mul f m a) b)) L =
            ring_mul f P (ring_mul f (ring_mul f Q2 (ring_inv f b)) V)`,
  FIELD_TAC);;

let RH_EXCHANGE_DIV_RMUL = prove
 (`!(f:A ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_mul f (ring_div f a b) b = a`,
  FIELD_TAC);;

let RH_EXCHANGE_ZERO_CASE = prove
 (`!(f:A ring) L ph c P.
        field f /\ L IN ring_carrier f /\ ph IN ring_carrier f /\
        c IN ring_carrier f /\ P IN ring_carrier f /\
        ~(ph = ring_0 f) /\ ring_mul f ph L = ring_0 f
        ==> ring_mul f c L = ring_mul f P (ring_0 f)`,
  FIELD_TAC);;

let RH_EXCHANGE_PRODUCT_DIV = prove
 (`!(k:A ring) (r:I->num) q Is.
        field k /\ ring_char k = 0 /\ q IN ring_carrier k /\ FINITE Is
        ==> ring_mul k
              (ring_product k Is
                 (\i. ring_div k (ring_pow k (ring_neg k q) (r i))
                                 (ring_of_num k (FACT(r i)))))
              (ring_of_num k (nproduct Is (\i. FACT(r i)))) =
            ring_pow k (ring_neg k q) (nsum Is r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`Is:I->bool`,`Is:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NPRODUCT_CLAUSES; NSUM_CLAUSES] THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_OF_NUM_1; ring_pow; RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `s:I->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (k:A ring) (ring_pow k (ring_neg k (q:A)) ((r:I->num) i))
      (ring_of_num k (FACT(r i))) IN ring_carrier k`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[ring_div; RING_MUL; RING_POW; RING_NEG; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_POW_ADD; RING_NEG] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring)
      (ring_div k (ring_pow k (ring_neg k (q:A)) ((r:I->num) i))
                  (ring_of_num k (FACT(r i))))
      (ring_of_num k (FACT(r i))) =
    ring_pow k (ring_neg k q) (r i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_EXCHANGE_DIV_RMUL; RING_POW; RING_NEG; RING_OF_NUM; RING_CHAR_EQ_0;
     FACT_NZ];
    ALL_TAC] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT; RING_OF_NUM; ring_div; RING_MUL; RING_POW; RING_NEG;
    RING_INV]);;

let RH_PRESSURE_EXCHANGE_EXCHANGE_COEFF = prove
 (`!(k:K ring) (Is:I->bool) (x:(S->num)->K) g q (r:I->num) d (s:S->num).
        field k /\ ring_char k = 0 /\ FINITE Is /\
        x IN ring_carrier(powser_ring k (:S)) /\
        g IN ring_carrier(powser_ring k (:S)) /\
        q IN ring_carrier k /\
        monomial_vars r SUBSET Is /\ FINITE(monomial_vars s)
        ==> ring_mul k (ring_div k (ring_pow k q d) (ring_of_num k (FACT d)))
              (poly_mul k (rh_mv_rename k (INL:S->S+I) g)
                 (poly_pow k
                    (poly_sub k (rh_mv_rename k (INL:S->S+I) x)
                       (ring_sum (powser_ring k (:S+I)) Is
                          (\i. poly_var k (INR i))))
                    d)
                 (rh_series_blocks_sum_index (s,r))) =
            ring_mul k
              (ring_product k Is
                 (\i. ring_div k (ring_pow k (ring_neg k q) (r i))
                                 (ring_of_num k (FACT(r i)))))
              (poly_mul k (rh_mv_rename k (INL:S->S+1) g)
                 (poly_mul k
                    (rh_powser_subst k
                       (poly_mul k (rh_mv_rename k (INL:S->S+1) x)
                                   (poly_var k (INR one)))
                       (rh_powser_rescale k q (rh_powser_exp k)))
                    (ring_product (powser_ring k (:S+1)) Is
                       (\i. poly_pow k (poly_var k (INR one)) (r i))))
                 (rh_series_blocks_sum_index (s,(\u:1. d))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(r:I->num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_EXCHANGE_LHS_VALUE) THEN
  MP_TAC(SPEC_ALL RH_EXCHANGE_RHS_VALUE) THEN
  MP_TAC(ISPECL [`k:K ring`; `r:I->num`; `q:K`; `Is:I->bool`]
    RH_EXCHANGE_PRODUCT_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `nproduct Is (\i. FACT((r:I->num) i)) =
    nproduct (monomial_vars r) (\i. FACT(r i)) /\
    nsum Is r = monomial_deg r`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NPRODUCT_SUPERSET THEN ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM;
        FACT];
      REWRITE_TAC[monomial_deg] THEN MATCH_MP_TAC NSUM_SUPERSET THEN
      ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `LS = poly_mul (k:K ring) (rh_mv_rename k (INL:S->S+I) (g:(S->num)->K))
           (poly_pow k
              (poly_sub k (rh_mv_rename k (INL:S->S+I) (x:(S->num)->K))
                 (ring_sum (powser_ring k (:S+I)) Is
                    (\i. poly_var k (INR i))))
              d)
           (rh_series_blocks_sum_index (s,(r:I->num)))` THEN
  ABBREV_TAC
   `RS = poly_mul (k:K ring) (rh_mv_rename k (INL:S->S+1) (g:(S->num)->K))
           (poly_mul k
              (rh_powser_subst k
                 (poly_mul k (rh_mv_rename k (INL:S->S+1) (x:(S->num)->K))
                             (poly_var k (INR one)))
                 (rh_powser_rescale k (q:K) (rh_powser_exp k)))
              (ring_product (powser_ring k (:S+1)) Is
                 (\i. poly_pow k (poly_var k (INR one)) ((r:I->num) i))))
           (rh_series_blocks_sum_index (s,(\u:1. d)))` THEN
  ABBREV_TAC
   `P = ring_product (k:K ring) Is
          (\i. ring_div k (ring_pow k (ring_neg k (q:K)) ((r:I->num) i))
                          (ring_of_num k (FACT(r i))))` THEN
  ABBREV_TAC `ph = ring_of_num (k:K ring)
                     (nproduct (monomial_vars (r:I->num)) (\i. FACT(r i)))` THEN
  ABBREV_TAC `D = monomial_deg (r:I->num)` THEN
  ABBREV_TAC `V = poly_mul (k:K ring) (g:(S->num)->K)
                    (poly_pow k (x:(S->num)->K) (d - D)) (s:S->num)` THEN
  SUBGOAL_THEN
   `(LS:K) IN ring_carrier k /\ (P:K) IN ring_carrier k /\
    (ph:K) IN ring_carrier k /\ (V:K) IN ring_carrier k /\ ~(ph = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_POLY_MUL_IN; RING_PRODUCT; RING_OF_NUM; RING_CHAR_EQ_0;
     NPRODUCT_EQ_0; FACT_NZ];
    ALL_TAC] THEN
  ASM_CASES_TAC `D <= d` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RH_EXCHANGE_ZERO_CASE THEN EXISTS_TAC `ph:K` THEN
    ASM_SMT_TAC[ring_div; RING_MUL; RING_POW; RING_INV; RING_OF_NUM]] THEN
  SUBGOAL_THEN `ring_pow k q d =
                ring_mul k (ring_pow k q D) (ring_pow (k:K ring) (q:K) (d - D))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (k:K ring) (FACT d) =
    ring_mul k (ring_mul k (ring_of_num k (binom(d,d - D)))
                           (ring_of_num k (FACT D)))
               (ring_of_num k (FACT (d - D)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_MUL; BINOM_FACT];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_EXCHANGE_SCALAR THEN MAP_EVERY EXISTS_TAC [`ph:K`;
    `ring_pow (k:K ring) (ring_neg k (ring_1 k)) D`] THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_POW; RING_NEG; RING_1] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_MUL; RING_CHAR_EQ_0; MULT_EQ_0; FACT_NZ; BINOM_EQ_0];
    ASM_SMT_TAC[RING_OF_NUM_MUL; RING_MUL_SYM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_neg k q = ring_mul (k:K ring) (ring_neg k (ring_1 k)) q`
  SUBST1_TAC THENL
   [W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_POW; RING_NEG; RING_1]]);;
