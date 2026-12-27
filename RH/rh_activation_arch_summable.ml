(* ========================================================================= *)
(* Absolute summability for a polynomial coefficient array, the              *)
(* archimedean input to the activation cost estimate. Each row (variable)    *)
(* and tap (power) has a budget; if the polynomial of each tap has weighted  *)
(* l1 norm, at row radii the exponentials of their budgets, strictly less    *)
(* than the exponential of the tap budget, then all the coefficients of all  *)
(* products of tap powers are summable after adjustment for the budgets      *)
(* (RH_ACTIVATION_ARCH_SUMMABLE_WEIGHTED).                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*   - Summability and sums of real families are family_summable and         *)
(*     family_sum of Multivariate/family_sums.ml over an explicit index      *)
(*     set, through lift and drop (unordered sums).                          *)
(*   - RH_ACTIVATION_ARCH_SUM_PI_LE: J and s are finite sets; the map e is   *)
(*     injective on s in the J coordinates; the summation set is an index    *)
(*     set t of any type B with e x i IN t.                                  *)
(*   - The absolute value is v:R->real with absolute_value r v               *)
(*     (ANT/dedekind_absolute.ml); polynomials over the ring r in variables  *)
(*     of the finite set xs are those of ring_carrier(poly_ring r xs) (the   *)
(*     encoding of Tensor/tr_shared_mv_polynomial_coefficient.ml), the       *)
(*     coefficient of p at d is p d, and the multi-indices are d:V->num      *)
(*     and k:W->num with monomial_vars inside xs and J, so the index set     *)
(*     of RH_ACTIVATION_ARCH_SUMMABLE_WEIGHTED is their CROSS.               *)
(*   - The weighted l1 norm is tr_mv_polynomial_l1 r v rad of                *)
(*     Tensor/tr_shared_mv_polynomial_norm.ml; the radius of a budget x is   *)
(*     the real rh_activation_arch_radius x = exp x (nonnegative,            *)
(*     RH_ACTIVATION_ARCH_RADIUS_NONNEG); the row radii are                  *)
(*     \x. rh_activation_arch_radius (a x).                                  *)
(* Lemmas: RH_ACTIVATION_ARCH_MAP_PROD_POW_LE (for a seminorm with value at  *)
(* most 1 at 1), and bounds on finite partial sums                           *)
(* (RH_ACTIVATION_ARCH_SUM_PI_LE_BOUND, _GEOM_PARTIAL_LE,                    *)
(* _WEIGHTED_ROW_LE), which give summability by FAMILY_SUMMABLE_POS.         *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Tensor/tr_shared_mv_polynomial_norm.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A partial rectangular sum bound.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_ARCH_SUM_PI_LE_BOUND = prove
 (`!J:I->bool. FINITE J
     ==> !(t:B->bool) (f:I->B->real) (c:I->real) (e:A->I->B) (s:A->bool).
           FINITE s /\
           (!i y. i IN J /\ y IN t ==> &0 <= f i y) /\
           (!i u. i IN J /\ FINITE u /\ u SUBSET t ==> sum u (f i) <= c i) /\
           (!x i. x IN s /\ i IN J ==> e x i IN t) /\
           (!x y. x IN s /\ y IN s /\ (!i. i IN J ==> e x i = e y i) ==> x = y)
           ==> sum s (\x. product J (\i. f i (e x i))) <= product J c`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; PRODUCT_CLAUSES] THEN
    ASM_SMT_TAC[SUM_CONST; CARD_LE_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `J:I->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN
  MP_TAC(ISPECL [`\x:A. (e:A->I->B) x j`;
                 `\x:A. (f:I->B->real) j (e x j)
                   * product J (\i. f i (e x i))`;
                 `s:A->bool`; `IMAGE (\x:A. (e:A->I->B) x j) s`]
                   SUM_GROUP) THEN
  ASM_SIMP_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE (\x:A. (e:A->I->B) x j) s) (\y.
    (f:I->B->real) j y * product (J:I->bool) (c:I->real))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    X_GEN_TAC `b:B` THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `sum {x | x IN s /\ (e:A->I->B) x j = b}
          (\x. (f:I->B->real) j (e x j) * product J (\i. f i (e x i))) =
      f j b * sum {x | x IN s /\ e x j = b} (\x. product J (\i. f i (e x i)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[SUM_LMUL; SUM_EQ]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[FINITE_SUBSET];
    REWRITE_TAC[SUM_RMUL; ETA_AX] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; IN_INSERT; SUBSET; FORALL_IN_IMAGE];
      ASM_SMT_TAC[SUM_CLAUSES; FINITE_EMPTY]]]);;

let RH_ACTIVATION_ARCH_SUM_PI_LE = prove
 (`!(J:I->bool) (t:B->bool) (f:I->B->real) (e:A->I->B) (s:A->bool).
        FINITE J /\ FINITE s /\
        (!i y. i IN J /\ y IN t ==> &0 <= f i y) /\
        (!i. i IN J ==> family_summable t (\y. lift(f i y))) /\
        (!x i. x IN s /\ i IN J ==> e x i IN t) /\
        (!x y. x IN s /\ y IN s /\ (!i. i IN J ==> e x i = e y i) ==> x = y)
        ==> sum s (\x. product J (\i. f i (e x i))) <=
            product J (\i. drop(family_sum t (\y. lift(f i y))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_ARCH_SUM_PI_LE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t:B->bool`; `\y. lift((f:I->B->real) i y)`;
                 `family_sum t (\y. lift((f:I->B->real) i y))`; `u:B->bool`]
         FAMILY_SUMS_DROP_PARTIAL_LE) THEN
  ASM_SIMP_TAC[LIFT_DROP; DROP_VSUM; o_DEF; ETA_AX; FAMILY_SUMS_FAMILY_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The exponential radius of a budget.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_activation_arch_radius = new_definition
 `rh_activation_arch_radius (x:real) = exp x`;;

let RH_ACTIVATION_ARCH_RADIUS_NONNEG = prove
 (`!x. &0 <= rh_activation_arch_radius x`,
  REWRITE_TAC[rh_activation_arch_radius; REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Summability after damping by a linear function of degrees.                *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_ARCH_ABSOLUTE_SEMINORM = prove
 (`!(r:R ring) v.
        absolute_value r v
        ==> tr_mv_polynomial_ring_seminorm r v /\ v (ring_1 r) <= &1`,
  ASM_SMT_TAC[tr_mv_polynomial_ring_seminorm; ABSOLUTE_VALUE_0;
    ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_TRIANGLE; ABSOLUTE_VALUE_MUL;
    ABSOLUTE_VALUE_1]);;

let RH_ACTIVATION_ARCH_SEMINORM_POW_LE = prove
 (`!(R:A ring) n x m.
        tr_mv_polynomial_ring_seminorm R n /\ n (ring_1 R) <= &1 /\
        x IN ring_carrier R
        ==> n(ring_pow R x m) <= n x pow m`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; real_pow] THEN
  ASM_SMT_TAC[REAL_LE_TRANS; tr_mv_polynomial_ring_seminorm; RING_POW;
    REAL_LE_LMUL; TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG]);;

let RH_ACTIVATION_ARCH_MAP_PROD_POW_LE = prove
 (`!(R:A ring) n (J:I->bool) (t:I->A) (k:I->num).
        tr_mv_polynomial_ring_seminorm R n /\ n (ring_1 R) <= &1 /\
        FINITE J /\ (!i. i IN J ==> t i IN ring_carrier R)
        ==> n(ring_product R J (\i. ring_pow R (t i) (k i))) <=
            product J (\i. n(t i) pow k i)`,
  REPLICATE_TAC 2 GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES; PRODUCT_CLAUSES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `J:I->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `t:I->A` THEN DISCH_TAC THEN X_GEN_TAC `k:I->num` THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; PRODUCT_CLAUSES; RING_POW; IN_INSERT] THEN
  TRANS_TAC REAL_LE_TRANS `(n:A->real)(ring_pow R (t(j:I)) (k j)) *
    n(ring_product R J (\i:I. ring_pow R (t i) (k i)))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
      REWRITE_RULE[tr_mv_polynomial_ring_seminorm]) THEN
    ASM_SIMP_TAC[RING_POW; RING_PRODUCT; IN_INSERT];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG; RING_POW; IN_INSERT];
    ASM_MESON_TAC[RH_ACTIVATION_ARCH_SEMINORM_POW_LE; IN_INSERT];
    ASM_SMT_TAC[TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG; RING_PRODUCT];
    FIRST_X_ASSUM(MP_TAC o SPEC `t:I->A`) THEN ASM_SIMP_TAC[IN_INSERT]]);;

let RH_ACTIVATION_ARCH_L1_PARTIAL_LE = prove
 (`!(r:R ring) v (rad:V->real) p (D:(V->num)->bool).
        tr_mv_polynomial_ring_seminorm r v /\ (!i. &0 <= rad i) /\
        (!m. p m IN ring_carrier r) /\ FINITE {m | ~(p m = ring_0 r)} /\
        FINITE D
        ==> sum D (\d. v (p d) * tr_mv_polynomial_radius_weight rad d) <=
            tr_mv_polynomial_l1 r v rad p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `v:R->real`; `rad:V->real`; `p:(V->num)->R`;
                 `D UNION {m | ~((p:(V->num)->R) m = ring_0 r)}`]
         TR_MV_NORM_L1_SUPERSET) THEN
  ASM_SMT_TAC[FINITE_UNION; tr_mv_polynomial_ring_seminorm; SUM_SUBSET_SIMPLE;
              REAL_LE_MUL; TR_MV_POLYNOMIAL_RADIUS_WEIGHT_NONNEG;
              TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG]);;

let RH_ACTIVATION_ARCH_RADIUS_WEIGHT_EXP = prove
 (`!(xs:V->bool) (a:V->real) d.
        FINITE xs /\ monomial_vars d SUBSET xs
        ==> tr_mv_polynomial_radius_weight
              (\x. rh_activation_arch_radius (a x)) d =
            exp(sum xs (\x. &(d x) * a x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_mv_polynomial_radius_weight; rh_activation_arch_radius] THEN
  SUBGOAL_THEN
   `sum xs (\x. &((d:V->num) x) * (a:V->real) x) =
    sum (monomial_vars d) (\x. &(d x) * a x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_SUPERSET THEN ASM_SIMP_TAC[monomial_vars;
      IN_ELIM_THM; REAL_MUL_LZERO];
    ASM_SIMP_TAC[REAL_EXP_SUM; REAL_EXP_N; FINITE_SUBSET]]);;

let RH_ACTIVATION_ARCH_GEOM_PARTIAL_LE = prove
 (`!q (u:num->bool).
        &0 <= q /\ q < &1 /\ FINITE u
        ==> sum u (\n. q pow n) <= inv(&1 - q)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[num_FINITE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  TRANS_TAC REAL_LE_TRANS `sum(0..N) (\n. q pow n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0; REAL_POW_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:real`; `N:num`] SUM_GP_BASIC) THEN
  SUBGOAL_THEN `&0 < &1 - q` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ th)]) THEN
  ASM_SMT_TAC[REAL_MUL_RINV; REAL_POW_LE]);;

let RH_ACTIVATION_ARCH_WEIGHTED_ROW_LE = prove
 (`!(r:R ring) (v:R->real) (xs:V->bool) (J:W->bool) (a:V->real) (b:W->real)
    (tp:W->(V->num)->R) (k:W->num) (D:(V->num)->bool).
        absolute_value r v /\ FINITE xs /\ FINITE J /\
        (!i. i IN J ==> tp i IN ring_carrier(poly_ring r xs)) /\
        FINITE D /\ (!d. d IN D ==> monomial_vars d SUBSET xs)
        ==> sum D (\d. v (ring_product (poly_ring r xs) J
                            (\i. ring_pow (poly_ring r xs) (tp i) (k i)) d) *
                       exp(--(sum J (\i. &(k i) * b i) -
                              sum xs (\x. &(d x) * a x)))) <=
            product J
              (\i. (tr_mv_polynomial_l1 r v
                      (\x. rh_activation_arch_radius (a x)) (tp i) *
                    exp(--(b i))) pow k i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    RH_ACTIVATION_ARCH_ABSOLUTE_SEMINORM) THEN
  ABBREV_TAC `rad = \x:V. rh_activation_arch_radius (a x)` THEN
  SUBGOAL_THEN `!x:V. &0 <= rad x` ASSUME_TAC THENL
   [EXPAND_TAC "rad" THEN REWRITE_TAC[RH_ACTIVATION_ARCH_RADIUS_NONNEG];
    ALL_TAC] THEN
  ABBREV_TAC `pk = ring_product (poly_ring r xs) J
                     (\i:W. ring_pow (poly_ring r xs) ((tp:W->(V->num)->R) i)
                                     (k i))` THEN
  SUBGOAL_THEN `pk IN ring_carrier(poly_ring (r:R ring) (xs:V->bool))`
  ASSUME_TAC
    THENL [EXPAND_TAC "pk" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum D (\d. (v:R->real) ((pk:(V->num)->R) d) *
               exp(--(sum J (\i:W. &(k i) * b i) -
                      sum xs (\x. &(d x) * (a:V->real) x)))) =
    sum D (\d. v (pk d) * tr_mv_polynomial_radius_weight rad d) *
    exp(--(sum J (\i. &(k i) * b i)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `d:V->num` THEN DISCH_TAC THEN
    EXPAND_TAC "rad" THEN
    ASM_SIMP_TAC[RH_ACTIVATION_ARCH_RADIUS_WEIGHT_EXP] THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_EXP_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(--(sum J (\i:W. &((k:W->num) i) * (b:W->real) i))) =
    product J (\i. exp(--(b i)) pow k i)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_NEG; REAL_EXP_SUM; PRODUCT_EQ; REAL_EXP_N]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_MUL; PRODUCT_MUL] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[PRODUCT_POS_LE; REAL_POW_LE; REAL_EXP_POS_LE]] THEN
  TRANS_TAC REAL_LE_TRANS `tr_mv_polynomial_l1 (r:R ring) (v:R->real)
    (rad:V->real) (pk:(V->num)->R)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_ARCH_L1_PARTIAL_LE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `pk IN ring_carrier(poly_ring (r:R ring) (xs:V->bool))` THEN
    SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  EXPAND_TAC "pk" THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ACTIVATION_ARCH_MAP_PROD_POW_LE o
    lhand o snd) THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_L1; POLY_RING; TR_MV_POLYNOMIAL_L1_ONE;
               ABSOLUTE_VALUE_0]);;

let RH_ACTIVATION_ARCH_SUMMABLE_WEIGHTED = prove
 (`!(r:R ring) (v:R->real) (xs:V->bool) (J:W->bool) (a:V->real) (b:W->real)
    (tp:W->(V->num)->R).
        absolute_value r v /\ FINITE xs /\ FINITE J /\
        (!i. i IN J ==> tp i IN ring_carrier(poly_ring r xs)) /\
        (!i. i IN J
             ==> tr_mv_polynomial_l1 r v (\x. rh_activation_arch_radius (a x))
                   (tp i) < exp(b i))
        ==> family_summable
              ({d | monomial_vars d SUBSET xs} CROSS
               {k | monomial_vars k SUBSET J})
              (\dk. lift(v (ring_product (poly_ring r xs) J
                              (\i. ring_pow (poly_ring r xs) (tp i) (SND dk i))
                              (FST dk)) *
                         exp(--(sum J (\i. &(SND dk i) * b i) -
                                sum xs (\x. &(FST dk x) * a x)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    RH_ACTIVATION_ARCH_ABSOLUTE_SEMINORM) THEN
  ABBREV_TAC
   `q = \i:W. tr_mv_polynomial_l1 (r:R ring) v
                (\x. rh_activation_arch_radius ((a:V->real) x))
                ((tp:W->(V->num)->R) i) * exp(--((b:W->real) i))` THEN
  SUBGOAL_THEN `!i:W. i IN J ==> &0 <= q i /\ q i < &1` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    X_GEN_TAC `i:W` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE;
                  TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG;
                  TR_MV_POLYNOMIAL_L1; RH_ACTIVATION_ARCH_RADIUS_NONNEG];
      TRANS_TAC REAL_LTE_TRANS `exp((b:W->real) i) * exp(--(b i))` THEN
      ASM_SMT_TAC[REAL_LT_RMUL_EQ; REAL_EXP_POS_LT; REAL_EXP_ADD;
        REAL_EXP_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:W->num. !d:V->num.
      ring_product (poly_ring r xs) J
        (\i. ring_pow (poly_ring r xs) ((tp:W->(V->num)->R) i) (k i)) d
      IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`poly_ring (r:R ring) (xs:V->bool)`; `J:W->bool`;
                   `\i:W. ring_pow (poly_ring r xs) ((tp:W->(V->num)->R) i)
                                   (k i)`] RING_PRODUCT) THEN
    SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  W(fun (_,w) ->
    MP_TAC(ISPECL [rand(rator w); rand w] FAMILY_SUMMABLE_POS)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LIFT_DROP; REAL_LE_MUL; REAL_EXP_POS_LE; ABSOLUTE_VALUE_POS];
    DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC `product (J:W->bool) (\i. inv(&1 - q i))` THEN
  X_GEN_TAC `tt:((V->num)#(W->num))->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tt")) THEN
  ASM_SIMP_TAC[DROP_VSUM; LIFT_DROP; o_DEF] THEN
  W(fun (_,w) -> let f = rand(lhand w) in
    MP_TAC(ISPECL [`SND:(V->num)#(W->num)->W->num`; f;
                   `tt:((V->num)#(W->num))->bool`;
                   `IMAGE (SND:(V->num)#(W->num)->W->num) tt`] SUM_GROUP)) THEN
  ASM_SIMP_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE (SND:(V->num)#(W->num)->W->num) tt) (\k.
    product (J:W->bool) (\i. (q:W->real) i pow k i))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  X_GEN_TAC `k:W->num` THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(V->num)#(W->num)` STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE (FST:(V->num)#(W->num)->V->num) {p | p IN
    tt /\ SND p = (k:W->num)}) (\d:V->num. (v:R->real) (ring_product (poly_ring
    r xs) J (\i:W. ring_pow (poly_ring r xs) ((tp:W->(V->num)->R) i) (k i)) d)
    * exp(--(sum J (\i. &(k i) * (b:W->real) i) - sum xs (\y. &(d y) *
    (a:V->real) y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) SUM_IMAGE (rand w))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[PAIR];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; o_THM];
    EXPAND_TAC "q" THEN
    MATCH_MP_TAC RH_ACTIVATION_ARCH_WEIGHTED_ROW_LE THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[IN_CROSS]]];
   MP_TAC(ISPECL
   [`(:num)`; `\i:W n:num. (q:W->real) i pow n`; `\i:W. inv(&1 - q i)`;
    `\k:W->num i:W. k i`; `IMAGE (SND:(V->num)#(W->num)->W->num) tt`]
   (MATCH_MP RH_ACTIVATION_ARCH_SUM_PI_LE_BOUND
             (ASSUME `FINITE (J:W->bool)`))) THEN
  REWRITE_TAC[IN_UNIV; SUBSET_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE; REAL_POW_LE; RH_ACTIVATION_ARCH_GEOM_PARTIAL_LE;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REMOVE_THEN "tt" MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_CROSS_FST_SND; IN_ELIM_THM; monomial_vars] THEN
  ASM_SMT_TAC[FUN_EQ_THM]]);;
