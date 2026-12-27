(* ========================================================================= *)
(* The weighted l1 seminorm of a multivariate polynomial: the sum over the   *)
(* support of v (coefficient) times the radius weight of the monomial, for   *)
(* a seminorm v on the coefficients and a nonnegative polyradius; it is a    *)
(* ring seminorm (TR_MV_POLYNOMIAL_L1) and bounds coefficients               *)
(* (TR_MV_POLYNOMIAL_COEFF_WEIGHT_LE_L1, TR_MV_POLYNOMIAL_COEFF_LE_L1).      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in Tensor/tr_shared_mv_polynomial_coefficient.ml.        *)
(* - A ring seminorm on a ring r is a function v:A->real with                *)
(*   tr_mv_polynomial_ring_seminorm r v: v 0 = 0, v (-x) = v x, subadditive  *)
(*   and submultiplicative on the carrier (nonnegativity follows:            *)
(*   TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG). The tree has no other notion of *)
(*   a ring seminorm; an absolute value (absolute_value of                   *)
(*   ANT/dedekind_absolute.ml) is one.                                       *)
(* - The polyradius is rad:V->real with nonnegativity hypotheses where       *)
(*   needed.                                                                 *)
(* - The seminorm is tr_mv_polynomial_l1 r v rad, a function on              *)
(*   polynomials, with the weight tr_mv_polynomial_radius_weight rad d of    *)
(*   the monomial d.                                                         *)
(* Priority: prioritize_real, the seminorms are real.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_mv_polynomial_ring_seminorm = new_definition
 `tr_mv_polynomial_ring_seminorm (r:A ring) (v:A->real) <=>
        v (ring_0 r) = &0 /\
        (!x. x IN ring_carrier r ==> v (ring_neg r x) = v x) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> v (ring_add r x y) <= v x + v y) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> v (ring_mul r x y) <= v x * v y)`;;

let TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG = prove
 (`!(r:A ring) v x.
        tr_mv_polynomial_ring_seminorm r v /\ x IN ring_carrier r ==> &0 <= v x`,
  REWRITE_TAC[tr_mv_polynomial_ring_seminorm] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (MP_TAC o SPECL [`x:A`; `ring_neg r x:A`]) (K ALL_TAC))))
   ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_NEG; RING_ADD_RNEG] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Radius weights.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_mv_polynomial_radius_weight = new_definition
 `tr_mv_polynomial_radius_weight (rad:V->real) (d:V->num) =
        product (monomial_vars d) (\i. rad i pow d i)`;;

let TR_MV_POLYNOMIAL_RADIUS_WEIGHT_NONNEG = prove
 (`!(rad:V->real) d.
        (!i. &0 <= rad i) ==> &0 <= tr_mv_polynomial_radius_weight rad d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_radius_weight] THEN
  MATCH_MP_TAC PRODUCT_POS_LE_GEN THEN ASM_SIMP_TAC[REAL_POW_LE]);;

let TR_MV_POLYNOMIAL_RADIUS_WEIGHT_ONE = prove
 (`!d:V->num. tr_mv_polynomial_radius_weight (\i. &1) d = &1`,
  REWRITE_TAC[tr_mv_polynomial_radius_weight; REAL_POW_ONE; PRODUCT_ONE]);;

let TR_MV_POLYNOMIAL_RADIUS_WEIGHT_ZERO = prove
 (`!rad:V->real. tr_mv_polynomial_radius_weight rad monomial_1 = &1`,
  REWRITE_TAC[tr_mv_polynomial_radius_weight; MONOMIAL_VARS_1;
              PRODUCT_CLAUSES]);;

let TR_MV_POLYNOMIAL_RADIUS_WEIGHT_ADD = prove
 (`!(rad:V->real) d e.
        FINITE(monomial_vars d) /\ FINITE(monomial_vars e)
        ==> tr_mv_polynomial_radius_weight rad (monomial_mul d e) =
            tr_mv_polynomial_radius_weight rad d *
            tr_mv_polynomial_radius_weight rad e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_mv_polynomial_radius_weight; MONOMIAL_VARS_MUL] THEN
  REWRITE_TAC[monomial_mul; REAL_POW_ADD] THEN
  ASM_SIMP_TAC[PRODUCT_MUL; FINITE_UNION] THEN BINOP_TAC THEN
  MATCH_MP_TAC PRODUCT_SUPERSET THEN
  REWRITE_TAC[SUBSET_UNION; monomial_vars; IN_ELIM_THM; IN_UNION] THEN
  SIMP_TAC[real_pow]);;

let TR_MV_POLYNOMIAL_RADIUS_WEIGHT_SINGLE = prove
 (`!(rad:V->real) i n.
        tr_mv_polynomial_radius_weight rad (\j. if j = i then n else 0) =
        rad i pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_mv_polynomial_radius_weight] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[monomial_vars; COND_ID; EMPTY_GSPEC; PRODUCT_CLAUSES;
                    real_pow];
    SUBGOAL_THEN `monomial_vars (\j:V. if j = i then n else 0) = {i}`
    SUBST1_TAC THENL
     [REWRITE_TAC[monomial_vars; EXTENSION; IN_ELIM_THM; IN_SING] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PRODUCT_SING]]]);;

(* ------------------------------------------------------------------------- *)
(* The weighted l1 seminorm.                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_mv_polynomial_l1 = new_definition
 `tr_mv_polynomial_l1 (r:A ring) (v:A->real) (rad:V->real) (p:(V->num)->A) =
        sum {d | ~(p d = ring_0 r)}
            (\d. v (p d) * tr_mv_polynomial_radius_weight rad d)`;;

let TR_MV_NORM_POLY_RING_OPS = prove
 (`!(r:A ring) (s:V->bool).
        ring_0(poly_ring r s) = poly_0 r /\
        ring_neg(poly_ring r s) = poly_neg r /\
        ring_add(poly_ring r s) = poly_add r /\
        ring_mul(poly_ring r s) = poly_mul r`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let TR_MV_NORM_RING_SUM = prove
 (`!(r:A ring) v (f:K->A) u.
        tr_mv_polynomial_ring_seminorm r v /\ FINITE u /\
        (!x. x IN u ==> f x IN ring_carrier r)
        ==> v (ring_sum r u f) <= sum u (\x. v (f x))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_mv_polynomial_ring_seminorm]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES; SUM_CLAUSES; REAL_LE_REFL] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `u:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; SUM_CLAUSES; RING_SUM]);;

let TR_MV_NORM_L1_SUPERSET = prove
 (`!(r:A ring) v (rad:V->real) p t.
        v (ring_0 r) = &0 /\ FINITE t /\ {d | ~(p d = ring_0 r)} SUBSET t
        ==> tr_mv_polynomial_l1 r v rad p =
            sum t (\d. v (p d) * tr_mv_polynomial_radius_weight rad d)`,
  REWRITE_TAC[tr_mv_polynomial_l1] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SIMP_TAC[] THEN ASM_REWRITE_TAC[REAL_MUL_LZERO]);;

let TR_MV_NORM_L1_0 = prove
 (`!(r:A ring) v (rad:V->real).
        tr_mv_polynomial_l1 r v rad (poly_0 r:(V->num)->A) = &0`,
  REWRITE_TAC[tr_mv_polynomial_l1; POLY_0; EMPTY_GSPEC; SUM_CLAUSES]);;

let TR_MV_NORM_L1_NEG = prove
 (`!(r:A ring) v (rad:V->real) s p.
        tr_mv_polynomial_ring_seminorm r v /\ p IN ring_carrier(poly_ring r s)
        ==> tr_mv_polynomial_l1 r v rad (poly_neg r p) =
            tr_mv_polynomial_l1 r v rad p`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_CARRIER_POLY_RING; IN_ELIM_THM;
                              tr_mv_polynomial_ring_seminorm]) THEN
  REWRITE_TAC[tr_mv_polynomial_l1; poly_neg] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0] THEN MATCH_MP_TAC SUM_EQ THEN
  ASM_SIMP_TAC[]);;

let TR_MV_NORM_L1_ADD = prove
 (`!(r:A ring) v (rad:V->real) s p q.
        tr_mv_polynomial_ring_seminorm r v /\ (!i. &0 <= rad i) /\
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> tr_mv_polynomial_l1 r v rad (poly_add r p q) <=
            tr_mv_polynomial_l1 r v rad p + tr_mv_polynomial_l1 r v rad q`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_CARRIER_POLY_RING; IN_ELIM_THM]) THEN
  MP_TAC(ASSUME `tr_mv_polynomial_ring_seminorm (r:A ring) (v:A->real)`) THEN
  REWRITE_TAC[tr_mv_polynomial_ring_seminorm] THEN STRIP_TAC THEN
  ABBREV_TAC
   `u = {m | ~((p:(V->num)->A) m = ring_0 r)} UNION
        {m | ~((q:(V->num)->A) m = ring_0 r)}` THEN
  SUBGOAL_THEN `FINITE(u:(V->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL
    [`r:A ring`; `v:A->real`; `rad:V->real`; t; `u:(V->num)->bool`]
      TR_MV_NORM_L1_SUPERSET))
   [`poly_add r (p:(V->num)->A) q`; `p:(V->num)->A`; `q:(V->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; poly_add] THEN
  ASM_SMT_TAC[RING_ADD_LZERO; SUM_ADD; SUM_LE;
    REAL_ADD_RDISTRIB; REAL_LE_RMUL; TR_MV_POLYNOMIAL_RADIUS_WEIGHT_NONNEG]);;

let TR_MV_NORM_L1_MUL = prove
 (`!(r:A ring) v (rad:V->real) s p q.
        tr_mv_polynomial_ring_seminorm r v /\ (!i. &0 <= rad i) /\
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> tr_mv_polynomial_l1 r v rad (poly_mul r p q) <=
            tr_mv_polynomial_l1 r v rad p * tr_mv_polynomial_l1 r v rad q`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_CARRIER_POLY_RING; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> &0 <= v x` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG]; ALL_TAC] THEN
  MP_TAC(ASSUME `tr_mv_polynomial_ring_seminorm (r:A ring) (v:A->real)`) THEN
  REWRITE_TAC[tr_mv_polynomial_ring_seminorm] THEN STRIP_TAC THEN
  ABBREV_TAC `sp = {m | ~((p:(V->num)->A) m = ring_0 r)}` THEN
  ABBREV_TAC `sq = {m | ~((q:(V->num)->A) m = ring_0 r)}` THEN
  ABBREV_TAC `pp = {(i,j) | (i:V->num) IN sp /\ (j:V->num) IN sq}` THEN
  SUBGOAL_THEN `FINITE(pp:((V->num)#(V->num))->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. poly_mul r p q (d:V->num) =
        ring_sum r {x | x IN pp /\ monomial_mul (FST x) (SND x) = d}
          (\x. ring_mul r ((p:(V->num)->A) (FST x)) ((q:(V->num)->A) (SND x)))`
  (LABEL_TAC "coef") THENL
   [X_GEN_TAC `d:V->num` THEN REWRITE_TAC[poly_mul; LAMBDA_PAIR] THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN
    EXPAND_TAC "pp" THEN MAP_EVERY EXPAND_TAC ["sp"; "sq"] THEN
    ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. (v:A->real)(poly_mul r p q (d:V->num)) <=
        sum {x | x IN pp /\ monomial_mul (FST x) (SND x) = d}
            (\x. v((p:(V->num)->A) (FST x)) * v((q:(V->num)->A) (SND x)))`
  (LABEL_TAC "bound") THENL
   [GEN_TAC THEN USE_THEN "coef" (fun th -> REWRITE_TAC[th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_NORM_RING_SUM o lhand o snd) THEN
    ASM_SIMP_TAC[RING_MUL; FINITE_RESTRICT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_RESTRICT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. poly_mul r (p:(V->num)->A) q (d:V->num) IN ring_carrier r`
  ASSUME_TAC THENL
   [USE_THEN "coef" (fun th -> REWRITE_TAC[th; RING_SUM]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d IN IMAGE (\x. monomial_mul (FST x) (SND x)) pp)
        ==> poly_mul r (p:(V->num)->A) q (d:V->num) = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:V->num` THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
    DISCH_TAC THEN USE_THEN "coef" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `{x | x IN pp /\ monomial_mul (FST x) (SND x) = (d:V->num)} = {}`
     (fun th -> REWRITE_TAC[th; RING_SUM_CLAUSES]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "coef" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[tr_mv_polynomial_l1] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (\x. monomial_mul (FST x) (SND x)) pp)
        (\d. (v:A->real) (poly_mul r (p:(V->num)->A) q d) *
             tr_mv_polynomial_radius_weight (rad:V->real) d)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUBSET_SIMPLE; FINITE_IMAGE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (\x. monomial_mul (FST x) (SND x)) pp)
        (\d. sum {x | x IN pp /\ monomial_mul (FST x) (SND x) = d}
                 (\x. (v:A->real) ((p:(V->num)->A) (FST x)) *
                      v((q:(V->num)->A) (SND x))) *
             tr_mv_polynomial_radius_weight (rad:V->real) d)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; FINITE_IMAGE; REAL_LE_RMUL;
     TR_MV_POLYNOMIAL_RADIUS_WEIGHT_NONNEG];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  TRANS_TAC EQ_TRANS
   `sum pp (\x. ((v:A->real) ((p:(V->num)->A) (FST x)) *
                 tr_mv_polynomial_radius_weight (rad:V->real) (FST x)) *
                (v((q:(V->num)->A) (SND x)) *
                 tr_mv_polynomial_radius_weight rad (SND x)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\x. monomial_mul (FST x) (SND x):V->num`;
                   `\x. ((v:A->real) ((p:(V->num)->A) (FST x)) *
                        tr_mv_polynomial_radius_weight (rad:V->real) (FST x)) *
                       (v((q:(V->num)->A) (SND x)) *
                        tr_mv_polynomial_radius_weight rad (SND x))`;
                   `pp:((V->num)#(V->num))->bool`] SUM_IMAGE_GEN) THEN
    ASM_SMT_TAC[SUM_RMUL; SUM_EQ; TR_MV_POLYNOMIAL_RADIUS_WEIGHT_ADD; monomial];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT] THEN MATCH_MP_TAC SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM]);;

let TR_MV_POLYNOMIAL_L1 = prove
 (`!(r:A ring) v (rad:V->real) s.
        tr_mv_polynomial_ring_seminorm r v /\ (!i. &0 <= rad i)
        ==> tr_mv_polynomial_ring_seminorm (poly_ring r s) (tr_mv_polynomial_l1 r v rad)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_mv_polynomial_ring_seminorm; TR_MV_NORM_POLY_RING_OPS] THEN
  REWRITE_TAC[TR_MV_NORM_L1_0] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC TR_MV_NORM_L1_NEG;
    MATCH_MP_TAC TR_MV_NORM_L1_ADD;
    MATCH_MP_TAC TR_MV_NORM_L1_MUL] THEN
  EXISTS_TAC `s:V->bool` THEN ASM_REWRITE_TAC[]);;

let TR_MV_NORM_L1_NONNEG = prove
 (`!(r:A ring) v (rad:V->real) s p.
        tr_mv_polynomial_ring_seminorm r v /\ (!i. &0 <= rad i) /\
        p IN ring_carrier(poly_ring r s)
        ==> &0 <= tr_mv_polynomial_l1 r v rad p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_l1] THEN
  MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `d:V->num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_RADIUS_WEIGHT_NONNEG] THEN
  MATCH_MP_TAC TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_CARRIER_POLY_RING; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

let TR_MV_POLYNOMIAL_COEFF_WEIGHT_LE_L1 = prove
 (`!(r:A ring) v (rad:V->real) s p d.
        tr_mv_polynomial_ring_seminorm r v /\ (!i. &0 <= rad i) /\
        p IN ring_carrier(poly_ring r s)
        ==> v (p d) * tr_mv_polynomial_radius_weight rad d <=
            tr_mv_polynomial_l1 r v rad p`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(p:(V->num)->A) d = ring_0 r` THENL
   [ASM_SMT_TAC[tr_mv_polynomial_ring_seminorm; TR_MV_NORM_L1_NONNEG];
    ALL_TAC] THEN
  REWRITE_TAC[tr_mv_polynomial_l1] THEN
  MP_TAC(ISPECL [`\d. (v:A->real) ((p:(V->num)->A) d) *
                      tr_mv_polynomial_radius_weight rad d`;
                 `sum {d | ~((p:(V->num)->A) d = ring_0 r)}
                      (\d. (v:A->real) (p d) *
                           tr_mv_polynomial_radius_weight rad d)`;
                 `{d | ~((p:(V->num)->A) d = ring_0 r)}`] SUM_POS_BOUND) THEN
  REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[RING_CARRIER_POLY_RING; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[TR_MV_POLYNOMIAL_RADIUS_WEIGHT_NONNEG] THEN
      MATCH_MP_TAC TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RING_CARRIER_POLY_RING; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `d:V->num`) THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let TR_MV_POLYNOMIAL_COEFF_LE_L1 = prove
 (`!(r:A ring) v (s:V->bool) p d.
        tr_mv_polynomial_ring_seminorm r v /\ p IN ring_carrier(poly_ring r s)
        ==> v (p d) <= tr_mv_polynomial_l1 r v (\i. &1) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A->real`; `(\i. &1):V->real`; `s:V->bool`;
                 `p:(V->num)->A`; `d:V->num`]
    TR_MV_POLYNOMIAL_COEFF_WEIGHT_LE_L1) THEN
  ASM_REWRITE_TAC[TR_MV_POLYNOMIAL_RADIUS_WEIGHT_ONE; REAL_MUL_RID; REAL_POS]);;

let TR_MV_POLYNOMIAL_L1_MONOMIAL = prove
 (`!(r:A ring) v (rad:V->real) d a.
        v (ring_0 r) = &0 /\ FINITE(monomial_vars d)
        ==> tr_mv_polynomial_l1 r v rad (tr_mv_polynomial_monomial r d a) =
            v a * tr_mv_polynomial_radius_weight rad d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_mv_polynomial_l1; tr_mv_polynomial_monomial] THEN
  ASM_CASES_TAC `a:A = ring_0 r` THENL
   [ASM_REWRITE_TAC[COND_ID; EMPTY_GSPEC; SUM_CLAUSES; REAL_MUL_LZERO];
    SUBGOAL_THEN
     `{m | ~((if m = d then (a:A) else ring_0 r) = ring_0 r)} = {d:V->num}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[SUM_SING]]]);;

let TR_MV_POLYNOMIAL_L1_C = prove
 (`!(r:A ring) v (rad:V->real) a.
        v (ring_0 r) = &0
        ==> tr_mv_polynomial_l1 r v rad (poly_const r a:(V->num)->A) = v a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `poly_const r a:(V->num)->A =
                tr_mv_polynomial_monomial r monomial_1 a`
  SUBST1_TAC THENL
   [REWRITE_TAC[poly_const; tr_mv_polynomial_monomial]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_L1_MONOMIAL; MONOMIAL_VARS_1; FINITE_EMPTY;
               TR_MV_POLYNOMIAL_RADIUS_WEIGHT_ZERO; REAL_MUL_RID]);;

let TR_MV_POLYNOMIAL_L1_ONE = prove
 (`!(r:A ring) v (rad:V->real).
        v (ring_0 r) = &0
        ==> tr_mv_polynomial_l1 r v rad (poly_1 r:(V->num)->A) = v (ring_1 r)`,
  SIMP_TAC[poly_1; TR_MV_POLYNOMIAL_L1_C]);;

let TR_MV_POLYNOMIAL_L1_X = prove
 (`!(r:A ring) v (rad:V->real) i.
        v (ring_0 r) = &0
        ==> tr_mv_polynomial_l1 r v rad (poly_var r i) = v (ring_1 r) * rad i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `poly_var (r:A ring) (i:V) =
                tr_mv_polynomial_monomial r (monomial_var i) (ring_1 r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[poly_var; tr_mv_polynomial_monomial]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_L1_MONOMIAL; MONOMIAL_VARS_VAR; FINITE_SING] THEN
  REWRITE_TAC[monomial_var; TR_MV_POLYNOMIAL_RADIUS_WEIGHT_SINGLE; REAL_POW_1]);;

let TR_MV_NORM_POW = prove
 (`!(r:A ring) v x n.
        tr_mv_polynomial_ring_seminorm r v /\ x IN ring_carrier r /\ ~(n = 0)
        ==> v (ring_pow r x n) <= v x pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. (v:A->real) (ring_pow r x (SUC k)) <= v x pow (SUC k)`
   (fun th -> MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
              DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
              REWRITE_TAC[th]) THEN
  MP_TAC(REWRITE_RULE[tr_mv_polynomial_ring_seminorm]
   (ASSUME `tr_mv_polynomial_ring_seminorm (r:A ring) (v:A->real)`)) THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[GSYM ONE; RING_POW_1; REAL_POW_1; REAL_LE_REFL];
    ONCE_REWRITE_TAC[ring_pow] THEN ONCE_REWRITE_TAC[real_pow] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; RING_POW; REAL_LE_LMUL;
      TR_MV_POLYNOMIAL_RING_SEMINORM_NONNEG]]);;
