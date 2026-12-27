(* ========================================================================= *)
(* Elementary tools for weights and supports: linearity, bounds and finite   *)
(* boxes for the weight of a multi-index, and the rules for the support      *)
(* predicate abc_witt_on_supp under the polynomial operations.               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_weight.ml. The weights are real (as           *)
(*   everywhere in the abc proof). The lemmas assume                         *)
(*   FINITE(monomial_vars m) where the sum needs it.                         *)
(* - ABC_WITT_FINITE_WEIGHT_LE is stated for monomials supported in a        *)
(*   finite set t of variables with positive weights there.                  *)
(* - The polynomial operations are those of Library/ringtheory.ml (poly_0,   *)
(*   poly_add, poly_neg, poly_sub, poly_mul, poly_const); finite sums are    *)
(*   ring_sum (poly_ring r s) t f with FINITE t and the terms in the         *)
(*   carrier. ABC_WITT_ON_SUPP_MAP is about the composition with a ring      *)
(*   homomorphism (h o f); a monomial is tr_mv_polynomial_monomial.          *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 33 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_weight.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Weights.                                                                  *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_WEIGHT_ZERO = prove
 (`!m:V->num. abc_witt_weight (\i. &0) m = &0`,
  REWRITE_TAC[abc_witt_weight; REAL_MUL_RZERO; SUM_0]);;
let ABC_WITT_WEIGHT_ADD = prove
 (`!(w:V->real) v (m:V->num).
        FINITE(monomial_vars m)
        ==> abc_witt_weight (\i. w i + v i) m =
            abc_witt_weight w m + abc_witt_weight v m`,
  SIMP_TAC[abc_witt_weight; REAL_ADD_LDISTRIB; SUM_ADD]);;
let ABC_WITT_WEIGHT_NONNEG = prove
 (`!(w:V->real) (m:V->num).
        (!i. &0 <= w i) ==> &0 <= abc_witt_weight w m`,
  ASM_SMT_TAC[abc_witt_weight; SUM_POS_LE; REAL_LE_MUL]);;

let ABC_WITT_WEIGHT_SUPERSET = prove
 (`!(w:V->real) (m:V->num) t.
        monomial_vars m SUBSET t
        ==> abc_witt_weight w m = sum t (\i. &(m i) * w i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_weight] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
  ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM; REAL_MUL_LZERO]);;

let ABC_WITT_WEIGHT_MONOTONE = prove
 (`!(w:V->real) (m:V->num) n.
        (!i. &0 <= w i) /\ FINITE(monomial_vars n) /\ (!i. m i <= n i)
        ==> abc_witt_weight w m <= abc_witt_weight w n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `monomial_vars (m:V->num) SUBSET monomial_vars n` ASSUME_TAC THENL
   [REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `j:V` THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:V`) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_WITT_WEIGHT_SUPERSET; SUM_LE; REAL_LE_RMUL]);;
let ABC_WITT_NSMUL_LE_WEIGHT = prove
 (`!(w:V->real) (m:V->num) i.
        (!i. &0 <= w i) /\ FINITE(monomial_vars m)
        ==> &(m i) * w i <= abc_witt_weight w m`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(m:V->num) i = 0` THEN
  ASM_SIMP_TAC[REAL_MUL_LZERO; ABC_WITT_WEIGHT_NONNEG] THEN
  REWRITE_TAC[abc_witt_weight] THEN
  TRANS_TAC REAL_LE_TRANS `sum {i:V} (\i. &((m:V->num) i) * w i)` THEN
  ASM_SIMP_TAC[SUM_SING; REAL_LE_REFL; SUM_SUBSET_SIMPLE; REAL_LE_MUL; REAL_POS;
    SING_SUBSET; monomial_vars; IN_ELIM_THM]);;

let ABC_WITT_WEIGHT_SUB = prove
 (`!(w:V->real) v (m:V->num).
        FINITE(monomial_vars m)
        ==> abc_witt_weight (\i. w i - v i) m =
            abc_witt_weight w m - abc_witt_weight v m`,
  SIMP_TAC[abc_witt_weight; REAL_SUB_LDISTRIB; SUM_SUB]);;

let ABC_WITT_WEIGHT_SMUL = prove
 (`!c (w:V->real) (m:V->num).
        abc_witt_weight (\i. c * w i) m = c * abc_witt_weight w m`,
  REWRITE_TAC[abc_witt_weight; GSYM SUM_LMUL] THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;
let ABC_WITT_WEIGHT_ONE = prove
 (`!m:V->num. abc_witt_weight (\i. &1) m = &(monomial_deg m)`,
  GEN_TAC THEN REWRITE_TAC[abc_witt_weight; monomial_deg; REAL_MUL_RID] THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m:V->num))` THEN
  ASM_SIMP_TAC[REAL_OF_NUM_SUM; sum; nsum] THEN
  ONCE_REWRITE_TAC[ITERATE_EXPAND_CASES] THEN
  SUBGOAL_THEN
   `support (+) (\i. &((m:V->num) i)) (monomial_vars m) = monomial_vars m /\
    support (+) m (monomial_vars m) = monomial_vars m`
   (fun th -> ASM_REWRITE_TAC[th]) THENL
   [REWRITE_TAC[support; NEUTRAL_REAL_ADD; NEUTRAL_ADD; monomial_vars;
                IN_ELIM_THM; REAL_OF_NUM_EQ] THEN MESON_TAC[];
    REWRITE_TAC[NEUTRAL_REAL_ADD; NEUTRAL_ADD]]);;
let ABC_WITT_WEIGHT_MONOMIAL_1 = prove
 (`!w:V->real. abc_witt_weight w monomial_1 = &0`,
  REWRITE_TAC[abc_witt_weight; MONOMIAL_VARS_1; SUM_CLAUSES]);;
let ABC_WITT_WEIGHT_MONOMIAL_VAR = prove
 (`!(w:V->real) i. abc_witt_weight w (monomial_var i) = w i`,
  REWRITE_TAC[abc_witt_weight; MONOMIAL_VARS_VAR; SUM_SING; monomial_var;
    REAL_MUL_LID]);;
let ABC_WITT_WEIGHT_MONOMIAL_MUL = prove
 (`!(w:V->real) (m:V->num) n.
        FINITE(monomial_vars m) /\ FINITE(monomial_vars n)
        ==> abc_witt_weight w (monomial_mul m n) =
            abc_witt_weight w m + abc_witt_weight w n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:V->real`; `m:V->num`;
                 `monomial_vars(m:V->num) UNION monomial_vars n`]
    ABC_WITT_WEIGHT_SUPERSET) THEN
  MP_TAC(ISPECL [`w:V->real`; `n:V->num`;
                 `monomial_vars(m:V->num) UNION monomial_vars n`]
    ABC_WITT_WEIGHT_SUPERSET) THEN
  ASM_SMT_TAC[abc_witt_weight; MONOMIAL_VARS_MUL; SUM_ADD; FINITE_UNION; SUM_EQ;
    monomial_mul]);;
let ABC_WITT_FINITE_WEIGHT_LE = prove
 (`!(w:V->real) d (t:V->bool).
        FINITE t /\ (!i. i IN t ==> &0 < w i)
        ==> FINITE {m:V->num | monomial_vars m SUBSET t /\
                               abc_witt_weight w m <= d}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `sum t (\i:V. abs(d / w i))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{m:V->num | (!i. i IN t ==> m i IN {k | k <= N}) /\
                          (!i. ~(i IN t) ==> m i = 0)}` THEN
  ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `m:V->num` THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:V` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM]] THEN
  X_GEN_TAC `i:V` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\i:V. abs(d / w i))` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `abs(d / (w:V->real) i)` THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUM_SING; SUM_SUBSET_SIMPLE]] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= abs y`) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `abc_witt_weight (w:V->real) m` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(monomial_vars(m:V->num))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_weight] THEN
  ASM_CASES_TAC `(m:V->num) i = 0` THENL
   [ASM_SMT_TAC[SUM_POS_LE; REAL_LE_MUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum {i:V} (\i. &((m:V->num) i) * w i)` THEN
  CONJ_TAC THENL [REWRITE_TAC[SUM_SING; REAL_LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_REWRITE_TAC[SING_SUBSET; monomial_vars; IN_ELIM_THM; IN_DIFF] THEN
  X_GEN_TAC `j:V` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE; monomial_vars; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The projection abc_witt_keep.                                             *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_COEFF_KEEP = prove
 (`!(r:A ring) P (f:(V->num)->A) m.
        abc_witt_keep r P f m = if P m then f m else ring_0 r`,
  REWRITE_TAC[abc_witt_keep]);;
let ABC_WITT_MEM_SUPPORT_KEEP = prove
 (`!(r:A ring) P (f:(V->num)->A) m.
        ~(abc_witt_keep r P f m = ring_0 r) <=> ~(f m = ring_0 r) /\ P m`,
  ASM_SMT_TAC[abc_witt_keep]);;
let ABC_WITT_KEEP_POLYNOMIAL = prove
 (`!(r:A ring) P (f:(V->num)->A) s.
        f IN ring_carrier(poly_ring r s)
        ==> abc_witt_keep r P f IN ring_carrier(poly_ring r s)`,
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; abc_witt_keep] THEN
  REPEAT STRIP_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;
let ABC_WITT_ON_SUPP_KEEP = prove
 (`!(r:A ring) P (f:(V->num)->A).
        abc_witt_on_supp r P (abc_witt_keep r P f)`,
  REWRITE_TAC[abc_witt_on_supp; abc_witt_keep] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* abc_witt_on_supp under the operations.                                    *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_ON_SUPP_ZERO = prove
 (`!(r:A ring) (P:(V->num)->bool). abc_witt_on_supp r P (poly_0 r)`,
  REWRITE_TAC[abc_witt_on_supp; TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY]);;
let ABC_WITT_ON_SUPP_ADD = prove
 (`!(r:A ring) P (f:(V->num)->A) g.
        abc_witt_on_supp r P f /\ abc_witt_on_supp r P g
        ==> abc_witt_on_supp r P (poly_add r f g)`,
  ASM_SMT_TAC[abc_witt_on_supp; poly_add; RING_ADD_LZERO; RING_0]);;
let ABC_WITT_ON_SUPP_SUM = prove
 (`!(r:A ring) P (s:V->bool) (t:K->bool) (f:K->(V->num)->A).
        FINITE t /\
        (!i. i IN t
             ==> f i IN ring_carrier(poly_ring r s) /\
                 abc_witt_on_supp r P (f i))
        ==> abc_witt_on_supp r P (ring_sum (poly_ring r s) t f)`,
  ASM_SMT_TAC[POLY_SUM; abc_witt_on_supp; RING_SUM_EQ_0]);;
let ABC_WITT_ON_SUPP_NEG = prove
 (`!(r:A ring) P (f:(V->num)->A).
        abc_witt_on_supp r P f ==> abc_witt_on_supp r P (poly_neg r f)`,
  REWRITE_TAC[abc_witt_on_supp; poly_neg] THEN MESON_TAC[RING_NEG_0]);;
let ABC_WITT_ON_SUPP_SUB = prove
 (`!(r:A ring) P (f:(V->num)->A) g.
        abc_witt_on_supp r P f /\ abc_witt_on_supp r P g
        ==> abc_witt_on_supp r P (poly_sub r f g)`,
  ASM_SMT_TAC[abc_witt_on_supp; poly_sub; RING_SUB_RZERO; RING_0]);;

let ABC_WITT_ON_SUPP_C_MUL = prove
 (`!(r:A ring) P (f:(V->num)->A) a.
        a IN ring_carrier r /\ ring_polynomial r f /\ abc_witt_on_supp r P f
        ==> abc_witt_on_supp r P (poly_mul r (poly_const r a) f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_on_supp] THEN
  X_GEN_TAC `m:V->num` THEN
  MP_TAC(ISPECL [`r:A ring`; `(:V)`; `a:A`; `f:(V->num)->A`; `m:V->num`]
    TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_witt_on_supp]) THEN
  ASM_MESON_TAC[RING_MUL_RZERO]);;
let ABC_WITT_ON_SUPP_MAP = prove
 (`!(r:A ring) (r':B ring) P (f:(V->num)->A) h.
        ring_homomorphism(r,r') h /\ abc_witt_on_supp r P f
        ==> abc_witt_on_supp r' P (h o f)`,
  REWRITE_TAC[abc_witt_on_supp; o_THM] THEN
  MESON_TAC[RING_HOMOMORPHISM_0]);;
let ABC_WITT_ON_SUPP_KEEP_OF = prove
 (`!(r:A ring) P Q (f:(V->num)->A).
        abc_witt_on_supp r P f ==> abc_witt_on_supp r P (abc_witt_keep r Q f)`,
  REWRITE_TAC[abc_witt_on_supp; abc_witt_keep] THEN MESON_TAC[]);;
let ABC_WITT_ON_SUPP_MONOMIAL = prove
 (`!(r:A ring) P (m:V->num) a.
        P m ==> abc_witt_on_supp r P (tr_mv_polynomial_monomial r m a)`,
  REWRITE_TAC[abc_witt_on_supp; tr_mv_polynomial_monomial] THEN
  MESON_TAC[]);;
let ABC_WITT_ON_SUPP_MUL = prove
 (`!(r:A ring) P Q U (f:(V->num)->A) g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_on_supp r P f /\ abc_witt_on_supp r Q g /\
        (!m n. P m /\ Q n ==> U (monomial_mul m n))
        ==> abc_witt_on_supp r U (poly_mul r f g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_polynomial; ring_powerseries;
    abc_witt_on_supp; poly_mul] THEN STRIP_TAC THEN
  X_GEN_TAC `m:V->num` THEN
  ONCE_REWRITE_TAC[TAUT `(~p ==> q) <=> (~q ==> p)`] THEN
  DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO]);;
