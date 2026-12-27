(* ========================================================================= *)
(* Size bounds for forms:                                                    *)
(* abc_rational_quota_prime eps Td J x <= abc_rational_pow_idx x * Td        *)
(* (ABC_RATIONAL_PROBES_QUOTA_PRIME_LE), k <= mu <= K (_K_LE_MU, _MU_LE),    *)
(* the degree budget abc_rational_form_deg_h + abc_rational_form_l <=        *)
(* (mu + 2) T of a probe block (_BUDGET), the total degree and the           *)
(* coefficient 1-norm of the products h (_DEGREE_H, _NORM_H), and the        *)
(* archimedean bound exp((w + 3)(mu + 2) T) on the entries of the integral   *)
(* probes S at a point of size at most exp w + 1 (_ABS_S_LE).                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Forms as in ABC/abc_rational_form.ml (a form is Fm with                 *)
(*   abc_rational_form vs E Fm; the entry index is l < 3; k, mu, K, h, S     *)
(*   are abc_rational_form_k, abc_rational_form_mu,                          *)
(*   abc_rational_form_big_k, abc_rational_form_h, abc_rational_form_s);     *)
(*   the norm of integer polynomials is abc_rational_probes_norm of          *)
(*   ABC/abc_rational_probes_digits.ml (hence its needs line).               *)
(* - The form and the parameter T are the variables Fm and Td (F and T are   *)
(*   HOL constants).                                                         *)
(* - ABC_RATIONAL_PROBES_ABS_S_LE: the rows r and columns c range over       *)
(*   abc_rational_form_row vs E Fm eps Td J and tr_poly_action_mon vs J,     *)
(*   the point z:V->int is bounded on vs. Its lemma                          *)
(*   ABC_RATIONAL_PROBES_NORM_TRANSLATE is internal.                         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_rational_form.ml";;
needs "ABC/abc_rational_probes_digits.ml";;
needs "Tensor/tr_shared_mv_polynomial_norm.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_PROBES_FLOOR_LE = prove
 (`!(y:real) m. abc_nat_floor y <= m <=> y < &m + &1`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a <= m <=> ~(SUC m <= a)`] THEN
  REWRITE_TAC[ABC_NAT_LE_FLOOR; NOT_SUC; GSYM REAL_OF_NUM_SUC] THEN
  REAL_ARITH_TAC);;

let ABC_RATIONAL_PROBES_QUOTA_PRIME_LE = prove
 (`!(eps:real) Td J x.
        &0 <= eps
        ==> abc_rational_quota_prime eps Td J x <=
            abc_rational_pow_idx x * Td`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_quota_prime] THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> a - c <= b:num`) THEN
  REWRITE_TAC[abc_rational_quota; ABC_RATIONAL_PROBES_FLOOR_LE; GSYM REAL_OF_NUM_MUL;
    abc_rational_pow_idx; GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> a < b + &1`) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]);;

let ABC_RATIONAL_PROBES_K_LE_MU = prove
 (`!(vs:V->bool) E Fm (eps:real) l.
        abc_rational_form vs E Fm /\ &0 <= eps /\ l < 3
        ==> &(abc_rational_form_k E Fm l) <= abc_rational_form_mu E Fm eps l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_FORM_K_LE) THEN
  MP_TAC(SPECL [`vs:V->bool`; `E:num`; `Fm:(V)abc_rational_form`; `0`]
    ABC_RATIONAL_FORM_K_LE) THEN
  ASM_REWRITE_TAC[ARITH; GSYM REAL_OF_NUM_LE; abc_rational_form_mu] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let ABC_RATIONAL_PROBES_MU_LE = prove
 (`!(vs:V->bool) E Fm (eps:real) l.
        abc_rational_form vs E Fm /\ eps <= &1 / &2 /\ l < 3
        ==> abc_rational_form_mu E Fm eps l <= &(abc_rational_form_big_k Fm)`,
  ASM_SMT_TAC[ABC_RATIONAL_FORM_K_LE; abc_rational_form_mu; REAL_LE_MUL]);;

let ABC_RATIONAL_PROBES_DEG_H_LE = prove
 (`!E (Fm:(V)abc_rational_form) (eps:real) Td J l.
        &0 <= eps
        ==> abc_rational_form_deg_h E Fm eps Td J l <=
            abc_rational_form_k E Fm l * Td`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[abc_rational_form_deg_h; abc_rational_form_k; GSYM NSUM_RMUL] THEN
  MATCH_MP_TAC NSUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[ARITH_RULE `(a * b) * c = (a * c) * b:num`] THEN
  ASM_SMT_TAC[LE_MULT2; ABC_RATIONAL_PROBES_QUOTA_PRIME_LE]);;

let ABC_RATIONAL_PROBES_BUDGET = prove
 (`!(vs:V->bool) E Fm (eps:real) Td J l.
        abc_rational_form vs E Fm /\ &0 <= eps /\ 0 < Td /\ l < 3
        ==> &(abc_rational_form_deg_h E Fm eps Td J l) +
            &(abc_rational_form_l E Fm eps Td J l) <=
            (abc_rational_form_mu E Fm eps l + &2) * &Td`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&(abc_rational_form_deg_h E Fm eps Td J l) <=
    abc_rational_form_mu E (Fm:(V)abc_rational_form) eps l * &Td`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; REAL_OF_NUM_MUL; REAL_OF_NUM_LE; ABC_RATIONAL_PROBES_DEG_H_LE;
     REAL_LE_RMUL; ABC_RATIONAL_PROBES_K_LE_MU];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_rational_form_l; ABC_NAT_CEIL_LT_ADD_ONE]);;

let ABC_RATIONAL_PROBES_DEG_PRODUCT_POW = prove
 (`!(f:K->(V->num)->int) (q:K->num) (c:K->num) s.
        FINITE s
        ==> (!i. i IN s
                 ==> f i IN ring_carrier(poly_ring integer_ring (:V)) /\
                     poly_deg integer_ring (f i) <= c i)
            ==> poly_deg integer_ring
                  (ring_product (poly_ring integer_ring (:V)) s
                     (\i. ring_pow (poly_ring integer_ring (:V)) (f i) (q i)))
                <= nsum s (\i. q i * c i)`,
  MATCH_ACCEPT_TAC ABC_RATIONAL_FORM_DEG_PRODUCT_POW);;

let ABC_RATIONAL_PROBES_NORM_ONE = prove
 (`abc_rational_probes_norm (poly_1 integer_ring:(V->num)->int) = &1`,
  ASM_SMT_TAC[abc_rational_probes_norm; TR_MV_POLYNOMIAL_L1_ONE; INTEGER_RING]);;

let ABC_RATIONAL_PROBES_NORM_MUL = prove
 (`!p q:(V->num)->int.
        p IN ring_carrier(poly_ring integer_ring (:V)) /\
        q IN ring_carrier(poly_ring integer_ring (:V))
        ==> abc_rational_probes_norm (poly_mul integer_ring p q) <=
            abc_rational_probes_norm p * abc_rational_probes_norm q`,
  ASM_SMT_TAC[tr_mv_polynomial_ring_seminorm; ABC_RATIONAL_PROBES_NORM_POLY_SEMINORM;
    POLY_RING_CLAUSES]);;

let ABC_RATIONAL_PROBES_NORM_POW_LE = prove
 (`!(p:(V->num)->int) k.
        p IN ring_carrier(poly_ring integer_ring (:V))
        ==> abc_rational_probes_norm (ring_pow (poly_ring integer_ring (:V)) p k)
            <= abc_rational_probes_norm p pow k`,
  ASM_SMT_TAC[ring_pow; real_pow; POLY_RING_CLAUSES; ABC_RATIONAL_PROBES_NORM_ONE; TR_MV_NORM_POW;
    ABC_RATIONAL_PROBES_NORM_POLY_SEMINORM]);;

let ABC_RATIONAL_PROBES_NORM_RING_MUL = prove
 (`!p q:(V->num)->int.
        p IN ring_carrier(poly_ring integer_ring (:V)) /\
        q IN ring_carrier(poly_ring integer_ring (:V))
        ==> abc_rational_probes_norm (ring_mul (poly_ring integer_ring (:V)) p q) <=
            abc_rational_probes_norm p * abc_rational_probes_norm q`,
  MP_TAC ABC_RATIONAL_PROBES_NORM_MUL THEN REWRITE_TAC[POLY_RING_CLAUSES]);;

let ABC_RATIONAL_PROBES_NORM_PRODUCT_POW = prove
 (`!(f:K->(V->num)->int) (q:K->num) (c:K->real) s.
        FINITE s
        ==> (!i. i IN s
                 ==> f i IN ring_carrier(poly_ring integer_ring (:V)) /\
                     abc_rational_probes_norm (f i) <= exp(c i))
            ==> abc_rational_probes_norm
                  (ring_product (poly_ring integer_ring (:V)) s
                     (\i. ring_pow (poly_ring integer_ring (:V)) (f i) (q i)))
                <= exp(sum s (\i. &(q i) * c i))`,
  REPLICATE_TAC 3 GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; ABC_RATIONAL_PROBES_NORM_ONE; REAL_EXP_0;
                REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `t:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring integer_ring (:V)) ((f:K->(V->num)->int) x) (q x) IN
    ring_carrier(poly_ring integer_ring (:V))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_RATIONAL_PROBES_NORM_RING_MUL o
    lhand o snd) THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN
  MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> x <= y ==> x <= z`) THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[ABC_RATIONAL_PROBES_NORM_NONNEG] THEN
  TRANS_TAC REAL_LE_TRANS
   `abc_rational_probes_norm ((f:K->(V->num)->int) x) pow q x` THEN
  ASM_SIMP_TAC[ABC_RATIONAL_PROBES_NORM_POW_LE; REAL_EXP_N] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[ABC_RATIONAL_PROBES_NORM_NONNEG]);;

let ABC_RATIONAL_PROBES_DEGREE_H = prove
 (`!(vs:V->bool) E Fm (eps:real) Td J l.
        abc_rational_form vs E Fm /\ l < 3
        ==> poly_deg integer_ring (abc_rational_form_h E Fm eps Td J l) <=
            abc_rational_form_deg_h E Fm eps Td J l`,
  REWRITE_TAC[abc_rational_form; abc_rational_form_h; abc_rational_form_deg_h] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABC_RATIONAL_PROBES_DEG_PRODUCT_POW) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_MESON_TAC[ABC_RATIONAL_PROBES_POLY_UNIV]);;

let ABC_RATIONAL_PROBES_NORM_H = prove
 (`!(vs:V->bool) E Fm (eps:real) Td J l.
        abc_rational_form vs E Fm /\ l < 3 /\
        (!x. x < E
             ==> abc_rational_probes_norm (abc_rational_form_g Fm l x) <=
                 exp(&(abc_rational_form_n Fm l x)))
        ==> abc_rational_probes_norm (abc_rational_form_h E Fm eps Td J l) <=
            exp(&(abc_rational_form_deg_h E Fm eps Td J l))`,
  REWRITE_TAC[abc_rational_form; abc_rational_form_h; abc_rational_form_deg_h] THEN
  REPEAT STRIP_TAC THEN
  SIMP_TAC[REAL_OF_NUM_SUM; FINITE_NUMSEG_LT; GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABC_RATIONAL_PROBES_NORM_PRODUCT_POW) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_POLY_UNIV]);;

let ABC_RATIONAL_PROBES_NORM_C = prove
 (`!a:int. abc_rational_probes_norm (poly_const integer_ring a:(V->num)->int) =
           abs(real_of_int a)`,
  ASM_SMT_TAC[abc_rational_probes_norm; TR_MV_POLYNOMIAL_L1_C; INTEGER_RING]);;

let ABC_RATIONAL_PROBES_NORM_EQ_SUM = prove
 (`!Q:(V->num)->int.
        abc_rational_probes_norm Q =
        sum {m | ~(Q m = &0)} (\m. abs(real_of_int(Q m)))`,
  ASM_SIMP_TAC[abc_rational_probes_norm; tr_mv_polynomial_l1; INTEGER_RING;
    TR_MV_POLYNOMIAL_RADIUS_WEIGHT_ONE; REAL_MUL_RID]);;

let ABC_RATIONAL_PROBES_NORM_RING_ADD = prove
 (`!p q:(V->num)->int.
        p IN ring_carrier(poly_ring integer_ring (:V)) /\
        q IN ring_carrier(poly_ring integer_ring (:V))
        ==> abc_rational_probes_norm (ring_add (poly_ring integer_ring (:V)) p q) <=
            abc_rational_probes_norm p + abc_rational_probes_norm q`,
  ASM_SMT_TAC[tr_mv_polynomial_ring_seminorm; ABC_RATIONAL_PROBES_NORM_POLY_SEMINORM]);;

let ABC_RATIONAL_PROBES_NORM_TRANSLATE = prove
 (`!(vs:V->bool) (Q:(V->num)->int) (z:V->int) (B:real) d.
        Q IN ring_carrier(poly_ring integer_ring vs) /\
        poly_deg integer_ring Q <= d /\ &1 <= B /\
        (!i. i IN vs ==> abs(real_of_int(z i)) + &1 <= B)
        ==> abc_rational_probes_norm
              (tr_mv_polynomial_translate integer_ring z Q) <=
            abc_rational_probes_norm Q * B pow d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {m:V->num | ~(Q m = &0)} /\
                (!m. ~((Q:(V->num)->int) m = &0)
                     ==> FINITE(monomial_vars m) /\ monomial_vars m SUBSET vs /\
                         monomial_deg m <= d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(Q:(V->num)->int) IN ring_carrier(poly_ring integer_ring vs)` THEN
      ASM_SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; INTEGER_RING];
      X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `FINITE(monomial_vars (m:V->num)) /\ monomial_vars m SUBSET vs`
      (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `(Q:(V->num)->int) IN ring_carrier(poly_ring integer_ring vs)` THEN
        REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; monomial; INTEGER_RING] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      TRANS_TAC LE_TRANS `poly_deg integer_ring (Q:(V->num)->int)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`integer_ring`; `Q:(V->num)->int`;
                     `poly_deg integer_ring (Q:(V->num)->int)`] POLY_DEG_LE_EQ) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `(Q:(V->num)->int) IN ring_carrier(poly_ring integer_ring vs)` THEN
        SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
        ASM_SIMP_TAC[LE_REFL; INTEGER_RING]]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_mv_polynomial_translate; poly_extend; INTEGER_RING] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_NORM_RING_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_PROBES_NORM_POLY_SEMINORM; RING_MUL; RING_PRODUCT;
     POLY_CONST; INTEGER_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> x <= y ==> x <= z`) THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [ABC_RATIONAL_PROBES_NORM_EQ_SUM] THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:V->num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_RATIONAL_PROBES_NORM_RING_MUL o
    lhand o snd) THEN
  REWRITE_TAC[RING_PRODUCT; POLY_CONST; INTEGER_RING; IN_UNIV] THEN
  MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> x <= y ==> x <= z`) THEN
  REWRITE_TAC[ABC_RATIONAL_PROBES_NORM_C] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  SUBGOAL_THEN `exp(log B) = B` ASSUME_TAC THENL
   [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `exp(sum (monomial_vars (m:V->num)) (\i. &(m i) * log B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABC_RATIONAL_PROBES_NORM_PRODUCT_POW) THEN
    ASM_SMT_TAC[POLY_RING_CLAUSES; RING_ADD; POLY_CONST; POLY_VAR; INTEGER_RING;
      ABC_RATIONAL_PROBES_NORM_RING_ADD; ABC_RATIONAL_PROBES_NORM_C; ABC_RATIONAL_PROBES_NORM_VAR];
    ASM_SIMP_TAC[SUM_RMUL; GSYM REAL_OF_NUM_SUM; GSYM monomial_deg;
                 REAL_EXP_N] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]]);;

let ABC_RATIONAL_PROBES_MONOMIAL_ONE = prove
 (`!(s:V->bool) d m.
        m IN tr_poly_action_mon s d
        ==> tr_mv_polynomial_monomial integer_ring m (&1) IN
              ring_carrier(poly_ring integer_ring s) /\
            poly_deg integer_ring (tr_mv_polynomial_monomial integer_ring m (&1))
            <= d /\
            abc_rational_probes_norm (tr_mv_polynomial_monomial integer_ring m (&1))
            = &1`,
  REWRITE_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; INTEGER_RING; IN_UNIV];
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN ASM_SMT_TAC[POLY_DEG_LE;
      tr_mv_polynomial_monomial];
    ASM_SMT_TAC[abc_rational_probes_norm; TR_MV_POLYNOMIAL_L1_MONOMIAL; INTEGER_RING;
      TR_MV_POLYNOMIAL_RADIUS_WEIGHT_ONE]]);;

let ABC_RATIONAL_PROBES_ABS_S_LE = prove
 (`!(vs:V->bool) E Fm (eps:real) Td J (w:real) (z:V->int) l r c.
        abc_rational_form vs E Fm /\ &0 <= eps /\ 0 < Td /\ &0 <= w /\
        (!i. i IN vs ==> abs(real_of_int(z i)) <= exp w + &1) /\ l < 3 /\
        (!x. x < E
             ==> abc_rational_probes_norm (abc_rational_form_g Fm l x) <=
                 exp(&(abc_rational_form_n Fm l x))) /\
        r IN abc_rational_form_row vs E Fm eps Td J /\
        c IN tr_poly_action_mon vs J
        ==> abs(real_of_int(abc_rational_form_s E Fm eps Td J z l r c)) <=
            exp(((w + &3) * (abc_rational_form_mu E Fm eps l + &2)) * &Td)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`vs:V->bool`; `E:num`; `Fm:(V)abc_rational_form`; `eps:real`; `Td:num`;
    `J:num`; `w:real`; `z:V->int`; `l:num`; `l':num`; `m:V->num`; `c:V->num`] THEN
  REWRITE_TAC[abc_rational_form_row; IN_ELIM_PAIR_THM; abc_rational_form_s] THEN
  STRIP_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC;
    REWRITE_TAC[int_of_num_th; REAL_ABS_NUM; REAL_EXP_POS_LE]] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_BUDGET) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_NORM_H) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_DEGREE_H) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_H_IN) THEN
  MP_TAC(ISPECL [`vs:V->bool`; `abc_rational_form_l E (Fm:(V)abc_rational_form) eps Td J l`; `m:V->num`]
         ABC_RATIONAL_PROBES_MONOMIAL_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = abc_rational_form_h E (Fm:(V)abc_rational_form) eps Td J l` THEN
  ABBREV_TAC `L = abc_rational_form_l E (Fm:(V)abc_rational_form) eps Td J l` THEN
  ABBREV_TAC `dh = abc_rational_form_deg_h E (Fm:(V)abc_rational_form) eps Td J l` THEN
  ABBREV_TAC `mu = abc_rational_form_mu E (Fm:(V)abc_rational_form) eps l` THEN
  ABBREV_TAC `X = tr_mv_polynomial_monomial integer_ring m (&1):(V->num)->int` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `poly_mul integer_ring h X IN ring_carrier(poly_ring integer_ring (vs:V->bool))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `poly_mul integer_ring h X = ring_mul (poly_ring integer_ring (vs:V->bool)) h X`
    SUBST1_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES]; MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg integer_ring (poly_mul integer_ring h X:(V->num)->int) <= dh + L`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `poly_deg integer_ring (h:(V->num)->int) +
                        poly_deg integer_ring (X:(V->num)->int)` THEN
    ASM_SIMP_TAC[LE_ADD2] THEN MATCH_MP_TAC POLY_DEG_MUL_LE THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_rational_probes_norm (poly_mul integer_ring h X:(V->num)->int) <=
                exp(&dh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_PROBES_NORM_MUL; ABC_RATIONAL_PROBES_POLY_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN vs ==> abs(real_of_int((z:V->int) i)) + &1 <= exp(w + &2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:V`) THEN
    ASM_REWRITE_TAC[REAL_EXP_ADD] THEN
    SUBGOAL_THEN `exp w * &3 <= exp w * exp(&2)` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_LE_X];
      MP_TAC(SPEC `w:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abc_rational_probes_norm (tr_mv_polynomial_translate integer_ring z
      (poly_mul integer_ring h X:(V->num)->int))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[abc_rational_probes_norm; TR_MV_POLYNOMIAL_COEFF_LE_L1;
      ABC_RATIONAL_PROBES_NORM_SEMINORM; RING_HOMOMORPHISM_IN_CARRIER;
      TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM; INTEGER_RING];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abc_rational_probes_norm (poly_mul integer_ring h X:(V->num)->int) *
    exp(w + &2) pow (dh + L)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_PROBES_NORM_TRANSLATE; REAL_EXP_LE_X];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&dh) * exp(w + &2) pow (dh + L)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE; GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `(&dh + &L) * (w + &2) <= ((mu + &2) * &Td) * (w + &2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `L:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;
