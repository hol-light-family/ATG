(* ========================================================================= *)
(* Minkowski bound over a number field: a nonzero element whose absolute     *)
(* values at all places are bounded by prescribed radii, as soon as the      *)
(* mean of the log radii exceeds the field-dependent cost.                   *)
(*                                                                           *)
(* Conventions: see the headers of Tensor/tr_arith_place_defs.ml and         *)
(* Tensor/tr_arith_gauge_defs.ml.                                            *)
(*                                                                           *)
(* TR_ARITH_GAUGE_EXISTS_SMALL_SCALAR. For a light R with exp(R v) a value   *)
(* of tr_arith_place_abv k v at every finite place and                       *)
(* |log|d_k|| / [k:Q] + 1 < mean R there is a nonzero a in k with            *)
(* tr_arith_place_abv k v a <= exp(R v) at every place v. The log of the     *)
(* discriminant d_k is that of its absolute value:                           *)
(* log(abs(real_of_int(number_field_discriminant k))). The proof applies     *)
(* NUMBER_FIELD_IDEAL_MINKOWSKI of ANT/minkowski_theory.ml to a product of   *)
(* prime powers, after clearing denominators with a nonzero integral d.      *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/minkowski_theory.ml";;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
needs "Tensor/tr_arith_gauge_basic.ml";;
needs "Tensor/tr_arith_place_approx.ml";;
needs "Tensor/tr_arith_place_product.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_ARITH_GAUGE_FINRANK_POS = prove
 (`!k:A ring.
        number_field k
        ==> &0 < &(extension_degree (subfield_generated k {},k) I)`,
  SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> 1 <= n`;
           NUMBER_FIELD_DEGREE_POS]);;

let TR_ARITH_GAUGE_FINRANK_MUL_MEAN = prove
 (`!(k:A ring) R.
        number_field k /\ tr_arith_gauge_light k R
        ==> &(extension_degree (subfield_generated k {},k) I) *
            tr_arith_gauge_mean k R =
            sum (infinite_places k)
                (\w. &(tr_arith_place_deg k (INL w)) * R(INL w)) +
            sum (tr_arith_fin_place k)
                (\P. &(tr_arith_fin_place_deg k P) * R(INR P))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_gauge_mean] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `\v. tr_arith_place_weight (k:A ring) v * R v`]
    TR_ARITH_PLACE_FINSUM_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_GAUGE_LIGHT_WEIGHTED]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN
  BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_arith_place_weight; tr_arith_place_deg] THEN
  MATCH_MP_TAC(REAL_FIELD `&0 < n ==> n * (d / n * r) = d * r`) THEN
  ASM_SIMP_TAC[TR_ARITH_GAUGE_FINRANK_POS]);;

let TR_ARITH_GAUGE_EMBEDDINGS_NORM_PRODUCT = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> product (complex_embeddings k) (\g. norm(g x)) *
            product (tr_arith_fin_place k)
              (\P. tr_arith_fin_place_abv k P x pow
                   tr_arith_fin_place_deg k P) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_PLACE_FINPROD_ABV_POW_DEG) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `\v. tr_arith_place_abv (k:A ring) v x pow tr_arith_place_deg k v`]
    TR_ARITH_PLACE_FINPROD_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_EVENTUALLY_ONE; REAL_POW_ONE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[tr_arith_place_abv; tr_arith_place_deg; INFINITE_PLACES_PRODUCT]);;

let TR_ARITH_FIN_PLACE_EXISTS_STEP_EXP = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        tr_arith_fin_place_abv k P x <= &1
        ==> ?n. tr_arith_fin_place_abv k P x =
                tr_arith_fin_place_step k P zpow --(&n)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LE_STEP_ZPOW_IFF; REAL_ZPOW_0; INT_OF_NUM_OF_INT;
    TR_ARITH_FIN_PLACE_ABV_EQ_STEP]);;

let TR_ARITH_GAUGE_MINKOWSKI_REAL_LEMMA = prove
 (`!s n m a b c.
        &0 < n /\ &0 < c /\ &1 <= s /\ abs(log s) / n + &1 < m /\
        n * m = a + b
        ==> sqrt s * (inv c * exp(--b)) <= inv c * exp(a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sqrt s <= s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN
    REWRITE_TAC[REAL_POW_2] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s < exp(a + b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_LOG; REAL_EXP_MONO_LT; REAL_LT_SUB_LADD; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [REAL_MUL_SYM] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_EXP_NEG] THEN
  SUBGOAL_THEN `exp a = exp(a + b) * inv(exp b)` SUBST1_TAC THENL
   [SIMP_TAC[REAL_EXP_ADD; GSYM REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_EXP_NZ;
      REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_EXP_POS_LE]);;

let TR_ARITH_GAUGE_EXISTS_SMALL_SCALAR = prove
 (`!(k:A ring) R.
        number_field k /\ tr_arith_gauge_light k R /\
        (!v. v IN tr_arith_place k /\ ~tr_arith_place_is_inf v
             ==> ?a. a IN ring_carrier k /\ tr_arith_place_abv k v a = exp(R v)) /\
        abs(log(abs(real_of_int(number_field_discriminant k)))) /
        &(extension_degree (subfield_generated k {},k) I) + &1 <
        tr_arith_gauge_mean k R
        ==> ?a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                !v. v IN tr_arith_place k
                    ==> tr_arith_place_abv k v a <= exp(R v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `?a. !P. P IN tr_arith_fin_place k
            ==> (a:(A->bool)->A) P IN ring_carrier k /\ ~(a P = ring_0 k) /\
                tr_arith_fin_place_abv k P (a P) =
                exp((R:(A->real)+(A->bool)->real)(INR P))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_PLACE_EQ; tr_arith_place_is_inf; tr_arith_place_abv;
      TR_ARITH_FIN_PLACE_ABV_0; REAL_EXP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P | P IN tr_arith_fin_place k /\
                ~((R:(A->real)+(A->bool)->real) (INR P) = &0)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P | INR P IN {v | v IN tr_arith_place k /\
                                   ~((R:(A->real)+(A->bool)->real) v = &0)}}` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_IMAGE_INJ; tr_arith_gauge_light];
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; TR_ARITH_FIN_PLACE_PLACE_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `{P | P IN tr_arith_fin_place k /\
           ~((R:(A->real)+(A->bool)->real) (INR P) = &0)}`;
     `a:(A->bool)->A`] RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN tr_arith_fin_place k
        ==> ring_mul k d ((a:(A->bool)->A) P) IN ring_carrier k /\
            ~(ring_mul k d (a P) = ring_0 k) /\
            tr_arith_fin_place_abv k P (ring_mul k d (a P)) =
            tr_arith_fin_place_abv k P d *
            exp((R:(A->real)+(A->bool)->real)(INR P)) /\
            tr_arith_fin_place_abv k P (ring_mul k d (a P)) <= &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; FIELD_MUL_EQ_0; ABSOLUTE_VALUE_MUL; TR_ARITH_FIN_PLACE_ABV;
     REAL_EXP_0; TR_ARITH_FIN_PLACE_ABV_LE_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. !P. P IN tr_arith_fin_place k
            ==> tr_arith_fin_place_abv k P (ring_mul k d ((a:(A->bool)->A) P)) =
                tr_arith_fin_place_step k P zpow --(&(e P))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_EXISTS_STEP_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. FINITE t /\ t SUBSET tr_arith_fin_place k /\
        !P. P IN tr_arith_fin_place k /\ ~(P IN t)
            ==> (R:(A->real)+(A->bool)->real)(INR P) = &0 /\
                tr_arith_fin_place_abv k P d = &1`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `{P | P IN tr_arith_fin_place k /\
           ~((R:(A->real)+(A->bool)->real) (INR P) = &0)} UNION
      {P | P IN tr_arith_fin_place k /\ ~(tr_arith_fin_place_abv k P d = &1)}` THEN
    ASM_SMT_TAC[FINITE_UNION; TR_ARITH_FIN_PLACE_EVENTUALLY_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN (t:(A->bool)->bool)
        ==> prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
            FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            P IN tr_arith_fin_place k`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:A->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_QUOTIENT] THEN
    UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. ring_ideal (ring_of_integers (k:A ring)) j /\ ~(j = {ring_0 k}) /\
        &(ideal_norm (ring_of_integers k) j) =
        product (t:(A->bool)->bool)
          (\P. &(ideal_norm (ring_of_integers k) P) pow
                       (e:(A->bool)->num) P) /\
        !x. x IN j <=>
            x IN ring_carrier(ring_of_integers k) /\
            !P. P IN t ==> x IN ideal_pow (ring_of_integers k) P (e P)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ideal_product (ring_of_integers k) t
                  (\P. ideal_pow (ring_of_integers k) P
                       ((e:(A->bool)->num) P))` THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                   `e:(A->bool)->num`] DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
      DEDEKIND_IDEAL_NORM_PRIME_POWERS; REAL_OF_NUM_NPRODUCT; REAL_OF_NUM_POW;
      DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS_INTERS; IN_INTER; INTERS_GSPEC; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN t
        ==> &(ideal_norm (ring_of_integers k) P) pow (e:(A->bool)->num) P =
            inv(tr_arith_fin_place_abv k P d pow tr_arith_fin_place_deg k P) *
            exp(--(&(tr_arith_fin_place_deg k P) *
                   (R:(A->real)+(A->bool)->real)(INR P)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM TR_ARITH_FIN_PLACE_STEP_POW_DEG; REAL_POW_POW] THEN
    ASM_SMT_TAC[REAL_POW_POW; REAL_ZPOW_NEG;
      REAL_ZPOW_NUM; REAL_INV_MUL; REAL_POW_MUL; REAL_POW_INV;
      REAL_EXP_NEG; REAL_EXP_N];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt(abs(real_of_int(number_field_discriminant k))) *
    &(ideal_norm (ring_of_integers k) j) <=
    product (complex_embeddings k)
     (\g. norm(g d) *
          exp((R:(A->real)+(A->bool)->real)(INL(\x. norm(g x)))))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(lhs(concl th)) &&
         fst(dest_const(rator(lhs(concl th)))) = "real_of_num"
      then SUBST1_TAC th else failwith "") THEN
    ASM_SIMP_TAC[PRODUCT_MUL; PRODUCT_INV; FINITE_COMPLEX_EMBEDDINGS;
      GSYM REAL_EXP_SUM; SUM_NEG] THEN
    SUBGOAL_THEN
     `product (complex_embeddings k) (\g. norm((g:A->complex) d)) =
      inv(product t (\P. tr_arith_fin_place_abv k P d pow
                         tr_arith_fin_place_deg k P))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `d:A`]
        TR_ARITH_GAUGE_EMBEDDINGS_NORM_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `product (tr_arith_fin_place (k:A ring))
          (\P. tr_arith_fin_place_abv k P (d:A) pow tr_arith_fin_place_deg k P) =
        product t
          (\P. tr_arith_fin_place_abv k P d pow tr_arith_fin_place_deg k P)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC PRODUCT_SUPERSET THEN ASM_SIMP_TAC[REAL_POW_ONE];
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INFINITE_PLACES_SUM] THEN
    MATCH_MP_TAC TR_ARITH_GAUGE_MINKOWSKI_REAL_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`&(extension_degree (subfield_generated (k:A ring) {},k) I)`;
      `tr_arith_gauge_mean (k:A ring) R`] THEN
    ASM_SIMP_TAC[TR_ARITH_GAUGE_FINRANK_POS] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[PRODUCT_POS_LT; REAL_POW_LT; ABSOLUTE_VALUE_POS_LT;
        TR_ARITH_FIN_PLACE_ABV];
      ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO];
      MP_TAC(SPEC_ALL TR_ARITH_GAUGE_FINRANK_MUL_MEAN) THEN
      ASM_REWRITE_TAC[tr_arith_place_deg] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SUM_SUPERSET THEN
      ASM_SIMP_TAC[REAL_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `j:A->bool`;
     `\g:A->complex. norm(g d) *
        exp((R:(A->real)+(A->bool)->real)(INL(\x. norm(g x))))`]
    NUMBER_FIELD_IDEAL_MINKOWSKI) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LT; COMPLEX_NORM_NZ] THEN
      MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`; `d:A`]
        TR_ARITH_HOM_NONZERO) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      BINOP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
      ASM_CASES_TAC `(y:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM;
                                  IN_EXTENSIONAL]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_div k (x:A) d` THEN ASM_SIMP_TAC[RING_DIV] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_div; FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_abv] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g:A->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[FIELD_HOMOMORPHISM_DIV; COMPLEX_RING_DIV; COMPLEX_NORM_DIV;
      COMPLEX_NORM_NZ; TR_ARITH_HOM_NONZERO; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
      REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_arith_fin_place_abv (k:A ring) P`;
                 `x:A`; `d:A`] ABSOLUTE_VALUE_DIV) THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV; ABSOLUTE_VALUE_POS_LT; REAL_LE_LDIV_EQ;
    TR_ARITH_FIN_PLACE_MEM_POW_IFF; REAL_EXP_0; TR_ARITH_FIN_PLACE_ABV_LE_ONE]);;
