(* ========================================================================= *)
(* A small calculus for bookkeeping sums over the finite places of a number  *)
(* field, weighted by the local degrees, and the product formula in this     *)
(* notation.                                                                 *)
(*                                                                           *)
(*   beal_weighted_wsum k f            the weighted sum of f over the finite *)
(*                                      places                               *)
(*   beal_weighted_total k f a         f has finite support and its weighted *)
(*                                      sum is a                             *)
(*                                                                           *)
(* Encoding (Tensor/tr_arith_place_defs.ml,                                  *)
(* Tensor/tr_arith_place_product.ml).                                        *)
(* - The number field is k:K ring with number_field k. The finite places are *)
(*   the set tr_arith_fin_place k of the nonzero prime ideals v:K->bool of   *)
(*   the integers; a function on them is f:(K->bool)->real, of which only    *)
(*   the values on tr_arith_fin_place k matter (every hypothesis and every   *)
(*   definition looks at these only). The weight of v is                     *)
(*   tr_arith_place_weight k (INR v) (a place is an element of the sum type, *)
(*   INR the finite ones); its absolute value is tr_arith_fin_place_abv k v; *)
(*   its residue characteristic is tr_arith_fin_place_res_prime k v : num.   *)
(* - The sum over the finite places is sum (tr_arith_fin_place k): it is 0   *)
(*   when the support is infinite.                                           *)
(* - That f has finite support is                                            *)
(*     FINITE {v | v IN tr_arith_fin_place k /\ ~(f v = &0)},                *)
(*   and that f v = 0 for all but finitely many v is the same formula (as    *)
(*   TR_ARITH_PLACE_EVENTUALLY_ONE in Tensor/tr_arith_place_value.ml).       *)
(* - beal_weighted_total is a conjunction, with the two conjuncts as         *)
(*   BEAL_WEIGHTED_TOTAL_FINITE and _EQ.                                     *)
(* - A function on the primes is f:num->real (values at the primes), and the *)
(*   sum over the primes is sum {p | prime p}.                               *)
(* - The logarithm is lib_rlog (Tensor/lib_real_log.ml: log(abs x), 0 at 0), *)
(*   so that BEAL_WEIGHTED_TOTAL_LOG holds at x = 0 (both sides are 0        *)
(*   there); for x nonzero the arguments are positive and lib_rlog is log.   *)
(* - The mean over the complex embeddings is the sum over                    *)
(*   complex_embeddings k divided by its cardinality (which is [k:Q],        *)
(*   COMPLEX_EMBEDDINGS_HAS_SIZE).                                           *)
(* - The limit in BEAL_WEIGHTED_TENDSTO_WSUM is along a net l:(I)net.        *)
(* - The calculus of beal_weighted_total (all statements but those on the    *)
(*   primes and on the product formula) is proved without number_field k: it *)
(*   holds for every ring k (the weights are quotients of natural numbers,   *)
(*   hence nonnegative). BEAL_WEIGHTED_TOTAL_RES_PRIME,                      *)
(*   BEAL_WEIGHTED_TOTAL_LOG and their two lemmas have the hypothesis.       *)
(* Inputs: Tensor/tr_arith_place_defs.ml, Tensor/tr_arith_place_value.ml,    *)
(* Tensor/tr_arith_place_product.ml (through Beal/beal_prelude.ml):          *)
(* TR_ARITH_PLACE_SUM_WEIGHT_BASE (the weights above a prime add to 1) and   *)
(* TR_ARITH_FIN_PLACE_FINITE_RES_PRIME for BEAL_WEIGHTED_TOTAL_RES_PRIME;    *)
(* TR_ARITH_PLACE_PRODUCT_FORMULA, TR_ARITH_PLACE_FINSUM_SPLIT,              *)
(* TR_ARITH_FIN_PLACE_EVENTUALLY_ONE and INFINITE_PLACES_SUM                 *)
(* (ANT/infinite_places.ml) for BEAL_WEIGHTED_TOTAL_LOG (the case x = 0      *)
(* separately: TR_ARITH_FIN_PLACE_ABV_0).                                    *)
(* Proofs.                                                                   *)
(* - BEAL_WEIGHTED_TOTAL_RES_PRIME: the weights of the finite places over a  *)
(*   prime add to 1 (BEAL_WEIGHTED_LEMMA_P_PLACE_WEIGHT, from                *)
(*   TR_ARITH_PLACE_SUM_WEIGHT_BASE and TR_ARITH_PLACE_FINSUM_SPLIT); the    *)
(*   finite places are grouped by their residue characteristic with          *)
(*   SUM_GROUP.                                                              *)
(* - BEAL_WEIGHTED_TOTAL_LOG: the product formula                            *)
(*   TR_ARITH_PLACE_PRODUCT_FORMULA split into the infinite and the finite   *)
(*   places; the infinite part is the mean over the embeddings               *)
(*   (BEAL_WEIGHTED_LEMMA_EXPECT_INFINITE, from INFINITE_PLACES_SUM). The    *)
(*   case x = 0 is separate (lib_rlog is 0 there on both sides), for x       *)
(*   nonzero lib_rlog is log.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The weighted sum and its totals.                                          *)
(* ------------------------------------------------------------------------- *)

(* The weighted sum over the finite places *)
let beal_weighted_wsum = new_definition
 `beal_weighted_wsum (k:K ring) (f:(K->bool)->real) =
    sum (tr_arith_fin_place k) (\v. tr_arith_place_weight k (INR v) * f v)`;;

(* f has finite support and its weighted sum is a *)
let beal_weighted_total = new_definition
 `beal_weighted_total (k:K ring) (f:(K->bool)->real) (a:real) <=>
    FINITE {v | v IN tr_arith_fin_place k /\ ~(f v = &0)} /\
    beal_weighted_wsum k f = a`;;

let BEAL_WEIGHTED_TOTAL_FINITE = prove
 (`!(k:K ring) f a.
        beal_weighted_total k f a
        ==> FINITE {v | v IN tr_arith_fin_place k /\ ~(f v = &0)}`,
  SIMP_TAC[beal_weighted_total]);;

let BEAL_WEIGHTED_TOTAL_EQ = prove
 (`!(k:K ring) f a.
        beal_weighted_total k f a ==> beal_weighted_wsum k f = a`,
  SIMP_TAC[beal_weighted_total]);;

let BEAL_WEIGHTED_TOTAL_WSUM = prove
 (`!(k:K ring) f.
        FINITE {v | v IN tr_arith_fin_place k /\ ~(f v = &0)}
        ==> beal_weighted_total k f (beal_weighted_wsum k f)`,
  SIMP_TAC[beal_weighted_total]);;

let BEAL_WEIGHTED_TOTAL_ZERO = prove
 (`!k:K ring. beal_weighted_total k (\v. &0) (&0)`,
  REWRITE_TAC[beal_weighted_total; beal_weighted_wsum; REAL_MUL_RZERO;
              SUM_0; EMPTY_GSPEC; FINITE_EMPTY]);;

let BEAL_WEIGHTED_TOTAL_FINITE_P = prove
 (`!(k:K ring) f a.
        beal_weighted_total k f a
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        ~(tr_arith_place_weight k (INR v) * f v = &0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_weighted_total] THEN
  ASM_SMT_TAC[FINITE_SUBSET]);;

let BEAL_WEIGHTED_TOTAL_CONGR = prove
 (`!(k:K ring) f g a.
        beal_weighted_total k f a /\
        (!v. v IN tr_arith_fin_place k ==> f v = g v)
        ==> beal_weighted_total k g a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_weighted_total; beal_weighted_wsum] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{v | v IN tr_arith_fin_place (k:K ring) /\ ~(g v = &0)} =
    {v | v IN tr_arith_fin_place k /\ ~(f v = &0)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[SUM_EQ]);;

let BEAL_WEIGHTED_TOTAL_LE = prove
 (`!(k:K ring) f g a b.
        beal_weighted_total k f a /\ beal_weighted_total k g b /\
        (!v. v IN tr_arith_fin_place k ==> f v <= g v)
        ==> a <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_weighted_total; beal_weighted_wsum] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `?u. FINITE(u:(K->bool)->bool) /\ u SUBSET tr_arith_fin_place (k:K ring) /\
        (!v. v IN tr_arith_fin_place k /\ ~(v IN u)
             ==> f v = &0 /\ g v = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\v. tr_arith_place_weight (k:K ring) (INR v) * f v`;
                 `u:(K->bool)->bool`; `tr_arith_fin_place (k:K ring)`]
    SUM_SUPERSET) THEN
  MP_TAC(ISPECL [`\v. tr_arith_place_weight (k:K ring) (INR v) * g v`;
                 `u:(K->bool)->bool`; `tr_arith_fin_place (k:K ring)`]
    SUM_SUPERSET) THEN
  ASM_SMT_TAC[SUM_LE; REAL_LE_LMUL; tr_arith_place_weight;
    REAL_LE_DIV]);;

let BEAL_WEIGHTED_TOTAL_ADD = prove
 (`!(k:K ring) f g a b.
        beal_weighted_total k f a /\ beal_weighted_total k g b
        ==> beal_weighted_total k (\v. f v + g v) (a + b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WEIGHTED_TOTAL_FINITE_P) THEN
  MP_TAC(ISPECL [`k:K ring`; `g:(K->bool)->real`; `b:real`]
    BEAL_WEIGHTED_TOTAL_FINITE_P) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_weighted_total; beal_weighted_wsum]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[beal_weighted_total; beal_weighted_wsum] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{v | v IN tr_arith_fin_place (k:K ring) /\ ~(f v = &0)} UNION
      {v | v IN tr_arith_fin_place k /\ ~(g v = &0)}` THEN
    ASM_SMT_TAC[FINITE_UNION];
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD_GEN]]);;

let BEAL_WEIGHTED_TOTAL_MUL = prove
 (`!(k:K ring) f a c.
        beal_weighted_total k f a
        ==> beal_weighted_total k (\v. c * f v) (c * a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_weighted_total; beal_weighted_wsum] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ASM_SMT_TAC[SUM_LMUL; SUM_EQ]]);;

let BEAL_WEIGHTED_TOTAL_NEG = prove
 (`!(k:K ring) f a.
        beal_weighted_total k f a
        ==> beal_weighted_total k (\v. --(f v)) (--a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `f:(K->bool)->real`; `a:real`; `-- &1`]
    BEAL_WEIGHTED_TOTAL_MUL) THEN
  ASM_REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_LID]);;

let BEAL_WEIGHTED_TOTAL_SUB = prove
 (`!(k:K ring) f g a b.
        beal_weighted_total k f a /\ beal_weighted_total k g b
        ==> beal_weighted_total k (\v. f v - g v) (a - b)`,
  ASM_SIMP_TAC[BEAL_WEIGHTED_TOTAL_ADD; BEAL_WEIGHTED_TOTAL_NEG; real_sub]);;

let BEAL_WEIGHTED_TOTAL_DIV = prove
 (`!(k:K ring) f a b.
        beal_weighted_total k f a
        ==> beal_weighted_total k (\v. f v / b) (a / b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[BEAL_WEIGHTED_TOTAL_MUL]);;

let BEAL_WEIGHTED_TOTAL_SUM = prove
 (`!(k:K ring) (s:J->bool) f a.
        FINITE s /\
        (!i. i IN s ==> beal_weighted_total k (f i) (a i))
        ==> beal_weighted_total k (\v. sum s (\i. f i v)) (sum s a)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!(f:J->(K->bool)->real) a s.
        FINITE s
        ==> (!i. i IN s ==> beal_weighted_total (k:K ring) (f i) (a i))
            ==> beal_weighted_total k (\v. sum s (\i. f i v)) (sum s a)`
   (fun th -> MESON_TAC[th]) THEN
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[SUM_CLAUSES; BEAL_WEIGHTED_TOTAL_ZERO] THEN
  MAP_EVERY X_GEN_TAC [`j:J`; `s:J->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_WEIGHTED_TOTAL_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the primes and the product formula.                             *)
(* ------------------------------------------------------------------------- *)

(* The weights of the finite places over a prime add to 1 (the finite part   *)
(* of TR_ARITH_PLACE_SUM_WEIGHT_BASE, with TR_ARITH_PLACE_FINSUM_SPLIT).     *)
let BEAL_WEIGHTED_LEMMA_P_PLACE_WEIGHT = prove
 (`!(k:K ring) (p:num).
        number_field k /\ prime p
        ==> sum (tr_arith_p_place k p)
                (\v. tr_arith_place_weight k (INR v)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `SOME (p:num)`]
    TR_ARITH_PLACE_SUM_WEIGHT_BASE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `\v:(K->real)+(K->bool).
        if tr_arith_place_base (k:K ring) v = SOME (p:num)
        then tr_arith_place_weight k v else &0`]
    TR_ARITH_PLACE_FINSUM_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_FINITE_BASE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_ARITH_PLACE_BASE_INF; TR_ARITH_PLACE_BASE_FIN;
    distinctness "option"; injectivity "option"; SUM_0; REAL_ADD_LID;
    tr_arith_p_place; SUM_RESTRICT_SET]);;

(* The total of a function of the residue characteristic *)
let BEAL_WEIGHTED_TOTAL_RES_PRIME = prove
 (`!(k:K ring) (f:num->real).
        number_field k /\ FINITE {p | prime p /\ ~(f p = &0)}
        ==> beal_weighted_total k
              (\v. f (tr_arith_fin_place_res_prime k v))
              (sum {p | prime p} f)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {p:num | prime p /\ ~((f:num->real) p = &0)}` THEN
  ABBREV_TAC
   `u = {v | v IN tr_arith_fin_place (k:K ring) /\
             tr_arith_fin_place_res_prime k v IN (s:num->bool)}` THEN
  SUBGOAL_THEN `FINITE (u:(K->bool)->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `u = UNIONS (IMAGE (\p:num. tr_arith_p_place (k:K ring) p) s)`
    SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN
      REWRITE_TAC[UNIONS_IMAGE; tr_arith_p_place; EXTENSION; IN_ELIM_THM] THEN
      MESON_TAC[];
      ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
        TR_ARITH_FIN_PLACE_FINITE_RES_PRIME]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_weighted_total; beal_weighted_wsum] THEN
  SUBGOAL_THEN
   `{v | v IN tr_arith_fin_place (k:K ring) /\
         ~((f:num->real) (tr_arith_fin_place_res_prime k v) = &0)} = u`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "s"] THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ASM_REWRITE_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `sum (u:(K->bool)->bool)
        (\v. tr_arith_place_weight (k:K ring) (INR v) *
             (f:num->real) (tr_arith_fin_place_res_prime k v))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUPERSET THEN
    MAP_EVERY EXPAND_TAC ["u"; "s"] THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring)`;
    `\v. tr_arith_place_weight (k:K ring) (INR v) *
         (f:num->real) (tr_arith_fin_place_res_prime k v)`;
    `u:(K->bool)->bool`; `s:num->bool`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "u" THEN
    SIMP_TAC[IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS `sum (s:num->bool) (f:num->real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{v | v IN u /\ tr_arith_fin_place_res_prime (k:K ring) v = p} =
      tr_arith_p_place k p`
    SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN
      REWRITE_TAC[tr_arith_p_place; EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum (tr_arith_p_place (k:K ring) p)
          (\v. tr_arith_place_weight k (INR v) * (f:num->real) p)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[tr_arith_p_place; IN_ELIM_THM];
      REWRITE_TAC[SUM_RMUL] THEN
      SUBGOAL_THEN `prime (p:num)` ASSUME_TAC THENL
       [UNDISCH_TAC `(p:num) IN s` THEN EXPAND_TAC "s" THEN
        SIMP_TAC[IN_ELIM_THM];
        ASM_SIMP_TAC[BEAL_WEIGHTED_LEMMA_P_PLACE_WEIGHT; REAL_MUL_LID]]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* The mean over the complex embeddings as the weighted sum over the         *)
(* infinite places (used in BEAL_WEIGHTED_TOTAL_LOG; the same statement as   *)
(* BEAL_GAUSS_EXPECT_INFINITE of Beal/beal_gauss_descent.ml).                *)
let BEAL_WEIGHTED_LEMMA_EXPECT_INFINITE = prove
 (`!(k:K ring) (f:(K->real)->real).
        number_field k
        ==> sum (complex_embeddings k) (\sg. f (\x. norm (sg x))) /
            &(CARD (complex_embeddings k)) =
            sum (infinite_places k)
                (\w. tr_arith_place_weight k (INL w) * f w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `f:(K->real)->real`] INFINITE_PLACES_SUM) THEN
  ASM_SMT_TAC[tr_arith_place_weight; TR_ARITH_PLACE_DEG_INF; real_div; SUM_RMUL;
    SUM_EQ]);;

(* The product formula in terms of finite places and complex embeddings *)
let BEAL_WEIGHTED_TOTAL_LOG = prove
 (`!(k:K ring) x.
        number_field k /\ x IN ring_carrier k
        ==> beal_weighted_total k
              (\v. lib_rlog (tr_arith_fin_place_abv k v x))
              (--(sum (complex_embeddings k) (\sg. lib_rlog (norm(sg x))) /
                  &(CARD(complex_embeddings k))))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:K = ring_0 k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `sum (complex_embeddings (k:K ring))
          (\sg. lib_rlog(norm(sg (ring_0 k)))) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES; COMPLEX_NORM_0;
        LIB_RLOG_0];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_WEIGHTED_TOTAL_CONGR;
      BEAL_WEIGHTED_TOTAL_ZERO; TR_ARITH_FIN_PLACE_ABV_0; LIB_RLOG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_fin_place (k:K ring)
        ==> &0 < tr_arith_fin_place_abv k v x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; TR_ARITH_FIN_PLACE_ABV];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_CONGR THEN
  EXISTS_TAC `\v:K->bool. log(tr_arith_fin_place_abv (k:K ring) v x)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[LIB_RLOG_POS]] THEN
  REWRITE_TAC[beal_weighted_total; beal_weighted_wsum] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_EVENTUALLY_ONE; LOG_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings (k:K ring)) (\sg. lib_rlog(norm(sg (x:K)))) =
    sum (complex_embeddings k) (\sg. log(norm(sg x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC LIB_RLOG_POS THEN
    REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    MP_TAC(ISPECL [`k:K ring`; `complex_ring`; `sg:K->complex`; `x:K`]
      TR_ARITH_HOM_NONZERO) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_COMPLEX_RING;
                 COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `x:K`] TR_ARITH_PLACE_PRODUCT_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `\v:(K->real)+(K->bool).
        tr_arith_place_weight (k:K ring) v *
        log(tr_arith_place_abv k v (x:K))`]
    TR_ARITH_PLACE_FINSUM_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_HAS_FINITE_SUPPORT_LOG];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_ARITH_PLACE_ABV_INF; TR_ARITH_PLACE_ABV_FIN] THEN
  MP_TAC(ISPECL [`k:K ring`; `\w:K->real. log(w (x:K))`]
    BEAL_WEIGHTED_LEMMA_EXPECT_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP
   (REAL_ARITH `(a:real) + b = &0 ==> b = --a`)));;

let BEAL_WEIGHTED_TENDSTO_WSUM = prove
 (`!(k:K ring) (l:(I)net) f g.
        (!v. v IN tr_arith_fin_place k ==> ((\i. g i v) ---> f v) l) /\
        FINITE {v | v IN tr_arith_fin_place k /\
                    ~(f v = &0 /\ !i. g i v = &0)}
        ==> ((\i. beal_weighted_wsum k (g i)) ---> beal_weighted_wsum k f) l`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `e = {v | v IN tr_arith_fin_place (k:K ring) /\
             ~((f:(K->bool)->real) v = &0 /\
               !i:I. (g:I->(K->bool)->real) i v = &0)}` THEN
  SUBGOAL_THEN
   `!h. (!v. v IN tr_arith_fin_place (k:K ring) /\ ~(v IN e) ==> h v = &0)
        ==> beal_weighted_wsum k h =
            sum e (\v. tr_arith_place_weight k (INR v) * h v)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[beal_weighted_wsum] THEN
    MATCH_MP_TAC SUM_SUPERSET THEN ASM_SIMP_TAC[REAL_MUL_RZERO] THEN
    EXPAND_TAC "e" THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v. v IN tr_arith_fin_place (k:K ring) /\ ~(v IN e)
         ==> (f:(K->bool)->real) v = &0) /\
    (!i:I v. v IN tr_arith_fin_place (k:K ring) /\ ~(v IN e)
             ==> (g:I->(K->bool)->real) i v = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC REALLIM_LMUL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(v:K->bool) IN e` THEN EXPAND_TAC "e" THEN
  SIMP_TAC[IN_ELIM_THM]);;

type_invention_error := false;;
