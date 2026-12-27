(* ========================================================================= *)
(* Support file of Beal/beal_neutral_substitution_coercive.ml: the sup gauge *)
(* on the rows of a number field and the facts on its height.                *)
(*                                                                           *)
(*   beal_ns_row_sup k v x         the sup norm of the row x at the place v  *)
(*   the height of the row x       tr_arith_gauge_mean k                     *)
(*                                   (\v. lib_rlog(beal_ns_row_sup k v x))   *)
(*       (no constant here: it is beal_ns_row_height of                      *)
(*       Beal/beal_neutral_substitution_coercive.ml)                         *)
(* Theorems:                                                                 *)
(*   BEAL_NS_ROW_SUP_LE            a bound of the two entries bounds the sup *)
(*                                 norm                                      *)
(*   BEAL_NS_ROW_SUP_POS           the sup norm of a nonzero row is positive *)
(*   BEAL_NS_ROW_SUP_LIGHT         its logarithm vanishes at almost all      *)
(*                                 places (so it has a mean, the height)     *)
(*   BEAL_NS_ROW_SUP_HEIGHT_NONNEG the height is not negative                *)
(*   BEAL_NS_ROW_SUP_HEIGHT_SMUL   the height does not change under          *)
(*                                 multiplication by a nonzero scalar        *)
(*   BEAL_NS_ROW_SUP_LOWER         a light bound of a linear form on K^2,    *)
(*                                 given by its two coefficients, by the sup *)
(*                                 norm                                      *)
(*                                                                           *)
(* Encoding (as Beal/beal_neutral_substitution_minkowski.ml).                *)
(* - k:K ring with number_field k; a place is v IN tr_arith_place k on the   *)
(*   sum type (K->real)+(K->bool) with tr_arith_place_abv k v; a row is a    *)
(*   pair x:K#K; the supremum over its two entries is max.                   *)
(* - The logarithm of the sup gauge is lib_rlog: the gauge vanishes at the   *)
(*   zero row, where lib_rlog is 0 (so the height of the zero row is 0).     *)
(* - That E vanishes at almost all places is tr_arith_gauge_light k E, and   *)
(*   its mean is tr_arith_gauge_mean k E (Tensor/tr_arith_gauge_defs.ml).    *)
(* The proofs use TR_ARITH_GAUGE_LIGHT_LOG, TR_ARITH_GAUGE_PRODUCT_FORMULA,  *)
(* TR_ARITH_GAUGE_MEAN_MONO, _MEAN_ADD (Tensor/tr_arith_gauge_basic.ml),     *)
(* TR_ARITH_PLACE_ABSOLUTE_VALUE, TR_ARITH_PLACE_IS_NONARCHIMEDEAN           *)
(* (Tensor/tr_arith_place_defs.ml).                                          *)
(* Lemmas: BEAL_NS_ROW_SUP_ABV (the laws of the absolute value of a place in *)
(* one statement), BEAL_NS_ROW_SUP_RLOG_01.                                  *)
(* The linear form of BEAL_NS_ROW_SUP_LOWER is bounded with                  *)
(* E v = log(1 + |c1|_v + |c2|_v) at the infinite places and                 *)
(* E v = log(max 1 (max |c1|_v |c2|_v)) at the finite ones.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Tensor/tr_arith_gauge_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The sup norm of a row at a place *)
let beal_ns_row_sup = new_definition
 `beal_ns_row_sup (k:K ring) (v:(K->real)+(K->bool)) (x:K#K) =
    max (tr_arith_place_abv k v (FST x)) (tr_arith_place_abv k v (SND x))`;;

let BEAL_NS_ROW_SUP_LE = prove
 (`!(k:K ring) v x c.
        tr_arith_place_abv k v (FST x) <= c /\
        tr_arith_place_abv k v (SND x) <= c
        ==> beal_ns_row_sup k v x <= c`,
  REWRITE_TAC[beal_ns_row_sup] THEN REAL_ARITH_TAC);;

(* The laws of the absolute value of a place, in one statement *)
let BEAL_NS_ROW_SUP_ABV = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_place k
        ==> tr_arith_place_abv k v (ring_0 k) = &0 /\
            (!x. x IN ring_carrier k ==> &0 <= tr_arith_place_abv k v x) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> &0 < tr_arith_place_abv k v x) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_place_abv k v (ring_mul k x y) =
                       tr_arith_place_abv k v x * tr_arith_place_abv k v y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_place_abv k v (ring_add k x y) <=
                       tr_arith_place_abv k v x + tr_arith_place_abv k v y) /\
            (~tr_arith_place_is_inf v
             ==> !x y. x IN ring_carrier k /\ y IN ring_carrier k
                       ==> tr_arith_place_abv k v (ring_add k x y) <=
                           max (tr_arith_place_abv k v x)
                               (tr_arith_place_abv k v y))`,
  ASM_SMT_TAC[TR_ARITH_PLACE_ABSOLUTE_VALUE; ABSOLUTE_VALUE_0;
    ABSOLUTE_VALUE_POS_LT; ABSOLUTE_VALUE_MUL;
    ABSOLUTE_VALUE_TRIANGLE; TR_ARITH_PLACE_IS_NONARCHIMEDEAN;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE]);;

(* A real lemma *)
let BEAL_NS_ROW_SUP_RLOG_01 = prove
 (`!a b. (a = &0 \/ a = &1) /\ (b = &0 \/ b = &1) ==> lib_rlog(max a b) = &0`,
  ASM_SMT_TAC[LIB_RLOG_0; LIB_RLOG_1]);;

(* The sup norm of a nonzero row is positive at every place *)
let BEAL_NS_ROW_SUP_POS = prove
 (`!(k:K ring) v x.
        number_field k /\ v IN tr_arith_place k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
        ~(x = (ring_0 k,ring_0 k))
        ==> &0 < beal_ns_row_sup k v x`,
  ASM_SMT_TAC[beal_ns_row_sup;
    TR_ARITH_PLACE_ABSOLUTE_VALUE; absolute_value]);;

(* The logarithm of the sup norm of a row vanishes at almost all places (so  *)
(* it has a mean, the height)                                                *)
let BEAL_NS_ROW_SUP_LIGHT = prove
 (`!(k:K ring) x.
        number_field k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k
        ==> tr_arith_gauge_light k (\v. lib_rlog(beal_ns_row_sup k v x))`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_ns_row_sup; tr_arith_gauge_light] THEN
  MAP_EVERY X_GEN_TAC [`k:K ring`; `a:K`; `b:K`] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[FINITE_UNION; FINITE_EMPTY;
    TR_ARITH_PLACE_EVENTUALLY_ONE; TR_ARITH_PLACE_ABSOLUTE_VALUE;
    absolute_value; BEAL_NS_ROW_SUP_RLOG_01]);;

let BEAL_NS_ROW_SUP_HEIGHT_NONNEG = prove
 (`!(k:K ring) x.
        number_field k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k
        ==> &0 <= tr_arith_gauge_mean k
                    (\v. lib_rlog(beal_ns_row_sup k v x))`,
  ASM_SMT_TAC[tr_arith_gauge_mean; SUM_POS_LE; LIB_RLOG_0;
    TR_ARITH_GAUGE_MEAN_MONO; TR_ARITH_GAUGE_PRODUCT_FORMULA;
    TR_ARITH_GAUGE_LIGHT_LOG; BEAL_NS_ROW_SUP_LIGHT; BEAL_NS_ROW_SUP_ABV;
    LIB_RLOG_POS; LOG_MONO_LE_IMP; beal_ns_row_sup]);;

(* The height of a row does not change under multiplication by a nonzero     *)
(* scalar (product formula)                                                  *)
let BEAL_NS_ROW_SUP_HEIGHT_SMUL = prove
 (`!(k:K ring) a x.
        number_field k /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k
        ==> tr_arith_gauge_mean k
              (\v. lib_rlog(beal_ns_row_sup k v
                              (ring_mul k a (FST x),ring_mul k a (SND x)))) =
            tr_arith_gauge_mean k (\v. lib_rlog(beal_ns_row_sup k v x))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:K ring`; `c:K`; `a:K`; `b:K`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `a:K = ring_0 k /\ b:K = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `tr_arith_gauge_mean (k:K ring)
     (\v. log(tr_arith_place_abv k v c) +
          lib_rlog(beal_ns_row_sup k v (a,b)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_arith_gauge_mean] THEN MATCH_MP_TAC SUM_EQ THEN
    ASM_SMT_TAC[BEAL_NS_ROW_SUP_ABV;
      beal_ns_row_sup; REAL_MAX_LMUL_POS; LIB_RLOG_POS; REAL_LT_MUL; LOG_MUL];
    ASM_SIMP_TAC[TR_ARITH_GAUGE_MEAN_ADD; TR_ARITH_GAUGE_LIGHT_LOG;
                 BEAL_NS_ROW_SUP_LIGHT; TR_ARITH_GAUGE_PRODUCT_FORMULA;
                 REAL_ADD_LID]]);;

(* For the linear form f x = c1 * x 0 + c2 * x 1 on K^2: a light bound of    *)
(* the form by the sup norm                                                  *)
let BEAL_NS_ROW_SUP_LOWER = prove
 (`!(k:K ring) c1 c2.
        number_field k /\ c1 IN ring_carrier k /\ c2 IN ring_carrier k
        ==> ?E. tr_arith_gauge_light k E /\
                !v x. v IN tr_arith_place k /\
                      FST x IN ring_carrier k /\ SND x IN ring_carrier k
                      ==> tr_arith_place_abv k v
                            (ring_add k (ring_mul k c1 (FST x))
                                        (ring_mul k c2 (SND x))) <=
                          exp(E v) * beal_ns_row_sup k v x`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\v:(K->real)+(K->bool).
      if tr_arith_place_is_inf v
      then log(&1 + tr_arith_place_abv (k:K ring) v c1 +
               tr_arith_place_abv k v c2)
      else log(max (&1) (max (tr_arith_place_abv k v c1)
                             (tr_arith_place_abv k v c2)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_arith_gauge_light] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{v | v IN tr_arith_place (k:K ring) /\ tr_arith_place_is_inf v} UNION
      {v | v IN tr_arith_place (k:K ring) /\
           ~(tr_arith_place_abv k v c1 <= &1)} UNION
      {v | v IN tr_arith_place (k:K ring) /\
           ~(tr_arith_place_abv k v c2 <= &1)}` THEN
    ASM_SMT_TAC[FINITE_UNION; TR_ARITH_PLACE_FINITE_IS_INF;
      TR_ARITH_PLACE_EVENTUALLY_LE_ONE; LOG_1];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; beal_ns_row_sup] THEN
  MAP_EVERY X_GEN_TAC [`v:(K->real)+(K->bool)`; `a:K`; `b:K`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_ROW_SUP_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `ca = tr_arith_place_abv (k:K ring) v c1` THEN
  ABBREV_TAC `cb = tr_arith_place_abv (k:K ring) v c2` THEN
  ABBREV_TAC `aa = tr_arith_place_abv (k:K ring) v a` THEN
  ABBREV_TAC `bb = tr_arith_place_abv (k:K ring) v b` THEN
  SUBGOAL_THEN `&0 <= ca /\ &0 <= cb /\ &0 <= aa /\ &0 <= bb`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ca * aa <= ca * max aa bb /\ cb * bb <= cb * max aa bb`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[EXP_LOG; RING_MUL];
    SUBGOAL_THEN `exp(log(max (&1) (max ca cb))) = max (&1) (max ca cb)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EXP_LOG THEN REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_mul k c1 a:K`; `ring_mul k c2 b:K`]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ca * max aa bb <= max (&1) (max ca cb) * max aa bb /\
      cb * max aa bb <= max (&1) (max ca cb) * max aa bb`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

type_invention_error := false;;
