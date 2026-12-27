(* ========================================================================= *)
(* The height of a row; the upper bound for the height of an admissible row  *)
(* and, from the stability of the input, the lower bound (coercivity); the   *)
(* good bands, which carry a basis of admissible rows, and their frequent    *)
(* occurrence.                                                               *)
(*                                                                           *)
(*   beal_ns_row_height k x           the height of the row x                *)
(*   BEAL_NS_ROW_HEIGHT_NONNEG        it is nonnegative                      *)
(*   BEAL_NS_ADMITS_HEIGHT_ESTIMATE   bounds at flagged places combined with *)
(*                                    the other row bounds                   *)
(*   BEAL_NS_ADMITS_FLAG_SUP          the bound at a flagged place           *)
(*   BEAL_NS_ADMITS_ROW_HEIGHT_UPPER  the upper bound for the height of an   *)
(*                                    admissible row                         *)
(*   BEAL_NS_HEIGHT_CONTROLS_CROSS    the height controls local proximity to *)
(*                                    any fixed flag not on the line of the  *)
(*                                    row                                    *)
(*   BEAL_NS_ROW_HEIGHT_LOWER         stability gives coercivity of the      *)
(*                                    height                                 *)
(*   beal_ns_has_basis k s ph S d bd  a good band: there is a basis of       *)
(*                                    admissible rows                        *)
(*   BEAL_NS_HAS_BASIS_OF_NE, BEAL_NS_OVERLAP   two admissible rows of       *)
(*                                    different heights give a good band     *)
(*   BEAL_NS_HAS_BASIS_OFTEN          the good bands occur often             *)
(*   Lemmas: BEAL_NS_RLOG_SUP_LE, BEAL_NS_MEAN_SINGLE_LE, BEAL_NS_CROSS_IN,  *)
(*   BEAL_NS_LOG_ABV_LE.                                                     *)
(*                                                                           *)
(* Encoding (see Beal/beal_neutral_substitution_local_boxes.ml for the       *)
(* input, ph, S, the rows and beal_ns_admits;                                *)
(* Beal/beal_neutral_substitution_support_gauge.ml for the sup gauge).       *)
(* - The sup gauge of a row x at a place w is beal_ns_row_sup k w x (at a    *)
(*   finite place v: beal_ns_row_sup k (INR v) x); the height is the mean    *)
(*   over the places of its logarithm:                                       *)
(*     beal_ns_row_height k x =                                              *)
(*     tr_arith_gauge_mean k (\v. lib_rlog(beal_ns_row_sup k v x)),          *)
(*   for a field k of any type K. The logarithm of the sup gauge is lib_rlog *)
(*   in the definition and in the statements (lib_rlog (&0) = &0, so also at *)
(*   the zero row); the logarithm of the absolute value of a cross product   *)
(*   is log, under the hypothesis that the cross product is not zero.        *)
(* - A basis is a pair of rows of K^2 with nonzero determinant:              *)
(*   beal_ns_has_basis says that there are two admissible rows x, y with     *)
(*   FST x * SND y - SND x * FST y not zero (complex arithmetic; the entries *)
(*   lie in k by the typing inside beal_ns_admits).                          *)
(* - For every d slightly below the width w is written                       *)
(*   eventually (\d. ..) (atreal w within {d | d < w}); the offsets are      *)
(*   offset:num->real, used at i < N.                                        *)
(* - The hypothesis that the flags of s have weight 0 outside S quantifies   *)
(*   over the finite places of k.                                            *)
(* - The statements with an admissible row have the typing of the data       *)
(*   (beal_spectral_field k, beal_spectral_input k emb s, ph v in the Galois *)
(*   group at the finite places, FINITE S, S SUBSET tr_arith_fin_place k)    *)
(*   as far as the proofs use it; BEAL_NS_ADMITS_FLAG_SUP,                   *)
(*   BEAL_NS_HAS_BASIS_OF_NE and BEAL_NS_OVERLAP need the field only (and S  *)
(*   inside the places for BEAL_NS_ADMITS_FLAG_SUP).                         *)
(* Inputs: Beal/beal_neutral_substitution_local_boxes.ml (beal_ns_admits,    *)
(* beal_ns_den_rate, beal_ns_flag_total, the theorems BEAL_NS_LOCAL_... and  *)
(* BEAL_NS_FLAG_BOX_..., BEAL_NS_ADMITS_ONE; with it                         *)
(* Beal/beal_neutral_substitution_denominators.ml and                        *)
(* Beal/beal_spectral.ml), Beal/beal_neutral_substitution_support_gauge.ml   *)
(* (the facts on the sup gauge and its height).                              *)
(* The proofs use TR_ARITH_GAUGE_HAS_MEAN_LE, _HAS_MEAN_ARCH, _HAS_MEAN_ADD, *)
(* BEAL_NS_DEN_RATE_MEAN, BEAL_NS_FINITE_PART_MEAN, BEAL_NS_LOCAL_BOUND,     *)
(* BEAL_NS_FLAG_BOX_BOUND, BEAL_NS_FLAG_BOX_CROSS,                           *)
(* BEAL_SPECTRAL_INPUT_STABLE (the constant rho of                           *)
(* BEAL_NS_ROW_HEIGHT_LOWER), BEAL_NS_ADMITS_RESTRICT,                       *)
(* BEAL_NS_DEN_LOG_LIMIT. BEAL_NS_HAS_BASIS_OF_NE finds the scalar a with    *)
(* y = a x from the vanishing determinant, and BEAL_NS_HAS_BASIS_OFTEN takes *)
(* the three limits with explicit thresholds.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_local_boxes.ml";;
needs "Beal/beal_neutral_substitution_support_gauge.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The height of a row.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_ns_row_height = new_definition
 `beal_ns_row_height (k:K ring) (x:K#K) =
    tr_arith_gauge_mean k (\v. lib_rlog(beal_ns_row_sup k v x))`;;

let BEAL_NS_ROW_HEIGHT_NONNEG = prove
 (`!(k:K ring) x.
        number_field k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k
        ==> &0 <= beal_ns_row_height k x`,
  REWRITE_TAC[beal_ns_row_height; BEAL_NS_ROW_SUP_HEIGHT_NONNEG]);;

(* The logarithm of the sup norm of a nonzero row is at most c when both     *)
(* entries are at most exp c                                                 *)
let BEAL_NS_RLOG_SUP_LE = prove
 (`!(k:K ring) v x c.
        number_field k /\ v IN tr_arith_place k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
        ~(x = (ring_0 k,ring_0 k)) /\
        tr_arith_place_abv k v (FST x) <= exp c /\
        tr_arith_place_abv k v (SND x) <= exp c
        ==> lib_rlog(beal_ns_row_sup k v x) <= c`,
  ASM_SMT_TAC[BEAL_NS_ROW_SUP_POS; LIB_RLOG_POS; LOG_EXP; LOG_MONO_LE_IMP;
    BEAL_NS_ROW_SUP_LE]);;

(* Combining bounds at flagged places with the other row bounds *)
let BEAL_NS_ADMITS_HEIGHT_ESTIMATE = prove
 (`!k emb s ph S d bd x f.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!v. v IN tr_arith_fin_place k
             ==> ph v IN
                 group_carrier(galois_group (subfield_generated k {},k) I)) /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_ns_admits k s ph S d bd x /\
        (!v. v IN S ==> lib_rlog(beal_ns_row_sup k (INR v) x) <= f v)
        ==> beal_ns_row_height k x <=
            --(beal_band_hi bd) * d +
            &2 * beal_ns_den_log (beal_spectral_input_band s) bd +
            sum S (\v. tr_arith_place_weight k (INR v) * f v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_ns_admits]) THEN
  MATCH_MP_TAC(ISPEC `k:complex ring` TR_ARITH_GAUGE_HAS_MEAN_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\v. lib_rlog(beal_ns_row_sup (k:complex ring) v x)`;
    `\v. (tr_arith_gauge_arch v (--(beal_band_hi bd) * d) +
          beal_ns_den_rate k s bd v) +
         beal_ns_finite_part S (f:(complex->bool)->real) v`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_arith_gauge_has_mean; BEAL_NS_ROW_SUP_LIGHT;
                 beal_ns_row_height];
    ASM_SIMP_TAC[REAL_ADD_ASSOC; TR_ARITH_GAUGE_HAS_MEAN_ADD;
      BEAL_NS_FINITE_PART_MEAN; ETA_AX; BEAL_NS_DEN_RATE_MEAN;
      TR_ARITH_GAUGE_HAS_MEAN_ARCH];
    ALL_TAC] THEN
  REWRITE_TAC[TR_ARITH_FORALL_IN_PLACE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_arith_gauge_arch; tr_arith_place_is_inf; beal_ns_den_rate;
      beal_ns_prime_part; beal_ns_finite_part; REAL_ADD_RID;
      BEAL_NS_RLOG_SUP_LE; TR_ARITH_PLACE_INF_IN; tr_arith_place_abv;
        BEAL_SPECTRAL_FIELD_CLAUSES];
    ASM_SMT_TAC[tr_arith_gauge_arch; tr_arith_place_is_inf; beal_ns_finite_part;
      BEAL_NS_DEN_RATE_NONNEG; BEAL_NS_RLOG_SUP_LE;
      TR_ARITH_FIN_PLACE_PLACE_EQ; tr_arith_place_abv; BEAL_NS_LOCAL_BOUND;
      BEAL_SPECTRAL_FIELD_CLAUSES]]);;

let BEAL_NS_ADMITS_FLAG_SUP = prove
 (`!k s ph S d bd x v.
        beal_spectral_field k /\ S SUBSET tr_arith_fin_place k /\
        beal_ns_admits k s ph S d bd x /\ v IN S
        ==> lib_rlog(beal_ns_row_sup k (INR v) x) <=
            beal_band_lo bd *
            (beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_ns_admits]) THEN
  ASM_SMT_TAC[BEAL_NS_RLOG_SUP_LE; TR_ARITH_FIN_PLACE_PLACE_EQ;
    tr_arith_place_abv; BEAL_SPECTRAL_FIELD_CLAUSES; BEAL_NS_FLAG_BOX_BOUND;
    BEAL_NS_LOCAL_FLAG]);;

let BEAL_NS_ADMITS_ROW_HEIGHT_UPPER = prove
 (`!k emb s ph S d bd x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!v. v IN tr_arith_fin_place k
             ==> ph v IN
                 group_carrier(galois_group (subfield_generated k {},k) I)) /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_ns_admits k s ph S d bd x /\ &0 <= d /\
        beal_ns_den_log (beal_spectral_input_band s) bd <=
        beal_band_lo bd * beal_band_width (beal_spectral_input_band s)
        ==> beal_ns_row_height k x <=
            beal_band_lo bd *
            (&2 * beal_band_width (beal_spectral_input_band s) +
             beal_ns_flag_total k s S)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST
   [`\v:complex->bool.
        beal_band_lo bd *
        (beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)`,
    `f:(complex->bool)->real`] (SPEC_ALL BEAL_NS_ADMITS_HEIGHT_ESTIMATE)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_NS_ADMITS_FLAG_SUP];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  REWRITE_TAC[beal_ns_flag_total; REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN
  ASM_SMT_TAC[REAL_LE_MUL; BEAL_BAND_HI_POS; SUM_EQ]);;

(* One term of the mean of a nonnegative light function is at most the mean *)
let BEAL_NS_MEAN_SINGLE_LE = prove
 (`!(k:K ring) g v.
        number_field k /\ tr_arith_gauge_light k g /\
        (!w. w IN tr_arith_place k ==> &0 <= g w) /\
        v IN tr_arith_place k
        ==> tr_arith_place_weight k v * g v <= tr_arith_gauge_mean k g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `g:(K->real)+(K->bool)->real`;
    `(v:(K->real)+(K->bool)) INSERT
     {w | w IN tr_arith_place (k:K ring) /\ ~(g w = &0)}`]
   TR_ARITH_GAUGE_MEAN_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; IN_INSERT; IN_ELIM_THM] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`{v:(K->real)+(K->bool)}`;
    `(v:(K->real)+(K->bool)) INSERT
     {w | w IN tr_arith_place (k:K ring) /\ ~(g w = &0)}`;
    `\w. tr_arith_place_weight (k:K ring) w * g w`]
   SUM_SUBSET_SIMPLE) THEN
  ASM_SMT_TAC[SUM_SING; FINITE_INSERT; tr_arith_gauge_light; REAL_LE_MUL;
    TR_ARITH_PLACE_WEIGHT_NONNEG]);;

(* The height controls local proximity to any fixed flag not on the line of  *)
(* the row                                                                   *)
let BEAL_NS_HEIGHT_CONTROLS_CROSS = prove
 (`!k fl v.
        beal_spectral_field k /\ v IN tr_arith_fin_place k
        ==> ?C. &0 <= C /\
                !x. FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
                    ~(beal_spectral_flag_cross fl x = Cx(&0))
                    ==> lib_rlog(beal_ns_row_sup k (INR v) x) <=
                        log(tr_arith_fin_place_abv k v
                              (beal_spectral_flag_cross fl x)) +
                        (beal_ns_row_height k x + C) /
                        tr_arith_place_weight k (INR v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:complex ring`;
    `--Cx(real_of_int(SND(beal_spectral_flag_alpha fl)))`;
    `Cx(real_of_int(FST(beal_spectral_flag_alpha fl)))`]
   BEAL_NS_ROW_SUP_LOWER) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:(complex->real)+(complex->bool)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  SUBGOAL_THEN `(INR v:(complex->real)+(complex->bool)) IN tr_arith_place k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_PLACE_EQ]; ALL_TAC] THEN
  EXISTS_TAC
   `max (tr_arith_gauge_mean k E -
         tr_arith_place_weight k (INR v) *
         E (INR v:(complex->real)+(complex->bool))) (&0)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:complex#complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `--Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) * FST x +
    Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) * SND x =
    beal_spectral_flag_cross fl x`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_spectral_flag_cross] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_spectral_flag_cross fl x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = (ring_0 (k:complex ring),ring_0 k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(beal_spectral_flag_cross fl (Cx(&0),Cx(&0)) = Cx(&0))` THEN
    REWRITE_TAC[beal_spectral_flag_cross] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC
   `gg = \w. (lib_rlog(beal_ns_row_sup (k:complex ring) w x) + E w) -
             log(tr_arith_place_abv k w (beal_spectral_flag_cross fl x))` THEN
  SUBGOAL_THEN
   `tr_arith_gauge_light (k:complex ring) gg /\
    tr_arith_gauge_mean k gg =
    beal_ns_row_height k x + tr_arith_gauge_mean k E`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN
    ASM_SIMP_TAC[TR_ARITH_GAUGE_LIGHT_SUB; TR_ARITH_GAUGE_LIGHT_ADD;
                 TR_ARITH_GAUGE_MEAN_SUB; TR_ARITH_GAUGE_MEAN_ADD;
                 BEAL_NS_ROW_SUP_LIGHT; TR_ARITH_GAUGE_LIGHT_LOG;
                 TR_ARITH_GAUGE_PRODUCT_FORMULA; beal_ns_row_height;
                 REAL_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN tr_arith_place (k:complex ring) ==> &0 <= gg w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:(complex->real)+(complex->bool)` THEN DISCH_TAC THEN
    EXPAND_TAC "gg" THEN
    REMOVE_THEN "low" (MP_TAC o SPECL
     [`w:(complex->real)+(complex->bool)`; `x:complex#complex`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LIB_RLOG_POS; BEAL_NS_ROW_SUP_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `c <= e + s ==> &0 <= (s + e) - c`) THEN
    ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_MUL; REAL_EXP_POS_LT;
      LOG_EXP; ABSOLUTE_VALUE_POS_LT; TR_ARITH_PLACE_ABSOLUTE_VALUE;
        BEAL_NS_ROW_SUP_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `gg:(complex->real)+(complex->bool)->real`;
    `INR v:(complex->real)+(complex->bool)`] BEAL_NS_MEAN_SINGLE_LE) THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "gg" THEN
  REWRITE_TAC[tr_arith_place_abv] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a <= b + c <=> a - b <= c`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; TR_ARITH_PLACE_WEIGHT_POS] THEN
  REAL_ARITH_TAC);;

(* The cross product of a flag with a row of K^2 lies in K; the logarithm of *)
(* a small absolute value                                                    *)
let BEAL_NS_CROSS_IN = prove
 (`!k fl x.
        beal_spectral_field k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k
        ==> beal_spectral_flag_cross fl x IN ring_carrier k`,
  ASM_SMT_TAC[beal_spectral_flag_cross; BEAL_SPECTRAL_FIELD_CLOSED]);;

let BEAL_NS_LOG_ABV_LE = prove
 (`!k v z c.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        z IN ring_carrier k /\ ~(z = Cx(&0)) /\
        tr_arith_fin_place_abv k v z <= exp c
        ==> log(tr_arith_fin_place_abv k v z) <= c`,
  ASM_SMT_TAC[BEAL_SPECTRAL_ABV_CLAUSES; LOG_EXP; LOG_MONO_LE_IMP]);;

(* Stability gives coercivity of the height *)
let BEAL_NS_ROW_HEIGHT_LOWER = prove
 (`!k emb s ph S.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!v. v IN tr_arith_fin_place k
             ==> ph v IN
                 group_carrier(galois_group (subfield_generated k {},k) I)) /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        (!v. v IN tr_arith_fin_place k /\ ~(v IN S)
             ==> beal_spectral_flag_w (beal_spectral_input_flag s v) = &0)
        ==> ?rho. beal_band_width (beal_spectral_input_band s) < rho /\
                  ?C. !d bd x.
                         beal_ns_admits k s ph S d bd x /\ &0 <= d /\
                         beal_ns_den_log (beal_spectral_input_band s) bd <=
                         beal_band_lo bd *
                         beal_band_width (beal_spectral_input_band s)
                         ==> beal_band_lo bd *
                             (rho + d -
                              &2 * beal_band_width
                                     (beal_spectral_input_band s)) <=
                             &(CARD S) * beal_ns_row_height k x + C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SPECTRAL_INPUT_STABLE) THEN
  REWRITE_TAC[beal_spectral_stable] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rho:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "stab")) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
   (GEN `v:complex->bool` (SPECL
     [`k:complex ring`; `beal_spectral_input_flag s (v:complex->bool)`;
      `v:complex->bool`] BEAL_NS_HEIGHT_CONTROLS_CROSS))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:(complex->bool)->real` (LABEL_TAC "cc")) THEN
  EXISTS_TAC `sum S (Cf:(complex->bool)->real)` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_ns_admits]) THEN
  MP_TAC(ISPECL [`k:complex ring`; `x:complex#complex`]
    BEAL_NS_ROW_HEIGHT_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `H = beal_ns_row_height (k:complex ring) x` THEN DISCH_TAC THEN
  ABBREV_TAC `W = beal_band_width (beal_spectral_input_band s)` THEN
  ABBREV_TAC
   `sgn = \v:complex->bool.
            if beal_spectral_flag_cross (beal_spectral_input_flag s v) x =
               Cx(&0)
            then --(beal_spectral_flag_w (beal_spectral_input_flag s v)) / &2
            else beal_spectral_flag_w (beal_spectral_input_flag s v) / &2` THEN
  SUBGOAL_THEN
   `rho <= sum S (\v. tr_arith_place_weight (k:complex ring) (INR v) *
                      (sgn:(complex->bool)->real) v)`
  ASSUME_TAC THENL
   [REMOVE_THEN "stab" (MP_TAC o SPEC `x:complex#complex`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "sgn" THEN ASM_SMT_TAC[SUM_SUPERSET];
    ALL_TAC] THEN
  MP_TAC(INST
   [`\v:complex->bool.
        --(beal_band_lo bd) * (sgn:(complex->bool)->real) v +
        (H + Cf v) / tr_arith_place_weight (k:complex ring) (INR v)`,
    `f:(complex->bool)->real`] (SPEC_ALL BEAL_NS_ADMITS_HEIGHT_ESTIMATE)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!v. v IN S
        ==> v IN tr_arith_fin_place (k:complex ring) /\
            &0 < tr_arith_place_weight k (INR v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_PLACE_WEIGHT_POS; TR_ARITH_FIN_PLACE_PLACE_EQ];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:complex->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "cc" (MP_TAC o SPEC `v:complex->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `x:complex#complex`)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL BEAL_NS_ADMITS_FLAG_SUP) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`k:complex ring`; `beal_spectral_input_flag s (v:complex->bool)`;
      `bd:beal_band`; `v:complex->bool`; `x:complex#complex`]
     BEAL_NS_FLAG_BOX_CROSS) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_NS_LOCAL_FLAG];
      ALL_TAC] THEN
    EXPAND_TAC "sgn" THEN
    ABBREV_TAC `fl = beal_spectral_input_flag s (v:complex->bool)` THEN
    SUBGOAL_THEN
     `&0 <= (H + (Cf:(complex->bool)->real) v) /
            tr_arith_place_weight (k:complex ring) (INR v)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= (beal_band_hi bd - beal_band_lo bd) *
            (beal_spectral_flag_w fl / &2)`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; BEAL_SPECTRAL_FLAG_W_NONNEG; BEAL_BAND_LT];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_NS_LOG_ABV_LE; BEAL_NS_CROSS_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum S (\v. tr_arith_place_weight (k:complex ring) (INR v) *
               (--beal_band_lo bd * (sgn:(complex->bool)->real) v +
                (H + Cf v) / tr_arith_place_weight k (INR v))) =
    --beal_band_lo bd *
    sum S (\v. tr_arith_place_weight k (INR v) * sgn v) +
    &(CARD S) * H + sum S Cf`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum S (\v. --beal_band_lo bd *
                 (tr_arith_place_weight (k:complex ring) (INR v) *
                  (sgn:(complex->bool)->real) v) + (H + Cf v))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:complex->bool`) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; SUM_CONST] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_band_lo bd * rho <=
    beal_band_lo bd *
    sum S (\v. tr_arith_place_weight (k:complex ring) (INR v) *
               (sgn:(complex->bool)->real) v) /\
    beal_band_lo bd * d <= beal_band_hi bd * d`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_BAND_POS; REAL_LE_RMUL;
     BEAL_BAND_LT];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Good bands.                                                               *)
(* ------------------------------------------------------------------------- *)

(* A good band: there is a basis of admissible rows *)
let beal_ns_has_basis = new_definition
 `beal_ns_has_basis (k:complex ring) (s:beal_input)
                    (ph:(complex->bool)->complex->complex)
                    (S:(complex->bool)->bool) (d:real) (bd:beal_band) <=>
    ?x y. beal_ns_admits k s ph S d bd x /\
          beal_ns_admits k s ph S d bd y /\
          ~(FST x * SND y - SND x * FST y = Cx(&0))`;;

let BEAL_NS_HAS_BASIS_OF_NE = prove
 (`!k s ph S d bd x y.
        beal_spectral_field k /\
        beal_ns_admits k s ph S d bd x /\ beal_ns_admits k s ph S d bd y /\
        ~(beal_ns_row_height k x = beal_ns_row_height k y)
        ==> beal_ns_has_basis k s ph S d bd`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_ns_has_basis] THEN
  MAP_EVERY EXISTS_TAC [`x:complex#complex`; `y:complex#complex`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_ns_admits])) THEN
  SUBGOAL_THEN
   `?a. a IN ring_carrier k /\ ~(a = Cx(&0)) /\
        y = (a * FST(x:complex#complex),a * SND x)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `FST(x:complex#complex) = Cx(&0)` THENL
     [EXISTS_TAC `SND(y:complex#complex) / SND(x:complex#complex)`;
      EXISTS_TAC `FST(y:complex#complex) / FST(x:complex#complex)`] THEN
    ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[PAIR_EQ] THEN
    UNDISCH_TAC `~(y = Cx(&0),Cx(&0))` THEN
    UNDISCH_TAC `~(x = Cx(&0),Cx(&0))` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [GSYM PAIR] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV o LAND_CONV)
     [GSYM PAIR] THEN
    REWRITE_TAC[PAIR_EQ] THEN
    UNDISCH_TAC `FST x * SND y - SND x * FST y = Cx(&0)` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in
      c = `FST(x:complex#complex) = Cx(&0)` ||
      c = `~(FST(x:complex#complex) = Cx(&0))`)) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `y:complex#complex`)) THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[beal_ns_row_height] THEN
  MP_TAC(ISPECL [`k:complex ring`; `a:complex`; `x:complex#complex`]
    BEAL_NS_ROW_SUP_HEIGHT_SMUL) THEN
  ASM_REWRITE_TAC[]);;

let BEAL_NS_OVERLAP = prove
 (`!k s ph S d g b t x y.
        beal_spectral_field k /\ &0 <= d /\ &0 < g /\ &0 < b /\ g + g = b /\
        beal_ns_admits k s ph S d (beal_ns_log_band b t) x /\
        beal_ns_admits k s ph S d (beal_ns_log_band b (t + g)) y /\
        ~(beal_ns_row_height k x = beal_ns_row_height k y)
        ==> beal_ns_has_basis k s ph S d (beal_ns_log_band g (t + g))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_NS_HAS_BASIS_OF_NE THEN
  MAP_EVERY EXISTS_TAC [`x:complex#complex`; `y:complex#complex`] THEN
  ASM_SMT_TAC[BEAL_NS_ADMITS_RESTRICT; BEAL_BAND_LE_IFF; BEAL_NS_LOG_BAND;
    REAL_EXP_ADD; REAL_EXP_MONO_LE]);;

let BEAL_NS_HAS_BASIS_OFTEN = prove
 (`!k emb s ph S.
          beal_spectral_field k /\ beal_spectral_input k emb s /\
          (!v. v IN tr_arith_fin_place k
               ==> ph v IN
                   group_carrier(galois_group (subfield_generated k {},k) I)) /\
          FINITE S /\ S SUBSET tr_arith_fin_place k /\
          (!v. v IN tr_arith_fin_place k /\ ~(v IN S)
               ==> beal_spectral_flag_w (beal_spectral_input_flag s v) = &0)
          ==> eventually
               (\d. ?g. &0 < g /\
                        ?(N:num) (offset:num->real).
                           eventually
                            (\t. ?i. i < N /\
                                     beal_ns_has_basis k s ph S d
                                       (beal_ns_log_band g (t + offset i)))
                            at_posinfinity)
               (atreal (beal_band_width (beal_spectral_input_band s)) within
                {d | d < beal_band_width (beal_spectral_input_band s)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_ROW_HEIGHT_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `C0:real` (LABEL_TAC "low")))) THEN
  ABBREV_TAC `bi = beal_spectral_input_band s` THEN
  ABBREV_TAC `W = beal_band_width bi` THEN
  SUBGOAL_THEN `&0 < W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[BEAL_BAND_WIDTH_POS]; ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM] THEN
  EXISTS_TAC `min W (rho - W)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `d:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < d /\ &0 < rho + d - &2 * W` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_NS_ADMITS_ONE) THEN
  ASM_REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `min dd (beal_band_len bi) / &2`))) THEN
  MP_TAC(SPEC_ALL BEAL_BAND_LEN_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `b = min dd (beal_band_len bi) / &2` THEN
  SUBGOAL_THEN `&0 < b /\ b < dd /\ b < beal_band_len bi`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "b" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:real` (LABEL_TAC "had")) THEN
  SUBGOAL_THEN
   `?t2. !t. t2 <= t
             ==> beal_ns_den_log bi (beal_ns_log_band b t) <= exp t * W`
  (X_CHOOSE_THEN `t2:real` (LABEL_TAC "hden")) THENL
   [MP_TAC(SPECL [`bi:beal_band`; `b:real`]
      BEAL_NS_DEN_LOG_LIMIT) THEN
    ASM_REWRITE_TAC[REALLIM_AT_POSINFINITY; real_ge] THEN
    DISCH_THEN(MP_TAC o SPEC
     `W - (&1 / beal_band_lo bi - exp b / beal_band_hi bi)`) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[beal_band_width] THEN
      MATCH_MP_TAC(REAL_ARITH `a < b ==> &0 < (l - a) - (l - b)`) THEN
      ASM_SIMP_TAC[REAL_LT_DIV2_EQ; BEAL_BAND_HI_POS; REAL_EXP_LT_1];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t2:real` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:real` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
     `abs(q - l) < w - l ==> q < w`)) THEN
    SIMP_TAC[REAL_LT_LDIV_EQ; REAL_EXP_POS_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `g = b / &2` THEN
  SUBGOAL_THEN `&0 < g /\ g + g = b` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = rho + d - &2 * W` THEN
  ABBREV_TAC `V = &2 * W + beal_ns_flag_total k s S` THEN
  MP_TAC(SPEC `g * a:real` REAL_ARCH) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num` o
    SPEC `&(CARD(S:(complex->bool)->bool)) * V + abs C0`) THEN
  EXISTS_TAC `g:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `\i:num. &i * g + g`; `max (max t1 t2) (&0)`] THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n:num. t1 <= t + &n * g /\ t2 <= t + &n * g`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?xs:num->complex#complex.
        !n. beal_ns_admits k s ph S d (beal_ns_log_band b (t + &n * g)) (xs n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
  DISCH_THEN(LABEL_TAC "bad") THEN
  SUBGOAL_THEN
   `!n. n <= N
        ==> beal_ns_row_height k ((xs:num->complex#complex) 0) =
            beal_ns_row_height k (xs n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "bad" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_ASSOC] THEN MATCH_MP_TAC BEAL_NS_OVERLAP THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "low" (MP_TAC o SPECL
   [`d:real`; `beal_ns_log_band b (t + &N * g)`;
    `(xs:num->complex#complex) N`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_NS_LOG_BAND]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_NS_LOG_BAND] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    can (find_term (fun t -> t = `beal_ns_row_height (k:complex ring)`))
        (concl th))) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(INST
   [`beal_ns_log_band b (t + &0 * g)`,`bd:beal_band`;
    `(xs:num->complex#complex) 0`,`x:complex#complex`]
   (SPEC_ALL BEAL_NS_ADMITS_ROW_HEIGHT_UPPER)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_NS_LOG_BAND]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_NS_LOG_BAND; REAL_MUL_LZERO; REAL_EXP_ADD; REAL_EXP_0;
    REAL_MUL_RID] THEN
  ABBREV_TAC `H0 = beal_ns_row_height k ((xs:num->complex#complex) 0)` THEN
  ABBREV_TAC `CS = &(CARD(S:(complex->bool)->bool))` THEN
  ABBREV_TAC `E = exp t` THEN
  ABBREV_TAC `G = exp(&N * g)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= E /\ &N * g <= G /\ &0 <= CS` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CS * H0 <= CS * (E * V) /\
    C0 <= E * abs C0 /\
    E * (CS * V + abs C0) < E * (&N * g * a) /\
    E * (&N * g * a) <= E * (G * a)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH
       `&1 * abs c <= e * abs c ==> c <= e * abs c`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
