(* ========================================================================= *)
(* The balance of a protocol: the entropy of the truncated geometric         *)
(* distribution of the slots, the shifted scores as scores with a discount   *)
(* and a baseline correction beta, the dues at the finite places and at the  *)
(* embeddings (equal by the product formula), the offset, and the lemma      *)
(* BEAL_WP_MUX_PAYABLE that turns the archimedean average of the offsets     *)
(* into the fee.                                                             *)
(*                                                                           *)
(*   BEAL_WP_MUX_ENTROPY_TRUNC         the entropy of the truncated          *)
(*                                     geometric distribution                *)
(*   beal_wp_mux_beta k A N P kappa alpha sg i j                             *)
(*                                     the baseline correction               *)
(*   BEAL_WP_MUX_SHIFT                 the shifted scores                    *)
(*   beal_wp_mux_dues k D P kappa v    the dues at the finite place v        *)
(*   beal_wp_mux_dues_inf D P kappa sg the dues at the embedding sg          *)
(*   BEAL_WP_MUX_DUES_EQ               their equality                        *)
(*   beal_wp_mux_offset k A D N P kappa alpha sg                             *)
(*                                     the offset                            *)
(*   BEAL_WP_MUX_SENSOR_BALANCE, BEAL_WP_MUX_BALANCE                         *)
(*                                     the balance, for one band B and for   *)
(*                                     the protocol P                        *)
(*   BEAL_WP_MUX_PAYABLE               from the archimedean average of the   *)
(*                                     offsets to the fee                    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_window_protocol_rms.ml and                    *)
(* Beal/beal_window_protocol_fee.ml).                                        *)
(* - An embedding is sg:K->complex; a finite place v is v:K->bool in         *)
(*   tr_arith_fin_place k, its absolute value is                             *)
(*   tr_arith_fin_place_abv k v, its weight is                               *)
(*   tr_arith_place_weight k (INR v) (as in Beal/beal_weighted.ml and        *)
(*   Beal/beal_power_price_empirical.ml); a finite set of finite places is   *)
(*   a set V with FINITE V /\ V SUBSET tr_arith_fin_place k; a function on   *)
(*   the finite places is g:(K->bool)->real; the expectation over the        *)
(*   embeddings is                                                           *)
(*   sum (complex_embeddings k) f / &(CARD (complex_embeddings k)).          *)
(* - Sums over the slots are sum {j | j < N + 1}; the correction             *)
(*   beal_wp_mux_beta k A N P kappa alpha sg is of type idx->num->real, the  *)
(*   argument be of beal_wp_mux_score.                                       *)
(* - The logarithm is log where the argument is positive                     *)
(*   (beal_sens_ratio B, &1 - beal_sens_ratio B, beal_sens_prob N B j);      *)
(*   it is lib_rlog for the absolute values of the denominators in           *)
(*   beal_wp_mux_dues and beal_wp_mux_dues_inf (the terms of                 *)
(*   BEAL_WEIGHTED_TOTAL_LOG, and of beal_wp_mux_rad).                       *)
(* - BEAL_WP_MUX_SHIFT: the shift is the weight family                       *)
(*   beal_pp_shift Q kappa alpha rho : idx->idx->real; the zero families     *)
(*   are \s. &0 and \s j. &0. The statement is an EQUATION of functions,     *)
(*   for all arguments, without hypotheses: beal_wp_mux_score and            *)
(*   beal_wp_mux_radius decode the code of a term in the same way.           *)
(* - The typing hypotheses are explicit: number_field k, the validity of P   *)
(*   (beal_wp_mux k A J D N P), the finiteness of the carrier of A and of    *)
(*   D, FINITE V /\ V SUBSET tr_arith_fin_place k,                           *)
(*   ring_homomorphism (k,complex_ring) sg in BEAL_WP_MUX_BALANCE.           *)
(*   BEAL_WP_MUX_ENTROPY_TRUNC and BEAL_WP_MUX_SENSOR_BALANCE need none      *)
(*   (bands are a type).                                                     *)
(* Inputs: Beal/beal_window_protocol_fee.ml (beal_wp_mux_fee,                *)
(* beal_wp_mux_discount, beal_wp_mux_covered),                               *)
(* Beal/beal_window_protocol_rms.ml (beal_wp_mux_rad, beal_wp_mux_radius),   *)
(* Beal/beal_power_price_zoom.ml (beal_pp_rate; with                         *)
(* Beal/beal_power_price_torus.ml: beal_pp_shift), Beal/beal_weighted.ml     *)
(* (BEAL_WEIGHTED_TOTAL_LOG, _TOTAL_SUM, _TOTAL_MUL: the product formula for *)
(* BEAL_WP_MUX_DUES_EQ); Beal/beal_sensor_slots.ml (beal_sens_prob,          *)
(* BEAL_SENS_SUM_PROB, _PROB_ZERO, _PROB_SUCC).                              *)
(* Proofs. BEAL_WP_MUX_ENTROPY_TRUNC by induction on N (the step is the      *)
(* inductive hypothesis times the ratio). BEAL_WP_MUX_DUES_EQ: the product   *)
(* formula BEAL_WEIGHTED_TOTAL_LOG at each denominator, _TOTAL_NEG,          *)
(* _TOTAL_MUL, _TOTAL_SUM, _TOTAL_EQ; the places outside V contribute        *)
(* nothing (beal_wp_mux_covered, SUM_SUPERSET); SUM_SWAP.                    *)
(* BEAL_WP_MUX_PAYABLE: the mean over the embeddings of                      *)
(* BEAL_WP_MUX_BALANCE and the hypothesis give the bound with the extra      *)
(* term kappa * (sum of the weights) * exp(-2 alpha) / 2 for every alpha     *)
(* (BEAL_WP_MUX_PAYABLE_ARITH); the passage alpha -> infinity is done with   *)
(* an explicit alpha instead of a limit (BEAL_WP_MUX_PAYABLE_LIMIT: alpha    *)
(* with exp(-2 alpha) / 2 = e, and LIB_PF_LE_EPS_MUL).                       *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_protocol_fee.ml";;
needs "Beal/beal_window_protocol_rms.ml";;
needs "Beal/beal_power_price_zoom.ml";;
needs "Beal/beal_weighted.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_WP_MUX_ENTROPY_TRUNC = prove
 (`!B (N:num).
        log(&1 - beal_sens_ratio B) +
        beal_sens_ratio B * log(beal_sens_ratio B) / (&1 - beal_sens_ratio B) <=
        sum {j | j < N + 1}
            (\j. beal_sens_prob N B j * log(beal_sens_prob N B j))`,
  GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SENS_RATIO_POS) THEN
  MP_TAC(SPEC_ALL BEAL_SENS_RATIO_LT) THEN
  ABBREV_TAC `q = beal_sens_ratio B` THEN REPEAT DISCH_TAC THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `j < 1 <=> j = 0`; SING_GSPEC; SUM_SING;
      beal_sens_prob; real_pow; REAL_MUL_LID; LOG_1] THEN
    MP_TAC(SPECL [`&1 - q`; `&1`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`q:real`; `&1`] LOG_MONO_LE_IMP) THEN
    REWRITE_TAC[LOG_1] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 <= q * --(log q) / (&1 - q)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[real_div] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{j | j < SUC N + 1} = 0 INSERT IMAGE (\j. j + 1) {j | j < N + 1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT; IN_IMAGE;
    ARITH_RULE `~(0 = j + 1)`; SUM_IMAGE; EQ_ADD_RCANCEL; o_DEF; ADD1;
    BEAL_SENS_PROB_ZERO; BEAL_SENS_PROB_SUCC; LOG_MUL; BEAL_SENS_PROB_POS;
    REAL_ARITH `(q * p) * (lq + lp) = (q * lq) * p + q * (p * lp)`; SUM_ADD; SUM_LMUL;
    BEAL_SENS_SUM_PROB] THEN
  ABBREV_TAC
   `s = sum {j | j < N + 1}
            (\j. beal_sens_prob N B j * log(beal_sens_prob N B j))` THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REAL_ARITH
   `a <= s ==> &0 <= s - a`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_MUL)) THEN
  DISCH_THEN(MP_TAC o SPEC `q:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - q) * (q * log q / (&1 - q)) = q * log q` MP_TAC THENL
   [UNDISCH_TAC `q < &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let beal_wp_mux_beta = new_definition
 `beal_wp_mux_beta (k:K ring) (A:beal_env) (N:num) (P:beal_wp_mux)
                   (kappa:real) (alpha:real) (sg:K->complex) (i:idx)
                   (j:num) =
    kappa * (alpha + beal_wp_mux_rad k A N P sg i j)`;;

(* An equation of weight families *)
let BEAL_WP_MUX_SHIFT = prove
 (`!(k:K ring) A (N:num) P h tt kappa alpha sg.
        beal_pp_shift (beal_wp_mux_score P h tt (\s. &0) (\s (j:num). &0))
                      kappa alpha (beal_wp_mux_radius k A N P sg) =
        beal_wp_mux_score P h tt (beal_wp_mux_discount P kappa)
                          (beal_wp_mux_beta k A N P kappa alpha sg)`,
  ASM_SMT_TAC[FUN_EQ_THM; beal_pp_shift; beal_wp_mux_score; beal_wp_mux_radius;
    beal_wp_mux_beta; beal_wp_mux_discount]);;

let BEAL_WP_MUX_SENSOR_BALANCE = prove
 (`!B (N:num) c d kappa alpha.
        &0 < kappa
        ==> kappa * beal_pp_rate alpha -
            sum {j | j < N + 1}
                (\j. beal_sens_prob N B j *
                     (kappa *
                      (alpha + (log(beal_sens_prob N B j) / &2 - c - d)))) <=
            kappa * (beal_wp_psi (beal_sens_ratio B) + c + d +
                     exp(-- &2 * alpha) / &2)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[REAL_ARITH
     `p * (k * (al + (l / &2 - c - d))) =
      (k * (al - c - d)) * p + k / &2 * (p * l)`;
    SUM_ADD; FINITE_NUMSEG_LT; SUM_LMUL; BEAL_SENS_SUM_PROB; REAL_MUL_RID] THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_ENTROPY_TRUNC) THEN
  SIMP_TAC[BEAL_WP_PSI; BEAL_SENS_RATIO_POS; BEAL_SENS_RATIO_LT; beal_pp_rate] THEN
  ABBREV_TAC
   `s = sum {j | j < N + 1}
            (\j. beal_sens_prob N B j * log(beal_sens_prob N B j))` THEN
  ABBREV_TAC `l = log(&1 - beal_sens_ratio B)` THEN
  ABBREV_TAC
   `t = beal_sens_ratio B * log(beal_sens_ratio B) /
        (&1 - beal_sens_ratio B)` THEN
  ABBREV_TAC `e2 = exp(-- &2 * alpha) / &2` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `k * (l + t) <= k * s
    ==> k * (a + (&1 - gm) / &2 + e) - (k * (a - c - d) + k / &2 * s) <=
        k * ((&1 - gm - l - t) / &2 + c + d + e)`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let beal_wp_mux_dues = new_definition
 `beal_wp_mux_dues (k:K ring) (D:idx->bool) (P:beal_wp_mux) (kappa:real)
                   (v:K->bool) =
    sum D (\i. beal_wp_mux_weight P i *
               (kappa *
                --(lib_rlog (tr_arith_fin_place_abv k v
                               (beal_wp_win_d (beal_wp_mux_win P i))))))`;;

let beal_wp_mux_dues_inf = new_definition
 `beal_wp_mux_dues_inf (D:idx->bool) (P:beal_wp_mux) (kappa:real)
                       (sg:K->complex) =
    sum D (\i. beal_wp_mux_weight P i *
               (kappa *
                lib_rlog (norm(sg (beal_wp_win_d (beal_wp_mux_win P i))))))`;;

let BEAL_WP_MUX_DUES_EQ = prove
 (`!(k:K ring) A J D (N:num) P V kappa.
        number_field k /\ beal_wp_mux k A J D N P /\ FINITE D /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        beal_wp_mux_covered k D P V
        ==> sum V (\v. tr_arith_place_weight k (INR v) *
                       beal_wp_mux_dues k D P kappa v) =
            sum (complex_embeddings k)
                (\sg. beal_wp_mux_dues_inf D P kappa sg) /
            &(CARD (complex_embeddings k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_weighted_total (k:K ring) (\v. beal_wp_mux_dues k D P kappa v)
      (sum D (\i. beal_wp_mux_weight P i *
                  (kappa *
                   sum (complex_embeddings k)
                       (\sg. lib_rlog
                               (norm(sg (beal_wp_win_d
                                           (beal_wp_mux_win P i))))) /
                   &(CARD (complex_embeddings k)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_wp_mux_dues] THEN
    MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `beal_wp_win_d (beal_wp_mux_win (P:beal_wp_mux) i):K`]
     BEAL_WEIGHTED_TOTAL_LOG) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_WP_MUX_WIN; BEAL_WP_WIN_D_INTEGER; RING_OF_INTEGERS_SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP BEAL_WEIGHTED_TOTAL_NEG) THEN
    DISCH_THEN(MP_TAC o SPEC `kappa:real` o
      MATCH_MP BEAL_WEIGHTED_TOTAL_MUL) THEN
    ASM_SMT_TAC[BEAL_WEIGHTED_TOTAL_MUL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WEIGHTED_TOTAL_EQ) THEN
  REWRITE_TAC[beal_weighted_wsum] THEN
  SUBGOAL_THEN
   `sum (tr_arith_fin_place k)
        (\v. tr_arith_place_weight (k:K ring) (INR v) *
             beal_wp_mux_dues k D P kappa v) =
    sum V (\v. tr_arith_place_weight k (INR v) *
               beal_wp_mux_dues k D P kappa v)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_SUPERSET; beal_wp_mux_dues; SUM_EQ_0;
     beal_wp_mux_covered; LIB_RLOG_1];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_wp_mux_dues_inf] THEN
  MP_TAC(ISPECL
   [`\(sg:K->complex) (i:idx).
        beal_wp_mux_weight P i *
        (kappa *
         lib_rlog (norm(sg (beal_wp_win_d (beal_wp_mux_win P i)))))`;
    `complex_embeddings (k:K ring)`; `D:idx->bool`] SUM_SWAP) THEN
  ASM_SMT_TAC[FINITE_COMPLEX_EMBEDDINGS; SUM_LMUL; real_div; SUM_RMUL; SUM_EQ]);;

let beal_wp_mux_offset = new_definition
 `beal_wp_mux_offset (k:K ring) (A:beal_env) (D:idx->bool) (N:num)
                     (P:beal_wp_mux) (kappa:real) (alpha:real)
                     (sg:K->complex) =
    sum D (\i. beal_wp_mux_weight P i *
               sum {j | j < N + 1}
                   (\j. beal_sens_prob N (beal_wp_mux_base P i) j *
                        beal_wp_mux_beta k A N P kappa alpha sg i j))`;;

let BEAL_WP_MUX_BALANCE = prove
 (`!(k:K ring) A J D (N:num) P sg kappa alpha.
        number_field k /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ FINITE D /\
        ring_homomorphism (k,complex_ring) sg /\ &0 < kappa
        ==> kappa * sum D (\i. beal_wp_mux_weight P i * beal_pp_rate alpha) -
            beal_wp_mux_offset k A D N P kappa alpha sg <=
            kappa * beal_wp_mux_fee k A D P +
            kappa * sum D (\i. beal_wp_mux_weight P i) *
            (exp(-- &2 * alpha) / &2) +
            beal_wp_mux_dues_inf D P kappa sg`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_mux_offset; beal_wp_mux_fee; beal_wp_mux_dues_inf;
    beal_wp_mux_beta; beal_wp_mux_rad; GSYM SUM_LMUL; GSYM SUM_RMUL; GSYM SUM_ADD;
    GSYM SUM_SUB] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_wp_mux_base (P:beal_wp_mux) i`; `N:num`;
    `beal_wp_win_rms (k:K ring) A (beal_wp_mux_win P i)`;
    `lib_rlog (norm((sg:K->complex) (beal_wp_win_d (beal_wp_mux_win P i))))`;
    `kappa:real`; `alpha:real`] BEAL_WP_MUX_SENSOR_BALANCE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_WEIGHT_POS) THEN
  ABBREV_TAC `w = beal_wp_mux_weight (P:beal_wp_mux) i` THEN
  REWRITE_TAC[SUM_LMUL] THEN
  ABBREV_TAC
   `s = sum {j | j < N + 1}
            (\j. beal_sens_prob N (beal_wp_mux_base (P:beal_wp_mux) i) j *
                 kappa *
                 (alpha +
                  log (beal_sens_prob N (beal_wp_mux_base P i) j) / &2 -
                  beal_wp_win_rms (k:K ring) A (beal_wp_mux_win P i) -
                  lib_rlog (norm((sg:K->complex)
                              (beal_wp_win_d (beal_wp_mux_win P i))))))` THEN
  ABBREV_TAC `c = beal_wp_win_rms (k:K ring) A (beal_wp_mux_win P i)` THEN
  ABBREV_TAC `d = lib_rlog (norm((sg:K->complex)
                              (beal_wp_win_d (beal_wp_mux_win P i))))` THEN
  ABBREV_TAC `p = beal_wp_psi (beal_sens_ratio (beal_wp_mux_base (P:beal_wp_mux) i))` THEN
  ABBREV_TAC `e2 = exp(-- &2 * alpha) / &2` THEN
  ABBREV_TAC `r = beal_pp_rate alpha` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `kappa * w * r - w * s = w * (kappa * r - s) /\
    kappa * w * (p + c) + kappa * w * e2 + w * kappa * d =
    w * (kappa * (p + c + d + e2))`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* Support for BEAL_WP_MUX_PAYABLE: the passage alpha -> infinity with an   *)
(* explicit alpha, and the real arithmetic that combines the mean of        *)
(* BEAL_WP_MUX_BALANCE with the hypothesis                                  *)
let BEAL_WP_MUX_PAYABLE_LIMIT = prove
 (`!x y c.
        &0 <= c /\ (!alpha. x <= y + c * (exp(-- &2 * alpha) / &2))
        ==> x <= y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_LE_EPS_MUL THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `--(log(&2 * e)) / &2`) THEN
  ASM_SMT_TAC[EXP_LOG]);;

let BEAL_WP_MUX_PAYABLE_ARITH = prove
 (`!c g di off a r fe w e2 kappa.
        &0 < c /\
        c * (kappa * r) - off <= c * (kappa * fe) + c * (kappa * w * e2) + di /\
        g + di / c <= (c * a - off) / c + kappa * r
        ==> g <= (a + kappa * fe) + (kappa * w) * e2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c * (kappa * r) - off) / c <=
    (c * (kappa * fe) + c * (kappa * w * e2) + di) / c`
  MP_TAC THENL [ASM_SIMP_TAC[REAL_LE_DIV2_EQ]; ALL_TAC] THEN
  UNDISCH_TAC `g + di / c <= (c * a - off) / c + kappa * r` THEN
  SUBGOAL_THEN
   `(c * (kappa * r) - off) / c = kappa * r - off / c /\
    (c * (kappa * fe) + c * (kappa * w * e2) + di) / c =
    kappa * fe + kappa * w * e2 + di / c /\
    (c * a - off) / c = a - off / c`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let BEAL_WP_MUX_PAYABLE = prove
 (`!(k:K ring) A J D (N:num) P V kappa g a.
        number_field k /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ FINITE D /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        beal_wp_mux_covered k D P V /\ &0 < kappa /\
        (!alpha.
            sum V (\v. tr_arith_place_weight k (INR v) *
                       (g v + beal_wp_mux_dues k D P kappa v)) <=
            sum (complex_embeddings k)
                (\sg. a - beal_wp_mux_offset k A D N P kappa alpha sg) /
            &(CARD (complex_embeddings k)) +
            kappa * sum D (\i. beal_wp_mux_weight P i * beal_pp_rate alpha))
        ==> sum V (\v. tr_arith_place_weight k (INR v) * g v) <=
            a + kappa * beal_wp_mux_fee k A D P`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WP_MUX_PAYABLE_LIMIT THEN
  EXISTS_TAC `kappa * sum D (\i. beal_wp_mux_weight (P:beal_wp_mux) i)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; SUM_POS_LE; BEAL_WP_MUX_WEIGHT_POS];
    ALL_TAC] THEN
  X_GEN_TAC `alpha:real` THEN
  MATCH_MP_TAC BEAL_WP_MUX_PAYABLE_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`&(CARD (complex_embeddings (k:K ring)))`;
    `sum (complex_embeddings (k:K ring))
         (\sg. beal_wp_mux_dues_inf D P kappa sg)`;
    `sum (complex_embeddings (k:K ring))
         (\sg. beal_wp_mux_offset k A D N P kappa alpha sg)`;
    `sum D (\i. beal_wp_mux_weight (P:beal_wp_mux) i * beal_pp_rate alpha)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; CARD_EQ_0; ARITH_RULE `0 < x <=> ~(x = 0)`;
      FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NONEMPTY];
    MP_TAC(ISPECL
     [`\sg:K->complex.
          kappa *
          sum D (\i. beal_wp_mux_weight P i * beal_pp_rate alpha) -
          beal_wp_mux_offset (k:K ring) A D N P kappa alpha sg`;
      `\sg:K->complex.
          kappa * beal_wp_mux_fee (k:K ring) A D P +
          kappa * sum D (\i. beal_wp_mux_weight P i) *
          (exp(-- &2 * alpha) / &2) +
          beal_wp_mux_dues_inf D P kappa sg`;
      `complex_embeddings (k:K ring)`] SUM_LE) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; complex_embeddings; IN_ELIM_THM;
      BEAL_WP_MUX_BALANCE; SUM_SUB; SUM_ADD; SUM_CONST];
    FIRST_X_ASSUM(MP_TAC o SPEC `alpha:real`) THEN
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD; SUM_SUB; SUM_CONST; BEAL_WP_MUX_DUES_EQ;
      FINITE_COMPLEX_EMBEDDINGS]]);;

type_invention_error := false;;
