(* ========================================================================= *)
(* The cooling scale of a denominator prime and the cooling plans of a       *)
(* family of auxiliary bands: scales in [0,1] at the finite places, equal to *)
(* the cooling scale at the denominator places, of bounded total cost.       *)
(*                                                                           *)
(*   beal_ns_cooling bi dl p          the cooling scale of the prime p       *)
(*   BEAL_NS_COOLING_POS              it is positive                         *)
(*   BEAL_NS_COOLING_BUDGET           &2 * log(&p) / u <= the scale * dl,    *)
(*                                    for a denominator p of bd and u in bd  *)
(*   BEAL_NS_COOLING_SUM_BAND         the bound of the total cost for one    *)
(*                                    band                                   *)
(*   beal_ns_plan k bi dl G m D M r   r is a cooling plan for the bands D i, *)
(*                                    i < m, with cost bound M               *)
(*   BEAL_NS_PLAN_RANGE, _PLAN_HITS, _PLAN_COST   the three conjuncts of     *)
(*                                    beal_ns_plan                           *)
(*   BEAL_NS_COOLING_PLAN             the existence of a plan, with cost     *)
(*                                    bound &m * C                           *)
(*                                                                           *)
(* Encoding (as Beal/beal_neutral_substitution_local_boxes.ml, the part      *)
(* without input: a field k:K ring of any type K).                           *)
(* - A prime is p:num with prime p; the residue prime of a finite place v is *)
(*   tr_arith_fin_place_res_prime k v and its weight is                      *)
(*   tr_arith_place_weight k (INR v).                                        *)
(* - A plan is its scale function r:(K->bool)->real, with the predicate      *)
(*   beal_ns_plan whose three conjuncts (the range, the denominator places,  *)
(*   the cost) are quantified over the finite places of k and over the       *)
(*   finite sets V of finite places. The family of bands is D:num->beal_band *)
(*   used at i < m, and m is an argument of the predicate. The function is   *)
(*   not normalized (it is only applied, at finite places).                  *)
(* - G v for almost all v is written                                         *)
(*   FINITE {v | v IN tr_arith_fin_place k /\ ~G v}.                         *)
(* Inputs: Beal/beal_neutral_substitution_auxiliary.ml (the needs line;      *)
(* through it Beal/beal_neutral_substitution_denominators.ml and             *)
(* Beal/beal_neutral_substitution_local_boxes.ml: beal_ns_denominators,      *)
(* BEAL_NS_DENOMINATORS_SUM_BOUND, _LARGE, _EVENTUALLY,                      *)
(* BEAL_NS_FINITE_PART_MEAN, BEAL_NS_PRIME_PART_MEAN).                       *)
(* In the proof of BEAL_NS_COOLING_PLAN log p / p is small for large p by    *)
(* REALLIM_LOG_OVER_N.                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_auxiliary.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The cooling scale: the scale if the prime occurs as denominator *)
let beal_ns_cooling = new_definition
 `beal_ns_cooling (bi:beal_band) (dl:real) (p:num) =
    (&2 / (beal_band_lo bi * dl)) * (log(&p) / &p)`;;

let BEAL_NS_COOLING_POS = prove
 (`!bi dl p. &0 < dl /\ prime p ==> &0 < beal_ns_cooling bi dl p`,
  ASM_SMT_TAC[beal_ns_cooling; REAL_LT_MUL; REAL_LT_DIV; BEAL_NS_PRIME_LOG_POS;
    BEAL_NS_PRIME_POS; BEAL_BAND_POS]);;

let BEAL_NS_COOLING_BUDGET = prove
 (`!bi bd dl p u.
        &0 < dl /\ p IN beal_ns_denominators bi bd /\ u IN beal_band_set bd
        ==> &2 * log(&p) / u <= beal_ns_cooling bi dl p * dl`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_NS_MEM_DENOMINATORS; BEAL_BAND_MEM_IFF] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_PRIME_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_PRIME_LOG_POS) THEN
  MP_TAC(SPEC_ALL BEAL_BAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_ns_cooling bi dl p * dl = &2 * log(&p) / (&p * beal_band_lo bi)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_ns_cooling] THEN
    UNDISCH_TAC `&0 < &p` THEN UNDISCH_TAC `&0 < beal_band_lo bi` THEN
    UNDISCH_TAC `&0 < dl` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; real_div; REAL_LE_INV2; REAL_LT_MUL]);;

let BEAL_NS_COOLING_SUM_BAND = prove
 (`!(k:K ring) bi dl.
          number_field k /\ &0 < dl
          ==> ?C. &0 < C /\
                  ?B. !bd. B <= beal_band_lo bd
                           ==> !V. FINITE V /\ V SUBSET tr_arith_fin_place k
                                   ==> sum V
                                        (\v. tr_arith_place_weight k (INR v) *
                                             (if tr_arith_fin_place_res_prime
                                                   k v IN
                                                 beal_ns_denominators bi bd
                                              then beal_ns_cooling bi dl
                                                    (tr_arith_fin_place_res_prime
                                                       k v)
                                              else &0)) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_DENOMINATORS_SUM_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `B:real` (LABEL_TAC "sb")))) THEN
  SUBGOAL_THEN `&0 < &2 / (beal_band_lo bi * dl)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL; BEAL_BAND_POS];
    ALL_TAC] THEN
  EXISTS_TAC `&2 / (beal_band_lo bi * dl) * C0` THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN EXISTS_TAC `B:real` THEN
  X_GEN_TAC `bd:beal_band` THEN DISCH_TAC THEN
  X_GEN_TAC `V:(K->bool)->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "sb" (MP_TAC o SPEC `bd:beal_band`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (beal_ns_denominators bi bd) (beal_ns_cooling bi dl)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `k:K ring` TR_ARITH_GAUGE_HAS_MEAN_LE) THEN
    MAP_EVERY EXISTS_TAC
     [`beal_ns_finite_part (V:(K->bool)->bool)
        (\v. if tr_arith_fin_place_res_prime (k:K ring) v IN
                beal_ns_denominators bi bd
             then beal_ns_cooling bi dl (tr_arith_fin_place_res_prime k v)
             else &0)`;
      `beal_ns_prime_part (k:K ring) (beal_ns_denominators bi bd)
        (beal_ns_cooling bi dl)`] THEN
    ASM_SMT_TAC[BEAL_NS_FINITE_PART_MEAN; BEAL_NS_PRIME_PART_MEAN;
      BEAL_NS_DENOMINATORS_FINITE; BEAL_NS_DENOMINATORS_PRIME; FORALL_SUM_THM;
      beal_ns_finite_part; beal_ns_prime_part; BEAL_NS_COOLING_POS];
    SUBGOAL_THEN
     `beal_ns_cooling bi dl =
      \p. &2 / (beal_band_lo bi * dl) * (log(&p) / &p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_ns_cooling]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_LMUL; REAL_LE_LMUL; REAL_LT_IMP_LE]]);;

(* A cooling plan for a family of auxiliary bands, with cost bound M; r is   *)
(* the scale function                                                        *)
let beal_ns_plan = new_definition
 `beal_ns_plan (k:K ring) (bi:beal_band) (dl:real) (G:(K->bool)->bool)
               (m:num) (D:num->beal_band) (M:real) (r:(K->bool)->real) <=>
    (!v. v IN tr_arith_fin_place k ==> &0 <= r v /\ r v <= &1) /\
    (!v i. v IN tr_arith_fin_place k /\ i < m /\
           tr_arith_fin_place_res_prime k v IN beal_ns_denominators bi (D i)
           ==> G v /\
               r v = beal_ns_cooling bi dl (tr_arith_fin_place_res_prime k v)) /\
    (!V. FINITE V /\ V SUBSET tr_arith_fin_place k
         ==> sum V (\v. tr_arith_place_weight k (INR v) * r v) <= M)`;;

let BEAL_NS_PLAN_RANGE = prove
 (`!(k:K ring) bi dl G m D M r v.
        beal_ns_plan k bi dl G m D M r /\ v IN tr_arith_fin_place k
        ==> &0 <= r v /\ r v <= &1`,
  SIMP_TAC[beal_ns_plan]);;

let BEAL_NS_PLAN_HITS = prove
 (`!(k:K ring) bi dl G m D M r v i.
        beal_ns_plan k bi dl G m D M r /\
        v IN tr_arith_fin_place k /\ i < m /\
        tr_arith_fin_place_res_prime k v IN beal_ns_denominators bi (D i)
        ==> G v /\
            r v = beal_ns_cooling bi dl (tr_arith_fin_place_res_prime k v)`,
  REWRITE_TAC[beal_ns_plan] THEN MESON_TAC[]);;

let BEAL_NS_PLAN_COST = prove
 (`!(k:K ring) bi dl G m D M r V.
        beal_ns_plan k bi dl G m D M r /\
        FINITE V /\ V SUBSET tr_arith_fin_place k
        ==> sum V (\v. tr_arith_place_weight k (INR v) * r v) <= M`,
  SIMP_TAC[beal_ns_plan]);;

let BEAL_NS_COOLING_PLAN = prove
 (`!(k:K ring) bi dl G.
          number_field k /\ &0 < dl /\
          FINITE {v | v IN tr_arith_fin_place k /\ ~G v}
          ==> ?C. &0 < C /\
                  ?B. !(m:num) D.
                         (!i. i < m ==> B <= beal_band_lo (D i))
                         ==> ?r. beal_ns_plan k bi dl G m D (&m * C) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_COOLING_SUM_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `B1:real` (LABEL_TAC "sum"))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `bi:beal_band`; `G:(K->bool)->bool`]
    BEAL_NS_DENOMINATORS_EVENTUALLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (LABEL_TAC "good")) THEN
  SUBGOAL_THEN `&0 < beal_band_lo bi * dl / &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; BEAL_BAND_POS];
    ALL_TAC] THEN
  MP_TAC REALLIM_LOG_OVER_N THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `beal_band_lo bi * dl / &2`) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "small")) THEN
  X_CHOOSE_THEN `B3:real` (LABEL_TAC "large")
    (SPECL [`bi:beal_band`; `&N0`] BEAL_NS_DENOMINATORS_LARGE) THEN
  EXISTS_TAC `max B1 (max B2 B3)` THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_MAX_LE] THEN DISCH_TAC THEN
  ABBREV_TAC
   `r = \v:K->bool.
          if ?i:num. i < m /\
                     tr_arith_fin_place_res_prime (k:K ring) v IN
                     beal_ns_denominators bi ((D:num->beal_band) i)
          then beal_ns_cooling bi dl (tr_arith_fin_place_res_prime k v)
          else &0` THEN
  EXISTS_TAC `r:(K->bool)->real` THEN
  SUBGOAL_THEN
   `!p. prime p
        ==> &0 < beal_ns_cooling bi dl p /\
            (N0 <= p ==> beal_ns_cooling bi dl p <= &1)`
  (LABEL_TAC "cool") THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_NS_COOLING_POS] THEN DISCH_TAC THEN
    REMOVE_THEN "small" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH `abs x < e ==> x <= e`)) THEN
    REWRITE_TAC[beal_ns_cooling] THEN
    MP_TAC(SPEC_ALL BEAL_BAND_POS) THEN
    ABBREV_TAC `q = log(&p) / &p` THEN
    UNDISCH_TAC `&0 < dl` THEN
    REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&2 / (beal_band_lo bi * dl) * q <=
      &2 / (beal_band_lo bi * dl) * (beal_band_lo bi * dl / &2)`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_DIV];
      MATCH_MP_TAC(REAL_ARITH `b = &1 ==> a <= b ==> a <= &1`) THEN
      UNDISCH_TAC `&0 < dl` THEN UNDISCH_TAC `&0 < beal_band_lo bi` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[beal_ns_plan] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `V:(K->bool)->bool` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum V (\v. tr_arith_place_weight (k:K ring) (INR v) *
               sum {i:num | i < m}
                   (\i. if tr_arith_fin_place_res_prime k v IN
                           beal_ns_denominators bi ((D:num->beal_band) i)
                        then beal_ns_cooling bi dl
                               (tr_arith_fin_place_res_prime k v)
                        else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[TR_ARITH_PLACE_WEIGHT_NONNEG] THEN
    SUBGOAL_THEN
     `!i:num. &0 <= (if tr_arith_fin_place_res_prime (k:K ring) v IN
                        beal_ns_denominators bi ((D:num->beal_band) i)
                     then beal_ns_cooling bi dl
                            (tr_arith_fin_place_res_prime k v)
                     else &0)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
      ALL_TAC] THEN
    EXPAND_TAC "r" THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`{i:num}`; `{i:num | i < m}`;
        `\i. if tr_arith_fin_place_res_prime (k:K ring) v IN
                beal_ns_denominators bi ((D:num->beal_band) i)
             then beal_ns_cooling bi dl (tr_arith_fin_place_res_prime k v)
             else &0`] SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[SUM_SING; FINITE_NUMSEG_LT; SING_SUBSET;
                      IN_ELIM_THM];
      MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM]
   (ISPEC `{i:num | i < m}` SUM_BOUND)) THEN
  ASM_SMT_TAC[]);;

type_invention_error := false;;
