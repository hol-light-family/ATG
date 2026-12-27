(* ========================================================================= *)
(* The zoomed valuation of a family of elements of the stage rings of a      *)
(* scaled model. beal_sm_val Z x d says that x is, along the total           *)
(* ultrafilter, the reduction of a family c of nonzero lab scalars depending *)
(* on the outer index only, whose valuations -log (av (c i)), in the units   *)
(* b i of the zoom, tend to d. The values of the global integers             *)
(* (BEAL_SM_VAL_GLOB: kappa times the valuation at v), of the residue prime  *)
(* (BEAL_SM_VAL_P) and of 1 (BEAL_SM_VAL_ONE); nonnegativity                 *)
(* (BEAL_SM_VAL_NONNEG, and BEAL_SM_VAL_GLOB_NONNEG for the value of a       *)
(* global integer), products and powers (BEAL_SM_VAL_MUL, _VAL_POW).         *)
(*                                                                           *)
(* Encoding (Beal/beal_scaled_model.ml).                                     *)
(* - The family is x:beal_sm_iota->idx (the stage rings are rings on idx);   *)
(*   the predicate does not contain the typing of x: by its second conjunct  *)
(*   x z is in the carrier of beal_sm_r Z z eventually,                      *)
(*   and no statement needs more. The operations on such families are those  *)
(*   of the stage rings: ring_mul (beal_sm_r Z z), ring_pow, ring_1,         *)
(*   ring_of_num.                                                            *)
(* - The lab scalars are c:I->B, nonzero: ~(c i = ring_0 (beal_sm_ring Z)).  *)
(*   Eventually in the outer index is eventually .. (beal_sm_u Z),           *)
(*   eventually along the total ultrafilter is eventually .. (beal_sm_uu Z)  *)
(*   with z = (FST z,SND z) (unfold with BEAL_SM_EVENTUALLY_IFF).            *)
(* - The logarithm is lib_rlog (Tensor/lib_real_log.ml: log(abs x), and 0 at *)
(*   0) in the definition of beal_sm_val and in BEAL_SM_VAL_GLOB, where its  *)
(*   argument is an absolute value: it is positive at the indices that       *)
(*   matter, so lib_rlog is log there (LIB_RLOG_POS). In BEAL_SM_VAL_P it is *)
(*   log, at the residue prime.                                              *)
(* - A global integer is a IN ring_carrier (ring_of_integers k), nonzero:    *)
(*   ~(a = ring_0 k).                                                        *)
(* - The predicate has no validity hypothesis on Z; the statements have      *)
(*   beal_sm_scaled_model k v kappa Z.                                       *)
(*                                                                           *)
(* Inputs: Beal/beal_scaled_model.ml; Tensor/tr_arith_place_value.ml and     *)
(* Tensor/lib_real_log.ml (lib_rlog), both through Beal/beal_prelude.ml.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_scaled_model.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The zoomed valuation.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The zoomed valuation of a family lifted from the labs (the lift depends   *)
(* on the outer index only)                                                  *)
let beal_sm_val = new_definition
 `beal_sm_val (Z:beal_sm) (x:beal_sm_iota->idx) (d:real) <=>
    ?c:I->B.
       eventually (\i. c i IN beal_lm_o (beal_sm_lab Z i) /\
                       ~(c i = ring_0 (beal_sm_ring Z)))
                  (beal_sm_u Z) /\
       eventually (\z. beal_sm_red Z z (c (FST z)) = x z) (beal_sm_uu Z) /\
       ((\i. beal_sm_b Z i *
             --(lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                          (c i)))) ---> d) (beal_sm_u Z)`;;

let BEAL_SM_VAL_GLOB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) a.
        beal_sm_scaled_model k v kappa Z /\
        a IN ring_carrier (ring_of_integers k) /\ ~(a = ring_0 k)
        ==> beal_sm_val Z (\z. beal_sm_glob Z z a)
              (kappa * --(lib_rlog (tr_arith_fin_place_abv k v a)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  SUBGOAL_THEN `(a:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < tr_arith_fin_place_abv (k:K ring) v a` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV; absolute_value];
    ALL_TAC] THEN
  REWRITE_TAC[beal_sm_val] THEN
  EXISTS_TAC `\i:I. beal_sm_emb (Z:beal_sm) (a:K)` THEN
  ASM_SIMP_TAC[BEAL_SM_AV_EMB] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_SM_EMB_MEM; BEAL_LM_S_LE_O; BEAL_SM_LAB;
     BEAL_CONE_PM_ULTRA; BEAL_LM_PM; BEAL_SM_LAB_RING; ABSOLUTE_VALUE_0;
     NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; RPOW_POS_LT; BEAL_SM_AV_EMB];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_SM_RED_EMB];
    ASM_SIMP_TAC[LIB_RLOG_POS; RPOW_POS_LT; LOG_RPOW] THEN
    FIRST_ASSUM(MP_TAC o
      SPEC `--(log(tr_arith_fin_place_abv (k:K ring) v a))` o
      MATCH_MP REALLIM_RMUL o MATCH_MP BEAL_SM_TENDSTO_BT) THEN
    ASM_SMT_TAC[FUN_EQ_THM]]);;

let BEAL_SM_VAL_P = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> beal_sm_val Z
              (\z. ring_of_num (beal_sm_r Z z)
                               (tr_arith_fin_place_res_prime k v))
              (kappa * log(&(tr_arith_fin_place_res_prime k v)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `ring_of_num (k:K ring) p`] BEAL_SM_VAL_GLOB) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS; TR_ARITH_RING_OF_NUM_NONZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`]
    TR_ARITH_FIN_PLACE_ABV_RES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; REAL_LT_INV_EQ; LOG_INV; REAL_NEG_NEG] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; BEAL_SM_GLOB;
    RING_OF_INTEGERS]);;

let BEAL_SM_VAL_ONE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> beal_sm_val Z (\z. ring_1 (beal_sm_r Z z)) (&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  SUBGOAL_THEN `~(ring_1 (k:K ring) = ring_0 k)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SIMP_TAC[field];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `ring_1 (k:K ring)`] BEAL_SM_VAL_GLOB) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MESON_TAC[RING_1; RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `tr_arith_fin_place_abv (k:K ring) v`]
    ABSOLUTE_VALUE_1) THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LIB_RLOG_1; REAL_NEG_0; REAL_MUL_RZERO] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1; BEAL_SM_GLOB; RING_OF_INTEGERS]);;

let BEAL_SM_VAL_NONNEG = prove
 (`!(k:K ring) v kappa (Z:beal_sm) x d.
        beal_sm_scaled_model k v kappa Z /\ beal_sm_val Z x d ==> &0 <= d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_val] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:I->B` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC(ISPEC `beal_sm_u (Z:beal_sm)` REALLIM_LBOUND) THEN
  EXISTS_TAC
   `\i:I. beal_sm_b (Z:beal_sm) i *
          --(lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                       ((c:I->B) i)))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_U; lib_ultrafilter]; ALL_TAC] THEN
  UNDISCH_TAC
   `eventually (\i:I. (c:I->B) i IN beal_lm_o (beal_sm_lab (Z:beal_sm) i) /\
                      ~(c i = ring_0 (beal_sm_ring Z)))
               (beal_sm_u Z)` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB_RING) THEN
  ASM_SMT_TAC[BEAL_SM_B_POS; REAL_LE_MUL; REAL_NEG_GE0; BEAL_LM_AV_LE_ONE;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; BEAL_CONE_PM_ULTRA; BEAL_LM_PM;
    absolute_value; BEAL_LM_O_SUBRING; subring_of; LIB_RLOG_MONO_LE;
      LIB_RLOG_1]);;

(* The valuation of a nonzero integer of k is not negative *)
let BEAL_SM_VAL_GLOB_NONNEG = prove
 (`!(k:K ring) v kappa (Z:beal_sm) a.
        beal_sm_scaled_model k v kappa Z /\
        a IN ring_carrier (ring_of_integers k) /\ ~(a = ring_0 k)
        ==> &0 <= kappa * --(lib_rlog (tr_arith_fin_place_abv k v a))`,
  MESON_TAC[BEAL_SM_VAL_NONNEG; BEAL_SM_VAL_GLOB]);;

let BEAL_SM_VAL_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) x y d e.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_val Z x d /\ beal_sm_val Z y e
        ==> beal_sm_val Z (\z. ring_mul (beal_sm_r Z z) (x z) (y z)) (d + e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_val] THEN
  INTRO_TAC "sm (@a. a0 ared alim) (@b. b0 bred blim)" THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. ((a:I->B) i IN beal_lm_o (beal_sm_lab (Z:beal_sm) i) /\
             ~(a i = ring_0 (beal_sm_ring Z))) /\
            ((b:I->B) i IN beal_lm_o (beal_sm_lab Z i) /\
             ~(b i = ring_0 (beal_sm_ring Z))))
     (beal_sm_u Z)`
  (LABEL_TAC "ev") THENL [ASM_REWRITE_TAC[EVENTUALLY_AND]; ALL_TAC] THEN
  (* the product of two nonzero lab scalars, at one outer index *)
  SUBGOAL_THEN
   `!i:I. (a:I->B) i IN beal_lm_o (beal_sm_lab (Z:beal_sm) i) /\
          ~(a i = ring_0 (beal_sm_ring Z)) /\
          (b:I->B) i IN beal_lm_o (beal_sm_lab Z i) /\
          ~(b i = ring_0 (beal_sm_ring Z))
          ==> ring_mul (beal_sm_ring Z) (a i) (b i) IN
              beal_lm_o (beal_sm_lab Z i) /\
              ~(ring_mul (beal_sm_ring Z) (a i) (b i) =
                ring_0 (beal_sm_ring Z)) /\
              lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                          (ring_mul (beal_sm_ring Z) (a i) (b i))) =
              lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)) (a i)) +
              lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)) (b i))`
  (LABEL_TAC "pt") THENL
   [ASM_SMT_TAC[BEAL_LM_O_SUBRING; BEAL_SM_LAB; BEAL_SM_LAB_RING; subring_of;
     BEAL_CONE_PM_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; BEAL_LM_PM;
     absolute_value; REAL_ENTIRE; LIB_RLOG_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `\i:I. ring_mul (beal_sm_ring (Z:beal_sm)) ((a:I->B) i) (b i)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO];
    (* BEAL_LM_RED_MUL on the stages where both lifts are in the stage ring *)
    USE_THEN "bred" MP_TAC THEN USE_THEN "ared" MP_TAC THEN
    REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF] THEN
    USE_THEN "ev" MP_TAC THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) MP_TAC) THEN
    USE_THEN "sm" (ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL
     [`tr_arith_fin_place_res_prime (k:K ring) v`;
      `beal_sm_lab (Z:beal_sm) (i:I)`; t] BEAL_LM_EVENTUALLY_MEM_S))
     [`(a:I->B) i`; `(b:I->B) i`] THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; beal_sm_red; beal_sm_r;
      BEAL_SM_LAB_RING; BEAL_LM_RED_MUL];
    (* the logarithm of the product (pt above) and REALLIM_ADD *)
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC
     `\i:I. beal_sm_b (Z:beal_sm) i *
            --(lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                         ((a:I->B) i))) +
            beal_sm_b Z i *
            --(lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                         ((b:I->B) i)))` THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; REALLIM_ADD]]);;

let BEAL_SM_VAL_POW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) x d n.
        beal_sm_scaled_model k v kappa Z /\ beal_sm_val Z x d
        ==> beal_sm_val Z (\z. ring_pow (beal_sm_r Z z) (x z) n) (&n * d)`,
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN
  STRIP_TAC THENL
   [REWRITE_TAC[REAL_MUL_LZERO] THEN ASM_MESON_TAC[BEAL_SM_VAL_ONE];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUC; REAL_ARITH `(n + &1) * d = d + n * d`;
      BEAL_SM_VAL_MUL]]);;

type_invention_error := false;;
