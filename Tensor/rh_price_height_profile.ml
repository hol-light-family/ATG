(* ========================================================================= *)
(* A cold price from a height obstruction. The tensor height obstruction     *)
(* (RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION of Tensor/rh_price_tensor_height.ml)  *)
(* supplies, on every number field inside C containing i, a tight conic      *)
(* flat profile with the height input for archimedean and dyadic             *)
(* measurements; its log (the fee, bot on empty shapes) is a flexible price  *)
(* for the trivial absolute value, its soft direct-sum closure a cold price  *)
(* on C, and the restriction to the field a cold price with the purely       *)
(* archimedean obstruction and the TP upper bound (the theorem               *)
(* RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION, proved in                   *)
(* Tensor/rh_price_tensor_height.ml behind                                   *)
(* RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION, which it cites; this file ends with   *)
(* its lemmas).                                                              *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_height_spec.ml,                  *)
(* Tensor/rh_price_height_arch_only.ml and                                   *)
(* Tensor/tr_schanuel_tensor_height_obstruction.ml).                         *)
(* - The height obstruction is not a hypothesis (it is the statement of      *)
(*   RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION); the lemmas here take a profile rho *)
(*   with its properties. A number field inside C containing i is the ring   *)
(*   subfield_generated complex_ring Kc with number_field and ii in the      *)
(*   carrier (as in RH_PRICE_HEIGHT_EXISTS_PRICE of                          *)
(*   Tensor/rh_price_height_close.ml); a cold price on k is H with           *)
(*   rh_cold_price k H; the purely archimedean obstruction and the TP upper  *)
(*   bound are rh_price_height_arch_only k H and rh_cold_price_tp_upper k H. *)
(* - The steps: the fee rh_price_height_profile_fee rho and its lemmas       *)
(*   (RH_PRICE_HEIGHT_PROFILE_FEE_EQ_BOT, _FEE_EQ_LOG, _EXP_FEE), then       *)
(*   RH_PRICE_HEIGHT_PROFILE_FLEX, _EXP_SCALE_BOT, _DIRECT_FEE, _COLD,       *)
(*   _TP_UPPER and _ARCH_ONLY (Tensor/rh_price_tensor_height.ml cites the    *)
(*   last three).                                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_height_arch_only.ml";;
needs "Tensor/rh_price_height_spec.ml";;
needs "Tensor/tr_schanuel_tensor_height_obstruction.ml";;
needs "Tensor/tr_tensor_flat_upgrade.ml";;
needs "Tensor/rh_price_arch.ml";;
needs "Tensor/rh_price_restrict.ml";;
needs "Tensor/rh_price_soft.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_height_profile_fee = new_definition
 `rh_price_height_profile_fee (rho:(real^2)layout->(idx->complex)->real) L TT =
    if tr_tensor_layout_fmt L = {} then NONE else rh_log_bot (rho L TT)`;;

let RH_PRICE_HEIGHT_PROFILE_FEE_EQ_BOT = prove
 (`!rho (L:(real^2)layout) TT.
        tr_tensor_flat_profile rho
        ==> (rh_price_height_profile_fee rho L TT = NONE <=>
             !x. x IN tr_tensor_layout_fmt L ==> TT x = Cx(&0))`,
  ASM_SMT_TAC[rh_price_height_profile_fee; RH_LOG_BOT_EQ_BOT;
    TR_TENSOR_FLAT_PROFILE_ONE_LE; TR_TENSOR_FLAT_PROFILE_CONGR;
    TR_TENSOR_FLAT_PROFILE_ZERO]);;

let RH_PRICE_HEIGHT_PROFILE_FEE_EQ_LOG = prove
 (`!rho (L:(real^2)layout) TT.
        tr_tensor_flat_profile rho /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> &1 <= rho L TT /\
            rh_price_height_profile_fee rho L TT = SOME(log(rho L TT))`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_ONE_LE; rh_price_height_profile_fee;
    RH_LOG_BOT_OF_NE_ZERO]);;

let RH_PRICE_HEIGHT_PROFILE_EXP_FEE = prove
 (`!rho (L:(real^2)layout) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> rh_exp_bot (rh_price_height_profile_fee rho L TT) = rho L TT`,
  SIMP_TAC[rh_price_height_profile_fee; RH_EXP_BOT_LOG_BOT;
           TR_TENSOR_FLAT_PROFILE_NONNEG]);;

let RH_PRICE_HEIGHT_PROFILE_FLEX = prove
 (`!rho. tr_tensor_flat_profile rho
         ==> rh_flex_price complex_ring (rh_triv_av complex_ring)
               (rh_price_height_profile_fee rho)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_flex_price; FIELD_COMPLEX_RING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_TRIV_AV; FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING];
    ASM_SIMP_TAC[RH_PRICE_HEIGHT_PROFILE_FEE_EQ_BOT; COMPLEX_RING_CLAUSES];
    ASM_SMT_TAC[rh_price_height_profile_fee; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY;
      RH_BOT_ADD; TR_TENSOR_FLAT_PROFILE_MUL; RH_LOG_BOT_MUL];
    REPEAT GEN_TAC THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; RH_TRIV_AV_APPLY] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RH_LOG_BOT_ZERO; RH_BOT_ADD; RH_PRICE_HEIGHT_PROFILE_FEE_EQ_BOT;
        COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    REWRITE_TAC[RH_LOG_BOT_ONE; RH_BOT_ADD_LID; rh_price_height_profile_fee] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_SMUL_LE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`;
                   `L:(real^2)layout`; `\x. c * (TT:idx->complex) x`;
                   `inv c:complex`] TR_TENSOR_FLAT_PROFILE_SMUL_LE) THEN
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_CONGR; COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV;
      COMPLEX_MUL_LID];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `tr_tensor_layout_fmt (M:(real^2)layout) = {}` THENL
     [ASM_REWRITE_TAC[rh_price_height_profile_fee; RH_BOT_LE]; ALL_TAC] THEN
    ASM_CASES_TAC `tr_tensor_layout_fmt (L:(real^2)layout) = {}` THENL
     [ASM_SMT_TAC[RH_PRICE_HEIGHT_PROFILE_FEE_EQ_BOT; RING_SUM_CLAUSES; COMPLEX_RING_CLAUSES;
       RH_BOT_LE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[rh_price_height_profile_fee] THEN
    MATCH_MP_TAC RH_LOG_BOT_MONO THEN
    ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_NONNEG] THEN
    MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_MONO THEN
    ASM_SMT_TAC[tr_tensor_layout_res]]);;

let RH_PRICE_HEIGHT_PROFILE_EXP_SCALE_BOT = prove
 (`!a x. &0 < a ==> rh_exp_bot (rh_scale_bot a x) = rh_exp_bot x rpow a`,
  REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:real option` (cases "option")) THEN
  ASM_SMT_TAC[rh_scale_bot; rh_exp_bot; rpow; REAL_EXP_POS_LT;
    LOG_EXP]);;

let RH_PRICE_HEIGHT_PROFILE_DIRECT_FEE = prove
 (`!rho s (L:(real^2)layout) (J:idx->bool) TT.
        tr_tensor_flat_profile rho /\ FINITE s /\ ~(s = {}) /\ FINITE J /\
        tr_tensor_layout_supp L SUBSET s /\
        rh_is_block complex_ring s L J TT
        ==> rh_price_height_profile_fee rho L
              (\x. ring_sum complex_ring J (\i. TT i x)) =
            rh_soft J (tr_tensor_flat_profile_overhead rho s)
                    (\i. rh_price_height_profile_fee rho L (TT i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_RING_SUM] THEN
  SUBGOAL_THEN `tr_tensor_flat_profile_block s L J (TT:idx->idx->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_is_block; tr_tensor_flat_profile_block; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
  ASM_CASES_TAC `tr_tensor_layout_fmt (L:(real^2)layout) = {}` THENL
   [ASM_SIMP_TAC[rh_price_height_profile_fee; RH_SOFT_BOT]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_PROFILE_OVERHEAD_NN) THEN
  ASM_REWRITE_TAC[REAL_LE_LT] THEN STRIP_TAC THENL
   [MATCH_MP_TAC RH_SCALE_BOT_INJECTIVE THEN
    EXISTS_TAC `inv(tr_tensor_flat_profile_overhead rho s)` THEN
    ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC RH_EXP_BOT_INJECTIVE THEN
    ASM_SIMP_TAC[RH_EXP_BOT_SOFT; REAL_LT_IMP_NZ; RH_PRICE_HEIGHT_PROFILE_EXP_SCALE_BOT;
      REAL_LT_INV_EQ; RH_PRICE_HEIGHT_PROFILE_EXP_FEE; TR_TENSOR_FLAT_PROFILE_DIRECT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[RH_SOFT_ZERO; GSYM RH_BOT_LE_ANTISYM] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `J:idx->bool = {}` THENL
     [ASM_SMT_TAC[RH_PRICE_HEIGHT_PROFILE_FEE_EQ_BOT; VSUM_CLAUSES; COMPLEX_VEC_0; RH_BOT_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `s:real^2->bool`;
                   `L:(real^2)layout`; `J:idx->bool`; `TT:idx->idx->complex`]
           TR_TENSOR_FLAT_PROFILE_SUM) THEN
    ASM_SMT_TAC[REAL_MUL_LZERO; RPOW_0; RH_BOT_LE_TRANS;
      rh_price_height_profile_fee; RH_LOG_BOT_MONO; TR_TENSOR_FLAT_PROFILE_NONNEG;
      RH_BOT_LE_SUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_DEFS_SUP_LE_LEMMA] THEN X_GEN_TAC `i:idx` THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[rh_price_height_profile_fee] THEN
  MATCH_MP_TAC RH_LOG_BOT_MONO THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_NONNEG] THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `L:(real^2)layout`; `L:(real^2)layout`;
                 `J:idx->bool`; `TT:idx->idx->complex`;
                 `(TT:idx->idx->complex) i`; `{i:idx}`; `\j:idx. (i:idx)`]
         TR_TENSOR_FLAT_PROFILE_BLOCK_EXTRACT) THEN
  ASM_SIMP_TAC[FINITE_SING; IN_SING; TR_TENSOR_LAYOUT_RES_REFL;
               COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_MONO; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY;
    TR_TENSOR_FLAT_PROFILE_SH_FMT_NE; FINITE_SING; TR_TENSOR_FLAT_PROFILE_MUL;
    TR_TENSOR_FLAT_PROFILE_SH_EQ_EXP; REAL_MUL_LZERO; RPOW_0]);;

let RH_PRICE_HEIGHT_PROFILE_COLD = prove
 (`!rho. tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho /\
         tr_period_relations_score_conic rho
         ==> rh_cold_price complex_ring (rh_price_height_profile_fee rho)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_cold_price; rh_price; RH_PRICE_HEIGHT_PROFILE_FLEX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_TIGHT_OVERHEAD; TR_TENSOR_FLAT_PROFILE_OVERHEAD_NN];
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_TIGHT_OVERHEAD; FINITE_SING;
      TR_TENSOR_FLAT_PROFILE_OVERHEAD_SUBSINGLETON; CARD_SING];
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_TIGHT_OVERHEAD; RH_PRICE_HEIGHT_PROFILE_DIRECT_FEE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\
        ~((TT:idx->complex) x = Cx(&0))` THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_PRICE_HEIGHT_PROFILE_FEE_EQ_BOT; TR_TENSOR_LAYOUT_REL_MAP; rh_scale_bot]] THEN
  ASM_SIMP_TAC[rh_scale_bot; option_INJ; RH_PRICE_HEIGHT_PROFILE_FEE_EQ_LOG;
    TR_TENSOR_LAYOUT_REL_MAP] THEN
  MP_TAC(BETA_RULE(ISPECL [`rho:(real^2)layout->(idx->complex)->real`;
                 `L:(real^2)layout`; `TT:idx->complex`;
                 `\x:real^2. x`; `a:real`]
         TR_PERIOD_RELATIONS_SCORE_CONIC_LOG_SMUL)) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_MAP_ID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_flat_profile_log;
               REAL_ARITH `&1 <= x ==> ~(x = &0)`; RH_PRICE_HEIGHT_PROFILE_FEE_EQ_LOG;
                 TR_TENSOR_LAYOUT_REL_MAP] THEN
  MP_TAC(SPEC `&2` LOG_POS_LT) THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `r1 = log(rho (tr_tensor_layout_map (L:(real^2)layout) (\x. a % x))
                 (TT:idx->complex))` THEN
  ABBREV_TAC `r0 = log(rho (L:(real^2)layout) (TT:idx->complex))` THEN
  CONV_TAC REAL_FIELD);;

let RH_PRICE_HEIGHT_PROFILE_TPOW_SFG = prove
 (`!Kc X TT n x.
        (!y. y IN X ==> TT y IN ring_carrier (subfield_generated complex_ring Kc)) /\
        x IN ixpow X n
        ==> tr_tensor_tpow (subfield_generated complex_ring Kc) TT n x =
            tr_tensor_tpow complex_ring TT n x`,
  REWRITE_TAC[TR_TENSOR_TPOW_APPLY; ixpow] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[I_THM; I_O_ID]
   (MATCH_MP RING_HOMOMORPHISM_PRODUCT
     (ISPECL [`complex_ring`; `Kc:complex->bool`]
             RING_HOMOMORPHISM_SUBFIELD_INCLUSION))) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; TR_BASIC_IXAPP_IN_IXPI]);;

let RH_PRICE_HEIGHT_PROFILE_TPOW_INTEGRAL = prove
 (`!(k:B ring) X TT n x.
        (!y. y IN X ==> TT y IN ring_carrier (ring_of_integers k)) /\
        x IN ixpow X n
        ==> tr_tensor_tpow k TT n x IN ring_carrier (ring_of_integers k)`,
  MATCH_ACCEPT_TAC RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_INTEGRAL);;

let RH_PRICE_HEIGHT_PROFILE_TP_UPPER = prove
 (`!rho Kc.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho
        ==> rh_cold_price_tp_upper (subfield_generated complex_ring Kc)
              (rh_price_height_profile_fee rho)`,
  ASM_SMT_TAC[rh_cold_price_tp_upper; rh_price_height_profile_fee; RH_BOT_LE; RH_LOG_BOT_ZERO;
    RH_LOG_BOT_OF_NE_ZERO; TR_TENSOR_FLAT_PROFILE_GOOD_TP; TR_TENSOR_FLAT_PROFILE_TIGHT_GOOD;
    rpow; TR_TENSOR_FLAT_PROFILE_NONNEG; LOG_MONO_LE; LOG_EXP]);;

let RH_PRICE_HEIGHT_PROFILE_ARCH_ONLY = prove
 (`!rho Kc.
        number_field (subfield_generated complex_ring Kc) /\
        tr_tensor_flat_profile rho /\
        tr_schanuel_thermal_price_height (subfield_generated complex_ring Kc) rho
        ==> rh_price_height_arch_only (subfield_generated complex_ring Kc)
              (rh_price_height_profile_fee rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_price_height_arch_only] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_PRICE_HEIGHT_PROFILE_SFG_OPS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->complex) x IN
            ring_carrier (subfield_generated complex_ring Kc)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(tr_tensor_layout_fmt (L:(real^2)layout) = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRICE_HEIGHT_PROFILE_FEE_EQ_LOG) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC
   `tr_schanuel_thermal_price_height (subfield_generated complex_ring Kc) rho` THEN
  REWRITE_TAC[tr_schanuel_thermal_price_height] THEN
  DISCH_THEN(MP_TAC o SPECL [`L:(real^2)layout`; `TT:idx->complex`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:idx` o check (fun th ->
      is_forall (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_of_integers")) (concl th))) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o
    SPECL [`\g:complex->complex. --(&1)`; `&0`; `&1`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[SUM_CONST; FINITE_COMPLEX_EMBEDDINGS; CARD_EQ_0; COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `E:idx->complex`
    (X_CHOOSE_THEN `Z:idx->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n)
        ==> tr_tensor_tpow complex_ring (TT:idx->complex) n x =
            tr_tensor_tpow (subfield_generated complex_ring Kc) TT n x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; RH_PRICE_HEIGHT_PROFILE_TPOW_SFG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC `E:idx->complex` THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_CONGR;
       COMPLEX_ADD_SUB;
       rh_flex_price_real; rh_bot_unbot; RH_EXP_BOT_LE_EXP_BOT; RH_PRICE_HEIGHT_PROFILE_EXP_FEE;
       rh_exp_bot; tr_schanuel_thermal_price_ice; lib_rlog; TR_TENSOR_FLAT_PROFILE_POW_FMT_NE];
      FIRST_X_ASSUM(MP_TAC o SPEC `\x:complex. norm((g:complex->complex) x)`) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[infinite_places; IN_IMAGE]; ALL_TAC] THEN
      REWRITE_TAC[RH_PRICE_ARCH_EU_MK; tr_schanuel_thermal_price_eu;
        REAL_ARITH `&n * --(&1) = --(&n)`]];
    ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_tpow complex_ring (TT:idx->complex) n` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT];
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_CONGR;
      COMPLEX_SUB_REFL; TR_TENSOR_FLAT_PROFILE_ZERO;
      REAL_EXP_POS_LE; TR_TENSOR_FLAT_PROFILE_POW_FMT_NE];
    REWRITE_TAC[tr_schanuel_thermal_price_dyadic_norm_bound] THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `1`] THEN
    REWRITE_TAC[ARITH; INT_NEG_0; int_of_num_th; REAL_NEG_0; RPOW_0;
                REAL_MUL_RZERO; REAL_EXP_0; REAL_LE_REFL] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_schanuel_tensor_height_two_zpow; INT_LE_REFL;
                NUM_OF_INT_OF_NUM; RING_POW_0; RING_OF_NUM_1] THEN
    SUBGOAL_THEN
     `tr_tensor_tpow complex_ring (TT:idx->complex) n x IN
      ring_carrier (ring_of_integers (subfield_generated complex_ring Kc))`
    (fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
       (REWRITE_RULE[SUBSET] RING_OF_INTEGERS_SUBSET) th)) THENL
     [ASM_SMT_TAC[RH_PRICE_HEIGHT_PROFILE_TPOW_INTEGRAL; TR_TENSOR_LAYOUT_REL_POW];
      SIMP_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM; RING_MUL_RID]]]);;
