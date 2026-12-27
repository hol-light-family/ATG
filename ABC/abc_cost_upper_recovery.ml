(* ========================================================================= *)
(* Residue upper price recovery from the finite price comparison (section 9  *)
(* of the abc paper, in the form of abc_cost_recovery). At a fixed high      *)
(* thermal parameter the product formula at the identity selects, at all     *)
(* but finitely many finite places, a sample whose value on the focus        *)
(* tensor approximates the cold price within 1; the samples give residue     *)
(* upper prices by ABC/abc_cost_upper_lift.ml.                               *)
(*                                                                           *)
(*   ABC_COST_RECOVERY_OF_PRODUCT_FORMULA_AT    the recovery, from the       *)
(*                                              product formula at the       *)
(*                                              identity                     *)
(*                                                                           *)
(* Encoding (that of ABC/abc_cost_upper_defs.ml and                          *)
(* Tensor/rh_price_product_formula.ml).                                      *)
(* - The number field is k:A ring with number_field k; the cold price is H   *)
(*   with rh_cold_price k H; the product formula at the identity is          *)
(*   rh_cold_price_product_formula_at k H k (\x. x); the recovery is         *)
(*   abc_cost_recovery k H.                                                  *)
(* - Only ABC_COST_RECOVERY_OF_PRODUCT_FORMULA_AT is used outside this       *)
(*   file. Lemmas, in which a statement about all but finitely many finite   *)
(*   places is the finiteness of the exceptional set of places:              *)
(*   ABC_COST_UPPER_RECOVERY_CLOSE (a sample within 1 of the cold price on   *)
(*   the tensor), ABC_COST_UPPER_RECOVERY_LOG_AV_LE (the absolute value of   *)
(*   a sample is small on the integers of its place) and                     *)
(*   ABC_COST_UPPER_RECOVERY_UNIT_ENTRY (a nonzero integral tensor has all   *)
(*   its entries in finitely many places only). The place of a reduction     *)
(*   red is its kernel (ABC_COST_UPPER_RECOVERY_KERNEL), and the thermal     *)
(*   parameter is t = max (w D) 1 times the degree of k over Q.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_upper_defs.ml";;
needs "ABC/abc_cost_upper_lift.ml";;
needs "Tensor/rh_price_basic.ml";;
needs "Tensor/rh_price_soft.ml";;
needs "Tensor/rh_price_sampling.ml";;
needs "Tensor/tr_arith_place_product.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_UPPER_RECOVERY_OI_SUBSET = prove
 (`!(k:A ring) x. x IN ring_carrier (ring_of_integers k)
                  ==> x IN ring_carrier k`,
  MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

let ABC_COST_UPPER_RECOVERY_UNIT_ENTRY = prove
 (`!(k:A ring) (L:(real^2)layout) (TT:idx->A).
        number_field k /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k))
        ==> FINITE {P | P IN tr_arith_fin_place k /\
                        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)) /\
                        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN P)}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\ ~((TT:idx->A) x = ring_0 k)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_EVENTUALLY_ONE; ABC_COST_UPPER_RECOVERY_OI_SUBSET;
      TR_ARITH_FIN_PLACE_ABV_EQ_ONE_IFF];
    ASM_REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY]]);;

let ABC_COST_UPPER_RECOVERY_CHOOSE = prove
 (`!s:B->bool. INFINITE s ==> !n. ?t. t SUBSET s /\ t HAS_SIZE n`,
  MESON_TAC[CHOOSE_SUBSET_STRONG; INFINITE]);;

let ABC_COST_UPPER_RECOVERY_SAMPLE_FLEX = prove
 (`!(a:A ring) H (k:B ring) i t P av (pr:plane_price).
        rh_cold_price_sample a H k i t P av pr ==> rh_flex_price a av pr`,
  ASM_SMT_TAC[rh_cold_price_sample; rh_plane_price; RH_PRICE_FLEX_PRICE]);;

let ABC_COST_UPPER_RECOVERY_LOG_AV_LE = prove
 (`!(k:A ring) (H:plane_price) (t:real) (P:A->bool)
    (av:A->real) (pr:plane_price) (w:real) (D:num) (x:A).
        number_field k /\ P IN tr_arith_fin_place k /\
        rh_cold_price_sample k H k (\x. x) t P av pr /\ &0 < t /\
        w * &D * &(tr_arith_fin_place_e k P) <= t /\
        x IN ring_carrier (ring_of_integers k) /\ x IN P
        ==> rh_bot_le (rh_log_bot (av x))
              (SOME(--(w * lib_rlog(&(tr_arith_fin_place_res_prime k P EXP D)))))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_cold_price_sample]) THEN
  SUBGOAL_THEN `x IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(av:A->real) x = tr_arith_fin_place_abv k P x rpow t` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ABV_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `1`] TR_ARITH_FIN_PLACE_MEM_POW_IFF) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ideal_pow (ring_of_integers (k:A ring)) P 1 = P` SUBST1_TAC THENL
   [MATCH_MP_TAC IDEAL_POW_1 THEN MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ONE_LT_STEP) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_STEP_POW_E) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_RES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC) THEN
  (ABBREV_TAC `a = tr_arith_fin_place_abv (k:A ring) P x` THEN
  ABBREV_TAC `st = tr_arith_fin_place_step (k:A ring) P` THEN
  ABBREV_TAC `e = tr_arith_fin_place_e (k:A ring) P` THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:A ring) P` THEN
  ASM_CASES_TAC `a = &0` THENL
   [ASM_REWRITE_TAC[RPOW_ZERO] THEN COND_CASES_TAC THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[rh_log_bot; RH_BOT_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_log_bot; RPOW_POS_LT; REAL_LT_IMP_NZ; RH_BOT_LE;
               REAL_ARITH `&0 < x ==> abs x = x`; LOG_RPOW] THEN
  SUBGOAL_THEN `lib_rlog (&(p EXP D)) = &D * (&e * log st)` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_POW; LIB_RLOG_POS; REAL_POW_LT; LOG_POW];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `t * --(log st)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; LOG_INV; LOG_MONO_LE_IMP];
    SUBGOAL_THEN `&0 < log st` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(w * D * e) * l <= t * l ==> t * --l <= --(w * (D * (e * l)))`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]));;

let ABC_COST_UPPER_RECOVERY_CLOSE = prove
 (`!(k:A ring) (H:plane_price) (L:(real^2)layout)
    (TT:idx->A) (t:real).
        number_field k /\ rh_cold_price k H /\
        rh_cold_price_product_formula_at k H k (\x. x) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        &0 < t
        ==> FINITE {P | P IN tr_arith_fin_place k /\
                        ~(?av pr. rh_cold_price_sample k H k (\x. x) t P av pr /\
                                  rh_bot_le (H L TT)
                                    (rh_bot_add (pr L TT) (SOME(&1))))}`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ASM_CASES_TAC
   `?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\ ~((TT:idx->A) x = ring_0 k)`
  THENL
   [ALL_TAC;
    SUBGOAL_THEN `(H:plane_price) L TT = NONE` ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; ABC_COST_UPPER_RECOVERY_OI_SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[FINITE_EMPTY] `(s:(A->bool)->bool) = {} ==> FINITE s`) THEN
    ASM_SMT_TAC[RH_BOT_LE; RH_COLD_PRICE_PRODUCT_FORMULA_AT_SAMPLE_NONEMPTY]]) THEN
  (MATCH_MP_TAC(MESON[INFINITE]
    `(INFINITE (s:(A->bool)->bool) ==> F) ==> FINITE s`) THEN
  DISCH_TAC THEN
  ABBREV_TAC `deg = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN `&0 < inv(&deg)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ; NUMBER_FIELD_DEGREE_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `(t * rh_price_arch (k:A ring) (tr_tensor_layout_fmt (L:(real^2)layout)) TT) /
               inv(&deg)` REAL_ARCH_LT) THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o MATCH_MP ABC_COST_UPPER_RECOVERY_CHOOSE) THEN
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:(A->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bad" o REWRITE_RULE[SUBSET; IN_ELIM_THM])
                    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`L:(real^2)layout`; `TT:idx->A`] o
    GEN_REWRITE_RULE I [rh_cold_price_product_formula_at]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`s0:(A->bool)->bool`; `t:real`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN(X_CHOOSE_THEN `avs:(A->bool)->A->real`
   (X_CHOOSE_THEN `prs:(A->bool)->plane_price` STRIP_ASSUME_TAC))) THEN
  (SUBGOAL_THEN
   `!P. P IN s0
        ==> tr_arith_place_weight (k:A ring) (INR P) *
            (rh_flex_price_real
               ((prs:(A->bool)->plane_price) P) L TT -
             rh_flex_price_real (H:plane_price) L TT)
            <= --inv(&deg)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "bad" (MP_TAC o C MP (ASSUME `(P:A->bool) IN s0`) o SPEC `P:A->bool`) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPECL [`(avs:(A->bool)->A->real) P`;
                       `(prs:(A->bool)->plane_price) P`])) THEN
    SUBGOAL_THEN `rh_cold_price_sample (k:A ring) H k (\x. x) t P
                    ((avs:(A->bool)->A->real) P)
                    ((prs:(A->bool)->plane_price) P)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_COST_UPPER_RECOVERY_SAMPLE_FLEX) THEN
    MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`; `H:plane_price`;
                   `L:(real^2)layout`; `TT:idx->A`] RH_FLEX_PRICE_VAL_EQ_REAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_COST_UPPER_RECOVERY_OI_SUBSET]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(avs:(A->bool)->A->real) P`;
                   `(prs:(A->bool)->plane_price) P`;
                   `L:(real^2)layout`; `TT:idx->A`] RH_FLEX_PRICE_VAL_EQ_REAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_COST_UPPER_RECOVERY_OI_SUBSET]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RH_BOT_ADD; RH_BOT_LE; REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `INR P:(A->real)+(A->bool)`]
      TR_ARITH_PLACE_INV_FINRANK_LE_WEIGHT) THEN
    MP_TAC(ISPECL [`k:A ring`; `INR P:(A->real)+(A->bool)`]
      TR_ARITH_PLACE_WEIGHT_POS) THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_PLACE_EQ] THEN REPEAT DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `tr_arith_place_weight (k:A ring) (INR P) * --(&1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum s0 (\P. tr_arith_place_weight (k:A ring) (INR P) *
                (rh_flex_price_real
                   ((prs:(A->bool)->plane_price) P) L TT -
                 rh_flex_price_real (H:plane_price) L TT))
    <= &m * --inv(&deg)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_LE; SUM_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t * rh_price_arch (k:A ring) (tr_tensor_layout_fmt (L:(real^2)layout)) TT <
    &m * inv(&deg)`
  MP_TAC THENL [ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC));;

let ABC_COST_UPPER_RECOVERY_KERNEL = prove
 (`!(k:A ring) p (red:A->int).
        number_field k /\ prime p /\
        ring_homomorphism (ring_of_integers k,integer_mod_ring p) red
        ==> ring_kernel (ring_of_integers k,integer_mod_ring p) red IN
            tr_arith_fin_place k /\
            tr_arith_fin_place_res_prime k
              (ring_kernel (ring_of_integers k,integer_mod_ring p) red) = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (k:A ring) p IN
    ring_kernel (ring_of_integers k,integer_mod_ring p) red`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM;
      INTEGER_MOD_RING_CLAUSES; INT_REM_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel (ring_of_integers (k:A ring),integer_mod_ring p) red IN
    tr_arith_fin_place k`
  ASSUME_TAC THENL
   [REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN ASM_SMT_TAC[PRIME_IDEAL_RING_KERNEL;
     INTEGRAL_DOMAIN_INTEGER_MOD_RING; TR_ARITH_RING_OF_NUM_NONZERO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_PRIME_MEM_IFF]);;

let ABC_COST_UPPER_RECOVERY_SURJ = prove
 (`!(k:A ring) p (red:A->int).
        ~(p = 0) /\
        ring_homomorphism (ring_of_integers k,integer_mod_ring p) red
        ==> !y. y IN ring_carrier (integer_mod_ring p)
                ==> ?x. x IN ring_carrier (ring_of_integers k) /\ red x = y`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_of_num (ring_of_integers (k:A ring)) (num_of_int y)` THEN
  ASM_SMT_TAC[RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM; INTEGER_MOD_RING_OF_NUM;
    IN_INTEGER_MOD_RING_CARRIER; INT_REM_LT]);;

let ABC_COST_RECOVERY_OF_PRODUCT_FORMULA_AT = prove
 (`!(k:A ring) (H:plane_price).
        number_field k /\ rh_cold_price k H /\
        rh_cold_price_product_formula_at k H k (\x. x)
        ==> abc_cost_recovery k H`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[abc_cost_recovery] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  ABBREV_TAC `deg = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `t = max (w * &D) (&1) * &deg` THEN
  SUBGOAL_THEN `1 <= deg` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_COST_UPPER_RECOVERY_CLOSE) THEN
  MP_TAC(SPEC_ALL ABC_COST_UPPER_RECOVERY_UNIT_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
    MP_TAC(MATCH_MP (ISPEC `tr_arith_fin_place_res_prime (k:A ring)` FINITE_IMAGE)
            (MATCH_MP FINITE_UNION_IMP (CONJ th1 th2))))) THEN
  REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE; IN_UNION; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN EXISTS_TAC `SUC N0` THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN X_GEN_TAC `red:A->int` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_COST_UPPER_RECOVERY_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = ring_kernel (ring_of_integers (k:A ring),integer_mod_ring p) red` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN P <=> x IN ring_carrier (ring_of_integers (k:A ring)) /\
                   (red:A->int) x = ring_0 (integer_mod_ring p)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM]; ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((p:num) <= N0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `av:A->real` (X_CHOOSE_THEN `pr:plane_price` STRIP_ASSUME_TAC))
    (LABEL_TAC "nz"))) THEN
  (MATCH_MP_TAC ABC_COST_LIFT_EXISTS_RECOVERS THEN
  MAP_EVERY EXISTS_TAC
   [`t:real`; `P:A->bool`; `av:A->real`; `pr:plane_price`] THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_COST_UPPER_RECOVERY_SURJ];
    ASM_SMT_TAC[rh_cold_price_sample; ABC_COST_UPPER_RECOVERY_OI_SUBSET;
      TR_ARITH_FIN_PLACE_ABV_EQ_ONE_IFF; RPOW_ONE];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL ABC_COST_UPPER_RECOVERY_LOG_AV_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `tr_arith_fin_place_e (k:A ring) P <= deg` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `INR P:(A->real)+(A->bool)`]
        TR_ARITH_PLACE_DEG_LE_FINRANK) THEN
      ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_PLACE_EQ; TR_ARITH_PLACE_DEG_FIN;
                   tr_arith_fin_place_deg] THEN
      MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_F_POS) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `tr_arith_fin_place_e (k:A ring) P * tr_arith_fin_place_f k P` THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = n * 1`] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "t" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `max (w * &D) (&1) * &(tr_arith_fin_place_e (k:A ring) P)` THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL];
    ASM_SMT_TAC[]]));;
