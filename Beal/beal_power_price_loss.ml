(* ========================================================================= *)
(* The penalties are payable: along a zoom of a valid Gauss system the drop  *)
(* of the cold price of the trial of a rig under the penalty weights         *)
(* (charges) is at most eps times the sum of the masses times the loss rate. *)
(* The proof removes the penalties sensor by sensor (BEAL_PP_TELESCOPE) and  *)
(* applies the penalty bound (BEAL_DEG_PENALTY_THEORY_BOUND of               *)
(* Beal/beal_degree_penalty.ml) to each sensor in the cold laboratories of   *)
(* the zoom.                                                                 *)
(*                                                                           *)
(*   BEAL_PP_TELESCOPE             remove the entries of a family sensor by  *)
(*                                 sensor                                    *)
(*   BEAL_PP_RIG_ABSORB            the body of a rig absorbs a tap at the    *)
(*                                 site beal_cone_up (&0)                    *)
(*   beal_pp_rig_rest S iota R p e z s a                                     *)
(*                                 the body of the rig without the sensor s  *)
(*   BEAL_PP_RIG_REST              the rest is a body over p on X            *)
(*   BEAL_PP_RIG_SEP_REST          the rest is separated                     *)
(*   BEAL_PP_RIG_RESTORE           the rest plus the leg of the sensor s is  *)
(*                                 the body of the rig                       *)
(*   BEAL_PP_LOSS                  the loss of the penalties in a family of  *)
(*                                 local models                              *)
(*   BEAL_PP_PRICE_CHARGE          along a zoom the cold price of the trial  *)
(*                                 is the charge of the rig in the cold      *)
(*                                 laboratories                              *)
(*   BEAL_PP_PAYABLE               payability along a zoom                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Rigs, their bodies and charges: Beal/beal_power_price_cost.ml;          *)
(*   beal_pp_frozen, beal_pp_payable, systems P and zooms Z:                 *)
(*   Beal/beal_power_price_zoom.ml.                                          *)
(* - Asymptotic quantities are representatives (Beal/beal_asymptotic.ml): a  *)
(*   constant a is \j. a, the operations are at the indices, = is            *)
(*   beal_asym_eq and <= is beal_asym_le.                                    *)
(* - beal_pp_rig_rest is the body of the rig over the sensors S DELETE s:    *)
(*   beal_pp_rig_rest S iota R p e z s a = beal_pp_rig_body (S DELETE s)     *)
(*   iota R p e z a.                                                         *)
(* - BEAL_PP_TELESCOPE: the index type is the type variable J with the       *)
(*   ultrafilter u:(J)net, the values are in a type Y with an element y0, P  *)
(*   is a function of the families J->idx->Y with values representatives     *)
(*   J->real, g s is a representative. A family is a function f:J->idx->Y    *)
(*   whose values on S matter; since P is an ARBITRARY function, the         *)
(*   conclusion has the family that is f on S and y0 outside. The            *)
(*   hypothesis quantifies over all a, b with b j t = a j t for ALL codes t  *)
(*   different from s (the proof by induction on S needs exactly this).      *)
(*   BEAL_PP_LOSS removes the truncation by BEAL_PP_RIG_CHARGE_CONGR.        *)
(* - BEAL_PP_LOSS: a family of local models is L:J->beal_lm with             *)
(*   !j. beal_lm_local_model p (L j) (as in Beal/beal_degree_penalty.ml;     *)
(*   characteristic 0 is part of it), with the prices beal_lm_pm (L j) and   *)
(*   the rate beal_deg_rate p u L b; e is a homomorphism into the ring of    *)
(*   every L j; the sectors are si:idx->beal_sector; the heights             *)
(*   beal_pp_rig_top (R j) s = H s are an equation on S; the variables z     *)
(*   are typed in the ring of L j on S and iota s.                           *)
(* - BEAL_PP_PAYABLE: ring_char ka = 0 and algebraically_closed_field ka     *)
(*   make the cold laboratories of the zoom scaled models                    *)
(*   (BEAL_GAUSS_ZOOM_COLD_LAB of Beal/beal_gauss_local_model.ml); a finite  *)
(*   place is v IN tr_arith_fin_place k.                                     *)
(* - BEAL_PP_LOSS and BEAL_PP_PAYABLE rest on the penalty bound: the file    *)
(*   needs Beal/beal_degree_penalty.ml (BEAL_DEG_PENALTY_THEORY_BOUND).      *)
(* - BEAL_PP_RIG_RESTORE: the hypothesis on a and b is for the sensors       *)
(*   t IN S.                                                                 *)
(* - The hypotheses on H, a, m, Q are for the sensors s IN S.                *)
(* Inputs: Beal/beal_power_price_zoom.ml (through it the files               *)
(* Beal/beal_power_price_*.ml that it needs),                                *)
(* Beal/beal_scaled_model_rate.ml (BEAL_SM_RATE), Beal/beal_gauss_calm.ml,   *)
(* Beal/beal_gauss_local_model.ml (BEAL_GAUSS_ZOOM_COLD_LAB,                 *)
(* BEAL_GAUSS_ZOOM_COLD_LAB_PRICE), and for the penalty bound                *)
(* Beal/beal_degree_penalty.ml.                                              *)
(* Lemma: BEAL_PP_RIG_SITE_BODY. The proofs                                  *)
(* use BEAL_PP_BODY_VIEW_ABSORB of Beal/beal_power_price_cost.ml and         *)
(* BEAL_PP_COLD_PRICE_LAB, BEAL_PP_ASYM_ADD2_TAC of                          *)
(* Beal/beal_power_price_zoom.ml.                                            *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_power_price_zoom.ml";;
needs "Beal/beal_scaled_model_rate.ml";;
needs "Beal/beal_gauss_calm.ml";;
needs "Beal/beal_gauss_local_model.ml";;
needs "Beal/beal_degree_penalty.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Remove the entries of a family sensor by sensor *)
let BEAL_PP_TELESCOPE = prove
 (`!(u:(J)net) S (y0:Y) P (f:J->idx->Y) g.
        lib_ultrafilter u /\ FINITE S /\
        (!s a b. s IN S /\ (!j. a j s = y0) /\ (!j. b j s = f j s) /\
                 (!j t. ~(t = s) ==> b j t = a j t)
                 ==> beal_asym_le u (P a) (\j. P b j + g s j))
        ==> beal_asym_le u
              (\j. P (\i (s:idx). y0) j -
                   P (\i s. if s IN S then f i s else y0) j)
              (\j. sum S (\s. g s j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!ts. FINITE ts
        ==> ts SUBSET S
            ==> beal_asym_le (u:(J)net)
                  ((P:(J->idx->Y)->J->real) (\i (s:idx). y0))
                  (\j. P (\i s. if s IN ts then f i s else y0) j +
                       sum ts (\s. (g:idx->J->real) s j))`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; REAL_ADD_RID; ETA_AX;
                  BEAL_ASYM_LE_REFL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:idx`; `ts:idx->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`s:idx`; `\(i:J) (t:idx). if t IN ts then (f:J->idx->Y) i t else y0`;
      `\(i:J) (t:idx). if t IN s INSERT ts then (f:J->idx->Y) i t else y0`]) THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES] THEN
    TRANS_TAC BEAL_ASYM_LE_TRANS `\j:J. (P:(J->idx->Y)->J->real) (\i s. if s IN ts then
      f i s else y0) j + sum ts (\s:idx. (g:idx->J->real) s j)` THEN
    ASM_REWRITE_TAC[REAL_ADD_ASSOC] THEN
    BEAL_PP_ASYM_ADD2_TAC THEN
    ASM_REWRITE_TAC[ETA_AX; BEAL_ASYM_LE_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_asym_le; EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* The body of a rig without one sensor.                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PP_RIG_SITE_BODY = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z s g h.
        beal_pp_rig ka X S iota R /\ FINITE X /\ beal_cone_price_model p
        ==> beal_cone_body p X
              (beal_cone_leg_at_site p X (beal_pp_rig_leg iota R p e z s g) h)`,
  ASM_SMT_TAC[BEAL_CONE_LEG_AT_SITE; BEAL_PP_RIG_LEG]);;

let BEAL_PP_RIG_ABSORB = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z a
    (f:idx->B).
        field ka /\ beal_pp_rig ka X S iota R /\ FINITE X /\ FINITE S /\
        beal_cone_price_model p
        ==> beal_cone_body_add p X (beal_pp_rig_body S iota R p e z a)
              (beal_cone_body_tap p X (beal_cone_up (&0)) f) =
            beal_pp_rig_body S iota R p e z a`,
  ASM_SMT_TAC[beal_pp_rig_body; BEAL_PP_RIG_CARRIER; BEAL_PP_RIG_TAP;
    BEAL_CONE_SEPARATION_ADD_RCOMM; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_SUM; BEAL_PP_RIG_SITE_BODY; BEAL_PP_BODY_VIEW_ABSORB;
    BEAL_CONE_UP_ZERO; BEAL_PP_RIG_TAP_ZERO; rh_view_has]);;

(* The body of the rig without the sensor s *)
let beal_pp_rig_rest = new_definition
 `beal_pp_rig_rest (S:idx->bool) (iota:idx->idx->bool) (R:beal_prig)
                   (p:beal_pmb) (e:A->B) (z:idx->idx->B) (s:idx)
                   (a:idx->num->real) =
    beal_pp_rig_body (S DELETE s) iota R p e z a`;;

(* The rest is a body over p on X *)
let BEAL_PP_RIG_REST = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z s a.
        beal_pp_rig ka X S iota R /\ FINITE X /\ FINITE S /\
        beal_cone_price_model p
        ==> beal_cone_body p X (beal_pp_rig_rest S iota R p e z s a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_rig_rest] THEN
  ASM_SMT_TAC[BEAL_PP_RIG_BODY; FINITE_DELETE; beal_pp_rig]);;

(* The rest is separated *)
let BEAL_PP_RIG_SEP_REST = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z s a.
        beal_pp_rig ka X S iota R /\ FINITE X /\ FINITE S /\
        beal_cone_price_model p
        ==> beal_cone_body_sep p X (beal_pp_rig_rest S iota R p e z s a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_rig_rest] THEN
  ASM_SMT_TAC[BEAL_PP_RIG_SEP_BODY; FINITE_DELETE; beal_pp_rig]);;

let BEAL_PP_RIG_RESTORE = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z s a b H g.
        field ka /\ beal_pp_rig ka X S iota R /\ FINITE X /\ FINITE S /\
        beal_cone_price_model p /\ s IN S /\
        (!t. t IN S /\ ~(t = s) ==> b t = a t) /\
        beal_pp_rig_top R s = H /\ b s = g
        ==> beal_cone_body_add p X (beal_pp_rig_rest S iota R p e z s a)
              (beal_cone_leg_at_site p X
                 (beal_cone_leg_series p X
                    (beal_pp_rig_signal (beal_cone_pm_ring p) iota R e z s) g)
                 (beal_cone_up H)) =
            beal_pp_rig_body S iota R p e z b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_rig_rest; beal_pp_rig_body] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PP_RIG_TAP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_cone_body_sum (p:beal_pmb) X S
      (\s. beal_cone_leg_at_site p X
             (beal_pp_rig_leg iota (R:beal_prig) p (e:A->B) z s (b s))
             (beal_cone_up (beal_pp_rig_top R s))) =
    beal_cone_body_add p X
      (beal_cone_leg_at_site p X
         (beal_cone_leg_series p X
            (beal_pp_rig_signal (beal_cone_pm_ring p) iota R e z s) g)
         (beal_cone_up H))
      (beal_cone_body_sum p X (S DELETE s)
         (\s. beal_cone_leg_at_site p X
                (beal_pp_rig_leg iota R p e z s (a s))
                (beal_cone_up (beal_pp_rig_top R s))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `S = (s:idx) INSERT (S DELETE s)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`p:beal_pmb`; `X:idx->bool`; `(S:idx->bool) DELETE s`;
      `\s. beal_cone_leg_at_site (p:beal_pmb) X
             (beal_pp_rig_leg iota (R:beal_prig) p (e:A->B) z s (b s))
             (beal_cone_up (beal_pp_rig_top R s))`; `s:idx`]
     (CONJUNCT2 BEAL_CONE_BODY_SUM_CLAUSES)) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; BEAL_PP_RIG_SITE_BODY] THEN
    DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
     [ASM_SIMP_TAC[beal_pp_rig_leg];
      ASM_SMT_TAC[beal_cone_body_sum; beal_cone_body_monoid; BEAL_CONE_CSUM_EQ;
        BEAL_CONE_BODY_MONOID]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_SUM;
    FINITE_DELETE; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_SERIES; BEAL_PP_RIG_SIGNAL;
    BEAL_CONE_BODY_ADD_SYM; BEAL_PP_RIG_SITE_BODY]);;

(* ------------------------------------------------------------------------- *)
(* The loss of the penalties in a family of local models (uses the penalty   *)
(* bound).                                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PP_LOSS = prove
 (`!(ka:A ring) p (u:(J)net) (L:J->beal_lm) b (X:J->idx->bool) S iota
    (R:J->beal_prig) si H a m e (z:J->idx->idx->B) alpha eps.
        field ka /\ lib_ultrafilter u /\
        (!j. beal_lm_local_model p (L j)) /\ (!j. &0 < b j) /\
        beal_deg_rate p u L b /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!j. beal_pp_rig ka (X j) S iota (R j) /\
             FINITE (X j) /\ ~(X j = {})) /\
        (!j. beal_pp_rig_typed S iota (R j) si) /\
        (!s. s IN S ==> &0 < H s) /\
        (!j s. s IN S ==> beal_pp_rig_top (R j) s = H s) /\
        (!s. s IN S ==> &0 < a s) /\ (!s. s IN S ==> &0 < m s) /\
        (!s. s IN S ==> H s * beal_cone_sector_mass (si s) / a s = m s) /\
        (!j. ring_homomorphism (ka,beal_cone_pm_ring (beal_lm_pm (L j))) e) /\
        (!j s i. s IN S /\ i IN iota s
                 ==> z j s i IN
                     ring_carrier (beal_cone_pm_ring (beal_lm_pm (L j))) /\
                     beal_cone_pm_av (beal_lm_pm (L j)) (z j s i) <
                     exp(--(a s / b j))) /\
        &0 < eps
        ==> beal_asym_le u
              (\j. beal_pp_rig_charge S iota (R j) (beal_lm_pm (L j)) e (z j)
                     (\s (n:num). &0) -
                   beal_pp_rig_charge S iota (R j) (beal_lm_pm (L j)) e (z j)
                     (beal_pp_charges m alpha (b j) eps))
              (\j. eps * sum S (\s. m s * beal_pp_loss_rate alpha))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:J. beal_cone_price_model (beal_lm_pm ((L:J->beal_lm) j))`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_LM_PM]; ALL_TAC] THEN
  SUBGOAL_THEN `!j:J. beal_pp_rig_carrier ((R:J->beal_prig) j) = X j`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_PP_RIG_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(J)net`; `S:idx->bool`; `\n:num. &0`;
    `\(ff:J->idx->num->real) (j:J).
        beal_pp_rig_charge S iota ((R:J->beal_prig) j)
          (beal_lm_pm ((L:J->beal_lm) j)) (e:A->B) (z j) (ff j)`;
    `\(j:J) (s:idx). beal_pp_charges m alpha (b j) eps s`;
    `\(s:idx) (j:J). eps * (m s * beal_pp_loss_rate alpha)`]
   BEAL_PP_TELESCOPE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
       [`s:idx`; `fa:J->idx->num->real`; `fb:J->idx->num->real`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`p:num`; `u:(J)net`; `L:J->beal_lm`; `b:J->real`; `X:J->idx->bool`;
        `\j:J. beal_pp_rig_env ((R:J->beal_prig) j)`;
        `\j:J. beal_pp_rig_rest S iota ((R:J->beal_prig) j)
                 (beal_lm_pm ((L:J->beal_lm) j)) (e:A->B) (z j) s (fa j)`;
        `(si:idx->beal_sector) s`;
        `\j:J. beal_pp_rig_signal
                 (beal_cone_pm_ring (beal_lm_pm ((L:J->beal_lm) j))) iota
                 ((R:J->beal_prig) j) (e:A->B) (z j) s`;
        `&0`; `(H:idx->real) s`; `(a:idx->real) s`;
        `\j:J. beal_pp_charges m alpha (b j) eps s`;
        `\x:real#real. eps * beal_pp_g (m (s:idx) * exp(-- &2 * alpha)) x`]
       BEAL_DEG_PENALTY_THEORY_BOUND) THEN
      ASM_SIMP_TAC[REAL_SUB_RZERO; BEAL_PP_RIG_SIGNAL] THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
           [ASM_SMT_TAC[BEAL_PP_RIG_ENV];
            X_GEN_TAC `j:J` THEN ASM_SIMP_TAC[BEAL_PP_RIG_REST];
            X_GEN_TAC `e':real` THEN DISCH_TAC THEN
              MP_TAC(ISPECL [`(m:idx->real) s * exp(-- &2 * alpha)`; `(m:idx->real) s`]
                BEAL_PP_G_CONTINUOUS_AT) THEN
              ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e' / eps`) THEN
              ASM_SIMP_TAC[REAL_LT_DIV] THEN MATCH_MP_TAC MONO_EXISTS THEN
              ASM_SMT_TAC[REAL_SUB_LDISTRIB; REAL_ABS_MUL; REAL_LT_RDIV_EQ];
            MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `j:J` THEN
              REWRITE_TAC[BEAL_PP_CHARGES_ZERO] THEN REPEAT CONJ_TAC THENL
               [ASM_SIMP_TAC[BEAL_PP_RIG_SEP_REST];
                ASM_SIMP_TAC[BEAL_PP_RIG_SIGNAL_TYPED];
                ASM_SMT_TAC[BEAL_PP_RIG_AV_SIGNAL_LT; REAL_EXP_POS_LT];
                ASM_SIMP_TAC[BEAL_PP_CHARGES_MONO; REAL_LT_IMP_LE];
                ALL_TAC] THEN
            MAP_EVERY X_GEN_TAC [`n:num`; `d:num`] THEN DISCH_TAC THEN
              REWRITE_TAC[beal_pp_charges; BEAL_WC_EXPECT_LMUL] THEN
              MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE;
                BEAL_PP_EXPECT_PEN_LE; REAL_LT_MUL; REAL_EXP_POS_LT; LT_NZ]];
        MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN ASM_SMT_TAC[beal_pp_rig_charge;
          BEAL_PP_RIG_RESTORE; BEAL_PP_RIG_ABSORB; BEAL_PP_G_LIMIT;
          beal_pp_loss_rate]];
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:J` THEN AP_TERM_TAC THEN
      MATCH_MP_TAC BEAL_PP_RIG_CHARGE_CONGR THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUM_LMUL]]]);;

(* ------------------------------------------------------------------------- *)
(* Payability along a zoom.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PP_PRICE_CHARGE = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) Q v (f:num->idx->num->real).
        beal_gauss_system k ka e P /\ beal_gauss_zoom k P Z /\
        beal_gauss_system_valid k ka e P /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        v IN tr_arith_fin_place k /\
        (!(n:num) s. s IN S ==> f n s 0 = &0)
        ==> beal_asym_eq (beal_gauss_zoom_u Z)
              (\j. beal_gauss_system_cold_price ka
                     (beal_pp_var (X (beal_gauss_zoom_b Z j)) S iota) P
                     (beal_pp_rig_trial ka S iota (R (beal_gauss_zoom_b Z j)))
                     (beal_pp_extend (beal_pp_wt Q (&(beal_gauss_zoom_b Z j)))
                                     (f (beal_gauss_zoom_b Z j))))
              (\j. beal_pp_rig_charge S iota (R (beal_gauss_zoom_b Z j))
                     (beal_gauss_system_lab P v (beal_gauss_zoom_t Z j)
                        (beal_gauss_zoom_cold Z v j))
                     (beal_gauss_arena_emb (beal_gauss_system_arena P))
                     (beal_pp_vars (X (beal_gauss_zoom_b Z j)) S iota
                        (beal_gauss_system_arena P)
                        (beal_pp_wt Q (&(beal_gauss_zoom_b Z j))))
                     (f (beal_gauss_zoom_b Z j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`; `Z:beal_gzoom`;
    `X:num->idx->bool`; `S:idx->bool`; `iota:idx->idx->bool`;
    `R:num->beal_prig`; `v:K->bool`;
    `\n:num. beal_pp_extend (beal_pp_wt Q (&n))
               ((f:num->idx->num->real) n)`]
   BEAL_PP_COLD_PRICE_LAB) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_COLD; BEAL_GAUSS_SYSTEM_LAB;
    BEAL_GAUSS_SYSTEM_GENERIC_LAB; BEAL_GAUSS_SYSTEM_ARENA; BEAL_PP_RIG_PRICE_EQ]);;

(* Uses the penalty bound *)
let BEAL_PP_PAYABLE = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) Q v si H a m.
        beal_gauss_system k ka e P /\ beal_gauss_zoom k P Z /\
        beal_gauss_system_valid k ka e P /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        v IN tr_arith_fin_place k /\
        (!n:num. beal_pp_rig_typed S iota (R n) si) /\
        (!s. s IN S ==> &0 < H s) /\
        (!(n:num) s. s IN S ==> beal_pp_rig_top (R n) s = H s) /\
        (!s. s IN S ==> &0 < a s) /\ (!s. s IN S ==> &0 < m s) /\
        (!s. s IN S ==> H s * beal_cone_sector_mass (si s) / a s = m s) /\
        (!s i. s IN S /\ i IN iota s ==> a s < Q s i)
        ==> beal_pp_payable ka S iota P Z R Q m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_payable] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n:num. beal_pp_rig_carrier ((R:num->beal_prig) n) = X n`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_PP_RIG_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pp_rig_drop; BEAL_PP_RIG_COLD_EQ] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`; `Z:beal_gzoom`;
    `X:num->idx->bool`; `S:idx->bool`; `iota:idx->idx->bool`;
    `R:num->beal_prig`; `Q:idx->idx->real`; `v:K->bool`;
    `\(n':num) (s:idx) (n:num). &0`] BEAL_PP_PRICE_CHARGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pc0") THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`; `Z:beal_gzoom`;
    `X:num->idx->bool`; `S:idx->bool`; `iota:idx->idx->bool`;
    `R:num->beal_prig`; `Q:idx->idx->real`; `v:K->bool`;
    `\n:num. beal_pp_charges m alpha (&n) eps`] BEAL_PP_PRICE_CHARGE) THEN
  ASM_REWRITE_TAC[BEAL_PP_CHARGES_ZERO] THEN
  DISCH_THEN(LABEL_TAC "pcf") THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`; `Z:beal_gzoom`;
    `v:K->bool`] BEAL_GAUSS_ZOOM_COLD_LAB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_RATE) THEN
  ASM_SIMP_TAC[beal_gauss_zoom_cold_lab; BEAL_SM_OF_PRICES_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
    `beal_gauss_zoom_u (Z:beal_gzoom)`;
    `beal_sm_lab (beal_gauss_zoom_cold_lab (k:K ring) (e:K->A) (P:beal_gsys)
                    (Z:beal_gzoom) v)`;
    `\j:J. &(beal_gauss_zoom_b (Z:beal_gzoom) j)`;
    `\j:J. (X:num->idx->bool) (beal_gauss_zoom_b (Z:beal_gzoom) j)`;
    `S:idx->bool`; `iota:idx->idx->bool`;
    `\j:J. (R:num->beal_prig) (beal_gauss_zoom_b (Z:beal_gzoom) j)`;
    `si:idx->beal_sector`; `H:idx->real`; `a:idx->real`; `m:idx->real`;
    `beal_gauss_arena_emb (beal_gauss_system_arena (P:beal_gsys))`;
    `\j:J. beal_pp_vars (X (beal_gauss_zoom_b (Z:beal_gzoom) j)) S iota
             (beal_gauss_system_arena (P:beal_gsys))
             (beal_pp_wt Q (&(beal_gauss_zoom_b Z j)))`;
    `alpha:real`; `eps:real`] BEAL_PP_LOSS) THEN
  REWRITE_TAC[BEAL_GAUSS_ZOOM_COLD_LAB_PRICE] THEN ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_ZOOM_U) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; beal_gauss_zoom_cold_lab;
        BEAL_SM_LAB; BEAL_GAUSS_ZOOM_B_POS] THEN
        CONJ_TAC THENL
       [ASM_SMT_TAC[beal_gauss_arena; BEAL_GAUSS_ZOOM_COLD;
         BEAL_GAUSS_SYSTEM_LAB];
        ALL_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[beal_pp_vars; beal_pp_sig; BEAL_GAUSS_ARENA_X;
          BEAL_GAUSS_ZOOM_COLD; BEAL_GAUSS_SYSTEM_LAB];
        ALL_TAC] THEN
      ASM_SMT_TAC[BEAL_PP_AV_VARS; REAL_EXP_MONO_LT; REAL_LT_NEG2; beal_pp_wt;
        REAL_LT_DIV2_EQ; BEAL_GAUSS_ZOOM_COLD; BEAL_GAUSS_SYSTEM_GENERIC_LAB;
          BEAL_GAUSS_ZOOM_B_POS];
    ALL_TAC] THEN
  DISCH_THEN(fun ls -> USE_THEN "pc0" (fun pc0 -> USE_THEN "pcf" (fun pcf ->
    BEAL_ASYM_ARITH_TAC[pc0; pcf; ls]))));;

type_invention_error := false;;
