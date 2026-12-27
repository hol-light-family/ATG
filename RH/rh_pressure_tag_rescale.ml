(* ========================================================================= *)
(* Rescaling rows. If every row variable is multiplied by a nonzero scalar   *)
(* and every tap series scales by a nonzero scalar, the pressure is          *)
(* unchanged when the weight is rescaled by the row substitution and each    *)
(* intercept (rows and taps) increases by the scale times the log absolute   *)
(* value of its scalar (RH_BOSE_PRESS_RESCALE).                              *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_bridge.ml,                                  *)
(* RH/rh_pressure_exchange_diagonal.ml).                                     *)
(*  - The rescaling of a power series by c (coefficient at n times the       *)
(*    product of the c i ^ n i over the support of n) is rh_mv_rescale k c   *)
(*    (0 where the coefficient is 0, so that values of c off the variables   *)
(*    do not matter); the rescaling of a weight (labelwise) is               *)
(*    rh_bose_weight_rescale k Ls c (RESTRICTION Ls as for all weights);     *)
(*    RH_BOSE_WEIGHT_RESCALE says that it is a ring homomorphism.            *)
(*  - The adjusted intercept is rh_pricing_adjust pr t a J; its logarithm    *)
(*    of rh_pricing_v pr a may see 0 (a = 0), so it is lib_rlog.             *)
(*  - RH_BOSE_PRESS_RESCALE: c and u are functions with values in the        *)
(*    carrier of k, nonzero on the rows and on the taps; u i times a power   *)
(*    series f is poly_mul k (poly_const k (u i)) f; the graded law is not   *)
(*    a hypothesis: the proof cites the theorem RH_GRADED_LAW                *)
(*    (RH/rh_pressure_sector_proof.ml) at the field type B.                  *)
(*  - Auxiliary lemmas: RH_TAG_RESCALE_POLY_VARS_IN, _FACTOR_IN, _ALT        *)
(*    (rh_mv_rescale as a coefficientwise product), _IN, _FACTOR_MUL,        *)
(*    _MV_HOM (rh_mv_rescale k c is a ring endomorphism of                   *)
(*    powser_ring k Xs), _SERIES_HOM (rh_bose_series pr l is a ring          *)
(*    homomorphism from the signals), _POWERS (the scaling of the series     *)
(*    of rh_bose_powers), _ENTRY, _FIELD_LEMMA, _PRICING, _PLACE and         *)
(*    _PLACE_ENTRY (they are RH_BOSE_MONO_PLACE of                           *)
(*    RH/rh_pressure_bose_defs.ml and RH_BOSE_MONO_PLACE_ENTRY of            *)
(*    RH/rh_pressure_bose_bridge.ml), _DECODE,                               *)
(*    _SEAT_HAS and _PURE (site purity of the multiplier on rh_bose_seat),   *)
(*    _NONZERO, _LOG_FACTOR, _SUM_ADJUST and _SCORE. _MV_HOM, _ALT, _IN      *)
(*    and _FACTOR_IN are also used by RH/rh_pressure_tag_separate.ml.        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_bridge.ml";;
needs "RH/rh_pressure_exchange_diagonal.ml";;
needs "Tensor/lib_real_log.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rescaling of power series and weights.                                    *)
(* ------------------------------------------------------------------------- *)

let rh_mv_rescale = new_definition
 `rh_mv_rescale (k:A ring) (c:V->A) (f:(V->num)->A) =
    \m. if f m = ring_0 k then ring_0 k
        else ring_mul k
               (ring_product k (monomial_vars m) (\i. ring_pow k (c i) (m i)))
               (f m)`;;

let rh_bose_weight_rescale = new_definition
 `rh_bose_weight_rescale (k:A ring) (Ls:L->bool) (c:X->A)
                         (w:L->(X->num)->A) =
    RESTRICTION Ls (\l. rh_mv_rescale k c (w l))`;;

let RH_TAG_RESCALE_POLY_VARS_IN = prove
 (`!(r:A ring) (p:(X->num)->A) Zs m.
        poly_vars r p SUBSET Zs /\ ~(p m = ring_0 r)
        ==> monomial_vars m SUBSET Zs`,
  REWRITE_TAC[poly_vars] THEN SET_TAC[]);;

let RH_TAG_RESCALE_FACTOR_IN = prove
 (`!(k:A ring) (c:V->A) m.
        ring_product k (monomial_vars m) (\i. ring_pow k (c i) (m i)) IN
        ring_carrier k`,
  REWRITE_TAC[RING_PRODUCT]);;

let RH_TAG_RESCALE_ALT = prove
 (`!(k:A ring) (c:V->A) p.
        (!m. p m IN ring_carrier k)
        ==> rh_mv_rescale k c p =
            \m. ring_mul k
                  (ring_product k (monomial_vars m) (\i. ring_pow k (c i) (m i)))
                  (p m)`,
  ASM_SMT_TAC[rh_mv_rescale; RING_MUL_RZERO; RH_TAG_RESCALE_FACTOR_IN]);;

let RH_TAG_RESCALE_IN = prove
 (`!(k:A ring) (Xs:X->bool) c p.
        p IN ring_carrier (powser_ring k Xs)
        ==> rh_mv_rescale k c p IN ring_carrier (powser_ring k Xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT1 POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!m. (p:(X->num)->A) m IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_powerseries]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TAG_RESCALE_ALT] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_powerseries; RING_MUL; RH_TAG_RESCALE_FACTOR_IN] THEN
    ASM_SMT_TAC[ring_powerseries; RING_MUL_RZERO; RH_TAG_RESCALE_FACTOR_IN];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:X` THEN
  REWRITE_TAC[poly_vars; IN_UNIONS; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_MUL_RZERO; RH_TAG_RESCALE_FACTOR_IN; RH_TAG_RESCALE_POLY_VARS_IN]);;

let RH_TAG_RESCALE_FACTOR_MUL = prove
 (`!(k:A ring) (c:V->A) m1 m2 Xs.
        FINITE (monomial_vars m1) /\ FINITE (monomial_vars m2) /\
        monomial_vars m1 SUBSET Xs /\ monomial_vars m2 SUBSET Xs /\
        (!x. x IN Xs ==> c x IN ring_carrier k)
        ==> ring_product k (monomial_vars (monomial_mul m1 m2))
              (\i. ring_pow k (c i) (monomial_mul m1 m2 i)) =
            ring_mul k
              (ring_product k (monomial_vars m1) (\i. ring_pow k (c i) (m1 i)))
              (ring_product k (monomial_vars m2) (\i. ring_pow k (c i) (m2 i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MONOMIAL_VARS_MUL] THEN
  ABBREV_TAC `U = monomial_vars (m1:V->num) UNION monomial_vars m2` THEN
  SUBGOAL_THEN
   `ring_product (k:A ring) (monomial_vars (m1:V->num)) (\i. ring_pow k ((c:V->A) i) (m1 i)) =
    ring_product k U (\i. ring_pow k (c i) (m1 i)) /\
    ring_product (k:A ring) (monomial_vars (m2:V->num)) (\i. ring_pow k ((c:V->A) i) (m2 i)) =
    ring_product k U (\i. ring_pow k (c i) (m2 i))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
    (CONJ_TAC THENL [EXPAND_TAC "U" THEN SET_TAC[]; ALL_TAC]) THEN
    SIMP_TAC[monomial_vars; IN_ELIM_THM; ring_pow];
    ALL_TAC] THEN
  REWRITE_TAC[monomial_mul] THEN
  ASM_SMT_TAC[RING_PRODUCT_MUL; RING_POW; RING_PRODUCT_EQ; RING_POW_ADD; FINITE_UNION]);;

let RH_TAG_RESCALE_MV_HOM = prove
 (`!(k:A ring) (Xs:X->bool) c.
        (!x. x IN Xs ==> c x IN ring_carrier k)
        ==> ring_homomorphism(powser_ring k Xs, powser_ring k Xs) (rh_mv_rescale k c)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; RH_TAG_RESCALE_IN] THEN
  SUBGOAL_THEN
   `!(p:(X->num)->A) m. p IN ring_carrier (powser_ring k Xs) ==> p m IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 POWSER_RING_CLAUSES] THEN
  SUBGOAL_THEN `!m:X->num. (poly_0 k:(X->num)->A) m IN ring_carrier k /\
                           (poly_1 k:(X->num)->A) m IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[poly_0; poly_1; poly_const; RING_0; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TAG_RESCALE_ALT] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[poly_0; poly_const] THEN GEN_TAC THEN
    COND_CASES_TAC THEN SIMP_TAC[RING_MUL_RZERO; RH_TAG_RESCALE_FACTOR_IN];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[poly_1; poly_const] THEN GEN_TAC THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[MONOMIAL_VARS_1; RING_PRODUCT_CLAUSES; RING_MUL_LID; RING_1];
      SIMP_TAC[RING_MUL_RZERO; RH_TAG_RESCALE_FACTOR_IN]];
    ASM_SIMP_TAC[poly_neg; RING_NEG; RH_TAG_RESCALE_ALT; RING_MUL_RNEG;
      RH_TAG_RESCALE_FACTOR_IN];
    ASM_SIMP_TAC[poly_add; RING_ADD; RH_TAG_RESCALE_ALT; RING_ADD_LDISTRIB;
      RH_TAG_RESCALE_FACTOR_IN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:(X->num)->A`; `q:(X->num)->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m. poly_mul k (p:(X->num)->A) q m IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[poly_mul; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_mv_rescale k (c:X->A) p IN ring_carrier (powser_ring k Xs) /\
    rh_mv_rescale k c q IN ring_carrier (powser_ring k Xs)`
  MP_TAC THENL [ASM_SIMP_TAC[RH_TAG_RESCALE_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TAG_RESCALE_ALT; CONJUNCT1 POWSER_RING_CLAUSES; IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC `(p:(X->num)->A) IN ring_carrier (powser_ring k Xs)` THEN
  UNDISCH_TAC `(q:(X->num)->A) IN ring_carrier (powser_ring k Xs)` THEN
  REWRITE_TAC[CONJUNCT1 POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:X->num` THEN BETA_TAC THEN
  ASM_CASES_TAC `FINITE (monomial_vars (m:X->num))` THENL
   [ALL_TAC;
    ASM_SMT_TAC[RING_POWERSERIES_MUL; ring_powerseries; INFINITE]] THEN
  REWRITE_TAC[poly_mul] THEN
  SUBGOAL_THEN `FINITE {(m1,m2) | monomial_mul m1 m2 = (m:X->num)}` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS]; ALL_TAC] THEN
  SUBGOAL_THEN `!m:X->num. (p:(X->num)->A) m IN ring_carrier k /\ (q:(X->num)->A) m IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_powerseries];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RH_TAG_RESCALE_FACTOR_IN; FORALL_PAIR_THM; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m1:X->num`; `m2:X->num`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p:(X->num)->A) m1 = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RH_TAG_RESCALE_FACTOR_IN; RING_MUL] THEN
  ASM_CASES_TAC `(q:(X->num)->A) m2 = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RH_TAG_RESCALE_FACTOR_IN; RING_MUL] THEN
  SUBGOAL_THEN
   `FINITE (monomial_vars (m1:X->num)) /\ FINITE (monomial_vars (m2:X->num)) /\
    monomial_vars m1 SUBSET Xs /\ monomial_vars m2 SUBSET Xs`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars (m:X->num)` THEN
      ASM_SMT_TAC[MONOMIAL_VARS_MUL];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars (m:X->num)` THEN
      ASM_SMT_TAC[MONOMIAL_VARS_MUL];
      ASM_SIMP_TAC[RH_TAG_RESCALE_POLY_VARS_IN];
      ASM_SIMP_TAC[RH_TAG_RESCALE_POLY_VARS_IN]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:X->A`; `m1:X->num`; `m2:X->num`; `Xs:X->bool`]
    RH_TAG_RESCALE_FACTOR_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_AC; RH_TAG_RESCALE_FACTOR_IN; RING_MUL]);;

let RH_BOSE_WEIGHT_RESCALE = prove
 (`!(k:A ring) (Ls:L->bool) (Xs:X->bool) c.
        (!x. x IN Xs ==> c x IN ring_carrier k)
        ==> ring_homomorphism(rh_bose_weight_ring k Ls Xs,
                              rh_bose_weight_ring k Ls Xs)
                             (rh_bose_weight_rescale k Ls c)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_bose_weight_rescale; rh_bose_weight_ring] THEN
  ASM_SMT_TAC[RH_SIGNAL_PRODUCT_HOM; RH_TAG_RESCALE_MV_HOM]);;

let RH_BOSE_WEIGHT_RESCALE_APPLY = prove
 (`!(k:A ring) (Ls:L->bool) (c:X->A) w l.
        l IN Ls
        ==> rh_bose_weight_rescale k Ls c w l = rh_mv_rescale k c (w l)`,
  SIMP_TAC[rh_bose_weight_rescale; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Adjusted intercepts.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_pricing_adjust = new_definition
 `rh_pricing_adjust
    (pr:pricing)
    (t:real) (a:B) (J:real^(2,1)finite_sum) =
    rh_pair_mk (rh_pair_site J) (rh_pair_b J + lib_rlog (rh_pricing_v pr a) * t)`;;

let RH_PRICING_ADJUST_ONE = prove
 (`!(r:A ring) (k:B ring) pr t J.
        rh_pricing r k pr ==> rh_pricing_adjust pr t (ring_1 k) J = J`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_pricing; rh_plane_price; rh_price; rh_flex_price] THEN
  ASM_SMT_TAC[rh_pricing_adjust; ABSOLUTE_VALUE_1; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
    FIELD_NONTRIVIAL; LIB_RLOG_1; RH_PAIR_MK_PROJ]);;

(* ------------------------------------------------------------------------- *)
(* Invariance under rescaling with adjusted intercepts.                      *)
(* ------------------------------------------------------------------------- *)

let RH_TAG_RESCALE_DECODE = prove
 (`!(TT:(A)rh_bose) d.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\ d IN rh_bose_degrees TT
        ==> rh_bose_deg_decode TT (rh_bose_deg_code TT d) = d`,
  ASM_SIMP_TAC[rh_bose_deg_decode; rh_bose_deg_code; rh_bose_degrees; RH_GRADED_DEG_CODE]);;

let RH_TAG_RESCALE_SEAT_HAS = prove
 (`!(TT:(A)rh_bose) (g:(idx->num)#(idx->num)->B) s.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        (!d e. d IN rh_bose_degrees TT /\ e IN rh_bose_degrees TT /\
               (!x. x IN rh_bose_x TT /\ s = rh_pair_site (rh_bose_row TT x)
                    ==> FST d x = FST e x) /\
               (!i. i IN rh_bose_i TT /\ s = rh_pair_site (rh_bose_loc TT i)
                    ==> SND d i = SND e i)
               ==> g d = g e)
        ==> rh_view_has (rh_bose_seat TT) s (\z. g (rh_bose_deg_decode TT z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_view_has] THEN
  MAP_EVERY X_GEN_TAC [`z1:idx`; `z2:idx`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_VIEW_REL_IN) THEN
  MP_TAC(ISPECL [`TT:(A)rh_bose`; `s:real^2`; `ARB:(idx->num)#(idx->num)`;
                 `ARB:(idx->num)#(idx->num)`] RH_BOSE_SEAT_REL) THEN
  ASM_SMT_TAC[IN_IMAGE; RH_BOSE_SEAT_REL; RH_TAG_RESCALE_DECODE]);;

let RH_TAG_RESCALE_PURE = prove
 (`!(k:B ring) (TT:(A)rh_bose) c u.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        (!i. i IN rh_bose_x TT ==> c i IN ring_carrier k) /\
        (!i. i IN rh_bose_i TT ==> u i IN ring_carrier k)
        ==> rh_view_pure k (rh_bose_seat TT)
              (\z. ring_mul k
                     (ring_product k (rh_bose_x TT)
                        (\x. ring_pow k (c x) (FST (rh_bose_deg_decode TT z) x)))
                     (ring_inv k (ring_product k (rh_bose_i TT)
                        (\i. ring_pow k (u i) (SND (rh_bose_deg_decode TT z) i)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `rh_bose_seat (TT:(A)rh_bose)`;
    `\z. ring_product (k:B ring) (rh_bose_x (TT:(A)rh_bose))
           (\x. ring_pow k ((c:idx->B) x) (FST (rh_bose_deg_decode TT z) x))`;
    `\z. ring_inv (k:B ring) (ring_product k (rh_bose_i (TT:(A)rh_bose))
           (\i. ring_pow k ((u:idx->B) i) (SND (rh_bose_deg_decode TT z) i)))`]
    RH_VIEW_PURE_MUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
    EXISTS_TAC `rh_pair_site (rh_bose_row (TT:(A)rh_bose) x)` THEN
    ASM_SIMP_TAC[RING_POW; RH_TAG_RESCALE_SEAT_HAS];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_PURE_HOM THEN EXISTS_TAC `k:B ring` THEN
  SIMP_TAC[RING_INV; RING_INV_1; RING_INV_MUL] THEN
  MATCH_MP_TAC RH_VIEW_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
  EXISTS_TAC `rh_pair_site (rh_bose_loc (TT:(A)rh_bose) i)` THEN
  ASM_SIMP_TAC[RING_POW; RH_TAG_RESCALE_SEAT_HAS]);;

let RH_TAG_RESCALE_NONZERO = prove
 (`!(k:B ring) (s:idx->bool) (a:idx->B) (n:idx->num).
        field k /\ FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier k /\ ~(a i = ring_0 k))
        ==> ~(ring_product k s (\i. ring_pow k (a i) (n i)) = ring_0 k)`,
  ASM_SMT_TAC[FIELD_PRODUCT_EQ_0; FIELD_POW_EQ_0]);;

let RH_TAG_RESCALE_SUM_ADJUST = prove
 (`!(k:B ring) (pr:pricing)
    t (s:idx->bool) (n:idx->num) (a:idx->B) J.
        FINITE s /\ absolute_value k (rh_pricing_v pr) /\
        (!i. i IN s ==> a i IN ring_carrier k /\ ~(a i = ring_0 k))
        ==> sum {i | i IN s /\ ~(n i = 0)}
              (\i. &(n i) *
                   rh_pair_b (RESTRICTION s
                     (\i. rh_pricing_adjust pr t (a i) (J i)) i)) =
            sum {i | i IN s /\ ~(n i = 0)} (\i. &(n i) * rh_pair_b (J i)) +
            sum s (\i. &(n i) * log (rh_pricing_v pr (a i))) * t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {i | i IN s /\ ~((n:idx->num) i = 0)}` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum s (\i. &((n:idx->num) i) *
               log (rh_pricing_v (pr:pricing)
                      ((a:idx->B) i))) =
    sum {i | i IN s /\ ~(n i = 0)} (\i. &(n i) * log (rh_pricing_v pr (a i)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_SUPERSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_RMUL; SUM_ADD; SUM_EQ; RESTRICTION; rh_pricing_adjust;
    RH_PAIR_MK_PROJ; LIB_RLOG_POS; ABSOLUTE_VALUE_POS_LT]);;

let RH_TAG_RESCALE_LOG_FACTOR = prove
 (`!(k:B ring) v (s:idx->bool) (n:idx->num) (a:idx->B).
        field k /\ absolute_value k v /\ FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier k /\ ~(a i = ring_0 k))
        ==> &0 < v (ring_product k s (\i. ring_pow k (a i) (n i))) /\
            log (v (ring_product k s (\i. ring_pow k (a i) (n i)))) =
            sum s (\i. &(n i) * log (v (a i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(v:B->real) (ring_product k s (\i. ring_pow k ((a:idx->B) i) ((n:idx->num) i))) =
    product s (\i. v (a i) pow n i)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_RING_PRODUCT; RING_POW; PRODUCT_EQ; ABSOLUTE_VALUE_POW;
      FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; PRODUCT_POS_LT; REAL_POW_LT; LOG_PRODUCT; SUM_EQ; LOG_POW]);;

let RH_TAG_RESCALE_PLACE = prove
 (`!(TT:(A)rh_bose) rw a.
        rh_bose_label (rh_bose_place TT rw a) = rh_bose_label TT /\
        rh_bose_l (rh_bose_place TT rw a) = rh_bose_l TT /\
        rh_bose_x (rh_bose_place TT rw a) = rh_bose_x TT /\
        rh_bose_row (rh_bose_place TT rw a) = RESTRICTION (rh_bose_x TT) rw /\
        rh_bose_i (rh_bose_place TT rw a) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_place TT rw a) = RESTRICTION (rh_bose_i TT) a /\
        rh_bose_tap (rh_bose_place TT rw a) = rh_bose_tap TT`,
  MATCH_ACCEPT_TAC RH_BOSE_MONO_PLACE);;

let RH_TAG_RESCALE_PRICING = prove
 (`!(r:A ring) (k:B ring) pr.
        rh_pricing r k pr
        ==> field k /\ absolute_value k (rh_pricing_v pr) /\
            ~(ring_1 k = ring_0 k)`,
  ASM_SMT_TAC[rh_pricing; rh_plane_price; rh_price; rh_flex_price;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_NONTRIVIAL]);;

let RH_TAG_RESCALE_SCORE = prove
 (`!(r:A ring) (k:B ring) pr (TT:(A)rh_bose) t c u d.
        rh_pricing r k pr /\ FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        ~(t = &0) /\
        (!i. i IN rh_bose_x TT ==> c i IN ring_carrier k /\ ~(c i = ring_0 k)) /\
        (!i. i IN rh_bose_i TT ==> u i IN ring_carrier k /\ ~(u i = ring_0 k))
        ==> rh_bose_score
              (rh_bose_place TT
                 (\i. rh_pricing_adjust pr t (c i) (rh_bose_row TT i))
                 (\i. rh_pricing_adjust pr t (u i) (rh_bose_loc TT i))) t d +
            log (rh_pricing_v pr
                  (ring_mul k
                    (ring_product k (rh_bose_x TT) (\x. ring_pow k (c x) (FST d x)))
                    (ring_inv k (ring_product k (rh_bose_i TT)
                                   (\i. ring_pow k (u i) (SND d i)))))) =
            rh_bose_score TT t d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_TAG_RESCALE_PRICING) THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_pricing_v (pr:pricing)`;
                 `rh_bose_x (TT:(A)rh_bose)`; `FST (d:(idx->num)#(idx->num))`; `c:idx->B`]
    RH_TAG_RESCALE_LOG_FACTOR) THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_pricing_v (pr:pricing)`;
                 `rh_bose_i (TT:(A)rh_bose)`; `SND (d:(idx->num)#(idx->num))`; `u:idx->B`]
    RH_TAG_RESCALE_LOG_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_bose_i (TT:(A)rh_bose)`;
                 `\i. ring_pow (k:B ring) ((u:idx->B) i) (SND (d:(idx->num)#(idx->num)) i)`]
    RING_PRODUCT) THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_bose_x (TT:(A)rh_bose)`;
                 `\x. ring_pow (k:B ring) ((c:idx->B) x) (FST (d:(idx->num)#(idx->num)) x)`]
    RING_PRODUCT) THEN
  SPEC_TAC(`ring_product (k:B ring) (rh_bose_i (TT:(A)rh_bose))
              (\i. ring_pow k ((u:idx->B) i) (SND (d:(idx->num)#(idx->num)) i))`,
           `PU:B`) THEN
  SPEC_TAC(`ring_product (k:B ring) (rh_bose_x (TT:(A)rh_bose))
              (\x. ring_pow k ((c:idx->B) x) (FST (d:(idx->num)#(idx->num)) x))`,
           `PX:B`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_INV; ABSOLUTE_VALUE_INV; LOG_MUL; REAL_LT_INV_EQ;
    LOG_INV] THEN
  REWRITE_TAC[rh_bose_score; RH_TAG_RESCALE_PLACE] THEN
  MP_TAC(ISPECL [`k:B ring`; `pr:pricing`;
                 `t:real`; `rh_bose_i (TT:(A)rh_bose)`; `SND (d:(idx->num)#(idx->num))`;
                 `u:idx->B`; `rh_bose_loc (TT:(A)rh_bose)`] RH_TAG_RESCALE_SUM_ADJUST) THEN
  MP_TAC(ISPECL [`k:B ring`; `pr:pricing`;
                 `t:real`; `rh_bose_x (TT:(A)rh_bose)`; `FST (d:(idx->num)#(idx->num))`;
                 `c:idx->B`; `rh_bose_row (TT:(A)rh_bose)`] RH_TAG_RESCALE_SUM_ADJUST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_FIELD
   `!a1 a2 b1 b2 t:real.
        ~(t = &0)
        ==> ((a1 + b1 * t) - (a2 + b2 * t)) / t + b2 + --b1 = (a1 - a2) / t`) THEN
  ASM_REWRITE_TAC[]);;

let RH_TAG_RESCALE_FIELD_LEMMA = prove
 (`!(k:A ring) a b e e'.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        e IN ring_carrier k /\ e' IN ring_carrier k /\ ~(b = ring_0 k) /\
        ring_mul k a e = ring_mul k b e'
        ==> e' = ring_mul k e (ring_mul k a (ring_inv k b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] FIELD_MUL_LINV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv k (b:A)`,`ib:A`) THEN
  UNDISCH_TAC `ring_mul k a (e:A) = ring_mul k b e'` THEN
  MAP_EVERY UNDISCH_TAC [`(a:A) IN ring_carrier k`; `(b:A) IN ring_carrier k`;
                         `(e:A) IN ring_carrier k`; `(e':A) IN ring_carrier k`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`e':A`,`e':A`) THEN SPEC_TAC(`e:A`,`e:A`) THEN
  SPEC_TAC(`b:A`,`b:A`) THEN SPEC_TAC(`a:A`,`a:A`) THEN
  SPEC_TAC(`k:A ring`,`k:A ring`) THEN
  CONV_TAC RING_RULE);;

let RH_TAG_RESCALE_SERIES_HOM = prove
 (`!(r:A ring) (k:B ring) pr (Ls:idx->bool) (Xs:idx->bool) l.
        rh_pricing r k pr /\ l IN Ls
        ==> ring_homomorphism (rh_signal_ring r Ls Xs, powser_ring k Xs)
                              (\z. rh_bose_series pr l z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)` ASSUME_TAC
  THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. rh_bose_series pr l (z:idx->(idx->num)->A)) =
    (\x:(idx->num)->B. x) o ((\p. rh_pricing_map pr o p) o (\z:idx->(idx->num)->A. z l))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; rh_bose_series]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `poly_ring (k:B ring) (Xs:idx->bool)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (Xs:idx->bool)` THEN ASM_SIMP_TAC[rh_signal_ring;
      RING_HOMOMORPHISM_PRODUCT_PROJECTION; RING_HOMOMORPHISM_POLY_RINGS];
    MP_TAC(ISPECL [`k:B ring`; `Xs:idx->bool`] RING_MONOMORPHISM_POLY_POWSER) THEN
    SIMP_TAC[ring_monomorphism]]);;

let RH_TAG_RESCALE_POWERS = prove
 (`!(r:A ring) (k:B ring) pr TT c u l d.
        rh_pricing r k pr /\ rh_bose r TT /\ l IN rh_bose_l TT /\
        (!i. i IN rh_bose_x TT ==> c i IN ring_carrier k) /\
        (!i. i IN rh_bose_i TT ==> u i IN ring_carrier k) /\
        (!i. i IN rh_bose_i TT
             ==> rh_mv_rescale k c (rh_bose_series pr l (rh_bose_tap TT i)) =
                 poly_mul k (poly_const k (u i))
                   (rh_bose_series pr l (rh_bose_tap TT i)))
        ==> rh_mv_rescale k c (rh_bose_series pr l (rh_bose_powers r TT d)) =
            poly_mul k
              (poly_const k (ring_product k (rh_bose_i TT) (\i. ring_pow k (u i) (d i))))
              (rh_bose_series pr l (rh_bose_powers r TT d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Xs = rh_bose_x (TT:(A)rh_bose)` THEN
  ABBREV_TAC `Is = rh_bose_i (TT:(A)rh_bose)` THEN
  SUBGOAL_THEN `FINITE (Is:idx->bool) /\
                (!i. i IN Is ==> rh_bose_tap (TT:(A)rh_bose) i IN
                                 ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose; rh_bose_signals];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_l (TT:(A)rh_bose)`; `Xs:idx->bool`; `l:idx`]
    RH_TAG_RESCALE_SERIES_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `Xs:idx->bool`; `c:idx->B`] RH_TAG_RESCALE_MV_HOM) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `Xs:idx->bool`] RING_HOMOMORPHISM_POWSER_CONST) THEN
  DISCH_TAC THEN
  ABBREV_TAC `SS = powser_ring (k:B ring) (Xs:idx->bool)` THEN
  SUBGOAL_THEN
   `!i. i IN Is
        ==> rh_bose_series (pr:pricing) l
              (rh_bose_tap (TT:(A)rh_bose) i) IN ring_carrier (SS:((idx->num)->B)ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p q. poly_mul (k:B ring) p q = ring_mul (SS:((idx->num)->B)ring) p q`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [EXPAND_TAC "SS" THEN REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_series (pr:pricing) l
      (rh_bose_powers (r:A ring) TT d) =
    ring_product (SS:((idx->num)->B)ring) Is
      (\i. ring_pow SS (rh_bose_series pr l (rh_bose_tap TT i)) (d i))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[rh_bose_powers; rh_bose_signals] THEN
    MP_TAC(ISPECL [`rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (Xs:idx->bool)`;
                   `SS:((idx->num)->B)ring`;
                   `\z:idx->(idx->num)->A. rh_bose_series (pr:pricing) (l:idx) z`;
                   `Is:idx->bool`; `rh_bose_tap (TT:(A)rh_bose)`; `d:idx->num`]
      RING_HOMOMORPHISM_PRODUCT_POW) THEN
    ASM_SIMP_TAC[] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`SS:((idx->num)->B)ring`; `SS:((idx->num)->B)ring`;
                 `rh_mv_rescale (k:B ring) (c:idx->B)`; `Is:idx->bool`;
                 `\i:idx. rh_bose_series (pr:pricing) l
                            (rh_bose_tap (TT:(A)rh_bose) i)`; `d:idx->num`]
    RING_HOMOMORPHISM_PRODUCT_POW) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `SS:((idx->num)->B)ring`;
                 `poly_const (k:B ring):B->(idx->num)->B`; `Is:idx->bool`;
                 `u:idx->B`; `d:idx->num`]
    RING_HOMOMORPHISM_PRODUCT_POW) THEN
  ASM_SMT_TAC[RING_PRODUCT_MUL; RING_POW; RING_PRODUCT_EQ; RING_MUL_POW;
    RING_HOMOMORPHISM_IN_CARRIER]);;

let RH_TAG_RESCALE_ENTRY = prove
 (`!(r:A ring) (k:B ring) pr TT w c u l d.
        rh_pricing r k pr /\ rh_bose r TT /\
        w IN ring_carrier (rh_bose_weights k TT) /\ l IN rh_bose_l TT /\
        d IN rh_bose_degrees TT /\
        (!i. i IN rh_bose_x TT ==> c i IN ring_carrier k) /\
        (!i. i IN rh_bose_i TT ==> u i IN ring_carrier k /\ ~(u i = ring_0 k)) /\
        (!i. i IN rh_bose_i TT
             ==> rh_mv_rescale k c (rh_bose_series pr l (rh_bose_tap TT i)) =
                 poly_mul k (poly_const k (u i))
                   (rh_bose_series pr l (rh_bose_tap TT i)))
        ==> rh_bose_entry r k TT pr (rh_bose_weight_rescale k (rh_bose_l TT) c w) l d =
            ring_mul k (rh_bose_entry r k TT pr w l d)
              (ring_mul k
                 (ring_product k (rh_bose_x TT) (\x. ring_pow k (c x) (FST d x)))
                 (ring_inv k (ring_product k (rh_bose_i TT)
                                (\i. ring_pow k (u i) (SND d i)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_TAG_RESCALE_PRICING) THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:idx->(idx->num)->B) l IN ring_carrier (powser_ring k (rh_bose_x (TT:(A)rh_bose)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:idx->(idx->num)->B) IN ring_carrier (rh_bose_weights k (TT:(A)rh_bose))` THEN
    ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`; `l:idx`]
    RH_TAG_RESCALE_SERIES_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_bose_series (pr:pricing) l
      (rh_bose_powers (r:A ring) TT (SND (d:(idx->num)#(idx->num)))) IN
    ring_carrier (powser_ring k (rh_bose_x (TT:(A)rh_bose)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; rh_bose_powers; rh_bose_signals; RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `TT:(A)rh_bose`; `c:idx->B`; `u:idx->B`; `l:idx`;
                 `SND (d:(idx->num)#(idx->num))`] RH_TAG_RESCALE_POWERS) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_bose_x (TT:(A)rh_bose)`; `c:idx->B`]
    RH_TAG_RESCALE_MV_HOM) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[rh_bose_entry; RH_BOSE_WEIGHT_RESCALE_APPLY] THEN
  ABBREV_TAC `W = (w:idx->(idx->num)->B) l` THEN
  ABBREV_TAC `S = rh_bose_series (pr:pricing) l
                    (rh_bose_powers (r:A ring) TT (SND (d:(idx->num)#(idx->num))))` THEN
  ABBREV_TAC `U = ring_product (k:B ring) (rh_bose_i (TT:(A)rh_bose))
                    (\i. ring_pow k ((u:idx->B) i) (SND (d:(idx->num)#(idx->num)) i))` THEN
  ABBREV_TAC `SS = powser_ring (k:B ring) (rh_bose_x (TT:(A)rh_bose))` THEN
  SUBGOAL_THEN `(U:B) IN ring_carrier k /\ ~(U = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT; FIELD_PRODUCT_EQ_0; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_mv_rescale (k:B ring) (c:idx->B) (W:(idx->num)->B) IN ring_carrier (SS:((idx->num)->B)ring) /\
                poly_const k (U:B) IN ring_carrier SS`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_TAG_RESCALE_FIELD_LEMMA THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN
  CONJ_TAC THENL [REWRITE_TAC[poly_mul; RING_SUM]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[poly_mul; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (k:B ring) (rh_bose_x (TT:(A)rh_bose))
      (\x. ring_pow k ((c:idx->B) x) (FST (d:(idx->num)#(idx->num)) x)) =
    ring_product k (monomial_vars (FST d)) (\x. ring_pow k (c x) (FST d x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
    UNDISCH_TAC `(d:(idx->num)#(idx->num)) IN rh_bose_degrees (TT:(A)rh_bose)` THEN
    REWRITE_TAC[rh_bose_degrees; rh_graded_degs; IN_ELIM_THM; monomial_vars;
                SUBSET] THEN
    REPEAT STRIP_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `c:idx->B`; `poly_mul (k:B ring) (W:(idx->num)->B) (S:(idx->num)->B)`] RH_TAG_RESCALE_ALT) THEN
  ANTS_TAC THENL [REWRITE_TAC[poly_mul; RING_SUM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `FST (d:(idx->num)#(idx->num))`) THEN
  BETA_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`SS:((idx->num)->B)ring`; `SS:((idx->num)->B)ring`;
                 `rh_mv_rescale (k:B ring) (c:idx->B)`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`W:(idx->num)->B`; `S:(idx->num)->B`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul (SS:((idx->num)->B)ring) = poly_mul k` SUBST1_TAC THENL
   [EXPAND_TAC "SS" THEN REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `SS:((idx->num)->B)ring` RING_MUL_AC) THEN
  DISCH_THEN(MP_TAC o SPECL [`rh_mv_rescale (k:B ring) (c:idx->B) (W:(idx->num)->B)`;
                             `poly_const (k:B ring) (U:B):(idx->num)->B`; `S:(idx->num)->B`] o
             CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul (SS:((idx->num)->B)ring) = poly_mul k` SUBST1_TAC THENL
   [EXPAND_TAC "SS" THEN REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `U:B`; `poly_mul (k:B ring) (rh_mv_rescale k (c:idx->B) (W:(idx->num)->B)) (S:(idx->num)->B)`]
    POWSER_MUL_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_POWERSERIES_MUL THEN
    UNDISCH_TAC `rh_mv_rescale (k:B ring) (c:idx->B) (W:(idx->num)->B) IN ring_carrier (SS:((idx->num)->B)ring)` THEN
    UNDISCH_TAC `(S:(idx->num)->B) IN ring_carrier (SS:((idx->num)->B)ring)` THEN
    EXPAND_TAC "SS" THEN ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let RH_TAG_RESCALE_PLACE_ENTRY = prove
 (`!(r:A ring) (k:B ring) TT pr w rw a.
        rh_bose_entry r k (rh_bose_place TT rw a) pr w =
        rh_bose_entry r k TT pr w`,
  MATCH_ACCEPT_TAC RH_BOSE_MONO_PLACE_ENTRY);;

let RH_BOSE_PRESS_RESCALE = prove
 (`!(r:A ring) (k:B ring) pr TT t w c u.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\ ~(t = &0) /\
        (!i. i IN rh_bose_x TT ==> c i IN ring_carrier k /\ ~(c i = ring_0 k)) /\
        (!i. i IN rh_bose_i TT ==> u i IN ring_carrier k /\ ~(u i = ring_0 k)) /\
        (!l i. l IN rh_bose_l TT /\ i IN rh_bose_i TT
               ==> rh_mv_rescale k c (rh_bose_series pr l (rh_bose_tap TT i)) =
                   poly_mul k (poly_const k (u i))
                     (rh_bose_series pr l (rh_bose_tap TT i)))
        ==> rh_bose_press k
              (rh_bose_place TT
                 (\i. rh_pricing_adjust pr t (c i) (rh_bose_row TT i))
                 (\i. rh_pricing_adjust pr t (u i) (rh_bose_loc TT i))) pr t
              (rh_bose_weight_rescale k (rh_bose_l TT) c w) =
            rh_bose_press k TT pr t w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_TAG_RESCALE_PRICING) THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring)
      (rh_bose_place TT
         (\i. rh_pricing_adjust (pr:pricing) t
                ((c:idx->B) i) (rh_bose_row TT i))
         (\i. rh_pricing_adjust pr t ((u:idx->B) i) (rh_bose_loc TT i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_PLACE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_degrees
      (rh_bose_place (TT:(A)rh_bose)
         (\i. rh_pricing_adjust (pr:pricing) t
                ((c:idx->B) i) (rh_bose_row TT i))
         (\i. rh_pricing_adjust pr t ((u:idx->B) i) (rh_bose_loc TT i))) =
    rh_bose_degrees TT`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_degrees; RH_TAG_RESCALE_PLACE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`;
    `rh_bose_place (TT:(A)rh_bose)
       (\i. rh_pricing_adjust (pr:pricing) t
              ((c:idx->B) i) (rh_bose_row TT i))
       (\i. rh_pricing_adjust pr t ((u:idx->B) i) (rh_bose_loc TT i))`; `pr:pricing`; `t:real`;
    `rh_bose_weight_rescale (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (c:idx->B) w`]
   RH_BOSE_TABLE_PRESSURE) THEN
  ASM_REWRITE_TAC[RH_TAG_RESCALE_PLACE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE] THEN
  MATCH_MP_TAC RH_GRADED_LAWS_DIAGONAL_EQ THEN
  MAP_EVERY EXISTS_TAC [`rh_pricing_v (pr:pricing)`; `\d:(idx->num)#(idx->num). d`;
    `\d:(idx->num)#(idx->num).
        ring_mul (k:B ring)
          (ring_product k (rh_bose_x (TT:(A)rh_bose)) (\x. ring_pow k ((c:idx->B) x) (FST d x)))
          (ring_inv k (ring_product k (rh_bose_i TT)
                         (\i. ring_pow k ((u:idx->B) i) (SND d i))))`] THEN
  BETA_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_BRIDGE_TABLE_FACTS) THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_LAW; rh_pricing];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_BRIDGE_TABLE_FACTS; RH_TAG_RESCALE_PLACE; RH_TAG_RESCALE_PLACE_ENTRY] THEN
  CONJ_TAC THENL [REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_PRODUCT; RING_INV; FIELD_INV_EQ_0; RH_TAG_RESCALE_NONZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_TAG_RESCALE_PURE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_graded_deg_rel; rh_bose_table; rh_graded_x; rh_graded_row; rh_graded_i;
      rh_graded_tap; RH_TAG_RESCALE_PLACE; IMP_CONJ; RESTRICTION; rh_pricing_adjust;
      RH_PAIR_MK_PROJ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TAG_RESCALE_ENTRY THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_TAG_RESCALE_SCORE]);;
