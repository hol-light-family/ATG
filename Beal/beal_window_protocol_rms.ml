(* ========================================================================= *)
(* The root mean square bound of the rig of a protocol: with the log radii   *)
(* beal_wp_mux_rad and beal_wp_mux_radius of the noises, the second moments  *)
(* of the coefficients of the live rig, weighted by exp(2 radius), are       *)
(* bounded by a mass whose mean over the complex embeddings is 1             *)
(* (beal_pp_rig_rms, the input of the archimedean estimate                   *)
(* BEAL_PP_ARCH_EXISTS of Beal/beal_power_price_torus.ml).                   *)
(*                                                                           *)
(*   beal_wp_mux_rad k A N P sg i j     the log radius of all noises in the  *)
(*                                      slot j of the sensor i               *)
(*   beal_wp_mux_radius k A N P sg i t  the log radius at the term t         *)
(*   beal_wp_mux_parts_bound c          a bound of the number of the parts   *)
(*                                      of the cut c (BEAL_WP_MUX_PARTS_LE)  *)
(*   beal_wp_mux_moment k A w sg        the mean over the carrier of A of    *)
(*                                      norm(sg (x / d)) pow 2 for the       *)
(*                                      window w                             *)
(*   beal_wp_mux_mass k A w sg          the mass; its mean over the complex  *)
(*                                      embeddings is 1                      *)
(*                                      (BEAL_WP_MUX_MEAN_MASS)              *)
(*   BEAL_WP_MUX_RADIUS_CLAUSES         the radius at the two kinds of terms *)
(*   BEAL_WP_MUX_RMS_RIG                the live rig has beal_pp_rig_rms     *)
(*                                      with beal_wp_mux_radius k A N P      *)
(* Lemmas: BEAL_WP_MUX_D_NE (sg d is not zero), BEAL_WP_MUX_RAD_NORM,        *)
(* BEAL_WP_MUX_MARGINAL (the expectation over the assignments of a function  *)
(* of one coordinate), BEAL_WP_MUX_CARRIER_SECOND (the second moment of the  *)
(* signal beal_wp_mux_carrier), BEAL_WP_MUX_RMS_SLOT (the bound for one      *)
(* slot).                                                                    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_power_sensors.ml for P, the terms and  *)
(* the rig; that of Beal/beal_power_price_torus.ml for beal_pp_rig_rms).     *)
(* - An embedding is a function sg:K->complex; the definitions only apply    *)
(*   it, the statements have ring_homomorphism (k,complex_ring) sg. The      *)
(*   expectation over all embeddings is sum (complex_embeddings k) f /       *)
(*   &(CARD (complex_embeddings k)), the expectation over a finite set the   *)
(*   sum over the set divided by its CARD (as in beal_wp_win_rms and         *)
(*   beal_pp_rig_rms). For sg:A->complex on the field ka and e:K->A the      *)
(*   composition is RESTRICTION (ring_carrier k) (\x. sg (e x)), an element  *)
(*   of complex_embeddings k (the form in which beal_pp_rig_rms evaluates    *)
(*   the radius).                                                            *)
(* - Logarithms: the logarithm of beal_sens_prob N B j is log (the argument  *)
(*   is positive for all arguments: BEAL_SENS_PROB_POS); that of the norm of *)
(*   sg d is lib_rlog (which is 0 at 0; the norm is positive for an          *)
(*   embedding: BEAL_WP_MUX_D_NE).                                           *)
(* - beal_wp_mux_radius takes the CODE t of a term and decodes it exactly as *)
(*   beal_wp_mux_score does (the slot is @j. ixfst t = Ixn j; the term is    *)
(*   the signal when ixsnd t = ixnone), so that BEAL_WP_MUX_SHIFT of         *)
(*   Beal/beal_window_protocol_balance.ml is an equation of functions;       *)
(*   BEAL_WP_MUX_RADIUS_CLAUSES gives the values at the codes.               *)
(*   beal_wp_mux_radius k A N P : (K->complex)->idx->idx->real is the        *)
(*   argument rho of beal_pp_rig_rms.                                        *)
(* - The quotient x / d of a window w at a is                                *)
(*   ring_div k (beal_wp_win_x w a) (beal_wp_win_d w); beal_wp_mux_moment    *)
(*   and beal_wp_mux_mass are written with the same terms as                 *)
(*   beal_wp_win_rms.                                                        *)
(* - The live rig has live = T; the sum of BEAL_WP_MUX_RMS_SLOT is over      *)
(*   ixoption (beal_wp_mux_piece P i), at the terms ixpair (Ixn j) t.        *)
(* - Typing hypotheses are explicit: number_field k (field k in              *)
(*   BEAL_WP_MUX_D_NE, _RAD_NORM, _CARRIER_SECOND), the validity of P, the   *)
(*   finiteness of the carrier of A, of J and of D, the carrier not empty,   *)
(*   the hypotheses on e and ka, i IN D, j < N + 1. BEAL_WP_MUX_PARTS_LE     *)
(*   needs none.                                                             *)
(* - BEAL_WP_MUX_MARGINAL is stated for the expectation written out (the sum *)
(*   over beal_wp_mux_assign A J D N P b divided by its CARD).               *)
(* Inputs: Beal/beal_sensor_power_sensors.ml (beal_wp_mux_rig,               *)
(* beal_wp_mux_coefficient, beal_wp_mux_carrier, beal_wp_mux_term,           *)
(* beal_wp_mux_piece, beal_wp_mux_assign), Beal/beal_power_price_torus.ml    *)
(* (beal_pp_rig_rms); through them Beal/beal_window_price_test.ml            *)
(* (beal_wp_win_rms), Beal/beal_sensor_slots.ml (beal_sens_prob,             *)
(* BEAL_SENS_SUM_PROB), Beal/beal_sensor_parts.ml,                           *)
(* ANT/complex_embeddings.ml.                                                *)
(* Proofs. BEAL_WP_MUX_MARGINAL: the sum over the assignments is a double    *)
(* sum (RH_PRICE_ARCH_SUM_IXPROD_LEMMA of Tensor/rh_price_arch.ml), and the  *)
(* sum over the function set                                                 *)
(* J -> X of a function of the coordinate s is CARD X ^ (CARD J - 1) times   *)
(* the sum over X (BEAL_WP_MUX_RMS_SUM_IXPI_COORD, from the product formula  *)
(* BEAL_WP_MUX_RMS_PRODUCT_SUM_IXPI with the factors f at s and 1            *)
(* elsewhere). The real arithmetic at the end of BEAL_WP_MUX_RMS_SLOT is the *)
(* lemma BEAL_WP_MUX_RMS_SLOT_ARITH.                                         *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_power_sensors.ml";;
needs "Beal/beal_power_price_torus.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The log radius of all noises in a slot *)
let beal_wp_mux_rad = new_definition
 `beal_wp_mux_rad (k:K ring) (A:beal_env) (N:num) (P:beal_wp_mux)
                  (sg:K->complex) (i:idx) (j:num) =
    log(beal_sens_prob N (beal_wp_mux_base P i) j) / &2 -
    beal_wp_win_rms k A (beal_wp_mux_win P i) -
    lib_rlog(norm(sg (beal_wp_win_d (beal_wp_mux_win P i))))`;;

let beal_wp_mux_radius = new_definition
 `beal_wp_mux_radius (k:K ring) (A:beal_env) (N:num) (P:beal_wp_mux)
                     (sg:K->complex) (i:idx) (t:idx) =
    beal_wp_mux_rad k A N P sg i (@j. ixfst t = Ixn j) +
    (if ixsnd t = ixnone then beal_wp_win_tau (beal_wp_mux_win P i) else &0)`;;

(* The radius at the two kinds of terms *)
let BEAL_WP_MUX_RADIUS_CLAUSES = prove
 (`(!(k:K ring) A (N:num) P sg i (j:num).
        beal_wp_mux_radius k A N P sg i (ixpair (Ixn j) ixnone) =
        beal_wp_mux_rad k A N P sg i j +
        beal_wp_win_tau (beal_wp_mux_win P i)) /\
   (!(k:K ring) A (N:num) P sg i (j:num) a.
        beal_wp_mux_radius k A N P sg i (ixpair (Ixn j) (ixsome a)) =
        beal_wp_mux_rad k A N P sg i j)`,
  REWRITE_TAC[beal_wp_mux_radius; TR_BASIC_IXPAIR; BEAL_WP_MUX_IXN_SELECT;
              REAL_ADD_RID]);;

let beal_wp_mux_parts_bound = new_definition
 `beal_wp_mux_parts_bound (c:beal_cut) =
    if beal_cut_j c = beal_cut_i c then &1 else &3`;;

let BEAL_WP_MUX_PARTS_LE = prove
 (`!c. &(CARD (beal_cut_parts c)) <= beal_wp_mux_parts_bound c`,
  ASM_SMT_TAC[beal_wp_mux_parts_bound; BEAL_CUT_PARTS_SELF; CARD_SING;
    BEAL_CUT_CARD_PARTS_LE_THREE]);;

let beal_wp_mux_moment = new_definition
 `beal_wp_mux_moment (k:K ring) (A:beal_env) (w:beal_wp_win)
                     (sg:K->complex) =
    sum (beal_cone_env_carrier A)
        (\a. norm(sg (ring_div k (beal_wp_win_x w a) (beal_wp_win_d w)))
             pow 2) /
    &(CARD (beal_cone_env_carrier A))`;;

let beal_wp_mux_mass = new_definition
 `beal_wp_mux_mass (k:K ring) (A:beal_env) (w:beal_wp_win)
                   (sg:K->complex) =
    (beal_wp_mux_parts_bound (beal_wp_win_cut w) +
     exp(&2 * beal_wp_win_tau w) * beal_wp_mux_moment k A w sg) /
    exp(&2 * beal_wp_win_rms k A w)`;;

let BEAL_WP_MUX_MEAN_MASS = prove
 (`!(k:K ring) A w.
        number_field k /\ FINITE (beal_cone_env_carrier A) /\
        beal_wp_win k A w
        ==> sum (complex_embeddings k) (\sg. beal_wp_mux_mass k A w sg) /
            &(CARD (complex_embeddings k)) = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_mass; beal_wp_win_rms; GSYM beal_wp_mux_moment;
    GSYM beal_wp_mux_parts_bound] THEN
  ABBREV_TAC `pb = beal_wp_mux_parts_bound (beal_wp_win_cut (w:beal_wp_win))` THEN
  ABBREV_TAC `c = exp(&2 * beal_wp_win_tau (w:beal_wp_win))` THEN
  ABBREV_TAC `m = \sg. beal_wp_mux_moment (k:K ring) A w sg` THEN
  SUBGOAL_THEN `FINITE (complex_embeddings (k:K ring)) /\
                ~(complex_embeddings k = {})` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `n = &(CARD (complex_embeddings (k:K ring)))` THEN
  SUBGOAL_THEN `&0 < n` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= pb /\ &0 < c` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_parts_bound; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!sg:K->complex. &0 <= m sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_moment; REAL_LE_DIV; SUM_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg:K->complex. beal_wp_mux_moment (k:K ring) A w sg = m sg`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `M = sum (complex_embeddings (k:K ring)) m` THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < pb + c * M / n` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&1 <= p /\ &0 <= x ==> &0 < p + x`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 * x / &2 = x`; EXP_LOG] THEN
  REWRITE_TAC[real_div; SUM_RMUL] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_LMUL] THEN
  REWRITE_TAC[GSYM real_div] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < n`; `&0 < pb + c * M / n`] THEN
  CONV_TAC REAL_FIELD);;

let BEAL_WP_MUX_D_NE = prove
 (`!(k:K ring) A J D (N:num) P sg i.
        field k /\ beal_wp_mux k A J D N P /\
        ring_homomorphism (k,complex_ring) sg /\ i IN D
        ==> ~(sg (beal_wp_win_d (beal_wp_mux_win P i)) = Cx(&0))`,
  ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; COMPLEX_RING_CLAUSES; RING_1;
    ring_homomorphism; CX_INJ; RING_MONOMORPHISM_ALT; BEAL_WP_MUX_WIN; BEAL_WP_WIN_NE;
    BEAL_WP_WIN_D_INTEGER; RING_OF_INTEGERS_SUBSET]);;

let BEAL_WP_MUX_RAD_NORM = prove
 (`!(k:K ring) A J D (N:num) P sg i (j:num).
        field k /\ beal_wp_mux k A J D N P /\
        ring_homomorphism (k,complex_ring) sg /\ i IN D /\ j < N + 1
        ==> exp(&2 * beal_wp_mux_rad k A N P sg i j) *
            norm(sg (beal_wp_win_d (beal_wp_mux_win P i))) pow 2 =
            beal_sens_prob N (beal_wp_mux_base P i) j /
            exp(&2 * beal_wp_win_rms k A (beal_wp_mux_win P i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_D_NE) THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN
  ABBREV_TAC `n = norm((sg:K->complex) (beal_wp_win_d (beal_wp_mux_win P i)))` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `beal_wp_mux_base (P:beal_wp_mux) i`; `j:num`]
    BEAL_SENS_PROB_POS) THEN
  ABBREV_TAC `pr = beal_sens_prob N (beal_wp_mux_base (P:beal_wp_mux) i) j` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[beal_wp_mux_rad; LIB_RLOG_POS] THEN
  ABBREV_TAC `r = beal_wp_win_rms (k:K ring) A (beal_wp_mux_win P i)` THEN
  REWRITE_TAC[REAL_ARITH
   `&2 * (lp / &2 - r - ln) = lp - &2 * r - &2 * ln`] THEN
  ASM_SIMP_TAC[REAL_EXP_SUB; EXP_LOG; REAL_EXP_N] THEN
  UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD);;

let BEAL_WP_MUX_RMS_PRODUCT_SUM_IXPI = prove
 (`!(J:idx->bool) (C:idx->idx->bool) (h:idx->idx->real).
        FINITE J /\ (!i. i IN J ==> FINITE (C i))
        ==> product J (\i. sum (C i) (h i)) =
            sum (ixpi J C) (\z. product J (\i. h i (ixapp J z i)))`,
  MATCH_ACCEPT_TAC RH_PRICE_ARCH_PRODUCT_SUM_IXPI_LEMMA);;

let BEAL_WP_MUX_RMS_SUM_IXPI_COORD = prove
 (`!(J:idx->bool) X s (f:idx->real).
        FINITE J /\ FINITE X /\ s IN J
        ==> sum (ixpi J (\j:idx. X)) (\z. f (ixapp J z s)) =
            &(CARD X) pow (CARD J - 1) * sum X f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`J:idx->bool`; `\j:idx. (X:idx->bool)`;
    `\(j:idx) (x:idx). if j = s then (f:idx->real) x else &1`]
   BEAL_WP_MUX_RMS_PRODUCT_SUM_IXPI) THEN
  ASM_SIMP_TAC[PRODUCT_DELTA] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!i:idx. sum X (\x:idx. if i = s then (f:idx->real) x else &1) =
            if i = s then sum X f else &(CARD X)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[ETA_AX; SUM_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_DELETE] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[CARD_DELETE; PRODUCT_CONST; FINITE_DELETE; PRODUCT_EQ]);;

let BEAL_WP_MUX_MARGINAL = prove
 (`!A J D (N:num) (P:beal_wp_mux) b s (f:idx->real).
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\ s IN J
        ==> sum (beal_wp_mux_assign A J D N P b)
                (\x. f (ixapp J (ixfst x) s)) /
            &(CARD (beal_wp_mux_assign A J D N P b)) =
            sum (beal_cone_env_carrier A) (\x. f x) /
            &(CARD (beal_cone_env_carrier A))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_assign; ETA_AX] THEN
  ABBREV_TAC `X = beal_cone_env_carrier A` THEN
  ABBREV_TAC
   `Q = ixpi (beal_wp_mux_noise D N (P:beal_wp_mux))
             (\u:idx. beal_bose_seed b)` THEN
  SUBGOAL_THEN `FINITE (Q:idx->bool) /\ ~(Q = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPI; BEAL_WP_MUX_NOISE_FINITE; BEAL_BOSE_SEED_FINITE;
     TR_BASIC_IXPI_EQ_EMPTY; BEAL_BOSE_SEED_NONEMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_BASIC_CARD_IXPROD; TR_BASIC_IXPAIR;
    SUM_CONST; SUM_LMUL; BEAL_WP_MUX_RMS_SUM_IXPI_COORD; TR_BASIC_CARD_IXPI;
    NPRODUCT_CONST; TR_BASIC_FINITE_IXPI; GSYM REAL_OF_NUM_MUL;
    GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN `CARD (J:idx->bool) = SUC (CARD J - 1)` MP_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV) [th])] THEN
  REWRITE_TAC[real_pow] THEN
  SUBGOAL_THEN `~(&(CARD (X:idx->bool)) = &0) /\ ~(&(CARD (Q:idx->bool)) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&(CARD (X:idx->bool)) pow (CARD (J:idx->bool) - 1) = &0)`
  MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_EQ_0]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(&(CARD (X:idx->bool)) = &0)`; `~(&(CARD (Q:idx->bool)) = &0)`] THEN
  CONV_TAC REAL_FIELD);;

let BEAL_WP_MUX_CARRIER_SECOND = prove
 (`!(k:K ring) A J D (N:num) P b sg i (j:num).
        field k /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        ring_homomorphism (k,complex_ring) sg /\ i IN D /\ j < N + 1
        ==> sum (beal_wp_mux_assign A J D N P b)
                (\x. norm(sg (beal_wp_mux_carrier k J N P T i j (ixfst x)))
                     pow 2) /
            &(CARD (beal_wp_mux_assign A J D N P b)) <=
            norm(sg (beal_wp_win_d (beal_wp_mux_win P i))) pow 2 *
            beal_wp_mux_moment k A (beal_wp_mux_win P i) sg`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= beal_wp_mux_moment (k:K ring) A (beal_wp_mux_win P i) sg`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_moment; REAL_LE_DIV; SUM_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_carrier] THEN
  ASM_CASES_TAC `j = N:num` THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_0; REAL_POW_ZERO; ARITH; SUM_0;
      real_div; REAL_MUL_LZERO; REAL_LE_MUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`A:beal_env`; `J:idx->bool`; `D:idx->bool`; `N:num`; `P:beal_wp_mux`;
    `b:real`; `beal_wp_mux_page (P:beal_wp_mux) i j`;
    `\a:idx. norm((sg:K->complex)
                  (beal_wp_win_x (beal_wp_mux_win P i) a)) pow 2`]
   BEAL_WP_MUX_MARGINAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_PAGE];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[beal_wp_mux_moment; real_div;
    REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_wp_win_x (beal_wp_mux_win P i) a IN ring_carrier (k:K ring) /\
    beal_wp_win_d (beal_wp_mux_win P i) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_WIN_X_INTEGER; BEAL_WP_WIN_D_INTEGER;
                  RING_OF_INTEGERS_SUBSET; BEAL_WP_MUX_WIN];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_D_NE) THEN
  ASM_SIMP_TAC[GSYM COMPLEX_NORM_NZ] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FIELD_HOMOMORPHISM_DIV; COMPLEX_RING_DIV; COMPLEX_NORM_DIV;
               REAL_POW_DIV] THEN
  SUBGOAL_THEN
   `~(norm((sg:K->complex) (beal_wp_win_d (beal_wp_mux_win P i))) pow 2 =
      &0)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

(* The real arithmetic at the end of BEAL_WP_MUX_RMS_SLOT *)
let BEAL_WP_MUX_RMS_SLOT_ARITH = prove
 (`!R X E d2 M m0 c pb pr.
        m0 <= d2 * M /\ R * d2 = pr / E /\ c <= pb /\ &0 <= M /\
        &0 < pr /\ &0 < E /\ &0 < R /\ &0 < X
        ==> (R * X) * m0 + c * (R * d2) <= pr * ((pb + X * M) / E)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= R * d2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `pr * ((pb + X * M) / E) = (R * d2) * (pb + X * M)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN `R * d2 = pr / E` (K ALL_TAC) THEN
  MP_TAC(SPECL [`R * X`; `m0:real`; `d2 * M`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `pb:real`; `R * d2`] REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let BEAL_WP_MUX_RMS_SLOT = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e b sg i (j:num).
        number_field k /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        ring_homomorphism (k,ka) e /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,complex_ring) sg /\ i IN D /\ j < N + 1
        ==> sum (ixoption (beal_wp_mux_piece P i))
                (\t. exp(&2 * beal_wp_mux_radius k A N P
                                (RESTRICTION (ring_carrier k) (\x. sg (e x)))
                                i (ixpair (Ixn j) t)) *
                     sum (beal_wp_mux_assign A J D N P b)
                         (\x. norm(sg (beal_wp_mux_coefficient k ka J D N P e
                                         T b i (ixpair (Ixn j) t) x))
                              pow 2) /
                     &(CARD (beal_wp_mux_assign A J D N P b))) <=
            beal_sens_prob N (beal_wp_mux_base P i) j *
            beal_wp_mux_mass k A (beal_wp_mux_win P i)
              (RESTRICTION (ring_carrier k) (\x. sg (e x)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `ta = RESTRICTION (ring_carrier (k:K ring))
                     (\x. (sg:A->complex) ((e:K->A) x))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!x:K. x IN ring_carrier k ==> (ta:K->complex) x = sg ((e:K->A) x)`
  (LABEL_TAC "ta") THENL
   [EXPAND_TAC "ta" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,complex_ring) (ta:K->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_EQ; o_THM; RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  ABBREV_TAC `w = beal_wp_mux_win (P:beal_wp_mux) i` THEN
  SUBGOAL_THEN `beal_wp_win_d (w:beal_wp_win) IN ring_carrier (k:K ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_WIN_D_INTEGER; RING_OF_INTEGERS_SUBSET; BEAL_WP_MUX_WIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ixoption; SUM_CLAUSES; FINITE_IMAGE; BEAL_WP_MUX_PIECE_FINITE;
    IN_IMAGE; TR_BASIC_IXOPTION_INJ; SUM_IMAGE; o_DEF; BEAL_WP_MUX_RADIUS_CLAUSES;
    BEAL_WP_MUX_COEFFICIENT_CLAUSES] THEN
  SUBGOAL_THEN
   `sum (beal_wp_mux_assign A J D N (P:beal_wp_mux) b)
        (\x. norm((sg:A->complex)
                  ((e:K->A) (beal_wp_mux_carrier k J N P T i j (ixfst x))))
             pow 2) =
    sum (beal_wp_mux_assign A J D N (P:beal_wp_mux) b)
        (\x. norm((ta:K->complex)
                  (beal_wp_mux_carrier k J N P T i j (ixfst x))) pow 2)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; BEAL_WP_MUX_CARRIER; BEAL_WP_MUX_ASSIGN_PROJ;
     RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:idx) (x:idx).
        norm((sg:A->complex)
             (ring_mul ka ((e:K->A) (beal_wp_win_d w))
                (beal_bose_seed_value ka b
                   (ixapp (beal_wp_mux_noise D N (P:beal_wp_mux)) (ixsnd x)
                      (ixpair i (ixpair (Ixn j) a)))))) pow 2 =
        norm((ta:K->complex) (beal_wp_win_d w)) pow 2`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; BEAL_BOSE_SEED_VALUE;
      RING_HOMOMORPHISM_IN_CARRIER; COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL;
      BEAL_BOSE_SEED_NORM_EMBEDDING_VALUE; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST; BEAL_WP_MUX_PIECE_FINITE; BEAL_WP_MUX_PIECE_CARD;
    REAL_FIELD `~(n = &0) ==> (n * c) / n = c`; REAL_OF_NUM_EQ; CARD_EQ_0;
    beal_wp_mux_mass; REAL_ADD_LDISTRIB; REAL_EXP_ADD; BEAL_WP_MUX_ASSIGN_FINITE;
      BEAL_WP_MUX_ASSIGN_NONEMPTY] THEN
  MATCH_MP_TAC BEAL_WP_MUX_RMS_SLOT_ARITH THEN
  REWRITE_TAC[REAL_EXP_POS_LT; BEAL_SENS_PROB_POS; BEAL_WP_MUX_PARTS_LE] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(INST [`ta:K->complex`,`sg:K->complex`]
      (SPEC_ALL BEAL_WP_MUX_CARRIER_SECOND)) THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_WP_MUX_RAD_NORM];
    ASM_SMT_TAC[beal_wp_mux_moment; REAL_LE_DIV; SUM_POS_LE; REAL_LE_POW_2]]);;

let BEAL_WP_MUX_RMS_RIG = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e h tt b.
        number_field k /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        ring_homomorphism (k,ka) e /\
        algebraically_closed_field ka /\ ring_char ka = 0
        ==> beal_pp_rig_rms k ka D (beal_wp_mux_term N P)
              (beal_wp_mux_rig k ka A J D N P e h tt T b) e
              (beal_wp_mux_radius k A N P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_rig_rms] THEN
  EXISTS_TAC
   `\(sg:K->complex) (s:idx).
        beal_wp_mux_mass (k:K ring) A (beal_wp_mux_win P s) sg` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`sg:A->complex`; `i:idx`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_WP_MUX_RIG_CARRIER; BEAL_WP_MUX_RIG_CLAUSES; beal_wp_mux_term;
      RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_BASIC_FINITE_IXNUMS;
      TR_BASIC_FINITE_IXOPTION; BEAL_WP_MUX_PIECE_FINITE] THEN
    REWRITE_TAC[ixnums] THEN
    SIMP_TAC[SUM_IMAGE; TR_BASIC_IDX_INJ] THEN REWRITE_TAC[o_DEF] THEN
    TRANS_TAC REAL_LE_TRANS `sum {j:num | j < N + 1} (\j. beal_sens_prob N
      (beal_wp_mux_base P i) j * beal_wp_mux_mass (k:K ring) A (beal_wp_mux_win P i)
      (RESTRICTION (ring_carrier k) (\x. (sg:A->complex) ((e:K->A) x))))` THEN
    ASM_SIMP_TAC[SUM_LE; FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_WP_MUX_RMS_SLOT;
      SUM_RMUL; BEAL_SENS_SUM_PROB; REAL_MUL_LID; REAL_LE_REFL];
    ASM_SMT_TAC[BEAL_WP_MUX_MEAN_MASS; BEAL_WP_MUX_WIN]]);;

type_invention_error := false;;
