(* ========================================================================= *)
(* The elementary reduction of the laws beal_width_api                       *)
(* (Beal/beal_width_laws.ml) to the claims beal_width_pricing about a cold   *)
(* price: the two losses are absorbed by deducting the absolute amount       *)
(* beal_width_rho g from the output height, the gain of a step is bounded    *)
(* below, the solo taps gain at every step, and the family of a setup with   *)
(* the static constraints is good (BEAL_WIDTH_GOOD); hence for every large   *)
(* rate a good family exists (BEAL_WIDTH_PRICING_EVENTUAL).                  *)
(*                                                                           *)
(*   beal_width_rho g              the absolute amount deducted from the     *)
(*                                 output height                             *)
(*     BEAL_WIDTH_LOSS_BOUND, _GAIN_BOUND, _START_EQ                         *)
(*     BEAL_WIDTH_Q_LO, _Q_HI, _N_LO, _N_HI                                  *)
(*     BEAL_WIDTH_ABSORB, _STEP_ABSORB, _LAUNCH_ABSORB, _TOTAL               *)
(*   beal_width_solo k D P n t     the exact taps of height t on the one     *)
(*                                 leaf beal_width_setup_leaf k D P n        *)
(*     BEAL_WIDTH_SOLO_GAIN, _SOLO_BOUND                                     *)
(*     BEAL_WIDTH_GOOD, BEAL_WIDTH_PRICING_EVENTUAL                          *)
(*                                                                           *)
(* Encoding (see Beal/beal_width_gradient.ml and the files it needs).        *)
(* - The powers of a rate g are beal_rate_r g (&j) or (-- &j), with an       *)
(*   integer argument, and beal_rate_n g j; eventually in g is               *)
(*   ?g0. !g. beal_rate_le g0 g ==> ... (Beal/beal_rate.ml).                 *)
(* - The degree of K over Q is                                               *)
(*   extension_degree (subfield_generated k {},k) I.                         *)
(* - The static constraints beal_width_setup_static k D P g e, the equation  *)
(*   beal_angle_eta (beal_width_setup_angle P) =                             *)
(*   beal_rate_r g (-- &1000000000) and the claims beal_width_pricing k c    *)
(*   are hypotheses of each statement that uses them. The statements about   *)
(*   a setup P have number_field k and beal_width_setup k D P;               *)
(*   BEAL_WIDTH_ABSORB has number_field k only.                              *)
(* - A good family is beal_width_family_good k fam c g D e of                *)
(*   Beal/beal_width_laws.ml.                                                *)
(* - beal_width_solo k D P n t is a test on the environment of the packet    *)
(*   with the one leaf beal_width_setup_leaf k D P n on the index set        *)
(*   {ixunit}; the unit matrix is the term of Beal/beal_width_laws.ml, so    *)
(*   that the condition BEAL_WIDTH_FAMILY_GOOD_LAUNCH of                     *)
(*   beal_width_family_good is literally a statement about beal_width_solo.  *)
(* - In BEAL_WIDTH_GAIN_BOUND ff is a finite nonempty set of any type (only  *)
(*   its cardinal enters; the uses are at residue fields).                   *)
(* - Logarithms. log(&D) is taken under the validity of the setup (1 < D);   *)
(*   beal_width_family_good has lib_rlog(&D), equal to it by LIB_RLOG_NUM.   *)
(*   The logarithms of cardinals are taken at finite nonempty sets.          *)
(*   beal_width_loss is used at u >= beal_rate_r g (&10000000) > 0.          *)
(* - BEAL_WIDTH_PRICING_EVENTUAL gives the validity of the family beside     *)
(*   beal_width_family_good, in the form of the condition                    *)
(*   BEAL_WIDTH_API_EVENTUAL of beal_width_api.                              *)
(* Lemmas: BEAL_WIDTH_REDUCTION_MARKERS_ZERO (the markers of the empty       *)
(* multisets are the zero test: BEAL_PACKET_MARKERS_ZERO of                  *)
(* Beal/beal_packet_laws.ml, proved here because that file is not loaded),   *)
(* BEAL_WIDTH_REDUCTION_ADD_LZERO (the zero test added on the left).         *)
(* Inputs: Beal/beal_width_gradient.ml (the gradients, beal_width_gain,      *)
(* beal_width_loss, the runs, beal_width_pricing; through it                 *)
(* Beal/beal_width_setup.ml, Beal/beal_width_low.ml,                         *)
(* Beal/beal_width_laws.ml, Beal/beal_rate.ml); Beal/beal_angle_small.ml     *)
(* (BEAL_ANGLE_EXISTS_ANGLE); Beal/beal_rate_tactic.ml (BEAL_RATES_TAC, for  *)
(* the arithmetic of the powers of a rate; it loads                          *)
(* Beal/beal_rate_ladder.ml and Beal/beal_rate_upper.ml).                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_gradient.ml";;
needs "Beal/beal_angle_small.ml";;
needs "Beal/beal_rate_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Absorbing the two losses.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The two losses are absorbed by deducting this absolute amount from the    *)
(* output height in all price lower bounds                                   *)
let beal_width_rho = new_definition
 `beal_width_rho (g:beal_rate) = beal_rate_r g (-- &2000000)`;;

let BEAL_WIDTH_LOSS_BOUND = prove
 (`!g a H u.
        beal_angle_eta a = beal_rate_r g (-- &1000000000) /\
        &0 <= H /\ H <= beal_rate_r g (&500000) /\
        beal_rate_r g (&10000000) <= u /\ u <= beal_rate_r g (&200000000)
        ==> H * beal_width_loss a u <= u * beal_width_rho g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_loss; beal_width_rho] THEN
  SUBGOAL_THEN `&0 <= u` ASSUME_TAC THENL
   [MP_TAC(SPECL [`g:beal_rate`; `&10000000:int`] BEAL_RATE_R_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt u` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `u = sqrt u * sqrt u` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2];
    ALL_TAC] THEN
  ABBREV_TAC `w = sqrt u` THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `w * (H * ((&22 * beal_angle_eta a +
               &4 * (beal_angle_eta a * (w * w))) * w + &2)) <=
    w * (w * beal_rate_r g (-- &2000000))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; BEAL_RATES_TAC[]];
    REAL_ARITH_TAC]);;

let BEAL_WIDTH_GAIN_BOUND = prove
 (`!g a H (n:num) (ff:Y->bool).
        beal_angle_eta a = beal_rate_r g (-- &1000000000) /\
        &0 <= H /\ H <= beal_rate_r g (&500000) /\
        beal_rate_r g (&10000000) <= &2 * &n /\
        &2 * &n <= beal_rate_r g (&200000000) /\
        FINITE ff /\ ~(ff = {})
        ==> beal_angle_omega a * log(&(CARD ff)) *
            (&2 * &n * (H - beal_width_rho g)) <=
            beal_width_gain a n H (log(&(CARD ff)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_WIDTH_GAIN_EQ] THEN
  SUBGOAL_THEN `&0 <= beal_angle_omega a * log(&(CARD(ff:Y->bool)))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[BEAL_ANGLE_OMEGA_POS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[REAL_OF_NUM_LE;
      ARITH_RULE `1 <= c <=> ~(c = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; BEAL_WIDTH_LOSS_BOUND]);;

let BEAL_WIDTH_START_EQ = prove
 (`!(k:K ring) D P.
        number_field k /\ beal_width_setup k D P
        ==> &2 * &(extension_degree (subfield_generated k {},k) I) *
            beal_packet_leaf_width k (beal_width_setup_q P)
                                   (beal_width_setup_leaf k D P 0) =
            log(&(CARD(ring_carrier
                        (beal_width_res k (beal_width_setup_aux P)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_WIDTH_SETUP_LEAF_ZERO] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `beal_width_setup_aux (P:beal_width_setup)`; `D:num`;
    `beal_width_setup_q (P:beal_width_setup)`;
    `beal_width_setup_s (P:beal_width_setup)`] BEAL_WIDTH_SHAPE_WIDTH) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_WIDTH_SETUP_AUX; BEAL_WIDTH_SETUP_SHAPE;
                  BEAL_WIDTH_SETUP_POS];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_width_start] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  SPEC_TAC(`log(&(CARD(ring_carrier(beal_width_res (k:K ring)
                                      (beal_width_setup_aux P)))))`,
           `x:real`) THEN
  SPEC_TAC(`&(extension_degree (subfield_generated (k:K ring) {},k) I)`,
           `d:real`) THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the static constraints.                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_Q_LO = prove
 (`!(k:K ring) D P g e.
        number_field k /\ beal_width_setup k D P /\
        beal_width_setup_static k D P g e
        ==> beal_rate_r g (&10000000) <= &(beal_width_setup_q P)`,
  ASM_SMT_TAC[BEAL_WIDTH_SETUP_STATIC_Q_LO; BEAL_RATE_CAST_N]);;

let BEAL_WIDTH_Q_HI = prove
 (`!(k:K ring) D P g e.
        number_field k /\ beal_width_setup k D P /\
        beal_width_setup_static k D P g e
        ==> &(beal_width_setup_q P) <= beal_rate_r g (&100000000)`,
  ASM_SMT_TAC[BEAL_WIDTH_SETUP_STATIC_Q_HI; BEAL_RATE_CAST_N]);;

let BEAL_WIDTH_N_LO = prove
 (`!(k:K ring) D P g e i.
        number_field k /\ beal_width_setup k D P /\
        beal_width_setup_static k D P g e /\
        i IN beal_width_low_iota (beal_width_setup_l P)
        ==> beal_rate_r g (&10000000) <= &2 * &(beal_width_setup_n P i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_Q_LO) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`;
                 `i:idx`] BEAL_WIDTH_LOW_POS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_WIDTH_SETUP_LOW]; ALL_TAC] THEN
  REWRITE_TAC[beal_width_setup_n; GSYM REAL_OF_NUM_MUL;
              ARITH_RULE `0 < m <=> 1 <= m`; GSYM REAL_OF_NUM_LE] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `r <= q /\ &0 <= (m - &1) * q + m * q ==> r <= &2 * m * q`) THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let BEAL_WIDTH_N_HI = prove
 (`!(k:K ring) D P g e i.
        number_field k /\ beal_width_setup k D P /\
        beal_width_setup_static k D P g e /\
        i IN beal_width_low_iota (beal_width_setup_l P)
        ==> &2 * &(beal_width_setup_n P i) <= beal_rate_r g (&200000000)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_Q_HI) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_STATIC_M_LE) THEN
  ASM_REWRITE_TAC[beal_width_setup_n; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_LE;
    BEAL_RATE_CAST_N] THEN
  REPEAT DISCH_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_WIDTH_ABSORB = prove
 (`!(k:K ring) g t w.
        number_field k /\
        &2 * &(extension_degree (subfield_generated k {},k) I) * w <=
        beal_rate_r g (&600000)
        ==> t * &2 * &(extension_degree (subfield_generated k {},k) I) * w -
            beal_rate_r g (-- &10000) <=
            &2 * &(extension_degree (subfield_generated k {},k) I) * w *
            (t - beal_width_rho g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_width_rho] THEN
  ABBREV_TAC
   `x = &2 * &(extension_degree (subfield_generated (k:K ring) {},k) I) * w` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `x * beal_rate_r g (-- &2000000) <= beal_rate_r g (-- &10000)`
  MP_TAC THENL [BEAL_RATES_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "x" THEN REAL_ARITH_TAC);;

let BEAL_WIDTH_STEP_ABSORB = prove
 (`!(k:K ring) D P g e.
        number_field k /\ beal_width_setup k D P /\
        beal_width_setup_static k D P g e
        ==> &2 * &(extension_degree (subfield_generated k {},k) I) *
            log(&D) <= beal_rate_r g (&2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_STATIC_STEP_LOG) THEN
  BEAL_RATES_TAC[]);;

let BEAL_WIDTH_LAUNCH_ABSORB = prove
 (`!(k:K ring) D P g e (n:num).
        number_field k /\ beal_width_setup k D P /\
        beal_width_setup_static k D P g e /\
        n <= beal_rate_n g 510000
        ==> &2 * &(extension_degree (subfield_generated k {},k) I) *
            beal_packet_leaf_width k (beal_width_setup_q P)
                                   (beal_width_setup_leaf k D P n) <=
            beal_rate_r g (&600000)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_WIDTH] THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_START_EQ) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_WIDTH; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_STATIC_LAUNCH_LOG) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_STEP_ABSORB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `n <= beal_rate_n g 510000` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; BEAL_RATE_CAST_N] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&2 * &(extension_degree (subfield_generated (k:K ring) {},k) I) *
    (beal_width_start k (beal_width_setup_aux P) + &n * log(&D)) =
    log(&(CARD(ring_carrier(beal_width_res k (beal_width_setup_aux P))))) +
    &n * (&2 * &(extension_degree (subfield_generated k {},k) I) * log(&D))`
  SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; BEAL_RATES_TAC[]]);;

let BEAL_WIDTH_TOTAL = prove
 (`!(k:K ring) D P g e H.
        number_field k /\ beal_width_setup k D P /\
        beal_width_setup_static k D P g e /\
        beal_angle_eta (beal_width_setup_angle P) =
        beal_rate_r g (-- &1000000000) /\
        &0 <= H /\ H <= beal_rate_r g (&500000)
        ==> beal_angle_omega (beal_width_setup_angle P) *
            &(beal_width_setup_q P) *
            (&2 * &(extension_degree (subfield_generated k {},k) I) *
             log(&D) * (H - beal_width_rho g)) <=
            beal_width_setup_total_gain k P H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_setup_total_gain] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  TRANS_TAC REAL_LE_TRANS `sum (beal_width_low_iota (beal_width_setup_l P)) (\i.
    beal_angle_omega (beal_width_setup_angle P) * log(&(CARD(ring_carrier
    (beal_width_res (k:K ring) (beal_width_low_v (beal_width_setup_l P) i))))) * (&2
    * &(beal_width_setup_n P i) * (H - beal_width_rho g)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN
     `!i. beal_angle_omega (beal_width_setup_angle P) *
          log(&(CARD(ring_carrier
                 (beal_width_res (k:K ring)
                    (beal_width_low_v (beal_width_setup_l P) i))))) *
          (&2 * &(beal_width_setup_n P i) * (H - beal_width_rho g)) =
          (beal_angle_omega (beal_width_setup_angle P) *
           &(beal_width_setup_q P) * &2 * (H - beal_width_rho g)) *
          (&(beal_width_low_m (beal_width_setup_l P) i) *
           log(&(CARD(ring_carrier
                  (beal_width_res k
                     (beal_width_low_v (beal_width_setup_l P) i))))))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN REWRITE_TAC[beal_width_setup_n; GSYM REAL_OF_NUM_MUL] THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[SUM_LMUL; BEAL_WIDTH_LOW_LOG_SUM] THEN REAL_ARITH_TAC];
    ASM_SMT_TAC[SUM_LE; BEAL_WIDTH_LOW_FIN; BEAL_WIDTH_GAIN_BOUND;
      RING_CARRIER_NONEMPTY; BEAL_WIDTH_N_LO; BEAL_WIDTH_N_HI;
      BEAL_WIDTH_RES_FINITE; BEAL_WIDTH_LOW_V]]);;

(* ------------------------------------------------------------------------- *)
(* The solo taps.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The exact taps of height t on the one leaf beal_width_setup_leaf k D P n  *)
let beal_width_solo = new_definition
 `beal_width_solo (k:K ring) (D:num) (P:beal_width_setup) (n:num) (t:real) =
    beal_packet_taps k (beal_width_setup_q P) {ixunit}
      (beal_width_setup_packet k P (\a. beal_width_setup_leaf k D P n))
      (\a a'. if a = a' then ring_1 (ring_of_integers k)
              else ring_0 (ring_of_integers k))
      (\a. t) 0`;;

(* The markers of the empty multisets are the zero test (proved here as      *)
(* BEAL_PACKET_MARKERS_ZERO in Beal/beal_packet_laws.ml, which this file     *)
(* does not load)                                                            *)
let BEAL_WIDTH_REDUCTION_MARKERS_ZERO = prove
 (`!(k:K ring) q A P h.
        FINITE A
        ==> beal_packet_markers k q A P (\a z. 0) h = beal_wp_test_zero`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_packet_markers; BEAL_WP_MULTISET_BIND_ZERO;
    GSYM beal_wp_test_zero; BEAL_WP_TEST_SUM_APPLY; BEAL_WP_TEST_ZERO] THEN
  REWRITE_TAC[beal_wp_test_zero; NSUM_0]);;

(* The zero test added on the left *)
let BEAL_WIDTH_REDUCTION_ADD_LZERO = prove
 (`!t:beal_wp_test. beal_wp_test_add beal_wp_test_zero t = t`,
  REWRITE_TAC[beal_wp_test_add; beal_wp_test_zero; ADD_CLAUSES; ETA_AX]);;

(* At full exact-tap depth the reserve is free, so there is a gain step for  *)
(* the solo taps themselves                                                  *)
let BEAL_WIDTH_SOLO_GAIN = prove
 (`!(k:K ring) c D P (n:num) t.
        number_field k /\ beal_width_pricing k c /\
        beal_width_setup k D P /\ &0 <= t
        ==> c (beal_packet_env {ixunit}
                 (beal_width_setup_packet k P
                    (\a. beal_width_setup_leaf k D P n)))
              (beal_width_solo k D P n t) +
            beal_width_setup_total_gain k P t <=
            c (beal_packet_env {ixunit}
                 (beal_width_setup_packet k P
                    (\a. beal_width_setup_leaf k D P (n + 1))))
              (beal_width_solo k D P (n + 1) t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_width_run (k:K ring) P {ixunit}
     (t,(\a:idx. beal_width_setup_leaf k D P n),
      (\(a:idx) (a':idx). if a = a' then ring_1 (ring_of_integers k)
                          else ring_0 (ring_of_integers k)),
      (\a:idx. t),(\(a:idx) (z:beal_packet_slot). 0),t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_TUPLE; FINITE_SING; BEAL_PACKET_SLOTS_ZERO;
     RING_DET_I; RING_UNIT_1; BEAL_WIDTH_SETUP_LEAF; RING_1];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_PRICING_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`D:num`; `P:beal_width_setup`; `{ixunit}`;
    `(t,(\a:idx. beal_width_setup_leaf (k:K ring) D P n),
      (\(a:idx) (a':idx). if a = a' then ring_1 (ring_of_integers k)
                          else ring_0 (ring_of_integers k)),
      (\a:idx. t),(\(a:idx) (z:beal_packet_slot). 0),t):beal_width_run`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_PRICING_RESERVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_width_setup_q (P:beal_width_setup)`; `{ixunit}`;
    `beal_width_setup_packet (k:K ring) P
       (\a:idx. beal_width_setup_leaf k D P (n + 1))`;
    `beal_wp_test_zero:beal_wp_test`;
    `(\(a:idx) (a':idx). if a = a' then ring_1 (ring_of_integers (k:K ring))
                          else ring_0 (ring_of_integers k))`;
    `(\a:idx. t:real)`; `t:real`; `D EXP 2`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SING; BEAL_WP_TEST_ZERO; EXP_EQ_0;
      BEAL_WIDTH_SETUP_PACKET; BEAL_WIDTH_SETUP_LEAF; RING_1;
      BEAL_WIDTH_SETUP_LOW; BEAL_WIDTH_LOW_GT];
    ALL_TAC] THEN
  SIMP_TAC[beal_width_run_base; beal_width_run_core; beal_width_run_reserve;
    beal_width_run_old; beal_width_run_large; BEAL_WIDTH_RUN_CLAUSES;
    GSYM BEAL_WIDTH_SETUP_LEAF_SUCC; beal_width_solo;
    BEAL_WIDTH_REDUCTION_MARKERS_ZERO; FINITE_SING; BEAL_WIDTH_REDUCTION_ADD_LZERO;
    CARD_SING; REAL_SUB_REFL; REAL_MUL_LZERO; SUM_0; REAL_MUL_RZERO; REAL_ADD_RID;
    REAL_MUL_LID] THEN
  REAL_ARITH_TAC);;

let BEAL_WIDTH_SOLO_BOUND = prove
 (`!(k:K ring) c D P g e t (n:num).
        number_field k /\ beal_width_pricing k c /\
        beal_width_setup k D P /\
        beal_width_setup_static k D P g e /\
        beal_angle_eta (beal_width_setup_angle P) =
        beal_rate_r g (-- &1000000000) /\
        &0 <= t /\ t <= beal_rate_r g (&500000)
        ==> beal_angle_omega (beal_width_setup_angle P) *
            &(beal_width_setup_q P) *
            (&2 * &(extension_degree (subfield_generated k {},k) I) *
             beal_packet_leaf_width k (beal_width_setup_q P)
                                    (beal_width_setup_leaf k D P n) *
             (t - beal_width_rho g)) <=
            c (beal_packet_env {ixunit}
                 (beal_width_setup_packet k P
                    (\a. beal_width_setup_leaf k D P n)))
              (beal_width_solo k D P n t)`,
  REPLICATE_TAC 7 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_WIDTH_PRICING_LAUNCH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`D:num`; `P:beal_width_setup`; `t:real`]) THEN
    ASM_REWRITE_TAC[beal_width_solo; BEAL_WIDTH_SETUP_LEAF_ZERO] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS) THEN
    MP_TAC(SPEC_ALL BEAL_WIDTH_START_EQ) THEN
    ASM_REWRITE_TAC[BEAL_WIDTH_SETUP_LEAF_ZERO] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_SHAPE) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_AUX) THEN
    TRANS_TAC REAL_LE_TRANS `beal_width_gain (beal_width_setup_angle P)
      (beal_width_shape_d (beal_width_setup_s P)) t (log (&(CARD (ring_carrier
      (beal_width_res (k:K ring) (beal_width_setup_aux P))))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[BEAL_WIDTH_GAIN_LE_SEG; LOG_POS; CARD_EQ_0; BEAL_WIDTH_RES_FINITE;
        RING_CARRIER_NONEMPTY]] THEN
    MP_TAC(SPEC_ALL BEAL_WIDTH_Q_LO) THEN
    MP_TAC(SPEC_ALL BEAL_WIDTH_Q_HI) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&(beal_width_setup_q (P:beal_width_setup)) =
      &2 * &(beal_width_shape_d (beal_width_setup_s P))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_WIDTH_SHAPE_LEN];
      ALL_TAC] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`g:beal_rate`; `beal_width_setup_angle (P:beal_width_setup)`;
      `t:real`; `beal_width_shape_d (beal_width_setup_s (P:beal_width_setup))`;
      `ring_carrier (beal_width_res (k:K ring) (beal_width_setup_aux P))`]
      BEAL_WIDTH_GAIN_BOUND) THEN
    ASM_SIMP_TAC[BEAL_WIDTH_RES_FINITE; RING_CARRIER_NONEMPTY] THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rand(concl th) =
        `&2 * &(beal_width_shape_d
                  (beal_width_setup_s (P:beal_width_setup)))`)) THEN
      ASM_REWRITE_TAC[] THEN BEAL_RATES_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[ADD1] THEN
    MP_TAC(SPEC_ALL BEAL_WIDTH_SOLO_GAIN) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:K ring`; `D:num`; `P:beal_width_setup`; `g:beal_rate`;
                  `e:real`; `t:real`] BEAL_WIDTH_TOTAL) THEN
    ASM_SMT_TAC[BEAL_WIDTH_SETUP_WIDTH]]);;

(* The family of a setup with the static constraints is good for a price     *)
(* with the claims beal_width_pricing                                        *)
let BEAL_WIDTH_GOOD = prove
 (`!(k:K ring) c D P g e.
        number_field k /\ beal_width_pricing k c /\
        beal_width_setup k D P /\
        beal_width_setup_static k D P g e /\
        beal_angle_eta (beal_width_setup_angle P) =
        beal_rate_r g (-- &1000000000)
        ==> beal_width_family_good k (beal_width_setup_family k D P) c g D e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_GT) THEN
  SUBGOAL_THEN `lib_rlog(&D) = log(&D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LIB_RLOG_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= beal_angle_omega (beal_width_setup_angle P) *
          &(beal_width_setup_q (P:beal_width_setup))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; BEAL_ANGLE_OMEGA_POS; REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_width_family_good; BEAL_WIDTH_SETUP_FAMILY_CLAUSES;
                  beal_width_family_packet] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_WIDTH_SETUP_STATIC_Q_LO];
    ASM_MESON_TAC[BEAL_WIDTH_SETUP_STATIC_Q_HI];
    ASM_SMT_TAC[BEAL_WIDTH_SETUP_STAGE_CLAUSES; BEAL_WIDTH_LOW_DVD_DELTA_POW];
    ASM_MESON_TAC[BEAL_WIDTH_SETUP_STATIC_WIDTH_ZERO];
    ASM_SMT_TAC[BEAL_WIDTH_SETUP_WIDTH];
    ASM_MESON_TAC[BEAL_WIDTH_SETUP_STATIC_SHAPED];
    ASM_MESON_TAC[BEAL_WIDTH_SETUP_STATIC_TAME];
    REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `beal_angle_omega (beal_width_setup_angle P) *
      &(beal_width_setup_q (P:beal_width_setup)) * (&2 * &(extension_degree
      (subfield_generated (k:K ring) {},k) I) * beal_packet_leaf_width k
      (beal_width_setup_q P) (beal_width_setup_leaf k D P n) * (t - beal_width_rho
      g))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `(a * b) * x <= (a * b) * y ==> a * b * x <= a * b * y`) THEN
      ASM_SMT_TAC[REAL_LE_LMUL; BEAL_WIDTH_ABSORB; BEAL_WIDTH_LAUNCH_ABSORB];
      MP_TAC(SPEC_ALL BEAL_WIDTH_SOLO_BOUND) THEN
      ASM_REWRITE_TAC[beal_width_solo; beal_width_setup_packet] THEN
      DISCH_THEN MATCH_MP_TAC THEN BEAL_RATES_TAC[]];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_WIDTH_PRICING_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`D:num`; `P:beal_width_setup`; `A:idx->bool`;
      `(beal_rate_r g (&500000),
        (\a:idx. beal_width_setup_leaf (k:K ring) D P ((n:idx->num) a)),
        (B:idx->idx->K),(h:idx->real),(ss:idx->beal_packet_slot->num),
        (top:real)):beal_width_run`]) THEN
    ASM_REWRITE_TAC[BEAL_WIDTH_RUN_TUPLE] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_RATE_R_POS; BEAL_WIDTH_SETUP_LEAF];
      ALL_TAC] THEN
    REWRITE_TAC[beal_width_run_base; beal_width_run_core;
                beal_width_run_reserve; beal_width_run_old;
                beal_width_run_large; BEAL_WIDTH_RUN_CLAUSES;
                beal_width_setup_packet; BEAL_WIDTH_SETUP_LEAF_SUCC] THEN
    MATCH_MP_TAC(REAL_ARITH `s <= t ==> x + t <= y ==> x + s <= y`) THEN
  MATCH_MP_TAC(REAL_ARITH
     `n * (a * b * x) <= n * y ==> a * b * n * x <= n * y`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `beal_angle_omega (beal_width_setup_angle P) *
      &(beal_width_setup_q (P:beal_width_setup)) * (&2 * &(extension_degree
      (subfield_generated (k:K ring) {},k) I) * log(&D) * (beal_rate_r g (&500000) -
      beal_width_rho g))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `(a * b) * x <= (a * b) * y ==> a * b * x <= a * b * y`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BEAL_WIDTH_ABSORB THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL BEAL_WIDTH_STEP_ABSORB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN BEAL_RATES_TAC[];
      ASM_SIMP_TAC[BEAL_WIDTH_TOTAL; REAL_LE_REFL; BEAL_RATE_R_POS;
        REAL_LT_IMP_LE]]]);;

let BEAL_WIDTH_PRICING_EVENTUAL = prove
 (`!(k:K ring) c D e.
        number_field k /\ beal_width_pricing k c /\ 1 < D /\ &0 < e
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> ?fam. beal_width_family k fam /\
                               beal_width_family_good k fam c g D e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&1 / &10` BEAL_RATE_SMALL) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\g. !a. ?P. beal_width_setup (k:K ring) D P /\
                 beal_width_setup_angle P = a /\
                 beal_width_setup_static k D P g e`;
    `\g. beal_rate_r g (-- &1) <= &1 / &10`] BEAL_RATE_EVENTUALLY_AND) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_EXISTS_SETUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(SPEC `beal_rate_r g (-- &1000000000)` BEAL_ANGLE_EXISTS_ANGLE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_R_POS; BEAL_RATE_R_MONOTONE];
    DISCH_THEN(X_CHOOSE_TAC `a:beal_angle`)] THEN
  ASM_SMT_TAC[BEAL_WIDTH_SETUP_FAMILY; BEAL_WIDTH_GOOD]);;

type_invention_error := false;;
