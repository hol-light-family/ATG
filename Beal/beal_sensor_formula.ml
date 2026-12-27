(* ========================================================================= *)
(* The sensor formula: the raw cost of the rig of a protocol is, to within   *)
(* eps for all sufficiently large T and uniformly in the laboratory, the     *)
(* baseline plus the protocol price minus a correction; and the protocol     *)
(* price is bounded uniformly in the scaled model.                           *)
(*                                                                           *)
(*   beal_wp_mux_correction k D N P v kappa be                               *)
(*                                 the correction                            *)
(*   beal_wp_mux_raw k ka A J D N P h tt live Z b e sg z : I->real           *)
(*                                 the raw cost: the cost of the rig in each *)
(*                                 laboratory                                *)
(*   beal_wp_mux_formula (:A) (:B) (:I) k A J D N P                          *)
(*                                 the formula for the protocol P            *)
(*   beal_wp_mux_bounded (:B) (:I) k A J D N P                               *)
(*                                 the bound of the protocol price of P      *)
(*   Theorems: BEAL_WP_MUX_FORMULA_APPLY, BEAL_WP_MUX_BOUNDED_APPLY (the     *)
(*   unfoldings in prenex form: the projections of the two predicates). (The *)
(*   theorem BEAL_WP_MUX_BOUNDED is in Beal/beal_sensor_bounded.ml.)         *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_power_sensors.ml for the protocol, the *)
(* terms and the rig; of Beal/beal_sensor_read.ml for the protocol price).   *)
(* - be:idx->num->real is constrained on D and j < N + 1; the sums over the  *)
(*   sensors and the slots are sum D and sum {j | j < N + 1}.                *)
(* - A scaled model is Z:beal_sm (types K, B, I) with                        *)
(*   beal_sm_scaled_model k v kappa Z; b:I->real; an asymptotic quantity is  *)
(*   its representative, a sequence I->real, and the order is                *)
(*   beal_asym_le (beal_sm_u Z); a constant a is \i. a; the absolute value   *)
(*   is the pointwise absolute value of the representative (the two          *)
(*   inequalities x <= eps and -x <= eps hold eventually together). The      *)
(*   conclusion of beal_wp_mux_formula is, literally, the unfolding of       *)
(*   beal_asym_near (beal_sm_u Z) (\i. raw i - baseline i) c eps of          *)
(*   Beal/beal_window_protocol_near.ml, which                                *)
(*   Beal/beal_window_protocol_main.ml derives from it.                      *)
(* - The field of the sensors is ka:A ring with                              *)
(*   algebraically_closed_field ka /\ ring_char ka = 0; e:K->A with          *)
(*   ring_homomorphism (k,ka) e; sg:A->B with                                *)
(*   ring_homomorphism (ka,beal_sm_ring Z) sg; that sg after e is the        *)
(*   embedding of the model is                                               *)
(*   !x. x IN ring_carrier k ==> sg (e x) = beal_sm_emb Z x (equality of     *)
(*   maps on the carrier); the sensor variables are z:I->idx->idx->B with    *)
(*   z i s t IN ring_carrier (beal_sm_ring Z) for s IN D and                 *)
(*   t IN beal_wp_mux_term N P s; for all sufficiently large T is            *)
(*   eventually .. at_posinfinity.                                           *)
(* - raw at the index i is beal_pp_rig_cost D (beal_wp_mux_term N P) of the  *)
(*   rig beal_wp_mux_rig k ka A J D N P e h tt live (b i) at the price       *)
(*   beal_lm_pm (beal_sm_lab Z i).                                           *)
(* - beal_wp_mux_formula and beal_wp_mux_bounded are about all scaled models *)
(*   at v, kappa (types B, I), and beal_wp_mux_formula about all             *)
(*   algebraically closed fields ka (type A): a HOL definition cannot        *)
(*   quantify over types, so the types are phantom arguments (:A) (:B) (:I), *)
(*   first (as for beal_wp_test_price_at and beal_wp_system). A statement    *)
(*   about them is polymorphic in these types; fix them by INST_TYPE before  *)
(*   ISPECL, or use MATCH_MP.                                                *)
(* THE SENSOR FORMULA ITSELF (both predicates, for every protocol)           *)
(* quantifies over all types: it is not a HOL constant. It is the theorem of *)
(* Beal/beal_sensor_main.ml:                                                 *)
(*   BEAL_WP_SENSOR_FORMULA                                                  *)
(*     !(k:K ring) A J D (N:num) P.                                          *)
(*        number_field k /\ FINITE (beal_cone_env_carrier A) /\              *)
(*        ~(beal_cone_env_carrier A = {}) /\ FINITE J /\ FINITE D /\         *)
(*        beal_wp_mux k A J D N P                                            *)
(*        ==> beal_wp_mux_formula (:A) (:B) (:I) k A J D N P /\              *)
(*            beal_wp_mux_bounded (:B) (:I) k A J D N P                      *)
(* HOW A FILE ABOVE USES IT:                                                 *)
(*  1. A theorem that proves one of the two predicates for the protocol P of *)
(*     its statement (BEAL_WP_MUX_BOUNDED of Beal/beal_sensor_bounded.ml,    *)
(*     BEAL_WP_MUX_FORMULA_LIMIT of Beal/beal_sensor_formula_limit.ml)       *)
(*     concludes beal_wp_mux_bounded (:B) (:I) k A J D N P, resp.            *)
(*     beal_wp_mux_formula (:A) (:B) (:I) k A J D N P, under the typing of   *)
(*     P; it unfolds the predicate (the definition, or the converse of the   *)
(*     theorems .._APPLY). Such a file needs this file only.                 *)
(*  2. A theorem that uses the sensor formula                                *)
(*     (Beal/beal_window_protocol_main.ml) has the typing hypotheses only.   *)
(*     In its proof the two conjuncts of BEAL_WP_SENSOR_FORMULA at P (and at *)
(*     scaled copies of P: typing by BEAL_WP_MUX_SCALE) are used through     *)
(*     BEAL_WP_MUX_FORMULA_APPLY and BEAL_WP_MUX_BOUNDED_APPLY. The file     *)
(*     needs Beal/beal_sensor_main.ml.                                       *)
(*  3. The sensor files Beal/beal_sensor_bracket.ml,                         *)
(*     Beal/beal_sensor_readings.ml, Beal/beal_sensor_phase.ml load this     *)
(*     file and do not use the sensor formula.                               *)
(* Inputs: Beal/beal_sensor_read.ml (beal_wp_mux_cost; with it               *)
(* Beal/beal_window_price_read.ml: beal_wp_win_slope),                       *)
(* Beal/beal_sensor_baseline.ml (beal_wp_mux_baseline; through it            *)
(* Beal/beal_sensor_power_sensors.ml: beal_wp_mux_rig, beal_wp_mux_term,     *)
(* beal_wp_mux_score), Beal/beal_power_price_cost.ml (beal_pp_rig_cost).     *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_read.ml";;
needs "Beal/beal_sensor_baseline.ml";;
needs "Beal/beal_power_price_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The correction and the raw cost.                                          *)
(* ------------------------------------------------------------------------- *)

(* The correction: the amount subtracted from (baseline plus protocol        *)
(* price). Per sensor this is proportional to the slope plus a geometrically *)
(* weighted average.                                                         *)
let beal_wp_mux_correction = new_definition
 `beal_wp_mux_correction (k:K ring) (D:idx->bool) (N:num) (P:beal_wp_mux)
                         (v:K->bool) (kappa:real) (be:idx->num->real) =
    sum D (\i. beal_wp_mux_weight P i *
               (sum {j:num | j < N + 1}
                    (\j. beal_sens_prob N (beal_wp_mux_base P i) j * be i j) +
                beal_wp_win_slope k (beal_wp_mux_win P i) v kappa))`;;

(* The raw cost: the cost of the rig in each laboratory *)
let beal_wp_mux_raw = new_definition
 `beal_wp_mux_raw (k:K ring) (ka:A ring) (A:beal_env) (J:idx->bool)
                  (D:idx->bool) (N:num) (P:beal_wp_mux) (h:real) (tt:real)
                  (live:bool) (Z:beal_sm) (b:I->real) (e:K->A) (sg:A->B)
                  (z:I->idx->idx->B) =
    \i:I. beal_pp_rig_cost D (beal_wp_mux_term N P)
            (beal_wp_mux_rig k ka A J D N P e h tt live (b i))
            (beal_lm_pm (beal_sm_lab Z i)) sg (z i)`;;

(* ------------------------------------------------------------------------- *)
(* The two predicates on a protocol (phantom types: the field F of the       *)
(* sensors, the arena and the index type of the scaled models).              *)
(* ------------------------------------------------------------------------- *)

(* The formula: compute the raw cost to within eps for all sufficiently      *)
(* large T, uniformly in the laboratory. The seed parameter b need only      *)
(* agree with the zoom up to a positive factor. z gives the sensor           *)
(* variables; any realizations at the specified valuations will do.          *)
let beal_wp_mux_formula = new_definition
 `beal_wp_mux_formula (ua:A->bool) (ub:B->bool) (ui:I->bool) (k:K ring)
                      (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                      (P:beal_wp_mux) <=>
    !v kappa h.
       v IN tr_arith_fin_place k /\ &0 < h
       ==> !de be eps.
              &0 < eps
              ==> eventually
                   (\tt. !live (Z:beal_sm) (b:I->real).
                           beal_sm_scaled_model k v kappa Z /\
                           (?g. &0 < g /\ !i. beal_sm_b Z i = g * b i)
                           ==> !(ka:A ring) e sg.
                                 algebraically_closed_field ka /\
                                 ring_char ka = 0 /\
                                 ring_homomorphism (k,ka) e /\
                                 ring_homomorphism (ka,beal_sm_ring Z) sg /\
                                 (!x. x IN ring_carrier k
                                      ==> sg (e x) = beal_sm_emb Z x)
                                 ==> !z. (!i s t.
                                            s IN D /\
                                            t IN beal_wp_mux_term N P s
                                            ==> z i s t IN
                                                ring_carrier (beal_sm_ring Z) /\
                                                beal_cone_pm_av
                                                  (beal_lm_pm (beal_sm_lab Z i))
                                                  (z i s t) =
                                                exp(--(beal_wp_mux_score P h
                                                         tt de be s t /
                                                       beal_sm_b Z i)))
                                         ==> beal_asym_le (beal_sm_u Z)
                                               (\i. abs(beal_wp_mux_raw k ka A
                                                          J D N P h tt live Z
                                                          b e sg z i -
                                                        beal_wp_mux_baseline A
                                                          J D N P h tt Z b i -
                                                        ((if live
                                                          then beal_wp_mux_cost
                                                                 k v kappa A J
                                                                 D N P Z de
                                                          else &0) -
                                                         beal_wp_mux_correction
                                                           k D N P v kappa
                                                           be)))
                                               (\i. eps))
                   at_posinfinity`;;

(* Uniform bound on the protocol price *)
let beal_wp_mux_bounded = new_definition
 `beal_wp_mux_bounded (ub:B->bool) (ui:I->bool) (k:K ring) (A:beal_env)
                      (J:idx->bool) (D:idx->bool) (N:num)
                      (P:beal_wp_mux) <=>
    !v kappa de.
       v IN tr_arith_fin_place k
       ==> ?M. !(Z:beal_sm).
                 beal_sm_scaled_model k v kappa Z
                 ==> abs(beal_wp_mux_cost k v kappa A J D N P Z de) <= M`;;

(* The unfolding of beal_wp_mux_formula in prenex form (its projection) *)
let BEAL_WP_MUX_FORMULA_APPLY = prove
 (`!(k:K ring) A J D (N:num) P.
        beal_wp_mux_formula (:A) (:B) (:I) k A J D N P
        ==> !v kappa h de be eps.
               v IN tr_arith_fin_place k /\ &0 < h /\ &0 < eps
               ==> eventually
                    (\tt. !live (Z:beal_sm) (b:I->real) (ka:A ring) e sg z.
                            beal_sm_scaled_model k v kappa Z /\
                            (?g. &0 < g /\ !i. beal_sm_b Z i = g * b i) /\
                            algebraically_closed_field ka /\
                            ring_char ka = 0 /\
                            ring_homomorphism (k,ka) e /\
                            ring_homomorphism (ka,beal_sm_ring Z) sg /\
                            (!x. x IN ring_carrier k
                                 ==> sg (e x) = beal_sm_emb Z x) /\
                            (!i s t.
                               s IN D /\ t IN beal_wp_mux_term N P s
                               ==> z i s t IN ring_carrier (beal_sm_ring Z) /\
                                   beal_cone_pm_av
                                     (beal_lm_pm (beal_sm_lab Z i)) (z i s t) =
                                   exp(--(beal_wp_mux_score P h tt de be s t /
                                          beal_sm_b Z i)))
                            ==> beal_asym_le (beal_sm_u Z)
                                  (\i. abs(beal_wp_mux_raw k ka A J D N P h tt
                                             live Z b e sg z i -
                                           beal_wp_mux_baseline A J D N P h tt
                                             Z b i -
                                           ((if live
                                             then beal_wp_mux_cost k v kappa A
                                                    J D N P Z de
                                             else &0) -
                                            beal_wp_mux_correction k D N P v
                                              kappa be)))
                                  (\i. eps))
                    at_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_mux_formula] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:K->bool`; `kappa:real`; `h:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`de:idx->real`; `be:idx->num->real`; `eps:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SMT_TAC[]);;

(* The unfolding of beal_wp_mux_bounded (its projection) *)
let BEAL_WP_MUX_BOUNDED_APPLY = prove
 (`!(k:K ring) A J D (N:num) P.
        beal_wp_mux_bounded (:B) (:I) k A J D N P
        ==> !v kappa de.
               v IN tr_arith_fin_place k
               ==> ?M. !(Z:beal_sm).
                         beal_sm_scaled_model k v kappa Z
                         ==> abs(beal_wp_mux_cost k v kappa A J D N P Z de)
                             <= M`,
  REWRITE_TAC[beal_wp_mux_bounded]);;

type_invention_error := false;;
