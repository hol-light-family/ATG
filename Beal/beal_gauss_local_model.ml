(* ========================================================================= *)
(* Zoom laboratories of a Gauss system: the scaled model built on the        *)
(* cold-simulating samples of a zoom (at positive, vanishing temperatures),  *)
(* the scaled model attached to a thermal zoom sample, and the change of     *)
(* units of a scaled model.                                                  *)
(*                                                                           *)
(*   beal_gauss_zoom_cold_lab k i S Q v                                      *)
(*                              the cold laboratory of the zoom Q            *)
(*   beal_gauss_zoom_thermal_lab k i S Q v kappa z                           *)
(*                              the thermal laboratory attached to the       *)
(*                              thermal zoom sample z                        *)
(*   beal_sm_scale k v Z g      the scaled model Z after the change of units *)
(*                              by g                                         *)
(*   BEAL_GAUSS_ZOOM_COLD_LAB, _THERMAL_LAB, BEAL_SM_SCALE                   *)
(*                              these are scaled models, at kappa = 0, at    *)
(*                              kappa, and at the kappa of the given model   *)
(*   BEAL_GAUSS_ZOOM_COLD_LAB_PRICE, _THERMAL_LAB_PRICE, BEAL_SM_SCALE_PRICE *)
(*                              the prices of their laboratories             *)
(*   BEAL_GAUSS_ZOOM_TENDSTO_B_REAL, _B_POS_REAL, _THERMAL_BT                *)
(*                              the scales of a zoom as reals                *)
(*   BEAL_GAUSS_SYSTEM_HAS_QBAR, BEAL_SM_HAS_QBAR_FOR_SCALE                  *)
(*                              the algebraic numbers map into the arena     *)
(*                              field of a system and into the ring of a     *)
(*                              scaled model                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Systems and zooms: Beal/beal_gauss_system.ml (the tuples S:beal_gsys,   *)
(*   Q:beal_gzoom; the index type of a zoom is the type variable J). Scaled  *)
(*   models: Beal/beal_scaled_model.ml (Z:beal_sm with beal_sm_scaled_model  *)
(*   k v kappa Z), built by beal_sm_of_prices k v emb u P b t                *)
(*   (Beal/beal_scaled_model_construction.ml; that the result is a scaled    *)
(*   model is BEAL_SM_OF_PRICES, under its hypotheses). The scaled models of *)
(*   this file have the index type J of the zoom.                            *)
(* - The embedding is \x. emb (i x), with emb the embedding of the arena of  *)
(*   S; the scale of the zoom at j as a real is &(beal_gauss_zoom_b Q j);    *)
(*   the laboratory price of S at a cold sample of the zoom is               *)
(*   beal_gauss_system_lab S v (beal_gauss_zoom_t Q j)                       *)
(*   (beal_gauss_zoom_cold Q v j), at a thermal sample                       *)
(*   beal_gauss_system_lab S v (kappa / &(beal_gauss_zoom_b Q j))            *)
(*   (beal_gauss_zoom_pr Q v kappa z j).                                     *)
(* - The definitions take what beal_sm_of_prices needs first: the field k    *)
(*   and the map i for the laboratories of a zoom, k and the place v for the *)
(*   change of units. The place v and kappa are arguments of                 *)
(*   beal_gauss_zoom_thermal_lab; &0 < kappa and &0 < g are hypotheses of    *)
(*   BEAL_GAUSS_ZOOM_THERMAL_LAB and BEAL_SM_SCALE.                          *)
(* - That the algebraic numbers map into a field kb is                       *)
(*   ?h. ring_homomorphism (algebraic_numbers,kb) h (as in                   *)
(*   Beal/beal_local_model.ml); that ka has                                  *)
(*   characteristic zero and is algebraically closed is ring_char ka = 0,    *)
(*   algebraically_closed_field ka.                                          *)
(* - The price of the laboratory i of a scaled model Z is                    *)
(*   beal_lm_pm (beal_sm_lab Z i); that a real family tends to infinity is   *)
(*   lib_tendsto .. at_posinfinity.                                          *)
(* Inputs: Beal/beal_gauss_system.ml, Beal/beal_scaled_model_construction.ml *)
(* (through it Beal/beal_scaled_model.ml,                                    *)
(* Beal/beal_local_model_construction.ml); ANT/algebraic_numbers.ml.         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_system.ml";;
needs "Beal/beal_scaled_model_construction.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The scales of a zoom as reals.                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_ZOOM_TENDSTO_B_REAL = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom).
        beal_gauss_zoom k S Q
        ==> lib_tendsto (\j. &(beal_gauss_zoom_b Q j)) (beal_gauss_zoom_u Q)
                        at_posinfinity`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_GAUSS_ZOOM_TENDSTO_B) THEN
  REWRITE_TAC[BEAL_COUNTABLE_TENDSTO_SEQUENTIALLY;
              BEAL_COUNTABLE_TENDSTO_POSINFINITY] THEN
  DISCH_TAC THEN X_GEN_TAC `c:real` THEN
  MP_TAC(SPEC `c:real` REAL_ARCH_SIMPLE) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let BEAL_GAUSS_ZOOM_B_POS_REAL = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) j.
        beal_gauss_zoom k S Q ==> &0 < &(beal_gauss_zoom_b Q j)`,
  ASM_SMT_TAC[BEAL_GAUSS_ZOOM_B_POS]);;

let BEAL_GAUSS_ZOOM_THERMAL_BT = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) kappa j.
        beal_gauss_zoom k S Q
        ==> &(beal_gauss_zoom_b Q j) * (kappa / &(beal_gauss_zoom_b Q j)) =
            kappa`,
  ASM_SMT_TAC[REAL_DIV_LMUL; BEAL_GAUSS_ZOOM_B_POS_REAL]);;

(* ------------------------------------------------------------------------- *)
(* The algebraic numbers map into the arena field of a system.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_SYSTEM_HAS_QBAR = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_system k ka i S /\
        ring_char ka = 0 /\ algebraically_closed_field ka
        ==> ?h. ring_homomorphism
                  (algebraic_numbers,beal_gauss_system_ring S) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
  REWRITE_TAC[beal_gauss_arena] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `ka:A ring`]
    PRIME_SUBFIELD_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:complex->A`) THEN
  MP_TAC(ISPECL
   [`subfield_generated complex_ring {}`; `algebraic_numbers`; `ka:A ring`;
    `I:complex->complex`; `g:complex->A`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_SMT_TAC[ALGEBRAIC_NUMBERS_CLOSURE; RING_HOMOMORPHISM_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* The laboratories of a zoom.                                               *)
(* ------------------------------------------------------------------------- *)

(* The cold zoom laboratory, built on the cold-simulating samples (so at     *)
(* positive temperatures)                                                    *)
let beal_gauss_zoom_cold_lab = new_definition
 `beal_gauss_zoom_cold_lab (k:K ring) (i:K->A) (S:beal_gsys)
                           (Q:beal_gzoom) (v:K->bool) =
    beal_sm_of_prices k v
      (\x. beal_gauss_arena_emb (beal_gauss_system_arena S) (i x))
      (beal_gauss_zoom_u Q)
      (\j. beal_gauss_system_lab S v (beal_gauss_zoom_t Q j)
                                 (beal_gauss_zoom_cold Q v j))
      (\j. &(beal_gauss_zoom_b Q j))
      (beal_gauss_zoom_t Q)`;;

(* The cold laboratory is a scaled model at kappa = 0                        *)
let BEAL_GAUSS_ZOOM_COLD_LAB = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v IN tr_arith_fin_place k
        ==> beal_sm_scaled_model k v (&0)
              (beal_gauss_zoom_cold_lab k i S Q v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_zoom_cold_lab] THEN
  MATCH_MP_TAC BEAL_SM_OF_PRICES THEN
  EXISTS_TAC `beal_gauss_system_ring (S:beal_gsys)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_CHAR_ZERO) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
  REWRITE_TAC[beal_gauss_arena] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LT_REFL; BEAL_GAUSS_SYSTEM_HAS_QBAR; BEAL_GAUSS_ZOOM_U;
               BEAL_GAUSS_ZOOM_B_POS_REAL; BEAL_GAUSS_ZOOM_T_POS;
               BEAL_GAUSS_ZOOM_TENDSTO_B_REAL; BEAL_GAUSS_ZOOM_TENDSTO_T] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; o_DEF; BEAL_GAUSS_SYSTEM_LAB;
    BEAL_GAUSS_ZOOM_COLD; BEAL_GAUSS_SYSTEM_AV_BASE; BEAL_GAUSS_ZOOM_T_POS]);;

(* The thermal zoom laboratory attached to a thermal zoom sample z in        *)
(* beal_gauss_zoom_z Q v kappa                                               *)
let beal_gauss_zoom_thermal_lab = new_definition
 `beal_gauss_zoom_thermal_lab (k:K ring) (i:K->A) (S:beal_gsys)
                              (Q:beal_gzoom) (v:K->bool) (kappa:real)
                              (z:ZT) =
    beal_sm_of_prices k v
      (\x. beal_gauss_arena_emb (beal_gauss_system_arena S) (i x))
      (beal_gauss_zoom_u Q)
      (\j. beal_gauss_system_lab S v (kappa / &(beal_gauss_zoom_b Q j))
                                 (beal_gauss_zoom_pr Q v kappa z j))
      (\j. &(beal_gauss_zoom_b Q j))
      (\j. kappa / &(beal_gauss_zoom_b Q j))`;;

(* The thermal laboratory is a scaled model at kappa                         *)
let BEAL_GAUSS_ZOOM_THERMAL_LAB = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v kappa z.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        z IN beal_gauss_zoom_z Q v kappa
        ==> beal_sm_scaled_model k v kappa
              (beal_gauss_zoom_thermal_lab k i S Q v kappa z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_zoom_thermal_lab] THEN
  MATCH_MP_TAC BEAL_SM_OF_PRICES THEN
  EXISTS_TAC `beal_gauss_system_ring (S:beal_gsys)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_CHAR_ZERO) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
  REWRITE_TAC[beal_gauss_arena] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REALLIM_CONST; BEAL_GAUSS_SYSTEM_HAS_QBAR;
               BEAL_GAUSS_ZOOM_U; BEAL_GAUSS_ZOOM_TENDSTO_B_REAL;
                 BEAL_GAUSS_ZOOM_B_POS_REAL; BEAL_GAUSS_ZOOM_THERMAL_BT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; o_DEF];
    ASM_SIMP_TAC[BEAL_GAUSS_SYSTEM_LAB; BEAL_GAUSS_ZOOM_PR];
    ASM_SIMP_TAC[BEAL_GAUSS_SYSTEM_AV_BASE; REAL_LT_DIV; BEAL_GAUSS_ZOOM_PR;
      BEAL_GAUSS_ZOOM_B_POS_REAL]]);;

let BEAL_GAUSS_ZOOM_COLD_LAB_PRICE = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) v j.
        beal_lm_pm (beal_sm_lab (beal_gauss_zoom_cold_lab k i S Q v) j) =
        beal_gauss_system_lab S v (beal_gauss_zoom_t Q j)
                              (beal_gauss_zoom_cold Q v j)`,
  REWRITE_TAC[beal_gauss_zoom_cold_lab; BEAL_SM_OF_PRICES_LAB_PM]);;

let BEAL_GAUSS_ZOOM_THERMAL_LAB_PRICE = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) v kappa z j.
        beal_lm_pm (beal_sm_lab
                      (beal_gauss_zoom_thermal_lab k i S Q v kappa z) j) =
        beal_gauss_system_lab S v (kappa / &(beal_gauss_zoom_b Q j))
                              (beal_gauss_zoom_pr Q v kappa z j)`,
  REWRITE_TAC[beal_gauss_zoom_thermal_lab; BEAL_SM_OF_PRICES_LAB_PM]);;

(* ------------------------------------------------------------------------- *)
(* Change of units of a scaled model.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_HAS_QBAR_FOR_SCALE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> ?h. ring_homomorphism (algebraic_numbers,beal_sm_ring Z) h`,
  ASM_SMT_TAC[BEAL_SM_LAB; BEAL_SM_LAB_RING; BEAL_LM_HAS_QBAR]);;

(* Change of units: preserves the arena field, the outer index and the       *)
(* prices up to rescaling, rebuilds the inner laboratory data                *)
let beal_sm_scale = new_definition
 `beal_sm_scale (k:K ring) (v:K->bool) (Z:beal_sm) (g:real) =
    beal_sm_of_prices k v (beal_sm_emb Z) (beal_sm_u Z)
      (\i. beal_cone_pm_scale (beal_lm_pm (beal_sm_lab Z i)) g)
      (\i. g * beal_sm_b Z i)
      (\i. beal_sm_t Z i / g)`;;

(* The rescaled model is a scaled model at the same kappa                    *)
let BEAL_SM_SCALE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g.
        beal_sm_scaled_model k v kappa Z /\ &0 < g
        ==> beal_sm_scaled_model k v kappa (beal_sm_scale k v Z g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sm_scale] THEN
  MATCH_MP_TAC BEAL_SM_OF_PRICES THEN
  EXISTS_TAC `beal_sm_ring (Z:beal_sm)` THEN
  SUBGOAL_THEN `~(g = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. (g * beal_sm_b (Z:beal_sm) i) * (beal_sm_t Z i / g) =
          beal_sm_b Z i * beal_sm_t Z i`
  ASSUME_TAC THENL
   [GEN_TAC THEN UNDISCH_TAC `~(g = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PM_SCALE_RING; BEAL_CONE_PM_SCALE_AV;
               BEAL_SM_NUMBER_FIELD; BEAL_SM_FIN_PLACE; BEAL_SM_CHAR_ZERO;
               BEAL_SM_EMB; BEAL_SM_HAS_QBAR_FOR_SCALE; BEAL_SM_U;
               BEAL_SM_TENDSTO_BT; BEAL_SM_BT_EQ; REAL_LT_MUL; REAL_LT_DIV;
               BEAL_SM_B_POS; BEAL_SM_T_POS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_SCALE; BEAL_SM_LAB; BEAL_LM_PM; BEAL_SM_LAB_RING];
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_TENDSTO_B) THEN
    REWRITE_TAC[BEAL_COUNTABLE_TENDSTO_POSINFINITY] THEN
    DISCH_TAC THEN X_GEN_TAC `c:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c / g`) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; REAL_LE_LDIV_EQ];
    ASM_SMT_TAC[BEAL_SM_AV_EMB; real_div; RPOW_RPOW; TR_ARITH_FIN_PLACE_ABV;
      BEAL_SM_NUMBER_FIELD; BEAL_SM_FIN_PLACE; ABSOLUTE_VALUE_POS]]);;

let BEAL_SM_SCALE_PRICE = prove
 (`!(k:K ring) v (Z:beal_sm) g i.
        beal_lm_pm (beal_sm_lab (beal_sm_scale k v Z g) i) =
        beal_cone_pm_scale (beal_lm_pm (beal_sm_lab Z i)) g`,
  REWRITE_TAC[beal_sm_scale; BEAL_SM_OF_PRICES_LAB_PM]);;

type_invention_error := false;;
