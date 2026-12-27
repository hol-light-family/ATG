(* ========================================================================= *)
(* The fee of a protocol of multiplexed sensors, the shift paid for by the   *)
(* size term, and the protocols covered by a finite set of places.           *)
(*                                                                           *)
(*   beal_wp_mux_fee k A D P          the fee of the protocol P              *)
(*   beal_wp_mux_discount P kappa i   the shift paid for by the size term    *)
(*   beal_wp_mux_covered k D P V      P is covered by the set V of places    *)
(*   BEAL_WP_MUX_WEIGHT_POS           the weights of a protocol are positive *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_multiplexing.ml: P:beal_wp_mux, D a    *)
(* set of idx, K the type of the number field k).                            *)
(* - beal_wp_mux_fee has the field k and the environment A as arguments:     *)
(*   beal_wp_win_rms k A (beal_wp_mux_win P i) needs them. The sum over D    *)
(*   is sum D (0 for an infinite D with infinite support).                   *)
(* - V is V:(K->bool)->bool, a set of finite places (elements of             *)
(*   tr_arith_fin_place k, Tensor/tr_arith_place_defs.ml), as in             *)
(*   beal_wp_test_covered; the absolute value at v is                        *)
(*   tr_arith_fin_place_abv k v. The quantifiers of beal_wp_mux_covered are  *)
(*   relative to D and to the finite places; that V is finite and consists   *)
(*   of places is a hypothesis of the statements that need it                *)
(*   (BEAL_WP_MUX_DUES_EQ, _PAYABLE of                                       *)
(*   Beal/beal_window_protocol_balance.ml).                                  *)
(* - BEAL_WP_MUX_WEIGHT_POS holds for every P and i (the sector mass and     *)
(*   the lower end of a band are positive by their types) and is stated      *)
(*   without hypotheses.                                                     *)
(* Inputs: Beal/beal_sensor_multiplexing.ml (beal_wp_mux_weight,             *)
(* beal_wp_mux_base, beal_wp_mux_win; with                                   *)
(* Beal/beal_window_price_test.ml: beal_wp_psi, beal_wp_win_rms,             *)
(* beal_wp_win_tau, beal_wp_win_d; Beal/beal_sensor_slots.ml:                *)
(* beal_sens_ratio); Beal/beal_cone_geometry.ml                              *)
(* (BEAL_CONE_SECTOR_MASS_POS).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_multiplexing.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_wp_mux_fee = new_definition
 `beal_wp_mux_fee (k:K ring) (A:beal_env) (D:idx->bool) (P:beal_wp_mux) =
    sum D (\i. beal_wp_mux_weight P i *
               (beal_wp_psi (beal_sens_ratio (beal_wp_mux_base P i)) +
                beal_wp_win_rms k A (beal_wp_mux_win P i)))`;;

(* The discount: shift paid for by the size term *)
let beal_wp_mux_discount = new_definition
 `beal_wp_mux_discount (P:beal_wp_mux) (kappa:real) (i:idx) =
    --kappa * beal_wp_win_tau (beal_wp_mux_win P i)`;;

let beal_wp_mux_covered = new_definition
 `beal_wp_mux_covered (k:K ring) (D:idx->bool) (P:beal_wp_mux)
                      (V:(K->bool)->bool) <=>
    !i v. i IN D /\ v IN tr_arith_fin_place k /\ ~(v IN V)
          ==> tr_arith_fin_place_abv k v
                (beal_wp_win_d (beal_wp_mux_win P i)) = &1`;;

let BEAL_WP_MUX_WEIGHT_POS = prove
 (`!(P:beal_wp_mux) i. &0 < beal_wp_mux_weight P i`,
  ASM_SMT_TAC[beal_wp_mux_weight; REAL_LT_DIV; BEAL_CONE_SECTOR_MASS_POS;
    BEAL_BAND_POS]);;

type_invention_error := false;;
