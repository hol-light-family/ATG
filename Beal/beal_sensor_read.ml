(* ========================================================================= *)
(* The protocol price: the window that one slot of a sensor requests, the    *)
(* reading of one sheet (its taps and the slots that the page puts on it),   *)
(* and the total price of the protocol in a scaled model.                    *)
(*                                                                           *)
(*   beal_wp_mux_slot k v kappa A P Z de i j : beal_probe                    *)
(*                                 one requested window within the protocol  *)
(*   beal_wp_mux_read k v kappa A D N P Z de s : beal_probe                  *)
(*                                 what is read on the sheet s               *)
(*   beal_wp_mux_cost k v kappa A J D N P Z de : real                        *)
(*                                 the total price of the protocol           *)
(* Theorems: BEAL_WP_MUX_SLOT, BEAL_WP_MUX_READ (slot and read are readings  *)
(* on \z. A); the congruences for the equality of protocols beal_wp_mux_eq J *)
(* D N (BEAL_WP_MUX_EQ_SLOT, _EQ_READ, _EQ_COST).                            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_multiplexing.ml for the protocol:      *)
(* P:beal_wp_mux with beal_wp_mux k A J D N P, J and D sets of idx, and the  *)
(* numbers j:num with j < N; and that of Beal/beal_window_price_read.ml for  *)
(* the readings in a scaled model).                                          *)
(* - The scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z; a  *)
(*   reading of its series on the constant family of A is a beal_probe on    *)
(*   the worlds of beal_sm_series Z with the family \z. A (z:beal_sm_iota    *)
(*   the total index); normalized.                                           *)
(* - Argument order: k, v, kappa (where the slope of a window enters), then  *)
(*   the carriers A, J, D, N that the definition needs, then P, Z, de and    *)
(*   the indices. The shift is de:idx->real, constrained on D only.          *)
(* - beal_wp_mux_slot is beal_wp_win_read at the band of the slot, its top   *)
(*   and the slope de i + beal_wp_win_slope k (beal_wp_mux_win P i) v kappa. *)
(* - beal_wp_mux_read: the reading of the taps of the sheet is               *)
(*   beal_wp_tap_list_read of Beal/beal_sensor_tap_read.ml; the sup of two   *)
(*   readings is beal_pc_read_sup; the sups over D and over the numbers      *)
(*   below N are beal_pc_read_fsup over D and over {j | j < N} (bottom for   *)
(*   an empty index set); the bottom is beal_pc_read_bot.                    *)
(* - beal_wp_mux_cost: the sum over J (sum is 0 on an infinite set with      *)
(*   infinite support) of the standard parts beal_asym_st (beal_sm_uu Z) of  *)
(*   the cost sequences on beal_sm_iota (the cost is specified up to         *)
(*   beal_asym_eq, and the standard part does not see the representative:    *)
(*   BEAL_ASYM_ST_CONG), as beal_sm_test_price.                              *)
(* Inputs: Beal/beal_sensor_tap_read.ml (beal_wp_tap_list_read; through it   *)
(* Beal/beal_sensor_multiplexing.ml and the public laws of the probe         *)
(* calculus), Beal/beal_window_price_read.ml (beal_wp_win_read,              *)
(* beal_wp_win_slope, BEAL_WP_WIN_READ).                                     *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_tap_read.ml";;
needs "Beal/beal_window_price_read.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* One requested window within the protocol. The shift de is added to the    *)
(* slope (determined by denominator, place and temperature).                 *)
let beal_wp_mux_slot = new_definition
 `beal_wp_mux_slot (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                   (P:beal_wp_mux) (Z:beal_sm) (de:idx->real) (i:idx)
                   (j:num) =
    beal_wp_win_read Z A (beal_wp_mux_win P i) (beal_wp_mux_band P i j)
      (beal_wp_mux_top P i j)
      (de i + beal_wp_win_slope k (beal_wp_mux_win P i) v kappa)`;;

(* What is read on one sheet *)
let beal_wp_mux_read = new_definition
 `beal_wp_mux_read (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                   (D:idx->bool) (N:num) (P:beal_wp_mux) (Z:beal_sm)
                   (de:idx->real) (s:idx) =
    beal_pc_read_sup
      (beal_wp_tap_list_read (beal_sm_series Z) A (beal_wp_mux_tap P s))
      (beal_pc_read_fsup (beal_sm_series Z) (\z:beal_sm_iota. A) D
         (\i. beal_pc_read_fsup (beal_sm_series Z) (\z:beal_sm_iota. A)
                {j:num | j < N}
                (\j. if beal_wp_mux_page P i j = s
                     then beal_wp_mux_slot k v kappa A P Z de i j
                     else beal_pc_read_bot (beal_sm_series Z)
                                           (\z:beal_sm_iota. A))))`;;

(* The total price of the protocol *)
let beal_wp_mux_cost = new_definition
 `beal_wp_mux_cost (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                   (J:idx->bool) (D:idx->bool) (N:num) (P:beal_wp_mux)
                   (Z:beal_sm) (de:idx->real) =
    sum J (\s. beal_asym_st (beal_sm_uu Z)
                 (beal_pc_read_cost (beal_sm_series Z) (\z:beal_sm_iota. A)
                    (beal_wp_mux_read k v kappa A D N P Z de s)))`;;

(* ------------------------------------------------------------------------- *)
(* Typing: slot and read are readings of the series of the scaled model on   *)
(* the constant family \z. A.                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_SLOT = prove
 (`!(k:K ring) v kappa A J D (N:num) P (Z:beal_sm) de i (j:num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_mux k A J D N P /\ i IN D
        ==> beal_pc_read (beal_sm_series Z) (\z. A)
                         (beal_wp_mux_slot k v kappa A P Z de i j)`,
  ASM_SMT_TAC[beal_wp_mux_slot; BEAL_WP_WIN_READ; BEAL_WP_MUX_WIN]);;

let BEAL_WP_MUX_READ = prove
 (`!(k:K ring) v kappa A J D (N:num) P (Z:beal_sm) de s.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_mux k A J D N P /\ FINITE D /\ s IN J
        ==> beal_pc_read (beal_sm_series Z) (\z. A)
                         (beal_wp_mux_read k v kappa A D N P Z de s)`,
  ASM_SMT_TAC[beal_wp_mux_read; beal_pc_envs; BEAL_SM_SERIES; BEAL_PC_READ_SUP;
    BEAL_WP_TAP_LIST_READ; BEAL_WP_MUX_TAP; BEAL_WP_TAP_LIST_MULTISET; BEAL_PC_READ_FSUP;
    FINITE_NUMSEG_LT; BEAL_PC_READ_BOT; BEAL_WP_MUX_SLOT]);;

(* ------------------------------------------------------------------------- *)
(* Congruences: slot, read and cost depend on the protocol up to the         *)
(* equality beal_wp_mux_eq J D N.                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_EQ_SLOT = prove
 (`!(k:K ring) v kappa A J D (N:num) P P' (Z:beal_sm) de i (j:num).
        beal_wp_mux_eq J D N P P' /\ i IN D /\ j < N
        ==> beal_wp_mux_slot k v kappa A P Z de i j =
            beal_wp_mux_slot k v kappa A P' Z de i j`,
  SIMP_TAC[beal_wp_mux_eq; beal_wp_mux_slot; beal_wp_mux_band]);;

let BEAL_WP_MUX_EQ_READ = prove
 (`!(k:K ring) v kappa A J D (N:num) P P' (Z:beal_sm) de s.
        beal_wp_mux_eq J D N P P' /\ s IN J
        ==> beal_wp_mux_read k v kappa A D N P Z de s =
            beal_wp_mux_read k v kappa A D N P' Z de s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_read] THEN
  SUBGOAL_THEN `beal_wp_mux_tap (P:beal_wp_mux) (s:idx) = beal_wp_mux_tap (P':beal_wp_mux) s`
  SUBST1_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_wp_mux_eq]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[beal_pc_read_fsup; FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_sm_world`; `x:beal_sm_value`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[BEAL_WP_MUX_EQ_SLOT;
    beal_wp_mux_eq]);;

let BEAL_WP_MUX_EQ_COST = prove
 (`!(k:K ring) v kappa A J D (N:num) P P' (Z:beal_sm) de.
        beal_wp_mux_eq J D N P P'
        ==> beal_wp_mux_cost k v kappa A J D N P Z de =
            beal_wp_mux_cost k v kappa A J D N P' Z de`,
  ASM_SMT_TAC[beal_wp_mux_cost; SUM_EQ; BEAL_WP_MUX_EQ_READ]);;

type_invention_error := false;;
