(* ========================================================================= *)
(* The interpretation of bare taps: the joint reading of all taps            *)
(* of a tap list.                                                            *)
(*                                                                           *)
(*   beal_wp_tap_list_read L A t : beal_probe                                *)
(*                                 the joint reading of the taps of t        *)
(*   Theorems: BEAL_WP_TAP_LIST_READ (it is a reading),                      *)
(*   BEAL_WP_TAP_LIST_READ_ZERO, _READ_ASK, _READ_ADD (the                   *)
(*   reading of the zero list, of beal_wp_tap_list_ask, of a sum of two tap  *)
(*   lists).                                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A series is L:beal_series with beal_pc_series L; an environment is      *)
(*   A:beal_env, and the constant family of environments is (\i. A); where a *)
(*   statement needs it the carrier beal_cone_env_carrier A is FINITE and    *)
(*   nonempty (this makes beal_pc_envs (\i. A)). A reading is a beal_probe   *)
(*   (a normalized predicate on worlds and values).                          *)
(* - The supremum of the tap readings of a list (bottom for the empty list)  *)
(*   is beal_pc_read_fsup over the support of the list (a supremum does not  *)
(*   see multiplicities); the binary supremum is beal_pc_read_sup and bottom *)
(*   is beal_pc_read_bot L (\i. A).                                          *)
(* - The tap of a bare tap b is beal_pc_read_tap L (\i. A) (beal_cone_up     *)
(*   (beal_wp_bare_tap_h b)) (\i. beal_wp_bare_tap_f b), with                *)
(*   beal_wp_bare_tap_f b the class function of the tap                      *)
(*   (Beal/beal_sensor_multiplexing.ml); BEAL_WP_TAP_LIST_READ_ASK compares  *)
(*   it with the tap of the function f itself: the two have the same kernel  *)
(*   on the carrier, and the equation is the law                             *)
(*   BEAL_SENS_SUPPORT_READ_TAP_KERNEL of                                    *)
(*   Beal/beal_sensor_support_tap_kernel.ml.                                 *)
(* - BEAL_WP_TAP_LIST_READ_ZERO and _READ_ADD hold for all arguments (no     *)
(*   series, no finiteness: they are identities of the predicates).          *)
(* Inputs: Beal/beal_sensor_multiplexing.ml;                                 *)
(* Beal/beal_probe_calculus_definitions.ml;                                  *)
(* Beal/beal_probe_calculus_reading_laws.ml for the typing laws              *)
(* BEAL_PC_READ_FSUP, BEAL_PC_READ_TAP and BEAL_PC_READ_FSUP_CLAUSES, _SING; *)
(* Beal/beal_sensor_support_tap_kernel.ml.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_multiplexing.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
needs "Beal/beal_sensor_support_tap_kernel.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The joint reading of all taps *)
let beal_wp_tap_list_read = new_definition
 `beal_wp_tap_list_read (L:beal_series) (A:beal_env) (t:beal_wp_tap_list) =
    beal_pc_read_fsup L (\i:I. A) {b | ~(t b = 0)}
      (\b. beal_pc_read_tap L (\i:I. A)
             (beal_cone_up (beal_wp_bare_tap_h b))
             (\i:I. beal_wp_bare_tap_f b))`;;

(* The reading of a tap list is a reading *)
let BEAL_WP_TAP_LIST_READ = prove
 (`!(L:beal_series) A t.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        beal_wp_multiset t
        ==> beal_pc_read L (\i. A) (beal_wp_tap_list_read L A t)`,
  ASM_SMT_TAC[beal_wp_tap_list_read; BEAL_PC_READ_FSUP; beal_pc_envs;
    beal_wp_multiset; BEAL_PC_READ_TAP]);;

(* The reading of the zero list (for all arguments) *)
let BEAL_WP_TAP_LIST_READ_ZERO = prove
 (`!(L:beal_series) A.
        beal_wp_tap_list_read L A beal_wp_tap_list_zero =
        beal_pc_read_bot L (\i. A)`,
  REWRITE_TAC[beal_wp_tap_list_read; beal_wp_tap_list_zero; EMPTY_GSPEC;
              BEAL_PC_READ_FSUP_CLAUSES]);;

let BEAL_WP_TAP_LIST_READ_ASK = prove
 (`!(L:beal_series) A (f:idx->B) h.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {})
        ==> beal_wp_tap_list_read L A
              (beal_wp_tap_list_ask (beal_cone_env_carrier A) f h) =
            beal_pc_read_tap L (\i. A) (beal_cone_up h) (\i. f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_tap_list_read; beal_wp_tap_list_ask;
    MESON[ARITH_RULE `~(1 = 0)`] `!c. ~((if c then 1 else 0) = 0) <=> c`;
    SING_GSPEC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_READ_FSUP_SING o
    lhand o snd) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_TAP THEN ASM_REWRITE_TAC[beal_pc_envs];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[BEAL_WP_BARE_TAP_MK_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_SENS_SUPPORT_READ_TAP_KERNEL; beal_pc_envs; FUN_EQ_THM]);;

(* The reading of a sum of two tap lists (for all arguments) *)
let BEAL_WP_TAP_LIST_READ_ADD = prove
 (`!(L:beal_series) A s t.
        beal_wp_tap_list_read L A (beal_wp_tap_list_add s t) =
        beal_pc_read_sup (beal_wp_tap_list_read L A s)
                         (beal_wp_tap_list_read L A t)`,
  REWRITE_TAC[beal_wp_tap_list_read; beal_wp_tap_list_add;
              beal_pc_read_fsup; beal_pc_read_sup; FUN_EQ_THM; IN_ELIM_THM;
              ADD_EQ_0] THEN
  SMT_TAC[]);;

type_invention_error := false;;
