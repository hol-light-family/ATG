(* ========================================================================= *)
(* The raise beal_pc_read_raise L A R t of a reading (the reading moved up   *)
(* by the temperature t, with the tap at beal_cone_up t) applied to the      *)
(* least reading, to sups and to taps. The file is above the interface of    *)
(* the probe calculus: it uses the constants beal_pc_... and the laws        *)
(* BEAL_PC_... only.                                                         *)
(*                                                                           *)
(* The theorems: BEAL_PC_READ_RAISE_BOT, _RAISE_SUP, _RAISE_TAP.             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The series is L:beal_series with beal_pc_series L; the family of        *)
(*   environments is A:I->beal_env with beal_pc_envs A; a reading is         *)
(*   R:beal_probe with beal_pc_read L A R (it implies beal_pc_envs A).       *)
(*   Readings are normalized predicates, so equations between readings are   *)
(*   equations of terms: both sides of each are readings on A under the      *)
(*   hypotheses (BEAL_PC_READ_RAISE, _SUP, _BOT, _TAP).                      *)
(* - The least reading and the sup of two readings are beal_pc_read_bot L A, *)
(*   beal_pc_read_sup R S.                                                   *)
(* - The tap is beal_pc_read_tap L A a f with f:I->idx->B for a map into     *)
(*   any type B (no typing); the identity is \(i:I) (x:idx). x, as in the    *)
(*   files of the reading laws; the sum of plane vectors is + on real^2.     *)
(* - BEAL_PC_READ_RAISE_BOT and _RAISE_TAP have beal_pc_envs A explicitly    *)
(*   because no reading variable carries it.                                 *)
(* - The hypotheses are the ones the proofs use (beal_pc_series L for every  *)
(*   law of the model; the readings; &0 <= t for BEAL_PC_WORLD_SEES_RAISE).  *)
(*                                                                           *)
(* Proofs. The proofs are rewrites with laws of the probe calculus:          *)
(* BEAL_PC_READ_EXT, BEAL_PC_WORLD_SEES_RAISE, _SEES_BOT, _SEES_SUP,         *)
(* _SEES_TAP, the typing statements of the operations, and                   *)
(* BEAL_PC_WORLD_ASSIGNS_SHIFT_IFF of Beal/beal_probe_calculus_shift.ml;     *)
(* BEAL_PC_WORLD_SHIFT_AT and the typing of the shifted world                *)
(* BEAL_PC_WORLD_SHIFT of Beal/beal_probe_calculus_reading_laws_a.ml.        *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_reading_laws.ml (the loader of the three *)
(* parts of the laws of the probe calculus),                                 *)
(* Beal/beal_probe_calculus_shift.ml (BEAL_PC_WORLD_ASSIGNS_SHIFT_IFF);      *)
(* through them Beal/beal_probe_calculus_definitions.ml.                     *)
(* Used in Beal/beal_sensor_account.ml and Beal/beal_sensor_base_reading.ml  *)
(* (BEAL_PC_READ_RAISE_BOT, _RAISE_TAP, _RAISE_SUP).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
needs "Beal/beal_probe_calculus_shift.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The raise of the least reading, of a sup, of a tap.                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_RAISE_BOT = prove
 (`!(L:beal_series) A t.
        beal_pc_series L /\ beal_pc_envs A /\ &0 <= t
        ==> beal_pc_read_raise L A (beal_pc_read_bot L A) t =
            beal_pc_read_tap L A (beal_cone_up t) (\(i:I) (x:idx). x)`,
  REPEAT STRIP_TAC THEN BEAL_PC_APPLY_TAC[] BEAL_PC_READ_EXT THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_PC_SIMP_TAC[BEAL_PC_WORLD_SHIFT] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_ASSIGNS_SHIFT_IFF; VECTOR_NEG_NEG]);;

let BEAL_PC_READ_RAISE_SUP = prove
 (`!(L:beal_series) A R S t.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        &0 <= t
        ==> beal_pc_read_raise L A (beal_pc_read_sup R S) t =
            beal_pc_read_sup (beal_pc_read_raise L A R t)
                             (beal_pc_read_raise L A S t)`,
  REPEAT STRIP_TAC THEN BEAL_PC_APPLY_TAC[] BEAL_PC_READ_EXT THEN
  REPEAT STRIP_TAC THEN BEAL_PC_SIMP_TAC[]);;

(* f has values in any type *)
let BEAL_PC_READ_RAISE_TAP = prove
 (`!(L:beal_series) A a (f:I->idx->B) t.
        beal_pc_series L /\ beal_pc_envs A /\ &0 <= t
        ==> beal_pc_read_raise L A (beal_pc_read_tap L A a f) t =
            beal_pc_read_sup
              (beal_pc_read_raise L A (beal_pc_read_bot L A) t)
              (beal_pc_read_tap L A (a + beal_cone_up t) f)`,
  REPEAT STRIP_TAC THEN BEAL_PC_APPLY_TAC[] BEAL_PC_READ_EXT THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_PC_SIMP_TAC[BEAL_PC_WORLD_SHIFT; BEAL_PC_WORLD_SHIFT_AT] THEN
  REWRITE_TAC[VECTOR_ARITH `a - --b:real^2 = a + b`]);;

type_invention_error := false;;
