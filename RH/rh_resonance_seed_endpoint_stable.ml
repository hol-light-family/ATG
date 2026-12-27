(* ========================================================================= *)
(* Rigidity (stability under rigid approximation) of the endpoint tests of   *)
(* the high digit: RH_MOMENTUM_STABLE_CLOCK_HORIZ,                           *)
(* RH_CLOCK_SECTOR_STABLE_CORE, RH_CLOCK_SECTOR_STABLE_ENDPOINT.             *)
(*                                                                           *)
(* Encoding. Stability is rh_momentum_stable of                              *)
(* RH/rh_clock_geometry_rigid.ml; the endpoint tests are                     *)
(* rh_momentum_clock_horiz, rh_clock_sector_core sec and                     *)
(* rh_clock_sector_endpoint sec of RH/rh_resonance_seed_endpoint.ml (a       *)
(* clock sector is a pair of reals, sec of type real#real). The statements   *)
(* need no validity of sec.                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_geometry_rigid.ml";;
needs "RH/rh_resonance_seed_endpoint.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_MOMENTUM_STABLE_CLOCK_HORIZ = prove
 (`rh_momentum_stable rh_momentum_clock_horiz`,
  MATCH_MP_TAC RH_MOMENTUM_STABLE_CONGR THEN
  EXISTS_TAC
   `\P:momentum.
      (\P. lib_ereal_le (lib_ereal(&9 / &10)) (rh_momentum_s P)) P /\
      (\P. lib_ereal_le (rh_momentum_s P) (lib_ereal(&11 / &10))) P` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_MOMENTUM_STABLE_AND; RH_MOMENTUM_STABLE_OBS_S;
     rh_momentum_stable_obs];
    REWRITE_TAC[rh_momentum_clock_horiz]]);;

let RH_CLOCK_SECTOR_STABLE_CORE = prove
 (`!sec:real#real. rh_momentum_stable (rh_clock_sector_core sec)`,
  GEN_TAC THEN MATCH_MP_TAC RH_MOMENTUM_STABLE_CONGR THEN
  EXISTS_TAC
   `\P:momentum.
      (\P. lib_ereal_lt (lib_ereal(&0))
                        (rh_momentum_coord P (vector[--(FST sec); &1]))) P /\
      (\P. lib_ereal_lt (rh_momentum_coord P (vector[--(SND sec); &1]))
                        (lib_ereal(&0))) P` THEN
  ASM_SMT_TAC[RH_MOMENTUM_STABLE_AND; RH_MOMENTUM_STABLE_OBS_GT;
    RH_MOMENTUM_STABLE_OBS_LT; RH_MOMENTUM_STABLE_OBS_COORD;
    rh_clock_sector_core]);;

let RH_CLOCK_SECTOR_STABLE_ENDPOINT = prove
 (`!sec:real#real. rh_momentum_stable (rh_clock_sector_endpoint sec)`,
  ASM_SMT_TAC[RH_MOMENTUM_STABLE_CONGR; RH_MOMENTUM_STABLE_AND;
    RH_MOMENTUM_STABLE_CLOCK_HORIZ; RH_CLOCK_SECTOR_STABLE_CORE;
    rh_clock_sector_endpoint]);;
