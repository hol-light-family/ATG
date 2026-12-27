(* ========================================================================= *)
(* Endpoints for the high digit. Conditions at endpoints use the open        *)
(* sector of the output interval, defined on all of momentum space:          *)
(* rh_clock_sector_core sec P, and rh_clock_sector_endpoint sec P, which     *)
(* adds rh_momentum_clock_horiz P (the coordinate s of P between 0.9 and     *)
(* 1.1). On the momentum of a point p they are conditions on p               *)
(* (RH_MOMENTUM_CLOCK_HORIZ_OF, RH_CLOCK_SECTOR_CORE_OF,                     *)
(* RH_CLOCK_SECTOR_ENDPOINT_OF).                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Momenta: RH/rh_activation_transfer_defs.ml; the coordinate s of P is   *)
(*    rh_momentum_s P, and reals are taken into the extended reals by        *)
(*    lib_ereal.                                                             *)
(*  - A clock sector is a pair of reals, sec of type real#real, with         *)
(*    lo = FST sec and hi = SND sec (RH/rh_resonance_seed_sector.ml); the    *)
(*    vector (-lo, 1) is vector[--(FST sec); &1]. The first coordinate of    *)
(*    p is p$1.                                                              *)
(*  - 0.9 and 1.1 are &9 / &10 and &11 / &10.                                *)
(*  - The predicates do not assume rh_clock_sector sec (lo < hi): neither    *)
(*    the definitions nor RH_CLOCK_SECTOR_CORE_OF and                        *)
(*    RH_CLOCK_SECTOR_ENDPOINT_OF need it.                                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_seed_sector.ml";;
needs "RH/rh_activation_transfer_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_momentum_clock_horiz = new_definition
 `rh_momentum_clock_horiz (P:momentum) <=>
    lib_ereal_le (lib_ereal(&9 / &10)) (rh_momentum_s P) /\
    lib_ereal_le (rh_momentum_s P) (lib_ereal(&11 / &10))`;;

let RH_MOMENTUM_CLOCK_HORIZ_OF = prove
 (`!p:real^2.
        rh_momentum_clock_horiz (rh_momentum_of p) <=>
        &9 / &10 <= p$1 /\ p$1 <= &11 / &10`,
  ASM_SIMP_TAC[rh_momentum_clock_horiz; rh_momentum_s; RH_MOMENTUM_COORD_OF;
    rh_eval_momentum; LIB_EREAL_LE; DOT_BASIS; DIMINDEX_2; ARITH]);;

let rh_clock_sector_core = new_definition
 `rh_clock_sector_core (sec:real#real) (P:momentum) <=>
    lib_ereal_lt (lib_ereal(&0))
                 (rh_momentum_coord P (vector[--(FST sec); &1])) /\
    lib_ereal_lt (rh_momentum_coord P (vector[--(SND sec); &1]))
                 (lib_ereal(&0))`;;

let rh_clock_sector_endpoint = new_definition
 `rh_clock_sector_endpoint (sec:real#real) (P:momentum) <=>
    rh_momentum_clock_horiz P /\ rh_clock_sector_core sec P`;;

let RH_CLOCK_SECTOR_CORE_OF = prove
 (`!(p:real^2) (sec:real#real).
        &0 < p$1
        ==> (rh_clock_sector_core sec (rh_momentum_of p) <=>
             rh_clock_sector_interior sec p)`,
  ASM_SIMP_TAC[rh_clock_sector_core; rh_clock_sector_interior;
    RH_MOMENTUM_COORD_OF; rh_eval_momentum; LIB_EREAL_LT; DOT_2; VECTOR_2;
    REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let RH_CLOCK_SECTOR_ENDPOINT_OF = prove
 (`!(p:real^2) (sec:real#real).
        rh_clock_sector_endpoint sec (rh_momentum_of p) <=>
        (&9 / &10 <= p$1 /\ p$1 <= &11 / &10) /\
        rh_clock_sector_interior sec p`,
  ASM_SMT_TAC[rh_clock_sector_endpoint; RH_MOMENTUM_CLOCK_HORIZ_OF;
    RH_CLOCK_SECTOR_CORE_OF]);;
