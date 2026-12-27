(* ========================================================================= *)
(* Interface for the scheduling theorem of the high sensors: the radius of   *)
(* the high sensors at given scale parameters                                *)
(* (rh_activation_high_scale_radius), the density hypothesis on prime        *)
(* weights near zero (rh_activation_high_density), the surplus situation     *)
(* for a new block (rh_activation_high_surplus), the cost bound for adding   *)
(* a block (rh_activation_high_step), and the scheduling property of a       *)
(* scale (rh_activation_high_schedules).                                     *)
(*                                                                           *)
(* Encoding. Radii, batches, histories, backing and coverage are those of    *)
(* RH/rh_activation_high_batch.ml; scales, scale parameters (pairs           *)
(* P:num#real), bands and prime weights (functions num->real, relevant at    *)
(* primes) those of RH/rh_primes_scale.ml and RH/rh_primes_band.ml; the      *)
(* budget and height those of RH/rh_activation_high_parameters.ml. A         *)
(* scale is s:rh_scale (the definitions use only its components).            *)
(*  - The radius at the scale parameters P is the real                       *)
(*    rh_activation_high_scale_radius P (rh_activation_high_radius is the    *)
(*    validity of a radius, RH/rh_activation_high_batch.ml);                 *)
(*    RH_ACTIVATION_HIGH_SCALE_RADIUS is its validity.                       *)
(*  - rh_activation_high_density d w: the bands are those with               *)
(*    rh_primes_band B; near zero is explicit (all x in some interval        *)
(*    (0,e)).                                                                *)
(*  - rh_activation_high_surplus P s wa wb h hist blk boost gain lo hi has   *)
(*    P as an explicit argument (for the radius                              *)
(*    rh_activation_high_scale_radius P) and rh_primes_band boost as its     *)
(*    first conjunct.                                                        *)
(*  - rh_activation_high_step P s wa wb h cost and                           *)
(*    rh_activation_high_schedules q P s d C have q and P as explicit        *)
(*    arguments; exp(-gain / 2) is written exp(--(gain / &2)), as in         *)
(*    RH_ACTIVATION_HIGH_NORMALIZE_BOUND of                                  *)
(*    RH/rh_activation_high_install.ml, whose conclusion has the form of     *)
(*    the bound of rh_activation_high_step.                                  *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_high_batch.ml";;
needs "RH/rh_activation_high_parameters.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The radius of the high sensors.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_scale_radius = new_definition
 `rh_activation_high_scale_radius (P:num#real) =
        min (&1 / &4) (rh_primes_scale_params_c P / &4)`;;

let RH_ACTIVATION_HIGH_SCALE_RADIUS = prove
 (`!P. rh_primes_scale_params P
       ==> rh_activation_high_radius (rh_activation_high_scale_radius P)`,
  ASM_SMT_TAC[rh_primes_scale_params; rh_activation_high_radius;
    rh_activation_high_scale_radius]);;

(* ------------------------------------------------------------------------- *)
(* Density of prime weights near zero.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_density = new_definition
 `rh_activation_high_density (d:num) (w:num->real) <=>
        !B c. rh_primes_band B /\ c < rh_primes_band_log_length B / &d
              ==> ?e. &0 < e /\
                      !x. &0 < x /\ x < e
                          ==> c <= rh_primes_band_weight B x w`;;

(* ------------------------------------------------------------------------- *)
(* The surplus situation, the cost bound for adding a block, the scheduling  *)
(* property.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_surplus = new_definition
 `rh_activation_high_surplus (P:num#real) (s:rh_scale) (wa:num->real)
      (wb:num->real) (h:real) (hist:(rh_activation_high_batch list)list)
      (blk:rh_activation_high_batch list) (boost:real#real->bool)
      (gain:real) (lo:real) (hi:real) <=>
        rh_primes_band boost /\
        &2 <= gain /\ &0 < lo /\ &0 < hi /\
        (!b. MEM b blk
             ==> rh_activation_high_batch_scale b IN real_interval[lo,hi]) /\
        DISJOINT (rh_primes_band_carrier (rh_primes_scale_core s))
                 (rh_primes_band_carrier boost) /\
        (!b t. MEM b blk /\ t IN rh_primes_band_carrier boost
               ==> rh_activation_high_backed (rh_activation_high_scale_radius P)
                     hist (rh_activation_high_batch_stage b) t) /\
        (!b x p.
            MEM b blk /\
            x IN rh_activation_high_batch_window b
                   (rh_activation_high_scale_radius P) /\
            (p IN rh_primes_band_primes (rh_primes_scale_core s) x \/
             p IN rh_primes_band_primes boost x)
            ==> rh_primes_scale_m s < p) /\
        (!b x.
            MEM b blk /\
            x IN rh_activation_high_batch_window b
                   (rh_activation_high_scale_radius P)
            ==> h + gain <=
                &(rh_primes_scale_m s) *
                rh_primes_band_weight (rh_primes_scale_core s) x wa +
                rh_primes_band_weight boost x wb)`;;

let rh_activation_high_step = new_definition
 `rh_activation_high_step (P:num#real) (s:rh_scale) (wa:num->real)
      (wb:num->real) (h:real)
      (cost:(rh_activation_high_batch list)list->real) <=>
        !hist. ?U. (hist = [] ==> U <= rh_activation_high_budget s) /\
                   !blk boost gain lo hi.
                     rh_activation_high_surplus P s wa wb h hist blk boost
                                                gain lo hi
                     ==> cost (CONS blk hist) <=
                         cost hist + hi * U +
                         &8 * exp(--(gain / &2)) * &(LENGTH blk) * (hi / lo)`;;

let rh_activation_high_schedules = new_definition
 `rh_activation_high_schedules (q:num) (P:num#real) (s:rh_scale) (d:num)
                               (C:real) <=>
        !wa wb.
          rh_activation_high_density d wa /\ rh_activation_high_density d wb /\
          rh_primes_band_excess (rh_primes_scale_b s) (rh_primes_scale_m s) q
            (rh_primes_scale_h s) (rh_primes_scale_core s) d wa
          ==> !cost.
                rh_activation_high_step P s wa wb
                  (rh_activation_high_height q s d C) cost
                ==> !ell. &1 < ell /\
                          log ell <= &2 * &(rh_primes_scale_m s) pow 2
                          ==> ?hist.
                                rh_activation_high_covers
                                  (rh_activation_high_scale_radius P) hist
                                  ell /\
                                cost hist <= cost [] + &3`;;
