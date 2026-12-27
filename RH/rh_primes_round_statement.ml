(* ========================================================================= *)
(* The rounding statement for the prime excess (rh_primes_round_statement):  *)
(* excess relative to a smooth subprobability W on lifts                     *)
(* (rh_primes_smoothed) gives excess on a single fundamental domain L,       *)
(* trimmed to core (rh_primes_regular_l), for all dilations in the band H    *)
(* (rh_primes_band_excess).                                                  *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - Bands are sets of intervals with the validity predicate rh_primes_band *)
(*    (RH/rh_primes_band.ml): the statement assumes rh_primes_band H and     *)
(*    gives rh_primes_band L, rh_primes_band core.                           *)
(*  - The sum over the primes is the finite sum of                           *)
(*    w p * W(log p - log X + log s) over the window                         *)
(*    {p | prime p /\ abs(log p - log X + log s) <= log b/2}, with X the     *)
(*    value rh_primes_xval b m.                                              *)
(*  - The periodization bound for W is stated over consecutive translates:   *)
(*      sum over j in 0..n of W(x + j log q) <= 1.                           *)
(*  - The weight hypotheses are stated for primes p.                         *)
(*  - For all large b is ?b0. !b. b0 <= b ==> ...                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_primes_smoothed = new_definition
 `rh_primes_smoothed (b:num) (m:num) (q:num) (H:real#real->bool) (d:num)
                     (w:num->real) <=>
   ?W. (!x. &0 <= W x) /\
       (!x y. W x <= W y + abs(x - y)) /\
       (!x n. sum(0..n) (\j. W(x + &j * log(&q))) <= &1) /\
       !s. s IN rh_primes_band_carrier H
           ==> log(&q) / &d + &2 * (&b / &m) <=
               sum {p | prime p /\
                        abs(log(&p) - log(rh_primes_xval b m) + log s) <=
                        log(&b) / &2}
                   (\p. w p * W(log(&p) - log(rh_primes_xval b m) + log s))`;;

let rh_primes_round_statement = new_definition
 `rh_primes_round_statement <=>
   !q J. 1 < q /\ 100000 <= J
   ==> ?b0. !b. b0 <= b
       ==> !H d w.
             rh_primes_band H /\
             rh_primes_band_carrier H SUBSET real_interval[&1 / &b,&b] /\
             (!p. prime p ==> &0 <= w p) /\
             (!p. prime p ==> w p <= log(&p) / &p) /\
             rh_primes_smoothed b (b EXP J) q H d w
             ==> ?L core. rh_primes_band L /\ rh_primes_band core /\
                          rh_primes_regular_l b (b EXP J) q L core /\
                          rh_primes_band_excess b (b EXP J) q H core d w`;;
