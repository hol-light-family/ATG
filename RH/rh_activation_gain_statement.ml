(* ========================================================================= *)
(* The activation bound (K = Q): the statement.                              *)
(* rh_activation_gain_gains S V z t d u goal: on the window [d,u] of a       *)
(* sensor tent t, at every horizontal coordinate s some finite set of primes *)
(* with tags carries the gain goal (weighted by the local lowering units),   *)
(* each with a virtual tag certificate for the signal z clearing the tent    *)
(* profile plus a uniform slack near s. The gain law bounds the increase of  *)
(* the barred pressure when a family T' of new sensors with available gains  *)
(* h + r is added to an archimedean-charged S.                               *)
(*                                                                           *)
(*   rh_activation_gain_gains S V z t d u goal                               *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_high_eligible.ml for places and local   *)
(* integers, RH/rh_activation_sensor_law.ml for sensors,                     *)
(* rh_activation_sensors_charged and the pricings).                          *)
(*  - rh_activation_gain_gains: the finite set of finite places is a FINITE  *)
(*    set D of primes v:num (each with weight 1 and residue prime v), so     *)
(*    the summand of v is &(n v) times rh_primes_d_log v; the tags are       *)
(*    n:num->num. The local integers are the integers: the virtual tag       *)
(*    certificate is rh_bose_vtag integer_ring                               *)
(*    (rh_activation_sensors_bose integer_ring S V) v (n v) z. The logarithm *)
(*    of P$1 and of s in [d,u] (d is not assumed positive) is lib_rlog; the  *)
(*    profile of the tent t is rh_activation_tent_w t, the value at P of the *)
(*    function g of the certificate is rh_pl_fun g P, the first coordinate   *)
(*    of P is P$1.                                                           *)
(*  - The gain law: no proposition names it: it is the statement of the      *)
(*    theorem RH_ACTIVATION_GAIN_LAW of RH/rh_activation_gain_global.ml,     *)
(*    polymorphic in the types A of the field of the cold price and K of     *)
(*    the number field; the labels are of type idx; this file has the notes  *)
(*    on its encoding and the definition of rh_activation_gain_gains.        *)
(*    K = Q: the number field k:K ring is a model of Q, number_field k and   *)
(*    extension_degree (subfield_generated k {},k) I = 1 (so that the finite *)
(*    places of k are the primes with weight 1, matching                     *)
(*    rh_activation_gain_gains). Its other hypotheses:                       *)
(*    algebraically_closed_field a for the field of the cold price;          *)
(*    rh_activation_tent_window for the windows of the tents; FINITE and     *)
(*    nonempty carrier of V; the sensors S and T' are valid                  *)
(*    (idx,int)rh_activation_sensors.                                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_gain_window.ml";;
needs "RH/rh_activation_gain_v_tag.ml";;
needs "RH/rh_activation_sensor_law.ml";;
needs "RH/rh_primes_dirichlet.ml";;
needs "Tensor/lib_real_log.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_gain_gains = new_definition
 `rh_activation_gain_gains (S:rh_int_sensors) (V:(real^2)view)
                           (z:idx->int) (t:rh_activation_tent) (d:real)
                           (u:real) (goal:real) <=>
    ?rho. &0 < rho /\
    ?dl. &0 < dl /\
    !s. d <= s /\ s <= u
        ==> ?(D:num->bool) (n:num->num).
              FINITE D /\ (!v. v IN D ==> prime v) /\
              goal <= sum D (\v. &(n v) * rh_primes_d_log v) /\
              (!v. v IN D
                   ==> n v <= v /\
                       rh_bose_vtag integer_ring
                         (rh_activation_sensors_bose integer_ring S V) v (n v) z
                         (\g. !P:real^2.
                                d <= P$1 /\ P$1 <= u /\
                                abs(lib_rlog (P$1) - lib_rlog s) <= rho
                                ==> rh_activation_tent_w t (P$1) + dl <=
                                    rh_pl_fun g P))`;;
