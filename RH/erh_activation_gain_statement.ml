(* ========================================================================= *)
(* The activation bound (general number field K): the statement.             *)
(*                                                                           *)
(* General version of RH/rh_activation_gain_statement.ml, whose places       *)
(* were the primes (with weight 1), whose local integers were the integers   *)
(* and whose gain law assumed a model of Q.                                  *)
(*                                                                           *)
(*   erh_activation_gain_gains k S V z t d u goal                            *)
(*                                                                           *)
(* Encoding (RH/erh_activation_sensor_law.ml,                                *)
(* RH/rh_activation_low_local.ml for the local integers, conventions of      *)
(* Tensor/tr_arith_place_defs.ml).                                           *)
(*  - The number field K is k:K ring (number_field k where used), O_K is     *)
(*    ring_of_integers k; the sensors are S:(idx,K)rh_activation_sensors     *)
(*    (typed by rh_activation_sensors_over (ring_of_integers k)              *)
(*    (rh_view_carrier V) where used), the signal is z:idx->K.               *)
(*  - erh_activation_gain_gains: the finite set of finite places is a        *)
(*    FINITE subset D of tr_arith_fin_place k, the tags are                  *)
(*    n:(K->bool)->num; the summand of v is tr_arith_place_weight k (INR v)  *)
(*    times &(n v) times rh_primes_d_log of its residue prime                *)
(*    tr_arith_fin_place_res_prime k v. The local integers at v are          *)
(*    tr_arith_fin_place_whole k v, on the same type K (the map into them,   *)
(*    tr_arith_fin_place_to_whole, is the identity), so S and z are used as  *)
(*    they are: the virtual tag certificate is                               *)
(*    rh_bose_vtag (tr_arith_fin_place_whole k v)                            *)
(*    (rh_activation_sensors_bose (tr_arith_fin_place_whole k v) S V) p      *)
(*    (n v) z for the residue prime p. The logarithm of P$1 and of s in      *)
(*    [d,u] (d is not assumed positive) is lib_rlog; the profile of the      *)
(*    tent t is rh_activation_tent_w t, the value at P of the function g of  *)
(*    the certificate is rh_pl_fun g P, the first coordinate of P is P$1.    *)
(*  - The gain law: no proposition names it: it is the statement of the      *)
(*    theorem ERH_ACTIVATION_GAIN_LAW of RH/erh_activation_gain_global.ml,   *)
(*    polymorphic in the types A of the field of the cold price and K of     *)
(*    the number field; the labels are of type idx. Its hypotheses:          *)
(*    algebraically_closed_field a for the field of the cold price;          *)
(*    rh_activation_tent_window for the windows of the tents; FINITE and     *)
(*    nonempty carrier of V; the sensors S and T' typed over O_K;            *)
(*    erh_width_le (ring_of_integers k) for the widths; the pricing is       *)
(*    erh_cold_price_global a H i, and that S is charged is                  *)
(*    erh_activation_sensors_charged k.                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_gain_window.ml";;
needs "RH/rh_activation_gain_v_tag.ml";;
needs "RH/erh_activation_sensor_law.ml";;
needs "RH/rh_primes_dirichlet.ml";;
needs "Tensor/lib_real_log.ml";;
needs "RH/rh_activation_low_local.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_activation_gain_gains = new_definition
 `erh_activation_gain_gains (k:K ring) (S:(idx,K)rh_activation_sensors)
                            (V:(real^2)view) (z:idx->K) (t:rh_activation_tent)
                            (d:real) (u:real) (goal:real) <=>
    ?rho. &0 < rho /\
    ?dl. &0 < dl /\
    !s. d <= s /\ s <= u
        ==> ?(D:(K->bool)->bool) (n:(K->bool)->num).
              FINITE D /\ D SUBSET tr_arith_fin_place k /\
              goal <= sum D (\v. tr_arith_place_weight k (INR v) *
                                 (&(n v) *
                                  rh_primes_d_log
                                    (tr_arith_fin_place_res_prime k v))) /\
              (!v. v IN D
                   ==> n v <= tr_arith_fin_place_res_prime k v /\
                       rh_bose_vtag (tr_arith_fin_place_whole k v)
                         (rh_activation_sensors_bose
                            (tr_arith_fin_place_whole k v) S V)
                         (tr_arith_fin_place_res_prime k v) (n v) z
                         (\g. !P:real^2.
                                d <= P$1 /\ P$1 <= u /\
                                abs(lib_rlog (P$1) - lib_rlog s) <= rho
                                ==> rh_activation_tent_w t (P$1) + dl <=
                                    rh_pl_fun g P))`;;
