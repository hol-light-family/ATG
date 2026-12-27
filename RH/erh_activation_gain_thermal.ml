(* ========================================================================= *)
(* The thermal-versus-cold step of the proof of activation for a general     *)
(* number field K, as an interface. General version of                       *)
(* RH/rh_activation_gain_thermal.ml (K = Q).                                 *)
(* erh_activation_gain_covered: a finite family of virtual tags over the     *)
(* local integers at a finite place v covers the strict loss of a sensor     *)
(* (plus profile above the positive part of the minus profile), each tag     *)
(* paying for the loss at the thermal coefficient c. The thermal step: if    *)
(* all new sensors T are covered at v, the thermal price of S with T         *)
(* appended at every sample above v is eventually (along the bar filter) at  *)
(* most the barred cold price of S with T appended with the minus tents,     *)
(* plus any eps.                                                             *)
(*                                                                           *)
(*   erh_activation_gain_covered k S V P c z plus minus                      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_arith_place_defs.ml;                   *)
(* RH/erh_activation_gain_statement.ml, RH/erh_activation_sensor_law.ml      *)
(* and RH/erh_activation_sample.ml).                                         *)
(* - The number field K is k:K ring (number_field k where used), its         *)
(*   integers O_K the ring ring_of_integers k on the same type K. The        *)
(*   sensors are S:(idx,K)rh_activation_sensors, typed by                    *)
(*   rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) in  *)
(*   the thermal step (labels: the FINITE nonempty carrier of V); the        *)
(*   signal z of erh_activation_gain_covered is z:idx->K.                    *)
(* - erh_activation_gain_covered: the finite place v is P                    *)
(*   (P IN tr_arith_fin_place k where it is used); its residue prime is      *)
(*   tr_arith_fin_place_res_prime k P; the local integers are                *)
(*   tr_arith_fin_place_whole k P (the map into them,                        *)
(*   tr_arith_fin_place_to_whole, is the identity), so S and z are used as   *)
(*   they are: a virtual tag is                                              *)
(*   rh_bose_vtag (tr_arith_fin_place_whole k P)                             *)
(*   (rh_activation_sensors_bose (tr_arith_fin_place_whole k P) S V) p       *)
(*   (n a) z (req a) for the residue prime p, exactly as in                  *)
(*   erh_activation_gain_gains (RH/erh_activation_gain_statement.ml). The    *)
(*   finite family of choices is a FINITE set As of numbers (as for K = Q);  *)
(*   a tag pays c times &(n a) times rh_primes_d_log of the residue prime;   *)
(*   the profile of a tent t is rh_activation_tent_w t (x$1) and the value   *)
(*   of g is rh_pl_fun g x (the plane point is x here, P being the place).   *)
(* - The thermal step: no proposition names it: it is the statement of the   *)
(*   theorem ERH_ACTIVATION_GAIN_THERMAL of                                  *)
(*   RH/erh_activation_gain_final.ml, polymorphic in the types A of the      *)
(*   field a of the cold price and K of the number field k; this file has    *)
(*   the notes on its encoding and the definition of                         *)
(*   erh_activation_gain_covered. Its hypotheses:                            *)
(*   algebraically_closed_field a; i:K->A with ring_homomorphism (k,a) i;    *)
(*   rh_cold_price a H; minus is a family of valid tents on the index set    *)
(*   of T'. A sample above P is its data av, price with                      *)
(*   rh_cold_price_sample a H k i (c / t) P av price; its pricing and the    *)
(*   global pricing are erh_cold_price_sample_pricing k P i av price and     *)
(*   erh_cold_price_global a H i (pricings over ring_of_integers k). T'      *)
(*   with the tents minus is rh_activation_sensors_mk                        *)
(*   (rh_activation_sensors_i T') minus (rh_activation_sensors_z T').        *)
(*   0 <= c / t is a hypothesis; eventually along the bar filter is          *)
(*   eventually ... rh_activation_bar_filter.                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_gain_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_activation_gain_covered = new_definition
 `erh_activation_gain_covered (k:K ring) (S:(idx,K)rh_activation_sensors)
     (V:(real^2)view) (P:K->bool) (c:real) (z:idx->K)
     (plus:rh_activation_tent) (minus:rh_activation_tent) <=>
    ?As:num->bool. FINITE As /\
      ?(n:num->num) (req:num->pl->bool) (dl:real).
        &0 < dl /\
        (!a. a IN As
             ==> n a <= tr_arith_fin_place_res_prime k P /\
                 rh_bose_vtag (tr_arith_fin_place_whole k P)
                   (rh_activation_sensors_bose (tr_arith_fin_place_whole k P)
                      S V)
                   (tr_arith_fin_place_res_prime k P) (n a) z (req a)) /\
        (!x:real^2.
           max (&0) (rh_activation_tent_w minus (x$1)) <
           rh_activation_tent_w plus (x$1)
           ==> ?a. a IN As /\
                   rh_activation_tent_w plus (x$1) <=
                   max (&0) (rh_activation_tent_w minus (x$1)) +
                   c * (&(n a) *
                        rh_primes_d_log (tr_arith_fin_place_res_prime k P)) /\
                   !g. req a g
                       ==> rh_activation_tent_w plus (x$1) + dl <=
                           rh_pl_fun g x)`;;
