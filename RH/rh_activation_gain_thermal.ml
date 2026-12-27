(* ========================================================================= *)
(* The thermal-versus-cold step of the proof of activation (K = Q), as an    *)
(* interface.                                                                *)
(* rh_activation_gain_covered: a finite family of virtual tags covers the    *)
(* strict loss of a sensor (plus profile above the positive part of the      *)
(* minus profile), each tag paying for the loss at the thermal coefficient   *)
(* c. The thermal step: if all new sensors T are covered, the thermal price  *)
(* of S with T appended at every sample above the place is eventually (along *)
(* the bar filter) at most the barred cold price of S with T appended with   *)
(* the minus tents, plus any eps.                                            *)
(*                                                                           *)
(*   rh_activation_gain_covered S V p c z plus minus                         *)
(*                                                                           *)
(* Encoding (K = Q, as in RH/rh_activation_gain_statement.ml).               *)
(*  - rh_activation_gain_covered: the finite place of Q is a prime p, which  *)
(*    is its own residue prime; the local integers are the integers, so a    *)
(*    virtual tag is rh_bose_vtag integer_ring                               *)
(*    (rh_activation_sensors_bose integer_ring S V) p (n a) z (req a).       *)
(*    The finite family of choices is a FINITE set As of numbers (as for     *)
(*    rh_local_data_tag_cover); a tag pays c times &(n a) times              *)
(*    rh_primes_d_log p; the profile of a tent t is                          *)
(*    rh_activation_tent_w t (P$1) and the value of g is rh_pl_fun g P.      *)
(*  - The thermal step: no proposition names it: it is the statement of the  *)
(*    theorem RH_ACTIVATION_GAIN_THERMAL of RH/rh_activation_gain_final.ml,  *)
(*    polymorphic in the types A of the field a of the cold price and K of   *)
(*    the number field k; the labels are of type idx (the FINITE nonempty    *)
(*    carrier of V); this file has the notes on its encoding and the         *)
(*    definition of rh_activation_gain_covered. K = Q: k is a model of Q     *)
(*    (number_field k and extension_degree (subfield_generated k {},k) I =   *)
(*    1, as in RH/rh_activation_gain_statement.ml). The finite place is a    *)
(*    place P IN tr_arith_fin_place k of the model (for the samples          *)
(*    rh_cold_price_sample a H k i (c / t) P av price and their pricings     *)
(*    rh_cold_price_sample_pricing k P i av price on the integers), and its  *)
(*    prime tr_arith_fin_place_res_prime k P is the prime of                 *)
(*    rh_activation_gain_covered. Its other hypotheses:                      *)
(*    algebraically_closed_field a (it includes field a); i:K->A with        *)
(*    ring_homomorphism (k,a) i; rh_cold_price a H; the sensors S and T' are *)
(*    valid (idx,int)rh_activation_sensors; minus is a family of valid tents *)
(*    on the index set of T'. T' with the tents minus is                     *)
(*    rh_activation_sensors_mk (rh_activation_sensors_i T') minus            *)
(*    (rh_activation_sensors_z T'). 0 <= c / t is a hypothesis; eventually   *)
(*    along the bar filter is eventually ... rh_activation_bar_filter.       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_gain_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_gain_covered = new_definition
 `rh_activation_gain_covered (S:rh_int_sensors)
     (V:(real^2)view) (p:num) (c:real) (z:idx->int)
     (plus:rh_activation_tent) (minus:rh_activation_tent) <=>
    ?As:num->bool. FINITE As /\
      ?(n:num->num) (req:num->pl->bool) (dl:real).
        &0 < dl /\
        (!a. a IN As
             ==> n a <= p /\
                 rh_bose_vtag integer_ring
                   (rh_activation_sensors_bose integer_ring S V) p (n a) z
                   (req a)) /\
        (!P:real^2.
           max (&0) (rh_activation_tent_w minus (P$1)) <
           rh_activation_tent_w plus (P$1)
           ==> ?a. a IN As /\
                   rh_activation_tent_w plus (P$1) <=
                   max (&0) (rh_activation_tent_w minus (P$1)) +
                   c * (&(n a) * rh_primes_d_log p) /\
                   !g. req a g
                       ==> rh_activation_tent_w plus (P$1) + dl <=
                           rh_pl_fun g P)`;;
