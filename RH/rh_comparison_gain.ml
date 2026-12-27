(* ========================================================================= *)
(* The finite comparison interface (K = Q): the final output site, the view  *)
(* T plus (low residues, then the outputs as one tuple at the final site),   *)
(* admissibility of a configuration at one scale, the gain per lane,         *)
(* unbounded gain (admissible examples with arbitrarily large gain at all    *)
(* large scales). The lower bound on the gain is no proposition of its own:  *)
(* it is the statement of the theorem RH_GAIN_LOWER_BOUND of                 *)
(* RH/rh_comparison_unbounded_gain.ml.                                       *)
(*                                                                           *)
(*   rh_final_site                          the final output site            *)
(*   rh_view_with_final q V J lows n y      the view T plus                  *)
(*   rh_admissible q s C V J lows n y (:K) (:B)                              *)
(*                                          admissibility at the scale s     *)
(*   rh_gain kh H q Jq V J lows n y         the gain per lane                *)
(*   rh_unbounded_gain q sa kh H Jq (:K) (:B)                                *)
(*                                          unbounded gain                   *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_low_signal.ml,                          *)
(* RH/rh_comparison_tag_test.ml, Tensor/rh_price_view_cost.ml).              *)
(*  - A digit prime is a prime q (rh_digit_prime q, with                     *)
(*    rh_digit_prime_c q), a scale is s:rh_scale, scale parameters are       *)
(*    sa:num#real; O_K is the integers. Views are V:(real^2)view with the    *)
(*    label set rh_view_carrier V; the low signals are lows:I->rh_low on an  *)
(*    index set J:I->bool (as in RH/rh_comparison_low_signal.ml); the        *)
(*    outputs are y:num->idx->int used on lanes j < n and labels of V.       *)
(*  - The cold price over the integers modulo q is named Jq (J is the index  *)
(*    set of the low signals): a value function                              *)
(*    Jq:(real^2)layout->(idx->int)->real option (valid:                     *)
(*    rh_cold_price (integer_mod_ring q) Jq). The cold price H over K = Q    *)
(*    has values in a field kh:A ring given as a parameter (the model of Q   *)
(*    chosen by the user, as in RH/rh_activation_sample.ml), with            *)
(*    rh_cold_price kh H. The center price of a view V under H is            *)
(*    rh_price_center kh H V.                                                *)
(*  - rh_view_with_final: the tuple of the outputs is                        *)
(*    \e i. if i < n then y i e else &0 (the lanes i >= n do not separate    *)
(*    labels), copied at the final site on the labels of V.                  *)
(*  - rh_admissible: as for RH/rh_clock_job_tag.ml the predicate takes two   *)
(*    phantom arguments (kty:K->bool) (bty:B->bool), used only through their *)
(*    types (pass (:K) and (:B)), and quantifies over all fields k:K ring    *)
(*    and spectral algebras (A,alg,spec) on the carrier type B, with the     *)
(*    validity rh_spectral_algebra k (rh_primes_scale_m s) A alg spec, and   *)
(*    over all tag tests (red, ph, l) on the labels of V (rh_tag_test) that  *)
(*    are good for V and lows (rh_tag_test_good). It is proved for all K and *)
(*    B; where it is used, the types of the spectral algebras are chosen.    *)
(*    The momenta P are those with rh_momentum_s P = lib_ereal(&1); the      *)
(*    logarithm is log(&(rh_primes_scale_m s)) (rh_primes_scale_m s >= 1).   *)
(*  - rh_gain: the division by the lane count is division by &n (the gain is *)
(*    0 for n = 0).                                                          *)
(*  - rh_unbounded_gain: the labels are the carrier of the view V (FINITE,   *)
(*    nonempty), the index set of the low signals is a FINITE set            *)
(*    J:idx->bool with lows:idx->rh_low (every finite type is equivalent to  *)
(*    such a set), and the validity of the lows is explicit:                 *)
(*    rh_low q (rh_view_carrier V) (lows i) on J. The lane count is not      *)
(*    zero: ~(n = 0). For all large scales is rh_primes_scale_large q sa.    *)
(*  - The lower bound on the gain (the statement of RH_GAIN_LOWER_BOUND): if *)
(*    kh is a model of Q (number_field kh /\                                 *)
(*    extension_degree (subfield_generated kh {},kh) I = 1), then            *)
(*    rh_unbounded_gain q sa kh H Jq (:K) (:B) holds for every digit prime   *)
(*    q with 1000000 <= q, valid scale parameters sa and cold prices H over  *)
(*    kh and Jq over the integers mod q. The theorem is polymorphic in the   *)
(*    type A of kh and in the phantom types K, B.                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/rh_comparison_tag_test.ml";;
needs "Tensor/rh_price_view_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The final output site and the view with outputs.                          *)
(* ------------------------------------------------------------------------- *)

let rh_final_site = new_definition
 `rh_final_site = (&1 / &100) % rh_axis`;;

let rh_view_with_final = new_definition
 `rh_view_with_final (q:num) (V:(real^2)view) (J:I->bool) (lows:I->rh_low)
                     (n:num) (y:num->idx->int) =
    rh_view_sup (rh_view_with_lows q V J lows)
      (rh_view_copy (rh_view_carrier V) rh_final_site
                    (\e:idx. \i:num. if i < n then y i e else &0))`;;

(* ------------------------------------------------------------------------- *)
(* Admissible configurations.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_admissible = new_definition
 `rh_admissible (q:num) (s:rh_scale) (C:num) (V:(real^2)view) (J:I->bool)
                (lows:I->rh_low) (n:num) (y:num->idx->int)
                (kty:K->bool) (bty:B->bool) <=>
    rh_low_ok V n J lows
      ((&(rh_primes_scale_m s)) pow 2 * (&(rh_primes_scale_b s)) pow 50)
      ((&(rh_primes_scale_m s)) pow C) /\
    (!j e. j < n /\ e IN rh_view_carrier V
           ==> rh_width_le (y j e)
                 (&(rh_primes_scale_m s) * rh_digit_prime_c q +
                  &C * sqrt(log(&(rh_primes_scale_m s))))) /\
    (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
        rh_tag_test_good s k spec red ph l V J lows
        ==> !j P. j < n /\ rh_momentum_s P = lib_ereal(&1)
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (rh_core_test_eval red ph (y j)) P)`;;

(* ------------------------------------------------------------------------- *)
(* Gain per lane.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_gain = new_definition
 `rh_gain (kh:A ring) (H:plane_price) (q:num)
          (Jq:plane_price_int) (V:(real^2)view)
          (J:I->bool) (lows:I->rh_low) (n:num) (y:num->idx->int) =
    (rh_price_center (integer_mod_ring q) Jq
       (rh_view_with_final q V J lows n y) -
     rh_price_center kh H V - rh_charge q J lows) / &n`;;

(* ------------------------------------------------------------------------- *)
(* Unbounded gain.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_unbounded_gain = new_definition
 `rh_unbounded_gain (q:num) (sa:num#real) (kh:A ring)
                    (H:plane_price)
                    (Jq:plane_price_int)
                    (kty:K->bool) (bty:B->bool) <=>
    ?C:num. !R:real.
      rh_primes_scale_large q sa
        (\s. ?(V:(real^2)view) (J:idx->bool) (lows:idx->rh_low) (n:num)
              (y:num->idx->int).
               FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
               FINITE J /\ ~(n = 0) /\
               (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
               rh_admissible q s C V J lows n y kty bty /\
               R <= rh_gain kh H q Jq V J lows n y)`;;
