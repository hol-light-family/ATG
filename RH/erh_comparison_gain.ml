(* ========================================================================= *)
(* The finite comparison interface, for a general number field K: the view   *)
(* T plus (low residues, then the outputs as one tuple at the final site),   *)
(* admissibility of a configuration at one scale, the gain per lane,         *)
(* unbounded gain (admissible examples with arbitrarily large gain at all    *)
(* large scales). The gain lower bound is the statement of                   *)
(* ERH_GAIN_LOWER_BOUND (RH/erh_comparison_unbounded_gain.ml); no            *)
(* proposition names it. General version of RH/rh_comparison_gain.ml.        *)
(*                                                                           *)
(*   rh_final_site                       the final site (of                  *)
(*                                       RH/rh_comparison_gain.ml)           *)
(*   erh_view_with_final Q V J lows n y  the view T plus                     *)
(*   erh_admissible kh Q s C V J lows n y (:K) (:B)                          *)
(*                                       admissibility at the scale s        *)
(*   erh_gain kh H Q Jq V J lows n y     the gain per lane                   *)
(*   erh_unbounded_gain kh Q sa H Jq (:K) (:B)                               *)
(*                                       unbounded gain                      *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_low_signal.ml,                                *)
(* RH/erh_comparison_tag_test.ml and Tensor/rh_price_view_cost.ml; otherwise *)
(* as in RH/rh_comparison_gain.ml).                                          *)
(*  - The number field K is kh:A ring, a digit prime is                      *)
(*    Q:(A)erh_digit_prime_data with erh_digit_prime kh Q (with              *)
(*    erh_digit_prime_q Q and erh_digit_prime_c kh Q), a scale is            *)
(*    s:rh_scale, scale parameters are sa:num#real. Views are                *)
(*    V:(real^2)view with the label set rh_view_carrier V; the low signals   *)
(*    are lows:I->(A)erh_low on an index set J:I->bool; the outputs are      *)
(*    y:num->idx->A used on lanes j < n and labels of V.                     *)
(*  - The cold price over K is H:(real^2)layout->(idx->A)->real option       *)
(*    (valid: rh_cold_price kh H); the cold price over the integers modulo   *)
(*    erh_digit_prime_q Q is Jq:(real^2)layout->(idx->int)->real option (J   *)
(*    is the index set of the low signals). The center price of a view V     *)
(*    under H is rh_price_center kh H V.                                     *)
(*  - The final site does not depend on K: it is rh_final_site of            *)
(*    RH/rh_comparison_gain.ml.                                              *)
(*  - erh_view_with_final: the tuple of the outputs is                       *)
(*    \e i. if i < n then y i e else ARB (the lanes i >= n do not separate   *)
(*    labels), copied at the final site on the labels of V.                  *)
(*  - erh_admissible: the width bound on y is erh_width_le                   *)
(*    (ring_of_integers kh), which also says that y has values in O_K on     *)
(*    the lanes j < n and the labels of V. As in RH/rh_comparison_gain.ml    *)
(*    the predicate takes two phantom arguments (kty:K->bool)                *)
(*    (bty:B->bool), used only through their types (pass (:K) and (:B)),     *)
(*    and quantifies over all fields k:K ring and spectral algebras          *)
(*    (A,alg,spec) on the carrier type B (rh_spectral_algebra), and over     *)
(*    all tag tests (red, ph, l) on the labels of V (erh_tag_test) that are  *)
(*    good for V and lows (erh_tag_test_good). The momenta P are those with  *)
(*    rh_momentum_s P = lib_ereal(&1); the logarithm is                      *)
(*    log(&(rh_primes_scale_m s)) (rh_primes_scale_m s >= 1).                *)
(*  - erh_gain: the division by the lane count is division by &n (the gain   *)
(*    is 0 for n = 0).                                                       *)
(*  - erh_unbounded_gain: as in RH/rh_comparison_gain.ml the labels are      *)
(*    the carrier of the view V (FINITE, nonempty), the index set of the     *)
(*    low signals is a FINITE set J:idx->bool with lows:idx->(A)erh_low,     *)
(*    and the validity of the lows is explicit:                              *)
(*    erh_low kh Q (rh_view_carrier V) (lows i) on J. The lane count is not  *)
(*    zero: ~(n = 0). For all large scales is                                *)
(*    rh_primes_scale_large (erh_digit_prime_q Q) sa.                        *)
(*  - The gain lower bound: the theorem ERH_GAIN_LOWER_BOUND                 *)
(*    (RH/erh_comparison_unbounded_gain.ml) is polymorphic in the type A     *)
(*    of the number fields kh:A ring (with erh_digit_prime kh Q, which       *)
(*    includes number_field kh) and in the phantom types K, B of the         *)
(*    spectral algebras (users take A = complex for the number fields        *)
(*    inside C). It states the unbounded gain for every digit prime Q with   *)
(*    1000000 <= erh_digit_prime_q Q, valid scale parameters sa              *)
(*    (rh_primes_scale_params sa) and cold prices H over kh and Jq over the  *)
(*    integers modulo erh_digit_prime_q Q.                                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/erh_comparison_tag_test.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "RH/rh_comparison_gain.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The view with outputs (the final site rh_final_site is reused).           *)
(* ------------------------------------------------------------------------- *)

let erh_view_with_final = new_definition
 `erh_view_with_final (Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
                      (lows:I->(A)erh_low) (n:num) (y:num->idx->A) =
    rh_view_sup (erh_view_with_lows Q V J lows)
      (rh_view_copy (rh_view_carrier V) rh_final_site
                    (\e:idx. \i:num. if i < n then y i e else (ARB:A)))`;;

(* ------------------------------------------------------------------------- *)
(* Admissible configurations.                                                *)
(* ------------------------------------------------------------------------- *)

let erh_admissible = new_definition
 `erh_admissible (kh:A ring) (Q:(A)erh_digit_prime_data) (s:rh_scale)
                 (C:num) (V:(real^2)view)
                 (J:I->bool) (lows:I->(A)erh_low) (n:num) (y:num->idx->A)
                 (kty:K->bool) (bty:B->bool) <=>
    erh_low_ok V n J lows
      ((&(rh_primes_scale_m s)) pow 2 * (&(rh_primes_scale_b s)) pow 50)
      ((&(rh_primes_scale_m s)) pow C) /\
    (!j e. j < n /\ e IN rh_view_carrier V
           ==> erh_width_le (ring_of_integers kh) (y j e)
                 (&(rh_primes_scale_m s) * erh_digit_prime_c kh Q +
                  &C * sqrt(log(&(rh_primes_scale_m s))))) /\
    (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l /\
        erh_tag_test_good s k spec red ph l V J lows
        ==> !j P. j < n /\ rh_momentum_s P = lib_ereal(&1)
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (erh_core_test_eval red ph (y j)) P)`;;

(* ------------------------------------------------------------------------- *)
(* Gain per lane.                                                            *)
(* ------------------------------------------------------------------------- *)

let erh_gain = new_definition
 `erh_gain (kh:A ring) (H:plane_price)
           (Q:(A)erh_digit_prime_data)
           (Jq:plane_price_int) (V:(real^2)view)
           (J:I->bool) (lows:I->(A)erh_low) (n:num) (y:num->idx->A) =
    (rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
       (erh_view_with_final Q V J lows n y) -
     rh_price_center kh H V - erh_charge Q J lows) / &n`;;

(* ------------------------------------------------------------------------- *)
(* Unbounded gain.                                                           *)
(* ------------------------------------------------------------------------- *)

let erh_unbounded_gain = new_definition
 `erh_unbounded_gain (kh:A ring) (Q:(A)erh_digit_prime_data) (sa:num#real)
                     (H:plane_price)
                     (Jq:plane_price_int)
                     (kty:K->bool) (bty:B->bool) <=>
    ?C:num. !R:real.
      rh_primes_scale_large (erh_digit_prime_q Q) sa
        (\s. ?(V:(real^2)view) (J:idx->bool) (lows:idx->(A)erh_low) (n:num)
              (y:num->idx->A).
               FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
               FINITE J /\ ~(n = 0) /\
               (!i. i IN J ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
               erh_admissible kh Q s C V J lows n y kty bty /\
               R <= erh_gain kh H Q Jq V J lows n y)`;;
