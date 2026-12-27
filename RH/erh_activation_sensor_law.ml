(* ========================================================================= *)
(* Sensor laws: statement (general number field K).                          *)
(*                                                                           *)
(* General version of RH/rh_activation_sensor_law.ml, whose                  *)
(* rh_activation_sensors_charged and whose laws for number fields (the last  *)
(* two of RH_ACTIVATION_SENSORS_LAW) have integer sensors (O_K = Z, the      *)
(* width bound rh_width_le on Z).                                            *)
(*                                                                           *)
(*   erh_activation_sensors_charged k a S V pr U   U accounts for the        *)
(*                                                 archimedean overhead on S *)
(*                                                                           *)
(* Encoding (RH/rh_activation_sensor_defs.ml, RH/erh_activation_sample.ml,   *)
(* RH/erh_primes_digit_defs.ml).                                             *)
(*  - Sensors over a ring r:R ring with labels the carrier Ls of the view    *)
(*    are (idx,R)rh_activation_sensors; their typing (finite index set,      *)
(*    valid tents, signals with values in R) is                              *)
(*    rh_activation_sensors_over r Ls S. The number field K is k:K ring      *)
(*    (number_field k) and O_K is ring_of_integers k, a subring of k on the  *)
(*    type K, so sensors over O_K are (idx,K)rh_activation_sensors with      *)
(*    rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V),   *)
(*    and pricings with coefficients O_K are triples pr with                 *)
(*    rh_pricing (ring_of_integers k) a pr (maps K->A). The width bound on   *)
(*    O_K is erh_width_le (ring_of_integers k) (it includes membership in    *)
(*    O_K). Sensors and tents are handled with                               *)
(*    rh_activation_sensors_append, _lower, _has, rh_activation_tent_w and   *)
(*    rh_activation_tent_valid_cut of RH/rh_activation_sensor_tent.ml; the   *)
(*    sums over the sensors of S are sums over rh_activation_sensors_i S.    *)
(*  - erh_activation_sensors_charged takes the number field k first; the     *)
(*    universally quantified extra sensors T' are typed over O_K.            *)
(*  - No proposition names the sensor laws: they are the statement of the    *)
(*    theorem ERH_ACTIVATION_SENSORS_LAW of                                  *)
(*    RH/erh_activation_sensor_product_formula.ml, a conjunction of five     *)
(*    laws. The barred limit, monotonicity and convexity are polymorphic in  *)
(*    the coefficient type R (for any ring r:R ring); the existence of an    *)
(*    archimedean account and the product formula are polymorphic in the     *)
(*    number field type K (for any number field k:K ring with coefficients   *)
(*    ring_of_integers k); all are polymorphic in the field type A, and the  *)
(*    labels are idx. The proofs that use the laws instantiate the types     *)
(*    (R = K). The first three laws are those of RH_ACTIVATION_SENSORS_LAW.  *)
(*    The carrier of V is FINITE and not empty.                              *)
(*  - The monotonicity law is proved for every coefficient ring by           *)
(*    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_MONO                          *)
(*    (RH/rh_activation_sensor_product_formula.ml, which this file also      *)
(*    needs); ERH_ACTIVATION_SENSORS_LAW cites it. Its consequences are      *)
(*    RH_ACTIVATION_SENSORS_BAR_APPEND_MONO, _BAR_APPEND_LE of that file.    *)
(*  - The barred limit: that the limit of f is x is                          *)
(*    limit euclideanreal f x rh_activation_bar_filter (the net of           *)
(*    RH/rh_activation_sensor_defs.ml). Convexity is f real_convex_on the    *)
(*    set of the nonnegative reals.                                          *)
(*  - The product formula: the map from K to A is i:K->A with                *)
(*    ring_homomorphism (k,a) i, the product formula of H at i is            *)
(*    rh_cold_price_product_formula_at a H k i, the set of places is a       *)
(*    FINITE subset D of tr_arith_fin_place k, the weight of a place v is    *)
(*    tr_arith_place_weight k (INR v); a sample at v is its data av, price   *)
(*    with rh_cold_price_sample a H k i (c / t) v av price, and              *)
(*    &0 <= c / t is a hypothesis; the bounds at the places are              *)
(*    Bv:(K->bool)->real. The pricings are erh_cold_price_global a H i and   *)
(*    erh_cold_price_sample_pricing k v i av price; the bounds are asked     *)
(*    eventually (eventually .. rh_activation_bar_filter).                   *)
(*  - That T' has the signal of S at j with the tent t is                    *)
(*    rh_activation_sensors_has T' (rh_activation_sensors_z S j) t, an       *)
(*    equality of functions on idx.                                          *)
(* The universally quantified sensors of erh_activation_sensors_charged and  *)
(* of the laws are typed (rh_activation_sensors_over).                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/erh_activation_sample.ml";;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Archimedean accounts.                                                     *)
(* ------------------------------------------------------------------------- *)

let erh_activation_sensors_charged = new_definition
 `erh_activation_sensors_charged (k:K ring) (a:A ring)
     (S:(idx,K)rh_activation_sensors) (V:(real^2)view)
     (pr:(A->real)#(plane_price#(K->A)))
     (U:real) <=>
    ?h R d.
      (!j. j IN rh_activation_sensors_i S ==> &0 <= h j) /\
      (!j. j IN rh_activation_sensors_i S ==> &0 <= R j) /\
      (!j l. j IN rh_activation_sensors_i S /\ l IN rh_view_carrier V
             ==> erh_width_le (ring_of_integers k)
                   (rh_activation_sensors_z S j l) (h j)) /\
      (!j. j IN rh_activation_sensors_i S
           ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S j)
                                            (d j)) /\
      (!(T':(idx,K)rh_activation_sensors) u.
         rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V)
           T' /\ &0 <= u
         ==> rh_activation_sensors_bar (ring_of_integers k) a
               (rh_activation_sensors_append S T') V pr -
             rh_activation_sensors_bar (ring_of_integers k) a
               (rh_activation_sensors_append
                  (rh_activation_sensors_lower S (\j. u * (h j + R j))) T')
               V pr <=
             u * (U - &4 * sum (rh_activation_sensors_i S)
                               (\j. exp(--(R j)) / d j)))`;;
