(* ========================================================================= *)
(* Sensor laws. rh_activation_sensors_charged a S V pr U: U accounts for the *)
(* archimedean overhead on S (first-order cost of a common intercept shift,  *)
(* valid in the presence of additional sensors). The sensor laws are five:   *)
(* the barred limit, domination of positive parts sensor by sensor           *)
(* (monotonicity), convexity in a common shift of added sensors, the         *)
(* existence of an archimedean account and the product formula comparison at *)
(* pressure level.                                                           *)
(*                                                                           *)
(* No proposition names the sensor laws: they are the statement of the       *)
(* theorem RH_ACTIVATION_SENSORS_LAW of                                      *)
(* RH/rh_activation_sensor_product_formula.ml (which needs this file). The   *)
(* consequences RH_ACTIVATION_SENSORS_BAR_APPEND_MONO and _BAR_APPEND_LE     *)
(* stand behind that theorem, in the same file.                              *)
(*                                                                           *)
(* Encoding (RH/rh_activation_sensor_defs.ml, RH/rh_activation_sample.ml,    *)
(* RH/rh_primes_digit_defs.ml).                                              *)
(*  - Sensors over a ring r:R ring with labels the carrier Ls of the view    *)
(*    are (idx,R)rh_activation_sensors; their typing (finite index set,      *)
(*    valid tents, signals with values in R) is                              *)
(*    rh_activation_sensors_over r Ls S (RH/rh_activation_sensor_defs.ml).   *)
(*    K = Q: the sensors over the integers are                               *)
(*    (idx,int)rh_activation_sensors (every int is integral, so              *)
(*    rh_activation_sensors S is their typing) and the width bound is        *)
(*    rh_width_le. Sensors and tents are handled with                        *)
(*    rh_activation_sensors_append, _lower, _has, rh_activation_tent_w and   *)
(*    rh_activation_tent_valid_cut of RH/rh_activation_sensor_tent.ml; the   *)
(*    sums over the sensors of S are sums over rh_activation_sensors_i S.    *)
(*    Pricings are triples pr over the field a:A ring, typed by              *)
(*    rh_pricing r a pr.                                                     *)
(*  - The statement of RH_ACTIVATION_SENSORS_LAW is the conjunction of the   *)
(*    five laws in the order above. The barred limit, monotonicity and       *)
(*    convexity are polymorphic in the coefficient type R, the product       *)
(*    formula in the number field type K, and all five in the field type A;  *)
(*    the labels are idx. The proofs that use the laws instantiate the       *)
(*    types. The carrier of V is FINITE and not empty.                       *)
(*  - The barred limit: that the limit of f is x is                          *)
(*    limit euclideanreal f x rh_activation_bar_filter (the net of           *)
(*    RH/rh_activation_sensor_defs.ml). Convexity is f real_convex_on the    *)
(*    set of the nonnegative reals.                                          *)
(*  - The existence of an archimedean account and the product formula have   *)
(*    integer sensors (K = Q for the coefficients, O_K = Z). The number      *)
(*    field of the product formula is k:K ring (number_field k), with        *)
(*    i:K->A, places, samples and weights as in                              *)
(*    RH/rh_activation_arch_product_formula.ml; &0 <= c / t is a             *)
(*    hypothesis; the bounds at the places are Bv:(K->bool)->real. The       *)
(*    pricings are rh_cold_price_global a H k i and                          *)
(*    rh_cold_price_sample_pricing k v i av price; the bounds are asked      *)
(*    eventually (eventually .. rh_activation_bar_filter).                   *)
(*  - That T' has the signal of S at j with the tent t is                    *)
(*    rh_activation_sensors_has T' (rh_activation_sensors_z S j) t, an       *)
(*    equality of functions on idx.                                          *)
(* The universally quantified sensors of rh_activation_sensors_charged and   *)
(* of the laws are typed (rh_activation_sensors,                             *)
(* rh_activation_sensors_over).                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/rh_activation_sample.ml";;
needs "RH/rh_primes_digit_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Archimedean accounts.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_activation_sensors_charged = new_definition
 `rh_activation_sensors_charged (a:A ring) (S:rh_int_sensors)
     (V:(real^2)view)
     (pr:(A->real)#(plane_price#(int->A)))
     (U:real) <=>
    ?h R d.
      (!j. j IN rh_activation_sensors_i S ==> &0 <= h j) /\
      (!j. j IN rh_activation_sensors_i S ==> &0 <= R j) /\
      (!j l. j IN rh_activation_sensors_i S /\ l IN rh_view_carrier V
             ==> rh_width_le (rh_activation_sensors_z S j l) (h j)) /\
      (!j. j IN rh_activation_sensors_i S
           ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S j)
                                            (d j)) /\
      (!(T':rh_int_sensors) u.
         rh_activation_sensors T' /\ &0 <= u
         ==> rh_activation_sensors_bar integer_ring a
               (rh_activation_sensors_append S T') V pr -
             rh_activation_sensors_bar integer_ring a
               (rh_activation_sensors_append
                  (rh_activation_sensors_lower S (\j. u * (h j + R j))) T')
               V pr <=
             u * (U - &4 * sum (rh_activation_sensors_i S)
                               (\j. exp(--(R j)) / d j)))`;;
