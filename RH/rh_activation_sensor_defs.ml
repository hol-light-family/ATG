(* ========================================================================= *)
(* Sensor systems and prices. The barred limit along a fixed ultrafilter on  *)
(* the scale t tending to infinity; the total dummy cost of a sensor         *)
(* family; the Bose system applying the sensor masks to the sensor signals;  *)
(* its normalized pressure at scale t and the barred limit of the latter.    *)
(*                                                                           *)
(*   rh_activation_bar_filter            the ultrafilter of the barred limit *)
(*   RH_ACTIVATION_BAR_FILTER_LE, _POS   tends to infinity; eventually 0 < t *)
(*   rh_activation_sensors_dummy S t     the total dummy cost                *)
(*   rh_activation_sensors_bose r S V    the Bose system                     *)
(*   rh_activation_sensors_price r k S V pr t  its normalized pressure at t  *)
(*   rh_activation_sensors_bar r k S V pr      the barred limit of the price *)
(*   rh_activation_sensors_over r Ls S   the typing of a sensor family       *)
(*   RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR  two barred limits compare if  *)
(*                                       the functions do up to c / t        *)
(*   RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER, RH_ACTIVATION_LOW_FINAL_BOSE *)
(*                                       the typing facts of a typed family  *)
(*                                       and its Bose system                 *)
(*   RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS   the same over the integers    *)
(*                                                                           *)
(* Encoding (Tensor/lib_nets.ml, RH/rh_activation_sensor_mask.ml,            *)
(* RH/rh_activation_mask_price_defs.ml).                                     *)
(*  - rh_activation_bar_filter is a net (Tensor/lib_nets.ml): a chosen       *)
(*    ultrafilter u (lib_ultrafilter u) with                                 *)
(*    lib_tendsto (\x. x) u at_posinfinity, by the choice operator (it       *)
(*    exists by LIB_ULTRAFILTER_EXISTS). RH_ACTIVATION_BAR_FILTER states     *)
(*    both properties.                                                       *)
(*  - Sensors are (L,R)rh_activation_sensors                                 *)
(*    (RH/rh_activation_sensor_tent.ml); in rh_activation_sensors_bose,      *)
(*    _price and _bar the labels are idx (the carrier of the label view      *)
(*    V:(real^2)view) and the coefficients A, over the ring r:A ring; the    *)
(*    sum over the sensors of S is the sum over rh_activation_sensors_i S;   *)
(*    their masks are rh_activation_sensors_masks S.                         *)
(*  - A pricing is a triple pr over the field k:B ring (rh_pricing r k pr    *)
(*    in the users). The barred limit is the choice of a limit of the price  *)
(*    along rh_activation_bar_filter (limit euclideanreal), unspecified when *)
(*    there is none.                                                         *)
(*  - rh_activation_sensors_over r Ls S is the typing of a sensor family     *)
(*    over r on the labels Ls (finite index set, valid tents, signals in the *)
(*    carrier of r on Ls).                                                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_nets.ml";;
needs "RH/rh_activation_sensor_mask.ml";;
needs "RH/rh_activation_mask_price_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The barred limit.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_activation_bar_filter = new_definition
 `rh_activation_bar_filter =
    @u:real net. lib_ultrafilter u /\ lib_tendsto (\x. x) u at_posinfinity`;;

let RH_ACTIVATION_BAR_FILTER = prove
 (`lib_ultrafilter rh_activation_bar_filter /\
   lib_tendsto (\x. x) rh_activation_bar_filter at_posinfinity`,
  ASM_SMT_TAC[rh_activation_bar_filter; LIB_ULTRAFILTER_EXISTS;
    TRIVIAL_LIMIT_AT_POSINFINITY]);;

let RH_ACTIVATION_BAR_FILTER_LE = prove
 (`lib_tendsto (\x. x) rh_activation_bar_filter at_posinfinity`,
  REWRITE_TAC[RH_ACTIVATION_BAR_FILTER]);;

let RH_ACTIVATION_BAR_FILTER_POS = prove
 (`eventually (\t. &0 < t) rh_activation_bar_filter`,
  MATCH_MP_TAC(REWRITE_RULE[lib_tendsto] RH_ACTIVATION_BAR_FILTER_LE) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  EXISTS_TAC `&1` THEN REAL_ARITH_TAC);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INV_ZERO = prove
 (`!c. ((\t. c / t) ---> &0) rh_activation_bar_filter`,
  GEN_TAC THEN REWRITE_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN MP_TAC RH_ACTIVATION_BAR_FILTER_LE THEN
  REWRITE_TAC[lib_tendsto] THEN
  DISCH_THEN(MP_TAC o SPEC `\t:real. abs(c / t - &0) < e`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  EXISTS_TAC `abs c / e + &1` THEN ASM_SMT_TAC[REAL_LE_DIV; REAL_SUB_RZERO;
    REAL_ABS_DIV; REAL_LT_LDIV_EQ]);;

let RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR = prove
 (`!(f:real->real) g a b c.
        limit euclideanreal f a rh_activation_bar_filter /\
        limit euclideanreal g b rh_activation_bar_filter /\
        (!t. &0 < t ==> f t <= g t + c / t)
        ==> a <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\t. (g:real->real) t + c / t) ---> b) rh_activation_bar_filter`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_ADD_RID] THEN
    MATCH_MP_TAC REALLIM_ADD THEN ASM_SMT_TAC[tendsto_real_def;
      RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INV_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[REALLIM_LE; tendsto_real_def; RH_ACTIVATION_BAR_FILTER;
    lib_ultrafilter; RH_ACTIVATION_BAR_FILTER_POS; EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Dummy costs, systems, prices.                                             *)
(* ------------------------------------------------------------------------- *)

let rh_activation_sensors_dummy = new_definition
 `rh_activation_sensors_dummy (S:(L,R)rh_activation_sensors) (t:real) =
    sum (rh_activation_sensors_i S)
        (\i. rh_mask_dummy (rh_activation_sensors_masks S i) t)`;;

let rh_activation_sensors_bose = new_definition
 `rh_activation_sensors_bose (r:A ring) (S:(idx,A)rh_activation_sensors)
                             (V:(real^2)view) =
    rh_view_mask_bose r V (rh_activation_sensors_i S)
      (rh_activation_sensors_masks S) (rh_activation_sensors_z S)`;;

let rh_activation_sensors_price = new_definition
 `rh_activation_sensors_price (r:A ring) (k:B ring)
     (S:(idx,A)rh_activation_sensors) (V:(real^2)view)
     (pr:pricing)
     (t:real) =
    rh_pricing_mask_price r k pr t V (rh_activation_sensors_i S)
      (rh_activation_sensors_masks S) (rh_activation_sensors_z S)`;;

let rh_activation_sensors_bar = new_definition
 `rh_activation_sensors_bar (r:A ring) (k:B ring)
     (S:(idx,A)rh_activation_sensors) (V:(real^2)view)
     (pr:pricing) =
    @x. limit euclideanreal (rh_activation_sensors_price r k S V pr) x
              rh_activation_bar_filter`;;

(* ------------------------------------------------------------------------- *)
(* Typed sensor families.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_activation_sensors_over = new_definition
 `rh_activation_sensors_over (r:R ring) (Ls:idx->bool)
                             (S:(idx,R)rh_activation_sensors) <=>
    rh_activation_sensors S /\
    (!j l. j IN rh_activation_sensors_i S /\ l IN Ls
           ==> rh_activation_sensors_z S j l IN ring_carrier r)`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas on appended and typed sensor families.                             *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY = prove
 (`!(S:(L,R)rh_activation_sensors) T'.
        rh_activation_sensors_i (rh_activation_sensors_append S T') =
        ixsum (rh_activation_sensors_i S) (rh_activation_sensors_i T') /\
        rh_activation_sensors_tent (rh_activation_sensors_append S T') =
        rh_activation_sensors_elim (rh_activation_sensors_tent S)
                                   (rh_activation_sensors_tent T') /\
        rh_activation_sensors_z (rh_activation_sensors_append S T') =
        rh_activation_sensors_elim (rh_activation_sensors_z S)
                                   (rh_activation_sensors_z T')`,
  REWRITE_TAC[rh_activation_sensors_append; rh_activation_sensors_i;
              rh_activation_sensors_tent; rh_activation_sensors_z]);;

let RH_ACTIVATION_SENSOR_DEFS_FORALL_IXSUM = prove
 (`!(X:idx->bool) Y (P:idx->bool).
        (!j. j IN ixsum X Y ==> P j) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  MATCH_ACCEPT_TAC TR_BASIC_FORALL_IN_IXSUM);;

let RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND = prove
 (`!(r:R ring) (Ls:idx->bool) (S:(idx,R)rh_activation_sensors) T'.
        rh_activation_sensors_over r Ls S /\ rh_activation_sensors_over r Ls T'
        ==> rh_activation_sensors_over r Ls (rh_activation_sensors_append S T')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_activation_sensors_over] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_APPEND] THEN
  REWRITE_TAC[rh_activation_sensors_append; rh_activation_sensors_i;
              rh_activation_sensors_z; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              RH_ACTIVATION_SENSOR_DEFS_FORALL_IXSUM;
              RH_ACTIVATION_SENSORS_ELIM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The typing facts of a sensor family and its Bose system.                  *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER = prove
 (`!(r:R ring) Ls (S:(idx,R)rh_activation_sensors).
        rh_activation_sensors_over r Ls S
        ==> FINITE (rh_activation_sensors_i S) /\
            (!i. i IN rh_activation_sensors_i S
                 ==> rh_activation_tent (rh_activation_sensors_tent S i) /\
                     rh_mask_valid (rh_activation_sensors_masks S i) /\
                     rh_pl_fun (rh_mask_profile (rh_activation_sensors_masks S
                       i))
                               (vec 0) < &0) /\
            (!i l. i IN rh_activation_sensors_i S /\ l IN Ls
                   ==> rh_activation_sensors_z S i l IN ring_carrier r)`,
  ASM_SMT_TAC[rh_activation_sensors_over; rh_activation_sensors;
    RH_ACTIVATION_SENSORS_NEG; rh_activation_sensors_masks;
    RH_ACTIVATION_TENT_MASK_VALID]);;

let RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS = prove
 (`!(S:rh_int_sensors).
     rh_activation_sensors S
     ==> FINITE (rh_activation_sensors_i S) /\
         (!i. i IN rh_activation_sensors_i S
              ==> rh_mask_valid (rh_activation_sensors_masks S i)) /\
         (!i. i IN rh_activation_sensors_i S
              ==> rh_pl_fun (rh_mask_profile (rh_activation_sensors_masks S i))
                    (vec 0) < &0) /\
         (!i. i IN rh_activation_sensors_i S
              ==> rh_activation_tent (rh_activation_sensors_tent S i)) /\
         (!Ls. rh_activation_sensors_over integer_ring Ls S)`,
  ASM_SMT_TAC[rh_activation_sensors; rh_activation_sensors_masks;
    RH_ACTIVATION_TENT_MASK_VALID; RH_ACTIVATION_SENSORS_NEG;
    rh_activation_sensors_over; INTEGER_RING]);;

let RH_ACTIVATION_LOW_FINAL_BOSE = prove
 (`!(r:A ring) (S:(idx,A)rh_activation_sensors) (V:(real^2)view).
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> rh_bose r (rh_activation_sensors_bose r S V) /\
            FINITE (rh_bose_x (rh_activation_sensors_bose r S V)) /\
            rh_bose_l (rh_activation_sensors_bose r S V) = rh_view_carrier V`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_activation_sensors_over; rh_activation_sensors] THEN
  STRIP_TAC THEN
  REWRITE_TAC[rh_activation_sensors_bose; rh_view_mask_bose] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MASKS; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY;
     RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; rh_activation_sensors_masks;
       RH_ACTIVATION_TENT_MASK_VALID];
    ASM_SMT_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_x;
      RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; TR_BASIC_FINITE_IXSUM; FINITE_EMPTY;
      TR_BASIC_FINITE_IXSIGMA; rh_mask_valid; rh_activation_sensors_masks;
        RH_ACTIVATION_TENT_MASK_VALID];
    ASM_SMT_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
      rh_bose_label; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY]]);;
