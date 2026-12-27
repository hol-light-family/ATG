(* ========================================================================= *)
(* The pressure laws of Bose systems used downstream, at a fixed pricing and *)
(* scale (rh_bose_law_at). The Bose law is that they hold at every pricing   *)
(* and positive scale.                                                       *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_press.ml, RH/rh_pressure_bose_shift.ml,     *)
(* RH/rh_pressure_sector_law.ml).                                            *)
(*  - rh_bose_law_at r k pr t is a conjunction of eleven laws for the        *)
(*    coefficient ring r:A ring, the field k:B ring and the pricing pr; the  *)
(*    index sets of labels, rows and taps are sets of idx, the one-point     *)
(*    set is {ixunit}, the first injection into a sum ixsum is ixinl. The    *)
(*    conjuncts are, in order, the laws proved as RH_BOSE_PRESS_EMPTY,       *)
(*    _PRESS_COMAP, _PRESS_PROD, _PRESS_ADD_ROWS, _PRESS_MONO,               *)
(*    _PRESS_CONVEX, RH_BOSE_SHIFT_LE, RH_BOSE_MODEL_TRANSLATE,              *)
(*    RH_BOSE_AFFINE_LOWER, RH_BOSE_INCREMENT and RH_BOSE_WIRE.              *)
(*  - The finiteness of the index sets (in the first law also that the       *)
(*    carrier of the view is not empty) and the typing (valid systems,       *)
(*    weights in the weight rings, coefficient matrices and signals in       *)
(*    their carriers, the bijection e of the labels as BIJ, z typed on the   *)
(*    new rows) are hypotheses of the conjuncts. The weight 1 is ring_1 of   *)
(*    the weight ring (rh_bose_weights, or rh_bose_weight_ring k {ixunit} Xs *)
(*    for models). The product of the weights w and u is                     *)
(*    rh_bose_weight_prod k (ixprod Ls Ms) ixfst ixsnd ixinl ixinr w u.      *)
(*  - The central price of a view V is                                       *)
(*    rh_price_center k (rh_pricing_price pr) V                              *)
(*    (Tensor/rh_price_view_cost.ml); the pressures are extended reals: the  *)
(*    reals among them are lib_ereal, the operations lib_ereal_add,          *)
(*    lib_ereal_cmul, lib_ereal_le.                                          *)
(*  - No predicate names the Bose law: it is the theorem RH_BOSE_LAW         *)
(*    (RH/rh_pressure_bose_proof.ml), polymorphic in the coefficient and     *)
(*    field types.                                                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_press.ml";;
needs "RH/rh_pressure_bose_shift.ml";;
needs "RH/rh_pressure_sector_law.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_law_at = new_definition
 `rh_bose_law_at (r:A ring) (k:B ring)
     (pr:pricing)
     (t:real) <=>
  (!V. FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
       ==> rh_bose_press k (rh_bose_empty V:(A)rh_bose) pr t
             (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose))) =
           lib_ereal (rh_price_center k (rh_pricing_price pr) V)) /\
  (!TT Ms e w.
       rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE Ms /\
       FINITE (rh_bose_x TT) /\ BIJ e Ms (rh_bose_l TT) /\
       w IN ring_carrier (rh_bose_weights k TT)
       ==> rh_bose_press k (rh_bose_comap TT Ms e) pr t
             (rh_bose_weight_comap Ms e w) =
           rh_bose_press k TT pr t w) /\
  (!TT UU w u.
       rh_bose r TT /\ rh_bose r UU /\
       FINITE (rh_bose_l TT) /\ FINITE (rh_bose_l UU) /\
       FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
       w IN ring_carrier (rh_bose_weights k TT) /\
       u IN ring_carrier (rh_bose_weights k UU)
       ==> rh_bose_press k (rh_bose_prod r TT UU) pr t
             (rh_bose_weight_prod k (ixprod (rh_bose_l TT) (rh_bose_l UU))
                ixfst ixsnd ixinl ixinr w u) =
           lib_ereal_add (rh_bose_press k TT pr t w)
                         (rh_bose_press k UU pr t u)) /\
  (!TT Ys rw w.
       rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
       FINITE Ys /\ w IN ring_carrier (rh_bose_weights k TT)
       ==> rh_bose_press k (rh_bose_add_rows r TT Ys rw) pr t
             (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
           rh_bose_press k TT pr t w) /\
  (!TT UU f w.
       rh_bose r TT /\ rh_bose r UU /\ FINITE (rh_bose_l TT) /\
       FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
       rh_bose_embeds r TT UU f /\ w IN ring_carrier (rh_bose_weights k TT)
       ==> lib_ereal_le (rh_bose_press k TT pr t w)
             (rh_bose_press k UU pr t (rh_bose_weight_rename k (rh_bose_l TT) f w))) /\
  (!TT r1 r2 a1 a2 u v w.
       rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
       &0 <= u /\ &0 <= v /\ u + v = &1 /\
       w IN ring_carrier (rh_bose_weights k TT)
       ==> lib_ereal_le
             (rh_bose_press k
                (rh_bose_place TT (\x. u % r1 x + v % r2 x)
                                  (\i. u % a1 i + v % a2 i)) pr t w)
             (lib_ereal_add
                (lib_ereal_cmul u (rh_bose_press k (rh_bose_place TT r1 a1) pr t w))
                (lib_ereal_cmul v
                   (rh_bose_press k (rh_bose_place TT r2 a2) pr t w)))) /\
  (!TT Xs Ys z w.
       rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\ FINITE (rh_bose_l TT) /\
       FINITE Xs /\ FINITE Ys /\
       (!y. y IN Ys
            ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs)) /\
       (!y. y IN Ys
            ==> rh_bose_taps r TT (rh_signal_rename r (rh_bose_l TT) ixinl (z y))
                             (rh_bose_row TT (ixinr y))) /\
       (!y l. y IN Ys /\ l IN rh_bose_l TT ==> z y l monomial_1 = ring_0 r) /\
       w IN ring_carrier (rh_bose_weights k TT)
       ==> lib_ereal_le
             (rh_bose_press k (rh_bose_shift r TT z) pr t
                (rh_bose_weight_shift k (rh_bose_l TT)
                   (\y. rh_signal_map (rh_bose_l TT) (rh_pricing_map pr) (z y)) w))
             (rh_bose_press k TT pr t w)) /\
  (!Xs Is rw a Am s.
       FINITE Xs /\ FINITE Is /\
       (!i x. i IN Is /\ x IN Xs ==> Am i x IN ring_carrier r)
       ==> rh_bose_press k
             (rh_bose_model r Xs (\x. rw x + s) Is (\i. a i + s) Am) pr t
             (ring_1 (rh_bose_weight_ring k {ixunit} Xs)) =
           rh_bose_press k (rh_bose_model r Xs rw Is a Am) pr t
             (ring_1 (rh_bose_weight_ring k {ixunit} Xs))) /\
  (!TT Ys rw Is a Am z w.
       rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
       FINITE Ys /\ FINITE Is /\
       (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
       (!i. i IN Is ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
       w IN ring_carrier (rh_bose_weights k TT)
       ==> lib_ereal_le
             (lib_ereal_add (rh_bose_press k TT pr t w)
                (rh_bose_press k (rh_bose_model r Ys rw Is a Am) pr t
                   (ring_1 (rh_bose_weight_ring k {ixunit} Ys))))
             (rh_bose_press k
                (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) Is a
                   (\i. ring_add
                          (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                          (rh_signal_lin r (rh_bose_l TT)
                             (ixsum (rh_bose_x TT) Ys) Ys (Am i)
                             (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))
                          (rh_signal_rename r (rh_bose_l TT) ixinl (z i))))
                pr t (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))) /\
  (!TT Ys rw Is a Js b Am Bm z w.
       rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
       FINITE Ys /\ FINITE Is /\ FINITE Js /\
       (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
       (!j y. j IN Js /\ y IN Ys ==> Bm j y IN ring_carrier r) /\
       (!y. y IN Ys ==> z y IN ring_carrier (rh_bose_signals r TT)) /\
       (!y. y IN Ys ==> rh_bose_taps r TT (z y) (rw y)) /\
       (!i. i IN Is
            ==> rh_bose_taps r TT
                  (rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys (Am i) z)
                  (a i)) /\
       w IN ring_carrier (rh_bose_weights k TT)
       ==> lib_ereal_le
             (lib_ereal_add
                (rh_bose_press k
                   (rh_bose_add_taps TT Js b
                      (\j. rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys
                             (Bm j) z)) pr t w)
                (rh_bose_press k (rh_bose_model r Ys rw Is a Am) pr t
                   (ring_1 (rh_bose_weight_ring k {ixunit} Ys))))
             (lib_ereal_add (rh_bose_press k TT pr t w)
                (rh_bose_press k
                   (rh_bose_add_taps (rh_bose_model r Ys rw Is a Am) Js b
                      (\j. rh_signal_lin r {ixunit} Ys Ys (Bm j)
                             (rh_signal_var r {ixunit}))) pr t
                   (ring_1 (rh_bose_weight_ring k {ixunit} Ys))))) /\
  (!rp ap.
       rh_pair_b ap < rh_pair_b rp
       ==> rh_bose_press k
             (rh_bose_model r {ixunit} (\x. rp) {ixunit} (\i. ap)
                (\i x. ring_1 r)) pr t
             (ring_1 (rh_bose_weight_ring k {ixunit} {ixunit})) =
           lib_ereal (norm (rh_pair_site ap - rh_pair_site rp) *
                      log (&1 / (&1 - exp (((rh_pair_b ap - rh_pair_b rp) / t) /
                                           norm (rh_pair_site ap -
                                                 rh_pair_site rp))))))`;;
