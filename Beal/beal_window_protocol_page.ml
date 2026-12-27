(* ========================================================================= *)
(* The page properties of a protocol of multiplexed sensors in the           *)
(* laboratories of a zoom (boundedness of the price, equality of the cold    *)
(* prices at all places, domination, the product formula, homogeneity, and   *)
(* the two scaling laws), and the proposition that every protocol has them.  *)
(*                                                                           *)
(*   beal_gauss_zoom_page (:I) k i S Q A J D N P                             *)
(*                         the page properties of the protocol P             *)
(*   BEAL_GAUSS_ZOOM_PAGE_DOM, _PF, _HOM, _COLD_SCALE, _THERMAL_SCALE        *)
(*                         the last five of its seven conditions (the        *)
(*                         projections)                                      *)
(*   beal_gauss_zoom_window_protocol (:I) k i S Q                            *)
(*                         every protocol has the page properties            *)
(*   BEAL_GAUSS_ZOOM_WINDOW_PROTOCOL_PAGE                                    *)
(*                         its unfolding: the page of a protocol             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_gauss_zoom_page is a predicate defined by the conjunction of its   *)
(*   seven conditions, with one projection theorem for each of the last five *)
(*   (the boundedness and the equality of the cold prices have none). The    *)
(*   system and the zoom are S:beal_gsys, Q:beal_gzoom; i:K->A is the        *)
(*   embedding; the protocol is P:beal_wp_mux on A:beal_env with the index   *)
(*   sets J, D and N slots (Beal/beal_sensor_multiplexing.ml). The predicate *)
(*   does not contain the typing of S, Q, P (beal_gauss_system,              *)
(*   beal_gauss_zoom, beal_wp_mux): the statements that use a page have it,  *)
(*   as for every validity predicate.                                        *)
(* - The price of P in a scaled model Z at (v, kappa) is                     *)
(*   beal_wp_mux_cost k v kappa A J D N P Z de (Beal/beal_sensor_read.ml):   *)
(*   the place and the temperature of the model are arguments. The cold      *)
(*   laboratory beal_gauss_zoom_cold_lab k i S Q v is a model at (v, 0), the *)
(*   thermal laboratory beal_gauss_zoom_thermal_lab k i S Q v kappa z one at *)
(*   (v, kappa), and beal_sm_scale k v Z g one at the same (v, kappa) as Z   *)
(*   (Beal/beal_gauss_local_model.ml).                                       *)
(* - THE TYPES. The laboratories of the zoom have the arena type B of the    *)
(*   system and the outer index type J of the zoom (type variables of        *)
(*   beal_gsys and beal_gzoom). The condition of boundedness quantifies over *)
(*   the scaled models Z:beal_sm with the arena type B of the system and the *)
(*   outer index type I of the PHANTOM argument (:I), which comes first (as  *)
(*   beal_wp_system (:B) (:I) of Beal/beal_window_price_system.ml and as     *)
(*   beal_wp_mux_bounded (:B) (:I) of Beal/beal_sensor_formula.ml, whose     *)
(*   body at D, v, kappa, de is literally this conjunct; the arena type      *)
(*   needs no phantom here because the type of S contains it).               *)
(* - The quantifiers of the conditions are relative to the finite places     *)
(*   (v IN tr_arith_fin_place k), to &0 < kappa and &0 < g, to               *)
(*   z IN beal_gauss_zoom_z Q v kappa, and to finite sets V of finite        *)
(*   places; in the domination                                               *)
(*   beal_wp_win_d (beal_wp_mux_win P j) = ring_1 k is asked for j IN D.     *)
(*   The shift is de:idx->real, the zero shift \j. &0, the shift times g     *)
(*   \j. g * de j; the discount, the fee and the covering by V are           *)
(*   beal_wp_mux_discount P kappa, beal_wp_mux_fee k A D P,                  *)
(*   beal_wp_mux_covered k D P V (Beal/beal_window_protocol_fee.ml); the     *)
(*   weight of the place v is tr_arith_place_weight k (INR v); the mean of   *)
(*   the zoom is beal_gauss_zoom_mean Q v kappa; the scaled protocol is      *)
(*   beal_wp_mux_scale P g d; the index of D is called j (i is the           *)
(*   embedding).                                                             *)
(* - beal_gauss_zoom_window_protocol quantifies over all environments A with *)
(*   finite nonempty carrier, all finite index sets J, D of idx, all N and   *)
(*   all valid protocols.                                                    *)
(* Inputs: Beal/beal_window_protocol_fee.ml, Beal/beal_sensor_read.ml,       *)
(* Beal/beal_gauss_local_model.ml.                                           *)
(* Used in Beal/beal_window_protocol_main.ml (BEAL_GAUSS_ZOOM_PAGE and       *)
(* BEAL_GAUSS_ZOOM_SHEET prove the two predicates) and in                    *)
(* Beal/beal_window_price_protocol_bounds.ml                                 *)
(* (BEAL_GAUSS_ZOOM_PAGE_COLD_SCALE, _THERMAL_SCALE, _HOM, _DOM, _PF).       *)
(* Arithmetic priority: real. The only natural number is N:num (annotated).  *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_protocol_fee.ml";;
needs "Beal/beal_sensor_read.ml";;
needs "Beal/beal_gauss_local_model.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The page of a protocol P: what the zoom laboratories must satisfy for P.  *)
(* The conjuncts are, in this order, the boundedness of the price, the       *)
(* equality of the cold prices at all places and the conditions of           *)
(* BEAL_GAUSS_ZOOM_PAGE_DOM, _PF, _HOM, _COLD_SCALE,                         *)
(* _THERMAL_SCALE. ui is the phantom (:I): the outer index type of the       *)
(* scaled models of the first conjunct (their arena type is the arena type B *)
(* of the system).                                                           *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_zoom_page = new_definition
 `beal_gauss_zoom_page (ui:I->bool) (k:K ring) (i:K->A) (S:beal_gsys)
                       (Q:beal_gzoom) (A:beal_env) (J:idx->bool)
                       (D:idx->bool) (N:num) (P:beal_wp_mux) <=>
    (!v kappa de.
        v IN tr_arith_fin_place k
        ==> ?M. !Z:beal_sm.
                   beal_sm_scaled_model k v kappa Z
                   ==> abs(beal_wp_mux_cost k v kappa A J D N P Z de) <= M) /\
    (!v v' de.
        v IN tr_arith_fin_place k /\ v' IN tr_arith_fin_place k
        ==> beal_wp_mux_cost k v (&0) A J D N P
              (beal_gauss_zoom_cold_lab k i S Q v) de =
            beal_wp_mux_cost k v' (&0) A J D N P
              (beal_gauss_zoom_cold_lab k i S Q v') de) /\
    (!v0 v kappa z de.
        v0 IN tr_arith_fin_place k /\
        (!j. j IN D ==> beal_wp_win_d (beal_wp_mux_win P j) = ring_1 k) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        z IN beal_gauss_zoom_z Q v kappa
        ==> beal_wp_mux_cost k v kappa A J D N P
              (beal_gauss_zoom_thermal_lab k i S Q v kappa z) de <=
            beal_wp_mux_cost k v0 (&0) A J D N P
              (beal_gauss_zoom_cold_lab k i S Q v0) de) /\
    (!v0 V kappa.
        v0 IN tr_arith_fin_place k /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        beal_wp_mux_covered k D P V /\ &0 < kappa
        ==> sum V (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_mux_cost k v0 (&0) A J D N P
                          (beal_gauss_zoom_cold_lab k i S Q v0) (\j. &0) -
                        beal_gauss_zoom_mean Q v kappa
                          (\z. beal_wp_mux_cost k v kappa A J D N P
                                 (beal_gauss_zoom_thermal_lab k i S Q v
                                                              kappa z)
                                 (\j. &0)))) <=
            beal_wp_mux_cost k v0 (&0) A J D N P
              (beal_gauss_zoom_cold_lab k i S Q v0)
              (beal_wp_mux_discount P kappa) -
            beal_wp_mux_cost k v0 (&0) A J D N P
              (beal_gauss_zoom_cold_lab k i S Q v0) (\j. &0) +
            kappa * beal_wp_mux_fee k A D P) /\
    (!v de g.
        v IN tr_arith_fin_place k /\ &0 < g
        ==> beal_wp_mux_cost k v (&0) A J D N (beal_wp_mux_scale P g (&1))
              (beal_gauss_zoom_cold_lab k i S Q v) (\j. g * de j) =
            g * beal_wp_mux_cost k v (&0) A J D N P
                  (beal_gauss_zoom_cold_lab k i S Q v) de) /\
    (!v de g.
        v IN tr_arith_fin_place k /\ &0 < g
        ==> beal_wp_mux_cost k v (&0) A J D N P
              (beal_sm_scale k v (beal_gauss_zoom_cold_lab k i S Q v) g) de =
            inv g *
            beal_wp_mux_cost k v (&0) A J D N (beal_wp_mux_scale P g (inv g))
              (beal_gauss_zoom_cold_lab k i S Q v) de) /\
    (!v kappa z de g.
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        z IN beal_gauss_zoom_z Q v kappa /\ &0 < g
        ==> beal_wp_mux_cost k v kappa A J D N P
              (beal_sm_scale k v
                 (beal_gauss_zoom_thermal_lab k i S Q v kappa z) g) de =
            inv g *
            beal_wp_mux_cost k v kappa A J D N
              (beal_wp_mux_scale P g (inv g))
              (beal_gauss_zoom_thermal_lab k i S Q v kappa z) de)`;;

let BEAL_GAUSS_ZOOM_PAGE_DOM = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) A J D (N:num) P
    v0 v kappa z de.
        beal_gauss_zoom_page (:I) k i S Q A J D N P /\
        v0 IN tr_arith_fin_place k /\
        (!j. j IN D ==> beal_wp_win_d (beal_wp_mux_win P j) = ring_1 k) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        z IN beal_gauss_zoom_z Q v kappa
        ==> beal_wp_mux_cost k v kappa A J D N P
              (beal_gauss_zoom_thermal_lab k i S Q v kappa z) de <=
            beal_wp_mux_cost k v0 (&0) A J D N P
              (beal_gauss_zoom_cold_lab k i S Q v0) de`,
  ASM_SMT_TAC[beal_gauss_zoom_page]);;

let BEAL_GAUSS_ZOOM_PAGE_PF = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) A J D (N:num) P
    v0 V kappa.
        beal_gauss_zoom_page (:I) k i S Q A J D N P /\
        v0 IN tr_arith_fin_place k /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        beal_wp_mux_covered k D P V /\ &0 < kappa
        ==> sum V (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_mux_cost k v0 (&0) A J D N P
                          (beal_gauss_zoom_cold_lab k i S Q v0) (\j. &0) -
                        beal_gauss_zoom_mean Q v kappa
                          (\z. beal_wp_mux_cost k v kappa A J D N P
                                 (beal_gauss_zoom_thermal_lab k i S Q v
                                                              kappa z)
                                 (\j. &0)))) <=
            beal_wp_mux_cost k v0 (&0) A J D N P
              (beal_gauss_zoom_cold_lab k i S Q v0)
              (beal_wp_mux_discount P kappa) -
            beal_wp_mux_cost k v0 (&0) A J D N P
              (beal_gauss_zoom_cold_lab k i S Q v0) (\j. &0) +
            kappa * beal_wp_mux_fee k A D P`,
  ASM_SMT_TAC[beal_gauss_zoom_page]);;

let BEAL_GAUSS_ZOOM_PAGE_HOM = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) A J D (N:num) P
    v de g.
        beal_gauss_zoom_page (:I) k i S Q A J D N P /\
        v IN tr_arith_fin_place k /\ &0 < g
        ==> beal_wp_mux_cost k v (&0) A J D N (beal_wp_mux_scale P g (&1))
              (beal_gauss_zoom_cold_lab k i S Q v) (\j. g * de j) =
            g * beal_wp_mux_cost k v (&0) A J D N P
                  (beal_gauss_zoom_cold_lab k i S Q v) de`,
  ASM_SMT_TAC[beal_gauss_zoom_page]);;

let BEAL_GAUSS_ZOOM_PAGE_COLD_SCALE = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) A J D (N:num) P
    v de g.
        beal_gauss_zoom_page (:I) k i S Q A J D N P /\
        v IN tr_arith_fin_place k /\ &0 < g
        ==> beal_wp_mux_cost k v (&0) A J D N P
              (beal_sm_scale k v (beal_gauss_zoom_cold_lab k i S Q v) g) de =
            inv g *
            beal_wp_mux_cost k v (&0) A J D N (beal_wp_mux_scale P g (inv g))
              (beal_gauss_zoom_cold_lab k i S Q v) de`,
  ASM_SMT_TAC[beal_gauss_zoom_page]);;

let BEAL_GAUSS_ZOOM_PAGE_THERMAL_SCALE = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) A J D (N:num) P
    v kappa z de g.
        beal_gauss_zoom_page (:I) k i S Q A J D N P /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        z IN beal_gauss_zoom_z Q v kappa /\ &0 < g
        ==> beal_wp_mux_cost k v kappa A J D N P
              (beal_sm_scale k v
                 (beal_gauss_zoom_thermal_lab k i S Q v kappa z) g) de =
            inv g *
            beal_wp_mux_cost k v kappa A J D N
              (beal_wp_mux_scale P g (inv g))
              (beal_gauss_zoom_thermal_lab k i S Q v kappa z) de`,
  ASM_SMT_TAC[beal_gauss_zoom_page]);;

(* ------------------------------------------------------------------------- *)
(* Every protocol on every environment has the page properties.              *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_zoom_window_protocol = new_definition
 `beal_gauss_zoom_window_protocol (ui:I->bool) (k:K ring) (i:K->A)
                                  (S:beal_gsys) (Q:beal_gzoom) <=>
    !A J D (N:num) P.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\ beal_wp_mux k A J D N P
        ==> beal_gauss_zoom_page ui k i S Q A J D N P`;;

(* The unfolding of beal_gauss_zoom_window_protocol: the page of a protocol *)
let BEAL_GAUSS_ZOOM_WINDOW_PROTOCOL_PAGE = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) A J D (N:num) P.
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\ beal_wp_mux k A J D N P
        ==> beal_gauss_zoom_page (:I) k i S Q A J D N P`,
  ASM_SMT_TAC[beal_gauss_zoom_window_protocol]);;

type_invention_error := false;;
