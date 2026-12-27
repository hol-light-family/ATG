(* ========================================================================= *)
(* Low sensor expenses. The accounts of RH/rh_activation_low_accounts.ml     *)
(* are applied through the grouped envelope bound                            *)
(* (RH_ACTIVATION_LOW_EXPENSE_GROUPED), with one group per low signal: the   *)
(* excess barred pressure after installing the sensors is at most the total  *)
(* charge plus n, and the archimedean estimate holds as a bound on the       *)
(* pressure drop when lowering intercepts, in the presence of arbitrary      *)
(* additional sensors.                                                       *)
(*                                                                           *)
(*   RH_ACTIVATION_LOW_SENSORS_RESOLUTION_COST      the installation cost    *)
(*   RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CHARGED   the archimedean          *)
(*                                                  expenses                 *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_low_accounts.ml,                        *)
(* RH/rh_activation_low_reach.ml, RH/rh_comparison_low_signal.ml).           *)
(*  - A resolution is eta_r with rh_activation_low_sensors_resolution        *)
(*    eta_r; that it is tuned is rh_activation_low_sensors_resolution_tuned  *)
(*    eta_r (log(&q)) B b; the sensors of the low signals are                *)
(*    rh_activation_low_sensors_resolution_sensors eta_r J lows; the bounds  *)
(*    on the low signals are rh_low_ok V n J lows M B and their total charge *)
(*    is rh_charge q J lows. A digit prime is q with rh_digit_prime q.       *)
(*  - The low signals are indexed by a finite set J:idx->bool (FINITE J is   *)
(*    part of rh_low_ok) and are valid (rh_low q (rh_view_carrier V)         *)
(*    (lows i) for i IN J); the labels are the finite nonempty carrier of    *)
(*    V; a pricing is pr with rh_pricing integer_ring a pr; the central      *)
(*    price of V is rh_price_center a (rh_pricing_price pr) V; the barred    *)
(*    pressure and the condition that sensors are charged are                *)
(*    rh_activation_sensors_bar integer_ring a and                           *)
(*    rh_activation_sensors_charged.                                         *)
(*  - The sensor laws are no hypothesis: they are the theorem                *)
(*    RH_ACTIVATION_SENSORS_LAW                                              *)
(*    (RH/rh_activation_sensor_product_formula.ml, which this file also      *)
(*    needs), and the proofs cite its first conjunct, at the integers        *)
(*    (:int).                                                                *)
(* The lemmas RH_ACTIVATION_LOW_EXPENSE_BAR_EMPTY,                           *)
(* _READ_SUPPORT, _PRICE_GROUPED and _GROUPED are internal; the typing facts *)
(* of a sensor family, RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS, stand in     *)
(* RH/rh_activation_sensor_defs.ml and the Bose system of a family of        *)
(* masks, RH_ACTIVATION_LOW_EXPENSE_MASK_BOSE, in                            *)
(* RH/rh_activation_mask_price_defs.ml.                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_accounts.ml";;
needs "RH/rh_activation_low_reach.ml";;
needs "RH/rh_activation_sensor_law.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_pressure_mask_envelope.ml";;
needs "RH/rh_pressure_measure_radial.ml";;
needs "RH/rh_activation_sensor_read.ml";;
needs "RH/rh_activation_holds.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: RH_ACTIVATION_LOW_EXPENSE_BAR_EMPTY, _GROUPED,          *)
(* _READ_SUPPORT and _ERROR, with small helpers.                             *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_EXPENSE_BAR_NONTRIVIAL = prove
 (`~trivial_limit rh_activation_bar_filter`,
  MATCH_ACCEPT_TAC RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_NONTRIVIAL);;

let RH_ACTIVATION_LOW_EXPENSE_BAR_EMPTY = prove
 (`!(a:A ring) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(int->A))).
        rh_pricing integer_ring a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> rh_activation_sensors_bar integer_ring a
              (rh_activation_sensors_empty:rh_int_sensors) V pr =
            rh_price_center a (rh_pricing_price pr) V`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`rh_activation_bar_filter`;
    `rh_activation_sensors_price integer_ring (a:A ring)
       (rh_activation_sensors_empty:rh_int_sensors) V
       (pr:(A->real)#(plane_price#(int->A)))`] REALLIM_UNIQUE) THEN
  REWRITE_TAC[RH_ACTIVATION_LOW_EXPENSE_BAR_NONTRIVIAL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tendsto_real_def; RH_ACTIVATION_SENSORS_LAW; rh_activation_sensors_over;
     RH_ACTIVATION_SENSORS_EMPTY; rh_activation_sensors_empty; rh_activation_sensors_i];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  ASM_SMT_TAC[REALLIM_CONST; RH_ACTIVATION_BAR_FILTER_POS; EVENTUALLY_MONO;
    rh_activation_sensors_price; rh_activation_sensors_empty; rh_activation_sensors_i;
    RH_PRICING_MASK_PRICE_EMPTY]);;

let RH_ACTIVATION_LOW_EXPENSE_READ_SUPPORT = prove
 (`!(S':rh_int_sensors) (V:(real^2)view) (q:num)
    (Es:idx->bool) (a0:rh_low).
        rh_activation_sensors S' /\ FINITE (rh_view_carrier V) /\
        rh_low q Es a0 /\
        rh_view_holds_on (rh_view_center V) (rh_low_cell a0) (rh_low_x a0)
        ==> rh_bose_read integer_ring
              (rh_activation_sensors_bose integer_ring S' V)
              (rh_signal_c integer_ring (rh_view_carrier V) (rh_low_x a0))
              (rh_cell_support (rh_low_cell a0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `V:(real^2)view`;
                 `rh_activation_sensors_i (S':rh_int_sensors)`;
                 `rh_activation_sensors_masks (S':rh_int_sensors)`;
                 `rh_activation_sensors_z (S':rh_int_sensors)`]
    RH_ACTIVATION_LOW_EXPENSE_MASK_BOSE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INTEGER_RING; rh_activation_sensors_masks; rh_activation_sensors;
     RH_ACTIVATION_TENT_MASK_VALID];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_activation_sensors_bose; rh_cell_support; RH_BOSE_READ_SUP_PRIME;
    RH_CELL_FINITE_VERTICES; RH_CELL_VERTICES_NONEMPTY; RH_BOSE_READ_RULES;
    RH_BOSE_TAPS_HOLDS; INTEGER_RING; rh_view_holds_on; RH_CELL_VERTICES_SUBSET; rh_low]);;

let RH_ACTIVATION_LOW_EXPENSE_SENSORS_BOSE_L = prove
 (`!(r:A ring) (S:(idx,A)rh_activation_sensors) (V:(real^2)view).
     rh_bose_l (rh_activation_sensors_bose r S V) = rh_view_carrier V`,
  REWRITE_TAC[rh_activation_sensors_bose; rh_view_mask_bose; rh_bose_masks;
              rh_bose_add_taps; rh_bose_add_rows; rh_bose_l; rh_bose_empty;
              rh_bose_label]);;

let RH_ACTIVATION_LOW_EXPENSE_PRICE_GROUPED = prove
 (`!(a:A ring) (S:rh_int_sensors)
    (T':rh_int_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(int->A)))
    (t:real) (Gs:idx->bool) (x:idx->idx->int) (g:idx->real^2->real).
        rh_pricing integer_ring a pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S /\ rh_activation_sensors T' /\
        FINITE Gs /\ (!i P. i IN Gs ==> &0 <= g i P) /\
        (!i. i IN Gs ==> rh_radial_integrable (g i)) /\
        (!j. j IN rh_activation_sensors_i S
             ==> ?f. rh_bose_read integer_ring
                       (rh_activation_sensors_bose integer_ring T' V)
                       (rh_signal_c integer_ring (rh_view_carrier V)
                          (rh_activation_sensors_z S j)) f /\
                     ((!P. rh_activation_tent_w (rh_activation_sensors_tent S j)
                             (P$1) <= rh_pl_fun f P) \/
                      (?i. i IN Gs /\ rh_activation_sensors_z S j = x i /\
                           !P. rh_activation_tent_w
                                 (rh_activation_sensors_tent S j) (P$1)
                               <= rh_pl_fun f P + g i P)))
        ==> rh_activation_sensors_price integer_ring a S V pr t <=
            rh_activation_sensors_price integer_ring a T' V pr t +
            sum Gs (\i. rh_radial_integral (g i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_activation_sensors_price integer_ring (a:A ring) T' V pr t +
    sum Gs (\i. rh_bose_integral t ((g:idx->real^2->real) i))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUM_LE; RH_BOSE_LE_RADIAL]] THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS th) with Failure _ -> ALL_TAC) THEN
  REWRITE_TAC[rh_activation_sensors_price] THEN
  ONCE_REWRITE_TAC[RH_BOSE_INSERTION_SC_REAL_LE_EREAL] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_API_ADD_COE; RH_PRICING_COE_MASK_PRICE; INTEGER_RING;
    IN_UNIV] THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_BUDGET THEN
  EXISTS_TAC `\i. (rh_signal_c integer_ring (rh_view_carrier (V:(real^2)view))
                    ((x:idx->idx->int) i)):idx->(idx->num)->int` THEN
  MP_TAC(ISPECL [`integer_ring`; `V:(real^2)view`]
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_EMPTY; RING_1; RH_BOSE_SIGNAL_C_IN; INTEGER_RING; IN_UNIV;
    RH_BOSE_LE_RADIAL; RH_SIGNAL_RENAME_C; GSYM rh_view_mask_bose; ETA_AX;
    GSYM rh_activation_sensors_bose] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME
    `j IN rh_activation_sensors_i (S:rh_int_sensors)`) o
    SPEC `j:idx` o check (fun th -> is_forall (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "rh_bose_read")) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:pl` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  EXISTS_TAC `rh_pl_sup f rh_pl_zero` THEN ASM_SMT_TAC[RH_BOSE_READ_RULES; RH_PL_SUP_APPLY;
    RH_PL_ZERO_APPLY; rh_pl_le; RH_PAIR_PL_ZERO; RH_BOSE_TAPS_CENTER;
      RH_ACTIVATION_LOW_EXPENSE_SENSORS_BOSE_L; INTEGER_RING; rh_activation_sensors_masks;
        RH_ACTIVATION_TENT_MASK_PROFILE]);;

let RH_ACTIVATION_LOW_EXPENSE_GROUPED = prove
 (`!(a:A ring) (S:rh_int_sensors)
    (T':rh_int_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(int->A)))
    (Gs:idx->bool) (x:idx->idx->int) (g:idx->real^2->real).
        rh_pricing integer_ring a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S /\ rh_activation_sensors T' /\
        FINITE Gs /\ (!i P. i IN Gs ==> &0 <= g i P) /\
        (!i. i IN Gs ==> rh_radial_integrable (g i)) /\
        (!j. j IN rh_activation_sensors_i S
             ==> ?f. rh_bose_read integer_ring
                       (rh_activation_sensors_bose integer_ring T' V)
                       (rh_signal_c integer_ring (rh_view_carrier V)
                          (rh_activation_sensors_z S j)) f /\
                     ((!P. rh_activation_tent_w (rh_activation_sensors_tent S j)
                             (P$1) <= rh_pl_fun f P) \/
                      (?i. i IN Gs /\ rh_activation_sensors_z S j = x i /\
                           !P. rh_activation_tent_w
                                 (rh_activation_sensors_tent S j) (P$1)
                               <= rh_pl_fun f P + g i P)))
        ==> rh_activation_sensors_bar integer_ring a S V pr <=
            rh_activation_sensors_bar integer_ring a T' V pr +
            sum Gs (\i. rh_radial_integral (g i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `rh_activation_bar_filter` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_price integer_ring (a:A ring) S V pr`;
    `\t. rh_activation_sensors_price integer_ring (a:A ring) T' V pr t +
         sum Gs (\i. rh_radial_integral ((g:idx->real^2->real) i))`] THEN
  REWRITE_TAC[RH_ACTIVATION_LOW_EXPENSE_BAR_NONTRIVIAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tendsto_real_def; RH_ACTIVATION_SENSORS_LAW;
     RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS];
    MATCH_MP_TAC REALLIM_ADD THEN ASM_SMT_TAC[REALLIM_CONST; ETA_AX; tendsto_real_def;
      RH_ACTIVATION_SENSORS_LAW; RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS];
    ASM_SMT_TAC[RH_ACTIVATION_BAR_FILTER_POS; EVENTUALLY_MONO;
      RH_ACTIVATION_LOW_EXPENSE_PRICE_GROUPED]]);;

let RH_ACTIVATION_LOW_EXPENSE_ERROR = prove
 (`!(J:idx->bool) B n.
        FINITE J /\ &0 < B /\ &(CARD J) <= &n * B
        ==> sum J (\i. &1 / B) <= &n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_CONST; real_div; REAL_MUL_LID] THEN
  TRANS_TAC REAL_LE_TRANS `(&n * B) * inv B` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_MUL_ASSOC; REAL_MUL_RINV;
    REAL_MUL_RID]);;

let RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA = prove
 (`!J B P. (!p. p IN ixsigma J B ==> P p) <=>
           (!a b. a IN J /\ b IN B a ==> P (ixpair a b))`,
  MATCH_ACCEPT_TAC TR_BASIC_FORALL_IN_IXSIGMA);;

let RH_ACTIVATION_LOW_EXPENSE_SUM_IXSIGMA = prove
 (`!J B (f:idx->real).
        FINITE J /\ (!a. a IN J ==> FINITE (B a))
        ==> sum (ixsigma J B) f = sum J (\a. sum (B a) (\b. f (ixpair a b)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ixsigma J B = IMAGE (\(a,b). ixpair a b) {a,b | a IN J /\ b IN B a}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ixsigma; EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_THM;
                PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_IMAGE; FORALL_PAIR_THM; TR_BASIC_IXPAIR] THEN
  MP_TAC(ISPECL [`J:idx->bool`; `B:idx->idx->bool`;
                 `\(i:idx) (j:idx). (f:idx->real) (ixpair i j)`]
    SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM]);;

let RH_ACTIVATION_LOW_EXPENSE_APPEND_APPLY = prove
 (`!(S:(L,R)rh_activation_sensors) S' a b.
        rh_activation_sensors_i (rh_activation_sensors_append S S') =
        ixsum (rh_activation_sensors_i S) (rh_activation_sensors_i S') /\
        rh_activation_sensors_tent (rh_activation_sensors_append S S') (ixinl a) =
        rh_activation_sensors_tent S a /\
        rh_activation_sensors_tent (rh_activation_sensors_append S S') (ixinr b) =
        rh_activation_sensors_tent S' b /\
        rh_activation_sensors_z (rh_activation_sensors_append S S') (ixinl a) =
        rh_activation_sensors_z S a /\
        rh_activation_sensors_z (rh_activation_sensors_append S S') (ixinr b) =
        rh_activation_sensors_z S' b`,
  REWRITE_TAC[rh_activation_sensors_append; rh_activation_sensors_i;
              rh_activation_sensors_tent; rh_activation_sensors_z;
              RH_ACTIVATION_SENSORS_ELIM]);;

let RH_ACTIVATION_LOW_EXPENSE_LOWER_APPLY = prove
 (`!(S:(L,R)rh_activation_sensors) r j.
        rh_activation_sensors_i (rh_activation_sensors_lower S r) =
        rh_activation_sensors_i S /\
        rh_activation_sensors_tent (rh_activation_sensors_lower S r) j =
        rh_activation_tent_lower (rh_activation_sensors_tent S j) (r j) /\
        rh_activation_sensors_z (rh_activation_sensors_lower S r) =
        rh_activation_sensors_z S`,
  REWRITE_TAC[rh_activation_sensors_lower; rh_activation_sensors_i;
              rh_activation_sensors_tent; rh_activation_sensors_z]);;

let RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSUM = prove
 (`!X Y P. (!p. p IN ixsum X Y ==> P p) <=>
           (!a. a IN X ==> P (ixinl a)) /\ (!b. b IN Y ==> P (ixinr b))`,
  MATCH_ACCEPT_TAC TR_BASIC_FORALL_IN_IXSUM);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_COST = prove
 (`!(q:num) (eta_r:real) (B:real) (b:real) (M:real) (n:num) (V:(real^2)view)
    (J:idx->bool) (lows:idx->rh_low) (a:A ring)
    (pr:(A->real)#(plane_price#(int->A))).
        rh_digit_prime q /\ rh_activation_low_sensors_resolution eta_r /\
        rh_activation_low_sensors_resolution_tuned eta_r (log(&q)) B b /\
        rh_low_ok V n J lows M B /\
        (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_pricing integer_ring a pr
        ==> rh_activation_sensors_bar integer_ring a
              (rh_activation_low_sensors_resolution_sensors eta_r J lows) V pr <=
            rh_price_center a (rh_pricing_price pr) V + rh_charge q J lows + &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_low_ok]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  SUBGOAL_THEN
   `rh_activation_sensors
      (rh_activation_low_sensors_resolution_sensors eta_r J lows)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS];
    ALL_TAC] THEN
  MP_TAC(GEN `i:idx` (DISCH `(i:idx) IN J` (SPECL
   [`q:num`; `rh_view_carrier (V:(real^2)view)`; `eta_r:real`; `(lows:idx->rh_low) i`;
    `B:real`; `b:real`] RH_ACTIVATION_LOW_SENSORS_RESOLUTION_INSTALL))) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:idx->real^2->real`) THEN
  MP_TAC(ISPECL
   [`a:A ring`;
    `rh_activation_low_sensors_resolution_sensors eta_r J lows`;
    `rh_activation_sensors_empty:rh_int_sensors`; `V:(real^2)view`;
    `pr:(A->real)#(plane_price#(int->A))`;
    `J:idx->bool`; `\i. rh_low_x ((lows:idx->rh_low) i)`;
    `g:idx->real^2->real`] RH_ACTIVATION_LOW_EXPENSE_GROUPED) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_LOW_EXPENSE_BAR_EMPTY; RH_ACTIVATION_SENSORS_EMPTY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY;
      RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[RH_ACTIVATION_LOW_EXPENSE_READ_SUPPORT; RH_ACTIVATION_SENSORS_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `s <= c + n ==> x <= e + s ==> x <= e + c + n`) THEN
  REWRITE_TAC[rh_charge] THEN
  TRANS_TAC REAL_LE_TRANS `sum J (\i. rh_low_charge q ((lows:idx->rh_low) i) + &1 / B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[SUM_ADD; REAL_LE_LADD; RH_ACTIVATION_LOW_EXPENSE_ERROR]]);;


let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CHARGED = prove
 (`!(q:num) (eta_r:real) (B:real) (b:real) (M:real) (n:num) (V:(real^2)view)
    (J:idx->bool) (lows:idx->rh_low) (a:A ring)
    (pr:(A->real)#(plane_price#(int->A)))
    (U:real).
        rh_digit_prime q /\ rh_activation_low_sensors_resolution eta_r /\
        rh_activation_low_sensors_resolution_tuned eta_r (log(&q)) B b /\
        rh_low_ok V n J lows M B /\
        (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_pricing integer_ring a pr /\
        b pow 2 * (&n * M) + &n <= U
        ==> rh_activation_sensors_charged a
              (rh_activation_low_sensors_resolution_sensors eta_r J lows) V pr U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_low_ok]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  SUBGOAL_THEN
   `rh_activation_sensors
      (rh_activation_low_sensors_resolution_sensors eta_r J lows)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN J
        ==> rh_primes_band (rh_low_big_s ((lows:idx->rh_low) i)) /\
            &0 <= rh_low_h (lows i) /\
            (!e. e IN rh_view_carrier (V:(real^2)view)
                 ==> rh_width_le (rh_low_x (lows i) e) (rh_low_h (lows i))) /\
            &0 < rh_low_s (lows i) /\ &0 < rh_low_v (lows i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_low];
    ALL_TAC] THEN
  REWRITE_TAC[rh_activation_sensors_charged] THEN
  MAP_EVERY EXISTS_TAC
   [`\j. rh_low_h (lows (ixfst j))`; `\j:idx. &3 * b`;
    `\j. rh_low_s (lows (ixfst j)) / &2`] THEN
  REWRITE_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR];
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[TR_BASIC_IN_IXSIGMA; TR_BASIC_IXPAIR];
    REWRITE_TAC[RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOW_VALID_CUT];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(GEN `i:idx` (DISCH `(i:idx) IN J` (SPECL
   [`q:num`; `rh_view_carrier (V:(real^2)view)`; `eta_r:real`; `(lows:idx->rh_low) i`;
    `B:real`; `b:real`; `u:real`] RH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOWER))) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:idx->real^2->real`) THEN
  MATCH_MP_TAC(REAL_ARITH `!s. x <= y + s /\ s <= w ==> x - y <= w`) THEN
  EXISTS_TAC `sum J (\i. rh_radial_integral ((g:idx->real^2->real) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_LOW_EXPENSE_GROUPED THEN
    EXISTS_TAC `\i. rh_low_x ((lows:idx->rh_low) i)` THEN
    ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_APPEND; RH_ACTIVATION_SENSORS_LOWER;
      RH_ACTIVATION_LOW_EXPENSE_APPEND_APPLY; RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSUM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY;
        RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR] THEN
      MAP_EVERY X_GEN_TAC [`i:idx`; `k:idx`] THEN STRIP_TAC THEN
      EXISTS_TAC
       `rh_pl_sup (rh_cell_support (rh_low_cell ((lows:idx->rh_low) i)))
          (rh_mask_profile (rh_activation_tent_mask
             (rh_activation_tent_lower
                (rh_activation_low_sensors_resolution_tent eta_r (rh_low_v (lows i)) k)
                (u * (rh_low_h (lows i) + &3 * b)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(el 2 (CONJUNCTS (SPEC_ALL RH_BOSE_READ_RULES))) THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[RH_ACTIVATION_LOW_EXPENSE_READ_SUPPORT; RH_ACTIVATION_SENSORS_APPEND;
            RH_ACTIVATION_SENSORS_LOWER];
          MATCH_MP_TAC RH_ACTIVATION_SENSORS_HAS_READ THEN
          ASM_SIMP_TAC[RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS;
                       RH_ACTIVATION_SENSORS_APPEND; RH_ACTIVATION_SENSORS_LOWER] THEN
          MATCH_MP_TAC RH_ACTIVATION_SENSORS_HAS_INL THEN
          MP_TAC(ISPECL
           [`rh_activation_sensors_lower
               (rh_activation_low_sensors_resolution_sensors eta_r J lows)
               (\j. u * (rh_low_h (lows (ixfst j)) + &3 * b))`; `ixpair i k`]
           RH_ACTIVATION_SENSORS_HAS) THEN
          ASM_SMT_TAC[RH_ACTIVATION_LOW_EXPENSE_LOWER_APPLY;
            RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY; TR_BASIC_IXPAIR;
            TR_BASIC_IXPAIR_IN_IXSIGMA]];
        ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_ACTIVATION_TENT_MASK_PROFILE;
          RH_ACTIVATION_TENT_LOWER; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT]];
      ASM_SMT_TAC[RH_ACTIVATION_SENSORS_HAS_READ; RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS;
        RH_ACTIVATION_SENSORS_APPEND; RH_ACTIVATION_SENSORS_LOWER;
        RH_ACTIVATION_SENSORS_HAS_INR; RH_ACTIVATION_SENSORS_HAS;
        RH_ACTIVATION_TENT_MASK_PROFILE]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum J (\i. u * b pow 2 * rh_low_budget ((lows:idx->rh_low) i))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= b pow 2 * (&n * M) /\ e <= &n /\ b pow 2 * (&n * M) + &n <= U
    ==> x <= U - e`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_LOW_EXPENSE_SUM_IXSIGMA;
               RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FINITE_INDEX; TR_BASIC_IXPAIR] THEN
  TRANS_TAC REAL_LE_TRANS `sum J (\i:idx. &1 / B)` THEN
  ASM_SIMP_TAC[RH_ACTIVATION_LOW_EXPENSE_ERROR] THEN
  ONCE_REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_LOW_SENSORS_RESOLUTION_ENTROPY THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `rh_view_carrier (V:(real^2)view)`] THEN
  ASM_SIMP_TAC[]);;

