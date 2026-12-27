(* ========================================================================= *)
(* Low sensor expenses (general number field K). The accounts of             *)
(* RH/erh_activation_low_accounts.ml are applied through the grouped         *)
(* envelope bound (ERH_ACTIVATION_LOW_EXPENSE_GROUPED), with one group per   *)
(* low signal: the excess barred pressure after installing the sensors is    *)
(* at most the total charge plus n, and the archimedean estimate holds as a  *)
(* bound on the pressure drop when lowering intercepts, in the presence of   *)
(* arbitrary additional sensors.                                             *)
(*                                                                           *)
(* General version of RH/rh_activation_low_expense.ml (K = Q: integer        *)
(* sensors and low signals).                                                 *)
(*                                                                           *)
(*   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_COST      the installation cost   *)
(*   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_CHARGED   the archimedean         *)
(*                                                   expenses                *)
(*                                                                           *)
(* Encoding (RH/erh_activation_low_accounts.ml,                              *)
(* RH/erh_activation_low_reach.ml, RH/erh_activation_sensor_law.ml,          *)
(* RH/erh_comparison_low_signal.ml).                                         *)
(*  - The number field K is kh:N ring, O_K is ring_of_integers kh; a digit   *)
(*    prime is Q:(N)erh_digit_prime_data with erh_digit_prime kh Q.          *)
(*  - A resolution is eta_r with rh_activation_low_sensors_resolution        *)
(*    eta_r; that it is tuned is rh_activation_low_sensors_resolution_tuned  *)
(*    eta_r (log(&(erh_digit_prime_q Q))) B b; the sensors of the low        *)
(*    signals are erh_activation_low_sensors_resolution_sensors eta_r J      *)
(*    lows; the bounds on the low signals are erh_low_ok V n J lows M B and  *)
(*    their total charge is erh_charge Q J lows.                             *)
(*  - The low signals are indexed by a finite set J:idx->bool (FINITE J is   *)
(*    part of erh_low_ok) and are valid (erh_low kh Q (rh_view_carrier V)    *)
(*    (lows i) for i IN J); the labels are the finite nonempty carrier of    *)
(*    V; a pricing is pr with rh_pricing (ring_of_integers kh) a pr; the     *)
(*    central price of V is rh_price_center a (rh_pricing_price pr) V; the   *)
(*    barred pressure and the condition that sensors are charged are         *)
(*    rh_activation_sensors_bar (ring_of_integers kh) a and                  *)
(*    erh_activation_sensors_charged kh a.                                   *)
(*  - The sensor laws are no hypothesis: they are the theorem                *)
(*    ERH_ACTIVATION_SENSORS_LAW                                             *)
(*    (RH/erh_activation_sensor_product_formula.ml, which this file also     *)
(*    needs), and the proofs cite its first conjunct, at the coefficient     *)
(*    ring of the theorem that cites it.                                     *)
(* The lemmas ERH_ACTIVATION_LOW_EXPENSE_BAR_EMPTY, _SENSORS_FACTS,          *)
(* _PRICE_GROUPED, _GROUPED, _OVER_EMPTY and _READ_SUPPORT are               *)
(* internal; the lemmas that do not depend on K are those of                 *)
(* RH/rh_activation_low_expense.ml.                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_low_accounts.ml";;
needs "RH/erh_activation_low_reach.ml";;
needs "RH/erh_activation_sensor_law.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_pressure_mask_envelope.ml";;
needs "RH/rh_pressure_measure_radial.ml";;
needs "RH/rh_activation_sensor_read.ml";;
needs "RH/rh_activation_holds.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
needs "RH/rh_activation_low_expense.ml";;
needs "RH/erh_activation_sensor_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Installation cost of the low sensors.                                     *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_LOW_EXPENSE_BAR_EMPTY = prove
 (`!(r:R ring) (a:A ring) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A))).
        rh_pricing r a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> rh_activation_sensors_bar r a
              (rh_activation_sensors_empty:(idx,R)rh_activation_sensors) V pr =
            rh_price_center a (rh_pricing_price pr) V`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`rh_activation_bar_filter`;
    `rh_activation_sensors_price (r:R ring) (a:A ring)
       (rh_activation_sensors_empty:(idx,R)rh_activation_sensors) V
       (pr:(A->real)#(plane_price#(R->A)))`] REALLIM_UNIQUE) THEN
  REWRITE_TAC[RH_ACTIVATION_LOW_EXPENSE_BAR_NONTRIVIAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[tendsto_real_def] THEN
    MATCH_MP_TAC(CONJUNCT1 ERH_ACTIVATION_SENSORS_LAW) THEN
    ASM_REWRITE_TAC[rh_activation_sensors_over; RH_ACTIVATION_SENSORS_EMPTY;
      rh_activation_sensors_empty; rh_activation_sensors_i; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\t:real. rh_price_center (a:A ring) (rh_pricing_price
    (pr:(A->real)#(plane_price#(R->A)))) V` THEN
  ASM_SMT_TAC[REALLIM_CONST; RH_ACTIVATION_BAR_FILTER_POS; EVENTUALLY_MONO;
    rh_activation_sensors_price; rh_activation_sensors_empty; rh_activation_sensors_i;
    RH_PRICING_MASK_PRICE_EMPTY]);;

let ERH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS = prove
 (`!(S:(idx,R)rh_activation_sensors).
     rh_activation_sensors S
     ==> FINITE (rh_activation_sensors_i S) /\
         (!i. i IN rh_activation_sensors_i S
              ==> rh_mask_valid (rh_activation_sensors_masks S i)) /\
         (!i. i IN rh_activation_sensors_i S
              ==> rh_pl_fun (rh_mask_profile (rh_activation_sensors_masks S i))
                    (vec 0) < &0) /\
         (!i. i IN rh_activation_sensors_i S
              ==> rh_activation_tent (rh_activation_sensors_tent S i))`,
  ASM_SMT_TAC[rh_activation_sensors; rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_VALID;
    RH_ACTIVATION_SENSORS_NEG]);;

let ERH_ACTIVATION_LOW_EXPENSE_PRICE_GROUPED = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
    (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (t:real) (Gs:idx->bool) (x:idx->idx->R) (g:idx->real^2->real).
        rh_pricing r a pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T' /\
        FINITE Gs /\
        (!i l. i IN Gs /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        (!i P. i IN Gs ==> &0 <= g i P) /\
        (!i. i IN Gs ==> rh_radial_integrable (g i)) /\
        (!j. j IN rh_activation_sensors_i S
             ==> ?f. rh_bose_read r
                       (rh_activation_sensors_bose r T' V)
                       (rh_signal_c r (rh_view_carrier V)
                          (rh_activation_sensors_z S j)) f /\
                     ((!P. rh_activation_tent_w (rh_activation_sensors_tent S j)
                             (P$1) <= rh_pl_fun f P) \/
                      (?i. i IN Gs /\ rh_activation_sensors_z S j = x i /\
                           !P. rh_activation_tent_w
                                 (rh_activation_sensors_tent S j) (P$1)
                               <= rh_pl_fun f P + g i P)))
        ==> rh_activation_sensors_price r a S V pr t <=
            rh_activation_sensors_price r a T' V pr t +
            sum Gs (\i. rh_radial_integral (g i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_activation_sensors_over] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_activation_sensors_price (r:R ring) (a:A ring) T' V pr t + sum Gs (\i.
    rh_bose_integral t ((g:idx->real^2->real) i))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUM_LE; RH_BOSE_LE_RADIAL]] THEN
  MP_TAC(SPEC_ALL ERH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS) THEN
  MP_TAC(ISPEC `T':(idx,R)rh_activation_sensors`
    ERH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_activation_sensors_price] THEN
  ONCE_REWRITE_TAC[RH_BOSE_INSERTION_SC_REAL_LE_EREAL] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_API_ADD_COE; RH_PRICING_COE_MASK_PRICE] THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_BUDGET THEN
  EXISTS_TAC `\i. (rh_signal_c r (rh_view_carrier (V:(real^2)view))
                    ((x:idx->idx->R) i)):idx->(idx->num)->R` THEN
  MP_TAC(ISPECL [`r:R ring`; `V:(real^2)view`]
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_EMPTY; RING_1; RH_BOSE_SIGNAL_C_IN; RH_BOSE_LE_RADIAL; RH_SIGNAL_RENAME_C;
    GSYM rh_view_mask_bose; ETA_AX; GSYM rh_activation_sensors_bose] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME
    `j IN rh_activation_sensors_i (S:(idx,R)rh_activation_sensors)`) o
    SPEC `j:idx` o check (fun th -> is_forall (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "rh_bose_read")) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:pl` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  EXISTS_TAC `rh_pl_sup f rh_pl_zero` THEN ASM_SMT_TAC[RH_BOSE_READ_RULES; RH_PL_SUP_APPLY;
    RH_PL_ZERO_APPLY; rh_pl_le; RH_PAIR_PL_ZERO; RH_BOSE_TAPS_CENTER;
      RH_ACTIVATION_LOW_EXPENSE_SENSORS_BOSE_L; rh_activation_sensors_masks;
        RH_ACTIVATION_TENT_MASK_PROFILE]);;

let ERH_ACTIVATION_LOW_EXPENSE_GROUPED = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
    (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (Gs:idx->bool) (x:idx->idx->R) (g:idx->real^2->real).
        rh_pricing r a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T' /\
        FINITE Gs /\
        (!i l. i IN Gs /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        (!i P. i IN Gs ==> &0 <= g i P) /\
        (!i. i IN Gs ==> rh_radial_integrable (g i)) /\
        (!j. j IN rh_activation_sensors_i S
             ==> ?f. rh_bose_read r
                       (rh_activation_sensors_bose r T' V)
                       (rh_signal_c r (rh_view_carrier V)
                          (rh_activation_sensors_z S j)) f /\
                     ((!P. rh_activation_tent_w (rh_activation_sensors_tent S j)
                             (P$1) <= rh_pl_fun f P) \/
                      (?i. i IN Gs /\ rh_activation_sensors_z S j = x i /\
                           !P. rh_activation_tent_w
                                 (rh_activation_sensors_tent S j) (P$1)
                               <= rh_pl_fun f P + g i P)))
        ==> rh_activation_sensors_bar r a S V pr <=
            rh_activation_sensors_bar r a T' V pr +
            sum Gs (\i. rh_radial_integral (g i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `rh_activation_bar_filter` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_price (r:R ring) (a:A ring) S V pr`;
    `\t. rh_activation_sensors_price (r:R ring) (a:A ring) T' V pr t +
         sum Gs (\i. rh_radial_integral ((g:idx->real^2->real) i))`] THEN
  REWRITE_TAC[RH_ACTIVATION_LOW_EXPENSE_BAR_NONTRIVIAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tendsto_real_def; ERH_ACTIVATION_SENSORS_LAW];
    MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST; ETA_AX] THEN
    ASM_SMT_TAC[tendsto_real_def; ERH_ACTIVATION_SENSORS_LAW];
    MP_TAC RH_ACTIVATION_BAR_FILTER_POS THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_ACTIVATION_LOW_EXPENSE_PRICE_GROUPED THEN
    EXISTS_TAC `x:idx->idx->R` THEN ASM_REWRITE_TAC[]]);;

let ERH_ACTIVATION_LOW_EXPENSE_OVER_EMPTY = prove
 (`!(r:R ring) (Ls:idx->bool).
        rh_activation_sensors_over r Ls
          (rh_activation_sensors_empty:(idx,R)rh_activation_sensors)`,
  MATCH_ACCEPT_TAC RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_EMPTY_OVER);;

let ERH_ACTIVATION_LOW_EXPENSE_READ_SUPPORT = prove
 (`!(S':(idx,N)rh_activation_sensors) (V:(real^2)view) (kh:N ring)
    (Q:(N)erh_digit_prime_data) (a0:(N)erh_low).
        rh_activation_sensors_over (ring_of_integers kh) (rh_view_carrier V) S' /\
        FINITE (rh_view_carrier V) /\
        erh_low kh Q (rh_view_carrier V) a0 /\
        rh_view_holds_on (rh_view_center V) (erh_low_cell a0) (erh_low_x a0)
        ==> rh_bose_read (ring_of_integers kh)
              (rh_activation_sensors_bose (ring_of_integers kh) S' V)
              (rh_signal_c (ring_of_integers kh) (rh_view_carrier V)
                 (erh_low_x a0))
              (rh_cell_support (erh_low_cell a0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (kh:N ring)`; `V:(real^2)view`;
                 `rh_activation_sensors_i (S':(idx,N)rh_activation_sensors)`;
                 `rh_activation_sensors_masks (S':(idx,N)rh_activation_sensors)`;
                 `rh_activation_sensors_z (S':(idx,N)rh_activation_sensors)`]
    RH_ACTIVATION_LOW_EXPENSE_MASK_BOSE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_masks; rh_activation_sensors_over; rh_activation_sensors;
     RH_ACTIVATION_TENT_MASK_VALID];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_activation_sensors_bose; rh_cell_support; RH_BOSE_READ_SUP_PRIME;
    RH_CELL_FINITE_VERTICES; RH_CELL_VERTICES_NONEMPTY; RH_BOSE_READ_RULES; RH_BOSE_TAPS_HOLDS;
    rh_view_holds_on; RH_CELL_VERTICES_SUBSET; erh_low; erh_width_le]);;

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_COST = prove
 (`!(kh:N ring) (Q:(N)erh_digit_prime_data) (eta_r:real) (B:real) (b:real)
    (M:real) (n:num) (V:(real^2)view) (J:idx->bool) (lows:idx->(N)erh_low)
    (a:A ring)
    (pr:(A->real)#(plane_price#(N->A))).
        erh_digit_prime kh Q /\ rh_activation_low_sensors_resolution eta_r /\
        rh_activation_low_sensors_resolution_tuned eta_r
          (log(&(erh_digit_prime_q Q))) B b /\
        erh_low_ok V n J lows M B /\
        (!i. i IN J ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_pricing (ring_of_integers kh) a pr
        ==> rh_activation_sensors_bar (ring_of_integers kh) a
              (erh_activation_low_sensors_resolution_sensors eta_r J lows) V pr <=
            rh_price_center a (rh_pricing_price pr) V + erh_charge Q J lows +
            &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_low_ok]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  SUBGOAL_THEN
   `rh_activation_sensors_over (ring_of_integers (kh:N ring))
      (rh_view_carrier (V:(real^2)view))
      (erh_activation_low_sensors_resolution_sensors eta_r J (lows:idx->(N)erh_low))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i l. i IN J /\ l IN rh_view_carrier (V:(real^2)view)
          ==> erh_low_x ((lows:idx->(N)erh_low) i) l IN
              ring_carrier (ring_of_integers (kh:N ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_low; erh_width_le];
    ALL_TAC] THEN
  MP_TAC(GEN `i:idx` (DISCH `(i:idx) IN J` (ISPECL
   [`kh:N ring`; `Q:(N)erh_digit_prime_data`; `rh_view_carrier (V:(real^2)view)`;
    `eta_r:real`; `(lows:idx->(N)erh_low) i`; `B:real`; `b:real`]
   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_INSTALL))) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:idx->real^2->real`) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (kh:N ring)`; `a:A ring`;
    `erh_activation_low_sensors_resolution_sensors eta_r J (lows:idx->(N)erh_low)`;
    `rh_activation_sensors_empty:(idx,N)rh_activation_sensors`;
    `V:(real^2)view`; `pr:(A->real)#(plane_price#(N->A))`;
    `J:idx->bool`; `\i. erh_low_x ((lows:idx->(N)erh_low) i)`;
    `g:idx->real^2->real`] ERH_ACTIVATION_LOW_EXPENSE_GROUPED) THEN
  ASM_SIMP_TAC[ERH_ACTIVATION_LOW_EXPENSE_BAR_EMPTY;
               ERH_ACTIVATION_LOW_EXPENSE_OVER_EMPTY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY;
      RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[ERH_ACTIVATION_LOW_EXPENSE_READ_SUPPORT; ERH_ACTIVATION_LOW_EXPENSE_OVER_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `s <= c + n ==> x <= e + s ==> x <= e + c + n`) THEN
  REWRITE_TAC[erh_charge] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum J (\i. erh_low_charge (Q:(N)erh_digit_prime_data) ((lows:idx->(N)erh_low) i) + &1 / B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[SUM_ADD; REAL_LE_LADD; RH_ACTIVATION_LOW_EXPENSE_ERROR]]);;

(* ------------------------------------------------------------------------- *)
(* Archimedean expenses: the low sensors are charged.                        *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_CHARGED = prove
 (`!(kh:N ring) (Q:(N)erh_digit_prime_data) (eta_r:real) (B:real) (b:real)
    (M:real) (n:num) (V:(real^2)view) (J:idx->bool) (lows:idx->(N)erh_low)
    (a:A ring)
    (pr:(A->real)#(plane_price#(N->A)))
    (U:real).
        erh_digit_prime kh Q /\ rh_activation_low_sensors_resolution eta_r /\
        rh_activation_low_sensors_resolution_tuned eta_r
          (log(&(erh_digit_prime_q Q))) B b /\
        erh_low_ok V n J lows M B /\
        (!i. i IN J ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_pricing (ring_of_integers kh) a pr /\
        b pow 2 * (&n * M) + &n <= U
        ==> erh_activation_sensors_charged kh a
              (erh_activation_low_sensors_resolution_sensors eta_r J lows) V pr U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_low_ok]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  SUBGOAL_THEN
   `rh_activation_sensors_over (ring_of_integers (kh:N ring))
      (rh_view_carrier (V:(real^2)view))
      (erh_activation_low_sensors_resolution_sensors eta_r J (lows:idx->(N)erh_low))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i l. i IN J /\ l IN rh_view_carrier (V:(real^2)view)
          ==> erh_low_x ((lows:idx->(N)erh_low) i) l IN
              ring_carrier (ring_of_integers (kh:N ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_low; erh_width_le];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV) [erh_low]) THEN
  REWRITE_TAC[erh_activation_sensors_charged] THEN
  MAP_EVERY EXISTS_TAC
   [`\j. erh_low_h ((lows:idx->(N)erh_low) (ixfst j))`; `\j:idx. &3 * b`;
    `\j. erh_low_s ((lows:idx->(N)erh_low) (ixfst j)) / &2`] THEN
  REWRITE_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR];
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[TR_BASIC_IN_IXSIGMA; TR_BASIC_IXPAIR];
    REWRITE_TAC[RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOW_VALID_CUT];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(GEN `i:idx` (DISCH `(i:idx) IN J` (ISPECL
   [`kh:N ring`; `Q:(N)erh_digit_prime_data`; `rh_view_carrier (V:(real^2)view)`;
    `eta_r:real`; `(lows:idx->(N)erh_low) i`; `B:real`; `b:real`; `u:real`]
   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOWER))) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:idx->real^2->real`) THEN
  MATCH_MP_TAC(REAL_ARITH `!s. x <= y + s /\ s <= w ==> x - y <= w`) THEN
  EXISTS_TAC `sum J (\i. rh_radial_integral ((g:idx->real^2->real) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ERH_ACTIVATION_LOW_EXPENSE_GROUPED THEN
    EXISTS_TAC `\i. erh_low_x ((lows:idx->(N)erh_low) i)` THEN
    ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND;
      RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER; RH_ACTIVATION_LOW_EXPENSE_APPEND_APPLY;
      RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSUM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY;
        RH_ACTIVATION_LOW_EXPENSE_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR] THEN
      MAP_EVERY X_GEN_TAC [`i:idx`; `k:idx`] THEN STRIP_TAC THEN
      EXISTS_TAC
       `rh_pl_sup (rh_cell_support (erh_low_cell ((lows:idx->(N)erh_low) i)))
          (rh_mask_profile (rh_activation_tent_mask
             (rh_activation_tent_lower
                (rh_activation_low_sensors_resolution_tent eta_r (erh_low_v (lows i)) k)
                (u * (erh_low_h (lows i) + &3 * b)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(el 2 (CONJUNCTS (SPEC_ALL RH_BOSE_READ_RULES))) THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[ERH_ACTIVATION_LOW_EXPENSE_READ_SUPPORT;
            RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER];
          MATCH_MP_TAC RH_ACTIVATION_SENSORS_HAS_READ THEN
          ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND;
                       RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER] THEN
          MATCH_MP_TAC RH_ACTIVATION_SENSORS_HAS_INL THEN
          MP_TAC(ISPECL
           [`rh_activation_sensors_lower
               (erh_activation_low_sensors_resolution_sensors eta_r J (lows:idx->(N)erh_low))
               (\j. u * (erh_low_h (lows (ixfst j)) + &3 * b))`; `ixpair i k`]
           RH_ACTIVATION_SENSORS_HAS) THEN
          ASM_SMT_TAC[RH_ACTIVATION_LOW_EXPENSE_LOWER_APPLY;
            ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY; TR_BASIC_IXPAIR;
            TR_BASIC_IXPAIR_IN_IXSIGMA]];
        ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_ACTIVATION_TENT_MASK_PROFILE; RH_ACTIVATION_TENT_LOWER;
          RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT]];
      X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      EXISTS_TAC `rh_mask_profile (rh_activation_tent_mask
                    (rh_activation_sensors_tent (T':(idx,N)rh_activation_sensors) j))` THEN
      ASM_SMT_TAC[RH_ACTIVATION_SENSORS_HAS_READ; RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND;
        RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER; RH_ACTIVATION_SENSORS_HAS_INR;
        RH_ACTIVATION_SENSORS_HAS; RH_ACTIVATION_TENT_MASK_PROFILE;
        rh_activation_sensors_over; rh_activation_sensors]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum J (\i. u * b pow 2 * erh_low_budget ((lows:idx->(N)erh_low) i))` THEN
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
  MATCH_MP_TAC ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_ENTROPY THEN
  MAP_EVERY EXISTS_TAC [`kh:N ring`; `Q:(N)erh_digit_prime_data`; `rh_view_carrier (V:(real^2)view)`] THEN
  ASM_SIMP_TAC[]);;
