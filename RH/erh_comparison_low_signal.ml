(* ========================================================================= *)
(* Low signals of the finite comparison, for a general number field K (a     *)
(* signal of integers of K with a log width bound, a holding cell, a         *)
(* frequency band with a lower bound, and a destination depth), the residue  *)
(* copies they add to a view (erh_view_with_lows), their nominal charge and  *)
(* weighted angular budget, and the bounds erh_low_ok on the low signals of  *)
(* an n-lane configuration. General version of                               *)
(* RH/rh_comparison_low_signal.ml.                                           *)
(*                                                                           *)
(*   erh_low kh Q Es a          a is a valid low signal on the labels Es     *)
(*   erh_low_x a, erh_low_h a, erh_low_cell a, erh_low_big_s a, erh_low_s a, *)
(*   erh_low_v a                the signal, the width bound, the cell, the   *)
(*                              band, its lower bound, the depth             *)
(*   erh_low_dest a, erh_low_res Q a, erh_low_charge Q a, erh_low_budget a,  *)
(*   erh_low_comap a f          the destination, the residues, the nominal   *)
(*                              charge, the weighted angular budget, the     *)
(*                              low signal with its signal composed with f   *)
(*   erh_view_with_lows Q V J lows  V with the residue copies of the lows    *)
(*   erh_charge Q J lows            the total charge of the lows             *)
(*   erh_low_ok V n J lows M B      the bounds on the lows                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The number field K is kh:A ring (as in                                  *)
(*   RH/erh_comparison_core_test.ml); its integers are the carrier of        *)
(*   ring_of_integers kh. A digit prime is Q:(A)erh_digit_prime_data with    *)
(*   erh_digit_prime kh Q (RH/erh_primes_digit_defs.ml); its rational prime  *)
(*   is erh_digit_prime_q Q, its residue map erh_digit_prime_res Q (values   *)
(*   the integers 0 .. q - 1), and the width bound is                        *)
(*   erh_width_le (ring_of_integers kh), which includes that the element is  *)
(*   an integer of K.                                                        *)
(* - Views, cells, bands, the angular integral, the axis: as for K = Q       *)
(*   (Tensor/rh_price_view_defs.ml, RH/rh_label_holds.ml,                    *)
(*   RH/rh_price_geometry_cell.ml, RH/rh_primes_band.ml); the labels are     *)
(*   the carrier Es of the views, signals are functions idx->A used on Es    *)
(*   with values in the integers of K (part of the width condition of        *)
(*   erh_low).                                                               *)
(* - The data of a low signal form the polymorphic record type (A)erh_low    *)
(*   (constructor erh_low_mk x h cell S s v, with x:idx->A); the component S *)
(*   is erh_low_big_s, s is erh_low_s. The conditions are the predicate      *)
(*   erh_low kh Q Es a: rh_cell, rh_primes_band, then &0 <= h, the width     *)
(*   bound on Es (with the integrality of x), rh_primes_band_fundamental for *)
(*   the prime of Q, &0 < s, s <= every frequency of the band, &0 < v.       *)
(*   erh_low_comap a f composes the signal with f:idx->idx; its validity is  *)
(*   ERH_LOW_COMAP.                                                          *)
(* - Index sets are finite sets J:I->bool of any type; erh_view_with_lows,   *)
(*   erh_charge and erh_low_ok take J. FINITE J is the first conjunct of     *)
(*   erh_low_ok and a hypothesis of the theorems on erh_view_with_lows       *)
(*   (except ERH_VIEW_LE_WITH_LOWS). The size of a band is the num           *)
(*   rh_primes_band_card.                                                    *)
(* - ERH_VIEW_REL_WITH_LOWS also gives the carrier (that of V).              *)
(* - The lemma RH_COMPARISON_LOW_SIGNAL_ANGULAR_NONNEG of                    *)
(*   RH/rh_comparison_low_signal.ml does not depend on K and is used here.   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 42 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/rh_primes_band.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_comparison_low_signal.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Low signals.                                                              *)
(* ------------------------------------------------------------------------- *)

let erh_low_INDUCT,erh_low_RECURSION = define_type
 "erh_low = erh_low_mk (idx->A) real (real^2->bool) (real#real->bool)
                       real real";;

let erh_low_x = define
 `erh_low_x (erh_low_mk (x:idx->A) h cell bs s v) = x`;;

let erh_low_h = define
 `erh_low_h (erh_low_mk (x:idx->A) h cell bs s v) = h`;;

let erh_low_cell = define
 `erh_low_cell (erh_low_mk (x:idx->A) h cell bs s v) = cell`;;

let erh_low_big_s = define
 `erh_low_big_s (erh_low_mk (x:idx->A) h cell bs s v) = bs`;;

let erh_low_s = define
 `erh_low_s (erh_low_mk (x:idx->A) h cell bs s v) = s`;;

let erh_low_v = define
 `erh_low_v (erh_low_mk (x:idx->A) h cell bs s v) = v`;;

let erh_low = new_definition
 `erh_low (kh:A ring) (Q:(A)erh_digit_prime_data) (Es:idx->bool)
          (a:(A)erh_low) <=>
    rh_cell (erh_low_cell a) /\
    rh_primes_band (erh_low_big_s a) /\
    &0 <= erh_low_h a /\
    (!e. e IN Es
         ==> erh_width_le (ring_of_integers kh) (erh_low_x a e)
                          (erh_low_h a)) /\
    rh_primes_band_fundamental (erh_low_big_s a) (&(erh_digit_prime_q Q)) /\
    &0 < erh_low_s a /\
    (!f. f IN rh_primes_band_carrier (erh_low_big_s a) ==> erh_low_s a <= f) /\
    &0 < erh_low_v a`;;

let erh_low_dest = new_definition
 `erh_low_dest (a:(A)erh_low) = erh_low_v a % rh_axis`;;

let erh_low_res = new_definition
 `erh_low_res (Q:(A)erh_digit_prime_data) (a:(A)erh_low) =
    \e:idx. erh_digit_prime_res Q (erh_low_x a e)`;;

let erh_low_charge = new_definition
 `erh_low_charge (Q:(A)erh_digit_prime_data) (a:(A)erh_low) =
    log(&(erh_digit_prime_q Q)) *
    rh_angular_integral
      (\P:real^2. max (erh_low_v a * P$1 -
                       rh_pl_fun (rh_cell_support (erh_low_cell a)) P) (&0))`;;

let erh_low_budget = new_definition
 `erh_low_budget (a:(A)erh_low) =
    (&1 + erh_low_h a) / erh_low_s a *
    (rh_angular_integral
       (\P:real^2. max (&2 * erh_low_v a * P$1 -
                        rh_pl_fun (rh_cell_support (erh_low_cell a)) P) (&0)) /
     erh_low_v a)`;;

let erh_low_comap = new_definition
 `erh_low_comap (a:(A)erh_low) (f:idx->idx) =
    erh_low_mk (\e. erh_low_x a (f e)) (erh_low_h a) (erh_low_cell a)
               (erh_low_big_s a) (erh_low_s a) (erh_low_v a)`;;

(* ------------------------------------------------------------------------- *)
(* Residue copies, total charge, bounds.                                     *)
(* ------------------------------------------------------------------------- *)

let erh_view_with_lows = new_definition
 `erh_view_with_lows (Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
                     (lows:I->(A)erh_low) =
    rh_view_sup V
      (rh_view_join (rh_view_carrier V) J
         (\i. rh_view_copy (rh_view_carrier V) (erh_low_dest (lows i))
                           (erh_low_res Q (lows i))))`;;

let erh_charge = new_definition
 `erh_charge (Q:(A)erh_digit_prime_data) (J:I->bool) (lows:I->(A)erh_low) =
    sum J (\i. erh_low_charge Q (lows i))`;;

let erh_low_ok = new_definition
 `erh_low_ok (V:(real^2)view) (n:num) (J:I->bool) (lows:I->(A)erh_low)
             (M:real) (B:real) <=>
    FINITE J /\
    (!i. i IN J
         ==> rh_view_holds_on (rh_view_center V) (erh_low_cell (lows i))
                              (erh_low_x (lows i))) /\
    sum J (\i. erh_low_budget (lows i)) <= &n * M /\
    &(CARD J) <= &n * B /\
    (!i. i IN J ==> erh_low_v (lows i) <= B) /\
    (!i. i IN J ==> inv(erh_low_s (lows i)) <= B) /\
    (!i. i IN J ==> &(rh_primes_band_card (erh_low_big_s (lows i))) <= B)`;;

(* ------------------------------------------------------------------------- *)
(* Basic facts on low signals.                                               *)
(* ------------------------------------------------------------------------- *)

let ERH_LOW_BUDGET_NONNEG = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Es (a:(A)erh_low).
        erh_low kh Q Es a ==> &0 <= erh_low_budget a`,
  ASM_SMT_TAC[erh_low; erh_low_budget; REAL_LE_MUL; REAL_LE_DIV;
    RH_COMPARISON_LOW_SIGNAL_ANGULAR_NONNEG]);;

let ERH_LOW_COMAP = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Es Es' (a:(A)erh_low)
    (f:idx->idx).
        erh_low kh Q Es a /\ (!e. e IN Es' ==> f e IN Es)
        ==> erh_low kh Q Es' (erh_low_comap a f)`,
  ASM_SMT_TAC[erh_low; erh_low_comap; erh_low_x; erh_low_h; erh_low_cell;
    erh_low_big_s; erh_low_s; erh_low_v]);;

let ERH_LOW_X_COMAP = prove
 (`!(a:(A)erh_low) (f:idx->idx).
        erh_low_x (erh_low_comap a f) = \e. erh_low_x a (f e)`,
  REWRITE_TAC[erh_low_comap; erh_low_x]);;

let ERH_LOW_H_COMAP = prove
 (`!(a:(A)erh_low) (f:idx->idx). erh_low_h (erh_low_comap a f) = erh_low_h a`,
  REWRITE_TAC[erh_low_comap; erh_low_h]);;

let ERH_LOW_CELL_COMAP = prove
 (`!(a:(A)erh_low) (f:idx->idx).
        erh_low_cell (erh_low_comap a f) = erh_low_cell a`,
  REWRITE_TAC[erh_low_comap; erh_low_cell]);;

let ERH_LOW_BIG_S_COMAP = prove
 (`!(a:(A)erh_low) (f:idx->idx).
        erh_low_big_s (erh_low_comap a f) = erh_low_big_s a`,
  REWRITE_TAC[erh_low_comap; erh_low_big_s]);;

let ERH_LOW_S_COMAP = prove
 (`!(a:(A)erh_low) (f:idx->idx). erh_low_s (erh_low_comap a f) = erh_low_s a`,
  REWRITE_TAC[erh_low_comap; erh_low_s]);;

let ERH_LOW_V_COMAP = prove
 (`!(a:(A)erh_low) (f:idx->idx). erh_low_v (erh_low_comap a f) = erh_low_v a`,
  REWRITE_TAC[erh_low_comap; erh_low_v]);;

let ERH_LOW_DEST_COMAP = prove
 (`!(a:(A)erh_low) (f:idx->idx).
        erh_low_dest (erh_low_comap a f) = erh_low_dest a`,
  REWRITE_TAC[erh_low_dest; ERH_LOW_V_COMAP]);;

let ERH_LOW_RES_COMAP = prove
 (`!(Q:(A)erh_digit_prime_data) (a:(A)erh_low) (f:idx->idx).
        erh_low_res Q (erh_low_comap a f) = \e. erh_low_res Q a (f e)`,
  REWRITE_TAC[erh_low_res; ERH_LOW_X_COMAP]);;

let ERH_LOW_CHARGE_COMAP = prove
 (`!(Q:(A)erh_digit_prime_data) (a:(A)erh_low) (f:idx->idx).
        erh_low_charge Q (erh_low_comap a f) = erh_low_charge Q a`,
  REWRITE_TAC[erh_low_charge; ERH_LOW_V_COMAP; ERH_LOW_CELL_COMAP]);;

let ERH_LOW_BUDGET_COMAP = prove
 (`!(a:(A)erh_low) (f:idx->idx).
        erh_low_budget (erh_low_comap a f) = erh_low_budget a`,
  REWRITE_TAC[erh_low_budget; ERH_LOW_V_COMAP; ERH_LOW_CELL_COMAP;
              ERH_LOW_H_COMAP; ERH_LOW_S_COMAP]);;

let ERH_CHARGE_COMAP = prove
 (`!(Q:(A)erh_digit_prime_data) (J:I->bool) (lows:I->(A)erh_low) (f:idx->idx).
        erh_charge Q J (\i. erh_low_comap (lows i) f) = erh_charge Q J lows`,
  REWRITE_TAC[erh_charge; ERH_LOW_CHARGE_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* Bounds on low signals.                                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_LOW_OK_MONO = prove
 (`!(V:(real^2)view) n (J:I->bool) (lows:I->(A)erh_low) M B M' B'.
        erh_low_ok V n J lows M B /\ M <= M' /\ B <= B'
        ==> erh_low_ok V n J lows M' B'`,
  ASM_SMT_TAC[erh_low_ok; REAL_LE_TRANS; REAL_LE_LMUL]);;

let ERH_LOW_OK_PULL = prove
 (`!(V:(real^2)view) (W:(real^2)view) n (J:I->bool) (lows:I->(A)erh_low)
    M B (f:idx->idx).
        erh_low_ok V n J lows M B /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V f) (rh_view_center W)
        ==> erh_low_ok W n J (\i. erh_low_comap (lows i) f) M B`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[erh_low_ok; ERH_LOW_CELL_COMAP; ERH_LOW_X_COMAP;
              ERH_LOW_BUDGET_COMAP; ERH_LOW_V_COMAP; ERH_LOW_S_COMAP;
              ERH_LOW_BIG_S_COMAP] THEN
  ASM_SMT_TAC[RH_VIEW_HOLDS_ON_PULL_CENTER]);;

(* ------------------------------------------------------------------------- *)
(* Views with low residue copies.                                            *)
(* ------------------------------------------------------------------------- *)

let ERH_VIEW_REL_WITH_LOWS = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low).
        FINITE J
        ==> rh_view_carrier (erh_view_with_lows Q V J lows) =
            rh_view_carrier V /\
            !u x y. rh_view_rel (erh_view_with_lows Q V J lows) u x y <=>
                    rh_view_rel V u x y /\
                    (!i. i IN J /\ u = erh_low_dest (lows i)
                         ==> erh_low_res Q (lows i) x =
                             erh_low_res Q (lows i) y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[erh_view_with_lows; RH_VIEW_REL_SUP; RH_VIEW_REL_JOIN;
               RH_VIEW_REL_COPY] THENL
   [SET_TAC[]; SMT_TAC[RH_VIEW_REL_IN]]);;

let ERH_VIEW_LE_WITH_LOWS = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low).
        rh_view_le V (erh_view_with_lows Q V J lows)`,
  REWRITE_TAC[erh_view_with_lows; RH_VIEW_LE_SUP]);;

let ERH_VIEW_HAS_WITH_LOWS = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low) i.
        FINITE J /\ i IN J
        ==> rh_view_has (erh_view_with_lows Q V J lows)
                        (erh_low_dest (lows i)) (erh_low_res Q (lows i))`,
  ASM_SMT_TAC[rh_view_has; ERH_VIEW_REL_WITH_LOWS]);;

let ERH_VIEW_COMAP_WITH_LOWS = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low) Y (f:idx->idx).
        FINITE J
        ==> rh_view_comap Y (erh_view_with_lows Q V J lows) f =
            erh_view_with_lows Q (rh_view_comap Y V f) J
                               (\i. erh_low_comap (lows i) f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_VIEW_EXT; ERH_VIEW_REL_WITH_LOWS;
    RH_VIEW_REL_COMAP; ERH_LOW_DEST_COMAP; ERH_LOW_RES_COMAP; CONJ_ASSOC]);;

let ERH_VIEW_WITH_LOWS_SUP = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (W:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low).
        FINITE J
        ==> rh_view_sup (erh_view_with_lows Q V J lows) W =
            erh_view_with_lows Q (rh_view_sup V W) J lows`,
  ASM_SMT_TAC[RH_VIEW_EXT; ERH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_SUP]);;

let ERH_VIEW_CENTER_WITH_LOWS = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low).
        FINITE J
        ==> rh_view_center (erh_view_with_lows Q V J lows) =
            erh_view_with_lows Q (rh_view_center V) J lows`,
  ASM_SMT_TAC[RH_VIEW_EXT; ERH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_CENTER]);;

let ERH_VIEW_WITH_LOWS_MONO = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (W:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low).
        FINITE J /\ rh_view_le V W
        ==> rh_view_le (erh_view_with_lows Q V J lows)
                       (erh_view_with_lows Q W J lows)`,
  ASM_SMT_TAC[rh_view_le; ERH_VIEW_REL_WITH_LOWS]);;
