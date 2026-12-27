(* ========================================================================= *)
(* Low signals of the finite comparison (a signal of integers with a log     *)
(* width bound, a holding cell, a frequency band with a lower bound, and a   *)
(* destination depth), the residue copies they add to a view                 *)
(* (rh_view_with_lows), their nominal charge and weighted angular budget,    *)
(* and the bounds rh_low_ok on the low signals of an n-lane configuration.   *)
(*                                                                           *)
(*   rh_low q Es a              a is a valid low signal on the labels Es     *)
(*   rh_low_x a, rh_low_h a, rh_low_cell a, rh_low_big_s a, rh_low_s a,      *)
(*   rh_low_v a                 the signal, the width bound, the cell, the   *)
(*                              band, its lower bound, the depth             *)
(*   rh_low_dest a, rh_low_res q a, rh_low_charge q a, rh_low_budget a,      *)
(*   rh_low_comap a f           the destination, the residues, the nominal   *)
(*                              charge, the weighted angular budget, the     *)
(*                              low signal with its signal composed with f   *)
(*   rh_view_with_lows q V J lows   V with the residue copies of the lows    *)
(*   rh_charge q J lows             the total charge of the lows             *)
(*   rh_low_ok V n J lows M B       the bounds on the lows                   *)
(*                                                                           *)
(* Encoding (K = Q).                                                         *)
(* - A digit prime is a prime q:num (RH/rh_primes_digit_defs.ml:             *)
(*   rh_digit_prime q); its residue map is rh_digit_prime_res q (residues as *)
(*   integers 0..q-1); O_K is the integers, and the width bound is           *)
(*   rh_width_le.                                                            *)
(* - Views are views V:(real^2)view of Tensor/rh_price_view_defs.ml; the     *)
(*   labels are the carrier Es of the views (a set of idx), signals are      *)
(*   functions idx->int used on Es. The operations on views are rh_view_sup, *)
(*   rh_view_join (carrier explicit: the carrier of V), rh_view_copy,        *)
(*   rh_view_center, rh_view_comap Y V f (Y the carrier of the new labels),  *)
(*   and the order is rh_view_le. That a view holds a signal on a cell is    *)
(*   rh_view_holds_on (RH/rh_label_holds.ml); cells are carriers with        *)
(*   rh_cell and supports rh_cell_support; bands are interval sets with      *)
(*   rh_primes_band (RH/rh_primes_band.ml); the angular integral is          *)
(*   rh_angular_integral; the axis is rh_axis and the first coordinate of P  *)
(*   is P$1.                                                                 *)
(* - The data of a low signal form the record type rh_low (constructor       *)
(*   rh_low_mk x h cell S s v); the component S is rh_low_big_s since the    *)
(*   systematic names of S and s collide (as for the clock parameters):      *)
(*   RH_LOW_BIG_S_COMAP, RH_LOW_S_COMAP. The conditions are the predicate    *)
(*   rh_low q Es a: rh_cell, rh_primes_band, then &0 <= h, the width bound   *)
(*   on Es, rh_primes_band_fundamental for q, &0 < s, s <= every frequency   *)
(*   of the band, &0 < v. rh_low_comap a f composes the signal with          *)
(*   f:idx->idx; its validity is RH_LOW_COMAP.                               *)
(* - Index sets are finite sets J:I->bool of any type; rh_view_with_lows,    *)
(*   rh_charge and rh_low_ok take J. FINITE J is the first conjunct of       *)
(*   rh_low_ok and a hypothesis of the theorems on rh_view_with_lows (except *)
(*   RH_VIEW_LE_WITH_LOWS). The size of a band is the num                    *)
(*   rh_primes_band_card.                                                    *)
(* - RH_VIEW_REL_WITH_LOWS also gives the carrier (that of V).               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_primes_band.ml";;
needs "RH/rh_primes_digit_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Low signals.                                                              *)
(* ------------------------------------------------------------------------- *)

let rh_low_INDUCT,rh_low_RECURSION = define_type
 "rh_low = rh_low_mk (idx->int) real (real^2->bool) (real#real->bool)
                     real real";;

let rh_low_x = define
 `rh_low_x (rh_low_mk x h cell bs s v) = x`;;

let rh_low_h = define
 `rh_low_h (rh_low_mk x h cell bs s v) = h`;;

let rh_low_cell = define
 `rh_low_cell (rh_low_mk x h cell bs s v) = cell`;;

let rh_low_big_s = define
 `rh_low_big_s (rh_low_mk x h cell bs s v) = bs`;;

let rh_low_s = define
 `rh_low_s (rh_low_mk x h cell bs s v) = s`;;

let rh_low_v = define
 `rh_low_v (rh_low_mk x h cell bs s v) = v`;;

let rh_low = new_definition
 `rh_low (q:num) (Es:idx->bool) (a:rh_low) <=>
    rh_cell (rh_low_cell a) /\
    rh_primes_band (rh_low_big_s a) /\
    &0 <= rh_low_h a /\
    (!e. e IN Es ==> rh_width_le (rh_low_x a e) (rh_low_h a)) /\
    rh_primes_band_fundamental (rh_low_big_s a) (&q) /\
    &0 < rh_low_s a /\
    (!f. f IN rh_primes_band_carrier (rh_low_big_s a) ==> rh_low_s a <= f) /\
    &0 < rh_low_v a`;;

let rh_low_dest = new_definition
 `rh_low_dest (a:rh_low) = rh_low_v a % rh_axis`;;

let rh_low_res = new_definition
 `rh_low_res (q:num) (a:rh_low) = \e:idx. rh_digit_prime_res q (rh_low_x a e)`;;

let rh_low_charge = new_definition
 `rh_low_charge (q:num) (a:rh_low) =
    log(&q) *
    rh_angular_integral
      (\P:real^2. max (rh_low_v a * P$1 -
                       rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0))`;;

let rh_low_budget = new_definition
 `rh_low_budget (a:rh_low) =
    (&1 + rh_low_h a) / rh_low_s a *
    (rh_angular_integral
       (\P:real^2. max (&2 * rh_low_v a * P$1 -
                        rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0)) /
     rh_low_v a)`;;

let rh_low_comap = new_definition
 `rh_low_comap (a:rh_low) (f:idx->idx) =
    rh_low_mk (\e. rh_low_x a (f e)) (rh_low_h a) (rh_low_cell a)
              (rh_low_big_s a) (rh_low_s a) (rh_low_v a)`;;

(* ------------------------------------------------------------------------- *)
(* Residue copies, total charge, bounds.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_view_with_lows = new_definition
 `rh_view_with_lows (q:num) (V:(real^2)view) (J:I->bool) (lows:I->rh_low) =
    rh_view_sup V
      (rh_view_join (rh_view_carrier V) J
         (\i. rh_view_copy (rh_view_carrier V) (rh_low_dest (lows i))
                           (rh_low_res q (lows i))))`;;

let rh_charge = new_definition
 `rh_charge (q:num) (J:I->bool) (lows:I->rh_low) =
    sum J (\i. rh_low_charge q (lows i))`;;

let rh_low_ok = new_definition
 `rh_low_ok (V:(real^2)view) (n:num) (J:I->bool) (lows:I->rh_low)
            (M:real) (B:real) <=>
    FINITE J /\
    (!i. i IN J
         ==> rh_view_holds_on (rh_view_center V) (rh_low_cell (lows i))
                              (rh_low_x (lows i))) /\
    sum J (\i. rh_low_budget (lows i)) <= &n * M /\
    &(CARD J) <= &n * B /\
    (!i. i IN J ==> rh_low_v (lows i) <= B) /\
    (!i. i IN J ==> inv(rh_low_s (lows i)) <= B) /\
    (!i. i IN J ==> &(rh_primes_band_card (rh_low_big_s (lows i))) <= B)`;;

(* ------------------------------------------------------------------------- *)
(* Basic facts on low signals.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_COMPARISON_LOW_SIGNAL_ANGULAR_NONNEG = prove
 (`!f:real^2->real. (!P. &0 <= f P) ==> &0 <= rh_angular_integral f`,
  ASM_SMT_TAC[rh_angular_integral; REAL_INTEGRAL_POS;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
    rh_angular_integrable]);;

let RH_LOW_BUDGET_NONNEG = prove
 (`!q Es (a:rh_low). rh_low q Es a ==> &0 <= rh_low_budget a`,
  ASM_SMT_TAC[rh_low; rh_low_budget; REAL_LE_MUL; REAL_LE_DIV;
    RH_COMPARISON_LOW_SIGNAL_ANGULAR_NONNEG]);;

let RH_LOW_COMAP = prove
 (`!q Es Es' (a:rh_low) (f:idx->idx).
        rh_low q Es a /\ (!e. e IN Es' ==> f e IN Es)
        ==> rh_low q Es' (rh_low_comap a f)`,
  ASM_SMT_TAC[rh_low; rh_low_comap; rh_low_x; rh_low_h; rh_low_cell; rh_low_big_s;
    rh_low_s; rh_low_v]);;

let RH_LOW_X_COMAP = prove
 (`!(a:rh_low) (f:idx->idx).
        rh_low_x (rh_low_comap a f) = \e. rh_low_x a (f e)`,
  REWRITE_TAC[rh_low_comap; rh_low_x]);;

let RH_LOW_H_COMAP = prove
 (`!(a:rh_low) (f:idx->idx). rh_low_h (rh_low_comap a f) = rh_low_h a`,
  REWRITE_TAC[rh_low_comap; rh_low_h]);;

let RH_LOW_CELL_COMAP = prove
 (`!(a:rh_low) (f:idx->idx). rh_low_cell (rh_low_comap a f) = rh_low_cell a`,
  REWRITE_TAC[rh_low_comap; rh_low_cell]);;

let RH_LOW_BIG_S_COMAP = prove
 (`!(a:rh_low) (f:idx->idx). rh_low_big_s (rh_low_comap a f) = rh_low_big_s a`,
  REWRITE_TAC[rh_low_comap; rh_low_big_s]);;

let RH_LOW_S_COMAP = prove
 (`!(a:rh_low) (f:idx->idx). rh_low_s (rh_low_comap a f) = rh_low_s a`,
  REWRITE_TAC[rh_low_comap; rh_low_s]);;

let RH_LOW_V_COMAP = prove
 (`!(a:rh_low) (f:idx->idx). rh_low_v (rh_low_comap a f) = rh_low_v a`,
  REWRITE_TAC[rh_low_comap; rh_low_v]);;

let RH_LOW_DEST_COMAP = prove
 (`!(a:rh_low) (f:idx->idx). rh_low_dest (rh_low_comap a f) = rh_low_dest a`,
  REWRITE_TAC[rh_low_dest; RH_LOW_V_COMAP]);;

let RH_LOW_RES_COMAP = prove
 (`!q (a:rh_low) (f:idx->idx).
        rh_low_res q (rh_low_comap a f) = \e. rh_low_res q a (f e)`,
  REWRITE_TAC[rh_low_res; RH_LOW_X_COMAP]);;

let RH_LOW_CHARGE_COMAP = prove
 (`!q (a:rh_low) (f:idx->idx).
        rh_low_charge q (rh_low_comap a f) = rh_low_charge q a`,
  REWRITE_TAC[rh_low_charge; RH_LOW_V_COMAP; RH_LOW_CELL_COMAP]);;

let RH_LOW_BUDGET_COMAP = prove
 (`!(a:rh_low) (f:idx->idx).
        rh_low_budget (rh_low_comap a f) = rh_low_budget a`,
  REWRITE_TAC[rh_low_budget; RH_LOW_V_COMAP; RH_LOW_CELL_COMAP;
              RH_LOW_H_COMAP; RH_LOW_S_COMAP]);;

let RH_CHARGE_COMAP = prove
 (`!q (J:I->bool) (lows:I->rh_low) (f:idx->idx).
        rh_charge q J (\i. rh_low_comap (lows i) f) = rh_charge q J lows`,
  REWRITE_TAC[rh_charge; RH_LOW_CHARGE_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* Bounds on low signals.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_LOW_OK_MONO = prove
 (`!(V:(real^2)view) n (J:I->bool) (lows:I->rh_low) M B M' B'.
        rh_low_ok V n J lows M B /\ M <= M' /\ B <= B'
        ==> rh_low_ok V n J lows M' B'`,
  ASM_SMT_TAC[rh_low_ok; REAL_LE_TRANS; REAL_LE_LMUL]);;

let RH_LOW_OK_PULL = prove
 (`!(V:(real^2)view) (W:(real^2)view) n (J:I->bool) (lows:I->rh_low) M B
    (f:idx->idx).
        rh_low_ok V n J lows M B /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V f) (rh_view_center W)
        ==> rh_low_ok W n J (\i. rh_low_comap (lows i) f) M B`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_low_ok; RH_LOW_CELL_COMAP; RH_LOW_X_COMAP;
              RH_LOW_BUDGET_COMAP; RH_LOW_V_COMAP; RH_LOW_S_COMAP;
              RH_LOW_BIG_S_COMAP] THEN
  ASM_SMT_TAC[RH_VIEW_HOLDS_ON_PULL_CENTER]);;

(* ------------------------------------------------------------------------- *)
(* Views with low residue copies.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_REL_WITH_LOWS = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low).
        FINITE J
        ==> rh_view_carrier (rh_view_with_lows q V J lows) = rh_view_carrier V /\
            !u x y. rh_view_rel (rh_view_with_lows q V J lows) u x y <=>
                    rh_view_rel V u x y /\
                    (!i. i IN J /\ u = rh_low_dest (lows i)
                         ==> rh_low_res q (lows i) x = rh_low_res q (lows i) y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_view_with_lows; RH_VIEW_REL_SUP; RH_VIEW_REL_JOIN;
               RH_VIEW_REL_COPY] THENL
   [SET_TAC[]; SMT_TAC[RH_VIEW_REL_IN]]);;

let RH_VIEW_LE_WITH_LOWS = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low).
        rh_view_le V (rh_view_with_lows q V J lows)`,
  REWRITE_TAC[rh_view_with_lows; RH_VIEW_LE_SUP]);;

let RH_VIEW_HAS_WITH_LOWS = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low) i.
        FINITE J /\ i IN J
        ==> rh_view_has (rh_view_with_lows q V J lows) (rh_low_dest (lows i))
                        (rh_low_res q (lows i))`,
  ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_WITH_LOWS]);;

let RH_VIEW_COMAP_WITH_LOWS = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low) Y (f:idx->idx).
        FINITE J
        ==> rh_view_comap Y (rh_view_with_lows q V J lows) f =
            rh_view_with_lows q (rh_view_comap Y V f) J
                              (\i. rh_low_comap (lows i) f)`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_COMAP;
    RH_LOW_DEST_COMAP; RH_LOW_RES_COMAP]);;

let RH_VIEW_WITH_LOWS_SUP = prove
 (`!q (V:(real^2)view) (W:(real^2)view) (J:I->bool) (lows:I->rh_low).
        FINITE J
        ==> rh_view_sup (rh_view_with_lows q V J lows) W =
            rh_view_with_lows q (rh_view_sup V W) J lows`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_SUP]);;

let RH_VIEW_CENTER_WITH_LOWS = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low).
        FINITE J
        ==> rh_view_center (rh_view_with_lows q V J lows) =
            rh_view_with_lows q (rh_view_center V) J lows`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_CENTER]);;

let RH_VIEW_WITH_LOWS_MONO = prove
 (`!q (V:(real^2)view) (W:(real^2)view) (J:I->bool) (lows:I->rh_low).
        FINITE J /\ rh_view_le V W
        ==> rh_view_le (rh_view_with_lows q V J lows)
                       (rh_view_with_lows q W J lows)`,
  ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_WITH_LOWS]);;
