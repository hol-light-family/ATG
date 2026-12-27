(* ========================================================================= *)
(* The score of a degree tuple (tap intercepts minus row intercepts, over    *)
(* the scale t), the product of the requested tap powers, the graded array   *)
(* of a Bose system and a weight (the coefficients of the weighted powers)   *)
(* and the pressure of a system under a pricing.                             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_defs.ml, RH/rh_pressure_sector_defs.ml).    *)
(*  - The score is rh_bose_score TT t d; its sums run over the supports of   *)
(*    d inside the rows and the taps.                                        *)
(*  - The product of the tap powers is rh_bose_powers r TT d, the            *)
(*    ring_product over the taps in rh_bose_signals r TT (factors 1 where d  *)
(*    vanishes).                                                             *)
(*  - The graded array is rh_bose_graded r TT t w; its coefficient at a      *)
(*    label l and a degree tuple d is poly_mul r (w l)                       *)
(*    (rh_bose_powers r TT (SND d) l) (FST d), the coefficient at FST d of   *)
(*    the product of w l and the powers (polynomials are power series).      *)
(*    RH_BOSE_GRADED: it has the typing rh_graded r when rh_bose r TT holds  *)
(*    and TT has finitely many labels and rows.                              *)
(*  - The pressure is rh_bose_press k TT pr t w for the field k:B ring of    *)
(*    the pricing pr; the weight is an argument (the weight one is           *)
(*    ring_1 (rh_bose_weights k TT)).                                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_defs.ml";;
needs "RH/rh_pressure_sector_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_score = new_definition
 `rh_bose_score (TT:(A)rh_bose) (t:real) (d:(idx->num)#(idx->num)) =
    (sum {i | i IN rh_bose_i TT /\ ~(SND d i = 0)}
         (\i. &(SND d i) * rh_pair_b (rh_bose_loc TT i)) -
     sum {x | x IN rh_bose_x TT /\ ~(FST d x = 0)}
         (\x. &(FST d x) * rh_pair_b (rh_bose_row TT x))) / t`;;

let rh_bose_powers = new_definition
 `rh_bose_powers (r:A ring) (TT:(A)rh_bose) (d:idx->num) =
    ring_product (rh_bose_signals r TT) (rh_bose_i TT)
      (\i. ring_pow (rh_bose_signals r TT) (rh_bose_tap TT i) (d i))`;;

let rh_bose_graded = new_definition
 `rh_bose_graded (r:A ring) (TT:(A)rh_bose) (t:real)
                 (w:idx->(idx->num)->A) =
    RhGraded (rh_bose_label TT) (rh_bose_x TT)
             (\x. rh_pair_site (rh_bose_row TT x))
             (rh_bose_i TT) (\i. rh_pair_site (rh_bose_loc TT i))
             (rh_bose_score TT t)
             (\l d. poly_mul r (w l) (rh_bose_powers r TT (SND d) l) (FST d))`;;

let RH_BOSE_DOM_GRADED_PROJ = prove
 (`!(r:A ring) TT t w.
        rh_graded_label (rh_bose_graded r TT t w) = rh_bose_label TT /\
        rh_graded_x (rh_bose_graded r TT t w) = rh_bose_x TT /\
        rh_graded_i (rh_bose_graded r TT t w) = rh_bose_i TT`,
  REWRITE_TAC[rh_bose_graded; rh_graded_label; rh_graded_x; rh_graded_i]);;

let RH_BOSE_SCORE_FINITE = prove
 (`!(TT:(A)rh_bose) t d.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT)
        ==> rh_bose_score TT t d =
            (sum (rh_bose_i TT) (\i. &(SND d i) * rh_pair_b (rh_bose_loc TT i)) -
             sum (rh_bose_x TT) (\x. &(FST d x) * rh_pair_b (rh_bose_row TT x))) / t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_score] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN BINOP_TAC THEN
  ASM_SMT_TAC[SUM_SUPERSET]);;

let RH_BOSE_GRADED = prove
 (`!(r:A ring) TT t w.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT)
        ==> rh_graded r (rh_bose_graded r TT t w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_graded; rh_bose_graded; rh_graded_l; rh_graded_label;
                  rh_graded_x; rh_graded_i; rh_graded_coeff; rh_graded_score;
                  GSYM rh_bose_l] THEN
  CONJ_TAC THENL [REWRITE_TAC[poly_mul; RING_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE] THEN
  REWRITE_TAC[rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[SUM_ADD] THEN ASM_SMT_TAC[]);;

let rh_bose_press = new_definition
 `rh_bose_press (k:B ring) (TT:(A)rh_bose)
     (pr:pricing)
     (t:real) (w:idx->(idx->num)->B) =
    rh_graded_pressure k
      (rh_bose_graded k (rh_bose_map TT (rh_pricing_map pr)) t w)
      (rh_pricing_price pr)`;;
