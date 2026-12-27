(* ========================================================================= *)
(* Convexity of the stage, part a (part b: Beal/beal_cone_convexity_b.ml):   *)
(* a convex function of a real variable that is bounded above far to the     *)
(* right is antitone (BEAL_CONE_ANTITONE_OF_CONVEX_BDD);                     *)
(* the backed bodies at three scales form a slide                            *)
(* (BEAL_CONE_BODY_SLIDE_BACKED); the stage                                  *)
(* r |-> ord (b backed at r) - r * base is convex as soon as ordinary prices *)
(* are convex along slides (BEAL_CONE_BODY_STAGE_CONVEX_OF_SLIDE).           *)
(*                                                                           *)
(* The file has no definition. That the stage is antitone                    *)
(* (BEAL_CONE_COSTS_STAGE_ANTITONE) uses the cost laws of Beal/beal_cone.ml, *)
(* and that file needs this file (through Beal/beal_cone_limit.ml), so that  *)
(* theorem stands in part b. No statement of this file uses a law.           *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml).                               *)
(* - Convex is f real_convex_on (:real); antitone is written out:            *)
(*   !x y. x <= y ==> f y <= f x; bounded above far to the right is          *)
(*   ?M. eventually (\z. f z <= M) at_posinfinity.                           *)
(* - Rows R on X are R with beal_cone_rows R /\                              *)
(*   beal_cone_rows_carrier R = X. In BEAL_CONE_ROWS_VIEW_BACKS (the rear    *)
(*   taps of a product presentation as sums of single taps, of               *)
(*   Beal/beal_cone_price.ml) the sums are over beal_cone_rows_index R and   *)
(*   over the sets beal_cone_sector_rear (beal_cone_rows_tag R i) of real^2, *)
(*   the tapped function is                                                  *)
(*   \x. ixapp (beal_cone_rows_index R) (beal_cone_rows_equiv R x) i,        *)
(*   and the scale acts as r % a.                                            *)
(* - BEAL_CONE_BODY_STAGE_CONVEX_OF_SLIDE: the hypothesis says that ordinary *)
(*   prices are convex along slides of separated bodies on X, for all t in   *)
(*   [0,1]; it has the conclusion of the law BEAL_CONE_COSTS_ORD_SLIDE. The  *)
(*   three bodies are not typed separately (BEAL_CONE_BODY_SLIDE_BODY).      *)
(* Inputs: Beal/beal_cone_costs.ml (through it Beal/beal_cone_price.ml:      *)
(* beal_cone_rows_backs, beal_cone_body_backed, beal_cone_body_ord,          *)
(* beal_cone_rows_base, beal_cone_body_slide, BEAL_CONE_BODY_SLIDE_TAP,      *)
(* _SLIDE_SUM, BEAL_CONE_ROWS_VIEW_BACKS).                                   *)
(* Used in Beal/beal_cone_limit.ml (BEAL_CONE_ANTITONE_OF_CONVEX_BDD twice,  *)
(* BEAL_CONE_BODY_STAGE_CONVEX_OF_SLIDE).                                    *)
(* On the proofs: BEAL_CONE_ANTITONE_OF_CONVEX_BDD by the three-point        *)
(* inequality of a convex function at x < y < z with z far to the right (z   *)
(* is chosen explicitly);                                                    *)
(* BEAL_CONE_BODY_SLIDE_BACKED by the rules BEAL_CONE_BODY_SLIDE_ADD,        *)
(* _SLIDE_REFL and BEAL_CONE_BODY_SLIDE_SUM twice over                       *)
(* BEAL_CONE_BODY_SLIDE_TAP.                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_costs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A convex function that is bounded above far to the right is antitone *)
let BEAL_CONE_ANTITONE_OF_CONVEX_BDD = prove
 (`!f:real->real.
        f real_convex_on (:real) /\
        (?M. eventually (\z. f z <= M) at_posinfinity)
        ==> !x y. x <= y ==> f y <= f x`,
  GEN_TAC THEN
  REWRITE_TAC[real_convex_on; IN_UNIV; EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_TAC `b:real`)) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `x:real = y` THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `d = (f:real->real) y - f x` THEN
  ABBREV_TAC `c = (y - x) * (M - (f:real->real) y)` THEN
  ABBREV_TAC `z = max b y + abs c / d + &1` THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs c / d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < z - x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:real`; `z:real`; `(z - y) / (z - x)`; `(y - x) / (z - x)`]) THEN
  SUBGOAL_THEN `(z - y) / (z - x) * x + (y - x) / (z - x) * z = y`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < z - x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < z - x` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z - y) / (z - x) * f x + (y - x) / (z - x) * f z =
    ((z - y) * (f:real->real) x + (y - x) * f z) / (z - x)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < z - x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y - x) * (f:real->real) z <= (y - x) * M` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs c / d + &1) * d <= (z - y) * d` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(abs c / d + &1) * d = abs c + d` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["c"; "d"] THEN ASM_REAL_ARITH_TAC);;

let BEAL_CONE_BODY_SLIDE_BACKED = prove
 (`!(L:beal_pm) X b R t x y.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_body_slide L t X
              (beal_cone_body_backed L X b R x)
              (beal_cone_body_backed L X b R y)
              (beal_cone_body_backed L X b R ((&1 - t) * x + t * y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(beal_cone_rows_index R)` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_cone_rows]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cone_body_backed; BEAL_CONE_ROWS_VIEW_BACKS] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_REFL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_SUM THEN
  ASM_REWRITE_TAC[BEAL_CONE_SECTOR_REAR_FINITE] THEN
  X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((&1 - t) * x + t * y) % (a:real^2) = (&1 - t) % (x % a) + t % (y % a)`
  SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_TAP THEN ASM_REWRITE_TAC[]);;

let BEAL_CONE_BODY_STAGE_CONVEX_OF_SLIDE = prove
 (`!(L:beal_pm) X b R.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        (!t b0 b1 bm.
            beal_cone_body_slide L t X b0 b1 bm /\ &0 <= t /\ t <= &1 /\
            beal_cone_body_sep L X b0 /\ beal_cone_body_sep L X b1 /\
            beal_cone_body_sep L X bm
            ==> beal_cone_body_ord L X bm <=
                (&1 - t) * beal_cone_body_ord L X b0 +
                t * beal_cone_body_ord L X b1)
        ==> (\r. beal_cone_body_ord L X (beal_cone_body_backed L X b R r) -
                 r * beal_cone_rows_base R) real_convex_on (:real)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_convex_on; IN_UNIV] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `u = &1 - v` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SLIDE_BACKED; BEAL_CONE_BODY_SEP_BACKED]);;

type_invention_error := false;;
