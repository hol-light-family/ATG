(* ========================================================================= *)
(* Splitting the degrees of new taps (a batch, or one tap) and of new rows   *)
(* off the old degrees; powers and scores of extended systems.               *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_press.ml, RH/rh_pressure_sector_defs.ml).   *)
(*  - Degrees are pairs of functions idx->num; the old taps with the new     *)
(*    ones are the idx format ixsum Is Js. The function that is f on Is and  *)
(*    g on Js is rh_graded_sum_elim Is Js f g (ixcase f g on ixsum Is Js, 0  *)
(*    elsewhere).                                                            *)
(*  - The splittings are the maps rh_graded_split_tap and                    *)
(*    rh_graded_split_rows with the inverses rh_graded_split_tap_symm Is and *)
(*    rh_graded_split_rows_symm Xs Ys; RH_GRADED_SPLIT_TAP and               *)
(*    RH_GRADED_SPLIT_ROWS say that they are bijections between the degree   *)
(*    sets, inverse to each other, and additive. For a batch of new taps the *)
(*    degree with the old part d and the part n on the new taps is           *)
(*    rh_graded_split_taps_symm Is Js (d,n). One new tap has the index set   *)
(*    {ixunit}, and its degree n is the function (\u. n) on it. A degree on  *)
(*    the new taps or rows is a function vanishing off Js or Ys.             *)
(*  - The product of the powers of the new taps is the ring_product over J   *)
(*    (factors 1 where n vanishes, RH_BOSE_POWERS_ADD_TAPS); the sum of the  *)
(*    &(n j) * rh_pair_b (a j) in the score is the sum over the support of   *)
(*    n in J (RH_BOSE_SCORE_ADD_TAPS).                                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 34 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_press.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Splitting degrees.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_graded_sum_elim = new_definition
 `rh_graded_sum_elim (Is:idx->bool) (Js:idx->bool) (f:idx->num) (g:idx->num) =
    \t. if t IN ixsum Is Js then ixcase f g t else 0`;;

let rh_graded_split_taps_symm = new_definition
 `rh_graded_split_taps_symm (Is:idx->bool) (Js:idx->bool)
     (p:((idx->num)#(idx->num))#(idx->num)) =
    (FST (FST p),rh_graded_sum_elim Is Js (SND (FST p)) (SND p))`;;

let rh_graded_split_tap = new_definition
 `rh_graded_split_tap (d:(idx->num)#(idx->num)) =
    ((FST d,(\i. SND d (ixinl i))),SND d (ixinr ixunit))`;;

let rh_graded_split_tap_symm = new_definition
 `rh_graded_split_tap_symm (Is:idx->bool)
     (p:((idx->num)#(idx->num))#num) =
    (FST (FST p),rh_graded_sum_elim Is {ixunit} (SND (FST p)) (\u. SND p))`;;

let RH_GRADED_SPLIT_TAP = prove
 (`!(Xs:idx->bool) Is.
        (!d. d IN rh_graded_degs Xs (ixsum Is {ixunit})
             ==> FST (rh_graded_split_tap d) IN rh_graded_degs Xs Is /\
                 rh_graded_split_tap_symm Is (rh_graded_split_tap d) = d) /\
        (!p. FST p IN rh_graded_degs Xs Is
             ==> rh_graded_split_tap_symm Is p IN
                 rh_graded_degs Xs (ixsum Is {ixunit}) /\
                 rh_graded_split_tap (rh_graded_split_tap_symm Is p) = p) /\
        (!d e. rh_graded_split_tap (rh_graded_deg_add d e) =
               (rh_graded_deg_add (FST (rh_graded_split_tap d))
                                  (FST (rh_graded_split_tap e)),
                SND (rh_graded_split_tap d) + SND (rh_graded_split_tap e)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_graded_split_tap; rh_graded_split_tap_symm;
              rh_graded_sum_elim; rh_graded_degs; IN_ELIM_THM;
              rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; PAIR_EQ; TR_BASIC_IN_IXSUM;
     TR_BASIC_IXCASE];
    ASM_SMT_TAC[PAIR_EQ; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]]);;

let RH_GRADED_SPLIT_TAP_ROW = prove
 (`!d. FST (FST (rh_graded_split_tap d)) = FST d`,
  REWRITE_TAC[rh_graded_split_tap]);;

let RH_GRADED_SPLIT_TAP_TAP = prove
 (`!d i. SND (FST (rh_graded_split_tap d)) i = SND d (ixinl i)`,
  REWRITE_TAC[rh_graded_split_tap]);;

let RH_GRADED_SPLIT_TAP_NEW = prove
 (`!d. SND (rh_graded_split_tap d) = SND d (ixinr ixunit)`,
  REWRITE_TAC[rh_graded_split_tap]);;

let rh_graded_split_rows = new_definition
 `rh_graded_split_rows (d:(idx->num)#(idx->num)) =
    (((\x. FST d (ixinl x)),SND d),(\y. FST d (ixinr y)))`;;

let rh_graded_split_rows_symm = new_definition
 `rh_graded_split_rows_symm (Xs:idx->bool) (Ys:idx->bool)
     (p:((idx->num)#(idx->num))#(idx->num)) =
    (rh_graded_sum_elim Xs Ys (FST (FST p)) (SND p),SND (FST p))`;;

let RH_GRADED_SPLIT_ROWS = prove
 (`!Xs Ys (Is:idx->bool).
        (!d. d IN rh_graded_degs (ixsum Xs Ys) Is
             ==> FST (rh_graded_split_rows d) IN rh_graded_degs Xs Is /\
                 (!y. ~(y IN Ys) ==> SND (rh_graded_split_rows d) y = 0) /\
                 rh_graded_split_rows_symm Xs Ys (rh_graded_split_rows d) = d) /\
        (!p. FST p IN rh_graded_degs Xs Is /\ (!y. ~(y IN Ys) ==> SND p y = 0)
             ==> rh_graded_split_rows_symm Xs Ys p IN
                 rh_graded_degs (ixsum Xs Ys) Is /\
                 rh_graded_split_rows (rh_graded_split_rows_symm Xs Ys p) = p) /\
        (!d e. rh_graded_split_rows (rh_graded_deg_add d e) =
               (rh_graded_deg_add (FST (rh_graded_split_rows d))
                                  (FST (rh_graded_split_rows e)),
                (\y. SND (rh_graded_split_rows d) y +
                     SND (rh_graded_split_rows e) y)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_graded_split_rows; rh_graded_split_rows_symm;
              rh_graded_sum_elim; rh_graded_degs; IN_ELIM_THM;
              rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; PAIR_EQ; TR_BASIC_IN_IXSUM;
     TR_BASIC_IXCASE];
    ASM_SMT_TAC[PAIR_EQ; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]]);;

(* ------------------------------------------------------------------------- *)
(* Powers and scores of extended systems.                                    *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_MAP_ADD_TAPS = prove
 (`!(TT:(A)rh_bose) J a z (h:A->B).
        rh_bose_map (rh_bose_add_taps TT J a z) h =
        rh_bose_add_taps (rh_bose_map TT h) J a
          (\j. rh_signal_map (rh_bose_l TT) h (z j))`,
  REWRITE_TAC[rh_bose_map; rh_bose_add_taps; rh_bose_label; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap; rh_bose_l;
              injectivity "rh_bose"; RESTRICTION_EXTENSION] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; TR_BASIC_IXCASE; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_IXSUM_UNION_LEMMA = prove
 (`!X Y. ixsum X Y = IMAGE ixinl X UNION IMAGE ixinr Y /\
         DISJOINT (IMAGE ixinl X) (IMAGE ixinr Y)`,
  REWRITE_TAC[ixsum; DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
  MESON_TAC[TR_BASIC_IXSUM_INJ]);;

let RH_BOSE_RING_PRODUCT_IXSUM = prove
 (`!(r:A ring) f X Y.
        FINITE X /\ FINITE Y
        ==> ring_product r (ixsum X Y) f =
            ring_mul r (ring_product r X (\x. f (ixinl x)))
                       (ring_product r Y (\y. f (ixinr y)))`,
  ASM_SMT_TAC[RH_BOSE_IXSUM_UNION_LEMMA; RING_PRODUCT_UNION; FINITE_IMAGE;
    RING_PRODUCT_IMAGE; TR_BASIC_IXSUM_INJ; o_DEF]);;

let RH_BOSE_SUM_ELIM_IXCASE = prove
 (`(!X Y f g x. rh_graded_sum_elim X Y f g (ixinl x) =
                if x IN X then f x else 0) /\
   (!X Y f g y. rh_graded_sum_elim X Y f g (ixinr y) =
                if y IN Y then g y else 0)`,
  REWRITE_TAC[rh_graded_sum_elim; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_BOSE_POWERS_ADD_TAPS = prove
 (`!(r:A ring) TT J a z e n.
        rh_bose r TT /\ FINITE J /\
        (!j. j IN J ==> z j IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose_powers r (rh_bose_add_taps TT J a z)
              (rh_graded_sum_elim (rh_bose_i TT) J e n) =
            ring_mul (rh_bose_signals r TT) (rh_bose_powers r TT e)
              (ring_product (rh_bose_signals r TT) J
                 (\j. ring_pow (rh_bose_signals r TT) (z j) (n j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_powers; rh_bose_signals; rh_bose_add_taps; rh_bose_l;
    rh_bose_label; rh_bose_x; rh_bose_i; rh_bose_tap; RH_BOSE_RING_PRODUCT_IXSUM;
    RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
    RH_BOSE_SUM_ELIM_IXCASE]);;

let RH_BOSE_SUM_IXSUM_SUPPORT = prove
 (`!X Y f g h.
        FINITE {x | x IN X /\ ~(f x = 0)} /\ FINITE {y | y IN Y /\ ~(g y = 0)}
        ==> sum {t | t IN ixsum X Y /\ ~(rh_graded_sum_elim X Y f g t = 0)} h =
            sum {x | x IN X /\ ~(f x = 0)} (\x. h (ixinl x)) +
            sum {y | y IN Y /\ ~(g y = 0)} (\y. h (ixinr y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{t | t IN ixsum X Y /\ ~(rh_graded_sum_elim X Y f g t = 0)} =
    IMAGE ixinl {x | x IN X /\ ~(f x = 0)} UNION
    IMAGE ixinr {y | y IN Y /\ ~(g y = 0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; RH_BOSE_SUM_ELIM_IXCASE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE; TR_BASIC_IXSUM_INJ; SUM_IMAGE;
    o_DEF]);;

let RH_BOSE_DIV_LEMMA = prove
 (`!a1 a1' a2 c b t.
        a1 = a1' /\ a2 = c ==> ((a1 + a2) - b) / t = (a1' - b) / t + c / t`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let RH_BOSE_SCORE_ADD_TAPS = prove
 (`!(r:A ring) TT J a z t d n.
        rh_bose r TT /\ FINITE J /\
        d IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT) /\
        (!j. ~(j IN J) ==> n j = 0)
        ==> rh_bose_score (rh_bose_add_taps TT J a z) t
              (rh_graded_split_taps_symm (rh_bose_i TT) J (d,n)) =
            rh_bose_score TT t d +
            sum {j | j IN J /\ ~(n j = 0)} (\j. &(n j) * rh_pair_b (a j)) / t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_score; rh_graded_split_taps_symm; rh_bose_add_taps; rh_bose_x;
    rh_bose_row; rh_bose_i; rh_bose_loc] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_SUM_IXSUM_SUPPORT o
    lhand o lhand o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN ASM_SMT_TAC[RH_BOSE_DIV_LEMMA; SUM_EQ;
    RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
    RH_BOSE_SUM_ELIM_IXCASE]);;

let RH_BOSE_MAP_ADD_TAP = prove
 (`!(TT:(A)rh_bose) a z (h:A->B).
        rh_bose_map (rh_bose_add_tap TT a z) h =
        rh_bose_add_tap (rh_bose_map TT h) a (rh_signal_map (rh_bose_l TT) h z)`,
  REWRITE_TAC[rh_bose_add_tap; RH_BOSE_MAP_ADD_TAPS]);;

let RH_BOSE_POWERS_ADD_TAP = prove
 (`!(r:A ring) TT a z e n.
        rh_bose r TT /\ z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_powers r (rh_bose_add_tap TT a z)
              (rh_graded_sum_elim (rh_bose_i TT) {ixunit} e (\u. n)) =
            ring_mul (rh_bose_signals r TT) (rh_bose_powers r TT e)
              (ring_pow (rh_bose_signals r TT) z n)`,
  ASM_SMT_TAC[rh_bose_add_tap; RH_BOSE_POWERS_ADD_TAPS; FINITE_SING;
    RING_PRODUCT_SING; RING_POW]);;

let RH_BOSE_SCORE_ADD_TAP = prove
 (`!(r:A ring) TT a z t d n.
        rh_bose r TT /\ d IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT)
        ==> rh_bose_score (rh_bose_add_tap TT a z) t
              (rh_graded_split_tap_symm (rh_bose_i TT) (d,n)) =
            rh_bose_score TT t d + (&n * rh_pair_b a) / t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose)) (d,n) =
    rh_graded_split_taps_symm (rh_bose_i TT) {ixunit}
      (d,(\u. if u = ixunit then n else 0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_graded_split_tap_symm; rh_graded_split_taps_symm; PAIR_EQ] THEN
    ASM_SMT_TAC[rh_graded_sum_elim; FUN_EQ_THM; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_add_tap] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_SCORE_ADD_TAPS o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN
  ANTS_TAC THENL [MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[COND_ID] THENL
   [REWRITE_TAC[EMPTY_GSPEC; SUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `{j | j = ixunit /\ ~((if j = ixunit then n else 0) = 0)} =
                  {ixunit}` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[SUM_SING]]]);;

let RH_BOSE_DIV_LEMMA2 = prove
 (`!a b1 b1' b2 c t.
        b1 = b1' /\ b2 = c ==> (a - (b1 + b2)) / t = (a - b1') / t - c / t`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let RH_BOSE_SCORE_ADD_ROWS = prove
 (`!(r:A ring) TT Ys rw t d n.
        rh_bose r TT /\ FINITE Ys /\
        d IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT) /\
        FINITE {x | ~(FST d x = 0)} /\ (!y. ~(y IN Ys) ==> n y = 0)
        ==> rh_bose_score (rh_bose_add_rows r TT Ys rw) t
              (rh_graded_split_rows_symm (rh_bose_x TT) Ys (d,n)) =
            rh_bose_score TT t d -
            sum {y | y IN Ys /\ ~(n y = 0)} (\y. &(n y) * rh_pair_b (rw y)) / t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_score; rh_graded_split_rows_symm; rh_bose_add_rows; rh_bose_x;
    rh_bose_row; rh_bose_i; rh_bose_loc] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_SUM_IXSUM_SUPPORT o
    rand o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_DIV_LEMMA2; SUM_EQ; RESTRICTION;
    TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; RH_BOSE_SUM_ELIM_IXCASE]);;
