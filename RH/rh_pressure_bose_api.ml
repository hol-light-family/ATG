(* ========================================================================= *)
(* Using the pressure laws of Bose systems (rh_bose_law_at). Adding taps to  *)
(* a linear model (RH_BOSE_MODEL_ADD_TAPS), the product with a model as new  *)
(* rows with linear taps (RH_BOSE_PROD_MODEL), the weight of a product with  *)
(* the unit weight (RH_BOSE_COMAP_WEIGHT_ONE), and specializations of the    *)
(* laws at a fixed pricing and scale (RH_BOSE_LAW_AT_PRESS_...): additivity  *)
(* on adding a linear model (_ADD_MODEL), monotonicity along the identity    *)
(* (_MONO_ID), invariance under redundant taps (_ADD_TAPS), and monotonicity *)
(* at the default weight 1 (_MONO_ONE).                                      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_law.ml, RH/rh_pressure_bose_basic.ml,       *)
(* RH/rh_pressure_bose_coeff.ml).                                            *)
(*  - A model (labels {ixunit}) is rh_bose_model r Ys rw Is a Am; its linear *)
(*    taps are rh_signal_lin r {ixunit} Ys Ys (Bm j)                         *)
(*    (rh_signal_var r {ixunit}); the case distinction on a sum of index     *)
(*    sets is ixcase.                                                        *)
(*  - The labels of TT are mapped to those of its product with a model by    *)
(*    the function (\l. ixpair l ixunit) from rh_bose_l TT into              *)
(*    ixprod (rh_bose_l TT) {ixunit}; the product of a weight w with the     *)
(*    unit weight is rh_bose_weight_prod k (ixprod Ls {ixunit}) ixfst ixsnd  *)
(*    ixinl ixinr w (ring_1 (rh_bose_weight_ring k {ixunit} Ys)).            *)
(*  - The laws at the pricing pr and the scale t are the hypothesis          *)
(*    rh_bose_law_at r k pr t. The default weight 1 is ring_1 of the weight  *)
(*    ring of the system, written with the explicit label and row sets       *)
(*    (rh_bose_weights k TT for TT).                                         *)
(*  - The typing is in the hypotheses: valid systems, FINITE sets of         *)
(*    labels, rows, taps and model rows, coefficients Am i y in the carrier  *)
(*    of r, signals in their rings, weights in their rings.                  *)
(*  - RH_BOSE_MODEL_ADD_TAPS holds without hypotheses;                       *)
(*    RH_BOSE_LAW_AT_PRESS_MONO_ID only needs the embedding by I (which maps *)
(*    the rows of TT into those of UU).                                      *)
(*  - Internal: RH_BOSE_API_... (projections of extended systems, renaming   *)
(*    of linear forms).                                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_law.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The conjuncts of rh_bose_law_at used here (as in                          *)
(* RH/rh_pressure_bose_yoneda.ml).                                           *)

let [_; RH_BOSE_API_COMAP_FIELD; RH_BOSE_API_PROD_FIELD;
     RH_BOSE_API_ADD_ROWS_FIELD; RH_BOSE_API_MONO_FIELD; _; _; _; _; _; _] =
  let th = fst(EQ_IMP_RULE(SPEC_ALL rh_bose_law_at)) in
  map (fun c -> GEN_ALL(DISCH_ALL c)) (CONJUNCTS(UNDISCH th));;

let RH_BOSE_API_FORALL_IXSUM = prove
 (`!X Y P. (!x. x IN ixsum X Y ==> P x) <=>
           (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_API_POLY_MUL = prove
 (`!(r:A ring) (s:V->bool). ring_mul (poly_ring r s) = poly_mul r`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let RH_BOSE_API_LIN_RENAME = prove
 (`!(r:A ring) (Ls:idx->bool) Xs Ys (a:idx->A) l.
        FINITE Ys /\ (!y. y IN Ys ==> a y IN ring_carrier r) /\ l IN Ls
        ==> rh_mv_rename r ixinr
              (rh_signal_lin r {ixunit} Ys Ys a (rh_signal_var r {ixunit})
                 ixunit) =
            rh_signal_lin r Ls (ixsum Xs Ys) Ys a
              (\y. rh_signal_var r Ls (ixinr y)) l`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_signal_lin; rh_signal_var; RESTRICTION; IN_SING] THEN
  SUBGOAL_THEN `ring_homomorphism (poly_ring (r:A ring) Ys,
                                   poly_ring r (ixsum (Xs:idx->bool) Ys))
                                  (rh_mv_rename r ixinr)` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_MV_RENAME_POLY_HOM THEN REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN Ys
                    ==> poly_mul (r:A ring) (poly_const r ((a:idx->A) y))
                          (poly_var r y) IN ring_carrier (poly_ring r Ys)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `poly_mul (r:A ring) (poly_const r ((a:idx->A) y)) (poly_var r y) =
                  ring_mul (poly_ring r Ys) (poly_const r (a y)) (poly_var r y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RH_BOSE_API_POLY_MUL];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[POLY_CONST; POLY_VAR]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[RH_BOSE_API_POLY_MUL] o
              MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SMT_TAC[POLY_CONST; POLY_VAR; RH_MV_RENAME_CONST; RH_MV_RENAME_VAR]);;

let RH_BOSE_API_PROD_X = prove
 (`!(r:A ring) TT UU.
        rh_bose_x (rh_bose_prod r TT UU) = ixsum (rh_bose_x TT) (rh_bose_x UU)`,
  REWRITE_TAC[rh_bose_prod; rh_bose_x]);;

let RH_BOSE_API_MODEL_X = prove
 (`!(r:A ring) Ys rw Is a Am. rh_bose_x (rh_bose_model r Ys rw Is a Am) = Ys`,
  REWRITE_TAC[rh_bose_model; rh_bose_x]);;

let RH_BOSE_API_PAIR_BIJ = prove
 (`!Ls. BIJ (\l. ixpair l ixunit) Ls (ixprod Ls {ixunit})`,
  REWRITE_TAC[BIJ; INJ; SURJ; IN_SING;
              TR_BASIC_IXPAIR; TR_BASIC_IN_IXPROD] THEN MESON_TAC[]);;

let RH_BOSE_API_ADD_TAPS_PROJ = prove
 (`!(TT:(A)rh_bose) J b z.
        rh_bose_l (rh_bose_add_taps TT J b z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_taps TT J b z) = rh_bose_x TT /\
        rh_bose_label (rh_bose_add_taps TT J b z) = rh_bose_label TT`,
  REWRITE_TAC[rh_bose_add_taps; rh_bose_l; rh_bose_x; rh_bose_label]);;

(* ------------------------------------------------------------------------- *)
(* Models.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_MODEL_ADD_TAPS = prove
 (`!(r:A ring) Ys rw Is a Am Js b Bm.
        rh_bose_add_taps (rh_bose_model r Ys rw Is a Am) Js b
          (\j. rh_signal_lin r {ixunit} Ys Ys (Bm j) (rh_signal_var r {ixunit})) =
        rh_bose_model r Ys rw (ixsum Is Js) (ixcase a b) (ixcase Am Bm)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_bose_add_taps; rh_bose_model; rh_bose_label; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap;
              injectivity "rh_bose"] THEN
  CONJ_TAC THEN ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_BOSE_PROD_MODEL = prove
 (`!(r:A ring) TT Ys rw Is a Am.
        rh_bose r TT /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r)
        ==> rh_bose_comap (rh_bose_prod r TT (rh_bose_model r Ys rw Is a Am))
              (rh_bose_l TT) (\l. ixpair l ixunit) =
            rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) Is a
              (\i. rh_signal_lin r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys) Ys
                     (Am i) (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_EXT o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_COMAP; TR_BASIC_IXPAIR_IN_IXPROD; RH_BOSE_ADD_TAPS;
     RH_BOSE_ADD_ROWS; RH_SIGNAL_LIN; rh_bose_signals; rh_bose_add_rows; rh_bose_l; rh_bose_label;
     rh_bose_x; RH_BOSE_MODEL; RH_BOSE_PROD];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[rh_bose_comap; rh_bose_prod; rh_bose_add_taps; rh_bose_add_rows; rh_bose_label;
    rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap; RH_BOSE_MODEL] THEN
  REWRITE_TAC[rh_bose_model; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i;
              rh_bose_loc; rh_bose_tap] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD_PAIR; RH_VIEW_REL_BOT;
     RH_VIEW_REL_IN; rh_bose_l];
    ASM_SIMP_TAC[RH_BOSE_API_FORALL_IXSUM; RESTRICTION; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  SIMP_TAC[RH_BOSE_API_FORALL_IXSUM; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE] THEN
  CONJ_TAC THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `l:idx` THEN
  REWRITE_TAC[rh_signal_comap; RESTRICTION] THEN
  ASM_CASES_TAC `(l:idx) IN rh_bose_l (TT:(A)rh_bose)` THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; IN_SING; TR_BASIC_IXPAIR] THEN
  TRY(ASM_SIMP_TAC[rh_signal_rename; rh_signal_lin; RESTRICTION] THEN NO_TAC) THEN
  SIMP_TAC[RH_SIGNAL_RENAME_APPLY; IN_SING] THEN
  MATCH_MP_TAC RH_BOSE_API_LIN_RENAME THEN ASM_SIMP_TAC[]);;

let RH_BOSE_COMAP_WEIGHT_ONE = prove
 (`!(k:B ring) Ls Xs Ys w.
        FINITE Xs /\ FINITE Ys /\
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_comap Ls (\l. ixpair l ixunit)
              (rh_bose_weight_prod k (ixprod Ls {ixunit}) ixfst ixsnd ixinl ixinr
                 w (ring_1 (rh_bose_weight_ring k {ixunit} Ys))) =
            rh_bose_weight_rename k Ls ixinl w`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_weight_comap; rh_bose_weight_prod; rh_bose_weight_rename;
              RH_BOSE_WEIGHT_RING; RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR; poly_1;
    RH_MV_RENAME_CONST; RING_1; POLY_MUL_RID; RH_MV_RENAME_POWERSERIES]);;

(* ------------------------------------------------------------------------- *)
(* The laws at a fixed pricing and scale.                                    *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_LAW_AT_PRESS_ADD_MODEL = prove
 (`!(r:A ring) (k:B ring) pr t TT Ys rw Is a Am w.
        rh_bose_law_at r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_press k
              (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) Is a
                 (\i. rh_signal_lin r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys)
                        Ys (Am i)
                        (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
              pr t (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            lib_ereal_add (rh_bose_press k TT pr t w)
              (rh_bose_press k (rh_bose_model r Ys rw Is a Am) pr t
                 (ring_1 (rh_bose_weight_ring k {ixunit} Ys)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_BOSE_API_COMAP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_BOSE_API_PROD_FIELD) THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_PROD_MODEL] THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `Ys:idx->bool`; `w:idx->(idx->num)->B`] RH_BOSE_COMAP_WEIGHT_ONE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GSYM rh_bose_weights];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[RH_BOSE_API_PAIR_BIJ; RH_BOSE_API_PROD_X; RH_BOSE_API_MODEL_X; TR_BASIC_FINITE_IXPROD;
    FINITE_SING; TR_BASIC_FINITE_IXSUM; rh_bose_weights; RH_BOSE_WEIGHT_PROD; RING_1;
    TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; RH_BOSE_MODEL; RH_BOSE_PROD]);;

let RH_BOSE_LAW_AT_PRESS_MONO_ID = prove
 (`!(r:A ring) (k:B ring) pr t TT UU w.
        rh_bose_law_at r k pr t /\
        rh_bose r TT /\ rh_bose r UU /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        rh_bose_embeds r TT UU I /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> lib_ereal_le (rh_bose_press k TT pr t w)
                         (rh_bose_press k UU pr t w)`,
  ASM_SMT_TAC[RH_BOSE_API_MONO_FIELD; RH_BOSE_WEIGHT_RENAME_ID; rh_bose_weights]);;

let RH_BOSE_LAW_AT_PRESS_ADD_TAPS = prove
 (`!(r:A ring) (k:B ring) pr t TT Js b z w.
        rh_bose_law_at r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Js /\
        (!j. j IN Js ==> z j IN ring_carrier (rh_bose_signals r TT)) /\
        (!j. j IN Js ==> rh_bose_taps r TT (z j) (b j)) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_press k (rh_bose_add_taps TT Js b z) pr t w =
            rh_bose_press k TT pr t w`,
  ASM_SMT_TAC[RH_BOSE_ADD_TAPS; LIB_EREAL_LE_ANTISYM; RH_BOSE_LAW_AT_PRESS_MONO_ID;
    RH_BOSE_API_ADD_TAPS_PROJ; rh_bose_weights; RH_BOSE_EMBEDS_ADD_TAPS;
    RH_BOSE_EMBEDS_DOT_ADD_TAPS; RH_BOSE_EMBEDS_REFL; RH_SIGNAL_RENAME_ID; rh_bose_signals]);;

let RH_BOSE_LAW_AT_PRESS_MONO_ONE = prove
 (`!(r:A ring) (k:B ring) pr t TT UU f.
        rh_bose_law_at r k pr t /\
        rh_bose r TT /\ rh_bose r UU /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        rh_bose_embeds r TT UU f
        ==> lib_ereal_le
              (rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)))
              (rh_bose_press k UU pr t (ring_1 (rh_bose_weights k UU)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`TT:(A)rh_bose`; `UU:(A)rh_bose`; `f:idx->idx`;
                              `ring_1 (rh_bose_weights (k:B ring) (TT:(A)rh_bose))`] o
              MATCH_MP RH_BOSE_API_MONO_FIELD) THEN
  ASM_REWRITE_TAC[RING_1] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[rh_bose_weights] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME; rh_bose_embeds]);;
