(* ========================================================================= *)
(* The universal increment (RH_BOSE_INCREMENT). If a system TT has taps for  *)
(* signals z at the row locations of a linear model and for the              *)
(* Am-combinations of z at its tap locations, adding new Bm-combinations of  *)
(* z as taps costs TT at most what the same addition costs the model         *)
(* (stated without subtraction: the model pressure is added on both sides).  *)
(* Proof: add the enlarged model in fresh rows, shift its rows by z, restore *)
(* the Am taps, pass to the lowest-degree face in the fresh rows.            *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_affine.ml,                                  *)
(* RH/rh_pressure_bose_substitute.ml, RH/rh_pressure_bose_api.ml,            *)
(* RH/rh_pressure_bose_yoneda.ml).                                           *)
(*  - RH_BOSE_INCREMENT is one of the conjuncts of rh_bose_law_at            *)
(*    (RH/rh_pressure_bose_law.ml), with the hypotheses rh_pricing r k pr    *)
(*    and &0 < t.                                                            *)
(*  - The model rh_bose_model r Ys rw Is a Am and its weight 1 are as in     *)
(*    RH/rh_pressure_bose_affine.ml; the Bm-combination of z at j is         *)
(*    rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys (Bm j) z, and in the  *)
(*    model it is                                                            *)
(*    rh_signal_lin r {ixunit} Ys Ys (Bm j) (rh_signal_var r {ixunit}).      *)
(*    The index sets Ys, Is, Js are FINITE sets of idx; Am, Bm, z have       *)
(*    values in their carriers.                                              *)
(*  - Internal: RH_BOSE_INCREMENT_SHIFT_LIN (the shift of a linear           *)
(*    combination of the fresh row variables); the three steps of the proof  *)
(*    (shift the fresh rows, restore the Am taps, pass to the face at zero   *)
(*    in the Bm taps) are RH_BOSE_INCREMENT_STEP1, _STEP2 and _STEP3, with   *)
(*    the systems between the steps written out.                             *)
(*    Helpers: RH_BOSE_INCREMENT_SIGNAL_INL, _WEIGHT_INL (renaming by ixinl  *)
(*    keeps signals and weights in their carriers), _ETA (the eta law of     *)
(*    the record; it stands in RH/rh_pressure_bose_defs.ml) and              *)
(*    _PRESS_FACE (the face law RH_BOSE_PRESS_FACE between two systems that  *)
(*    differ only in their taps; it stands in RH/rh_pressure_bose_face.ml).  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_affine.ml";;
needs "RH/rh_pressure_bose_substitute.ml";;
needs "RH/rh_pressure_bose_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_INCREMENT_SIGNAL_ADD_UNIV = prove
 (`!(r:A ring) (Ls:idx->bool) Xs.
        ring_add (rh_signal_ring r Ls (:idx)) = ring_add (rh_signal_ring r Ls Xs)`,
  REWRITE_TAC[RH_SIGNAL_RING]);;

let RH_BOSE_INCREMENT_SIGNAL_INL = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (Ys:idx->bool) z.
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_rename r Ls ixinl z IN
            ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))`,
  MATCH_ACCEPT_TAC RH_BOSE_REINDEX_SIGNAL_INL);;

let RH_BOSE_INCREMENT_WEIGHT_INL = prove
 (`!(k:B ring) (Ls:idx->bool) (Xs:idx->bool) (Ys:idx->bool) w.
        FINITE Xs /\ w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_rename k Ls ixinl w IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))`,
  MATCH_ACCEPT_TAC RH_BOSE_REINDEX_WEIGHT_INL);;

let RH_BOSE_INCREMENT_SHIFT_LIN = prove
 (`!(r:A ring) Ls Xs Ys z c.
        FINITE Ys /\ (!y. y IN Ys ==> c y IN ring_carrier r) /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs))
        ==> rh_signal_shift r Ls z
              (rh_signal_lin r Ls (ixsum Xs Ys) Ys c
                 (\y. rh_signal_var r Ls (ixinr y))) =
            ring_add (rh_signal_ring r Ls (ixsum Xs Ys))
              (rh_signal_lin r Ls (ixsum Xs Ys) Ys c
                 (\y. rh_signal_var r Ls (ixinr y)))
              (rh_signal_rename r Ls ixinl (rh_signal_lin r Ls Xs Ys c z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN Ys
        ==> rh_signal_var (r:A ring) Ls (ixinr y) IN
            ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys)) /\
            rh_signal_c r Ls (\l. (c:idx->A) y) IN
            ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys)) /\
            rh_signal_c r Ls (\l. c y) IN ring_carrier (rh_signal_ring r Ls Xs) /\
            rh_signal_rename r Ls ixinl ((z:idx->idx->(idx->num)->A) y) IN
            ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; RH_BOSE_SIGNAL_C_IN;
      RH_BOSE_INCREMENT_SIGNAL_INL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_SIGNAL_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`;
                 `ixsum (Xs:idx->bool) Ys`; `ixinl`] RH_SIGNAL_RENAME) THEN
  REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_SIGNAL_LIN_SUM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
   `ring_homomorphism
      (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) Ys),
       rh_signal_ring r Ls (ixsum Xs Ys)) (rh_signal_shift r Ls z)`)) o
    lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
   `ring_homomorphism
      (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool),
       rh_signal_ring r Ls (ixsum Xs Ys)) (rh_signal_rename r Ls ixinl)`)) o
    rand o rand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM; RING_MUL; RH_BOSE_INCREMENT_SIGNAL_INL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism
      (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) Ys),
       rh_signal_ring r Ls (ixsum Xs Ys)) (rh_signal_shift r Ls z)`)) THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism
      (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool),
       rh_signal_ring r Ls (ixsum Xs Ys)) (rh_signal_rename r Ls ixinl)`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`; `Ys:idx->bool`;
                 `z:idx->idx->(idx->num)->A`; `ixinr y:idx`] RH_SIGNAL_SHIFT_VAR) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_SIGNAL_RENAME_C] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[rh_signal_shift_var; TR_BASIC_IXCASE;
              ISPECL [`r:A ring`; `Ls:idx->bool`; `ixsum (Xs:idx->bool) Ys`]
                RH_BOSE_INCREMENT_SIGNAL_ADD_UNIV] THEN
  MATCH_MP_TAC RING_ADD_LDISTRIB THEN ASM_SIMP_TAC[]);;

let RH_BOSE_INCREMENT_SHIFT_PROJ = prove
 (`!(r:A ring) TT z.
        rh_bose_label (rh_bose_shift r TT z) = rh_bose_label TT /\
        rh_bose_l (rh_bose_shift r TT z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_shift r TT z) = rh_bose_x TT /\
        rh_bose_row (rh_bose_shift r TT z) = rh_bose_row TT /\
        rh_bose_i (rh_bose_shift r TT z) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_shift r TT z) = rh_bose_loc TT /\
        rh_bose_tap (rh_bose_shift r TT z) =
          RESTRICTION (rh_bose_i TT)
            (\i. rh_signal_shift r (rh_bose_l TT) z (rh_bose_tap TT i))`,
  REWRITE_TAC[rh_bose_shift; rh_bose_label; rh_bose_l; rh_bose_x; rh_bose_row;
              rh_bose_i; rh_bose_loc; rh_bose_tap]);;

let RH_BOSE_INCREMENT_ADD_ROWS_PROJ = prove
 (`!(r:A ring) TT Ys rw.
        rh_bose_label (rh_bose_add_rows r TT Ys rw) = rh_bose_label TT /\
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys /\
        rh_bose_row (rh_bose_add_rows r TT Ys rw) =
          RESTRICTION (ixsum (rh_bose_x TT) Ys) (ixcase (rh_bose_row TT) rw) /\
        rh_bose_i (rh_bose_add_rows r TT Ys rw) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_add_rows r TT Ys rw) = rh_bose_loc TT /\
        rh_bose_tap (rh_bose_add_rows r TT Ys rw) =
          RESTRICTION (rh_bose_i TT)
            (\i. rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_tap TT i))`,
  REWRITE_TAC[rh_bose_add_rows; rh_bose_label; rh_bose_l; rh_bose_x; rh_bose_row;
              rh_bose_i; rh_bose_loc; rh_bose_tap]);;

let RH_BOSE_INCREMENT_FORALL_IXSUM = prove
 (`!X Y (P:idx->bool).
        (!i. i IN ixsum X Y ==> P i) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_INCREMENT_SHIFTED = prove
 (`!(r:A ring) TT Ys rw J b q z.
        rh_bose r TT /\ FINITE J /\
        (!j. j IN J
             ==> q j IN ring_carrier
                   (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))) /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose r (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b q) /\
            rh_bose r
              (rh_bose_shift r (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b q) z) /\
            rh_bose_embeds r TT
              (rh_bose_shift r (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b q) z)
              ixinl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN_REWRITE_RULE I [rh_bose] (ASSUME `rh_bose (r:A ring) (TT:(A)rh_bose)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_ADD_TAPS THEN
    ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; rh_bose_signals; RH_BOSE_INCREMENT_ADD_ROWS_PROJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring)
      (rh_bose_shift r (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b q) z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_SHIFT; RH_BOSE_AFFINE_ADD_TAPS_PROJ; RH_BOSE_INCREMENT_ADD_ROWS_PROJ;
      rh_bose_signals];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_embeds; RH_BOSE_INCREMENT_SHIFT_PROJ; RH_BOSE_AFFINE_ADD_TAPS_PROJ;
    RH_BOSE_INCREMENT_ADD_ROWS_PROJ; RH_VIEW_LE_REFL; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXSUM_INJ;
    RESTRICTION; TR_BASIC_IXCASE] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `rh_bose_shift (r:A ring)
       (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b q) z`;
    `ixinl i:idx`] RH_BOSE_TAPS_TAP_RULE) THEN
  ASM_SIMP_TAC[RH_BOSE_INCREMENT_SHIFT_PROJ; RH_BOSE_AFFINE_ADD_TAPS_PROJ;
    RH_BOSE_INCREMENT_ADD_ROWS_PROJ; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RH_SIGNAL_SHIFT_RENAME THEN
  MAP_EVERY EXISTS_TAC [`rh_bose_x (TT:(A)rh_bose)`; `Ys:idx->bool`] THEN
  ASM_SIMP_TAC[GSYM rh_bose_signals]);;

let RH_BOSE_INCREMENT_ROWS_TAPS = prove
 (`!(r:A ring) TT Ys rw J b q.
        rh_bose r TT /\ FINITE J /\
        (!j. j IN J
             ==> q j IN ring_carrier
                   (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys)))
        ==> rh_bose_embeds r TT
              (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b q) ixinl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SMT_TAC[RH_BOSE_EMBEDS_TRANS; I_O_ID; RH_BOSE_EMBEDS_ADD_ROWS;
    RH_BOSE_EMBEDS_ADD_TAPS; RH_BOSE_ADD_ROWS; rh_bose_signals; RH_BOSE_INCREMENT_ADD_ROWS_PROJ]);;

let RH_BOSE_INCREMENT_STEP1 = prove
 (`!(r:A ring) (k:B ring) pr t TT Ys rw Is a Js b Am Bm z w.
        rh_pricing r k pr /\ &0 < t /\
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
        ==> lib_ereal_le (rh_bose_press k (rh_bose_shift (r:A ring) (rh_bose_add_taps (rh_bose_add_rows (r:A ring) (TT:(A)rh_bose) (Ys:idx->bool)
   (rw:idx->real^(2,1)finite_sum)) (ixsum (Is:idx->bool) (Js:idx->bool))
   (ixcase (a:idx->real^(2,1)finite_sum) (b:idx->real^(2,1)finite_sum)) (\i. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
       (ixsum (rh_bose_x TT) (Ys:idx->bool)) Ys
       (ixcase (Am:idx->idx->A) (Bm:idx->idx->A) i)
       (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))) (z:idx->idx->(idx->num)->A)) pr t (rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
   (w:idx->(idx->num)->B)))
                         (rh_bose_press k (rh_bose_add_taps (rh_bose_add_rows (r:A ring) (TT:(A)rh_bose) (Ys:idx->bool)
   (rw:idx->real^(2,1)finite_sum)) (ixsum (Is:idx->bool) (Js:idx->bool))
   (ixcase (a:idx->real^(2,1)finite_sum) (b:idx->real^(2,1)finite_sum)) (\i. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
       (ixsum (rh_bose_x TT) (Ys:idx->bool)) Ys
       (ixcase (Am:idx->idx->A) (Bm:idx->idx->A) i)
       (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))) pr t (rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
   (w:idx->(idx->num)->B)))`,
  REPEAT STRIP_TAC THEN
  W(fun (_,g) -> MP_TAC(INST
     [rand(rator(rator(rator(rand g)))),`TT:(A)rh_bose`;
      `rh_bose_x (TT:(A)rh_bose)`,`Xs:idx->bool`] (SPEC_ALL RH_BOSE_SHIFT_LE_INDEPENDENT))) THEN
  REWRITE_TAC[RH_BOSE_AFFINE_ADD_TAPS_PROJ; RH_BOSE_INCREMENT_ADD_ROWS_PROJ] THEN
  ASM_SMT_TAC[rh_bose_signals; rh_bose_weights; RH_BOSE_ADD_TAPS; RH_BOSE_ADD_ROWS;
    TR_BASIC_FINITE_IXSUM;
    RH_BOSE_INCREMENT_ADD_ROWS_PROJ; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
    RH_BOSE_INCREMENT_ROWS_TAPS; RH_BOSE_EMBEDS_TAPS; RH_SIGNAL_LIN]);;

let RH_BOSE_INCREMENT_STEP2 = prove
 (`!(r:A ring) (k:B ring) pr t TT Ys rw Is a Js b Am Bm z w.
        rh_pricing r k pr /\ &0 < t /\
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
        ==> lib_ereal_le (rh_bose_press k (rh_bose_add_taps (rh_bose_add_taps (rh_bose_add_rows (r:A ring) (TT:(A)rh_bose) (Ys:idx->bool)
   (rw:idx->real^(2,1)finite_sum)) (Js:idx->bool)
   (b:idx->real^(2,1)finite_sum) (\j. ring_add (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                 (ixsum (rh_bose_x TT) (Ys:idx->bool)))
       (rh_signal_lin r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys) Ys
          ((Bm:idx->idx->A) j)
          (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))
       (rh_signal_rename r (rh_bose_l TT) ixinl
          (rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys (Bm j)
             (z:idx->idx->(idx->num)->A))))) (Is:idx->bool)
   (a:idx->real^(2,1)finite_sum) (\i. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
       (ixsum (rh_bose_x TT) (Ys:idx->bool)) Ys ((Am:idx->idx->A) i)
       (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))) pr t (rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
   (w:idx->(idx->num)->B)))
                         (rh_bose_press k (rh_bose_shift (r:A ring) (rh_bose_add_taps (rh_bose_add_rows (r:A ring) (TT:(A)rh_bose) (Ys:idx->bool)
   (rw:idx->real^(2,1)finite_sum)) (ixsum (Is:idx->bool) (Js:idx->bool))
   (ixcase (a:idx->real^(2,1)finite_sum) (b:idx->real^(2,1)finite_sum)) (\i. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
       (ixsum (rh_bose_x TT) (Ys:idx->bool)) Ys
       (ixcase (Am:idx->idx->A) (Bm:idx->idx->A) i)
       (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))) (z:idx->idx->(idx->num)->A)) pr t (rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
   (w:idx->(idx->num)->B)))`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals; rh_bose_weights]) THEN
  W(MP_TAC o PART_MATCH (rand o lhand o rand o rand) RH_BOSE_INCREMENT_SHIFTED o
    rand o rator o rator o rator o rand o snd) THEN
  ASM_SIMP_TAC[rh_bose_signals; TR_BASIC_FINITE_IXSUM; RH_SIGNAL_LIN] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_PRESS_MONO_SAME_ROWS THEN EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_AFFINE_ADD_TAPS_PROJ; RH_BOSE_INCREMENT_ADD_ROWS_PROJ;
    RH_BOSE_INCREMENT_SHIFT_PROJ; TR_BASIC_FINITE_IXSUM; RH_BOSE_INCREMENT_WEIGHT_INL] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ADD_TAPS; rh_bose_signals; RH_BOSE_AFFINE_ADD_TAPS_PROJ;
     RH_BOSE_INCREMENT_ADD_ROWS_PROJ; RH_SIGNAL_LIN; RH_BOSE_ADD_ROWS;
     RING_ADD; RH_BOSE_INCREMENT_SIGNAL_INL];
    DISCH_TAC] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_ID THEN ASM_SIMP_TAC[RH_BOSE_AFFINE_ADD_TAPS_PROJ;
    RH_BOSE_INCREMENT_ADD_ROWS_PROJ; RH_BOSE_INCREMENT_SHIFT_PROJ; RH_VIEW_LE_REFL;
    RH_BOSE_INCREMENT_FORALL_IXSUM; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_embeds];
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`r:A ring`; rand(rator(rator w)); `ixinr (ixinr j):idx`]
      RH_BOSE_TAPS_TAP_RULE)) THEN
    ASM_SIMP_TAC[RH_BOSE_AFFINE_ADD_TAPS_PROJ; RH_BOSE_INCREMENT_ADD_ROWS_PROJ;
      RH_BOSE_INCREMENT_SHIFT_PROJ; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
      RH_BOSE_INCREMENT_SHIFT_LIN];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[RH_BOSE_TAPS_SUB]
     `!y. rh_bose r TT /\
          rh_bose_taps r TT (ring_add (rh_bose_signals r TT) x y) a /\
          rh_bose_taps r TT y a /\
          ring_sub (rh_bose_signals r TT) (ring_add (rh_bose_signals r TT) x y) y = x
          ==> rh_bose_taps (r:A ring) TT x a`) THEN
    EXISTS_TAC `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
                  (rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys ((Am:idx->idx->A) i) z)` THEN
    ASM_REWRITE_TAC[rh_bose_signals; RH_BOSE_AFFINE_ADD_TAPS_PROJ;
                    RH_BOSE_INCREMENT_ADD_ROWS_PROJ; RH_BOSE_INCREMENT_SHIFT_PROJ] THEN
    REPEAT CONJ_TAC THENL
     [W(fun (_,w) -> MP_TAC(ISPECL [`r:A ring`; rand(rator(rator w)); `ixinr (ixinl i):idx`]
        RH_BOSE_TAPS_TAP_RULE)) THEN
      ASM_SIMP_TAC[RH_BOSE_AFFINE_ADD_TAPS_PROJ; RH_BOSE_INCREMENT_ADD_ROWS_PROJ;
        RH_BOSE_INCREMENT_SHIFT_PROJ; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
        RH_BOSE_INCREMENT_SHIFT_LIN];
      MATCH_MP_TAC RH_BOSE_EMBEDS_TAPS THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(RING_RULE `(x:C) IN ring_carrier r /\ y IN ring_carrier r
                              ==> ring_sub r (ring_add r x y) y = x`) THEN
      SIMP_TAC[RH_SIGNAL_LIN; RH_BOSE_INCREMENT_SIGNAL_INL]]]);;

(* The face law between two systems that differ only in their taps.          *)

let RH_BOSE_INCREMENT_STEP3 = prove
 (`!(r:A ring) (k:B ring) pr t TT Ys rw Is a Js b Am Bm z w.
        rh_pricing r k pr /\ &0 < t /\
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
        ==> lib_ereal_le (rh_bose_press k (rh_bose_add_taps (rh_bose_add_rows (r:A ring) (rh_bose_add_taps (TT:(A)rh_bose) (Js:idx->bool) (b:idx->real^(2,1)finite_sum)
   (\j. rh_signal_lin (r:A ring) (rh_bose_l TT) (rh_bose_x TT) (Ys:idx->bool)
          ((Bm:idx->idx->A) j) (z:idx->idx->(idx->num)->A))) (Ys:idx->bool)
   (rw:idx->real^(2,1)finite_sum)) (Is:idx->bool)
   (a:idx->real^(2,1)finite_sum) (\i. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
       (ixsum (rh_bose_x TT) (Ys:idx->bool)) Ys ((Am:idx->idx->A) i)
       (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))) pr t (rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
   (w:idx->(idx->num)->B)))
                         (rh_bose_press k (rh_bose_add_taps (rh_bose_add_taps (rh_bose_add_rows (r:A ring) (TT:(A)rh_bose) (Ys:idx->bool)
   (rw:idx->real^(2,1)finite_sum)) (Js:idx->bool)
   (b:idx->real^(2,1)finite_sum) (\j. ring_add (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                 (ixsum (rh_bose_x TT) (Ys:idx->bool)))
       (rh_signal_lin r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys) Ys
          ((Bm:idx->idx->A) j)
          (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))
       (rh_signal_rename r (rh_bose_l TT) ixinl
          (rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys (Bm j)
             (z:idx->idx->(idx->num)->A))))) (Is:idx->bool)
   (a:idx->real^(2,1)finite_sum) (\i. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
       (ixsum (rh_bose_x TT) (Ys:idx->bool)) Ys ((Am:idx->idx->A) i)
       (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))) pr t (rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
   (w:idx->(idx->num)->B)))`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals; rh_bose_weights]) THEN
  MP_TAC(GEN_REWRITE_RULE I [rh_bose] (ASSUME `rh_bose (r:A ring) (TT:(A)rh_bose)`)) THEN
  REWRITE_TAC[rh_bose_signals] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_INCREMENT_PRESS_FACE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `ixcase (\x:idx. &0:real) (\y:idx. &1)`;
    `ixcase (ixcase (\i:idx. &0:real) (\j:idx. &0)) (\i:idx. &1)`] THEN
  ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_AFFINE_ADD_TAPS_PROJ;
    RH_BOSE_INCREMENT_ADD_ROWS_PROJ; TR_BASIC_FINITE_IXSUM; RH_BOSE_INCREMENT_WEIGHT_INL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ADD_TAPS; rh_bose_signals; RH_BOSE_AFFINE_ADD_TAPS_PROJ;
     RH_BOSE_INCREMENT_ADD_ROWS_PROJ; RH_SIGNAL_LIN; RH_BOSE_ADD_ROWS;
     RING_ADD; RH_BOSE_INCREMENT_SIGNAL_INL];
    ASM_SMT_TAC[RH_BOSE_ADD_TAPS; rh_bose_signals; RH_BOSE_AFFINE_ADD_TAPS_PROJ;
     RH_BOSE_INCREMENT_ADD_ROWS_PROJ; RH_SIGNAL_LIN;
     RH_BOSE_ADD_ROWS];
    REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE] THENL
     [ASM_SMT_TAC[RH_BOSE_FACE_RENAME; TR_BASIC_IXCASE];
      ASM_SIMP_TAC[RH_BOSE_AFFINE_SERIES_ADD; RH_SIGNAL_LIN; RH_BOSE_INCREMENT_SIGNAL_INL] THEN
      MATCH_MP_TAC(MESON[RH_BOSE_IS_FACE_ADD; POLY_ADD_LZERO; RH_BOSE_IS_FACE_ZERO_LOWER;
                         REAL_LT_01]
       `ring_powerseries k FF /\ ring_powerseries k HH /\
        rh_bose_is_face k w (&1) FF FF /\ rh_bose_is_face k w (&0) HH HH
        ==> rh_bose_is_face (k:B ring) (w:idx->real) (&0)
              (poly_add k (FF:(idx->num)->B) HH) HH`) THEN
      ASM_SIMP_TAC[RH_BOSE_FACE_LIN; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE] THEN
      ASM_SMT_TAC[RH_BOSE_AFFINE_SERIES_POWERSERIES; RH_SIGNAL_LIN; RH_BOSE_INCREMENT_SIGNAL_INL;
        RH_BOSE_FACE_RENAME; TR_BASIC_IXCASE];
      ASM_SIMP_TAC[RH_BOSE_FACE_LIN; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]];
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[rh_bose_weight_rename; RESTRICTION] THEN
    MATCH_MP_TAC RH_BOSE_IS_FACE_RENAME_ZERO THEN
    EXISTS_TAC `rh_bose_x (TT:(A)rh_bose)` THEN
    ASM_REWRITE_TAC[TR_BASIC_IXCASE] THEN
    UNDISCH_TAC
     `(w:idx->(idx->num)->B) IN
      ring_carrier (rh_bose_weight_ring k (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT))` THEN
    ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM]]);;

let RH_BOSE_INCREMENT = prove
 (`!(r:A ring) (k:B ring) pr t TT Ys rw Is a Js b Am Bm z w.
        rh_pricing r k pr /\ &0 < t /\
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
                    (ring_1 (rh_bose_weight_ring k {ixunit} Ys))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_BOSE_MODEL_ADD_TAPS] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_BOSE_ADD_MODEL_EQ o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_IN_IXSUM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXCASE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_BOSE_ADD_MODEL_EQ o rand o rator o snd) THEN
  REWRITE_TAC[RH_BOSE_AFFINE_ADD_TAPS_PROJ; rh_bose_weights] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM rh_bose_weights; RH_BOSE_ADD_TAPS; rh_bose_signals; RH_SIGNAL_LIN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPEC_ALL RH_BOSE_INCREMENT_STEP3) THEN MP_TAC(SPEC_ALL RH_BOSE_INCREMENT_STEP2) THEN
  MP_TAC(SPEC_ALL RH_BOSE_INCREMENT_STEP1) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[LIB_EREAL_LE_TRANS]);;
