(* ========================================================================= *)
(* Face applications to models. Adding a linear model in fresh rows adds its *)
(* pressure (RH_BOSE_ADD_MODEL_EQ); adding taps affine in fresh rows costs   *)
(* at least the pressure of the model of their linear parts (highest-degree  *)
(* face; RH_BOSE_AFFINE_LOWER). Model pressures are invariant under          *)
(* translating every pair (spatially by the sector calculus, in intercepts   *)
(* by agreement of scores on the support; RH_BOSE_MODEL_TRANSLATE).          *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_products.ml, RH/rh_pressure_bose_face.ml,   *)
(* RH/rh_pressure_bose_api.ml).                                              *)
(*  - RH_BOSE_AFFINE_LOWER and RH_BOSE_MODEL_TRANSLATE are two of the        *)
(*    conjuncts of rh_bose_law_at (RH/rh_pressure_bose_law.ml), and          *)
(*    RH_BOSE_ADD_MODEL_EQ has the form of RH_BOSE_LAW_AT_PRESS_ADD_MODEL,   *)
(*    with the hypothesis rh_pricing r k pr; there is no positivity          *)
(*    hypothesis on t. The graded law is not a hypothesis: the theorem       *)
(*    RH_GRADED_LAW (RH/rh_pressure_sector_proof.ml) is cited at the field   *)
(*    type B where the laws are used.                                        *)
(*  - A model (labels {ixunit}, weight 1) is rh_bose_model r Ys rw Is a Am   *)
(*    at ring_1 (rh_bose_weight_ring k {ixunit} Ys); the row set Ys and the  *)
(*    tap set Is are FINITE sets of idx; the coefficients Am i y and the     *)
(*    signals z i have values in their carriers.                             *)
(*  - Internal: RH_BOSE_AFFINE_MODEL_SUPPORT (row and tap degrees have the   *)
(*    same total on the support of the entries, by the face of weight 1);    *)
(*    the translation of the scores is used through                          *)
(*    RH_BOSE_AFFINE_MODEL_COPY (RH_BOSE_PRESS_LE_COPY for two models with   *)
(*    the same sites) and RH_BOSE_AFFINE_SUM_SHIFT; the spatial translation  *)
(*    is RH_BOSE_AFFINE_MODEL_SPATIAL (the translate law of rh_graded_laws   *)
(*    on the table, matched by its reindex law). The affine bound uses the   *)
(*    face principle on added taps, RH_BOSE_AFFINE_FACE_TAPS.                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_products.ml";;
needs "RH/rh_pressure_bose_face.ml";;
needs "RH/rh_pressure_bose_api.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Adding a linear model, and the affine lower bound.                        *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_AFFINE_ADD_TAPS_PROJ = prove
 (`!(TT:(A)rh_bose) J b z.
        rh_bose_label (rh_bose_add_taps TT J b z) = rh_bose_label TT /\
        rh_bose_l (rh_bose_add_taps TT J b z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_taps TT J b z) = rh_bose_x TT /\
        rh_bose_row (rh_bose_add_taps TT J b z) = rh_bose_row TT /\
        rh_bose_i (rh_bose_add_taps TT J b z) = ixsum (rh_bose_i TT) J /\
        rh_bose_loc (rh_bose_add_taps TT J b z) =
          RESTRICTION (ixsum (rh_bose_i TT) J) (ixcase (rh_bose_loc TT) b) /\
        rh_bose_tap (rh_bose_add_taps TT J b z) =
          RESTRICTION (ixsum (rh_bose_i TT) J) (ixcase (rh_bose_tap TT) z)`,
  REWRITE_TAC[rh_bose_add_taps; rh_bose_label; rh_bose_l; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap]);;

let RH_BOSE_AFFINE_RETAP = prove
 (`!(TT:(A)rh_bose) J b z z'.
        RhBose (rh_bose_label (rh_bose_add_taps TT J b z))
               (rh_bose_x (rh_bose_add_taps TT J b z))
               (rh_bose_row (rh_bose_add_taps TT J b z))
               (rh_bose_i (rh_bose_add_taps TT J b z))
               (rh_bose_loc (rh_bose_add_taps TT J b z))
               (RESTRICTION (rh_bose_i (rh_bose_add_taps TT J b z))
                  (rh_bose_tap (rh_bose_add_taps TT J b z'))) =
        rh_bose_add_taps TT J b z'`,
  ASM_SIMP_TAC[RH_BOSE_AFFINE_ADD_TAPS_PROJ; RESTRICTION_IDEMP; rh_bose_add_taps]);;

let RH_BOSE_AFFINE_SERIES_POWERSERIES = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) (Xs:X->bool) l z.
        rh_pricing r k pr /\ l IN Ls /\
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> ring_powerseries k (rh_bose_series pr l z)`,
  MESON_TAC[RH_BOSE_GATES_SERIES_IN]);;

let RH_BOSE_AFFINE_SERIES_ADD = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) (Xs:X->bool) l p q.
        rh_pricing r k pr /\ l IN Ls /\
        p IN ring_carrier (rh_signal_ring r Ls Xs) /\
        q IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_bose_series pr l (ring_add (rh_signal_ring r Ls Xs) p q) =
            poly_add k (rh_bose_series pr l p) (rh_bose_series pr l q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_SIGNAL_RING; IN_ELIM_THM; POLY_RING_CLAUSES; ring_polynomial;
              ring_powerseries] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_series; RESTRICTION; poly_add; FUN_EQ_THM; o_THM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; rh_pricing]);;

let RH_BOSE_AFFINE_FACE_TAPS = prove
 (`!(r:A ring) (k:B ring) pr t TT J b z z' (w:idx->real) c u.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE J /\
        (!j. j IN J ==> z j IN ring_carrier (rh_bose_signals r TT) /\
                        z' j IN ring_carrier (rh_bose_signals r TT)) /\
        u IN ring_carrier (rh_bose_weights k TT) /\
        (!l i. l IN rh_bose_l TT /\ i IN rh_bose_i TT
               ==> rh_bose_is_face k w (c (ixinl i))
                     (rh_bose_series pr l (rh_bose_tap TT i))
                     (rh_bose_series pr l (rh_bose_tap TT i))) /\
        (!l j. l IN rh_bose_l TT /\ j IN J
               ==> rh_bose_is_face k w (c (ixinr j))
                     (rh_bose_series pr l (z j))
                     (rh_bose_series pr l (z' j))) /\
        (!l. l IN rh_bose_l TT ==> rh_bose_is_face k w (&0) (u l) (u l))
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_add_taps TT J b z') pr t u)
              (rh_bose_press k (rh_bose_add_taps TT J b z) pr t u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `rh_bose_add_taps (TT:(A)rh_bose) J b z`;
    `pr:pricing`; `t:real`; `w:idx->real`; `c:idx->real`;
    `rh_bose_tap (rh_bose_add_taps (TT:(A)rh_bose) J b z')`;
    `u:idx->(idx->num)->B`; `u:idx->(idx->num)->B`] RH_BOSE_PRESS_FACE) THEN
  REWRITE_TAC[RH_BOSE_AFFINE_RETAP] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(GEN_REWRITE_RULE I [rh_bose] (ASSUME `rh_bose (r:A ring) (TT:(A)rh_bose)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_add_taps TT J b z)` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_ADD_TAPS THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[rh_bose_signals; rh_bose_weights; RH_BOSE_AFFINE_ADD_TAPS_PROJ] THEN
  ASM_SMT_TAC[rh_bose_signals; rh_bose_weights; RESTRICTION;
    TR_BASIC_IXCASE; TR_BASIC_IN_IXSUM]);;

let RH_BOSE_AFFINE_ADD_ROWS_PROJ = prove
 (`!(r:A ring) TT Ys rw.
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys /\
        rh_bose_i (rh_bose_add_rows r TT Ys rw) = rh_bose_i TT /\
        rh_bose_tap (rh_bose_add_rows r TT Ys rw) =
          RESTRICTION (rh_bose_i TT)
            (\i. rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_tap TT i))`,
  REWRITE_TAC[rh_bose_add_rows; rh_bose_l; rh_bose_x; rh_bose_label; rh_bose_i;
              rh_bose_tap]);;

let RH_BOSE_ADD_MODEL_EQ = prove
 (`!(r:A ring) (k:B ring) pr t TT Ys rw Is a Am w.
        rh_pricing r k pr /\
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
  ASM_SIMP_TAC[GSYM RH_BOSE_PROD_MODEL] THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_bose_l (TT:(A)rh_bose)`;
                 `rh_bose_x (TT:(A)rh_bose)`;
                 `Ys:idx->bool`; `w:idx->(idx->num)->B`] RH_BOSE_COMAP_WEIGHT_ONE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM rh_bose_weights];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_PRESS_COMAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_API_PAIR_BIJ; RH_BOSE_API_PROD_X; RH_BOSE_API_MODEL_X;
      TR_BASIC_FINITE_IXPROD; FINITE_SING; TR_BASIC_FINITE_IXSUM; rh_bose_weights;
      RH_BOSE_WEIGHT_PROD; RING_1; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR;
        RH_BOSE_MODEL; RH_BOSE_PROD];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_PRESS_PROD; FINITE_SING; RH_BOSE_API_MODEL_X; rh_bose_weights; RING_1;
    RH_BOSE_MODEL]);;

let RH_BOSE_AFFINE_LOWER = prove
 (`!(r:A ring) (k:B ring) pr t TT Ys rw Is a Am z w.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!i. i IN Is ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> lib_ereal_le
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (rh_bose_press k (rh_bose_model r Ys rw Is a Am) pr t
                    (ring_1 (rh_bose_weight_ring k {ixunit} Ys))))
              (rh_bose_press k
                 (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) Is a
                    (\i. ring_add
                           (rh_signal_ring r (rh_bose_l TT)
                              (ixsum (rh_bose_x TT) Ys))
                           (rh_signal_lin r (rh_bose_l TT)
                              (ixsum (rh_bose_x TT) Ys) Ys (Am i)
                              (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))
                           (rh_signal_rename r (rh_bose_l TT) ixinl (z i))))
                 pr t (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_ADD_MODEL_EQ] THEN
  MP_TAC(GEN_REWRITE_RULE I [rh_bose] (ASSUME `rh_bose (r:A ring) (TT:(A)rh_bose)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN Is
        ==> rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
              ((z:idx->idx->(idx->num)->A) i) IN
            ring_carrier (rh_signal_ring r (rh_bose_l TT)
                            (ixsum (rh_bose_x TT) Ys))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                  (rh_bose_x TT)` THEN
    ASM_SIMP_TAC[GSYM rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_AFFINE_FACE_TAPS THEN
  EXISTS_TAC `r:A ring` THEN
  EXISTS_TAC `ixcase (\x:idx. &0) (\y:idx. -- &1)` THEN
  EXISTS_TAC `ixcase (\i:idx. &0) (\j:idx. -- &1)` THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; RH_BOSE_AFFINE_ADD_ROWS_PROJ; TR_BASIC_FINITE_IXSUM;
    TR_BASIC_IXCASE; rh_bose_signals; rh_bose_weights] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_SIGNAL_LIN; RING_ADD];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_bose_weight_ring (k:B ring) (rh_bose_l (TT:(A)rh_bose))
                  (rh_bose_x TT)` THEN
    ASM_SMT_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ASM_SMT_TAC[RESTRICTION; RH_BOSE_FACE_RENAME; rh_bose_signals; TR_BASIC_IXCASE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_BOSE_AFFINE_SERIES_ADD; RH_SIGNAL_LIN] THEN
    MATCH_MP_TAC(MESON[RH_BOSE_IS_FACE_ADD; POLY_ADD_RZERO]
     `ring_powerseries (k:B ring) FF /\ ring_powerseries k HH /\
      rh_bose_is_face k (w:idx->real) c FF FF /\
      rh_bose_is_face k w c HH (poly_0 k)
      ==> rh_bose_is_face k w c (poly_add k FF HH) FF`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_AFFINE_SERIES_POWERSERIES; RH_SIGNAL_LIN];
      ASM_SMT_TAC[RH_BOSE_AFFINE_SERIES_POWERSERIES];
      ASM_SIMP_TAC[RH_BOSE_FACE_LIN; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
      MATCH_MP_TAC(MESON[RH_BOSE_IS_FACE_ZERO_LOWER; REAL_ARITH `-- &1 < &0`]
       `rh_bose_is_face (k:B ring) (w:idx->real) (&0) FF FF
        ==> rh_bose_is_face k w (-- &1) FF (poly_0 k)`) THEN
      ASM_SMT_TAC[RH_BOSE_FACE_RENAME; rh_bose_signals; TR_BASIC_IXCASE]];
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[rh_bose_weight_rename; RESTRICTION] THEN
    ASM_SMT_TAC[RH_BOSE_IS_FACE_RENAME_ZERO; TR_BASIC_IXCASE; rh_bose_weights;
      RH_BOSE_WEIGHT_RING_APPLY]]);;

(* ------------------------------------------------------------------------- *)
(* Model translation.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_AFFINE_MODEL_PROJ = prove
 (`!(r:A ring) Ys rw Is a Am.
        rh_bose_label (rh_bose_model r Ys rw Is a Am) = rh_view_bot {ixunit} /\
        rh_bose_l (rh_bose_model r Ys rw Is a Am) = {ixunit} /\
        rh_bose_x (rh_bose_model r Ys rw Is a Am) = Ys /\
        rh_bose_row (rh_bose_model r Ys rw Is a Am) = RESTRICTION Ys rw /\
        rh_bose_i (rh_bose_model r Ys rw Is a Am) = Is /\
        rh_bose_loc (rh_bose_model r Ys rw Is a Am) = RESTRICTION Is a /\
        rh_bose_tap (rh_bose_model r Ys rw Is a Am) =
          RESTRICTION Is
            (\i. rh_signal_lin r {ixunit} Ys Ys (Am i) (rh_signal_var r {ixunit}))`,
  REWRITE_TAC[rh_bose_model; rh_bose_label; rh_bose_x; rh_bose_i; rh_bose_row;
              rh_bose_loc; rh_bose_tap; rh_bose_l; RH_VIEW_REL_BOT]);;

let RH_BOSE_AFFINE_MODEL_ENTRY = prove
 (`!(r:A ring) (k:B ring) Ys rw rw' Is a a' Am pr w.
        rh_bose_entry r k (rh_bose_model r Ys rw Is a Am) pr w =
        rh_bose_entry r k (rh_bose_model r Ys rw' Is a' Am) pr w`,
  REWRITE_TAC[FUN_EQ_THM; rh_bose_entry; rh_bose_powers; rh_bose_signals;
              RH_BOSE_AFFINE_MODEL_PROJ]);;

let RH_BOSE_AFFINE_MODEL_SEAT = prove
 (`!(r:A ring) Ys rw rw' Is a a' Am.
        (!x. x IN Ys ==> rh_pair_site (rw x) = rh_pair_site (rw' x)) /\
        (!i. i IN Is ==> rh_pair_site (a i) = rh_pair_site (a' i))
        ==> rh_bose_seat (rh_bose_model r Ys rw Is a Am) =
            rh_bose_seat (rh_bose_model r Ys rw' Is a' Am)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_seat; RH_BOSE_AFFINE_MODEL_PROJ] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION]);;

let RH_BOSE_AFFINE_MODEL_SCORE = prove
 (`!(r:A ring) Ys rw Is a Am t d.
        FINITE Ys /\ FINITE Is
        ==> rh_bose_score (rh_bose_model r Ys rw Is a Am) t d =
            (sum Is (\i. &(SND d i) * rh_pair_b (a i)) -
             sum Ys (\i. &(FST d i) * rh_pair_b (rw i))) / t`,
  ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE; RH_BOSE_AFFINE_MODEL_PROJ; RESTRICTION]);;

let RH_BOSE_AFFINE_MODEL_RETAP = prove
 (`!(r:A ring) Ys rw Is a Am.
        RhBose (rh_bose_label (rh_bose_model r Ys rw Is a Am))
               (rh_bose_x (rh_bose_model r Ys rw Is a Am))
               (rh_bose_row (rh_bose_model r Ys rw Is a Am))
               (rh_bose_i (rh_bose_model r Ys rw Is a Am))
               (rh_bose_loc (rh_bose_model r Ys rw Is a Am))
               (RESTRICTION (rh_bose_i (rh_bose_model r Ys rw Is a Am))
                  (rh_bose_tap (rh_bose_model r Ys rw Is a Am))) =
        rh_bose_model r Ys rw Is a Am`,
  ASM_SIMP_TAC[RH_BOSE_AFFINE_MODEL_PROJ; RESTRICTION_IDEMP; rh_bose_model]);;

let RH_BOSE_AFFINE_MODEL_SUPPORT = prove
 (`!(r:A ring) (k:B ring) pr Ys rw Is a Am d.
        rh_pricing r k pr /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        d IN rh_graded_degs Ys Is /\
        ~(rh_bose_entry r k (rh_bose_model r Ys rw Is a Am) pr
            (ring_1 (rh_bose_weight_ring k {ixunit} Ys)) ixunit d = ring_0 k)
        ==> sum Ys (\x. &(FST d x)) = sum Is (\i. &(SND d i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `rh_bose_model (r:A ring) Ys rw Is a Am`;
    `pr:pricing`; `\x:idx. &1`; `\i:idx. &1`;
    `rh_bose_tap (rh_bose_model (r:A ring) Ys rw Is a Am)`;
    `ring_1 (rh_bose_weight_ring (k:B ring) {ixunit} (Ys:idx->bool))`;
    `ring_1 (rh_bose_weight_ring (k:B ring) {ixunit} (Ys:idx->bool))`;
    `ixunit`; `d:(idx->num)#(idx->num)`] RH_BOSE_ENTRY_FACE) THEN
  REWRITE_TAC[RH_BOSE_AFFINE_MODEL_RETAP] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_AFFINE_MODEL_PROJ; rh_bose_signals; rh_bose_weights;
                    IN_SING; rh_bose_degrees; RING_1; RH_BOSE_MODEL] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[RESTRICTION; RH_SIGNAL_LIN];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `k:B ring`; `pr:pricing`;
        `{ixunit}`; `Ys:idx->bool`; `Ys:idx->bool`; `ixunit`;
        `(Am:idx->idx->A) i`; `\x:idx. &1`; `\y:idx. y`; `&1`]
        RH_BOSE_FACE_LIN) THEN
      ASM_SIMP_TAC[IN_SING; ETA_AX];
      ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; RESTRICTION; IN_SING; RH_BOSE_IS_FACE_ONE]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`;
    `rh_bose_face_weight (\x:idx. &1) (FST (d:(idx->num)#(idx->num))) -
     rh_bose_face_weight (\i:idx. &1) (SND d)`;
    `rh_bose_entry (r:A ring) (k:B ring) (rh_bose_model r Ys rw Is a Am)
       (pr:pricing)
       (ring_1 (rh_bose_weight_ring k {ixunit} Ys)) ixunit d`;
    `rh_bose_entry (r:A ring) (k:B ring) (rh_bose_model r Ys rw Is a Am)
       (pr:pricing)
       (ring_1 (rh_bose_weight_ring k {ixunit} Ys)) ixunit d`]
    RH_BOSE_ON_FACE_WEIGHT_ZERO) THEN
  ASM_SIMP_TAC[REAL_SUB_0; rh_bose_face_weight; REAL_MUL_RID] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `d IN rh_graded_degs (Ys:idx->bool) (Is:idx->bool)` THEN
  REWRITE_TAC[rh_graded_degs; IN_ELIM_THM] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `sum (monomial_vars (FST (d:(idx->num)#(idx->num)))) (\b. &(FST d b))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUPERSET;
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET] THEN
  REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let RH_BOSE_AFFINE_DEG_CODE_ETA = prove
 (`!TT:(A)rh_bose.
        rh_bose_deg_code TT = rh_graded_deg_code (rh_bose_x TT) (rh_bose_i TT) /\
        rh_bose_deg_decode TT =
        rh_graded_deg_decode (rh_bose_x TT) (rh_bose_i TT)`,
  REWRITE_TAC[FUN_EQ_THM; rh_bose_deg_code; rh_bose_deg_decode]);;

let RH_BOSE_AFFINE_MODEL_COPY = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw1 rw2 Is a1 a2 Am.
        rh_pricing r k pr /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!x. x IN Ys ==> rh_pair_site (rw1 x) = rh_pair_site (rw2 x)) /\
        (!i. i IN Is ==> rh_pair_site (a1 i) = rh_pair_site (a2 i)) /\
        (!d. d IN rh_graded_degs Ys Is /\
             ~(rh_bose_entry r k (rh_bose_model r Ys rw2 Is a2 Am) pr
                 (ring_1 (rh_bose_weight_ring k {ixunit} Ys)) ixunit d = ring_0 k)
             ==> rh_bose_score (rh_bose_model r Ys rw1 Is a1 Am) t d <=
                 rh_bose_score (rh_bose_model r Ys rw2 Is a2 Am) t d)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_model r Ys rw1 Is a1 Am) pr t
                 (ring_1 (rh_bose_weight_ring k {ixunit} Ys)))
              (rh_bose_press k (rh_bose_model r Ys rw2 Is a2 Am) pr t
                 (ring_1 (rh_bose_weight_ring k {ixunit} Ys)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ys:idx->bool`; `rw1:idx->real^(2,1)finite_sum`;
                 `Is:idx->bool`; `a1:idx->real^(2,1)finite_sum`; `Am:idx->idx->A`]
         RH_BOSE_MODEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `Ys:idx->bool`; `rw2:idx->real^(2,1)finite_sum`;
                 `Is:idx->bool`; `a2:idx->real^(2,1)finite_sum`; `Am:idx->idx->A`]
         RH_BOSE_MODEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_COPY THEN
  EXISTS_TAC `r:A ring` THEN
  EXISTS_TAC `I:(idx->num)#(idx->num)->(idx->num)#(idx->num)` THEN
  ASM_REWRITE_TAC[RH_BOSE_AFFINE_MODEL_PROJ; FINITE_SING; I_THM;
                  rh_bose_weights; RING_1; rh_bose_degrees; RH_VIEW_LE_REFL;
                  IN_SING] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `Ys:idx->bool`; `rw1:idx->real^(2,1)finite_sum`;
                   `rw2:idx->real^(2,1)finite_sum`; `Is:idx->bool`;
                   `a1:idx->real^(2,1)finite_sum`; `a2:idx->real^(2,1)finite_sum`;
                   `Am:idx->idx->A`] RH_BOSE_AFFINE_MODEL_SEAT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP] THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_VIEW_REL_IN) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rh_bose_model (r:A ring) Ys rw2 Is a2 Am`; `s:real^2`;
                   `d:(idx->num)#(idx->num)`; `e:(idx->num)#(idx->num)`]
      RH_BOSE_SEAT_REL) THEN
    ASM_REWRITE_TAC[RH_BOSE_AFFINE_MODEL_PROJ] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th])) THEN
    SUBGOAL_THEN
     `!c. c IN IMAGE (rh_bose_deg_code (rh_bose_model (r:A ring) Ys rw2 Is a2 Am))
                     (rh_bose_degrees (rh_bose_model r Ys rw2 Is a2 Am))
          ==> rh_bose_deg_code (rh_bose_model r Ys rw2 Is a2 Am)
                (rh_bose_deg_decode (rh_bose_model r Ys rw1 Is a1 Am) c) = c`
    (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[RH_BOSE_AFFINE_DEG_CODE_ETA; rh_bose_degrees; RH_BOSE_AFFINE_MODEL_PROJ;
      RH_GRADED_DEG_CODE];
    REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN
    MATCH_ACCEPT_TAC RH_BOSE_AFFINE_MODEL_ENTRY;
    ASM_SMT_TAC[]]);;

let RH_BOSE_AFFINE_GRADED_TRANSLATE = prove
 (`!(k:A ring) (a:(A)rh_graded) c.
        rh_graded k a
        ==> rh_graded k
              (RhGraded (rh_graded_label a) (rh_graded_x a)
                 (\x. rh_graded_row a x + c) (rh_graded_i a)
                 (\i. rh_graded_tap a i + c) (rh_graded_score a)
                 (rh_graded_coeff a))`,
  REWRITE_TAC[rh_graded; rh_graded_l; rh_graded_label; rh_graded_x; rh_graded_i;
              rh_graded_coeff; rh_graded_score]);;

let RH_BOSE_AFFINE_MODEL_SPATIAL = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am c.
        rh_pricing r k pr /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_pair_b c = &0
        ==> rh_bose_press k
              (rh_bose_model r Ys (\y. rw y + c) Is (\i. a i + c) Am) pr t
              (ring_1 (rh_bose_weight_ring k {ixunit} Ys)) =
            rh_bose_press k (rh_bose_model r Ys rw Is a Am) pr t
              (ring_1 (rh_bose_weight_ring k {ixunit} Ys))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ys:idx->bool`; `\y:idx. (rw:idx->real^(2,1)finite_sum) y + c`;
                 `Is:idx->bool`; `\i:idx. (a:idx->real^(2,1)finite_sum) i + c`;
                 `Am:idx->idx->A`] RH_BOSE_MODEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`;
                 `Is:idx->bool`; `a:idx->real^(2,1)finite_sum`; `Am:idx->idx->A`]
         RH_BOSE_MODEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`;
    `rh_bose_model (r:A ring) Ys (\y. rw y + c) Is (\i. a i + c) Am`;
    `pr:pricing`; `t:real`;
    `ring_1 (rh_bose_weight_ring (k:B ring) {ixunit} (Ys:idx->bool))`]
    RH_BOSE_TABLE_PRESSURE) THEN
  ASM_REWRITE_TAC[RH_BOSE_AFFINE_MODEL_PROJ; FINITE_SING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE; RH_BOSE_AFFINE_MODEL_PROJ; FINITE_SING] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_GRADED_LAW o CONJUNCT1 o
              GEN_REWRITE_RULE I [rh_pricing]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `rh_bose_model (r:A ring) Ys rw Is a Am`;
    `pr:pricing`; `t:real`;
    `ring_1 (rh_bose_weight_ring (k:B ring) {ixunit} (Ys:idx->bool))`]
    RH_BOSE_MONO_TABLE_GRADED) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`;
    `rh_bose_model (r:A ring) Ys (\y. rw y + c) Is (\i. a i + c) Am`;
    `pr:pricing`; `t:real`;
    `ring_1 (rh_bose_weight_ring (k:B ring) {ixunit} (Ys:idx->bool))`]
    RH_BOSE_MONO_TABLE_GRADED) THEN
  ASM_REWRITE_TAC[RH_BOSE_AFFINE_MODEL_PROJ; FINITE_SING] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`rh_bose_table (r:A ring) (k:B ring) (rh_bose_model r Ys rw Is a Am)
       (pr:pricing) t
       (ring_1 (rh_bose_weight_ring k {ixunit} (Ys:idx->bool)))`;
    `rh_pair_site (c:real^(2,1)finite_sum)`] o
    MATCH_MP RH_BOSE_MONO_TRANSLATE_FIELD) THEN
  ASM_REWRITE_TAC[RH_BOSE_MONO_TABLE; RH_BOSE_AFFINE_MODEL_PROJ; IN_SING] THEN
  ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_BOSE_MONO_REINDEX_FIELD) THEN
  EXISTS_TAC `I:idx->idx` THEN
  EXISTS_TAC `I:(idx->num)#(idx->num)->(idx->num)#(idx->num)` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RH_BOSE_MONO_TABLE; RH_BOSE_AFFINE_MODEL_PROJ]
                 (ISPECL
     [`k:B ring`;
      `rh_bose_table (r:A ring) (k:B ring) (rh_bose_model r Ys rw Is a Am)
          (pr:pricing) t
          (ring_1 (rh_bose_weight_ring k {ixunit} (Ys:idx->bool)))`]
      RH_BOSE_AFFINE_GRADED_TRANSLATE)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_l; rh_graded_label; rh_graded_x; rh_graded_i;
              rh_graded_degrees; rh_graded_coeff; rh_graded_score; rh_graded_row;
              rh_graded_tap; rh_graded_deg_rel] THEN
  REWRITE_TAC[RH_BOSE_MONO_TABLE; GSYM rh_graded_l; RH_BOSE_AFFINE_MODEL_PROJ; I_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_BOT; BIJ; INJ; SURJ; I_THM] THEN MESON_TAC[];
    REWRITE_TAC[BIJ; INJ; SURJ; I_THM] THEN MESON_TAC[];
    SUBGOAL_THEN `(I:idx->idx) = (\x. x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; I_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[RH_VIEW_COMAP_ID; RH_VIEW_REL_CENTER; RH_VIEW_REL_BOT];
    SIMP_TAC[IMP_CONJ; RESTRICTION; RH_PAIR_ADD_SITE];
    REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN
    MATCH_ACCEPT_TAC RH_BOSE_AFFINE_MODEL_ENTRY;
    ASM_SIMP_TAC[RH_BOSE_AFFINE_MODEL_SCORE; RH_PAIR_ADD_B; REAL_ADD_RID]]);;

let RH_BOSE_AFFINE_SUM_SHIFT = prove
 (`!(s:idx->bool) (f:idx->num) g c.
        FINITE s
        ==> sum s (\i. &(f i) * (g i + c)) =
            sum s (\i. &(f i) * g i) + c * sum s (\i. &(f i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD; SUM_RMUL] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC REAL_MUL_SYM);;

let RH_BOSE_MODEL_TRANSLATE = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am s.
        rh_pricing r k pr /\
        FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r)
        ==> rh_bose_press k
              (rh_bose_model r Ys (\y. rw y + s) Is (\i. a i + s) Am) pr t
              (ring_1 (rh_bose_weight_ring k {ixunit} Ys)) =
            rh_bose_press k (rh_bose_model r Ys rw Is a Am) pr t
              (ring_1 (rh_bose_weight_ring k {ixunit} Ys))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`; `Is:idx->bool`;
    `a:idx->real^(2,1)finite_sum`; `Am:idx->idx->A`;
    `rh_pair_mk (rh_pair_site (s:real^(2,1)finite_sum)) (&0)`]
    RH_BOSE_AFFINE_MODEL_SPATIAL) THEN
  ASM_REWRITE_TAC[RH_PAIR_MK_PROJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM] THEN CONJ_TAC THEN
  (MATCH_MP_TAC RH_BOSE_AFFINE_MODEL_COPY THEN
  ASM_REWRITE_TAC[RH_PAIR_ADD_SITE; RH_PAIR_MK_PROJ] THEN
  X_GEN_TAC `d:(idx->num)#(idx->num)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `sum Ys (\i. &(FST (d:(idx->num)#(idx->num)) i)) =
                sum Is (\i. &(SND d i))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_AFFINE_MODEL_SUPPORT]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_AFFINE_MODEL_SCORE; RH_PAIR_ADD_B; RH_PAIR_MK_PROJ;
               REAL_ADD_RID; RH_BOSE_AFFINE_SUM_SHIFT] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC));;
