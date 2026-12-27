(* ========================================================================= *)
(* Identities for systems, powers, coefficients of the graded array, and     *)
(* the pressure after a change of the coefficient ring.                      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_press.ml).                                  *)
(*  - RH_BOSE_EXT: two valid systems are equal iff they have the same label  *)
(*    view, rows and taps and agree on them (rh_bose includes the normal     *)
(*    form EXTENSIONAL).                                                     *)
(*  - The identity map is I and the composite of ring maps is g o h. The     *)
(*    pricing after a map h is rh_pricing_comp pr h                          *)
(*    (RH/rh_pressure_bose_pricing.ml).                                      *)
(*  - The hypotheses are: valid systems, ring maps, weights in               *)
(*    rh_bose_weights, labels in the label set, degrees of the array (and    *)
(*    finitely many rows where a coefficient sum must be finite).            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_press.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_CASES = prove_cases_thm rh_bose_INDUCT;;

let RH_BOSE_RECORD_EQ = prove
 (`!(TT:(A)rh_bose) UU.
        TT = UU <=>
        rh_bose_label TT = rh_bose_label UU /\ rh_bose_x TT = rh_bose_x UU /\
        rh_bose_row TT = rh_bose_row UU /\ rh_bose_i TT = rh_bose_i UU /\
        rh_bose_loc TT = rh_bose_loc UU /\ rh_bose_tap TT = rh_bose_tap UU`,
  ASM_SMT_TAC[rh_bose_CASES; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i;
    rh_bose_loc; rh_bose_tap]);;

let RH_BOSE_EXT = prove
 (`!(r:A ring) TT UU.
        rh_bose r TT /\ rh_bose r UU
        ==> (TT = UU <=>
             rh_bose_label TT = rh_bose_label UU /\
             rh_bose_x TT = rh_bose_x UU /\ rh_bose_i TT = rh_bose_i UU /\
             (!x. x IN rh_bose_x TT ==> rh_bose_row TT x = rh_bose_row UU x) /\
             (!i. i IN rh_bose_i TT
                  ==> rh_bose_loc TT i = rh_bose_loc UU i /\
                      rh_bose_tap TT i = rh_bose_tap UU i))`,
  ASM_SMT_TAC[rh_bose; RH_BOSE_RECORD_EQ; EXTENSIONAL_EQ; RH_BOSE_EXTENSIONAL_LEMMA;
    IN_EXTENSIONAL]);;

let RH_BOSE_SIGNAL_MAP_MAP_LEMMA = prove
 (`!(Ls:L->bool) (h:A->B) (g:B->C) (z:L->(X->num)->A).
        rh_signal_map Ls g (rh_signal_map Ls h z) = rh_signal_map Ls (g o h) z`,
  SIMP_TAC[rh_signal_map; RESTRICTION_EXTENSION; RESTRICTION; o_ASSOC]);;

let RH_BOSE_MAP_MAP = prove
 (`!(TT:(A)rh_bose) (h:A->B) (g:B->C).
        rh_bose_map (rh_bose_map TT h) g = rh_bose_map TT (g o h)`,
  SIMP_TAC[rh_bose_map; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i;
    rh_bose_loc; rh_bose_tap; rh_bose_l; injectivity "rh_bose";
    RESTRICTION_EXTENSION; RESTRICTION; RH_BOSE_SIGNAL_MAP_MAP_LEMMA]);;

let RH_BOSE_MAP_ID = prove
 (`!(r:A ring) TT. rh_bose r TT ==> rh_bose_map TT I = TT`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_map (TT:(A)rh_bose) I`; `TT:(A)rh_bose`]
                RH_BOSE_EXT) THEN
  ASM_SIMP_TAC[RH_BOSE_MAP; RING_HOMOMORPHISM_I] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[rh_bose_map; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i;
              rh_bose_loc; rh_bose_tap; RESTRICTION] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
              REWRITE_RULE[rh_bose]) THEN
  DISCH_THEN(MP_TAC o SPEC `i:idx`) THEN
  ASM_SIMP_TAC[rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM; rh_signal_map; I_O_ID;
    ETA_AX; RESTRICTION_FIXPOINT; IN]);;

let RH_BOSE_POWERS_HOM_LEMMA = prove
 (`!(r:A ring) (r':B ring) TT UU FF d.
        rh_bose r TT /\ rh_bose_i UU = rh_bose_i TT /\
        ring_homomorphism (rh_bose_signals r TT,rh_bose_signals r' UU) FF /\
        (!i. i IN rh_bose_i TT ==> rh_bose_tap UU i = FF (rh_bose_tap TT i))
        ==> rh_bose_powers r' UU d = FF (rh_bose_powers r TT d)`,
  REWRITE_TAC[rh_bose] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_powers] THEN
  MP_TAC(ISPECL [`rh_bose_signals (r:A ring) TT`; `rh_bose_signals (r':B ring) UU`;
                 `FF:(idx->(idx->num)->A)->(idx->(idx->num)->B)`;
                 `rh_bose_i (TT:(A)rh_bose)`; `rh_bose_tap (TT:(A)rh_bose)`;
                 `d:idx->num`] RING_HOMOMORPHISM_PRODUCT_POW) THEN
  ASM_SIMP_TAC[]);;

let RH_BOSE_POWERS_MAP = prove
 (`!(r:A ring) (r':B ring) TT h d.
        rh_bose r TT /\ ring_homomorphism(r,r') h
        ==> rh_bose_powers r' (rh_bose_map TT h) d =
            rh_signal_map (rh_bose_l TT) h (rh_bose_powers r TT d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_POWERS_HOM_LEMMA THEN
  ASM_SIMP_TAC[rh_bose_map; rh_bose_i; rh_bose_tap; rh_bose_signals; rh_bose_l;
    rh_bose_label; rh_bose_x; RESTRICTION; RH_SIGNAL_MAP]);;

let RH_BOSE_POWERS_COMAP = prove
 (`!(r:A ring) TT Ms f d.
        rh_bose r TT /\ (!l. l IN Ms ==> f l IN rh_bose_l TT)
        ==> rh_bose_powers r (rh_bose_comap TT Ms f) d =
            rh_signal_comap Ms f (rh_bose_powers r TT d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_POWERS_HOM_LEMMA THEN
  ASM_SIMP_TAC[RH_BOSE_COMAP; rh_bose_signals; rh_bose_comap; rh_bose_i; rh_bose_tap;
    rh_bose_x; RESTRICTION; RH_SIGNAL_COMAP]);;

let RH_BOSE_POWERS_ADD_ROWS = prove
 (`!(r:A ring) TT Ys rw d.
        rh_bose r TT
        ==> rh_bose_powers r (rh_bose_add_rows r TT Ys rw) d =
            rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_powers r TT d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_POWERS_HOM_LEMMA THEN
  ASM_REWRITE_TAC[rh_bose_add_rows; rh_bose_i; rh_bose_tap; rh_bose_signals;
                  rh_bose_l; rh_bose_label; rh_bose_x] THEN
  ASM_SMT_TAC[RESTRICTION; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_MAP_ADD_ROWS = prove
 (`!(r:A ring) (r':B ring) TT Ys rw h.
        rh_bose r TT /\ ring_homomorphism(r,r') h
        ==> rh_bose_map (rh_bose_add_rows r TT Ys rw) h =
            rh_bose_add_rows r' (rh_bose_map TT h) Ys rw`,
  REWRITE_TAC[rh_bose] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_map; rh_bose_add_rows; rh_bose_label; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap; rh_bose_l;
              injectivity "rh_bose"; RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION; RH_SIGNAL_MAP_RENAME; rh_bose_l; rh_bose_signals]);;

let RH_BOSE_GRADED_COEFF = prove
 (`!(r:A ring) TT t w l d.
        rh_graded_coeff (rh_bose_graded r TT t w) l d =
        poly_mul r (w l) (rh_bose_powers r TT (SND d) l) (FST d)`,
  REWRITE_TAC[rh_bose_graded; rh_graded_coeff]);;

let RH_BOSE_POWERS_IN = prove
 (`!(r:A ring) TT d.
        rh_bose_powers r TT d IN ring_carrier (rh_bose_signals r TT)`,
  REWRITE_TAC[rh_bose_powers; RING_PRODUCT]);;

let RH_BOSE_GRADED_MAP_COEFF = prove
 (`!(r:A ring) (r':B ring) TT h t w l d.
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\ ring_homomorphism(r,r') h /\
        w IN ring_carrier (rh_bose_weights r TT) /\ l IN rh_bose_l TT /\
        d IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT)
        ==> rh_graded_coeff
              (rh_bose_graded r' (rh_bose_map TT h) t
                 (rh_bose_weight_map (rh_bose_l TT) h w)) l d =
            h (rh_graded_coeff (rh_bose_graded r TT t w) l d)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_GRADED_COEFF; RH_BOSE_WEIGHT_MAP_APPLY;
    RH_BOSE_POWERS_MAP; RH_SIGNAL_MAP_APPLY] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `(:idx)`]
                RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2 o REWRITE_RULE[ring_homomorphism]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(w:idx->(idx->num)->A) l`;
    `rh_bose_powers (r:A ring) TT (SND(d:(idx->num)#(idx->num))) l`]) THEN
  REWRITE_TAC[POWSER_RING] THEN ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[o_THM; FUN_EQ_THM]] THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET_UNIV] THEN CONJ_TAC THENL
   [UNDISCH_TAC `w IN ring_carrier (rh_bose_weights (r:A ring) (TT:(A)rh_bose))` THEN
    ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; IN_ELIM_THM; POWSER_RING];
    MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `SND(d:(idx->num)#(idx->num))`]
                  RH_BOSE_POWERS_IN) THEN
    ASM_SIMP_TAC[rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM; POLY_RING;
      ring_polynomial]]);;

let RH_BOSE_PRESS_MAP = prove
 (`!(k:C ring) (TT:(A)rh_bose) (h:A->B)
    (pr:(C->real)#(((real^2)layout->(idx->C)->real option)#(B->C))) t w.
        rh_bose_press k (rh_bose_map TT h) pr t w =
        rh_bose_press k TT (rh_pricing_comp pr h) t w`,
  ASM_SIMP_TAC[rh_bose_press; RH_BOSE_MAP_MAP; RH_PRICING_COMP_APPLY; o_DEF]);;
