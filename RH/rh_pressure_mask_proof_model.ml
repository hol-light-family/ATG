(* ========================================================================= *)
(* The setup of the proof of the mask theorem (a pricing and a positive      *)
(* scale with the Bose law there) and the cost of linear models (rows        *)
(* tapped along linear forms): coordinate forms, taps and embeddings of      *)
(* models, monotonicity, vanishing and nonnegativity of the cost, the        *)
(* increment principle, scalar models and the factorization of diagonal      *)
(* models into one-row models.                                               *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_api.ml, RH/rh_pressure_bose_yoneda.ml).     *)
(*  - The setup is the data pr, t with the predicate                         *)
(*    rh_bose_insertion_setup r k pr t: rh_pricing r k pr, &0 < t and        *)
(*    rh_bose_law_at r k pr t.                                               *)
(*  - The cost of a model is rh_bose_insertion_setup_cost r k pr t Ys rw Is  *)
(*    a Am, the pressure of rh_bose_model r Ys rw Is a Am at the weight 1    *)
(*    (ring_1 (rh_bose_weight_ring k {ixunit} Ys)); the cost of a scalar     *)
(*    model is rh_bose_insertion_setup_scalar r k pr t c Is a (one row       *)
(*    ixunit placed at c, all forms the coordinate 1).                       *)
(*  - The coordinate form of y is rh_bose_insertion_coord r y. The rows and  *)
(*    the taps are FINITE sets of idx (rows Ys, taps Is, Js); the forms Am   *)
(*    have their values in the carrier of r. The case distinction on the     *)
(*    sum ixsum Is Js of two tap sets is ixcase; the sum over the rows y of  *)
(*    tap sets Js y is ixsigma Ys Js.                                        *)
(*  - In RH_BOSE_INSERTION_MODEL_EMBEDS_IFF the target is a valid system VV  *)
(*    with rh_bose_l VV = {ixunit}; the map f maps Ys into the rows of VV    *)
(*    and is injective on Ys.                                                *)
(*  - The hypothesis of RH_BOSE_INSERTION_SETUP_COST_EQ_ZERO quantifies over *)
(*    valid systems TT with labels {ixunit} and FINITE rows (the finiteness  *)
(*    only weakens the hypothesis). Equalities of forms are pointwise on Ys. *)
(*  - The finite sum over y of extended reals in                             *)
(*    RH_BOSE_INSERTION_SETUP_DIAGONAL is the iterate of lib_ereal_add over  *)
(*    Ys (lib_ereal_add is associative, commutative and has the neutral      *)
(*    lib_ereal (&0): LIB_EREAL_ADD_ASSOC, _SYM, _LID).                      *)
(*  - Auxiliary: RH_BOSE_INSERTION_PM_... (linear forms in coordinates,      *)
(*    projections of models, the monoid of the extended reals, the peeling   *)
(*    bijection and the one-row step for diagonal models).                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 45 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_api.ml";;
needs "RH/rh_pressure_bose_yoneda.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The setup.                                                                *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_setup = new_definition
 `rh_bose_insertion_setup (r:A ring) (k:B ring)
     (pr:pricing)
     (t:real) <=>
    rh_pricing r k pr /\ &0 < t /\ rh_bose_law_at r k pr t`;;

(* ------------------------------------------------------------------------- *)
(* Coordinate forms.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_coord = new_definition
 `rh_bose_insertion_coord (r:A ring) (y:idx) =
    \x:idx. if x = y then ring_1 r else ring_0 r`;;

let RH_BOSE_INSERTION_COORD_NE = prove
 (`!(r:A ring) x y. ~(x = y) ==> rh_bose_insertion_coord r y x = ring_0 r`,
  SIMP_TAC[rh_bose_insertion_coord]);;

let RH_BOSE_INSERTION_COORD_UNIT = prove
 (`!(r:A ring) x.
        x IN {ixunit} ==> rh_bose_insertion_coord r ixunit x = ring_1 r`,
  SIMP_TAC[rh_bose_insertion_coord; IN_SING]);;

let RH_BOSE_INSERTION_PM_POLY_MUL_CONST = prove
 (`!(r:A ring) (Xs:V->bool) p.
        p IN ring_carrier (poly_ring r Xs)
        ==> poly_mul r (poly_const r (ring_1 r)) p = p /\
            poly_mul r (poly_const r (ring_0 r)) p = ring_0 (poly_ring r Xs)`,
  ASM_SMT_TAC[POLY_RING_CLAUSES; POLY_CONST_1; POLY_CONST_0; RING_MUL_LID; RING_MUL_LZERO]);;

let RH_BOSE_INSERTION_PM_SIGNAL_IN = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) z l.
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> z l IN ring_carrier (poly_ring r Xs)`,
  SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM]);;

let RH_BOSE_INSERTION_PM_RESTRICT = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) z.
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> RESTRICTION Ls (\l. z l) = z`,
  REWRITE_TAC[RH_SIGNAL_RING; IN_ELIM_THM; RH_BOSE_EXTENSIONAL_LEMMA; FUN_EQ_THM;
    RESTRICTION] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_PM_LIN_CONG = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (s:I->bool) a b z.
        (!i. i IN s ==> a i = b i)
        ==> rh_signal_lin r Ls Xs s a z = rh_signal_lin r Ls Xs s b z`,
  ASM_SMT_TAC[rh_signal_lin; RESTRICTION_EXTENSION; RING_SUM_EQ]);;

let RH_BOSE_INSERTION_PM_MODEL_PROJ = prove
 (`!(r:A ring) Ys rw Is a Am.
        rh_bose_l (rh_bose_model r Ys rw Is a Am) = {ixunit} /\
        rh_bose_x (rh_bose_model r Ys rw Is a Am) = Ys /\
        rh_bose_label (rh_bose_model r Ys rw Is a Am) = rh_view_bot {ixunit} /\
        rh_bose_row (rh_bose_model r Ys rw Is a Am) = RESTRICTION Ys rw /\
        rh_bose_i (rh_bose_model r Ys rw Is a Am) = Is /\
        rh_bose_loc (rh_bose_model r Ys rw Is a Am) = RESTRICTION Is a /\
        rh_bose_tap (rh_bose_model r Ys rw Is a Am) =
        RESTRICTION Is
          (\i. rh_signal_lin r {ixunit} Ys Ys (Am i) (rh_signal_var r {ixunit}))`,
  REWRITE_TAC[rh_bose_model; rh_bose_l; rh_bose_x; rh_bose_label; rh_bose_row;
              rh_bose_i; rh_bose_loc; rh_bose_tap; RH_VIEW_REL_BOT]);;

let RH_BOSE_INSERTION_PM_POLY_MUL = prove
 (`!(r:A ring) (s:V->bool). ring_mul (poly_ring r s) = poly_mul r`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let RH_BOSE_INSERTION_PM_RENAME_LIN = prove
 (`!(r:A ring) (Ls:idx->bool) Xs Ys (c:idx->A) (f:idx->idx).
        FINITE Ys /\ (!y. y IN Ys ==> c y IN ring_carrier r) /\
        (!y. y IN Ys ==> f y IN Xs)
        ==> rh_signal_rename r Ls f
              (rh_signal_lin r Ls Ys Ys c (rh_signal_var r Ls)) =
            rh_signal_lin r Ls Xs Ys c (\y. rh_signal_var r Ls (f y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_signal_rename; rh_signal_lin; rh_signal_var;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `ring_homomorphism (poly_ring (r:A ring) Ys, poly_ring r Xs)
                                  (rh_mv_rename r (f:idx->idx))` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_MV_RENAME_POLY_HOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN Ys
                    ==> poly_mul (r:A ring) (poly_const r ((c:idx->A) y))
                          (poly_var r y) IN ring_carrier (poly_ring r Ys)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `poly_mul (r:A ring) (poly_const r ((c:idx->A) y)) (poly_var r y) =
                  ring_mul (poly_ring r Ys) (poly_const r (c y)) (poly_var r y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[POLY_CONST; POLY_VAR]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[RH_BOSE_INSERTION_PM_POLY_MUL] o
              MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SMT_TAC[POLY_CONST; POLY_VAR; RH_MV_RENAME_CONST; RH_MV_RENAME_VAR]);;

let RH_BOSE_INSERTION_LIN_COORD = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) Ys y z.
        FINITE Ys /\ y IN Ys /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs))
        ==> rh_signal_lin r Ls Xs Ys (rh_bose_insertion_coord r y) z = z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:idx->idx->(idx->num)->A) y IN
                ring_carrier (rh_signal_ring r Ls Xs)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP RH_BOSE_INSERTION_PM_RESTRICT th)]) THEN
  REWRITE_TAC[rh_signal_lin; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (poly_ring (r:A ring) (Xs:idx->bool)) Ys
      (\j. if j = y then (z:idx->idx->(idx->num)->A) y l
           else ring_0 (poly_ring r Xs))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[rh_bose_insertion_coord;
      RH_BOSE_INSERTION_PM_SIGNAL_IN; RH_BOSE_INSERTION_PM_POLY_MUL_CONST];
    ASM_SIMP_TAC[RING_SUM_DELTA; RH_BOSE_INSERTION_PM_SIGNAL_IN]]);;

let RH_BOSE_INSERTION_LIN_UNIT = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) z.
        z ixunit IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_lin r Ls Xs {ixunit} (\u. ring_1 r) z = z ixunit`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP RH_BOSE_INSERTION_PM_RESTRICT th)]) THEN
  REWRITE_TAC[rh_signal_lin; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN REWRITE_TAC[RING_SUM_SING] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_PM_SIGNAL_IN; RH_BOSE_INSERTION_PM_POLY_MUL_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Taps and embeddings of models.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_MODEL_TAPS = prove
 (`!(r:A ring) Ys rw Is a Am i.
        i IN Is
        ==> rh_bose_taps r (rh_bose_model r Ys rw Is a Am)
              (rh_signal_lin r {ixunit} Ys Ys (Am i) (rh_signal_var r {ixunit}))
              (a i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_model (r:A ring) Ys rw Is a Am`; `i:idx`]
         RH_BOSE_TAPS_TAP_RULE) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PM_MODEL_PROJ; RESTRICTION]);;

let RH_BOSE_INSERTION_MODEL_TAPS_OF_MEM = prove
 (`!(r:A ring) Ys rw Is a Am b Bm.
        (?i. i IN Is /\ a i = b /\ (!y. y IN Ys ==> Am i y = Bm y))
        ==> rh_bose_taps r (rh_bose_model r Ys rw Is a Am)
              (rh_signal_lin r {ixunit} Ys Ys Bm (rh_signal_var r {ixunit})) b`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_signal_lin (r:A ring) {ixunit} Ys Ys Bm
                  (rh_signal_var r {ixunit}) =
                rh_signal_lin r {ixunit} Ys Ys ((Am:idx->idx->A) i)
                  (rh_signal_var r {ixunit})` SUBST1_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_PM_LIN_CONG THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_MODEL_TAPS]);;

let RH_BOSE_INSERTION_MODEL_ROW = prove
 (`!(r:A ring) Ys rw Is a Am y.
        y IN Ys
        ==> rh_bose_taps r (rh_bose_model r Ys rw Is a Am)
              (rh_signal_var r {ixunit} y) (rw y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_model (r:A ring) Ys rw Is a Am`; `y:idx`]
         RH_BOSE_TAPS_ROW_RULE) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PM_MODEL_PROJ; RESTRICTION]);;

let RH_BOSE_INSERTION_MODEL_EMBEDS_IFF = prove
 (`!(r:A ring) Ys rw Is a Am VV f.
        FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose r VV /\ rh_bose_l VV = {ixunit} /\
        (!y. y IN Ys ==> f y IN rh_bose_x VV) /\
        (!y y'. y IN Ys /\ y' IN Ys /\ f y = f y' ==> y = y')
        ==> (rh_bose_embeds r (rh_bose_model r Ys rw Is a Am) VV f <=>
             (!y. y IN Ys ==> rh_bose_row VV (f y) = rw y) /\
             (!i. i IN Is
                  ==> rh_bose_taps r VV
                        (rh_signal_lin r {ixunit} (rh_bose_x VV) Ys (Am i)
                           (\y. rh_signal_var r {ixunit} (f y)))
                        (a i)))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_bose_embeds; RH_BOSE_INSERTION_PM_MODEL_PROJ] THEN
  SUBGOAL_THEN `rh_view_le (rh_view_center (rh_view_bot {ixunit}))
                  (rh_view_center (rh_bose_label (VV:(A)rh_bose)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_CENTER; RH_VIEW_REL_BOT; RH_VIEW_REL_IN;
     rh_bose_l];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[RESTRICTION];
    AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> (q <=> q')) ==> (p ==> q <=> p ==> q')`) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RH_BOSE_INSERTION_PM_RENAME_LIN THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cost of a model.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_setup_cost = new_definition
 `rh_bose_insertion_setup_cost (r:A ring) (k:B ring)
     (pr:pricing)
     (t:real) (Ys:idx->bool) (rw:idx->real^(2,1)finite_sum) (Is:idx->bool)
     (a:idx->real^(2,1)finite_sum) (Am:idx->idx->A) =
    rh_bose_press k (rh_bose_model r Ys rw Is a Am) pr t
      (ring_1 (rh_bose_weight_ring k {ixunit} Ys))`;;

let RH_BOSE_INSERTION_PM_EREAL_CANCEL = prove
 (`!c x. lib_ereal c = lib_ereal_add (lib_ereal c) x ==> x = lib_ereal (&0)`,
  ASM_SMT_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add]);;

let RH_BOSE_INSERTION_PM_EMPTY = prove
 (`!(r:A ring).
        rh_bose r (rh_bose_empty (rh_view_bot {ixunit})) /\
        rh_bose_l (rh_bose_empty (rh_view_bot {ixunit}):(A)rh_bose) = {ixunit} /\
        rh_bose_x (rh_bose_empty (rh_view_bot {ixunit}):(A)rh_bose) = {}`,
  ASM_SMT_TAC[RH_BOSE_EMPTY; rh_bose_empty; rh_bose_l; rh_bose_x; rh_bose_label;
    RH_VIEW_REL_BOT]);;

let RH_BOSE_INSERTION_PM_ADD_ROWS_ROW = prove
 (`!(r:A ring) TT Ys rw y.
        y IN Ys ==> rh_bose_row (rh_bose_add_rows r TT Ys rw) (ixinr y) = rw y`,
  SIMP_TAC[rh_bose_add_rows; rh_bose_row; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM;
           TR_BASIC_IXCASE]);;

let RH_BOSE_INSERTION_PM_ADD_PROJ = prove
 (`(!(r:A ring) TT Ys rw.
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys /\
        rh_bose_label (rh_bose_add_rows r TT Ys rw) = rh_bose_label TT) /\
   (!(TT:(A)rh_bose) J b z.
        rh_bose_l (rh_bose_add_taps TT J b z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_taps TT J b z) = rh_bose_x TT /\
        rh_bose_label (rh_bose_add_taps TT J b z) = rh_bose_label TT)`,
  REWRITE_TAC[rh_bose_add_rows; rh_bose_add_taps; rh_bose_l; rh_bose_x;
              rh_bose_label]);;

let RH_BOSE_INSERTION_SETUP_COST_MONO = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am Js b Bm.
        rh_bose_insertion_setup r k pr t /\
        FINITE Ys /\ FINITE Is /\ FINITE Js /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!j y. j IN Js /\ y IN Ys ==> Bm j y IN ring_carrier r) /\
        (!i. i IN Is
             ==> rh_bose_taps r (rh_bose_model r Ys rw Js b Bm)
                   (rh_signal_lin r {ixunit} Ys Ys (Am i)
                      (rh_signal_var r {ixunit}))
                   (a i))
        ==> lib_ereal_le (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)
                         (rh_bose_insertion_setup_cost r k pr t Ys rw Js b Bm)`,
  REWRITE_TAC[rh_bose_insertion_setup; rh_bose_insertion_setup_cost] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `rh_bose_model (r:A ring) Ys rw Is a Am`;
                 `rh_bose_model (r:A ring) Ys rw Js b Bm`; `I:idx->idx`]
         RH_BOSE_LAW_AT_PRESS_MONO_ONE) THEN
  ASM_SIMP_TAC[RH_BOSE_MODEL; rh_bose_weights; RH_BOSE_INSERTION_PM_MODEL_PROJ;
               FINITE_SING] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RH_BOSE_EMBEDS_ID; RH_BOSE_MODEL;
    RH_BOSE_INSERTION_PM_MODEL_PROJ; RH_VIEW_LE_REFL; RESTRICTION]);;

let RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am Js b Bm.
        rh_bose_insertion_setup r k pr t /\
        FINITE Ys /\ FINITE Is /\ FINITE Js /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!j y. j IN Js /\ y IN Ys ==> Bm j y IN ring_carrier r) /\
        (!i. i IN Is
             ==> ?j. j IN Js /\ b j = a i /\ (!y. y IN Ys ==> Bm j y = Am i y))
        ==> lib_ereal_le (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)
                         (rh_bose_insertion_setup_cost r k pr t Ys rw Js b Bm)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_SETUP_COST_MONO; RH_BOSE_INSERTION_MODEL_TAPS_OF_MEM]);;

let RH_BOSE_INSERTION_SETUP_COST_EQ_ZERO = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!TT z. rh_bose r TT /\ rh_bose_l TT = {ixunit} /\
                FINITE (rh_bose_x TT) /\
                (!y. y IN Ys ==> z y IN ring_carrier (rh_bose_signals r TT)) /\
                (!y. y IN Ys ==> rh_bose_taps r TT (z y) (rw y))
                ==> !i. i IN Is
                        ==> rh_bose_taps r TT
                              (rh_signal_lin r {ixunit} (rh_bose_x TT) Ys
                                 (Am i) z)
                              (a i))
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am =
            lib_ereal (&0)`,
  REWRITE_TAC[rh_bose_insertion_setup; rh_bose_insertion_setup_cost] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `TT0 = rh_bose_empty (rh_view_bot {ixunit}) :(A)rh_bose` THEN
  SUBGOAL_THEN `rh_bose (r:A ring) TT0 /\ rh_bose_l TT0 = {ixunit} /\
                rh_bose_x TT0 = {}` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "TT0" THEN REWRITE_TAC[RH_BOSE_INSERTION_PM_EMPTY]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `rh_view_bot {ixunit}:(real^2)view` o
              MATCH_MP RH_BOSE_LAW_AT_EMPTY_FIELD) THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_BOT; FINITE_SING; NOT_INSERT_EMPTY] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `TT0:(A)rh_bose`; `Ys:idx->bool`;
                 `rw:idx->real^(2,1)finite_sum`; `Is:idx->bool`;
                 `a:idx->real^(2,1)finite_sum`; `Am:idx->idx->A`;
                 `ring_1 (rh_bose_weights (k:B ring) (TT0:(A)rh_bose))`]
         RH_BOSE_LAW_AT_PRESS_ADD_MODEL) THEN
  ASM_REWRITE_TAC[FINITE_SING; FINITE_EMPTY; RING_1] THEN
  SUBGOAL_THEN
   `rh_bose_press (k:B ring)
      (rh_bose_add_taps (rh_bose_add_rows (r:A ring) TT0 Ys rw) Is a
        (\i. rh_signal_lin r {ixunit} (ixsum {} Ys) Ys (Am i)
               (\y. rh_signal_var r {ixunit} (ixinr y))))
      pr t
      (rh_bose_weight_rename k {ixunit} ixinl (ring_1 (rh_bose_weights k TT0))) =
    rh_bose_press k TT0 pr t (ring_1 (rh_bose_weights k TT0))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `rh_bose_press (k:B ring) (rh_bose_add_rows (r:A ring) TT0 Ys rw) pr t
        (rh_bose_weight_rename k {ixunit} ixinl
           (ring_1 (rh_bose_weights k TT0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_ADD_TAPS THEN EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RH_BOSE_INSERTION_PM_ADD_PROJ; RH_BOSE_ADD_ROWS; FINITE_SING;
                   TR_BASIC_FINITE_IXSUM; FINITE_EMPTY; rh_bose_signals;
                   RH_SIGNAL_LIN; rh_bose_weights] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL
         [`rh_bose_add_rows (r:A ring) TT0 Ys rw`;
          `\y:idx. rh_signal_var (r:A ring) {ixunit} (ixinr y)`]) THEN
        ASM_SIMP_TAC[RH_BOSE_INSERTION_PM_ADD_PROJ; RH_BOSE_ADD_ROWS;
                     TR_BASIC_FINITE_IXSUM; FINITE_EMPTY; rh_bose_signals] THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN X_GEN_TAC `y:idx` THEN
        DISCH_TAC THENL
         [ASM_SIMP_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM];
          MP_TAC(ISPECL [`r:A ring`; `rh_bose_add_rows (r:A ring) TT0 Ys rw`;
                         `ixinr y`] RH_BOSE_TAPS_ROW_RULE) THEN
          ASM_SIMP_TAC[RH_BOSE_INSERTION_PM_ADD_PROJ; TR_BASIC_IXINL_IN_IXSUM;
                       RH_BOSE_INSERTION_PM_ADD_ROWS_ROW]];
        MATCH_MP_TAC RH_BOSE_YONEDA_WEIGHT_RENAME_IN THEN
        EXISTS_TAC `{}:idx->bool` THEN
        ASM_SMT_TAC[FINITE_EMPTY; RING_1]];
      ASM_SMT_TAC[RH_BOSE_LAW_AT_ADD_ROWS_FIELD; FINITE_SING; FINITE_EMPTY; RING_1]];
    ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC RH_BOSE_INSERTION_PM_EREAL_CANCEL]);;

let RH_BOSE_INSERTION_SETUP_COST_EMPTY = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw a Am.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw {} a Am =
            lib_ereal (&0)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_SETUP_COST_EQ_ZERO; FINITE_EMPTY]);;

let RH_BOSE_INSERTION_SETUP_COST_NONNEG = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r)
        ==> lib_ereal_le (lib_ereal (&0))
              (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_SETUP_COST_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_SETUP_COST_MONO; FINITE_EMPTY; NOT_IN_EMPTY]);;

let RH_BOSE_INSERTION_SETUP_INCREMENT = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am Js b Bm TT z w.
        rh_bose_insertion_setup r k pr t /\
        FINITE Ys /\ FINITE Is /\ FINITE Js /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!j y. j IN Js /\ y IN Ys ==> Bm j y IN ring_carrier r) /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_bose_signals r TT)) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        (!y. y IN Ys ==> rh_bose_taps r TT (z y) (rw y)) /\
        (!i. i IN Is
             ==> rh_bose_taps r TT
                   (rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys (Am i) z)
                   (a i))
        ==> lib_ereal_le
              (lib_ereal_add
                 (rh_bose_press k
                    (rh_bose_add_taps TT Js b
                       (\j. rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys
                              (Bm j) z)) pr t w)
                 (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am))
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Js)
                    (ixcase a b) (ixcase Am Bm)))`,
  REWRITE_TAC[rh_bose_insertion_setup; rh_bose_insertion_setup_cost] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RH_BOSE_MODEL_ADD_TAPS;
    RH_BOSE_LAW_AT_INCREMENT_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Scalar models.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_setup_scalar = new_definition
 `rh_bose_insertion_setup_scalar (r:A ring) (k:B ring)
     (pr:pricing)
     (t:real) (c:real^(2,1)finite_sum) (Is:idx->bool)
     (a:idx->real^(2,1)finite_sum) =
    rh_bose_insertion_setup_cost r k pr t {ixunit} (\u. c) Is a
      (\i u. ring_1 r)`;;

let RH_BOSE_INSERTION_PM_LIN_UNIT_CONST = prove
 (`!(r:A ring) TT z.
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) {ixunit}
              (\u. ring_1 r) (\u. z) = z`,
  ASM_SMT_TAC[rh_bose_signals; RH_BOSE_INSERTION_LIN_UNIT]);;

let RH_BOSE_INSERTION_PM_IXCASE_ONE = prove
 (`!(r:A ring). ixcase (\i:idx u:idx. ring_1 r) (\j u. ring_1 r) =
                (\i u. ring_1 r)`,
  REWRITE_TAC[FUN_EQ_THM; ixcase; COND_ID]);;

let RH_BOSE_INSERTION_SETUP_SCALAR_BASE = prove
 (`!(r:A ring) (k:B ring) pr t c Is a.
        rh_bose_insertion_setup r k pr t /\ FINITE Is /\
        (!i. i IN Is ==> a i = c)
        ==> rh_bose_insertion_setup_scalar r k pr t c Is a = lib_ereal (&0)`,
  ASM_SMT_TAC[rh_bose_insertion_setup_scalar; RH_BOSE_INSERTION_SETUP_COST_EQ_ZERO;
    FINITE_SING; RING_1; RH_BOSE_INSERTION_LIN_UNIT;
    rh_bose_signals]);;

let RH_BOSE_INSERTION_SETUP_SCALAR_INCREMENT = prove
 (`!(r:A ring) (k:B ring) pr t c Is a Js b TT z w.
        rh_bose_insertion_setup r k pr t /\ FINITE Is /\ FINITE Js /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_bose_taps r TT z c /\ (!i. i IN Is ==> rh_bose_taps r TT z (a i))
        ==> lib_ereal_le
              (lib_ereal_add (rh_bose_press k (rh_bose_add_taps TT Js b (\j. z))
                                pr t w)
                             (rh_bose_insertion_setup_scalar r k pr t c Is a))
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (rh_bose_insertion_setup_scalar r k pr t c (ixsum Is Js)
                    (ixcase a b)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `{ixunit}`; `(\u:idx. c):idx->real^(2,1)finite_sum`;
                 `Is:idx->bool`; `a:idx->real^(2,1)finite_sum`;
                 `(\i:idx u:idx. ring_1 r):idx->idx->A`; `Js:idx->bool`;
                 `b:idx->real^(2,1)finite_sum`;
                 `(\j:idx u:idx. ring_1 r):idx->idx->A`; `TT:(A)rh_bose`;
                 `(\u:idx. z):idx->idx->(idx->num)->A`;
                 `w:idx->(idx->num)->B`] RH_BOSE_INSERTION_SETUP_INCREMENT) THEN
  ASM_SIMP_TAC[FINITE_SING; RING_1; RH_BOSE_INSERTION_PM_LIN_UNIT_CONST;
               RH_BOSE_INSERTION_PM_IXCASE_ONE;
               rh_bose_insertion_setup_scalar]);;

(* ------------------------------------------------------------------------- *)
(* Diagonal models factor into one-row models.                               *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_PM_COORD_IN = prove
 (`!(r:A ring) y x. rh_bose_insertion_coord r y x IN ring_carrier r`,
  ASM_SMT_TAC[rh_bose_insertion_coord; RING_0; RING_1]);;

let RH_BOSE_INSERTION_PM_FORALL_IXSIGMA = prove
 (`!S (Js:idx->idx->bool) P.
        (!q. q IN ixsigma S Js ==> P q) <=>
        (!a b. a IN S /\ b IN Js a ==> P (ixpair a b))`,
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_PM_FORALL_IXSUM = prove
 (`!X Y (P:idx->bool).
        (!x. x IN ixsum X Y ==> P x) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_PM_PEEL_BIJ = prove
 (`!Ys y. ~(y IN Ys)
          ==> BIJ (ixcase (\x:idx. x) (\u:idx. y)) (ixsum Ys {ixunit})
                  (y INSERT Ys)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    RH_BOSE_INSERTION_PM_FORALL_IXSUM; TR_BASIC_IXCASE; IN_SING; FORALL_UNWIND_THM2;
    TR_BASIC_IXSUM_INJ; IN_INSERT] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `z:idx` THEN STRIP_TAC THENL
   [EXISTS_TAC `ixinr ixunit`; EXISTS_TAC `ixinl z`] THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; IN_SING; TR_BASIC_IXCASE]);;

let RH_BOSE_INSERTION_PM_LIN_COORD_VAR = prove
 (`!(r:A ring) (Ls:idx->bool) Xs Ys y (f:idx->idx).
        FINITE Ys /\ y IN Ys /\ (!y. y IN Ys ==> f y IN Xs)
        ==> rh_signal_lin r Ls Xs Ys (rh_bose_insertion_coord r y)
              (\y. rh_signal_var r Ls (f y)) =
            rh_signal_var r Ls (f y)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_LIN_COORD; RH_SIGNAL_VAR]);;

let RH_BOSE_INSERTION_PM_LIN_UNIT_VAR = prove
 (`!(r:A ring) (Ls:idx->bool) Xs (g:idx->idx).
        g ixunit IN Xs
        ==> rh_signal_lin r Ls Xs {ixunit} (\u. ring_1 r)
              (\u. rh_signal_var r Ls (g u)) =
            rh_signal_var r Ls (g ixunit)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_LIN_UNIT; RH_SIGNAL_VAR]);;

let RH_BOSE_INSERTION_PM_DIAGONAL_STEP = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Js d y.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ ~(y IN Ys) /\
        (!x. x IN y INSERT Ys ==> FINITE (Js x))
        ==> rh_bose_insertion_setup_cost r k pr t (y INSERT Ys) rw
              (ixsigma (y INSERT Ys) Js) (\q. d (ixfst q) (ixsnd q))
              (\q. rh_bose_insertion_coord r (ixfst q)) =
            lib_ereal_add
              (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsigma Ys Js)
                 (\q. d (ixfst q) (ixsnd q))
                 (\q. rh_bose_insertion_coord r (ixfst q)))
              (rh_bose_insertion_setup_scalar r k pr t (rw y) (Js y) (d y))`,
  REWRITE_TAC[rh_bose_insertion_setup; rh_bose_insertion_setup_cost;
              rh_bose_insertion_setup_scalar] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixsigma Ys (Js:idx->idx->bool)) /\
                FINITE (ixsigma (y INSERT Ys) Js) /\ FINITE ((Js:idx->idx->bool) y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSIGMA; FINITE_INSERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_LAW_AT_PRESS_ADD_MODEL; RH_BOSE_MODEL;
    RH_BOSE_INSERTION_PM_MODEL_PROJ; rh_bose_weights; FINITE_SING; RING_1] THEN
  SUBGOAL_THEN `rh_bose_weight_rename (k:B ring) {ixunit} ixinl
                  (ring_1 (rh_bose_weight_ring k {ixunit} Ys)) =
                ring_1 (rh_bose_weight_ring k {ixunit} (ixsum Ys {ixunit}))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN MATCH_MP_TAC RH_BOSE_WEIGHT_RENAME THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA THEN
  EXISTS_TAC `r:A ring` THEN
  EXISTS_TAC `ixcase (\x:idx. x) (\u:idx. (y:idx))` THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_TAPS; RH_BOSE_ADD_ROWS; RH_BOSE_MODEL;
               RH_BOSE_INSERTION_PM_ADD_PROJ; RH_BOSE_INSERTION_PM_MODEL_PROJ;
               FINITE_SING; FINITE_INSERT; TR_BASIC_FINITE_IXSUM;
               rh_bose_weights; RING_1; rh_bose_signals; RH_SIGNAL_LIN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_PM_PEEL_BIJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME;
     TR_BASIC_FINITE_IXSUM; FINITE_SING; RH_BOSE_INSERTION_PM_PEEL_BIJ; BIJ; INJ];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_TAPS_EMBEDS_IFF o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; RH_BOSE_MODEL; rh_bose_signals;
                 RH_SIGNAL_LIN; RH_BOSE_INSERTION_PM_ADD_PROJ;
                 RH_BOSE_INSERTION_PM_MODEL_PROJ];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_ROWS_EMBEDS_IFF o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MODEL; RH_BOSE_INSERTION_PM_MODEL_PROJ; o_THM;
     TR_BASIC_IXCASE; RH_BOSE_INSERTION_PM_PEEL_BIJ; BIJ; INJ];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(f o ixcase (\x:idx. x) (\u:idx. y)) o ixinl = (f:idx->idx)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; TR_BASIC_IXCASE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`;
                 `ixsigma Ys (Js:idx->idx->bool)`;
                 `\q. (d:idx->idx->real^(2,1)finite_sum) (ixfst q) (ixsnd q)`;
                 `\q. rh_bose_insertion_coord (r:A ring) (ixfst q)`;
                 `VV:(A)rh_bose`; `f:idx->idx`]
         RH_BOSE_INSERTION_MODEL_EMBEDS_IFF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_PM_COORD_IN];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(y:idx) INSERT Ys`; `rw:idx->real^(2,1)finite_sum`;
                 `ixsigma ((y:idx) INSERT Ys) (Js:idx->idx->bool)`;
                 `\q. (d:idx->idx->real^(2,1)finite_sum) (ixfst q) (ixsnd q)`;
                 `\q. rh_bose_insertion_coord (r:A ring) (ixfst q)`;
                 `VV:(A)rh_bose`; `f:idx->idx`]
         RH_BOSE_INSERTION_MODEL_EMBEDS_IFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_INSERTION_PM_COORD_IN; FINITE_INSERT] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PM_FORALL_IXSIGMA; TR_BASIC_IXPAIR; IN_SING;
    FORALL_UNWIND_THM2; o_THM; TR_BASIC_IXCASE; RH_BOSE_INSERTION_PM_ADD_PROJ;
    RH_BOSE_INSERTION_PM_MODEL_PROJ; RH_BOSE_INSERTION_PM_LIN_COORD_VAR; IN_INSERT;
    RH_BOSE_INSERTION_PM_LIN_UNIT_VAR; TR_BASIC_IXINL_IN_IXSUM; RH_SIGNAL_RENAME_VAR;
    FINITE_INSERT] THEN
  ASM_SMT_TAC[]);;

let RH_BOSE_INSERTION_PM_NEUTRAL_EREAL = prove
 (`neutral lib_ereal_add = lib_ereal (&0)`,
  ASM_SMT_TAC[neutral; LIB_EREAL_ADD_LID]);;

let RH_BOSE_INSERTION_PM_MONOIDAL_EREAL = prove
 (`monoidal lib_ereal_add`,
  REWRITE_TAC[monoidal; RH_BOSE_INSERTION_PM_NEUTRAL_EREAL; LIB_EREAL_ADD_LID] THEN
  MESON_TAC[LIB_EREAL_ADD_SYM; LIB_EREAL_ADD_ASSOC]);;

let RH_BOSE_INSERTION_PM_IXSIGMA_EMPTY = prove
 (`!(Js:idx->idx->bool). ixsigma {} Js = {}`,
  REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXSIGMA; NOT_IN_EMPTY]);;

let RH_BOSE_INSERTION_SETUP_DIAGONAL = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Js d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\
        (!y. y IN Ys ==> FINITE (Js y))
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw (ixsigma Ys Js)
              (\q. d (ixfst q) (ixsnd q))
              (\q. rh_bose_insertion_coord r (ixfst q)) =
            iterate lib_ereal_add Ys
              (\y. rh_bose_insertion_setup_scalar r k pr t (rw y) (Js y) (d y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`Ys:idx->bool`,`Ys:idx->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[MATCH_MP ITERATE_CLAUSES RH_BOSE_INSERTION_PM_MONOIDAL_EREAL] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_PM_IXSIGMA_EMPTY; RH_BOSE_INSERTION_PM_NEUTRAL_EREAL;
     RH_BOSE_INSERTION_SETUP_COST_EMPTY; FINITE_EMPTY];
    ALL_TAC] THEN
  ASM_SMT_TAC[ITERATE_CLAUSES; RH_BOSE_INSERTION_PM_MONOIDAL_EREAL; LIB_EREAL_ADD_SYM;
    RH_BOSE_INSERTION_PM_DIAGONAL_STEP]);;
