(* ========================================================================= *)
(* The extrusion formula of the paper for regular linear models              *)
(* (RH_BOSE_INSERTION_SETUP_COST_EXTRUDE), by a midpoint argument instead of *)
(* homogeneity. Duplicating a complete tap family with the copy translated   *)
(* by a pair d of negative intercept raises the cost by the number of rows   *)
(* times the Bose integral of the hinge of d.                                *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_proof_regular.ml,                           *)
(* RH/rh_pressure_mask_proof_model.ml).                                      *)
(*  - As in RH/rh_pressure_mask_proof_model.ml: the setup is the data pr, t  *)
(*    with rh_bose_insertion_setup r k pr t; the cost of a model is          *)
(*    rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am; the rows and the  *)
(*    taps are FINITE sets Ys, Is of idx; the form coefficients Am i y are   *)
(*    in the carrier of r.                                                   *)
(*  - A complete tap family is rh_bose_insertion_full r Ys rw Is a Am; the   *)
(*    equality of a form Am i with the coordinate form of a row is pointwise *)
(*    on Ys.                                                                 *)
(*  - The family with its translated copy is rh_bose_insertion_extrude a d   *)
(*    on the index set ixsum Is Is, with the forms ixcase Am Am.             *)
(*  - The number of rows is &(CARD Ys); the Bose integral of the hinge of d  *)
(*    is rh_bose_integral t (\p. max (rh_pair_eval d p) (&0)).               *)
(*  - Auxiliary: RH_BOSE_INSERTION_EXT_... (the midpoint bounds, with the    *)
(*    cost of the family with its copy written out;                          *)
(*    RH_BOSE_INSERTION_EXT_BOUNDED_DOUBLES is stated for a predicate P).    *)
(*    Also auxiliary and reusable: model accessors, the cost as a pressure,  *)
(*    congruences, the monoid lib_ereal_add with iterated sums of reals, and *)
(*    Bose integral lemmas (pos, finite sums; those for sub, cmul, zero and  *)
(*    mono stand in RH/rh_pressure_measure_projection.ml).                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 39 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_proof_regular.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Complete tap families and extrusion of placements.                        *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_full = new_definition
 `rh_bose_insertion_full (r:A ring) (Ys:idx->bool)
     (rw:idx->real^(2,1)finite_sum) (Is:idx->bool)
     (a:idx->real^(2,1)finite_sum) (Am:idx->idx->A) <=>
    !y. y IN Ys
        ==> ?i. i IN Is /\ a i = rw y /\
                !x. x IN Ys ==> Am i x = rh_bose_insertion_coord r y x`;;

let rh_bose_insertion_extrude = new_definition
 `rh_bose_insertion_extrude (a:idx->real^(2,1)finite_sum)
                            (d:real^(2,1)finite_sum) =
    ixcase a (\i. a i + d)`;;

let RH_BOSE_INSERTION_REGULAR_EXTRUDE = prove
 (`!(r:A ring) Ys rw Is a Am d.
        rh_bose_insertion_regular r Ys rw Is a Am /\ rh_pair_b d < &0
        ==> rh_bose_insertion_regular r Ys rw (ixsum Is Is)
              (rh_bose_insertion_extrude a d) (ixcase Am Am)`,
  REWRITE_TAC[rh_bose_insertion_regular; TR_BASIC_IN_IXSUM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ; FORALL_AND_THM;
              TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_BASIC_IXCASE]) THEN
  REWRITE_TAC[rh_bose_insertion_extrude; TR_BASIC_IXCASE] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[rh_bose_insertion_below; RH_PAIR_ADD_B]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: models, extended real sums, Bose integrals; the         *)
(* midpoint bounds.                                                          *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_EXT_MODEL_ACCESS = prove
 (`!(r:A ring) Ys rw Is a Am.
        rh_bose_label (rh_bose_model r Ys rw Is a Am) = rh_view_bot {ixunit} /\
        rh_bose_x (rh_bose_model r Ys rw Is a Am) = Ys /\
        rh_bose_i (rh_bose_model r Ys rw Is a Am) = Is /\
        rh_bose_row (rh_bose_model r Ys rw Is a Am) = RESTRICTION Ys rw /\
        rh_bose_loc (rh_bose_model r Ys rw Is a Am) = RESTRICTION Is a /\
        rh_bose_tap (rh_bose_model r Ys rw Is a Am) =
          RESTRICTION Is
            (\i. rh_signal_lin r {ixunit} Ys Ys (Am i) (rh_signal_var r {ixunit})) /\
        rh_bose_l (rh_bose_model r Ys rw Is a Am) = {ixunit}`,
  REWRITE_TAC[rh_bose_model; rh_bose_label; rh_bose_x; rh_bose_i; rh_bose_row;
              rh_bose_loc; rh_bose_tap; rh_bose_l; RH_VIEW_REL_BOT]);;

let RH_BOSE_INSERTION_EXT_MODEL_WEIGHTS = prove
 (`!(r:A ring) (k:B ring) Ys rw Is a Am.
        rh_bose_weights k (rh_bose_model r Ys rw Is a Am) =
        rh_bose_weight_ring k {ixunit} Ys`,
  REWRITE_TAC[rh_bose_weights; RH_BOSE_INSERTION_EXT_MODEL_ACCESS]);;

let RH_BOSE_INSERTION_EXT_MODEL_SIGNALS = prove
 (`!(r:A ring) Ys rw Is a Am.
        rh_bose_signals r (rh_bose_model r Ys rw Is a Am) =
        rh_signal_ring r {ixunit} Ys`,
  REWRITE_TAC[rh_bose_signals; RH_BOSE_INSERTION_EXT_MODEL_ACCESS]);;

let RH_BOSE_INSERTION_EXT_PLACE_MODEL = prove
 (`!(r:A ring) Ys r1 Is a1 Am rw a.
        rh_bose_place (rh_bose_model r Ys r1 Is a1 Am) rw a =
        rh_bose_model r Ys rw Is a Am`,
  REWRITE_TAC[rh_bose_place; RH_BOSE_INSERTION_EXT_MODEL_ACCESS; rh_bose_model]);;

let RH_BOSE_INSERTION_EXT_LIN_CONG = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (s:I->bool) c c' z.
        (!i. i IN s ==> c' i = c i)
        ==> rh_signal_lin r Ls Xs s c' z = rh_signal_lin r Ls Xs s c z`,
  MATCH_ACCEPT_TAC RH_BOSE_INSERTION_PM_LIN_CONG);;

let RH_BOSE_INSERTION_EXT_MODEL_CONG = prove
 (`!(r:A ring) Ys rw Is a Am rw' a' Am'.
        (!y. y IN Ys ==> rw' y = rw y) /\ (!i. i IN Is ==> a' i = a i) /\
        (!i y. i IN Is /\ y IN Ys ==> Am' i y = Am i y)
        ==> rh_bose_model r Ys rw' Is a' Am' = rh_bose_model r Ys rw Is a Am`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_model] THEN
  SUBGOAL_THEN `RESTRICTION Ys (rw':idx->real^(2,1)finite_sum) = RESTRICTION Ys rw /\
                RESTRICTION Is (a':idx->real^(2,1)finite_sum) = RESTRICTION Is a /\
                RESTRICTION Is (\i. rh_signal_lin (r:A ring) {ixunit} Ys Ys (Am' i)
                                      (rh_signal_var r {ixunit})) =
                RESTRICTION Is (\i. rh_signal_lin r {ixunit} Ys Ys (Am i)
                                      (rh_signal_var r {ixunit}))`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; RH_BOSE_INSERTION_EXT_LIN_CONG]);;

let RH_BOSE_INSERTION_EXT_COST_CONG = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am rw' a' Am'.
        (!y. y IN Ys ==> rw' y = rw y) /\ (!i. i IN Is ==> a' i = a i) /\
        (!i y. i IN Is /\ y IN Ys ==> Am' i y = Am i y)
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw' Is a' Am' =
            rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_insertion_setup_cost] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_EXT_MODEL_CONG THEN ASM_REWRITE_TAC[]);;

let RH_BOSE_INSERTION_EXT_MONOIDAL_EREAL = prove
 (`monoidal lib_ereal_add`,
  ASM_SMT_TAC[monoidal; RH_BOSE_INSERTION_PM_NEUTRAL_EREAL; LIB_EREAL_ADD_LID; LIB_EREAL_ADD_SYM;
    LIB_EREAL_ADD_ASSOC]);;

let RH_BOSE_INSERTION_EXT_ITERATE_EREAL = prove
 (`!(s:C->bool) f.
        FINITE s
        ==> iterate lib_ereal_add s (\y. lib_ereal (f y)) = lib_ereal (sum s f)`,
  GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ITERATE_CLAUSES; RH_BOSE_INSERTION_EXT_MONOIDAL_EREAL; SUM_CLAUSES;
           RH_BOSE_INSERTION_PM_NEUTRAL_EREAL; lib_ereal_add]);;

let RH_BOSE_INSERTION_EXT_EREAL_ADD_COE = prove
 (`!x y. lib_ereal_add (lib_ereal x) (lib_ereal y) = lib_ereal (x + y)`,
  REWRITE_TAC[lib_ereal_add]);;

let RH_BOSE_INSERTION_EXT_EREAL_HALF = prove
 (`!x. lib_ereal_add (lib_ereal_cmul (&1 / &2) x) (lib_ereal_cmul (&1 / &2) x) = x`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_cmul; lib_ereal_add] THEN
  ASM_SMT_TAC[lib_ereal_add]);;

let RH_BOSE_INSERTION_EXT_EREAL_ADD_AC = prove
 (`!m n p. lib_ereal_add m n = lib_ereal_add n m /\
           lib_ereal_add (lib_ereal_add m n) p =
           lib_ereal_add m (lib_ereal_add n p) /\
           lib_ereal_add m (lib_ereal_add n p) =
           lib_ereal_add n (lib_ereal_add m p)`,
  MESON_TAC[LIB_EREAL_ADD_SYM; LIB_EREAL_ADD_ASSOC]);;

let RH_BOSE_INSERTION_EXT_FORALL_IXSUM = prove
 (`!X Y (P:idx->bool).
        (!i. i IN ixsum X Y ==> P i) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_EXT_EXISTS_IXSUM = prove
 (`!X Y (P:idx->bool).
        (?i. i IN ixsum X Y /\ P i) <=>
        (?x. x IN X /\ P (ixinl x)) \/ (?y. y IN Y /\ P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_EXT_FORALL_IXSIGMA = prove
 (`!J B (P:idx->bool).
        (!q. q IN ixsigma J B ==> P q) <=>
        (!a b. a IN J /\ b IN B a ==> P (ixpair a b))`,
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_EXT_IXCASE_TYPING = prove
 (`!(r:A ring) (Ys:idx->bool) Is Js Am Bm.
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!j y. j IN Js /\ y IN Ys ==> Bm j y IN ring_carrier r)
        ==> (!i y. i IN ixsum Is Js /\ y IN Ys
                   ==> ixcase Am Bm i y IN ring_carrier r)`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXCASE]);;

let RH_BOSE_INSERTION_EXT_INTEGRAL_SUM = prove
 (`!t (s:C->bool) (f:C->real^2->real).
        FINITE s /\ (!i. i IN s ==> rh_bose_integrable t (f i))
        ==> rh_bose_integrable t (\p. sum s (\i. f i p)) /\
            rh_bose_integral t (\p. sum s (\i. f i p)) =
            sum s (\i. rh_bose_integral t (f i))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; RH_BOSE_INSERTION_EXT_INTEGRABLE_ZERO] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD; RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD]);;

let RH_BOSE_INSERTION_EXT_SETUP_LAW = prove
 (`!(r:A ring) (k:B ring) pr t.
        rh_bose_insertion_setup r k pr t
        ==> rh_pricing r k pr /\ &0 < t /\ rh_bose_law_at r k pr t`,
  REWRITE_TAC[rh_bose_insertion_setup]);;

let RH_BOSE_INSERTION_EXT_MODEL_TAPS_LIN = prove
 (`!(r:A ring) Ys rw Is a Am c b.
        FINITE Ys /\ FINITE Is /\ (!y. y IN Ys ==> c y IN ring_carrier r) /\
        (!y. y IN Ys
             ==> rh_bose_taps r (rh_bose_model r Ys rw Is a Am)
                   (rh_signal_var r {ixunit} y) b)
        ==> rh_bose_taps r (rh_bose_model r Ys rw Is a Am)
              (rh_signal_lin r {ixunit} Ys Ys c (rh_signal_var r {ixunit})) b`,
  ASM_SMT_TAC[RH_BOSE_TAPS_LIN; RH_BOSE_MODEL; RH_BOSE_INSERTION_EXT_MODEL_ACCESS]);;

let RH_BOSE_INSERTION_EXT_WIRES = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ rh_pair_b d < &0
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw
              (ixsigma Ys (\y. {ixunit})) (\q. rw (ixfst q) + d)
              (\q. rh_bose_insertion_coord r (ixfst q)) =
            lib_ereal (&(CARD Ys) *
                       rh_bose_integral t (\p. max (rh_pair_eval d p) (&0)))`,
  ASM_SIMP_TAC[RH_BOSE_INSERTION_SETUP_DIAGONAL; FINITE_SING; RH_BOSE_INSERTION_SETUP_WIRE;
    RH_BOSE_INSERTION_EXT_ITERATE_EREAL; SUM_CONST]);;

let RH_BOSE_INSERTION_EXT_HDOUBLE = prove
 (`!t (d:real^(2,1)finite_sum) n.
        rh_pair_b d < &0
        ==> n * rh_bose_integral t (\p. max (rh_pair_eval (d + d) p) (&0)) =
            n * rh_bose_integral t (\p. max (rh_pair_eval d p) (&0)) +
            n * rh_bose_integral t (\p. max (rh_pair_eval d p) (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_PAIR_ADD_APPLY; REAL_ARITH `max (x + x) (&0) = max x (&0) + max x (&0)`;
    RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD; RH_INTEGRABLE_PAIR_BOSE]);;

let RH_BOSE_INSERTION_EXT_EZERO = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r)
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
              (rh_bose_insertion_extrude a (vec 0)) (ixcase Am Am) =
            rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM] THEN
  CONJ_TAC THEN MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN ASM_REWRITE_TAC[];
     REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSUM;
                 RH_BOSE_INSERTION_EXT_EXISTS_IXSUM; TR_BASIC_IXCASE;
                 rh_bose_insertion_extrude; VECTOR_ADD_RID] THEN
     MESON_TAC[]]));;

let RH_BOSE_INSERTION_EXT_HLE = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose_insertion_full r Ys rw Is a Am /\ rh_pair_b d < &0
        ==> lib_ereal_le
              (lib_ereal (&(CARD Ys) *
                          rh_bose_integral t (\p. max (rh_pair_eval d p) (&0))))
              (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                 (rh_bose_insertion_extrude a d) (ixcase Am Am))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_EXT_WIRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA; FINITE_SING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_insertion_coord; RING_0; RING_1];
    MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSIGMA; TR_BASIC_IXPAIR; IN_SING;
              RH_BOSE_INSERTION_EXT_EXISTS_IXSUM; TR_BASIC_IXCASE;
              rh_bose_insertion_extrude] THEN
  ASM_SMT_TAC[rh_bose_insertion_full]);;

let RH_BOSE_INSERTION_EXT_ECOLLAPSED = prove
 (`!(r:A ring) (k:B ring) pr t Ys Is Am d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_pair_b d < &0
        ==> lib_ereal_le
              (rh_bose_insertion_setup_cost r k pr t Ys (\y. vec 0) (ixsum Is Is)
                 (rh_bose_insertion_extrude (\i. vec 0) d) (ixcase Am Am))
              (lib_ereal (&(CARD Ys) *
                          rh_bose_integral t (\p. max (rh_pair_eval d p) (&0))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `Ys:idx->bool`; `(\y. vec 0):idx->real^(2,1)finite_sum`; `d:real^(2,1)finite_sum`]
    RH_BOSE_INSERTION_EXT_WIRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA; FINITE_SING] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[rh_bose_insertion_coord; RING_0; RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSUM; TR_BASIC_IXCASE;
              rh_bose_insertion_extrude] THEN
  CONJ_TAC THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_EXT_MODEL_TAPS_LIN THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSIGMA; FINITE_SING] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_MODEL_ROW];
    MP_TAC(ISPECL [`r:A ring`; `{ixunit}`; `Ys:idx->bool`; `Ys:idx->bool`; `y:idx`;
                   `rh_signal_var (r:A ring) {ixunit}:idx->idx->(idx->num)->A`] RH_BOSE_INSERTION_LIN_COORD) THEN
    ASM_SIMP_TAC[RH_SIGNAL_VAR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_BOSE_INSERTION_MODEL_TAPS_OF_MEM THEN
    EXISTS_TAC `ixpair y ixunit` THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA; IN_SING; TR_BASIC_IXPAIR]]);;

let RH_BOSE_INSERTION_EXT_COST_CONVEX = prove
 (`!(r:A ring) (k:B ring) pr t Ys Is Am r1 r2 a1 a2 u v.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        &0 <= u /\ &0 <= v /\ u + v = &1
        ==> lib_ereal_le
              (rh_bose_insertion_setup_cost r k pr t Ys (\y. u % r1 y + v % r2 y) Is
                 (\i. u % a1 i + v % a2 i) Am)
              (lib_ereal_add
                 (lib_ereal_cmul u (rh_bose_insertion_setup_cost r k pr t Ys r1 Is a1 Am))
                 (lib_ereal_cmul v (rh_bose_insertion_setup_cost r k pr t Ys r2 Is a2 Am)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_BOSE_LAW_AT_CONVEX_FIELD o
              CONJUNCT2 o CONJUNCT2 o MATCH_MP RH_BOSE_INSERTION_EXT_SETUP_LAW) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`rh_bose_model (r:A ring) Ys r1 Is a1 Am`; `r1:idx->real^(2,1)finite_sum`;
    `r2:idx->real^(2,1)finite_sum`; `a1:idx->real^(2,1)finite_sum`;
    `a2:idx->real^(2,1)finite_sum`; `u:real`; `v:real`;
    `ring_1 (rh_bose_weights (k:B ring) (rh_bose_model (r:A ring) Ys r1 Is a1 Am))`]) THEN
  ASM_SIMP_TAC[RH_BOSE_MODEL; RH_BOSE_INSERTION_EXT_MODEL_ACCESS; FINITE_SING; RING_1;
    RH_BOSE_INSERTION_EXT_PLACE_MODEL; RH_BOSE_INSERTION_EXT_MODEL_WEIGHTS;
    rh_bose_insertion_setup_cost]);;

let RH_BOSE_INSERTION_EXT_COST_TRANSLATE = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am s.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r)
        ==> rh_bose_insertion_setup_cost r k pr t Ys (\y. rw y + s) Is
              (\i. a i + s) Am =
            rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_BOSE_LAW_AT_TRANSLATE_FIELD o
              CONJUNCT2 o CONJUNCT2 o MATCH_MP RH_BOSE_INSERTION_EXT_SETUP_LAW) THEN
  ASM_SIMP_TAC[rh_bose_insertion_setup_cost]);;

let RH_BOSE_INSERTION_EXT_HALF_EQ = prove
 (`!x y z:real^N. (&1 / &2) % x + (&1 / &2) % y = z <=> x + y = z + z`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MATCH_ACCEPT_TAC(VECTOR_ARITH
     `(&1 / &2) % x + (&1 / &2) % y = z ==> x + y = z + z:real^N`);
    MATCH_ACCEPT_TAC(VECTOR_ARITH
     `x + y = z + z ==> (&1 / &2) % x + (&1 / &2) % y = z:real^N`)]);;

let RH_BOSE_INSERTION_EXT_EMIDPOINT = prove
 (`!(r:A ring) (k:B ring) pr t Ys Is Am rw a d r1 a1 d1 r2 a2 d2.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!y. y IN Ys ==> r1 y + r2 y = rw y + rw y) /\
        (!i. i IN Is ==> a1 i + a2 i = a i + a i) /\ d1 + d2 = d + d
        ==> lib_ereal_le
              (lib_ereal_add
                 (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                    (rh_bose_insertion_extrude a d) (ixcase Am Am))
                 (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                    (rh_bose_insertion_extrude a d) (ixcase Am Am)))
              (lib_ereal_add
                 (rh_bose_insertion_setup_cost r k pr t Ys r1 (ixsum Is Is)
                    (rh_bose_insertion_extrude a1 d1) (ixcase Am Am))
                 (rh_bose_insertion_setup_cost r k pr t Ys r2 (ixsum Is Is)
                    (rh_bose_insertion_extrude a2 d2) (ixcase Am Am)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `Ys:idx->bool`; `ixsum Is Is`; `ixcase (Am:idx->idx->A) Am`;
    `r1:idx->real^(2,1)finite_sum`; `r2:idx->real^(2,1)finite_sum`;
    `rh_bose_insertion_extrude a1 d1`; `rh_bose_insertion_extrude a2 d2`;
    `&1 / &2`; `&1 / &2`] RH_BOSE_INSERTION_EXT_COST_CONVEX) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC(MESON[LIB_EREAL_LE_ADD2; LIB_EREAL_LE_TRANS]
   `x' = x /\ lib_ereal_add y y = z
    ==> lib_ereal_le x' y ==> lib_ereal_le (lib_ereal_add x x) z`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_COST_CONG THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSUM; rh_bose_insertion_extrude; TR_BASIC_IXCASE;
      RH_BOSE_INSERTION_EXT_HALF_EQ; VECTOR_ARITH `((a1:real^N) + d1) + (a2 + d2) = (a1 + a2) + (d1
      + d2)`] THEN
    VECTOR_ARITH_TAC;
    ASM_SMT_TAC[RH_BOSE_INSERTION_EXT_EREAL_ADD_AC; RH_BOSE_INSERTION_EXT_EREAL_HALF]]);;

let RH_BOSE_INSERTION_EXT_EBOUND = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_pair_b d < &0
        ==> lib_ereal_le
              (lib_ereal_add
                 (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                    (rh_bose_insertion_extrude a d) (ixcase Am Am))
                 (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                    (rh_bose_insertion_extrude a d) (ixcase Am Am)))
              (lib_ereal_add
                 (rh_bose_insertion_setup_cost r k pr t Ys (\y. rw y + rw y) Is
                    (\i. a i + a i) Am)
                 (lib_ereal
                    (&(CARD Ys) *
                     rh_bose_integral t (\p. max (rh_pair_eval d p) (&0)) +
                     &(CARD Ys) *
                     rh_bose_integral t (\p. max (rh_pair_eval d p) (&0)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `Ys:idx->bool`; `Is:idx->bool`; `Am:idx->idx->A`;
    `rw:idx->real^(2,1)finite_sum`; `a:idx->real^(2,1)finite_sum`;
    `d:real^(2,1)finite_sum`;
    `\y. (rw:idx->real^(2,1)finite_sum) y + rw y`;
    `\i. (a:idx->real^(2,1)finite_sum) i + a i`; `vec 0:real^(2,1)finite_sum`;
    `(\y. vec 0):idx->real^(2,1)finite_sum`;
    `(\i. vec 0):idx->real^(2,1)finite_sum`;
    `(d:real^(2,1)finite_sum) + d`] RH_BOSE_INSERTION_EXT_EMIDPOINT) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_RID; VECTOR_ADD_LID] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] LIB_EREAL_LE_TRANS) THEN
  MATCH_MP_TAC LIB_EREAL_LE_ADD2 THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_EXT_EZERO; LIB_EREAL_LE_REFL;
    GSYM RH_BOSE_INSERTION_EXT_HDOUBLE] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_EXT_ECOLLAPSED; RH_PAIR_ADD_B]);;

let RH_BOSE_INSERTION_EXT_EDOUBLE_LE = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose_insertion_full r Ys rw Is a Am
        ==> lib_ereal_le
              (lib_ereal_add
                 (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                    (rh_bose_insertion_extrude a (d + d)) (ixcase Am Am))
                 (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am))
              (lib_ereal_add
                 (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                    (rh_bose_insertion_extrude a d) (ixcase Am Am))
                 (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                    (rh_bose_insertion_extrude a d) (ixcase Am Am)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i y. i IN ixsum Is Is /\ y IN Ys
                      ==> ixcase (Am:idx->idx->A) Am i y IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `Ys:idx->bool`; `\y. (rw:idx->real^(2,1)finite_sum) y + d`; `Is:idx->bool`;
    `\i. (a:idx->real^(2,1)finite_sum) i + d`; `Am:idx->idx->A`; `Is:idx->bool`;
    `\i. (a:idx->real^(2,1)finite_sum) i + d + d`; `Am:idx->idx->A`;
    `rh_bose_model (r:A ring) Ys rw (ixsum Is Is) (rh_bose_insertion_extrude a d)
       (ixcase Am Am)`;
    `rh_signal_var (r:A ring) {ixunit}:idx->idx->(idx->num)->A`;
    `ring_1 (rh_bose_weight_ring (k:B ring) {ixunit} (Ys:idx->bool))`]
    RH_BOSE_INSERTION_SETUP_INCREMENT) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_EXT_MODEL_ACCESS; RH_BOSE_INSERTION_EXT_MODEL_WEIGHTS;
    RH_BOSE_INSERTION_EXT_MODEL_SIGNALS; RH_BOSE_MODEL_ADD_TAPS; RH_BOSE_MODEL;
    TR_BASIC_FINITE_IXSUM; FINITE_SING; RING_1; RH_SIGNAL_VAR;
    GSYM rh_bose_insertion_setup_cost] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `y:idx` o
        GEN_REWRITE_RULE I [rh_bose_insertion_full]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`r:A ring`; `{ixunit}`; `Ys:idx->bool`; `Ys:idx->bool`; `y:idx`;
                     `rh_signal_var (r:A ring) {ixunit}:idx->idx->(idx->num)->A`]
             RH_BOSE_INSERTION_LIN_COORD) THEN
      ASM_SIMP_TAC[RH_SIGNAL_VAR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RH_BOSE_INSERTION_MODEL_TAPS_OF_MEM THEN
      EXISTS_TAC `ixinr i:idx` THEN
      ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; rh_bose_insertion_extrude;
                      TR_BASIC_IXCASE];
      MATCH_MP_TAC RH_BOSE_INSERTION_MODEL_TAPS_OF_MEM THEN
      EXISTS_TAC `ixinr y:idx` THEN
      ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; rh_bose_insertion_extrude;
                      TR_BASIC_IXCASE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_EXT_COST_TRANSLATE] THEN
  SUBGOAL_THEN
   `rh_bose_insertion_setup_cost (r:A ring) (k:B ring) pr t Ys
      (\y. (rw:idx->real^(2,1)finite_sum) y + d) (ixsum Is Is)
      (ixcase (\i. (a:idx->real^(2,1)finite_sum) i + d) (\i. a i + d + d))
      (ixcase Am Am) =
    rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
      (rh_bose_insertion_extrude a d) (ixcase Am Am)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
      `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`; `ixsum Is Is`;
      `rh_bose_insertion_extrude a d`; `ixcase (Am:idx->idx->A) Am`;
      `d:real^(2,1)finite_sum`] RH_BOSE_INSERTION_EXT_COST_TRANSLATE) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_BOSE_INSERTION_EXT_COST_CONG THEN
    REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSUM; rh_bose_insertion_extrude;
                TR_BASIC_IXCASE; VECTOR_ADD_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LIB_EREAL_LE_TRANS) THEN
  MATCH_MP_TAC LIB_EREAL_LE_ADD2 THEN REWRITE_TAC[LIB_EREAL_LE_REFL] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSUM;
                RH_BOSE_INSERTION_EXT_EXISTS_IXSUM; TR_BASIC_IXCASE;
                rh_bose_insertion_extrude] THEN
    ASM_SMT_TAC[]]);;

let RH_BOSE_INSERTION_EXT_EDOUBLE = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose_insertion_full r Ys rw Is a Am
        ==> lib_ereal_add
              (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                 (rh_bose_insertion_extrude a (d + d)) (ixcase Am Am))
              (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am) =
            lib_ereal_add
              (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                 (rh_bose_insertion_extrude a d) (ixcase Am Am))
              (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
                 (rh_bose_insertion_extrude a d) (ixcase Am Am))`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[LIB_EREAL_LE_ANTISYM; RH_BOSE_INSERTION_EXT_EDOUBLE_LE;
    RH_BOSE_INSERTION_EXT_EMIDPOINT; VECTOR_ADD_RID; RH_BOSE_INSERTION_EXT_EZERO]);;

let RH_BOSE_INSERTION_EXT_BOUNDED_DOUBLES = prove
 (`!(P:C->bool) (f:C->real) b c.
        (!x. P x ==> b <= f x /\ f x <= c /\ ?y. P y /\ f y = f x + f x)
        ==> !x. P x ==> f x = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. ?y:C. P y /\ f y = &2 pow n * f x` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `x:C` THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_LID];
      ASM_SMT_TAC[real_pow]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM; GSYM REAL_NOT_LT] THEN CONJ_TAC THEN
  DISCH_TAC THENL
   [MP_TAC(ISPECL [`&2`; `c / (f:C->real) x`] REAL_ARCH_POW) THEN
    ASM_SMT_TAC[REAL_LT_LDIV_EQ];
    MP_TAC(ISPECL [`&2`; `--b / --((f:C->real) x)`] REAL_ARCH_POW) THEN
    ASM_SMT_TAC[REAL_LT_LDIV_EQ]]);;

let RH_BOSE_INSERTION_EXT_BELOW_DOUBLE = prove
 (`!a b:real^(2,1)finite_sum.
        rh_bose_insertion_below a b ==> rh_bose_insertion_below (a + a) (b + b)`,
  REWRITE_TAC[rh_bose_insertion_below; RH_PAIR_ADD_B] THEN
  MESON_TAC[REAL_LT_ADD2]);;

(* ------------------------------------------------------------------------- *)
(* The extrusion formula.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_SETUP_COST_EXTRUDE = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose_insertion_regular r Ys rw Is a Am /\
        rh_bose_insertion_full r Ys rw Is a Am /\
        rh_pair_b d < &0
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Is)
              (rh_bose_insertion_extrude a d) (ixcase Am Am) =
            lib_ereal_add
              (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)
              (lib_ereal (&(CARD Ys) *
                          rh_bose_integral t
                            (\p. max (rh_pair_eval d p) (&0))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i y. i IN ixsum Is Is /\ y IN Ys
                      ==> ixcase (Am:idx->idx->A) Am i y IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_SETUP_EXISTS_COST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `Ys:idx->bool`; `\y. (rw:idx->real^(2,1)finite_sum) y + rw y`; `Is:idx->bool`;
    `\i. (a:idx->real^(2,1)finite_sum) i + a i`; `Am:idx->idx->A`]
    RH_BOSE_INSERTION_SETUP_EXISTS_COST) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_bose_insertion_regular; RH_BOSE_INSERTION_EXT_BELOW_DOUBLE];
    DISCH_THEN(X_CHOOSE_TAC `c0:real`)] THEN
  SUBGOAL_THEN
   `?f. !x. rh_pair_b x < &0
            ==> rh_bose_insertion_setup_cost (r:A ring) (k:B ring) pr t Ys rw
                  (ixsum Is Is) (rh_bose_insertion_extrude a x) (ixcase Am Am) =
                lib_ereal (f x)`
  (X_CHOOSE_TAC `f:real^(2,1)finite_sum->real`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_EXISTS_COST THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_BOSE_INSERTION_REGULAR_EXTRUDE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^(2,1)finite_sum. rh_pair_b x < &0`;
    `\x:real^(2,1)finite_sum.
        (f:real^(2,1)finite_sum->real) x -
        (b0 + &(CARD(Ys:idx->bool)) *
              rh_bose_integral t (\p. max (rh_pair_eval x p) (&0)))`;
    `--b0:real`; `c0 / &2 - b0:real`] RH_BOSE_INSERTION_EXT_BOUNDED_DOUBLES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:real^(2,1)finite_sum` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_INSERTION_EXT_HLE; LIB_EREAL_LE];
      ASM_SMT_TAC[RH_BOSE_INSERTION_EXT_EBOUND; LIB_EREAL_LE; RH_BOSE_INSERTION_EXT_EREAL_ADD_COE];
      EXISTS_TAC `(x:real^(2,1)finite_sum) + x` THEN
      SUBGOAL_THEN `rh_pair_b ((x:real^(2,1)finite_sum) + x) < &0` ASSUME_TAC THENL
       [REWRITE_TAC[RH_PAIR_ADD_B] THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
        `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`; `Is:idx->bool`;
        `a:idx->real^(2,1)finite_sum`; `Am:idx->idx->A`; `x:real^(2,1)finite_sum`]
        RH_BOSE_INSERTION_EXT_EDOUBLE) THEN
      ASM_SIMP_TAC[RH_BOSE_INSERTION_EXT_EREAL_ADD_COE; LIB_EREAL_INJ] THEN
      MP_TAC(ISPECL [`t:real`; `x:real^(2,1)finite_sum`; `&(CARD(Ys:idx->bool))`]
         RH_BOSE_INSERTION_EXT_HDOUBLE) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ASM_SMT_TAC[RH_BOSE_INSERTION_EXT_EREAL_ADD_COE]]);;
