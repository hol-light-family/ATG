(* ========================================================================= *)
(* Regular models and finiteness, for the proof of the mask theorem: the     *)
(* cost of a regular model is finite (RH_BOSE_INSERTION_SETUP_COST_FINITE,   *)
(* _SETUP_EXISTS_COST). A regular model has a strictly lower intercept on    *)
(* each tapped form than on each row it uses (equal pairs allowed). Tapping  *)
(* the constituent coordinates instead reduces to independent scalar         *)
(* models, which are finite by the increment principle and the cost of a     *)
(* single wire.                                                              *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_proof_model.ml,                             *)
(* RH/rh_pressure_measure_hinge.ml).                                         *)
(*  - rh_bose_insertion_below a b says that a = b or the intercept of a is   *)
(*    strictly lower (rh_pair_b a < rh_pair_b b); a regular model is         *)
(*    rh_bose_insertion_regular r Ys rw Is a Am (the ring r gives the zero   *)
(*    of the coefficients; the row and tap sets Ys, Is are explicit).        *)
(*  - The setup is the data pr, t with rh_bose_insertion_setup r k pr t;     *)
(*    the rows and the taps are FINITE sets of idx, the form coefficients    *)
(*    are in the carrier of r. The join of two families of taps is ixcase    *)
(*    over ixsum Is Js, the Bose integral of (d p)^+ is                      *)
(*    rh_bose_integral t (\p. max (rh_pair_eval d p) (&0)); x < top in the   *)
(*    extended reals is lib_ereal_lt x lib_ereal_top.                        *)
(*  - Internal: RH_BOSE_INSERTION_PR_... (bounds of extended reals below     *)
(*    lib_ereal_top, taps of linear forms with zero coefficients).           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_proof_model.ml";;
needs "RH/rh_pressure_measure_hinge.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Regularity.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_below = new_definition
 `rh_bose_insertion_below (a:real^(2,1)finite_sum) (b:real^(2,1)finite_sum) <=>
    a = b \/ rh_pair_b a < rh_pair_b b`;;

let RH_BOSE_INSERTION_BELOW_REFL = prove
 (`!a. rh_bose_insertion_below a a`,
  REWRITE_TAC[rh_bose_insertion_below]);;

let rh_bose_insertion_regular = new_definition
 `rh_bose_insertion_regular (r:A ring) (Ys:idx->bool)
     (rw:idx->real^(2,1)finite_sum) (Is:idx->bool)
     (a:idx->real^(2,1)finite_sum) (Am:idx->idx->A) <=>
    !i y. i IN Is /\ y IN Ys /\ ~(Am i y = ring_0 r)
          ==> rh_bose_insertion_below (a i) (rw y)`;;

let RH_BOSE_INSERTION_REGULAR_JOIN = prove
 (`!(r:A ring) Ys rw Is a Am Js b Bm.
        rh_bose_insertion_regular r Ys rw Is a Am /\
        rh_bose_insertion_regular r Ys rw Js b Bm
        ==> rh_bose_insertion_regular r Ys rw (ixsum Is Js) (ixcase a b)
              (ixcase Am Bm)`,
  ASM_SIMP_TAC[rh_bose_insertion_regular; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    RH_BOSE_INSERTION_PM_FORALL_IXSUM; TR_BASIC_IXCASE]);;

(* ------------------------------------------------------------------------- *)
(* Wires, joins and finiteness.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_SETUP_WIRE = prove
 (`!(r:A ring) (k:B ring) pr t c d.
        rh_bose_insertion_setup r k pr t /\ rh_pair_b d < &0
        ==> rh_bose_insertion_setup_scalar r k pr t c {ixunit} (\u. c + d) =
            lib_ereal (rh_bose_integral t (\p. max (rh_pair_eval d p) (&0)))`,
  REWRITE_TAC[rh_bose_insertion_setup; rh_bose_insertion_setup_scalar;
              rh_bose_insertion_setup_cost] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`c:real^(2,1)finite_sum`;
                              `(c:real^(2,1)finite_sum) + d`] o
              MATCH_MP RH_BOSE_LAW_AT_WIRE_FIELD) THEN
  REWRITE_TAC[RH_PAIR_ADD_B; RH_PAIR_ADD_SITE] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_INTEGRAL_PAIR_BOSE; VECTOR_ARITH `(c + d) - c:real^N = d`;
    REAL_ARITH `(a + b) - a:real = b`]);;

let RH_BOSE_INSERTION_PR_LE_TRANS = prove
 (`!s t u. lib_ereal_le t u ==> lib_ereal_le s t ==> lib_ereal_le s u`,
  MESON_TAC[LIB_EREAL_LE_TRANS]);;

let RH_BOSE_INSERTION_SETUP_COST_JOIN = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am Js b Bm.
        rh_bose_insertion_setup r k pr t /\
        FINITE Ys /\ FINITE Is /\ FINITE Js /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!j y. j IN Js /\ y IN Ys ==> Bm j y IN ring_carrier r)
        ==> lib_ereal_le
              (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Js)
                 (ixcase a b) (ixcase Am Bm))
              (lib_ereal_add (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)
                             (rh_bose_insertion_setup_cost r k pr t Ys rw Js b Bm))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`;
                 `{}:idx->bool`; `a:idx->real^(2,1)finite_sum`; `Am:idx->idx->A`;
                 `Js:idx->bool`; `b:idx->real^(2,1)finite_sum`; `Bm:idx->idx->A`;
                 `rh_bose_model (r:A ring) Ys rw Is a Am`;
                 `rh_signal_var (r:A ring) {ixunit}:idx->idx->(idx->num)->A`;
                 `ring_1 (rh_bose_weight_ring (k:B ring) {ixunit} (Ys:idx->bool))`]
         RH_BOSE_INSERTION_SETUP_INCREMENT) THEN
  ASM_SIMP_TAC[FINITE_EMPTY; NOT_IN_EMPTY; RH_BOSE_MODEL;
    RH_BOSE_INSERTION_PM_MODEL_PROJ; FINITE_SING; rh_bose_signals; rh_bose_weights;
    RING_1; RH_SIGNAL_VAR; RH_BOSE_INSERTION_MODEL_ROW;
    RH_BOSE_INSERTION_SETUP_COST_EMPTY; LIB_EREAL_ADD_LID; RH_BOSE_MODEL_ADD_TAPS;
    GSYM rh_bose_insertion_setup_cost] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_PR_LE_TRANS THEN
  MATCH_MP_TAC LIB_EREAL_LE_ADD2 THEN REWRITE_TAC[LIB_EREAL_LE_REFL] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_EMPTY] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; RH_BOSE_INSERTION_PM_FORALL_IXSUM;
              TR_BASIC_IXCASE; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[]);;

let RH_BOSE_INSERTION_PR_LT_TOP_ADD = prove
 (`!x y. lib_ereal_lt x lib_ereal_top /\ lib_ereal_lt y lib_ereal_top
         ==> lib_ereal_lt (lib_ereal_add x y) lib_ereal_top`,
  LIB_EREAL_ARITH_TAC);;

let RH_BOSE_INSERTION_PR_LE_LT_TOP = prove
 (`!x y. lib_ereal_le x y /\ lib_ereal_lt y lib_ereal_top
         ==> lib_ereal_lt x lib_ereal_top`,
  LIB_EREAL_ARITH_TAC);;

let RH_BOSE_INSERTION_PR_COE_LT_TOP = prove
 (`!c. lib_ereal_lt (lib_ereal c) lib_ereal_top`,
  LIB_EREAL_ARITH_TAC);;

let RH_BOSE_INSERTION_SETUP_SCALAR_FINITE = prove
 (`!(r:A ring) (k:B ring) pr t c Is a.
        rh_bose_insertion_setup r k pr t /\ FINITE Is /\
        (!i. i IN Is ==> rh_bose_insertion_below (a i) c)
        ==> lib_ereal_lt (rh_bose_insertion_setup_scalar r k pr t c Is a)
                         lib_ereal_top`,
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`Is:idx->bool`,`Is:idx->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_SETUP_SCALAR_BASE; FINITE_EMPTY;
     RH_BOSE_INSERTION_PR_COE_LT_TOP];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `Is:idx->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `lib_ereal_lt (rh_bose_insertion_setup_scalar (r:A ring) (k:B ring)
                  pr t c {ixunit} (\u. (a:idx->real^(2,1)finite_sum) i))
                lib_ereal_top` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_insertion_below; RH_BOSE_INSERTION_SETUP_SCALAR_BASE;
     FINITE_SING; RH_BOSE_INSERTION_PR_COE_LT_TOP; rh_bose_insertion_setup;
     rh_bose_insertion_setup_scalar; rh_bose_insertion_setup_cost;
     RH_BOSE_LAW_AT_WIRE_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_PR_LE_LT_TOP THEN
  EXISTS_TAC `lib_ereal_add
                (rh_bose_insertion_setup_scalar (r:A ring) (k:B ring) pr t c
                   {ixunit} (\u. (a:idx->real^(2,1)finite_sum) i))
                (rh_bose_insertion_setup_scalar r k pr t c Is a)` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC RH_BOSE_INSERTION_PR_LT_TOP_ADD THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[rh_bose_insertion_setup_scalar] THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_insertion_setup_cost (r:A ring) (k:B ring) pr
    t {ixunit} (\u. c) (ixsum {ixunit} Is) (ixcase (\u. (a:idx->real^(2,1)finite_sum)
    i) a) (ixcase (\i u. ring_1 r) (\i u. ring_1 r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX THEN
    ASM_SIMP_TAC[FINITE_SING; FINITE_INSERT; RING_1; RH_BOSE_INSERTION_PM_IXCASE_ONE;
      TR_BASIC_FINITE_IXSUM] THEN
    X_GEN_TAC `j:idx` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
     [EXISTS_TAC `ixinl ixunit`; EXISTS_TAC `ixinr j`] THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; IN_SING; TR_BASIC_IXCASE];
    ASM_SIMP_TAC[RH_BOSE_INSERTION_SETUP_COST_JOIN; FINITE_SING; RING_1]]);;

let RH_BOSE_INSERTION_PR_TAPS_LIN = prove
 (`!(r:A ring) TT Ls Xs (s:K->bool) c z a.
        rh_bose r TT /\ rh_bose_l TT = Ls /\ rh_bose_x TT = Xs /\ FINITE s /\
        (!i. i IN s ==> c i IN ring_carrier r) /\
        (!i. i IN s ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN s /\ ~(c i = ring_0 r) ==> rh_bose_taps r TT (z i) a)
        ==> rh_bose_taps r TT (rh_signal_lin r Ls Xs s c z) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals]) THEN
  ASM_SIMP_TAC[RH_BOSE_SIGNAL_LIN_SUM] THEN
  REWRITE_TAC[GSYM rh_bose_signals] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM rh_bose_signals]) THEN
  MATCH_MP_TAC RH_BOSE_TAPS_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(c:K->A) i = ring_0 r` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `rh_signal_c (r:A ring) (rh_bose_l TT) (\l. ring_0 r) =
                  ring_0 (rh_bose_signals r TT)` SUBST1_TAC THENL
     [REWRITE_TAC[rh_bose_signals; RH_SIGNAL_RING; rh_signal_c; POLY_CONST_0];
      ASM_SIMP_TAC[RING_MUL_LZERO; RH_BOSE_TAPS_ZERO_RULE]];
    MATCH_MP_TAC RH_BOSE_TAPS_SMUL THEN ASM_SIMP_TAC[]]);;

let RH_BOSE_INSERTION_PR_ITERATE_LT_TOP = prove
 (`!(s:K->bool) f.
        FINITE s /\ (!x. x IN s ==> lib_ereal_lt (f x) lib_ereal_top)
        ==> lib_ereal_lt (iterate lib_ereal_add s f) lib_ereal_top`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[ITERATE_CLAUSES; RH_BOSE_INSERTION_PM_MONOIDAL_EREAL;
    RH_BOSE_INSERTION_PM_NEUTRAL_EREAL; RH_BOSE_INSERTION_PR_COE_LT_TOP;
    FORALL_IN_INSERT; RH_BOSE_INSERTION_PR_LT_TOP_ADD]);;

let RH_BOSE_INSERTION_SETUP_COST_FINITE = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose_insertion_regular r Ys rw Is a Am
        ==> lib_ereal_lt (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)
                         lib_ereal_top`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Js = \y:idx. {i | i IN Is /\ ~((Am:idx->idx->A) i y = ring_0 r)}` THEN
  SUBGOAL_THEN `!y i. i IN (Js:idx->idx->bool) y <=>
                      i IN Is /\ ~((Am:idx->idx->A) i y = ring_0 r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Js" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. FINITE ((Js:idx->idx->bool) y)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ixsigma Ys (Js:idx->idx->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXSIGMA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_PR_LE_LT_TOP THEN
  EXISTS_TAC `rh_bose_insertion_setup_cost (r:A ring) (k:B ring) pr t Ys rw
                (ixsigma Ys Js) (\q. (a:idx->real^(2,1)finite_sum) (ixsnd q))
                (\q. rh_bose_insertion_coord r (ixfst q))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO THEN
    ASM_REWRITE_TAC[RH_BOSE_INSERTION_PM_COORD_IN] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_BOSE_INSERTION_PR_TAPS_LIN THEN
    ASM_SIMP_TAC[RH_BOSE_MODEL; RH_BOSE_INSERTION_PM_MODEL_PROJ; rh_bose_signals;
                 RH_SIGNAL_VAR] THEN
    X_GEN_TAC `y:idx` THEN STRIP_TAC THEN
    SUBGOAL_THEN `rh_signal_var (r:A ring) {ixunit} (y:idx)
                    :idx->(idx->num)->A =
                  rh_signal_lin r {ixunit} Ys Ys (rh_bose_insertion_coord r y)
                    (rh_signal_var r {ixunit})` SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_INSERTION_LIN_COORD; RH_SIGNAL_VAR];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_BOSE_INSERTION_MODEL_TAPS_OF_MEM THEN
    EXISTS_TAC `ixpair y i` THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`;
                 `Js:idx->idx->bool`; `\y:idx. (a:idx->real^(2,1)finite_sum)`]
         RH_BOSE_INSERTION_SETUP_DIAGONAL) THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_PR_ITERATE_LT_TOP;
    RH_BOSE_INSERTION_SETUP_SCALAR_FINITE; rh_bose_insertion_regular]);;

let RH_BOSE_INSERTION_PR_EXISTS_COE = prove
 (`!x. lib_ereal_lt x lib_ereal_top /\ lib_ereal_le (lib_ereal (&0)) x
       ==> ?c. x = lib_ereal c`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_lt; lib_ereal_le;
              LIB_EREAL_DISTINCT_ALL] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_SETUP_EXISTS_COST = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose_insertion_regular r Ys rw Is a Am
        ==> ?c. rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am =
                lib_ereal c`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_PR_EXISTS_COE; RH_BOSE_INSERTION_SETUP_COST_FINITE;
    RH_BOSE_INSERTION_SETUP_COST_NONNEG]);;
