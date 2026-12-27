(* ========================================================================= *)
(* The scalar formula, for the proof of the mask theorem                     *)
(* (RH_BOSE_INSERTION_SETUP_SCALAR_EQ). For a regular model with one row,    *)
(* tapped only along the coordinate form (including a distinguished tap at   *)
(* the row's own placement), the cost is the Bose integral of the excess of  *)
(* the tap envelope over the row (extrusion and the sandwich principle       *)
(* RH_EQ_INTEGRAL_BOSE). Consequence: the upper bound for adding taps of a   *)
(* signal some of whose taps are already available                           *)
(* (RH_BOSE_INSERTION_SETUP_LE_ADD_EXCESS).                                  *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_proof_box.ml,                               *)
(* RH/rh_pressure_measure_sandwich.ml, RH/rh_pressure_mask_integrable.ml).   *)
(*  - The tap envelope rh_bose_insertion_env s a is the finite sup           *)
(*    (rh_pl_finset_sup) of the affine functions of a family of pairs, for   *)
(*    an index set s of any type (FINITE and nonempty in the lemmas); a      *)
(*    distinguished top tap is rh_bose_insertion_top_tap s a c, the          *)
(*    conjunction of two conditions: some a i is c, and every a i is below   *)
(*    c (rh_bose_insertion_below). Both are polymorphic in the index type;   *)
(*    the tap index sets of models and systems are sets of idx.              *)
(*  - That s is not empty is omitted where rh_bose_insertion_top_tap s a c   *)
(*    holds (its first conjunct gives an element); elsewhere it is           *)
(*    ~(s = {}).                                                             *)
(*  - For all p near 0 is written                                            *)
(*    ?e. &0 < e /\ !p. norm p < e ==> ... (as in RH_EQ_INTEGRAL_BOSE).      *)
(*  - The scalar model is rh_bose_insertion_setup_scalar r k pr t c Is a;    *)
(*    the Bose integral of (f p - g p)^+ is                                  *)
(*    rh_bose_integral t (\p. max (f p - g p) (&0)); the value of a pair c   *)
(*    at p is rh_pair_eval c p and the pair as a piecewise affine function   *)
(*    is rh_pair_pl c.                                                       *)
(*  - RH_BOSE_INSERTION_SETUP_LE_ADD_EXCESS assumes a valid system with      *)
(*    FINITE labels and rows, the signal z and the weight w in their rings.  *)
(*  - Auxiliary lemmas RH_BOSE_INSERTION_SC_...: the envelope as a real      *)
(*    finite sup, near-zero comparison of two pairs, regularity of scalar    *)
(*    models, boxes of a nonempty index set, the real order as the order of  *)
(*    extended reals, cancellation in the extended reals.                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_proof_box.ml";;
needs "RH/rh_pressure_mask_integrable.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
needs "RH/rh_pressure_measure_sandwich.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tap envelopes.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_env = new_definition
 `rh_bose_insertion_env (s:C->bool) (a:C->real^(2,1)finite_sum) =
    rh_pl_finset_sup s (\i. rh_pair_pl (a i))`;;

let RH_BOSE_INSERTION_SC_ENV_APPLY = prove
 (`!(s:C->bool) (a:C->real^(2,1)finite_sum) p.
        FINITE s /\ ~(s = {})
        ==> rh_pl_fun (rh_bose_insertion_env s a) p =
            rh_fin_sup s (\i. rh_pair_eval (a i) p)`,
  SIMP_TAC[rh_bose_insertion_env; RH_PL_FIN_SUP_APPLY; RH_PAIR_PL_APPLY]);;

let RH_BOSE_INSERTION_LE_ENV = prove
 (`!(s:C->bool) (a:C->real^(2,1)finite_sum) i.
        FINITE s /\ i IN s
        ==> rh_pl_le (rh_pair_pl (a i)) (rh_bose_insertion_env s a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_insertion_env] THEN
  ASM_SMT_TAC[RH_PL_LE_FIN_SUP]);;

let RH_BOSE_INSERTION_ENV_LE = prove
 (`!(s:C->bool) (a:C->real^(2,1)finite_sum) p b.
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> rh_pair_eval (a i) p <= b)
        ==> rh_pl_fun (rh_bose_insertion_env s a) p <= b`,
  SIMP_TAC[RH_BOSE_INSERTION_SC_ENV_APPLY; RH_FIN_SUP_LE_IFF]);;

let RH_BOSE_INSERTION_ENV_CONST = prove
 (`!(s:C->bool) (c:real^(2,1)finite_sum).
        FINITE s /\ ~(s = {})
        ==> rh_bose_insertion_env s (\i. c) = rh_pair_pl c`,
  SIMP_TAC[rh_bose_insertion_env; RH_PL_FIN_SUP_CONST]);;

let RH_BOSE_INSERTION_ENV_JOIN = prove
 (`!Is (a:idx->real^(2,1)finite_sum) Js b.
        FINITE Is /\ ~(Is = {}) /\ FINITE Js /\ ~(Js = {})
        ==> rh_bose_insertion_env (ixsum Is Js) (ixcase a b) =
            rh_pl_sup (rh_bose_insertion_env Is a) (rh_bose_insertion_env Js b)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
  SUBGOAL_THEN `FINITE (ixsum Is Js) /\ ~(ixsum Is Js = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_SC_ENV_APPLY; RH_PL_SUP_APPLY; GSYM REAL_LE_ANTISYM] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_FIN_SUP_LE_IFF; RH_BOSE_INSERTION_EXT_FORALL_IXSUM;
                 TR_BASIC_IXCASE] THEN
    ASM_SMT_TAC[RH_LE_FIN_SUP];
    REWRITE_TAC[REAL_MAX_LE] THEN CONJ_TAC THEN
    ASM_SIMP_TAC[RH_FIN_SUP_LE_IFF] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`ixsum Is Js`;
        `\i:idx. rh_pair_eval (ixcase (a:idx->real^(2,1)finite_sum) b i) P`;
        `ixinl x:idx`] RH_LE_FIN_SUP);
      MP_TAC(ISPECL [`ixsum Is Js`;
        `\i:idx. rh_pair_eval (ixcase (a:idx->real^(2,1)finite_sum) b i) P`;
        `ixinr x:idx`] RH_LE_FIN_SUP)] THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]]);;

let RH_BOSE_INSERTION_ENV_BOXED = prove
 (`!Is (a:idx->real^(2,1)finite_sum) l.
        FINITE Is /\ ~(Is = {})
        ==> rh_bose_insertion_env (rh_bose_insertion_box_index Is l)
              (rh_bose_insertion_boxed a) =
            rh_pl_add (rh_bose_insertion_env Is a) (rh_hinges l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
  FIRST_ASSUM(X_CHOOSE_TAC `i0:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `FINITE (rh_bose_insertion_box_index Is l) /\
                ~(rh_bose_insertion_box_index Is l = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_BOX_INDEX_FINITE; RH_BOSE_INSERTION_BOX_INDEX;
      RH_BOSE_INSERTION_ZERO_BOX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_SC_ENV_APPLY; RH_PL_ADD_APPLY; GSYM REAL_LE_ANTISYM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_FIN_SUP_LE_IFF; RH_BOSE_INSERTION_BOX_INDEX; RH_BOSE_INSERTION_BOXED_APPLY;
     RH_PAIR_ADD_APPLY; RH_BOSE_INSERTION_BOX_LE];
    MP_TAC(ISPECL [`l:(real^(2,1)finite_sum)list`; `P:real^2`]
      RH_BOSE_INSERTION_BOX_GREEDY) THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:real^(2,1)finite_sum` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`Is:idx->bool`;
      `\i:idx. rh_pair_eval ((a:idx->real^(2,1)finite_sum) i) P`]
      RH_EXISTS_EQ_FIN_SUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i1:idx` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RH_PAIR_ADD_APPLY; GSYM RH_BOSE_INSERTION_BOXED_APPLY] THEN
    ASM_SMT_TAC[RH_LE_FIN_SUP; RH_BOSE_INSERTION_BOX_INDEX]]);;

(* ------------------------------------------------------------------------- *)
(* Distinguished top taps.                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_top_tap = new_definition
 `rh_bose_insertion_top_tap (s:C->bool) (a:C->real^(2,1)finite_sum)
                            (c:real^(2,1)finite_sum) <=>
    (?i. i IN s /\ a i = c) /\
    (!i. i IN s ==> rh_bose_insertion_below (a i) c)`;;

let RH_BOSE_INSERTION_TOP_TAP_JOIN = prove
 (`!Is (a:idx->real^(2,1)finite_sum) c Js b.
        rh_bose_insertion_top_tap Is a c /\
        (!j. j IN Js ==> rh_bose_insertion_below (b j) c)
        ==> rh_bose_insertion_top_tap (ixsum Is Js) (ixcase a b) c`,
  REWRITE_TAC[rh_bose_insertion_top_tap] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `ixinl i:idx` THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]]);;

let RH_BOSE_INSERTION_SC_PAIR_LE_NEAR = prove
 (`!(a:real^(2,1)finite_sum) c.
        rh_bose_insertion_below a c
        ==> ?e. &0 < e /\
                !p. norm p < e ==> rh_pair_eval a p <= rh_pair_eval c p`,
  ASM_SMT_TAC[rh_bose_insertion_below; REAL_LT_01; RH_PL_EVENTUALLY_LT;
    RH_PAIR_PL_APPLY; RH_PAIR_APPLY_ZERO; VECTOR_SUB_RZERO]);;

let RH_BOSE_INSERTION_TOP_TAP_NEAR = prove
 (`!(s:C->bool) (a:C->real^(2,1)finite_sum) c.
        FINITE s /\ rh_bose_insertion_top_tap s a c
        ==> ?e. &0 < e /\
                !p. norm p < e
                    ==> rh_pl_fun (rh_pl_sub (rh_bose_insertion_env s a)
                                             (rh_pair_pl c)) p = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_insertion_top_tap] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i0:C` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?ee:C->real. !i. i IN s
        ==> &0 < ee i /\
            !p. norm p < ee i
                ==> rh_pair_eval ((a:C->real^(2,1)finite_sum) i) p <=
                    rh_pair_eval c p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM; RH_BOSE_INSERTION_SC_PAIR_LE_NEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s:C->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `inf (IMAGE (ee:C->real) s)` THEN
  ASM_SIMP_TAC[REAL_LT_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
               FORALL_IN_IMAGE] THEN
  X_GEN_TAC `p:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[RH_PL_SUB_APPLY; RH_PAIR_PL_APPLY; REAL_SUB_0] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_ENV_LE; RH_BOSE_INSERTION_LE_ENV; rh_pl_le; RH_PAIR_PL_APPLY]);;

let RH_BOSE_INSERTION_TOP_TAP_INTEGRABLE = prove
 (`!(s:C->bool) (a:C->real^(2,1)finite_sum) c t.
        FINITE s /\ rh_bose_insertion_top_tap s a c
        ==> rh_bose_integrable t
              (\p. rh_pl_fun (rh_bose_insertion_env s a) p - rh_pair_eval c p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p. rh_pl_fun (rh_bose_insertion_env (s:C->bool) a) p - rh_pair_eval c p) =
    rh_pl_fun (rh_pl_sub (rh_bose_insertion_env s a) (rh_pair_pl c))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_PL_SUB_APPLY; RH_PAIR_PL_APPLY]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_PL_INTEGRABLE_BOSE; RH_BOSE_INSERTION_TOP_TAP_NEAR]);;

(* ------------------------------------------------------------------------- *)
(* The scalar formula.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_SC_SCALAR_REGULAR = prove
 (`!(r:A ring) Is a c.
        (!i. i IN Is ==> rh_bose_insertion_below (a i) c)
        ==> rh_bose_insertion_regular r {ixunit} (\u. c) Is a (\i u. ring_1 r)`,
  SIMP_TAC[rh_bose_insertion_regular]);;

let RH_BOSE_INSERTION_SETUP_SCALAR_BOXED = prove
 (`!(r:A ring) (k:B ring) pr t Is a c l.
        rh_bose_insertion_setup r k pr t /\ FINITE Is /\
        rh_bose_insertion_top_tap Is a c /\
        (!d. MEM d l ==> rh_pair_b d < &0)
        ==> rh_bose_insertion_setup_scalar r k pr t c
              (rh_bose_insertion_box_index Is l) (rh_bose_insertion_boxed a) =
            lib_ereal_add (rh_bose_insertion_setup_scalar r k pr t c Is a)
              (lib_ereal (rh_bose_integral t (rh_pl_fun (rh_hinges l))))`,
  ASM_SIMP_TAC[rh_bose_insertion_top_tap; rh_bose_insertion_setup_scalar;
    RH_BOSE_INSERTION_SETUP_COST_BOXED; FINITE_SING; RING_1;
    RH_BOSE_INSERTION_SC_SCALAR_REGULAR; CARD_SING; REAL_MUL_LID; rh_bose_insertion_full;
    IN_SING; RH_BOSE_INSERTION_COORD_UNIT]);;

let RH_BOSE_INSERTION_SETUP_SCALAR_MONO = prove
 (`!(r:A ring) (k:B ring) pr t c Is a Js b.
        rh_bose_insertion_setup r k pr t /\
        FINITE Is /\ ~(Is = {}) /\ FINITE Js /\ ~(Js = {}) /\
        rh_pl_le (rh_bose_insertion_env Is a) (rh_bose_insertion_env Js b)
        ==> lib_ereal_le (rh_bose_insertion_setup_scalar r k pr t c Is a)
                         (rh_bose_insertion_setup_scalar r k pr t c Js b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_insertion_setup_scalar] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO THEN
  ASM_REWRITE_TAC[FINITE_SING; RING_1] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_bose_tapped (r:A ring)
      (rh_bose_model r {ixunit} (\u. c) Js b (\i u. ring_1 r))
      (rh_signal_lin r {ixunit} {ixunit} {ixunit} (\u. ring_1 r)
         (rh_signal_var r {ixunit}))
      (rh_bose_insertion_env Js b)`
  MP_TAC THENL
   [ASM_SIMP_TAC[rh_bose_insertion_env; RH_BOSE_TAPPED_SUP_PRIME; RH_BOSE_TAPS_TAPPED;
      RH_BOSE_INSERTION_MODEL_TAPS];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_bose_tapped; RH_BOSE_INSERTION_LE_ENV; rh_pl_le]);;

let RH_BOSE_INSERTION_SC_BOX_INDEX_NONEMPTY = prove
 (`!Is (l:(real^(2,1)finite_sum)list).
        ~(Is = {}) ==> ~(rh_bose_insertion_box_index Is l = {})`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_BOX_INDEX; RH_BOSE_INSERTION_ZERO_BOX]);;

let RH_BOSE_INSERTION_SC_REAL_LE_EREAL = prove
 (`!x y. x <= y <=> lib_ereal_le (lib_ereal x) (lib_ereal y)`,
  REWRITE_TAC[LIB_EREAL_LE]);;

let RH_BOSE_INSERTION_SETUP_SCALAR_EQ = prove
 (`!(r:A ring) (k:B ring) pr t Is a c.
        rh_bose_insertion_setup r k pr t /\ FINITE Is /\
        rh_bose_insertion_top_tap Is a c
        ==> rh_bose_insertion_setup_scalar r k pr t c Is a =
            lib_ereal (rh_bose_integral t
                         (\p. rh_pl_fun (rh_bose_insertion_env Is a) p -
                              rh_pair_eval c p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Is:idx->bool = {})` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_insertion_top_tap]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `{ixunit}`; `\u:idx. (c:real^(2,1)finite_sum)`; `Is:idx->bool`;
    `a:idx->real^(2,1)finite_sum`; `\i:idx u:idx. ring_1 (r:A ring)`]
    RH_BOSE_INSERTION_SETUP_EXISTS_COST) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SING; RING_1; RH_BOSE_INSERTION_SC_SCALAR_REGULAR;
     rh_bose_insertion_top_tap];
    REWRITE_TAC[GSYM rh_bose_insertion_setup_scalar] THEN
    DISCH_THEN(X_CHOOSE_TAC `v:real`)] THEN
  ASM_REWRITE_TAC[LIB_EREAL_INJ] THEN
  SUBGOAL_THEN
   `(\p. rh_pl_fun (rh_bose_insertion_env Is a) p - rh_pair_eval c p) =
    rh_pl_fun (rh_pl_sub (rh_bose_insertion_env Is (a:idx->real^(2,1)finite_sum))
                         (rh_pair_pl c))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_PL_SUB_APPLY; RH_PAIR_PL_APPLY]; ALL_TAC] THEN
  MATCH_MP_TAC RH_EQ_INTEGRAL_BOSE THEN
  CONJ_TAC THENL [ASM_MESON_TAC[rh_bose_insertion_setup]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_TOP_TAP_NEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_insertion_setup_scalar (r:A ring) (k:B ring) pr t c
      (rh_bose_insertion_box_index Is s) (rh_bose_insertion_boxed a) =
    lib_ereal (v + rh_bose_integral t (rh_pl_fun (rh_hinges s)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_INSERTION_SETUP_SCALAR_BOXED;
                 RH_BOSE_INSERTION_EXT_EREAL_ADD_COE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_insertion_setup_scalar (r:A ring) (k:B ring) pr t c
      (rh_bose_insertion_box_index {ixunit} s')
      (rh_bose_insertion_boxed (\u. c)) =
    lib_ereal (rh_bose_integral t (rh_pl_fun (rh_hinges s')))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_SETUP_SCALAR_BOXED; FINITE_SING;
     RH_BOSE_INSERTION_SETUP_SCALAR_BASE; LIB_EREAL_ADD_LID; rh_bose_insertion_top_tap;
       IN_SING];
    ALL_TAC] THEN
  REWRITE_TAC[rh_pl_le; RH_PL_ADD_APPLY; RH_PL_SUB_APPLY;
              RH_PAIR_PL_APPLY] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[RH_BOSE_INSERTION_SC_REAL_LE_EREAL] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_SCALAR_MONO THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_BOX_INDEX_FINITE; FINITE_SING;
    RH_BOSE_INSERTION_SC_BOX_INDEX_NONEMPTY; NOT_INSERT_EMPTY; RH_BOSE_INSERTION_ENV_BOXED;
    RH_PL_ADD_APPLY; RH_BOSE_INSERTION_ENV_CONST; RH_PAIR_PL_APPLY; rh_pl_le] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Adding taps of a signal with some taps available.                         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_SC_EREAL_CANCEL = prove
 (`!u v x y. lib_ereal_le (lib_ereal_add u (lib_ereal x))
                          (lib_ereal_add v (lib_ereal y))
             ==> lib_ereal_le u (lib_ereal_add v (lib_ereal (y - x)))`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; LIB_EREAL_LE] THEN REAL_ARITH_TAC);;

let RH_BOSE_INSERTION_SETUP_LE_ADD_EXCESS = prove
 (`!(r:A ring) (k:B ring) pr t TT z w (Is:idx->bool) a c Js b.
        rh_bose_insertion_setup r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE Is /\ FINITE Js /\ ~(Js = {}) /\
        rh_bose_insertion_top_tap Is a c /\
        (!j. j IN Js ==> rh_bose_insertion_below (b j) c) /\
        (!i. i IN Is ==> rh_bose_taps r TT z (a i))
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_add_taps TT Js b (\j. z)) pr t w)
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (lib_ereal
                    (rh_bose_integral t
                       (\p. max (rh_pl_fun (rh_bose_insertion_env Js b) p -
                                 rh_pl_fun (rh_bose_insertion_env Is a) p)
                                (&0)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Is:idx->bool = {}) /\ rh_bose_taps (r:A ring) TT z c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_insertion_top_tap];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_SETUP_SCALAR_INCREMENT) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_SETUP_SCALAR_EQ; TR_BASIC_FINITE_IXSUM;
    RH_BOSE_INSERTION_TOP_TAP_JOIN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_BOSE_INSERTION_SC_EREAL_CANCEL) THEN
  MATCH_MP_TAC(MESON[] `x = y ==> lib_ereal_le u (lib_ereal_add v (lib_ereal x))
                                 ==> lib_ereal_le u (lib_ereal_add v (lib_ereal y))`) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`t:real`;
    `\p. rh_pl_fun (rh_bose_insertion_env (ixsum Is Js)
                      (ixcase (a:idx->real^(2,1)finite_sum) b)) p -
         rh_pair_eval c p`;
    `\p. rh_pl_fun (rh_bose_insertion_env (Is:idx->bool)
                      (a:idx->real^(2,1)finite_sum)) p -
         rh_pair_eval c p`] RH_BOSE_INSERTION_EXT_INTEGRAL_SUB)) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_TOP_TAP_INTEGRABLE; TR_BASIC_FINITE_IXSUM;
    RH_BOSE_INSERTION_TOP_TAP_JOIN] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_ENV_JOIN; RH_PL_SUP_APPLY; FUN_EQ_THM] THEN
  REAL_ARITH_TAC);;
