(* ========================================================================= *)
(* Sector costs versus rates: the cost is bottom exactly on zero sectors     *)
(* (RH_GRADED_COST_EQ_BOT), otherwise it is n times the rate minus the score *)
(* (RH_GRADED_COST_EQ); lower bounds on costs give lower bounds on pressure  *)
(* (RH_GRADED_LE_PRESSURE); cost comparisons give pressure comparisons       *)
(* (RH_GRADED_PRESSURE_ADD_LE, _PRESSURE_LE_OF_COST_LE).                     *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_defs.ml, Tensor/rh_price_view_api.ml).    *)
(*  - A plane price is the predicate rh_plane_price k v P on the value       *)
(*    function P. Costs are real option: bottom is NONE, a real x is SOME x, *)
(*    the order is rh_bot_le, the sum rh_bot_add. A zero sector is the       *)
(*    negation of rh_graded_sector_nonzero.                                  *)
(*  - In the comparisons b is an array over another field with the same      *)
(*    rows and taps as a (rh_graded_x, rh_graded_i); the scores of a and b   *)
(*    agree on the degrees. The arrays satisfy rh_graded, and d ranges over  *)
(*    the degrees (rh_graded_degrees a).                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_basic.ml";;
needs "Tensor/rh_price_view_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_SECTOR_VIEW_FINITE = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_l a) /\ FINITE (rh_graded_x a) /\
        FINITE (rh_graded_i a) /\ d IN rh_graded_degrees a
        ==> FINITE (rh_view_carrier (rh_graded_sector_view a n d))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_indices;
               rh_graded_word_codes] THEN
  MATCH_MP_TAC TR_BASIC_FINITE_IXPROD THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW] THEN
  MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC RH_GRADED_WORD_FINITE_DEG THEN
  UNDISCH_TAC `d IN rh_graded_degrees (a:(A)rh_graded)` THEN
  REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_SUBSET]);;

let RH_GRADED_BOT_LE_SOME = prove
 (`(!a b. rh_bot_le (SOME a) (SOME b) <=> a <= b) /\
   (!a. ~rh_bot_le (SOME a) NONE) /\
   (!y. rh_bot_le NONE y)`,
  REWRITE_TAC[rh_bot_le; injectivity "option"; distinctness "option"] THEN
  MESON_TAC[]);;

let RH_GRADED_COST_EQ_BOT = prove
 (`!(k:A ring) v P a n d.
        rh_plane_price k v P /\ rh_graded k a /\ d IN rh_graded_degrees a
        ==> (rh_graded_cost k a P n d = NONE <=>
             ~rh_graded_sector_nonzero k a n d)`,
  ASM_SMT_TAC[rh_graded_cost; rh_graded_sector_nonzero; rh_graded;
    RH_PRICE_COST_EQ_BOT_OF_SEPARATES; rh_plane_price; rh_price;
    RH_GRADED_SECTOR_VIEW_FINITE; RH_GRADED_SECTOR_VIEW_SEPARATES; rh_graded_sector;
    RING_PRODUCT]);;

let RH_GRADED_COST_EQ = prove
 (`!(k:A ring) v P a n d.
        rh_plane_price k v P /\ rh_graded k a /\ d IN rh_graded_degrees a /\
        0 < n /\ rh_graded_sector_nonzero k a n d
        ==> rh_graded_cost k a P n d =
            SOME(&n * rh_graded_rate k a P n d - rh_graded_score a d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_COST_EQ_BOT) THEN
  ASM_REWRITE_TAC[rh_graded_rate] THEN
  MP_TAC(ISPEC `rh_graded_cost (k:A ring) a P n d` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[distinctness "option"; injectivity "option";
                                 rh_bot_unbot] THEN
  SUBGOAL_THEN `~(&n = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let RH_GRADED_COST_LOWER_IFF = prove
 (`!(k:A ring) v P a n d x.
        rh_plane_price k v P /\ rh_graded k a /\ d IN rh_graded_degrees a /\
        0 < n
        ==> (rh_bot_le (SOME(&n * x - rh_graded_score a d))
                       (rh_graded_cost k a P n d) <=>
             rh_graded_sector_nonzero k a n d /\
             x <= rh_graded_rate k a P n d)`,
  ASM_SMT_TAC[RH_GRADED_COST_EQ; RH_GRADED_BOT_LE_SOME; REAL_LE_LMUL_EQ; REAL_OF_NUM_LT;
    RH_GRADED_COST_EQ_BOT]);;

let RH_GRADED_LE_PRESSURE = prove
 (`!(k:A ring) v P a n d x.
        rh_plane_price k v P /\ rh_graded k a /\ d IN rh_graded_degrees a /\
        0 < n /\
        rh_bot_le (SOME(&n * x - rh_graded_score a d))
                  (rh_graded_cost k a P n d)
        ==> lib_ereal_le (lib_ereal x) (rh_graded_pressure k a P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_COST_LOWER_IFF) THEN
  ASM_SMT_TAC[LIB_EREAL_LE_TRANS; LIB_EREAL_LE; RH_GRADED_RATE_LE_PRESSURE]);;

let RH_GRADED_EREAL_SUP_ADD_LE = prove
 (`!ss c beta.
        (!t. t IN ss ==> ?x. t = lib_ereal x) /\
        (!x. lib_ereal x IN ss ==> lib_ereal_le (lib_ereal (x + beta)) c)
        ==> lib_ereal_le (lib_ereal_add (lib_ereal_sup ss) (lib_ereal beta)) c`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `y:real` SUBST1_TAC)) (SPEC `c:lib_ereal` LIB_EREAL_CASES) THEN
  STRIP_TAC THEN REWRITE_TAC[LIB_EREAL_LE] THENL
   [ASM_SMT_TAC[EXTENSION; LIB_EREAL_LE; LIB_EREAL_SUP_EMPTY;
     lib_ereal_add];
    ALL_TAC] THEN
  SUBGOAL_THEN `lib_ereal_le (lib_ereal_sup ss) (lib_ereal (y - beta))` MP_TAC THENL
   [ASM_SMT_TAC[LIB_EREAL_SUP; LIB_EREAL_LE];
    ALL_TAC] THEN
  SPEC_TAC(`lib_ereal_sup ss`,`s:lib_ereal`) THEN LIB_EREAL_ARITH_TAC);;

let RH_GRADED_PRESSURE_ADD_LE = prove
 (`!(k:A ring) (k':B ring) v v' P Q a b beta.
        rh_plane_price k v P /\ rh_plane_price k' v' Q /\
        rh_graded k a /\ rh_graded k' b /\
        rh_graded_x b = rh_graded_x a /\ rh_graded_i b = rh_graded_i a /\
        (!d. d IN rh_graded_degrees a
             ==> rh_graded_score a d = rh_graded_score b d) /\
        (!n d. 0 < n /\ d IN rh_graded_degrees a
               ==> rh_bot_le (rh_bot_add (rh_graded_cost k a P n d)
                                         (SOME(&n * beta)))
                             (rh_graded_cost k' b Q n d))
        ==> lib_ereal_le
              (lib_ereal_add (rh_graded_pressure k a P) (lib_ereal beta))
              (rh_graded_pressure k' b Q)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [rh_graded_pressure] THEN
  MATCH_MP_TAC RH_GRADED_EREAL_SUP_ADD_LE THEN
  ASM_SMT_TAC[RH_GRADED_LE_PRESSURE; rh_graded_degrees; RH_GRADED_COST_EQ;
    rh_bot_add]);;

let RH_GRADED_EREAL_LE_ADD = prove
 (`!x beta p.
        lib_ereal_le (lib_ereal (x - beta)) p
        ==> lib_ereal_le (lib_ereal x) (lib_ereal_add p (lib_ereal beta))`,
  LIB_EREAL_ARITH_TAC);;

let RH_GRADED_PRESSURE_LE_OF_COST_LE = prove
 (`!(k:A ring) (k':B ring) v v' P Q a b.
        rh_plane_price k v P /\ rh_plane_price k' v' Q /\
        rh_graded k a /\ rh_graded k' b /\
        rh_graded_x b = rh_graded_x a /\ rh_graded_i b = rh_graded_i a /\
        (!d. d IN rh_graded_degrees a
             ==> rh_graded_score a d = rh_graded_score b d) /\
        (!n d. 0 < n /\ d IN rh_graded_degrees a
               ==> rh_bot_le (rh_graded_cost k a P n d)
                             (rh_graded_cost k' b Q n d))
        ==> lib_ereal_le (rh_graded_pressure k a P) (rh_graded_pressure k' b Q)`,
  ASM_SMT_TAC[rh_graded_pressure; LIB_EREAL_SUP; RH_GRADED_LE_PRESSURE;
    rh_graded_degrees; RH_GRADED_COST_EQ]);;
