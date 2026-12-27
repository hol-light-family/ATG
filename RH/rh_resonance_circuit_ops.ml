(* ========================================================================= *)
(* Holdings of pulse vectors: monotonicity in the cell and in the view,      *)
(* closure under pointwise maps, controlled permutations, ring operations    *)
(* and finite sums; the controller holdings of a setup, the holding of the   *)
(* permuted input, of branch outputs and raw outputs, and the initial gap    *)
(* split and holding of runs.                                                *)
(*                                                                           *)
(*   RH_RESONANCE_HELD_MONO, _MONO_VIEW, _POSTCOMP, _SCRAMBLE, _ZERO, _SUB,  *)
(*   _MUL, _SIG_MAP, _SUM                                                    *)
(*   RH_RESONANCE_SETUP_HCTRL_INV, _HCTRL_COM, _HELD_B                       *)
(*   RH_RESONANCE_BRANCH_VALID_HELD_OUT, RH_RESONANCE_FORK_VALID_HELD_RAW    *)
(*   RH_RESONANCE_RUN_INITIAL, RH_RESONANCE_RUN_HELD                         *)
(*   RH_RESONANCE_BUILD_HELD_CONGR, RH_RESONANCE_CIRCUIT_MAP_GAP_CONGR (a    *)
(*   holding and a gap depend only on the values on the lanes and labels),   *)
(*   RH_RESONANCE_BUILD_INVERSE_LANE (the inverse of a lane permutation)     *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_circuit.ml. The order of cells W <= U is  *)
(* W SUBSET U; the order of the centers of two views is rh_view_le           *)
(* (rh_view_center V) (rh_view_center V'). A family of permutations of the   *)
(* lanes is pm:idx->num->num with pm e permuting the lanes for the labels e  *)
(* of V (hypothesis of RH_RESONANCE_HELD_SCRAMBLE). Sums over a finite index *)
(* set are ring_sum over a FINITE set t:I->bool. rh_resonance_sig_map is the *)
(* constant of RH/rh_resonance_sig.ml; RH_RESONANCE_HELD_SIG_MAP holds for   *)
(* any function (no ring homomorphism needed). The setup validity            *)
(* rh_resonance_setup r p V n s is a hypothesis where the proof uses the     *)
(* conditions on s.                                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_circuit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Holdings of lane vectors.                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_HELD_MONO = prove
 (`!(V:(real^2)view) U W n (x:num->idx->R).
        rh_resonance_held V U n x /\ W SUBSET U
        ==> rh_resonance_held V W n x`,
  REWRITE_TAC[rh_resonance_held] THEN MESON_TAC[RH_VIEW_HOLDS_ON_SUBSET]);;

let RH_RESONANCE_HELD_MONO_VIEW = prove
 (`!(V:(real^2)view) (V':(real^2)view) U n (x:num->idx->R).
        rh_resonance_held V U n x /\
        rh_view_le (rh_view_center V) (rh_view_center V')
        ==> rh_resonance_held V' U n x`,
  REWRITE_TAC[rh_resonance_held] THEN MESON_TAC[RH_VIEW_HOLDS_ON_MONO]);;

let RH_RESONANCE_BUILD_HELD_CONGR = prove
 (`!(V:(real^2)view) U n (x:num->idx->R) y.
        rh_resonance_held V U n x /\
        (!a e. a < n /\ e IN rh_view_carrier V ==> y a e = x a e)
        ==> rh_resonance_held V U n y`,
  ASM_SMT_TAC[rh_resonance_held; RH_VIEW_HOLDS_ON_CONGR; RH_VIEW_REL_CENTER]);;

let RH_RESONANCE_HELD_POSTCOMP = prove
 (`!(V:(real^2)view) U n (x:num->idx->R) (f:R->S).
        rh_resonance_held V U n x
        ==> rh_resonance_held V U n (\a e. f (x a e))`,
  ASM_SMT_TAC[rh_resonance_held; RH_VIEW_HOLDS_ON_MAP]);;

let RH_RESONANCE_BUILD_INVERSE_LANE = prove
 (`!(pm:idx->num->num) n e a.
        pm e permutes {j | j < n} /\ a < n ==> inverse (pm e) a < n`,
  ASM_SMT_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE]);;

let RH_RESONANCE_HELD_SCRAMBLE = prove
 (`!(V:(real^2)view) U n (x:num->idx->R) (pm:idx->num->num).
        rh_resonance_held V U n x /\
        (!e. e IN rh_view_carrier V ==> pm e permutes {j | j < n}) /\
        rh_view_holds_on (rh_view_center V) U pm
        ==> rh_resonance_held V U n (rh_resonance_scramble pm x)`,
  REWRITE_TAC[rh_resonance_held] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_holds_on (rh_view_center (V:(real^2)view)) U
     (\e. RESTRICTION {j | j < n} (\j. (x:num->idx->R) j e))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rh_view_center (V:(real^2)view)`; `U:real^2->bool`;
       `{j:num | j < n}`; `x:num->idx->R`;
       `\e. RESTRICTION {j:num | j < n} (\j. (x:num->idx->R) j e)`]
       RH_VIEW_HOLDS_ON_PI) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_view_center (V:(real^2)view)`; `U:real^2->bool`;
     `pm:idx->num->num`;
     `\e. RESTRICTION {j:num | j < n} (\j. (x:num->idx->R) j e)`;
     `\(pi:num->num) (w:num->R). w (inverse pi a)`]
     RH_VIEW_HOLDS_ON_MAP2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RH_VIEW_HOLDS_ON_CONGR)) THEN
  REWRITE_TAC[RH_VIEW_REL_CENTER; rh_resonance_scramble; RESTRICTION;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE]);;

let RH_RESONANCE_HELD_ZERO = prove
 (`!(r:R ring) (V:(real^2)view) U n.
        rh_resonance_held V U n (\a e. ring_0 r)`,
  REWRITE_TAC[rh_resonance_held; rh_view_holds_on; RH_VIEW_HOLDS_CONST]);;

let RH_RESONANCE_HELD_SUB = prove
 (`!(r:R ring) (V:(real^2)view) U n (x:num->idx->R) y.
        rh_resonance_held V U n x /\ rh_resonance_held V U n y
        ==> rh_resonance_held V U n (\a e. ring_sub r (x a e) (y a e))`,
  ASM_SIMP_TAC[rh_resonance_held; RH_VIEW_HOLDS_ON_MAP2; ETA_AX]);;

let RH_RESONANCE_HELD_MUL = prove
 (`!(r:R ring) (V:(real^2)view) U n (x:num->idx->R) y.
        rh_resonance_held V U n x /\ rh_resonance_held V U n y
        ==> rh_resonance_held V U n (\a e. ring_mul r (x a e) (y a e))`,
  ASM_SIMP_TAC[rh_resonance_held; RH_VIEW_HOLDS_ON_MAP2; ETA_AX]);;

let RH_RESONANCE_HELD_SIG_MAP = prove
 (`!(V:(real^2)view) U n (x:num->idx->R) (ph:R->S).
        rh_resonance_held V U n x
        ==> rh_resonance_held V U n (rh_resonance_sig_map ph x)`,
  REWRITE_TAC[rh_resonance_sig_map; RH_RESONANCE_HELD_POSTCOMP]);;

let RH_RESONANCE_HELD_SUM = prove
 (`!(r:R ring) (V:(real^2)view) U n (t:I->bool) (z:I->num->idx->R).
        FINITE t /\ (!i. i IN t ==> rh_resonance_held V U n (z i))
        ==> rh_resonance_held V U n (\a e. ring_sum r t (\i. z i a e))`,
  REWRITE_TAC[rh_resonance_held] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_view_center (V:(real^2)view)`; `U:real^2->bool`;
                 `t:I->bool`; `\i. (z:I->num->idx->R) i a`;
                 `\e. ring_sum (r:R ring) t (\i. (z:I->num->idx->R) i a e)`]
                RH_VIEW_HOLDS_ON_PI) THEN
  ASM_SMT_TAC[RING_SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Setups, branches, forks and runs.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_SETUP_HCTRL_INV = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s.
        rh_resonance_setup r p V n s
        ==> rh_view_holds_on (rh_view_center V) (rh_resonance_params_s p)
              (\e. inverse (rh_resonance_setup_ctrl s e))`,
  ASM_SMT_TAC[rh_resonance_setup; RH_VIEW_HOLDS_ON_MAP]);;

let RH_RESONANCE_SETUP_HCTRL_COM = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s.
        rh_resonance_setup r p V n s
        ==> rh_view_holds_on (rh_view_center V) (rh_resonance_params_kcom p)
              (rh_resonance_setup_ctrl s)`,
  REWRITE_TAC[rh_resonance_setup] THEN
  ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_SUBSET; RH_RESONANCE_PARAMS_KCOM_LE_S]);;

let RH_RESONANCE_SETUP_HELD_B = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s.
        rh_resonance_setup r p V n s
        ==> rh_resonance_held V (rh_resonance_params_kcom p) n
              (rh_resonance_setup_b s)`,
  ASM_SMT_TAC[rh_resonance_setup_b; RH_RESONANCE_HELD_SCRAMBLE;
    RH_RESONANCE_SETUP_HCTRL_COM; rh_resonance_setup; RH_RESONANCE_HELD_MONO;
    RH_RESONANCE_PARAMS_KCOM_LE_KIN]);;

let RH_RESONANCE_BRANCH_VALID_HELD_OUT = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n g poly U X Y d.
        rh_resonance_branch_valid r p V n g poly U X Y
        ==> rh_resonance_held V (rh_resonance_params_kcom p) n
              (rh_resonance_branch_out r p g d)`,
  REWRITE_TAC[rh_resonance_branch_valid] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_branch_out] THEN
  MATCH_MP_TAC RH_RESONANCE_HELD_SUM THEN
  REWRITE_TAC[rh_resonance_params_bin;
              RH_FAN_BIN_CARD] THEN
  X_GEN_TAC `i:rh_fan_bin` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_HELD_SUM THEN
  REWRITE_TAC[RH_FAN_BIN_CARD] THEN
  X_GEN_TAC `j:rh_fan_bin` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_HELD_SUM THEN
  REWRITE_TAC[RH_RESONANCE_RETAINED_FINITE; ETA_AX] THEN
  ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP; RH_RESONANCE_MEM_RETAINED;
    rh_resonance_params_bin]);;

let RH_RESONANCE_FORK_VALID_HELD_RAW = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s f a v d.
        rh_resonance_setup r p V n s /\
        rh_resonance_fork_valid r p V n f s a v
        ==> rh_resonance_held V (rh_resonance_params_kcom p) n
              (rh_resonance_fork_raw r p f (rh_resonance_setup_ctrl s) d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_fork_raw] THEN
  MATCH_MP_TAC RH_RESONANCE_HELD_SUB THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SMT_TAC[rh_resonance_fork_valid; RH_RESONANCE_HELD_SCRAMBLE;
    RH_RESONANCE_SETUP_HCTRL_COM; RH_RESONANCE_BRANCH_VALID_HELD_OUT;
    rh_resonance_setup]);;

let RH_RESONANCE_RUN_INITIAL = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s u a d v.
        rh_resonance_run r p V n s u a d v
        ==> rh_resonance_gap r p V n (rh_resonance_setup_b s) u a`,
  MATCH_MP_TAC RH_RESONANCE_RUN_INDUCT THEN SIMP_TAC[]);;

let RH_RESONANCE_RUN_HELD = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s u a d v.
        rh_resonance_run r p V n s u a d v
        ==> rh_resonance_held V (rh_resonance_params_kup p) n v`,
  MATCH_MP_TAC RH_RESONANCE_RUN_INDUCT THEN SIMP_TAC[rh_resonance_gap]);;

let RH_RESONANCE_CIRCUIT_MAP_GAP_CONGR = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n x x' u a.
        rh_resonance_gap r p V n x u a /\
        (!b e. b < n /\ e IN rh_view_carrier V ==> x' b e = x b e)
        ==> rh_resonance_gap r p V n x' u a`,
  REWRITE_TAC[rh_resonance_gap] THEN MESON_TAC[]);;
