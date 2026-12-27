(* ========================================================================= *)
(* Values supplied through a cut (a bounded probe focused with floor zero)   *)
(* and their calculus; the output cut of an angle; the gate of a frame for   *)
(* the main probes and for jets of depth one and two: the product of two     *)
(* supplied values is supplied through the output cut.                       *)
(*                                                                           *)
(* The constants.                                                            *)
(*   beal_pc_world_supplies L X W c P x   x is supplied by P through the     *)
(*                               cut c                                       *)
(*   beal_jets_output a : beal_cut        the output cut of the angle a      *)
(*                               (BEAL_JETS_OUTPUT: its two sectors)         *)
(*   beal_jets_frame_eta_val P tt s : beal_val   the constant world value of *)
(*                               the branch parameter (the world is not an   *)
(*                               argument)                                   *)
(* The theorems: the calculus of supplied values                             *)
(* (BEAL_PC_WORLD_SUPPLIES_FULL, _SUPPLIES_MONO, _SUPPLIES_CONGR,            *)
(* _SUPPLIES_ADD, _SUPPLIES_BOT, _SUPPLIES_PULL, _SUPPLIES_IMAGE,            *)
(* _SUPPLIES_SUP, _SUPPLIES_FINSET_SUP, _SUPPLIES_MUL_CONST,                 *)
(* _SUPPLIES_BOT_MUL) and the gate of a frame (BEAL_JETS_FRAME_SUPPLY_ETA,   *)
(* _CORRECT, _GATE_F, _MUL_EXPAND, _GATE_ONE, _GATE_TWO).                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A cut c:beal_cut has the sectors beal_cut_i c >= beal_cut_j c           *)
(*   (Beal/beal_cut.ml). The probe P is a bounded probe at the sector        *)
(*   beal_cut_j c; beal_pc_world_supplies L X W c P x is beal_pc_world_has W *)
(*   of the focus of P from beal_cut_j c to beal_cut_i c at the site vec 0.  *)
(* - World values: x:beal_val; x + x' is beal_pc_val_add X x x' in a family  *)
(*   of groups; in a family of rings X:I->(idx)ring the product x * y, the   *)
(*   scalar multiple d i * x i w and the sum are written pointwise with      *)
(*   ring_mul (X i), ring_add (X i) (as in BEAL_JETS_FRAME_GATE of           *)
(*   Beal/beal_jet_bounds_frame.ml).                                         *)
(* - The probe variable of BEAL_PC_WORLD_SUPPLIES_PULL is F' (F is a HOL     *)
(*   constant).                                                              *)
(* - beal_jets_output a is beal_cut_mk (beal_angle_all a)                    *)
(*   (beal_angle_mid a); that these are its sectors comes from               *)
(*   BEAL_ANGLE_MID_LE.                                                      *)
(* - beal_jets_frame_eta_val P tt s is the constant value                    *)
(*   \i w. beal_jets_frame_c tt (beal_jets_prism_eta P s) i.                 *)
(* - Frames: the block of hypotheses of Beal/beal_jet_bounds_curved.ml; the  *)
(*   strips of the gates are f, g, h (k is the number field).                *)
(* - BEAL_PC_WORLD_SUPPLIES_CONGR has the typing of the new value x';        *)
(*   _SUPPLIES_BOT, _SUPPLIES_PULL, _SUPPLIES_SUP need no world and no       *)
(*   typing of x (both sides are normalized).                                *)
(* - _SUPPLIES_FINSET_SUP: FINITE d and beal_pc_groups X (the sup may be     *)
(*   empty).                                                                 *)
(* - BEAL_JETS_FRAME_MUL_EXPAND: the values are typed in the carriers of     *)
(*   the rings.                                                              *)
(* - BEAL_JETS_FRAME_CORRECT: the equation x = x' + eta * e is an equation   *)
(*   of functions (x is typed, so it holds at every index and sample).       *)
(* Inputs: Beal/beal_cut.ml, Beal/beal_jet_bounds_jet.ml (through it the     *)
(* frames, Beal/beal_angle.ml and the laws of the probe calculus).           *)
(* Auxiliary lemmas (prefix BEAL_JB_GATE): _MUL_HOM, _ACT_HOM (the           *)
(* multiplier of a ring element and the action of a coefficient are          *)
(* additive), _GROUPS (the additive groups of a family of finite rings),     *)
(* _TAP_NORMAL (what a value of the tap at the zero site is: its world,      *)
(* typing, sector and site), _HAS_VAL (the values of a bounded probe on a    *)
(* family of rings lie in the carriers), _SUB_ADD (a ring identity),         *)
(* _SUPPLIES_RING_ADD (BEAL_PC_WORLD_SUPPLIES_ADD written with ring_add),    *)
(* _SUPPLY_SUM (BEAL_PC_WORLD_SUPPLIES_ADD with                              *)
(* BEAL_JETS_FRAME_SUPPLY_ETA), _SPLIT (BEAL_JETS_FRAME_CORRECT twice with   *)
(* BEAL_JETS_FRAME_MUL_EXPAND: the common first step of                      *)
(* BEAL_JETS_FRAME_GATE_ONE and _GATE_TWO).                                  *)
(* Arithmetic priority: real. No natural-number binder except p (fixed by    *)
(* the predicates).                                                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cut.ml";;
needs "Beal/beal_jet_bounds_jet.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Supplied through a cut.                                                   *)
(* ------------------------------------------------------------------------- *)

(* Supplied through a cut (focused with floor zero) *)
let beal_pc_world_supplies = new_definition
 `beal_pc_world_supplies (L:beal_series) (X:I->(idx)group)
                         (W:beal_pc_world) (c:beal_cut) (P:beal_probe)
                         (x:beal_val) <=>
    beal_pc_world_has W
      (beal_pc_probe_focus L (beal_cut_j c) X P (beal_cut_i c) (vec 0)) x`;;

let BEAL_PC_WORLD_SUPPLIES_FULL = prove
 (`!(L:beal_series) X W si P x.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> (beal_pc_world_supplies L X W (beal_cut_full si) P x <=>
             beal_pc_world_has W P x)`,
  ASM_SMT_TAC[beal_pc_world_supplies; BEAL_CUT_FULL_I; BEAL_CUT_FULL_J; BEAL_PC_PROBE_FOCUS_SELF;
    BEAL_PC_B_PROBE_RAW]);;

let BEAL_PC_WORLD_SUPPLIES_MONO = prove
 (`!(L:beal_series) X W c P Q x.
        beal_pc_series L /\
        beal_pc_b_probe L (beal_cut_j c) X P /\ beal_pc_b_probe L (beal_cut_j c) X Q /\
        beal_pc_world_supplies L X W c P x /\ beal_pc_probe_le Q P
        ==> beal_pc_world_supplies L X W c Q x`,
  REWRITE_TAC[beal_pc_world_supplies] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pc_probe_focus (L:beal_series) (beal_cut_j c) (X:I->(idx)group)
      (P:beal_probe) (beal_cut_i c) (vec 0)` THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_FOCUS_MONO; BEAL_CUT_LE; BEAL_PC_B_PROBE_RAW]);;

(* The value may be replaced by one that is eventually equal and typed *)
let BEAL_PC_WORLD_SUPPLIES_CONGR = prove
 (`!(L:beal_series) X W c P x x'.
        beal_pc_series L /\ beal_pc_b_probe L (beal_cut_j c) X P /\
        beal_pc_world_supplies L X W c P x /\
        beal_pc_val (\i. group_carrier (X i)) x' /\
        eventually (\i. x i = x' i) (FST L)
        ==> beal_pc_world_supplies L X W c P x'`,
  REWRITE_TAC[beal_pc_world_supplies] THEN REPEAT STRIP_TAC THEN
  BEAL_PC_APPLY_TAC[BEAL_PC_PROBE_FOCUS; BEAL_PC_B_PROBE_RAW] BEAL_PC_WORLD_HAS_CONGR);;

let BEAL_PC_WORLD_SUPPLIES_ADD = prove
 (`!(L:beal_series) X W c P x x'.
        beal_pc_series L /\ beal_pc_b_probe L (beal_cut_j c) X P /\
        beal_pc_world_supplies L X W c P x /\ beal_pc_world_supplies L X W c P x'
        ==> beal_pc_world_supplies L X W c P (beal_pc_val_add X x x')`,
  REWRITE_TAC[beal_pc_world_supplies] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_ADD THEN MAP_EVERY EXISTS_TAC [`L:beal_series`;
    `beal_cut_i c`] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_FOCUS; BEAL_PC_B_PROBE_RAW]);;

let BEAL_PC_WORLD_SUPPLIES_BOT = prove
 (`!(L:beal_series) X W c x.
        beal_pc_series L /\ beal_pc_groups X
        ==> (beal_pc_world_supplies L X W c (beal_pc_b_probe_bot L (beal_cut_j c) X) x <=>
             beal_pc_world_has W (beal_pc_probe_tap L (beal_cut_i c) X (vec 0)) x)`,
  ASM_SMT_TAC[beal_pc_world_supplies; beal_pc_b_probe_bot; BEAL_PC_PROBE_FOCUS_TAP; BEAL_CUT_LE]);;

(* Supplied by a pulled probe (F' on Y, f : X -> Y additive) *)
let BEAL_PC_WORLD_SUPPLIES_PULL = prove
 (`!(L:beal_series) X Y W c F' f x.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L (beal_cut_j c) Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> (beal_pc_world_supplies L X W c (beal_pc_b_probe_pull L (beal_cut_j c) X Y F' f) x <=>
             beal_pc_world_supplies L X W c (beal_pc_b_probe_bot L (beal_cut_j c) X) x /\
             beal_pc_world_supplies L Y W c F' (\i w. f i (x i w)))`,
  ASM_SMT_TAC[beal_pc_world_supplies; beal_pc_b_probe_pull; beal_pc_b_probe_bot;
    BEAL_PC_B_PROBE_RAW; BEAL_PC_PROBE_PULL_FOCUS; BEAL_CUT_LE; BEAL_PC_PROBE_FOCUS_TAP;
    BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_FOCUS]);;

let BEAL_PC_WORLD_SUPPLIES_IMAGE = prove
 (`!(L:beal_series) X Y W c F' f x.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L (beal_cut_j c) Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_world_supplies L X W c (beal_pc_b_probe_pull L (beal_cut_j c) X Y F' f) x
        ==> beal_pc_world_supplies L Y W c F' (\i w. f i (x i w))`,
  ASM_SMT_TAC[BEAL_PC_WORLD_SUPPLIES_PULL]);;

let BEAL_PC_WORLD_SUPPLIES_SUP = prove
 (`!(L:beal_series) X W c P Q x.
        beal_pc_series L /\
        beal_pc_b_probe L (beal_cut_j c) X P /\ beal_pc_b_probe L (beal_cut_j c) X Q
        ==> (beal_pc_world_supplies L X W c (beal_pc_probe_sup P Q) x <=>
             beal_pc_world_supplies L X W c P x /\ beal_pc_world_supplies L X W c Q x)`,
  ASM_SMT_TAC[beal_pc_world_supplies; BEAL_PC_PROBE_FOCUS_SUP; BEAL_CUT_LE; BEAL_PC_B_PROBE_RAW;
    BEAL_PC_WORLD_HAS_SUP]);;

let BEAL_PC_WORLD_SUPPLIES_FINSET_SUP = prove
 (`!(L:beal_series) X W c (d:D->bool) p x.
        beal_pc_series L /\ beal_pc_groups X /\ FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L (beal_cut_j c) X (p j)) /\
        beal_pc_world_supplies L X W c (beal_pc_b_probe_bot L (beal_cut_j c) X) x
        ==> (beal_pc_world_supplies L X W c (beal_pc_b_probe_fsup L (beal_cut_j c) X d p) x <=>
             !j. j IN d ==> beal_pc_world_supplies L X W c (p j) x)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_pc_series (L:beal_series)` THEN
  ASM_CASES_TAC `beal_pc_groups (X:I->(idx)group)` THEN
  ASM_CASES_TAC
   `beal_pc_world_supplies (L:beal_series) X W c
      (beal_pc_b_probe_bot L (beal_cut_j c) X) x` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`d:D->bool`,`d:D->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_REWRITE_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT;
                  NOT_IN_EMPTY; IN_INSERT] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_SUPPLIES_SUP; BEAL_PC_B_PROBE_FSUP]);;

let BEAL_JB_GATE_MUL_HOM = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (\x. ring_mul r a x)`,
  MATCH_ACCEPT_TAC BEAL_JB_CURVED_MUL_HOM);;

let BEAL_JB_GATE_ACT_HOM = prove
 (`!(u:(I)net) (r:R ring) X C a.
        beal_jets_coeff u r X C /\ a IN ring_carrier r
        ==> !i. group_homomorphism
                 (ring_additive_group (X i),ring_additive_group (X i))
                 (beal_jets_coeff_act X C a i)`,
  ASM_SMT_TAC[beal_jets_coeff_act; BEAL_JB_GATE_MUL_HOM; BEAL_JETS_COEFF_REP]);;

(* Multiplication by a constant (X a family of finite commutative rings) *)
let BEAL_PC_WORLD_SUPPLIES_MUL_CONST = prove
 (`!(L:beal_series) (X:I->(idx)ring) W c P x d.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_pc_b_probe L (beal_cut_j c) (\i. ring_additive_group (X i)) P /\
        beal_pc_world_supplies L (\i. ring_additive_group (X i)) W c P x /\
        beal_pc_b_probe_stable L (beal_cut_j c) X P /\
        (!i. d i IN ring_carrier (X i))
        ==> beal_pc_world_supplies L (\i. ring_additive_group (X i)) W c P
              (\i w. ring_mul (X i) (d i) (x i w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
    `\i:I. ring_additive_group ((X:I->(idx)ring) i)`; `W:beal_pc_world`;
    `c:beal_cut`; `P:beal_probe`;
    `\(i:I) x. ring_mul ((X:I->(idx)ring) i) (d i) x`; `x:beal_val`]
   BEAL_PC_WORLD_SUPPLIES_IMAGE) THEN
  ASM_SIMP_TAC[BEAL_JB_GATE_MUL_HOM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_SUPPLIES_MONO THEN
  EXISTS_TAC `P:beal_probe` THEN ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL; beal_pc_b_probe_stable;
    BEAL_JB_GATE_MUL_HOM]);;

let BEAL_JB_GATE_GROUPS = prove
 (`!(X:I->(idx)ring).
        (!i. FINITE (ring_carrier (X i)))
        ==> beal_pc_groups (\i. ring_additive_group (X i))`,
  MATCH_ACCEPT_TAC BEAL_JB_COEFFICIENTS_GROUPS);;

let BEAL_JB_GATE_TAP_NORMAL = prove
 (`!(L:beal_series) (X:I->(idx)ring) W si x.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_pc_world_has W
          (beal_pc_probe_tap L si (\i. ring_additive_group (X i)) (vec 0)) x
        ==> beal_pc_world L W /\
            (!i w. x i w IN ring_carrier (X i)) /\
            beal_pc_world_typed L W si x /\
            beal_pc_world_at L W (vec 0) x`,
  ASM_SMT_TAC[BEAL_JB_GATE_GROUPS; BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_TAP; beal_pc_world_has;
    beal_pc_val; RING_ADDITIVE_GROUP; BEAL_PC_WORLD_HAS_TAP]);;

let BEAL_PC_WORLD_SUPPLIES_BOT_MUL = prove
 (`!(L:beal_series) (X:I->(idx)ring) W c si sj x y.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_cone_sector_le si (beal_cut_i c) /\ beal_cone_sector_le sj (beal_cut_i c) /\
        beal_pc_world_has W (beal_pc_probe_tap L si (\i. ring_additive_group (X i)) (vec 0)) x /\
        beal_pc_world_has W (beal_pc_probe_tap L sj (\i. ring_additive_group (X i)) (vec 0)) y
        ==> beal_pc_world_supplies L (\i. ring_additive_group (X i)) W c
              (beal_pc_b_probe_bot L (beal_cut_j c) (\i. ring_additive_group (X i)))
              (\i w. ring_mul (X i) (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JB_GATE_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_JB_GATE_TAP_NORMAL) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `X:I->(idx)ring`; `W:beal_pc_world`; `sj:beal_sector`;
    `y:beal_val`] BEAL_JB_GATE_TAP_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SUPPLIES_BOT] THEN
  BEAL_PC_SIMP_TAC[RING_ADDITIVE_GROUP; RING_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MONO THENL
     [EXISTS_TAC `si:beal_sector`; EXISTS_TAC `sj:beal_sector`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The gate of a frame.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The gate output cut *)
let beal_jets_output = new_definition
 `beal_jets_output (a:beal_angle) =
    beal_cut_mk (beal_angle_all a) (beal_angle_mid a)`;;

(* the two sectors of the output cut *)
let BEAL_JETS_OUTPUT = prove
 (`!a. beal_cut_i (beal_jets_output a) = beal_angle_all a /\
       beal_cut_j (beal_jets_output a) = beal_angle_mid a`,
  ASM_SMT_TAC[beal_jets_output; BEAL_CUT_MK; BEAL_ANGLE_MID_LE]);;

(* The constant world value of the branch parameter *)
let beal_jets_frame_eta_val = new_definition
 `beal_jets_frame_eta_val (P:beal_prism) (tt:beal_frame)
                          (s:num#(K->complex)) =
    \(i:I) (w:beal_pc_samples).
        beal_jets_frame_c tt (beal_jets_prism_eta P s) i`;;

let BEAL_JETS_FRAME_SUPPLY_ETA = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W c s A x.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\
        beal_pc_b_probe L (beal_cut_j c) (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_world_supplies L (\i. ring_additive_group (beal_jets_frame_x tt i)) W c
          (beal_jets_coeff_star L (beal_cut_j c) (beal_jets_frame_x tt) (beal_jets_frame_c tt)
             (beal_jets_prism_eta P s) A) x
        ==> beal_pc_world_supplies L (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A
              (\i w. ring_mul (beal_jets_frame_x tt i) (beal_jets_frame_eta_val P tt s i w) (x i w))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  REWRITE_TAC[beal_jets_frame_eta_val] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_coeff_star]) THEN
  MP_TAC(ISPECL
   [`L:beal_series`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `W:beal_pc_world`; `c:beal_cut`; `A:beal_probe`;
    `beal_jets_coeff_act (beal_jets_frame_x (tt:beal_frame))
       (beal_jets_frame_c tt)
       (beal_jets_prism_eta (P:beal_prism) (s:num#(K->complex)))`;
    `x:beal_val`] BEAL_PC_WORLD_SUPPLIES_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JB_GATE_ACT_HOM THEN
    MAP_EVERY EXISTS_TAC
     [`FST(L:beal_series)`; `beal_jets_prism_ring (P:beal_prism)`] THEN
    ASM_REWRITE_TAC[] THEN BEAL_JETS_FRAME_SIDE_TAC;
    REWRITE_TAC[beal_jets_coeff_act]]);;

let BEAL_JB_GATE_SUB_ADD = prove
 (`!(r:A ring) x c.
        x IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r (ring_sub r x c) c = x`,
  RING_TAC);;

let BEAL_JETS_FRAME_CORRECT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W si s f x.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b f /\
        beal_pc_world_has W (beal_jets_frame_jet L k P b tt si s 1 f) x
        ==> ?x' e.
                beal_pc_world_has W (beal_jets_frame_f tt si f) x' /\
                beal_pc_world_has W
                  (beal_pc_probe_tap L si (\i. ring_additive_group (beal_jets_frame_x tt i)) (vec 0)) e /\
                x = (\i w. ring_add (beal_jets_frame_x tt i) (x' i w)
                             (ring_mul (beal_jets_frame_x tt i)
                                (beal_jets_frame_eta_val P tt s i w) (e i w)))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `beal_jets_frame_jet L (k:K ring) (P:beal_prism) b (tt:beal_frame) si
       s 1 f`;
    `W:beal_pc_world`; `x:beal_val`] BEAL_PC_PROBE_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW; beal_pc_world_has; BEAL_JETS_FRAME_JET];
    REWRITE_TAC[beal_pc_val; RING_ADDITIVE_GROUP] THEN STRIP_TAC] THEN
  UNDISCH_TAC
   `beal_pc_world_has W
      (beal_jets_frame_jet L (k:K ring) (P:beal_prism) b (tt:beal_frame)
         si s 1 f) x` THEN
  BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_ONE_EQ_KER; BEAL_JETS_COEFF_HAS_KER;
    beal_pc_val] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:beal_val` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`(\i w. ring_sub (beal_jets_frame_x (tt:beal_frame) i) ((x:beal_val) i w)
              (ring_mul (beal_jets_frame_x tt i)
                 (beal_jets_frame_c tt
                    (beal_jets_prism_eta (P:beal_prism)
                       (s:num#(K->complex))) i)
                 ((e:beal_val) i w))):beal_val`;
    `e:beal_val`] THEN
  ASM_SIMP_TAC[FUN_EQ_THM; beal_jets_frame_eta_val] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `w:beal_pc_samples`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_JB_GATE_SUB_ADD THEN
  BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_COEFF_REP; BEAL_JB_GATE_TAP_NORMAL]);;

(* The gate for the main probes *)
let BEAL_JETS_FRAME_GATE_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W a f g h x y.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_gate a f g h /\
        beal_pc_world_has W (beal_jets_frame_f tt (beal_angle_left a) f) x /\
        beal_pc_world_has W (beal_jets_frame_f tt (beal_angle_right a) g) y
        ==> beal_pc_world_supplies L (\i. ring_additive_group (beal_jets_frame_x tt i)) W (beal_jets_output a)
              (beal_jets_frame_f tt (beal_angle_mid a) h)
              (\i w. ring_mul (beal_jets_frame_x tt i) (x i w) (y i w))`,
  ASM_SMT_TAC[beal_pc_world_supplies; BEAL_JETS_OUTPUT; BEAL_JETS_FRAME_GATE]);;

(* An identity in the ring of world values *)
let BEAL_JETS_FRAME_MUL_EXPAND = prove
 (`!(tt:beal_frame) (d:beal_val) x x' y y' e z.
        beal_pc_val (\i. ring_carrier (beal_jets_frame_x tt i)) d /\
        beal_pc_val (\i. ring_carrier (beal_jets_frame_x tt i)) x' /\
        beal_pc_val (\i. ring_carrier (beal_jets_frame_x tt i)) y' /\
        beal_pc_val (\i. ring_carrier (beal_jets_frame_x tt i)) e /\
        beal_pc_val (\i. ring_carrier (beal_jets_frame_x tt i)) z /\
        x = (\i w. ring_add (beal_jets_frame_x tt i) (x' i w)
                     (ring_mul (beal_jets_frame_x tt i) (d i w) (e i w))) /\
        y = (\i w. ring_add (beal_jets_frame_x tt i) (y' i w)
                     (ring_mul (beal_jets_frame_x tt i) (d i w) (z i w)))
        ==> (\i w. ring_mul (beal_jets_frame_x tt i) (x i w) (y i w)) =
            (\i w. ring_add (beal_jets_frame_x tt i)
                     (ring_mul (beal_jets_frame_x tt i) (x' i w) (y' i w))
                     (ring_mul (beal_jets_frame_x tt i) (d i w)
                        (ring_add (beal_jets_frame_x tt i)
                           (ring_mul (beal_jets_frame_x tt i) (e i w) (y i w))
                           (ring_mul (beal_jets_frame_x tt i) (x' i w)
                                     (z i w)))))`,
  REWRITE_TAC[beal_pc_val] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `w:beal_pc_samples`] THEN
  MATCH_MP_TAC(RING_RULE
   `!d x' y' e z.
        d IN ring_carrier (r:idx ring) /\ x' IN ring_carrier r /\
        y' IN ring_carrier r /\ e IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r (ring_add r x' (ring_mul r d e))
                       (ring_add r y' (ring_mul r d z)) =
            ring_add r (ring_mul r x' y')
              (ring_mul r d
                 (ring_add r
                    (ring_mul r e (ring_add r y' (ring_mul r d z)))
                    (ring_mul r x' z)))`) THEN
  ASM_REWRITE_TAC[]);;

let BEAL_JB_GATE_HAS_VAL = prove
 (`!(L:beal_series) (X:I->(idx)ring) W si A x.
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) A /\
        beal_pc_world_has W A x
        ==> !i w. x i w IN ring_carrier (X i)`,
  ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; BEAL_PC_B_PROBE_RAW; beal_pc_world_has; beal_pc_val;
    RING_ADDITIVE_GROUP]);;

let BEAL_JB_GATE_SUPPLIES_RING_ADD = prove
 (`!(L:beal_series) (X:I->(idx)ring) W c A u v.
        beal_pc_series L /\
        beal_pc_b_probe L (beal_cut_j c) (\i. ring_additive_group (X i)) A /\
        beal_pc_world_supplies L (\i. ring_additive_group (X i)) W c A u /\
        beal_pc_world_supplies L (\i. ring_additive_group (X i)) W c A v
        ==> beal_pc_world_supplies L (\i. ring_additive_group (X i)) W c A
              (\i w. ring_add (X i) (u i w) (v i w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
    `W:beal_pc_world`; `c:beal_cut`; `A:beal_probe`; `u:beal_val`;
    `v:beal_val`] BEAL_PC_WORLD_SUPPLIES_ADD) THEN
  ASM_REWRITE_TAC[beal_pc_val_add; RING_ADDITIVE_GROUP]);;

let BEAL_JB_GATE_SUPPLY_SUM = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W c s
    A u v.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\
        beal_pc_b_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_world_supplies L
          (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A u /\
        beal_pc_world_supplies L
          (\i. ring_additive_group (beal_jets_frame_x tt i)) W c
          (beal_jets_coeff_star L (beal_cut_j c) (beal_jets_frame_x tt)
             (beal_jets_frame_c tt) (beal_jets_prism_eta P s) A) v
        ==> beal_pc_world_supplies L
              (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A
              (\i w. ring_add (beal_jets_frame_x tt i) (u i w)
                       (ring_mul (beal_jets_frame_x tt i)
                          (beal_jets_frame_eta_val P tt s i w) (v i w)))`,
  ASM_SIMP_TAC[BEAL_JB_GATE_SUPPLIES_RING_ADD; BEAL_JETS_FRAME_SUPPLY_ETA]);;

let BEAL_JB_GATE_SPLIT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W si sj
    s f g x y.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b f /\ beal_jets_strip b g /\
        beal_pc_world_has W (beal_jets_frame_jet L k P b tt si s 1 f) x /\
        beal_pc_world_has W (beal_jets_frame_jet L k P b tt sj s 1 g) y
        ==> ?x' e y' z.
                beal_pc_world_has W (beal_jets_frame_f tt si f) x' /\
                beal_pc_world_has W
                  (beal_pc_probe_tap L si
                     (\i. ring_additive_group (beal_jets_frame_x tt i))
                     (vec 0)) e /\
                beal_pc_world_has W (beal_jets_frame_f tt sj g) y' /\
                beal_pc_world_has W
                  (beal_pc_probe_tap L sj
                     (\i. ring_additive_group (beal_jets_frame_x tt i))
                     (vec 0)) z /\
                (\i w. ring_mul (beal_jets_frame_x tt i) (x i w) (y i w)) =
                (\i w. ring_add (beal_jets_frame_x tt i)
                         (ring_mul (beal_jets_frame_x tt i) (x' i w) (y' i w))
                         (ring_mul (beal_jets_frame_x tt i)
                            (beal_jets_frame_eta_val P tt s i w)
                            (ring_add (beal_jets_frame_x tt i)
                               (ring_mul (beal_jets_frame_x tt i)
                                  (e i w) (y i w))
                               (ring_mul (beal_jets_frame_x tt i)
                                  (x' i w) (z i w)))))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FRAME_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':beal_val` (X_CHOOSE_THEN `e:beal_val`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  MP_TAC(ISPECL [`W:beal_pc_world`; `sj:beal_sector`; `s:num#(K->complex)`; `g:real->real`;
    `y:beal_val`] (beal_jets_frame_law BEAL_JETS_FRAME_CORRECT)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':beal_val` (X_CHOOSE_THEN `z:beal_val`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN
   `(!i w. (x':beal_val) i w IN ring_carrier (beal_jets_frame_x (tt:beal_frame) i)) /\
    (!i w. (y':beal_val) i w IN ring_carrier (beal_jets_frame_x (tt:beal_frame) i)) /\
    (!i w. (e:beal_val) i w IN ring_carrier (beal_jets_frame_x (tt:beal_frame) i)) /\
    (!i w. (z:beal_val) i w IN ring_carrier (beal_jets_frame_x (tt:beal_frame) i))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JB_GATE_HAS_VAL THEN
      MAP_EVERY EXISTS_TAC
       [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
        `beal_jets_frame_f (tt:beal_frame) si f`] THEN
      ASM_SMT_TAC[BEAL_JETS_FRAME_F];
      MATCH_MP_TAC BEAL_JB_GATE_HAS_VAL THEN
      MAP_EVERY EXISTS_TAC
       [`L:beal_series`; `W:beal_pc_world`; `sj:beal_sector`;
        `beal_jets_frame_f (tt:beal_frame) sj g`] THEN
      ASM_SMT_TAC[BEAL_JETS_FRAME_F];
      ASM_SMT_TAC[BEAL_JB_GATE_TAP_NORMAL];
      ASM_SMT_TAC[BEAL_JB_GATE_TAP_NORMAL]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`x':beal_val`; `e:beal_val`; `y':beal_val`; `z:beal_val`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_MUL_EXPAND THEN
  BEAL_JETS_FRAME_SIMP_TAC[beal_pc_val; beal_jets_frame_eta_val; BEAL_JETS_COEFF_REP]);;

(* The gate for jets of depth one *)
let BEAL_JETS_FRAME_GATE_ONE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W a s f g h x y.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_gate a f g h /\
        beal_pc_world_has W (beal_jets_frame_jet L k P b tt (beal_angle_left a) s 1 f) x /\
        beal_pc_world_has W (beal_jets_frame_jet L k P b tt (beal_angle_right a) s 1 g) y
        ==> beal_pc_world_supplies L (\i. ring_additive_group (beal_jets_frame_x tt i)) W (beal_jets_output a)
              (beal_jets_frame_jet L k P b tt (beal_angle_mid a) s 1 h)
              (\i w. ring_mul (beal_jets_frame_x tt i) (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MP_TAC(ISPECL [`W:beal_pc_world`; `beal_angle_left a`; `beal_angle_right a`; `s:num#(K->complex)`;
    `f:real->real`; `g:real->real`; `x:beal_val`; `y:beal_val`]
    (beal_jets_frame_law BEAL_JB_GATE_SPLIT)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':beal_val` (X_CHOOSE_THEN `e:beal_val`
   (X_CHOOSE_THEN `y':beal_val` (X_CHOOSE_THEN `z:beal_val`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         SUBST1_TAC)))))))) THEN
  MATCH_MP_TAC(beal_jets_frame_law BEAL_JB_GATE_SUPPLY_SUM) THEN ASM_SIMP_TAC[BEAL_JETS_OUTPUT;
    BEAL_JETS_FRAME_JET] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_SUPPLIES_MONO THEN
    EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) (beal_angle_mid a) h` THEN
    ASM_SIMP_TAC[BEAL_JETS_OUTPUT; BEAL_JETS_FRAME_GATE_F; BEAL_JETS_FRAME_JET_LE;
      BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_F];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_KILL_ONE] THEN
  MATCH_MP_TAC BEAL_JB_GATE_SUPPLIES_RING_ADD THEN ASM_SIMP_TAC[BEAL_JETS_OUTPUT;
    BEAL_PC_B_PROBE_BOT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `beal_jets_frame_x (tt:beal_frame)`; `W:beal_pc_world`;
      `beal_jets_output a`; `beal_angle_left a`; `beal_angle_right a`;
      `e:beal_val`; `y:beal_val`] BEAL_PC_WORLD_SUPPLIES_BOT_MUL) THEN
    ASM_SIMP_TAC[BEAL_JETS_OUTPUT; BEAL_ANGLE_LEFT_LE; BEAL_ANGLE_RIGHT_LE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
    EXISTS_TAC
     `beal_jets_frame_jet L (k:K ring) (P:beal_prism) b (tt:beal_frame)
        (beal_angle_right a) s 1 g` THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_FLOOR; BEAL_JETS_FRAME_JET];
    MP_TAC(ISPECL
     [`L:beal_series`; `beal_jets_frame_x (tt:beal_frame)`; `W:beal_pc_world`;
      `beal_jets_output a`; `beal_angle_left a`; `beal_angle_right a`;
      `x':beal_val`; `z:beal_val`] BEAL_PC_WORLD_SUPPLIES_BOT_MUL) THEN
    ASM_SIMP_TAC[BEAL_JETS_OUTPUT; BEAL_ANGLE_LEFT_LE; BEAL_ANGLE_RIGHT_LE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
    EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) (beal_angle_left a) f` THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_FLOOR; BEAL_JETS_FRAME_F]]);;

(* The gate for jets of depth two *)
let BEAL_JETS_FRAME_GATE_TWO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W a s f g h x y.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_gate a f beal_jets_strip_bot h /\
        beal_jets_strip_gate a beal_jets_strip_bot g h /\
        beal_pc_world_has W (beal_jets_frame_jet L k P b tt (beal_angle_left a) s 1 f) x /\
        beal_pc_world_has W (beal_jets_frame_jet L k P b tt (beal_angle_right a) s 1 g) y
        ==> beal_pc_world_supplies L (\i. ring_additive_group (beal_jets_frame_x tt i)) W (beal_jets_output a)
              (beal_jets_frame_jet L k P b tt (beal_angle_mid a) s 2 h)
              (\i w. ring_mul (beal_jets_frame_x tt i) (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MP_TAC(ISPECL [`W:beal_pc_world`; `beal_angle_left a`; `beal_angle_right a`; `s:num#(K->complex)`;
    `f:real->real`; `g:real->real`; `x:beal_val`; `y:beal_val`]
    (beal_jets_frame_law BEAL_JB_GATE_SPLIT)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':beal_val` (X_CHOOSE_THEN `e:beal_val`
   (X_CHOOSE_THEN `y':beal_val` (X_CHOOSE_THEN `z:beal_val`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         SUBST1_TAC)))))))) THEN
  SUBGOAL_THEN `beal_jets_strip b beal_jets_strip_bot` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_STRIP_BOT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_has W
      (beal_jets_frame_f (tt:beal_frame) (beal_angle_right a)
         beal_jets_strip_bot) y' /\
    beal_pc_world_has W
      (beal_jets_frame_f (tt:beal_frame) (beal_angle_right a)
         beal_jets_strip_bot) z /\
    beal_pc_world_has W
      (beal_jets_frame_jet L (k:K ring) (P:beal_prism) b (tt:beal_frame)
         (beal_angle_left a) s 1 beal_jets_strip_bot) e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_F_BOT; BEAL_JETS_FRAME_JET_BOT;
     beal_pc_b_probe_bot] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
    EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) (beal_angle_right a) g` THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_FLOOR; BEAL_JETS_FRAME_F];
    ALL_TAC] THEN
  MATCH_MP_TAC(beal_jets_frame_law BEAL_JB_GATE_SUPPLY_SUM) THEN ASM_SIMP_TAC[BEAL_JETS_OUTPUT;
    BEAL_JETS_FRAME_JET] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_SUPPLIES_MONO THEN
    EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) (beal_angle_mid a) h` THEN
    ASM_SIMP_TAC[BEAL_JETS_OUTPUT; BEAL_JETS_FRAME_GATE_F; BEAL_JETS_FRAME_JET_LE;
      BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_F];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_CANCEL] THEN
  MATCH_MP_TAC BEAL_JB_GATE_SUPPLIES_RING_ADD THEN ASM_SIMP_TAC[BEAL_JETS_OUTPUT;
    BEAL_JETS_FRAME_JET] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_GATE_ONE];
    MATCH_MP_TAC BEAL_PC_WORLD_SUPPLIES_MONO THEN
    EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) (beal_angle_mid a) h` THEN
    ASM_SIMP_TAC[BEAL_JETS_OUTPUT; BEAL_JETS_FRAME_GATE_F; BEAL_JETS_FRAME_JET_LE;
      BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_F]]);;

type_invention_error := false;;
