(* ========================================================================= *)
(* The saturation of residue labels in one local model. A finite family of   *)
(* integral scalars that are fixed by the q-th power map and pairwise        *)
(* distinct modulo the maximal ideal (labels) has codes in the stage rings.  *)
(* If a band s of frequencies covers every frequency from A on up to powers  *)
(* of q, then a value whose codes have the rectangular profile on s has it   *)
(* on every interval [A,D] of bounded energy (propagation by Frobenius), and *)
(* the tap of the labels at the height t is read from one logarithmic period *)
(* at the price of the fee (card - 1) A max 0 t (BEAL_LM_SATURATION_BOUND).  *)
(*                                                                           *)
(*   beal_lm_saturation_labels Lm Y q l      l is a family of labels on Y    *)
(*     BEAL_LM_SATURATION_LABELS_MEM, _FIXED, _SEP                           *)
(*                                           its three conditions            *)
(*   beal_lm_saturation_code Lm l i y        the reduction of the label l y  *)
(*                                           in the stage ring of i          *)
(*   beal_lm_saturation_margin p Lm Y q l k  k is a margin: a positive score *)
(*                                           sufficient for label errors as  *)
(*                                           well as Witt ghost errors       *)
(*     BEAL_LM_SATURATION_MARGIN_POS         the first of its three          *)
(*                                           conditions                      *)
(*   beal_lm_saturation_cover q s A          every frequency from A on is in *)
(*                                           s up to a power of q            *)
(*   Theorems: BEAL_LM_SATURATION_LABELS_SEP_CODE, _INJ, _MARGIN;            *)
(*   BEAL_LM_SATURATION_RADIAL, _PROPAGATE, _LINE_COST, _READ_PROPAGATE,     *)
(*   _STEP, _TAP_NONPOS, _FINITE_BOUND, _BOUND.                              *)
(*                                                                           *)
(* Encoding (as the condition BEAL_SM_WINDOW_LAWS_AT_OF_WIN of               *)
(* beal_sm_window_laws in Beal/beal_profile_rules.ml, which is proved in     *)
(* Beal/beal_profile_zoom_saturation.ml from BEAL_LM_SATURATION_BOUND).      *)
(* - The local model is Lm:beal_lm with beal_lm_local_model p Lm. The index  *)
(*   set of the labels is a set Y of idx, with FINITE Y and ~(Y = {}) where  *)
(*   a statement needs them; a label family is l:idx->B, used at y IN Y      *)
(*   only; Y is the argument after the model. The ring operations of B are   *)
(*   those of beal_cone_pm_ring (beal_lm_pm Lm).                             *)
(* - beal_lm_saturation_labels is a predicate with one projection for each   *)
(*   condition; of beal_lm_saturation_margin the first condition has one.    *)
(*   beal_lm_saturation_margin has the prime p as its first argument (its    *)
(*   second condition mentions the absolute value of p, which is             *)
(*   beal_cone_pm_av (beal_lm_pm Lm) (ring_of_num (beal_cone_pm_ring         *)
(*   (beal_lm_pm Lm)) p)); the logarithm in the DEFINITION is lib_rlog       *)
(*   (equal to log for a local model, where the absolute value of p is       *)
(*   positive: BEAL_LM_AV_P_POS, LIB_RLOG_POS; the hypothesis beal_lm_h_low  *)
(*   of BEAL_LM_H_HAS_RASTER_FROB has log). Divisibility in the stage ring   *)
(*   of i is ring_divides (beal_lm_r Lm i) a b; x^(q^n) is ring_pow .. (q    *)
(*   EXP n) with n a natural number.                                         *)
(* - beal_lm_saturation_code Lm l i y is beal_lm_red Lm i (l y); as a family *)
(*   of maps of readings it is beal_lm_saturation_code Lm l                  *)
(*   (:(B)beal_lm_iota->idx->idx), typed on Y at every index                 *)
(*   (BEAL_LM_SATURATION_CODE).                                              *)
(* - beal_lm_saturation_cover q s A: the frequency r divided by the n-th     *)
(*   power of q is r / &q pow n with n a natural number. The interval [A,D]  *)
(*   is real_interval[A,D]; the tail from D on is {r | D <= r}.              *)
(* - The raster is beal_lm_raster Lm si Beal_shape_id, a screen on the       *)
(*   family (\i. ring_additive_group (beal_lm_r Lm i)) (the form of the      *)
(*   statements about Beal_shape_id: Beal/beal_profile_definitions.ml;       *)
(*   BEAL_PROF_SHAPE_ID_X converts).                                         *)
(* - The readings: the environments are the atoms                            *)
(*   (\i. beal_cone_env_atom si Y); the tap of the labels at the height a,   *)
(*   T(a), is beal_pc_read_tap (beal_lm_series Lm)                           *)
(*   (\i. beal_cone_env_atom si Y) (beal_cone_up a) (\i y. y); the reading   *)
(*   of one period, S, is beal_pc_probe_read (beal_lm_series Lm) si          *)
(*   (\i. ring_additive_group (beal_lm_r Lm i))                              *)
(*   (\i. beal_cone_env_atom si Y) (beal_lm_raster Lm si Beal_shape_id (&0)  *)
(*   (beal_prof_rise (&0) t s)) (beal_lm_saturation_code Lm l); the bounds   *)
(*   are stated with beal_pc_read_ub (beal_lm_series Lm) (atoms) R S d, d a  *)
(*   sequence (a constant c is (\i. c)); the measure mu is                   *)
(*   beal_lm_mu_shape Lm si Beal_shape_id (&1), its tail from D on is        *)
(*   beal_meas_real (..) {r | D <= r}; the number of labels is CARD Y (Y is  *)
(*   finite in every statement that mentions it).                            *)
(* - BEAL_LM_SATURATION_PROPAGATE: x has the EXPLICIT hypothesis             *)
(*   beal_pc_val (\i. Y) x: the hypothesis beal_pc_world_has .. types the    *)
(*   codes of x only, and the divisibility of a margin is known for y IN Y   *)
(*   (as in BEAL_SM_WINDOW_LAWS_AT_OF_WIN). The world is typed by the        *)
(*   hypothesis beal_pc_world_has.                                           *)
(* - The variables A, D are real numbers: A is the lower end of the cover,   *)
(*   D the upper end of the interval; they are annotated.                    *)
(* - BEAL_LM_SATURATION_LABELS_SEP_CODE, _INJ, _MARGIN have FINITE Y         *)
(*   (BEAL_LM_SATURATION_PROPAGATE has none); the statements on the readings *)
(*   (BEAL_LM_SATURATION_TYPING, _READ_PROPAGATE, _STEP, _TAP_NONPOS,        *)
(*   _FINITE_BOUND, _BOUND) have FINITE Y and ~(Y = {}).                     *)
(* - BEAL_LM_SATURATION_LABELS_INJ: injectivity of the code on Y, written    *)
(*   out.                                                                    *)
(* - BEAL_LM_SATURATION_TAP_NONPOS: the reading is a variable R with         *)
(*   beal_pc_read.                                                           *)
(* The Bose laws: the statements have the typing only                        *)
(* (beal_lm_local_model p Lm); the proof of BEAL_LM_SATURATION_STEP cites    *)
(* BEAL_BOSE_LAWS of Beal/beal_bose_existence.ml.                            *)
(* Proofs.                                                                   *)
(* - BEAL_LM_SATURATION_LABELS_SEP_CODE: BEAL_LM_EVENTUALLY_MEM_S on the     *)
(*   finite set Y, BEAL_LM_LIFT_MEM, BEAL_LM_LIFT_RED_SUB (the lift of a     *)
(*   code is within the threshold of the label), the threshold and the       *)
(*   strict case of the ultrametric inequality of the price model.           *)
(* - BEAL_LM_SATURATION_LABELS_MARGIN: BEAL_LM_G_EXISTS_SCORE at the score   *)
(*   k = min (--log (av p)) (--log M) with M < 1 a strict bound of the       *)
(*   values av (l y ^ q - l y) (BEAL_LM_SATURATION_FINITE_LT_ONE),           *)
(*   BEAL_LM_MEM_O_OF_LT, BEAL_LM_RED_MUL, _RED_POW; the divisibility of     *)
(*   x - x^(q^n) by induction on n (BEAL_LM_SATURATION_FROB_DVD; x - y       *)
(*   divides x^q - y^q in a commutative ring).                               *)
(* - BEAL_LM_SATURATION_PROPAGATE, with its step _PROPAGATE_STEP:            *)
(*   BEAL_PC_WORLD_HAS_OF_APPROX, BEAL_LM_G_APPROX_OF_COUNTABLE at the       *)
(*   sequence of the profiles beal_prof_rise a b (real_interval[A,D] INTER   *)
(*   {r | r / &q pow n IN s}), BEAL_LM_RASTER_SUP, BEAL_LM_RASTER_DEFECT,    *)
(*   BEAL_LM_H_HAS_LOW_CONGR, BEAL_LM_H_HAS_RASTER_FROB,                     *)
(*   BEAL_LM_RASTER_MONO, BEAL_LM_TAP_LE_RASTER, BEAL_PROF_IS_BAND_SUBSET,   *)
(*   BEAL_PROF_IS_BAND_ICC.                                                  *)
(* - BEAL_LM_SATURATION_LINE_COST: BEAL_LM_G_INTEGRAL_LE against the         *)
(*   indicator of {r | D <= r} times b - a (BEAL_PROF_SPECTRUM_TAIL,         *)
(*   BEAL_LM_G_COST_INT).                                                    *)
(* - BEAL_LM_SATURATION_READ_PROPAGATE: BEAL_PC_READ_LE_IFF,                 *)
(*   BEAL_PC_WORLD_SEES_SUP, _SEES_TAP, _SEES_READ, BEAL_LM_RASTER_RAISE,    *)
(*   BEAL_LM_RASTER_MONO and BEAL_LM_SATURATION_PROPAGATE.                   *)
(* - BEAL_LM_SATURATION_STEP: BEAL_LM_QUERY_LAWS_UB_TAP_READ_ASK (through    *)
(*   BEAL_BOSE_LAWS) with BEAL_LM_SATURATION_LABELS_SEP_CODE,                *)
(*   BEAL_LM_RASTER_LINE, BEAL_PC_PROBE_READ_UB, BEAL_PC_READ_UB_TRANS,      *)
(*   _UB_MONO, _UB_WEAKEN, BEAL_LM_SATURATION_READ_PROPAGATE, _LINE_COST.    *)
(* - BEAL_LM_SATURATION_FINITE_BOUND: induction on the number of steps of    *)
(*   height t / n with D * (t / n) <= k (REAL_ARCH),                         *)
(*   BEAL_PC_READ_UB_SUP_RIGHT.                                              *)
(* - BEAL_LM_SATURATION_BOUND: BEAL_LM_SATURATION_LABELS_MARGIN,             *)
(*   BEAL_PC_READ_UB_OF_APPROX and the limit of the tail beal_meas_real mu   *)
(*   {r | D <= r} as D tends to infinity (BEAL_LM_SATURATION_TAIL_SMALL, by  *)
(*   dominated convergence: BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY). *)
(* Inputs: Beal/beal_profile_product_frobenius.ml (beal_lm_h_low,            *)
(* BEAL_LM_H_HAS_LOW_CONGR, BEAL_LM_H_HAS_RASTER_FROB; through it the raster *)
(* chain: beal_lm_raster, beal_lm_g_score, beal_lm_g_cost, beal_lm_g_line,   *)
(* beal_prof_spectrum, and Beal/beal_bose.ml: the predicates of the laws).   *)
(* Uses the Bose laws. Arithmetic priority: real. The natural number         *)
(* variables q, m, n are annotated.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_product_frobenius.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Labels, their codes, margins.                                             *)
(* ------------------------------------------------------------------------- *)

(* Labels: a family of integral scalars, fixed by the q-th power map and     *)
(* pairwise distinct modulo the maximal ideal                                *)
let beal_lm_saturation_labels = new_definition
 `beal_lm_saturation_labels (Lm:beal_lm) (Y:idx->bool) (q:num) (l:idx->B) <=>
    (!y. y IN Y ==> l y IN beal_lm_o Lm) /\
    (!y. y IN Y
         ==> beal_cone_pm_av (beal_lm_pm Lm)
               (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                  (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) (l y) q)
                  (l y)) < &1) /\
    (!y y'. y IN Y /\ y' IN Y /\ ~(y = y')
            ==> beal_cone_pm_av (beal_lm_pm Lm)
                  (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) (l y) (l y')) =
                &1)`;;

let BEAL_LM_SATURATION_LABELS_MEM = prove
 (`!(Lm:beal_lm) Y (q:num) l y.
        beal_lm_saturation_labels Lm Y q l /\ y IN Y ==> l y IN beal_lm_o Lm`,
  SIMP_TAC[beal_lm_saturation_labels]);;

let BEAL_LM_SATURATION_LABELS_FIXED = prove
 (`!(Lm:beal_lm) Y (q:num) l y.
        beal_lm_saturation_labels Lm Y q l /\ y IN Y
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                 (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) (l y) q)
                 (l y)) < &1`,
  SIMP_TAC[beal_lm_saturation_labels]);;

let BEAL_LM_SATURATION_LABELS_SEP = prove
 (`!(Lm:beal_lm) Y (q:num) l y y'.
        beal_lm_saturation_labels Lm Y q l /\
        y IN Y /\ y' IN Y /\ ~(y = y')
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) (l y) (l y')) = &1`,
  SIMP_TAC[beal_lm_saturation_labels]);;

(* The codes: the reductions of the labels in the stage rings                *)
let beal_lm_saturation_code = new_definition
 `beal_lm_saturation_code (Lm:beal_lm) (l:idx->B) (i:(B)beal_lm_iota)
                          (y:idx) =
    beal_lm_red Lm i (l y)`;;

(* the codes are in the stage rings                                          *)
let BEAL_LM_SATURATION_CODE = prove
 (`!p (Lm:beal_lm) l i y.
        beal_lm_local_model p Lm
        ==> beal_lm_saturation_code Lm l i y IN ring_carrier (beal_lm_r Lm i)`,
  REWRITE_TAC[beal_lm_saturation_code] THEN MESON_TAC[BEAL_LM_RED]);;

let BEAL_LM_SATURATION_LABELS_SEP_CODE = prove
 (`!p (Lm:beal_lm) Y (q:num) l.
        beal_lm_local_model p Lm /\
        FINITE Y /\
        beal_lm_saturation_labels Lm Y q l
        ==> eventually
             (\i. !y y'. y IN Y /\ y' IN Y /\ ~(y = y')
                         ==> beal_cone_pm_av (beal_lm_pm Lm)
                               (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                                  (beal_lm_lift Lm i
                                     (beal_lm_saturation_code Lm l i y))
                                  (beal_lm_lift Lm i
                                     (beal_lm_saturation_code Lm l i y'))) =
                             &1)
             beal_lm_u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_ULTRA o
    MATCH_MP BEAL_LM_PM) THEN
  SUBGOAL_THEN
   `eventually (\i. !y. y IN Y ==> (l:idx->B) y IN beal_lm_s (Lm:beal_lm) i)
               beal_lm_u`
  MP_TAC THENL
   [ASM_CASES_TAC `Y:idx->bool = {}` THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`beal_lm_u:((B)beal_lm_iota)net`;
      `\(y:idx) (i:(B)beal_lm_iota). (l:idx->B) y IN beal_lm_s (Lm:beal_lm) i`;
      `Y:idx->bool`] EVENTUALLY_FORALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_EVENTUALLY_MEM_S THEN
    EXISTS_TAC `p:num` THEN
    ASM_SMT_TAC[BEAL_LM_SATURATION_LABELS_MEM];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`y:idx`; `y':idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_lm_saturation_code] THEN
  SUBGOAL_THEN
   `(l:idx->B) y IN beal_lm_s (Lm:beal_lm) i /\ l y' IN beal_lm_s Lm i`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
      (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) ((l:idx->B) y) (l y')) =
    &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SATURATION_LABELS_SEP]; ALL_TAC] THEN
  ABBREV_TAC `R = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC
   `u1 = beal_lm_lift (Lm:beal_lm) i (beal_lm_red Lm i ((l:idx->B) y))` THEN
  ABBREV_TAC
   `u2 = beal_lm_lift (Lm:beal_lm) i (beal_lm_red Lm i ((l:idx->B) y'))` THEN
  SUBGOAL_THEN
   `(u1:B) IN beal_lm_s (Lm:beal_lm) i /\ (u2:B) IN beal_lm_s Lm i`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u1"; "u2"] THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_LM_LIFT_MEM THEN EXISTS_TAC `p:num` THEN
    ASM_SMT_TAC[BEAL_LM_RED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN beal_lm_s (Lm:beal_lm) i ==> x IN ring_carrier R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_S_SUBRING; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
      (ring_sub R u1 ((l:idx->B) y)) < &1 /\
    beal_cone_pm_av (beal_lm_pm Lm) (ring_sub R u2 (l y')) < &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_THRESHOLD_LT; BEAL_LM_LIFT_RED_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u1:B) IN ring_carrier R /\ u2 IN ring_carrier R /\
    (l:idx->B) y IN ring_carrier R /\ l y' IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub R (u1:B) u2 =
    ring_add R (ring_sub R ((l:idx->B) y) (l y'))
               (ring_sub R (ring_sub R u1 (l y)) (ring_sub R u2 (l y')))`
  SUBST1_TAC THENL
   [W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))`;
    `ring_sub R ((l:idx->B) y) (l y')`;
    `ring_sub R (ring_sub R (u1:B) ((l:idx->B) y)) (ring_sub R u2 (l y'))`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))`;
    `ring_sub R (u1:B) ((l:idx->B) y)`; `ring_sub R (u2:B) ((l:idx->B) y')`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
  ASM_SIMP_TAC[RING_SUB] THEN ASM_REAL_ARITH_TAC);;

let BEAL_LM_SATURATION_LABELS_INJ = prove
 (`!p (Lm:beal_lm) Y (q:num) l.
        beal_lm_local_model p Lm /\
        FINITE Y /\
        beal_lm_saturation_labels Lm Y q l
        ==> eventually
             (\i. !y y'. y IN Y /\ y' IN Y /\
                         beal_lm_saturation_code Lm l i y =
                         beal_lm_saturation_code Lm l i y'
                         ==> y = y')
             beal_lm_u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_SATURATION_LABELS_SEP_CODE) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SMT_TAC[BEAL_LM_LIFT_MEM; BEAL_LM_SATURATION_CODE; BEAL_LM_S_SUBRING;
    subring_of; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; BEAL_CONE_PM_ULTRA;
    BEAL_LM_PM; RING_SUB_REFL; ABSOLUTE_VALUE_0]);;

(* Margins: a positive score sufficient for label errors as well as Witt     *)
(* ghost errors                                                              *)
let beal_lm_saturation_margin = new_definition
 `beal_lm_saturation_margin (p:num) (Lm:beal_lm) (Y:idx->bool) (q:num)
                            (l:idx->B) (k:real) <=>
    &0 < k /\
    k <= --(lib_rlog (beal_cone_pm_av (beal_lm_pm Lm)
                        (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p))) /\
    (?c. beal_lm_g_score Lm c k /\
         eventually
          (\i. !y (n:num).
                  y IN Y
                  ==> ring_divides (beal_lm_r Lm i) (beal_lm_red Lm i c)
                        (ring_sub (beal_lm_r Lm i)
                           (beal_lm_saturation_code Lm l i y)
                           (ring_pow (beal_lm_r Lm i)
                              (beal_lm_saturation_code Lm l i y) (q EXP n))))
          beal_lm_u)`;;

let BEAL_LM_SATURATION_MARGIN_POS = prove
 (`!p (Lm:beal_lm) Y (q:num) l k.
        beal_lm_saturation_margin p Lm Y q l k ==> &0 < k`,
  SIMP_TAC[beal_lm_saturation_margin]);;

(* a bound below 1 for finitely many values below 1 (for                     *)
(* BEAL_LM_SATURATION_LABELS_MARGIN)                                         *)
let BEAL_LM_SATURATION_FINITE_LT_ONE = prove
 (`!(f:A->real) Y.
        FINITE Y /\ (!y. y IN Y ==> f y < &1)
        ==> ?M. &0 < M /\ M < &1 /\ !y. y IN Y ==> f y < M`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1 / &2` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max M (((f:A->real) x + &1) / &2)` THEN
  ASM_SMT_TAC[]);;

(* x - x^q divisible by d implies x - x^(q^n) divisible by d (for            *)
(* BEAL_LM_SATURATION_LABELS_MARGIN)                                         *)
let BEAL_LM_SATURATION_FROB_DVD = prove
 (`!(r:A ring) d x q.
        x IN ring_carrier r /\
        ring_divides r d (ring_sub r x (ring_pow r x q))
        ==> !n. ring_divides r d (ring_sub r x (ring_pow r x (q EXP n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_DIVIDES_IN_CARRIER) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; RING_POW_1; RING_SUB_REFL; RING_DIVIDES_0];
    ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[RING_POW_MUL] THEN
  SUBGOAL_THEN
   `ring_sub r (x:A) (ring_pow r (ring_pow r x (q EXP n)) q) =
    ring_add r (ring_sub r x (ring_pow r x q))
               (ring_sub r (ring_pow r x q)
                           (ring_pow r (ring_pow r x (q EXP n)) q))`
  SUBST1_TAC THENL
   [RING_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_DIVIDES_ADD; RING_DIVIDES_TRANS; RING_POW_0; RING_SUB_REFL;
    RING_DIVIDES_0; RING_POW; RING_DIVIDES_SUB_POW]);;

let BEAL_LM_SATURATION_LABELS_MARGIN = prove
 (`!p (Lm:beal_lm) Y (q:num) l.
        beal_lm_local_model p Lm /\
        FINITE Y /\
        beal_lm_saturation_labels Lm Y q l
        ==> ?k. beal_lm_saturation_margin p Lm Y q l k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_ULTRA o
    MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_AV_P_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_AV_P_LT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_O_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_S_SUBRING) THEN
  MP_TAC(ISPECL
   [`\y:idx. beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                 (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                           ((l:idx->B) y) q) (l y))`;
    `Y:idx->bool`] BEAL_LM_SATURATION_FINITE_LT_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_SATURATION_LABELS_FIXED]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y. y IN Y ==> (l:idx->B) y IN beal_lm_o (Lm:beal_lm)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_SATURATION_LABELS_MEM]; ALL_TAC] THEN
  ABBREV_TAC `R = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC
   `avp = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm)) (ring_of_num R p)` THEN
  ABBREV_TAC `k = min (--(log avp)) (--(log M))` THEN
  SUBGOAL_THEN `&0 < k /\ k <= --(lib_rlog avp) /\ M <= exp(--k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`avp:real`; `&1`] LOG_MONO_LT) THEN
    MP_TAC(SPECL [`M:real`; `&1`] LOG_MONO_LT) THEN
    ASM_SMT_TAC[LIB_RLOG_POS; LOG_1; EXP_LOG; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_EXISTS_SCORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:B`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_lm_g_score]) THEN
  EXISTS_TAC `k:real` THEN ASM_REWRITE_TAC[beal_lm_saturation_margin] THEN
  EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:B. x IN beal_lm_o (Lm:beal_lm) ==> x IN ring_carrier R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier R /\ ~(c = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `yy = \y:idx. ring_mul R (ring_sub R (ring_pow R ((l:idx->B) y) q) (l y))
                         (ring_inv R c)` THEN
  SUBGOAL_THEN
   `!y. y IN Y
        ==> (yy:idx->B) y IN beal_lm_o (Lm:beal_lm) /\
            ring_mul R c (yy y) =
            ring_sub R (ring_pow R ((l:idx->B) y) q) (l y)`
  (LABEL_TAC "hO") THENL
   [X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(l:idx->B) y IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
        (ring_sub R (ring_pow R ((l:idx->B) y) q) (l y)) < M`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "yy" THEN
    ABBREV_TAC `nm = ring_sub R (ring_pow R ((l:idx->B) y) q) (l y)` THEN
    SUBGOAL_THEN `(nm:B) IN ring_carrier R` ASSUME_TAC THENL
     [EXPAND_TAC "nm" THEN ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_LM_MEM_O_OF_LT THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; ABSOLUTE_VALUE_MUL;
                   ABSOLUTE_VALUE_INV] THEN
      ASM_SMT_TAC[real_div; REAL_LT_LDIV_EQ];
      MP_TAC(ISPECL [`R:B ring`; `c:B`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN
      RING_TAC THEN
      ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i. c IN beal_lm_s (Lm:beal_lm) i /\
          !y. y IN Y ==> (l:idx->B) y IN beal_lm_s Lm i /\
                         (yy:idx->B) y IN beal_lm_s Lm i)
     beal_lm_u`
  MP_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AND] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_EVENTUALLY_MEM_S];
      ALL_TAC] THEN
    ASM_CASES_TAC `Y:idx->bool = {}` THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE]; ALL_TAC] THEN
    ASM_SIMP_TAC[EVENTUALLY_FORALL; EVENTUALLY_AND; BEAL_LM_EVENTUALLY_MEM_S];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hS")) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC BEAL_LM_SATURATION_FROB_DVD THEN
  REWRITE_TAC[beal_lm_saturation_code] THEN
  USE_THEN "hS" (STRIP_ASSUME_TAC o C MP (ASSUME `(y:idx) IN Y`) o
    SPEC `y:idx`) THEN
  USE_THEN "hO" (STRIP_ASSUME_TAC o C MP (ASSUME `(y:idx) IN Y`) o
    SPEC `y:idx`) THEN
  ASM_SIMP_TAC[BEAL_LM_RED] THEN
  SUBGOAL_THEN
   `ring_sub (beal_lm_r (Lm:beal_lm) i) (beal_lm_red Lm i ((l:idx->B) y))
      (ring_pow (beal_lm_r Lm i) (beal_lm_red Lm i (l y)) q) =
    ring_neg (beal_lm_r Lm i)
      (ring_mul (beal_lm_r Lm i) (beal_lm_red Lm i c)
                (beal_lm_red Lm i ((yy:idx->B) y)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_LM_RED_MUL] THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
                   `ring_pow R ((l:idx->B) y) q`; `(l:idx->B) y`]
      BEAL_LM_RED_SUB) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_POW];
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
                   `(l:idx->B) y`; `q:num`] BEAL_LM_RED_POW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE
     `ring_neg r (ring_sub r (a:A) b) = ring_sub r b a`) THEN
    ASM_SIMP_TAC[RING_POW; BEAL_LM_RED];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_DIVIDES_NEG; RING_DIVIDES_RMUL; RING_DIVIDES_REFL;
    BEAL_LM_RED]);;

(* ------------------------------------------------------------------------- *)
(* Propagation along the powers of q.                                        *)
(* ------------------------------------------------------------------------- *)

(* Covers: every frequency from A on is in s up to a power of q              *)
let beal_lm_saturation_cover = new_definition
 `beal_lm_saturation_cover (q:num) (s:real->bool) (A:real) <=>
    !r. A <= r ==> ?n:num. r / &q pow n IN s`;;

let BEAL_LM_SATURATION_RADIAL = prove
 (`!s a b. beal_prof_is_band s ==> beal_prof_radial a (beal_prof_rise a b s)`,
  ASM_SMT_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_IS_BAND_WINDOW_RISE]);;

(* one step of the propagation: the codes have the rectangular profile on    *)
(* the part of [A,D] that the n-th power of q carries into s                 *)
let BEAL_LM_SATURATION_PROPAGATE_STEP = prove
 (`!p (Lm:beal_lm) Y (q:num) l k si s (A:real) (D:real) a b W x (n:num).
        beal_lm_local_model p Lm /\
        (?m:num. q = p EXP m) /\
        beal_lm_saturation_margin p Lm Y q l k /\
        beal_prof_is_band s /\
        &0 < A /\
        a <= b /\
        D * (b - a) <= k /\
        beal_pc_val (\i. Y) x /\
        beal_pc_world_has W
          (beal_lm_raster Lm si Beal_shape_id a (beal_prof_rise a b s))
          (\i w. beal_lm_saturation_code Lm l i (x i w))
        ==> beal_pc_world_has W
              (beal_lm_raster Lm si Beal_shape_id a
                 (beal_prof_rise a b
                    (real_interval[A,D] INTER {r | r / &q pow n IN s})))
              (\i w. beal_lm_saturation_code Lm l i (x i w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(?n':num. q EXP n = p EXP n') /\ &0 < &q pow n`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_SMT_TAC[EXP_EXP; REAL_POW_LT; EXP_EQ_0; BEAL_LM_PRIME; PRIME_IMP_NZ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `q:num`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_lm_saturation_margin]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_AV_P_POS) THEN
  SUBGOAL_THEN
   `beal_prof_is_band (real_interval[A,D] INTER {r | r / &q pow n IN s})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_IS_BAND_SUBSET THEN
    EXISTS_TAC `real_interval[A,D]` THEN
    ASM_SIMP_TAC[BEAL_PROF_IS_BAND_ICC; INTER_SUBSET] THEN
    MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_INTER THEN
    REWRITE_TAC[REAL_LEBESGUE_MEASURABLE_INTERVAL] THEN
    SUBGOAL_THEN
     `{r | r / &q pow n IN s} = {r | inv(&q pow n) * r IN (s:real->bool)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PROF_MUL_ME; REAL_LT_INV_EQ; BEAL_PROF_IS_BAND_MEASURABLE];
    ALL_TAC] THEN
  ABBREV_TAC `s' = real_interval[A,D] INTER {r | r / &q pow n IN s}` THEN
  SUBGOAL_THEN
   `beal_prof_radial a (beal_prof_rise a b s') /\
    beal_prof_radial a (beal_prof_rise a b s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_SATURATION_RADIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_lm_h_low a k (beal_prof_rise a b s')` ASSUME_TAC THENL
   [EXPAND_TAC "s'" THEN
    REWRITE_TAC[beal_lm_h_low; beal_prof_rise; IN_INTER; IN_REAL_INTERVAL;
                IN_ELIM_THM] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `D * (b - a)` THEN
      ASM_SIMP_TAC[REAL_ARITH `a <= b ==> max a b - a = b - a`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_lm_h_low a
      (--log(beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
               (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)))
      (beal_prof_rise a b s')`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_lm_h_low; LIB_RLOG_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
      (beal_lm_raster (Lm:beal_lm) si Beal_shape_id a
         (\r. beal_prof_rise a b s' (&(q EXP n) * r)))
      (\i w. beal_lm_saturation_code Lm l i (x i w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
    EXISTS_TAC
     `beal_lm_raster (Lm:beal_lm) si Beal_shape_id a
        (beal_prof_rise a b s)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_LM_RASTER_MONO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_PROF_RADIAL_DILATE; GSYM REAL_OF_NUM_POW];
      ALL_TAC] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN EXPAND_TAC "s'" THEN
    ASM_SIMP_TAC[beal_prof_rise; IN_INTER; IN_ELIM_THM; GSYM REAL_OF_NUM_POW;
      REAL_FIELD `&0 < c ==> (c * r) / c = r`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_LM_H_HAS_LOW_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `k:real`; `c:B`;
    `\(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
        ring_pow (beal_lm_r (Lm:beal_lm) i)
          (beal_lm_saturation_code Lm l i
            ((x:beal_lm_value)
             i w)) (q EXP n)`] THEN
  ASM_SIMP_TAC[BEAL_LM_H_HAS_RASTER_FROB] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
    EXISTS_TAC
     `beal_lm_raster (Lm:beal_lm) si Beal_shape_id a
        (beal_prof_rise a b s)` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real`;
      `beal_prof_rise a b s`] BEAL_LM_TAP_LE_RASTER) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X];
    ALL_TAC] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; beal_pc_val]);;

let BEAL_LM_SATURATION_PROPAGATE = prove
 (`!p (Lm:beal_lm) Y (q:num) l k si s (A:real) (D:real) a b W x.
        beal_lm_local_model p Lm /\
        (?m:num. q = p EXP m) /\
        beal_lm_saturation_margin p Lm Y q l k /\
        beal_prof_is_band s /\
        &0 < A /\
        beal_lm_saturation_cover q s A /\
        a <= b /\
        D * (b - a) <= k /\
        beal_pc_val (\i. Y) x /\
        beal_pc_world_has W
          (beal_lm_raster Lm si Beal_shape_id a (beal_prof_rise a b s))
          (\i w. beal_lm_saturation_code Lm l i (x i w))
        ==> beal_pc_world_has W
              (beal_lm_raster Lm si Beal_shape_id a
                 (beal_prof_rise a b (real_interval[A,D])))
              (\i w. beal_lm_saturation_code Lm l i (x i w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `!n:num. beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
              (beal_lm_raster (Lm:beal_lm) si Beal_shape_id a
                 (beal_prof_rise a b
                    (real_interval[A,D] INTER {r | r / &q pow n IN s})))
              (\i w. beal_lm_saturation_code Lm l i (x i w))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_LM_SATURATION_PROPAGATE_STEP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:num. beal_prof_radial a
              (beal_prof_rise a b
                 (real_interval[A,D] INTER {r | r / &q pow n IN s}))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_LM_SATURATION_RADIAL THEN
    MATCH_MP_TAC BEAL_PROF_IS_BAND_SUBSET THEN
    EXISTS_TAC `real_interval[A,D]` THEN
    ASM_SIMP_TAC[BEAL_PROF_IS_BAND_ICC; INTER_SUBSET] THEN
    MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_INTER THEN
    REWRITE_TAC[REAL_LEBESGUE_MEASURABLE_INTERVAL] THEN
    SUBGOAL_THEN
     `{r | r / &q pow n IN s} = {r | inv(&q pow n) * r IN (s:real->bool)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PROF_MUL_ME; REAL_LT_INV_EQ; BEAL_PROF_IS_BAND_MEASURABLE;
      REAL_POW_LT; EXP_EQ_0; BEAL_LM_PRIME; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC
   `xx = \(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
            beal_lm_saturation_code (Lm:beal_lm) l i
              ((x:beal_lm_value)
               i w)` THEN
  SUBGOAL_THEN
   `!f. beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
          (\i. beal_prof_shape_xgroup Beal_shape_id (beal_lm_r Lm i))
          (beal_lm_raster Lm si Beal_shape_id a f)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_LM_RASTER_SCREEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_prof_radial a (beal_prof_rise a b (real_interval[A,D]))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_SATURATION_RADIAL; BEAL_PROF_IS_BAND_ICC];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_OF_APPROX THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup Beal_shape_id (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TYPED];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si Beal_shape_id (&1)`; `a:real`;
    `beal_prof_rise a b (real_interval[A,D])`;
    `\j. beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
           (beal_lm_raster (Lm:beal_lm) si Beal_shape_id a j)
           (xx:beal_lm_value)`; `(:num)`;
    `\n:num. beal_prof_rise a b
               (real_interval[A,D] INTER {r | r / &q pow n IN s})`;
    `e:real`] BEAL_LM_G_APPROX_OF_COUNTABLE) THEN
  ASM_REWRITE_TAC[NUM_COUNTABLE; UNIV_NOT_EMPTY; IN_UNIV] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM BEAL_LM_RASTER_SUP; BEAL_PC_WORLD_HAS_SUP];
      REPEAT GEN_TAC THEN
      REWRITE_TAC[beal_prof_rise; IN_INTER; IN_ELIM_THM;
                  IN_REAL_INTERVAL] THEN
      ASM_SMT_TAC[beal_lm_saturation_cover]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_lm_raster (Lm:beal_lm) si Beal_shape_id a j` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real`;
    `beal_prof_rise a b (real_interval[A,D])`; `j:real->real`]
   BEAL_LM_RASTER_DEFECT) THEN
  ASM_SMT_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_ASYM_LE_TRANS; beal_asym_eq;
    beal_asym_le; ALWAYS_EVENTUALLY]);;

(* the pointwise estimate of BEAL_LM_SATURATION_LINE_COST                    *)
let BEAL_LM_SATURATION_LINE_SUB_RISE_LE = prove
 (`!a b (A:real) (D:real) r.
        a < b /\ &0 < A /\ &0 < r
        ==> max (max a (b - ((b - a) * A) / r) -
                 (if A <= r /\ r <= D then max a b else a)) (&0) <=
            (if D <= r then b - a else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= ((b - a) * A) / r /\ (r <= A ==> b - a <= ((b - a) * A) / r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_RDIV_EQ; REAL_LE_LMUL];
    ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

let BEAL_LM_SATURATION_LINE_COST = prove
 (`!rho a b (A:real) (D:real).
        beal_prof_spectrum rho /\
        a < b /\
        &0 < A /\
        &0 < D
        ==> beal_lm_g_cost rho (beal_lm_g_line a b ((b - a) * A))
              (beal_prof_rise a b (real_interval[A,D])) <=
            beal_meas_real rho {r | D <= r} * (b - a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (b - a) * A` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_prof_radial a (beal_lm_g_line a b ((b - a) * A)) /\
    beal_prof_radial a (beal_prof_rise a b (real_interval[A,D]))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE; BEAL_LM_SATURATION_RADIAL;
      BEAL_PROF_IS_BAND_ICC];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_meas_integrable_on rho {r | D <= r} (\r. b - a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_CONST; BEAL_PROF_SPECTRUM_TAIL];
    ALL_TAC] THEN
  REWRITE_TAC[beal_lm_g_cost] THEN
  SUBGOAL_THEN
   `beal_meas_real rho {r | D <= r} * (b - a) =
    beal_meas_integral_on rho (:real)
      (\r. if r IN {r | D <= r} then b - a else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV;
                BEAL_MEAS_INTEGRAL_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_LM_G_INTEGRAL_LE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_COST_INT; ETA_AX];
    ASM_REWRITE_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV];
    ASM_SMT_TAC[BEAL_LM_G_LINE; beal_prof_rise; IN_REAL_INTERVAL;
      BEAL_LM_SATURATION_LINE_SUB_RISE_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The readings: the tap of the labels against the reading of one period.    *)
(* ------------------------------------------------------------------------- *)

(* the typing of the readings of this file (of T(a), S and of the raster of  *)
(* Beal_shape_id), in the forms that the reading laws produce after          *)
(* rewriting with BEAL_CONE_ENV_ATOM, RING_ADDITIVE_GROUP,                   *)
(* BEAL_LM_SERIES_CLAUSES                                                    *)
let BEAL_LM_SATURATION_TYPING = prove
 (`!p (Lm:beal_lm) Y si l.
        beal_lm_local_model p Lm /\ FINITE Y /\ ~(Y = {})
        ==> beal_pc_series (beal_lm_series Lm) /\
            beal_pc_envs (\i:(B)beal_lm_iota. beal_cone_env_atom si Y) /\
            beal_pc_groups (\i. ring_additive_group (beal_lm_r Lm i)) /\
            (!a f. beal_pc_probe (beal_lm_series Lm) si
                     (\i. ring_additive_group (beal_lm_r Lm i))
                     (beal_lm_raster Lm si Beal_shape_id a f)) /\
            (!i c. beal_lm_saturation_code Lm l i c IN
                   ring_carrier (beal_lm_r Lm i)) /\
            (!a. beal_pc_read (beal_lm_series Lm)
                   (\i. beal_cone_env_atom si Y)
                   (beal_pc_read_tap (beal_lm_series Lm)
                      (\i. beal_cone_env_atom si Y) (beal_cone_up a)
                      (\i y. y))) /\
            (!a f. beal_pc_read (beal_lm_series Lm)
                     (\i. beal_cone_env_atom si Y)
                     (beal_pc_probe_read (beal_lm_series Lm) si
                        (\i. ring_additive_group (beal_lm_r Lm i))
                        (\i. beal_cone_env_atom si Y)
                        (beal_lm_raster Lm si Beal_shape_id a f)
                        (beal_lm_saturation_code Lm l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `!a f. beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
            (\i. ring_additive_group (beal_lm_r Lm i))
            (beal_lm_raster Lm si Beal_shape_id a f)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real`;
      `f:real->real`] BEAL_LM_RASTER_SCREEN) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_SATURATION_CODE; beal_pc_envs; BEAL_CONE_ENV_ATOM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `Beal_shape_id`]
      BEAL_LM_QUERY_GROUPS) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X];
    ASM_SIMP_TAC[BEAL_PC_READ_TAP; beal_pc_envs; BEAL_CONE_ENV_ATOM];
    ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP;
      BEAL_LM_SATURATION_CODE; beal_pc_envs; BEAL_CONE_ENV_ATOM]]);;

let BEAL_LM_SATURATION_READ_PROPAGATE = prove
 (`!p (Lm:beal_lm) Y (q:num) l k si s (A:real) (D:real) a b t.
        beal_lm_local_model p Lm /\
        FINITE Y /\
        ~(Y = {}) /\
        (?m:num. q = p EXP m) /\
        beal_lm_saturation_margin p Lm Y q l k /\
        beal_prof_is_band s /\
        &0 < A /\
        beal_lm_saturation_cover q s A /\
        &0 <= a /\
        a <= b /\
        b <= t /\
        D * (b - a) <= k
        ==> beal_pc_read_le
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (\i. beal_cone_env_atom si Y)
                 (beal_lm_raster Lm si Beal_shape_id a
                    (beal_prof_rise a b (real_interval[A,D])))
                 (beal_lm_saturation_code Lm l))
              (beal_pc_read_sup
                 (beal_pc_read_tap (beal_lm_series Lm)
                    (\i. beal_cone_env_atom si Y) (beal_cone_up a) (\i y. y))
                 (beal_pc_probe_read (beal_lm_series Lm) si
                    (\i. ring_additive_group (beal_lm_r Lm i))
                    (\i. beal_cone_env_atom si Y)
                    (beal_lm_raster Lm si Beal_shape_id (&0)
                       (beal_prof_rise (&0) t s))
                    (beal_lm_saturation_code Lm l)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL BEAL_LM_SATURATION_TYPING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN FIRST_ASSUM(fun rd ->
    MP_TAC(MATCH_MP BEAL_PC_READ_NORMAL_SEES
     (CONJ (SPEC `a:real` rd) (CONJUNCT1 th))))) THEN
  REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP; BEAL_PC_WORLD_SEES_READ;
    BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP; BEAL_CONE_ENV_TYPED_ATOM;
    EVENTUALLY_TRUE; ETA_AX] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC BEAL_LM_SATURATION_PROPAGATE THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `Y:idx->bool`; `q:num`; `k:real`;
                        `s:real->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pc_probe_sup
      (beal_lm_raster (Lm:beal_lm) si Beal_shape_id (&0)
         (beal_prof_rise (&0) t s))
      (beal_pc_probe_tap (beal_lm_series Lm) si
         (\i. ring_additive_group (beal_lm_r Lm i)) (beal_cone_up a))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_SUP; BEAL_PC_WORLD_HAS_TAP;
      RING_ADDITIVE_GROUP; beal_pc_val] THEN
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TYPED; BEAL_PC_WORLD_AT_MAP];
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `&0`;
      `a:real`; `beal_prof_rise (&0) t s`] BEAL_LM_RASTER_RAISE) THEN
    ASM_SIMP_TAC[BEAL_LM_SATURATION_RADIAL; BEAL_PROF_SHAPE_ID_X] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC BEAL_LM_RASTER_MONO THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[BEAL_LM_SATURATION_RADIAL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PROF_RADIAL_RAISE; BEAL_LM_SATURATION_RADIAL];
      ASM_SMT_TAC[beal_prof_rise]]]);;

let BEAL_LM_SATURATION_STEP = prove
 (`!p (Lm:beal_lm) Y (q:num) l k si s (A:real) (D:real) a b t.
        beal_lm_local_model p Lm /\
        FINITE Y /\
        ~(Y = {}) /\
        beal_lm_saturation_labels Lm Y q l /\
        (?m:num. q = p EXP m) /\
        beal_lm_saturation_margin p Lm Y q l k /\
        beal_prof_is_band s /\
        &0 < A /\
        beal_lm_saturation_cover q s A /\
        &0 < D /\
        &0 <= a /\
        a < b /\
        b <= t /\
        D * (b - a) <= k
        ==> beal_pc_read_ub (beal_lm_series Lm) (\i. beal_cone_env_atom si Y)
              (beal_pc_read_tap (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si Y) (beal_cone_up b) (\i y. y))
              (beal_pc_read_sup
                 (beal_pc_read_tap (beal_lm_series Lm)
                    (\i. beal_cone_env_atom si Y) (beal_cone_up a) (\i y. y))
                 (beal_pc_probe_read (beal_lm_series Lm) si
                    (\i. ring_additive_group (beal_lm_r Lm i))
                    (\i. beal_cone_env_atom si Y)
                    (beal_lm_raster Lm si Beal_shape_id (&0)
                       (beal_prof_rise (&0) t s))
                    (beal_lm_saturation_code Lm l)))
              (\i. ((&(CARD Y) - &1) * A +
                    beal_meas_real (beal_lm_mu_shape Lm si Beal_shape_id (&1))
                      {r | D <= r}) *
                   (b - a))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPEC_ALL BEAL_LM_SATURATION_TYPING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (b - a) * A` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_TRANS THEN
  EXISTS_TAC
   `beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) si
      (\i. ring_additive_group (beal_lm_r Lm i))
      (\i. beal_cone_env_atom si Y)
      (beal_lm_raster Lm si Beal_shape_id a
         (beal_lm_g_line a b ((b - a) * A)))
      (beal_lm_saturation_code Lm l)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_QUERY_LAWS_UB_TAP_READ_ASK o
      MATCH_MP BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS o MATCH_MP BEAL_BOSE_LAWS) THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`si:beal_sector`; `beal_cone_up a`; `beal_cone_up b`; `(b - a) * A`;
      `\i:(B)beal_lm_iota. beal_cone_env_atom si Y`; `Y:idx->bool`;
      `\(i:(B)beal_lm_iota) (y:idx). y`;
      `beal_lm_saturation_code (Lm:beal_lm) l`]) THEN
    ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_TYPED_ATOM;
                    EVENTUALLY_TRUE; ETA_AX] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_SATURATION_LABELS_SEP_CODE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_LM_RASTER_LINE; beal_lm_g_q; beal_lm_ask] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  EXISTS_TAC
   `beal_pc_probe_defect (beal_lm_series (Lm:beal_lm)) si
      (\i. ring_additive_group (beal_lm_r Lm i))
      (beal_lm_raster Lm si Beal_shape_id a
         (beal_lm_g_line a b ((b - a) * A)))
      (beal_lm_raster Lm si Beal_shape_id a
         (beal_prof_rise a b (real_interval[A,D])))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) si
         (\i. ring_additive_group (beal_lm_r Lm i))
         (\i. beal_cone_env_atom si Y)
         (beal_lm_raster Lm si Beal_shape_id a
            (beal_lm_g_line a b ((b - a) * A)))
         (beal_lm_saturation_code Lm l)`;
      `beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) si
         (\i. ring_additive_group (beal_lm_r Lm i))
         (\i. beal_cone_env_atom si Y)
         (beal_lm_raster Lm si Beal_shape_id a
            (beal_prof_rise a b (real_interval[A,D])))
         (beal_lm_saturation_code Lm l)`] THEN
    ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_SUP] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_PC_PROBE_READ_UB; RING_ADDITIVE_GROUP;
        BEAL_CONE_ENV_TYPED_ATOM; EVENTUALLY_TRUE];
      MATCH_MP_TAC BEAL_LM_SATURATION_READ_PROPAGATE THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real`;
    `beal_lm_g_line a b ((b - a) * A)`;
    `beal_prof_rise a b (real_interval[A,D])`] BEAL_LM_RASTER_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE; BEAL_LM_SATURATION_RADIAL;
               BEAL_PROF_IS_BAND_ICC; BEAL_PROF_SHAPE_ID_X;
               BEAL_LM_SERIES_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_ASYM_LE_TRANS; beal_asym_eq;
    BEAL_LM_SATURATION_LINE_COST; beal_asym_le; ALWAYS_EVENTUALLY;
      BEAL_LM_G_SPECTRUM_MU_SHAPE]);;

let BEAL_LM_SATURATION_TAP_NONPOS = prove
 (`!p (Lm:beal_lm) Y si a R.
        beal_lm_local_model p Lm /\
        FINITE Y /\
        ~(Y = {}) /\
        a <= &0 /\
        beal_pc_read (beal_lm_series Lm) (\i. beal_cone_env_atom si Y) R
        ==> beal_pc_read_le
              (beal_pc_read_tap (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si Y) (beal_cone_up a) (\i y. y))
              R`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[beal_pc_world_sees]) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP; ETA_AX; BEAL_PC_READ_NORMAL; beal_pc_envs;
    BEAL_CONE_ENV_ATOM] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_AT_COOL; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO;
    BEAL_PC_WORLD_ASSIGNS_ZERO; BEAL_PC_READ_NORMAL]);;

let BEAL_LM_SATURATION_FINITE_BOUND = prove
 (`!p (Lm:beal_lm) Y (q:num) l k si s (A:real) (D:real) t.
        beal_lm_local_model p Lm /\
        FINITE Y /\
        ~(Y = {}) /\
        beal_lm_saturation_labels Lm Y q l /\
        (?m:num. q = p EXP m) /\
        beal_lm_saturation_margin p Lm Y q l k /\
        beal_prof_is_band s /\
        &0 < A /\
        beal_lm_saturation_cover q s A /\
        &0 < D /\
        &0 < t
        ==> beal_pc_read_ub (beal_lm_series Lm) (\i. beal_cone_env_atom si Y)
              (beal_pc_read_tap (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si Y) (beal_cone_up t) (\i y. y))
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (\i. beal_cone_env_atom si Y)
                 (beal_lm_raster Lm si Beal_shape_id (&0)
                    (beal_prof_rise (&0) t s))
                 (beal_lm_saturation_code Lm l))
              (\i. ((&(CARD Y) - &1) * A +
                    beal_meas_real (beal_lm_mu_shape Lm si Beal_shape_id (&1))
                      {r | D <= r}) *
                   t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPEC_ALL BEAL_LM_SATURATION_TYPING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:real` REAL_ARCH) THEN
  ASM_SIMP_TAC[BEAL_LM_SATURATION_MARGIN_POS] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `D * t`) THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; LT_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `z = t / &n` THEN
  SUBGOAL_THEN `&0 < z /\ D * z <= k /\ &n * z = t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV];
      ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_LE_LDIV_EQ];
      ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_lm_series (Lm:beal_lm)) (\i. beal_cone_env_atom si Y)
      (beal_pc_probe_read (beal_lm_series Lm) si
         (\i. ring_additive_group (beal_lm_r Lm i))
         (\i. beal_cone_env_atom si Y)
         (beal_lm_raster Lm si Beal_shape_id (&0)
            (beal_prof_rise (&0) t s))
         (beal_lm_saturation_code Lm l))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `S0 = beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) si
           (\i. ring_additive_group (beal_lm_r Lm i))
           (\i. beal_cone_env_atom si Y)
           (beal_lm_raster Lm si Beal_shape_id (&0)
              (beal_prof_rise (&0) t s))
           (beal_lm_saturation_code Lm l)` THEN
  ABBREV_TAC
   `c0 = (&(CARD(Y:idx->bool)) - &1) * A +
         beal_meas_real (beal_lm_mu_shape (Lm:beal_lm) si Beal_shape_id (&1))
           {r | D <= r}` THEN
  SUBGOAL_THEN
   `!m. &m * z <= t
        ==> beal_pc_read_ub (beal_lm_series (Lm:beal_lm))
              (\i. beal_cone_env_atom si Y)
              (beal_pc_read_tap (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si Y) (beal_cone_up (&m * z))
                 (\i y. y))
              S0 (\i. c0 * (&m * z))`
  (fun th -> MP_TAC(SPEC `n:num` th)) THENL
   [ALL_TAC; ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; BEAL_PC_READ_UB_ZERO;
      BEAL_LM_SATURATION_TAP_NONPOS; REAL_LE_REFL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= &m * z /\ &m * z < &(SUC m) * z /\ &(SUC m) * z - &m * z = z`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si Y`;
    `beal_pc_read_tap (beal_lm_series (Lm:beal_lm))
       (\i. beal_cone_env_atom si Y) (beal_cone_up (&m * z))
       (\(i:(B)beal_lm_iota) (y:idx). y)`; `S0:beal_lm_screen`;
    `S0:beal_lm_screen`;
    `\i:(B)beal_lm_iota. c0 * (&m * z)`] BEAL_PC_READ_UB_SUP_RIGHT) THEN
  ASM_REWRITE_TAC[BEAL_PC_READ_SUP_IDEM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `Y:idx->bool`; `q:num`; `l:idx->B`; `k:real`;
    `si:beal_sector`; `s:real->bool`; `A:real`; `D:real`; `&m * z`;
    `&(SUC m) * z`; `t:real`] BEAL_LM_SATURATION_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> FIRST_X_ASSUM(fun th' ->
    MP_TAC(MATCH_MP BEAL_PC_READ_UB_TRANS (CONJ th th')))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC);;

(* the tail of a spectrum is small far out (by dominated convergence)        *)
let BEAL_LM_SATURATION_TAIL_SMALL = prove
 (`!rho e. beal_prof_spectrum rho /\ &0 < e
           ==> ?D. &0 < D /\ beal_meas_real rho {r | D <= r} <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rho:real->real`; `{r:real | &1 <= r}`;
    `\(D:real) (r:real). if r IN {r | D <= r} then &1 else &0`;
    `\r:real. &0`; `\r:real. &1`]
   BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY) THEN
  REWRITE_TAC[BEAL_MEAS_INTEGRAL_CONST; REAL_MUL_RZERO] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[beal_prof_spectrum];
      EXISTS_TAC `&1` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[BEAL_MEAS_INTEGRAL_RESTRICT] THEN
        SUBGOAL_THEN `{r | x <= r} INTER {r | &1 <= r} = {r | x <= r}`
        SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
          ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        ASM_SMT_TAC[beal_meas_finite; BEAL_PROF_SPECTRUM_TAIL];
        ASM_SMT_TAC[BEAL_MEAS_AE_OF_FORALL]];
      ASM_SMT_TAC[beal_meas_finite; BEAL_PROF_SPECTRUM_TAIL];
      MATCH_MP_TAC BEAL_MEAS_AE_OF_FORALL THEN X_GEN_TAC `r:real` THEN
      REWRITE_TAC[REALLIM_AT_POSINFINITY; IN_ELIM_THM] THEN DISCH_TAC THEN
      X_GEN_TAC `d:real` THEN DISCH_TAC THEN EXISTS_TAC `r + &1` THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `max b (&1)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `max b (&1)`) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; beal_meas_real] THEN
  SUBGOAL_THEN
   `{r | max b (&1) <= r} INTER {r | &1 <= r} = {r | max b (&1) <= r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The bound: reading one logarithmic period of the labels costs at most     *)
(* the fee of the tap of the labels at the height t                          *)
let BEAL_LM_SATURATION_BOUND = prove
 (`!p (Lm:beal_lm) Y (q:num) l si s (A:real) t.
        beal_lm_local_model p Lm /\
        FINITE Y /\
        ~(Y = {}) /\
        beal_lm_saturation_labels Lm Y q l /\
        (?m:num. q = p EXP m) /\
        beal_prof_is_band s /\
        &0 < A /\
        beal_lm_saturation_cover q s A
        ==> beal_pc_read_ub (beal_lm_series Lm) (\i. beal_cone_env_atom si Y)
              (beal_pc_read_tap (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si Y) (beal_cone_up t) (\i y. y))
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (\i. beal_cone_env_atom si Y)
                 (beal_lm_raster Lm si Beal_shape_id (&0)
                    (beal_prof_rise (&0) t s))
                 (beal_lm_saturation_code Lm l))
              (\i. ((&(CARD Y) - &1) * A) * max (&0) t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))) THEN
  ASM_CASES_TAC `t <= &0` THENL
   [ASM_SIMP_TAC[REAL_ARITH `t <= &0 ==> max (&0) t = &0`; REAL_MUL_RZERO;
      BEAL_PC_READ_UB_ZERO; BEAL_LM_SATURATION_TAP_NONPOS;
        BEAL_LM_SATURATION_TYPING];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> max (&0) t = t`] THEN
  MP_TAC(SPEC_ALL BEAL_LM_SATURATION_LABELS_MARGIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:real`) THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_OF_APPROX THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si Beal_shape_id (&1)`; `e / t`]
   BEAL_LM_SATURATION_TAIL_SMALL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; BEAL_LM_G_SPECTRUM_MU_SHAPE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  EXISTS_TAC
   `\i:(B)beal_lm_iota.
       ((&(CARD(Y:idx->bool)) - &1) * A +
        beal_meas_real (beal_lm_mu_shape (Lm:beal_lm) si Beal_shape_id (&1))
          {r | D <= r}) * t` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_SATURATION_FINITE_BOUND];
    ASM_SMT_TAC[beal_asym_le; ALWAYS_EVENTUALLY; REAL_LE_RDIV_EQ]]);;

type_invention_error := false;;
