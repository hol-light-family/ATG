(* ========================================================================= *)
(* The cost of perturbing a tap. By the single tap upper bound, lowering     *)
(* the intercept of a tap by a small h changes the pressure by at most any   *)
(* given epsilon, uniformly in the pricing, the scale and the weight, when   *)
(* an existing read has a strict intercept gap at the tap                    *)
(* (RH_BOSE_PRESS_ADD_TAP_LOWER).                                            *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_law.ml, RH/rh_pressure_bose_basic.ml,       *)
(* RH/rh_pressure_measure_radial.ml, RH/rh_angular_radial.ml).               *)
(*  - The mask law is not a hypothesis: the proof cites the theorems         *)
(*    RH_BOSE_LAW (RH/rh_pressure_bose_proof.ml) and RH_MASK_LAW (its        *)
(*    third conjunct, the upper bound for one tap;                           *)
(*    RH/rh_pressure_mask_proof.ml); the field type B is fixed by the        *)
(*    statement and the uniformity is over every ring k:B ring and pricing   *)
(*    pr with rh_pricing r k pr, every t > 0 and every weight w in the       *)
(*    weight ring; h depends only on TT, a, z, g and epsilon e.              *)
(*  - The tap a with its intercept lowered by h is                           *)
(*    rh_pair_mk (rh_pair_site a) (rh_pair_b a - h); the sum with the real   *)
(*    e in the extended reals is lib_ereal_add with lib_ereal e. The typing  *)
(*    is explicit (valid system, FINITE labels and rows, signal in the       *)
(*    signal ring).                                                          *)
(*  - The lemma on the small integral, RH_EXCHANGE_TAP_LOWER_SMALL, is       *)
(*    internal, with RH_EXCHANGE_TAP_LOWER_CONT, _SETS, _MAX_MEASURABLE,     *)
(*    _RADIAL_CMUL, _RADIAL_MONO (radial integrals), _EREAL, _WEIGHTS,       *)
(*    _ADD_TAP.                                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 phrases of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_measure_radial.ml";;
needs "RH/rh_angular_radial.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
needs "RH/rh_pressure_mask_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_EXCHANGE_TAP_LOWER_ADD_TAP = prove
 (`!(r:A ring) TT b z.
        rh_bose r TT /\ z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose r (rh_bose_add_tap TT b z) /\
            rh_bose_l (rh_bose_add_tap TT b z) = rh_bose_l TT /\
            rh_bose_x (rh_bose_add_tap TT b z) = rh_bose_x TT /\
            rh_bose_signals r (rh_bose_add_tap TT b z) = rh_bose_signals r TT /\
            rh_bose_embeds r TT (rh_bose_add_tap TT b z) I /\
            rh_bose_taps r (rh_bose_add_tap TT b z) z b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_l (rh_bose_add_tap (TT:(A)rh_bose) b z) = rh_bose_l TT /\
                rh_bose_x (rh_bose_add_tap TT b z) = rh_bose_x TT`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_add_tap; rh_bose_add_taps; rh_bose_l; rh_bose_label;
                rh_bose_x];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_TAP; rh_bose_signals] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_add_tap; RH_BOSE_EMBEDS_ADD_TAPS; FINITE_SING];
    REWRITE_TAC[rh_bose_add_tap] THEN
    ASM_SMT_TAC[RH_BOSE_TAPS_ADD_TAPS]]);;

let RH_EXCHANGE_TAP_LOWER_WEIGHTS = prove
 (`!(k:B ring) (TT:(A)rh_bose) a z.
        rh_bose_weights k (rh_bose_add_tap TT a z) = rh_bose_weights k TT`,
  REWRITE_TAC[rh_bose_weights; rh_bose_add_tap; rh_bose_add_taps; rh_bose_l;
              rh_bose_label; rh_bose_x]);;

let RH_EXCHANGE_TAP_LOWER_EREAL = prove
 (`!x y c d. lib_ereal_le x (lib_ereal_add y (lib_ereal c)) /\ c <= d
             ==> lib_ereal_le x (lib_ereal_add y (lib_ereal d))`,
  LIB_EREAL_ARITH_TAC);;

let RH_EXCHANGE_TAP_LOWER_RADIAL_MONO = prove
 (`!f g:real^2->real.
        rh_radial_integrable f /\ rh_radial_integrable g /\ (!x. f x <= g x)
        ==> rh_radial_integral f <= rh_radial_integral g`,
  ASM_SMT_TAC[rh_radial_integrable; rh_radial_integral; INTEGRAL_DROP_LE;
              ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP; REAL_LE_LMUL;
              REAL_LE_INV_EQ; REAL_POW_LE; NORM_POS_LE]);;

let RH_EXCHANGE_TAP_LOWER_RADIAL_CMUL = prove
 (`!c (f:real^2->real).
        rh_radial_integrable f
        ==> rh_radial_integrable (\x. c * f x) /\
            rh_radial_integral (\x. c * f x) = c * rh_radial_integral f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_radial_integrable] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x:real^2. lift(inv(&2 * norm x pow 3) * c * f x)) =
    (\x. c % lift(inv(&2 * norm x pow 3) * f x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; rh_radial_integral; rh_radial_integrable] THEN
  SUBGOAL_THEN
   `(\x:real^2. lift(inv(&2 * norm x pow 3) * c * f x)) =
    (\x. c % lift(inv(&2 * norm x pow 3) * f x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; INTEGRAL_CMUL;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_CMUL]);;

let RH_EXCHANGE_TAP_LOWER_MAX_MEASURABLE = prove
 (`!u:real^2->real.
        (lift o u) continuous_on (:real^2)
        ==> (\x. lift(max (u x) (&0))) measurable_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. lift(max ((u:real^2->real) x) (&0))) =
    (\x. (lambda i. max (((lift o u) x)$i) (((\x:real^2. vec 0:real^1) x)$i)):real^1)`
  SUBST1_TAC THENL
   [SIMP_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_1; FORALL_1; o_THM; LAMBDA_BETA; GSYM drop;
      LIFT_DROP; VEC_COMPONENT];
    ASM_SMT_TAC[MEASURABLE_ON_MAX; CONTINUOUS_IMP_MEASURABLE_ON; MEASURABLE_ON_CONST]]);;

let RH_EXCHANGE_TAP_LOWER_CONT = prove
 (`!(f:pl). (lift o rh_pl_fun f) continuous_on (:real^2)`,
  ASM_SMT_TAC[RH_PL_CONTINUOUS; CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN]);;

let RH_EXCHANGE_TAP_LOWER_SETS = prove
 (`!a (g:pl).
        rh_pair_b a < rh_pl_fun g (vec 0)
        ==> lebesgue_measurable {x | rh_pl_fun g x <= rh_pair_eval a x} /\
            vec 0 IN interior ((:real^2) DIFF {x | rh_pl_fun g x <= rh_pair_eval a x})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `hf = \x:real^2. lift(rh_pair_eval a x - rh_pl_fun g x)` THEN
  SUBGOAL_THEN `!x:real^2. (hf:real^2->real^1) continuous (at x)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hf:real^2->real^1`; `(:real^2)`] CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "hf" THEN REWRITE_TAC[LIFT_SUB] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
    MP_TAC(SPEC `rh_pair_pl a` RH_EXCHANGE_TAP_LOWER_CONT) THEN
    MP_TAC(SPEC `g:pl` RH_EXCHANGE_TAP_LOWER_CONT) THEN
    SIMP_TAC[o_DEF; RH_PAIR_PL_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | rh_pl_fun g x <= rh_pair_eval a x} =
    {x:real^2 | (hf:real^2->real^1) x IN {y:real^1 | y$1 >= &0}}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[drop; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(:real^2) DIFF {x:real^2 | (hf:real^2->real^1) x IN {y:real^1 | y$1 >= &0}} =
    {x:real^2 | (hf:real^2->real^1) x IN {y:real^1 | y$1 < &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CONTINUOUS_CLOSED_PREIMAGE_UNIV;
      CLOSED_HALFSPACE_COMPONENT_GE];
    SUBGOAL_THEN `open {x:real^2 | (hf:real^2->real^1) x IN {y:real^1 | y$1 < &0}}`
     (fun th -> SIMP_TAC[th; INTERIOR_OPEN]) THENL
     [ASM_SIMP_TAC[CONTINUOUS_OPEN_PREIMAGE_UNIV; OPEN_HALFSPACE_COMPONENT_LT];
      ASM_SMT_TAC[drop; LIFT_DROP; RH_PAIR_APPLY_ZERO]]]);;

let RH_EXCHANGE_TAP_LOWER_SMALL = prove
 (`!a (g:pl) e.
        rh_pair_b a < rh_pl_fun g (vec 0) /\ &0 < e
        ==> ?h. &0 < h /\
                !kk t. (!x. rh_pl_fun g x <= rh_pl_fun kk x) /\
                       (!x. rh_pair_eval a x - h <= rh_pl_fun kk x)
                       ==> rh_bose_integral t
                             (\x. max (rh_pair_eval a x - rh_pl_fun kk x) (&0)) <= e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_EXCHANGE_TAP_LOWER_SETS) THEN
  ABBREV_TAC `S = {x | rh_pl_fun g x <= rh_pair_eval a x}` THEN
  MP_TAC(ISPEC `S:real^2->bool` RH_RADIAL_LT_TOP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= rh_radial_integral (\x:real^2. if x IN S then &1 else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_radial_integral; INTEGRAL_DROP_POS; rh_radial_integrable;
     ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP; REAL_LE_INV_EQ;
     NORM_POS_LE; REAL_POW_LE];
    ALL_TAC] THEN
  ABBREV_TAC `R = rh_radial_integral (\x:real^2. if x IN S then &1 else &0)` THEN
  SUBGOAL_THEN `&0 < e / (R + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `e / (R + &1)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gk") (LABEL_TAC "ak")) THEN
  ABBREV_TAC `F0 = \x:real^2. max (rh_pair_eval a x - rh_pl_fun kk x) (&0)` THEN
  SUBGOAL_THEN
   `!x:real^2. &0 <= F0 x /\ F0 x <= e / (R + &1) * (if x IN S then &1 else &0)`
  (LABEL_TAC "F0b") THENL
   [X_GEN_TAC `x:real^2` THEN EXPAND_TAC "F0" THEN
    REMOVE_THEN "gk" (MP_TAC o SPEC `x:real^2`) THEN
    REMOVE_THEN "ak" (MP_TAC o SPEC `x:real^2`) THEN
    UNDISCH_TAC `&0 < e / (R + &1)` THEN EXPAND_TAC "S" THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_radial_integrable (F0:real^2->real)` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RADIAL_DOMINATED THEN
    EXISTS_TAC `\x:real^2. e / (R + &1) * (if x IN S then &1 else &0)` THEN
    ASM_SIMP_TAC[RH_EXCHANGE_TAP_LOWER_RADIAL_CMUL] THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[]] THEN
    EXPAND_TAC "F0" THEN
    MATCH_MP_TAC RH_EXCHANGE_TAP_LOWER_MAX_MEASURABLE THEN
    REWRITE_TAC[o_DEF; LIFT_SUB] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
    MP_TAC(SPEC `rh_pair_pl a` RH_EXCHANGE_TAP_LOWER_CONT) THEN
    MP_TAC(SPEC `kk:pl` RH_EXCHANGE_TAP_LOWER_CONT) THEN
    SIMP_TAC[o_DEF; RH_PAIR_PL_APPLY];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_radial_integral (F0:real^2->real)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_LE_RADIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `rh_radial_integral (\x:real^2. e / (R + &1) * (if x IN S then &1 else &0))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_EXCHANGE_TAP_LOWER_RADIAL_MONO; RH_EXCHANGE_TAP_LOWER_RADIAL_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_EXCHANGE_TAP_LOWER_RADIAL_CMUL; real_div; GSYM REAL_MUL_ASSOC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_MUL_SYM; real_div; REAL_LE_LDIV_EQ]);;

let RH_BOSE_PRESS_ADD_TAP_LOWER = prove
 (`!(r:A ring) TT a z g e.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        z IN ring_carrier (rh_bose_signals r TT) /\ rh_bose_read r TT z g /\
        rh_pair_b a < rh_pl_fun g (vec 0) /\ &0 < e
        ==> ?h. &0 < h /\
                !(k:B ring) pr t w.
                    rh_pricing r k pr /\ &0 < t /\
                    w IN ring_carrier (rh_bose_weights k TT)
                    ==> lib_ereal_le
                          (rh_bose_press k (rh_bose_add_tap TT a z) pr t w)
                          (lib_ereal_add
                             (rh_bose_press k
                                (rh_bose_add_tap TT
                                   (rh_pair_mk (rh_pair_site a) (rh_pair_b a - h))
                                   z) pr t w)
                             (lib_ereal e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_EXCHANGE_TAP_LOWER_SMALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `b = rh_pair_mk (rh_pair_site a) (rh_pair_b a - h)` THEN
  ABBREV_TAC `UU = rh_bose_add_tap (TT:(A)rh_bose) b z` THEN
  SUBGOAL_THEN `rh_bose_law_at (r:A ring) (k:B ring) pr t` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_LAW];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_EXCHANGE_TAP_LOWER_ADD_TAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_press (k:B ring) (rh_bose_add_tap (UU:(A)rh_bose) a
    (z:idx->(idx->num)->A)) (pr:pricing) t
    (w:idx->(idx->num)->B)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `a:real^(2,1)finite_sum`;
                   `z:idx->(idx->num)->A`] RH_EXCHANGE_TAP_LOWER_ADD_TAP) THEN
    MP_TAC(ISPECL [`r:A ring`; `UU:(A)rh_bose`; `a:real^(2,1)finite_sum`;
                   `z:idx->(idx->num)->A`] RH_EXCHANGE_TAP_LOWER_ADD_TAP) THEN
    ASM_SIMP_TAC[rh_bose_signals] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o el 4 o CONJUNCTS o GEN_REWRITE_RULE I [rh_bose_law_at]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`rh_bose_add_tap (TT:(A)rh_bose) a (z:idx->(idx->num)->A)`;
      `rh_bose_add_tap (UU:(A)rh_bose) a (z:idx->(idx->num)->A)`;
      `I:idx->idx`; `w:idx->(idx->num)->B`]) THEN
    ASM_SIMP_TAC[RH_EXCHANGE_TAP_LOWER_WEIGHTS] THEN
    ASM_SMT_TAC[rh_bose_add_tap; RH_BOSE_EMBEDS_DOT_ADD_TAPS; I_O_ID; RH_BOSE_EMBEDS_TRANS;
      RH_BOSE_WEIGHT_RENAME_ID; rh_bose_weights; RH_SIGNAL_RENAME_ID; rh_bose_signals];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_EXCHANGE_TAP_LOWER_EREAL THEN
  EXISTS_TAC `rh_bose_integral t
     (\x. max (rh_pair_eval a x - rh_pl_fun (rh_pl_sup g (rh_pair_pl b)) x) (&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 RH_MASK_LAW)) THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SMT_TAC[rh_bose_weights; RH_PL_SUP_APPLY; RH_BOSE_READ_RULES; RH_BOSE_EMBEDS_READ;
      RH_SIGNAL_RENAME_ID; rh_bose_signals];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY; RH_PAIR_APPLY_DEF]]);;
