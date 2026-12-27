(* ========================================================================= *)
(* Upper envelopes for mask families. One nonnegative budget can cover       *)
(* several masks on the same signal: the normalized pressure is at most the  *)
(* base pressure plus the integral of the budget, not the sum of separate    *)
(* bounds. More generally finitely many budgets, each earmarked for one      *)
(* signal; each mask is covered by an existing read, or by such a read       *)
(* together with one budget for its signal (RH_BOSE_NORM_PRESS_LE_BUDGET).   *)
(* Also the forms with individual bounds for each mask (_LE_SUM), and with   *)
(* every mask covered by existing reads (_LE_OF_READ), with the base system  *)
(* (_LE_BASE_BUDGET, _LE_BASE_SUM, _LE_BASE_OF_READ) or the system after     *)
(* another family as reference.                                              *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_compare.ml, RH/rh_pressure_mask_read.ml,    *)
(* RH/rh_pressure_mask_integrable.ml).                                       *)
(*  - As in RH/rh_pressure_mask_compare.ml: the mask law is not a            *)
(*    hypothesis (the proofs cite its upper bound, the second conjunct of    *)
(*    RH_MASK_LAW, at the coefficient and field types); the typing is        *)
(*    explicit (valid pricing, &0 < t, valid system with FINITE labels and   *)
(*    rows, weight in the weight ring); the mask families are indexed by     *)
(*    FINITE sets As, Bs of idx with valid masks and typed signals.          *)
(*  - The budgets are indexed by a FINITE set Gs of any type C, with         *)
(*    b:C->real^2->real and signals z j typed for j IN Gs; the sum over the  *)
(*    budgets is sum Gs. That b j is integrable for the Bose measure at t is *)
(*    rh_bose_integrable t (b j), and the integral is rh_bose_integral t.    *)
(*  - The profile of M i at the origin is                                    *)
(*    rh_pl_fun (rh_mask_profile (M i)) (vec 0), the order of PL functions   *)
(*    is rh_pl_le, the sum of a read g and a budget at p is                  *)
(*    rh_pl_fun g p + b j p, and that the mask i has the signal of the       *)
(*    budget j is the equality x i = z j (signals are EXTENSIONAL on the     *)
(*    labels). The reads in the system after the family N are                *)
(*    rh_bose_read r (rh_bose_masks r TT Bs N y) of the signals              *)
(*    rh_signal_rename r (rh_bose_l TT) ixinl (x i). The excess integral of  *)
(*    f over g is rh_bose_integral t (\p. max (f p - g p) (&0)).             *)
(*  - Internal: RH_BOSE_ENVELOPE_... (RH_BOSE_ENVELOPE_CHARGE charges a      *)
(*    function to one of the budgets; RH_BOSE_ENVELOPE_INDUCT is the         *)
(*    induction over the family behind RH_BOSE_NORM_PRESS_LE_BASE_BUDGET).   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_compare.ml";;
needs "RH/rh_pressure_mask_read.ml";;
needs "RH/rh_pressure_mask_integrable.ml";;
needs "RH/rh_pressure_mask_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Budget bounds.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_ENVELOPE_EREAL_STEP = prove
 (`!a p p' c d s s'.
        lib_ereal_le a (lib_ereal_add p' (lib_ereal s')) /\
        lib_ereal_le p' (lib_ereal_add (lib_ereal_add p (lib_ereal c)) (lib_ereal d)) /\
        d + s' = s
        ==> lib_ereal_le (lib_ereal_sub a (lib_ereal c)) (lib_ereal_add p (lib_ereal s))`,
  REWRITE_TAC[lib_ereal_sub] THEN LIB_EREAL_ARITH_TAC);;

let RH_BOSE_ENVELOPE_EREAL_NONNEG = prove
 (`!a s. &0 <= s ==> lib_ereal_le a (lib_ereal_add a (lib_ereal s))`,
  LIB_EREAL_ARITH_TAC);;

let RH_BOSE_ENVELOPE_EREAL_ADD0 = prove
 (`!a. lib_ereal_add a (lib_ereal (&0)) = a`,
  LIB_EREAL_ARITH_TAC);;

let RH_BOSE_ENVELOPE_INTEGRAL_NONNEG = prove
 (`!t f. (!p. &0 <= f p) ==> &0 <= rh_bose_integral t f`,
  ASM_SMT_TAC[rh_bose_integral; INTEGRAL_DROP_POS;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; rh_bose_integrable; LIFT_DROP; REAL_LE_MUL;
    RH_BOSE_PROJ_DENSITY_NONNEG]);;

let RH_BOSE_ENVELOPE_INTEGRAL_SUB = prove
 (`!t f g. &0 < t /\ rh_bose_integrable t f /\ rh_bose_integrable t g
           ==> rh_bose_integrable t (\p. f p - g p) /\
               rh_bose_integral t (\p. f p - g p) =
               rh_bose_integral t f - rh_bose_integral t g`,
  ASM_SIMP_TAC[REAL_SUB_LDISTRIB; LIFT_SUB; rh_bose_integrable; ABSOLUTELY_INTEGRABLE_SUB;
    rh_bose_integral; INTEGRAL_SUB; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_SUB]);;

let RH_BOSE_ENVELOPE_INTEGRAL_ZERO = prove
 (`!t. rh_bose_integral t (\p. &0) = &0`,
  GEN_TAC THEN REWRITE_TAC[rh_bose_integral] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_MUL_RZERO; LIFT_NUM; INTEGRAL_0; DROP_VEC]);;
let RH_BOSE_ENVELOPE_CHARGE = prove
 (`!t (Gs:C->bool) b d (can:C->bool).
        &0 < t /\ FINITE Gs /\
        (!j. j IN Gs ==> rh_bose_integrable t (b j)) /\
        (!j p. j IN Gs ==> &0 <= b j p) /\
        rh_bose_integrable t d /\
        ((!p. d p = &0) \/ ?j. j IN Gs /\ can j /\ !p. d p <= b j p)
        ==> ?b'. (!j. j IN Gs ==> rh_bose_integrable t (b' j)) /\
                 (!j p. j IN Gs ==> &0 <= b' j p) /\
                 (!j. j IN Gs ==> b' j = b j \/ can j /\ b' j = (\p. b j p - d p)) /\
                 rh_bose_integral t d + sum Gs (\j. rh_bose_integral t (b' j)) =
                 sum Gs (\j. rh_bose_integral t (b j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  STRIP_TAC THENL
   [EXISTS_TAC `b:C->real^2->real` THEN ASM_SMT_TAC[FUN_EQ_THM; RH_BOSE_ENVELOPE_INTEGRAL_ZERO];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i = j then (\p. (b:C->real^2->real) j p - d p) else b i` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ENVELOPE_INTEGRAL_SUB];
    ASM_SMT_TAC[];
    X_GEN_TAC `i:C` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i. rh_bose_integral t
                       (if i = j then (\p. (b:C->real^2->real) j p - d p) else b i)`;
                 `Gs:C->bool`; `j:C`] SUM_DELETE) THEN
  ASM_SMT_TAC[SUM_DELETE; SUM_EQ; RH_BOSE_ENVELOPE_INTEGRAL_SUB]);;

let RH_BOSE_ENVELOPE_MASK_FACTS = prove
 (`!(r:A ring) (k:B ring) TT w M z.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_mask_valid M /\ z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose r (rh_bose_mask r TT M z) /\
            FINITE (rh_bose_l (rh_bose_mask r TT M z)) /\
            FINITE (rh_bose_x (rh_bose_mask r TT M z)) /\
            rh_bose_weight_rename k (rh_bose_l TT) ixinl w IN
              ring_carrier (rh_bose_weights k (rh_bose_mask r TT M z)) /\
            (!y. y IN ring_carrier (rh_bose_signals r TT)
                 ==> rh_signal_rename r (rh_bose_l TT) ixinl y IN
                     ring_carrier (rh_bose_signals r (rh_bose_mask r TT M z))) /\
            rh_bose_embeds r TT (rh_bose_mask r TT M z) ixinl`,
  ASM_SMT_TAC[RH_BOSE_MASK; RH_BOSE_REINDEX_MASK_FINITE; RH_BOSE_EMBEDS_MASK; rh_bose_weights;
    rh_bose_signals; RH_BOSE_REINDEX_MASK_PROJ; RH_BOSE_REINDEX_WEIGHT_INL;
    RH_BOSE_REINDEX_SIGNAL_INL]);;
let RH_BOSE_ENVELOPE_INDUCT = prove
 (`!As. FINITE As
        ==> !(r:A ring) (k:B ring) pr t TT w M x (Gs:C->bool) b z.
              rh_pricing r k pr /\ &0 < t /\
              rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
              w IN ring_carrier (rh_bose_weights k TT) /\
              (!i. i IN As ==> rh_mask_valid (M i) /\
                               x i IN ring_carrier (rh_bose_signals r TT)) /\
              FINITE Gs /\
              (!j. j IN Gs ==> z j IN ring_carrier (rh_bose_signals r TT)) /\
              (!j. j IN Gs ==> rh_bose_integrable t (b j)) /\
              (!j p. j IN Gs ==> &0 <= b j p) /\
              (!i. i IN As
                   ==> ?g. rh_bose_read r TT (x i) g /\
                           rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                           rh_pl_fun g (vec 0) /\
                           (rh_pl_le (rh_mask_profile (M i)) g \/
                            ?j. j IN Gs /\ x i = z j /\
                                !p. rh_pl_fun (rh_mask_profile (M i)) p <=
                                    rh_pl_fun g p + b j p))
              ==> lib_ereal_le (rh_bose_norm_press r k TT pr t As M x w)
                    (lib_ereal_add (rh_bose_press k TT pr t w)
                       (lib_ereal (sum Gs (\j. rh_bose_integral t (b j)))))`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_NORM_PRESS_EMPTY; RH_BOSE_ENVELOPE_EREAL_NONNEG; SUM_POS_LE;
                RH_BOSE_ENVELOPE_INTEGRAL_NONNEG];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i0:idx`; `s:idx->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:idx->pl` (LABEL_TAC "gg")) THEN
  SUBGOAL_THEN `rh_mask_valid ((M:idx->rh_mask) i0) /\
                (x:idx->idx->(idx->num)->A) i0 IN ring_carrier (rh_bose_signals (r:A ring) TT)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `TT:(A)rh_bose`; `w:idx->(idx->num)->B`;
                 `(M:idx->rh_mask) i0`; `(x:idx->idx->(idx->num)->A) i0`]
    RH_BOSE_ENVELOPE_MASK_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `S0 = {j | j IN (i0:idx) INSERT s /\
                        (x:idx->idx->(idx->num)->A) j = x i0}` THEN
  SUBGOAL_THEN `FINITE (S0:idx->bool) /\ ~(S0 = {}) /\ (i0:idx) IN S0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S0" THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_INSERT; GSYM MEMBER_NOT_EMPTY;
                 IN_ELIM_THM; IN_INSERT] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `G = rh_pl_finset_sup (S0:idx->bool) (gg:idx->pl)` THEN
  SUBGOAL_THEN `rh_bose_read (r:A ring) TT ((x:idx->idx->(idx->num)->A) i0) G`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC RH_BOSE_READ_SUP_PRIME THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "S0" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN S0 ==> rh_pl_le ((gg:idx->pl) j) G` ASSUME_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[rh_pl_le; RH_PL_FIN_SUP_APPLY] THEN
    ASM_SMT_TAC[RH_LE_FIN_SUP];
    ALL_TAC] THEN
  USE_THEN "gg" (MP_TAC o SPEC `i0:idx`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c0"))) THEN
  SUBGOAL_THEN `rh_pl_le ((gg:idx->pl) i0) G` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[rh_pl_le] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `rh_pl_fun (rh_mask_profile ((M:idx->rh_mask) i0)) (vec 0) < rh_pl_fun G (vec 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`t:real`; `Gs:C->bool`; `b:C->real^2->real`; `\p. max (rh_pl_fun (rh_mask_profile ((M:idx->rh_mask) i0)) p - rh_pl_fun G p) (&0)`;
                           `\j:C. (x:idx->idx->(idx->num)->A) i0 = z j`]
    RH_BOSE_ENVELOPE_CHARGE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_PL_INTEGRABLE_EXCESS THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[rh_pl_le]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':C->real^2->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "upd") ASSUME_TAC)))) THEN
  REMOVE_THEN "IH" (MP_TAC o SPECL [`r:A ring`; `k:B ring`; `(pr:pricing)`; `t:real`;
    `rh_bose_mask (r:A ring) TT ((M:idx->rh_mask) i0) ((x:idx->idx->(idx->num)->A) i0)`;
    `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w`;
    `M:idx->rh_mask`;
    `\j. rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
           ((x:idx->idx->(idx->num)->A) j)`;
    `Gs:C->bool`; `b':C->real^2->real`;
    `\j. rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
           ((z:C->idx->(idx->num)->A) j)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_INSERT] THEN
    X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(kk:idx) IN i0 INSERT s` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    USE_THEN "gg" (fun th -> MP_TAC(MP (SPEC `kk:idx` th)
                     (ASSUME `(kk:idx) IN i0 INSERT s`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    STRIP_TAC THENL
     [EXISTS_TAC `(gg:idx->pl) kk` THEN ASM_SIMP_TAC[RH_BOSE_EMBEDS_READ];
      ALL_TAC] THEN
    USE_THEN "upd" (fun th -> MP_TAC(MP (SPEC `j:C` th) (ASSUME `(j:C) IN Gs`))) THEN
    STRIP_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_EMBEDS_READ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kk:idx) IN S0` ASSUME_TAC THENL
     [EXPAND_TAC "S0" THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `rh_pl_le ((gg:idx->pl) kk) G` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[rh_pl_le] THEN DISCH_TAC] THEN
    EXISTS_TAC `rh_pl_sup G (rh_mask_profile ((M:idx->rh_mask) i0))` THEN
    ASM_SMT_TAC[RH_BOSE_READ_RULES; RH_BOSE_EMBEDS_READ; RH_BOSE_READ_MASK; RH_PL_SUP_APPLY];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `(pr:pricing)`; `t:real`; `TT:(A)rh_bose`;
                 `w:idx->(idx->num)->B`; `(i0:idx) INSERT s`; `M:idx->rh_mask`;
                 `x:idx->idx->(idx->num)->A`; `i0:idx`] RH_BOSE_NORM_PRESS_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `((i0:idx) INSERT s) DELETE i0 = s` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_ENVELOPE_EREAL_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`rh_bose_press (k:B ring)
       (rh_bose_mask (r:A ring) TT ((M:idx->rh_mask) i0) ((x:idx->idx->(idx->num)->A) i0))
       (pr:pricing) t (rh_bose_weight_rename k (rh_bose_l (TT:(A)rh_bose)) ixinl w)`;
    `rh_bose_integral t (\p. max (rh_pl_fun (rh_mask_profile ((M:idx->rh_mask) i0)) p - rh_pl_fun G p) (&0))`;
    `sum (Gs:C->bool) (\j. rh_bose_integral t ((b':C->real^2->real) j))`] THEN
  ASM_SIMP_TAC[RH_MASK_LAW]);;
let RH_BOSE_ENVELOPE_MASKS_FACTS = prove
 (`!(r:A ring) (k:B ring) TT w Bs N y.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\ FINITE Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose r (rh_bose_masks r TT Bs N y) /\
            FINITE (rh_bose_l (rh_bose_masks r TT Bs N y)) /\
            FINITE (rh_bose_x (rh_bose_masks r TT Bs N y)) /\
            rh_bose_weight_rename k (rh_bose_l TT) ixinl w IN
              ring_carrier (rh_bose_weights k (rh_bose_masks r TT Bs N y)) /\
            (!v. v IN ring_carrier (rh_bose_signals r TT)
                 ==> rh_signal_rename r (rh_bose_l TT) ixinl v IN
                     ring_carrier (rh_bose_signals r (rh_bose_masks r TT Bs N y)))`,
  ASM_SMT_TAC[RH_BOSE_MASKS; RH_BOSE_REINDEX_MASKS_FINITE; rh_bose_weights; rh_bose_signals;
    RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_REINDEX_WEIGHT_INL; RH_BOSE_REINDEX_SIGNAL_INL]);;

let RH_BOSE_NORM_PRESS_LE_BASE_BUDGET = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M x (Gs:C->bool) b z.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         x i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Gs /\
        (!j. j IN Gs ==> z j IN ring_carrier (rh_bose_signals r TT)) /\
        (!j. j IN Gs ==> rh_bose_integrable t (b j)) /\
        (!j p. j IN Gs ==> &0 <= b j p) /\
        (!i. i IN As
             ==> ?g. rh_bose_read r TT (x i) g /\
                     rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                     rh_pl_fun g (vec 0) /\
                     (rh_pl_le (rh_mask_profile (M i)) g \/
                      ?j. j IN Gs /\ x i = z j /\
                          !p. rh_pl_fun (rh_mask_profile (M i)) p <=
                              rh_pl_fun g p + b j p))
        ==> lib_ereal_le (rh_bose_norm_press r k TT pr t As M x w)
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (lib_ereal (sum Gs (\j. rh_bose_integral t (b j)))))`,
  ASM_SMT_TAC[RH_BOSE_ENVELOPE_INDUCT]);;

let RH_BOSE_NORM_PRESS_LE_BUDGET = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M x Bs N y (Gs:C->bool) b z.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         x i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Gs /\
        (!j. j IN Gs ==> z j IN ring_carrier (rh_bose_signals r TT)) /\
        (!j. j IN Gs ==> rh_bose_integrable t (b j)) /\
        (!j p. j IN Gs ==> &0 <= b j p) /\
        (!i. i IN As
             ==> ?g. rh_bose_read r (rh_bose_masks r TT Bs N y)
                       (rh_signal_rename r (rh_bose_l TT) ixinl (x i)) g /\
                     rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                     rh_pl_fun g (vec 0) /\
                     (rh_pl_le (rh_mask_profile (M i)) g \/
                      ?j. j IN Gs /\ x i = z j /\
                          !p. rh_pl_fun (rh_mask_profile (M i)) p <=
                              rh_pl_fun g p + b j p))
        ==> lib_ereal_le (rh_bose_norm_press r k TT pr t As M x w)
              (lib_ereal_add (rh_bose_norm_press r k TT pr t Bs N y w)
                 (lib_ereal (sum Gs (\j. rh_bose_integral t (b j)))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_COMPARE THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_BASE_BUDGET THEN
  EXISTS_TAC `\j. rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
                    ((z:C->idx->(idx->num)->A) j)` THEN
  ASM_SMT_TAC[RH_BOSE_ENVELOPE_MASKS_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* Individual bounds.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_NORM_PRESS_LE_BASE_SUM = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M x g.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         x i IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN As ==> rh_bose_read r TT (x i) (g i)) /\
        (!i. i IN As
             ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                 rh_pl_fun (g i) (vec 0))
        ==> lib_ereal_le (rh_bose_norm_press r k TT pr t As M x w)
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (lib_ereal
                    (sum As (\i. rh_bose_integral t
                                   (\p. max (rh_pl_fun (rh_mask_profile (M i)) p -
                                             rh_pl_fun (g i) p) (&0))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `k:B ring`; `(pr:pricing)`; `t:real`; `TT:(A)rh_bose`;
    `w:idx->(idx->num)->B`; `As:idx->bool`; `M:idx->rh_mask`;
    `x:idx->idx->(idx->num)->A`; `As:idx->bool`;
    `\i:idx p:real^2. max (rh_pl_fun (rh_mask_profile ((M:idx->rh_mask) i)) p -
                           rh_pl_fun ((g:idx->pl) i) p) (&0)`;
    `x:idx->idx->(idx->num)->A`] RH_BOSE_NORM_PRESS_LE_BASE_BUDGET)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_PL_INTEGRABLE_EXCESS] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[]]);;

let RH_BOSE_NORM_PRESS_LE_SUM = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M x Bs N y g.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         x i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN As
             ==> rh_bose_read r (rh_bose_masks r TT Bs N y)
                   (rh_signal_rename r (rh_bose_l TT) ixinl (x i)) (g i)) /\
        (!i. i IN As
             ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                 rh_pl_fun (g i) (vec 0))
        ==> lib_ereal_le (rh_bose_norm_press r k TT pr t As M x w)
              (lib_ereal_add (rh_bose_norm_press r k TT pr t Bs N y w)
                 (lib_ereal
                    (sum As (\i. rh_bose_integral t
                                   (\p. max (rh_pl_fun (rh_mask_profile (M i)) p -
                                             rh_pl_fun (g i) p) (&0))))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_COMPARE THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_BASE_SUM THEN ASM_SIMP_TAC[RH_BOSE_ENVELOPE_MASKS_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* Covering by existing reads.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_NORM_PRESS_LE_BASE_OF_READ = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M x.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         x i IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN As
             ==> ?g. rh_bose_read r TT (x i) g /\
                     rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                     rh_pl_fun g (vec 0) /\
                     rh_pl_le (rh_mask_profile (M i)) g)
        ==> lib_ereal_le (rh_bose_norm_press r k TT pr t As M x w)
                         (rh_bose_press k TT pr t w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `k:B ring`; `(pr:pricing)`; `t:real`; `TT:(A)rh_bose`;
    `w:idx->(idx->num)->B`; `As:idx->bool`; `M:idx->rh_mask`;
    `x:idx->idx->(idx->num)->A`; `{}:num->bool`; `\j:num p:real^2. &0`;
    `\j:num. ring_0 (rh_bose_signals (r:A ring) (TT:(A)rh_bose))`]
    RH_BOSE_NORM_PRESS_LE_BASE_BUDGET)) THEN
  ASM_SMT_TAC[SUM_CLAUSES; FINITE_EMPTY; RH_BOSE_ENVELOPE_EREAL_ADD0]);;

let RH_BOSE_NORM_PRESS_LE_OF_READ = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M x Bs N y.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         x i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN As
             ==> ?g. rh_bose_read r (rh_bose_masks r TT Bs N y)
                       (rh_signal_rename r (rh_bose_l TT) ixinl (x i)) g /\
                     rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                     rh_pl_fun g (vec 0) /\
                     rh_pl_le (rh_mask_profile (M i)) g)
        ==> lib_ereal_le (rh_bose_norm_press r k TT pr t As M x w)
                         (rh_bose_norm_press r k TT pr t Bs N y w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_ENVELOPE_MASKS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `(pr:pricing)`; `t:real`; `TT:(A)rh_bose`;
                 `w:idx->(idx->num)->B`; `As:idx->bool`; `M:idx->rh_mask`;
                 `x:idx->idx->(idx->num)->A`; `Bs:idx->bool`; `N:idx->rh_mask`;
                 `y:idx->idx->(idx->num)->A`; `lib_ereal (&0)`]
    RH_BOSE_NORM_PRESS_COMPARE) THEN
  ASM_SMT_TAC[RH_BOSE_ENVELOPE_EREAL_ADD0; RH_BOSE_NORM_PRESS_LE_BASE_OF_READ]);;
