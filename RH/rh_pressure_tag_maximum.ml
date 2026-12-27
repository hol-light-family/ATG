(* ========================================================================= *)
(* The maximum rule (RH_LOCAL_DATA_TAG_VALID_SUP). Given a test signal for   *)
(* the maximum of two certified profiles, a mask that is free after          *)
(* normalization breaks it into test signals for the individual profiles.    *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_valid.ml, RH/rh_pressure_mask_law.ml,        *)
(* RH/rh_pressure_mask_read.ml, RH/rh_pressure_mask_approx.ml,               *)
(* RH/rh_pressure_exchange_cancel.ml).                                       *)
(*  - Validity is rh_local_data_tag_valid r k p D TT n x f; the maximum of   *)
(*    f and g is rh_pl_sup f g; the hypotheses are field k,                  *)
(*    ring_char k = 0, valid local data (rh_local_data_valid r k p D), a     *)
(*    valid system TT with FINITE labels, and a signal x of TT.              *)
(*                                                                           *)
(* Internal lemmas: RH_TAG_MAXIMUM_REFLECT, _SPLITTING (the splitting mask,  *)
(* through RH_MASK_EXISTS_APPROX over the index set (:bool)), _MASK_L        *)
(* (labels and rows of a masked system).                                     *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_valid.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_mask_read.ml";;
needs "RH/rh_pressure_mask_approx.ml";;
needs "RH/rh_pressure_exchange_cancel.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TAG_MAXIMUM_MASK_L = prove
 (`!(r:A ring) UU M z. rh_bose_l (rh_bose_mask r UU M z) = rh_bose_l UU /\
                       rh_bose_x (rh_bose_mask r UU M z) =
                       ixsum (rh_bose_x UU) (rh_mask_y M)`,
  REWRITE_TAC[rh_bose_mask; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
              rh_bose_label; rh_bose_x]);;

let RH_TAG_MAXIMUM_REFLECT = prove
 (`!(f:pl) c x. rh_pl_fun (rh_pl_add (rh_pl_const c) (rh_pl_rescale f (--(&1)))) x =
                c - rh_pl_fun f (--x)`,
  REWRITE_TAC[RH_PL_ADD_APPLY; RH_PL_CONST_APPLY; RH_PL_RESCALE_APPLY; VECTOR_MUL_LNEG;
    VECTOR_MUL_LID] THEN REAL_ARITH_TAC);;

let RH_TAG_MAXIMUM_SPLITTING = prove
 (`!(f:pl) g h b.
        (?delta. &0 < delta /\
                 !P. b + delta <= rh_pl_fun (rh_pl_sup f g) P + rh_pl_fun h (--P))
        ==> ?M. rh_mask_valid M /\
                (!P. rh_pl_fun (rh_mask_profile M) P < rh_pl_fun h P) /\
                (!c. c IN ixoption (rh_mask_y M)
                     ==> ?kk. (kk = f \/ kk = g) /\
                              ?d. &0 < d /\
                                  !P. b + d <= rh_pl_fun kk P +
                                               rh_pl_fun (rh_mask_clause M c) (--P))`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `delta:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`(:bool)`;
    `\i:bool. rh_pl_add (rh_pl_const (b + delta)) (rh_pl_rescale (if i then g else f) (--(&1)))`;
    `delta / &2`] RH_MASK_EXISTS_APPROX) THEN
  ASM_REWRITE_TAC[FINITE_BOOL; UNIV_NOT_EMPTY; REAL_HALF; IN_UNIV; RH_TAG_MAXIMUM_REFLECT] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:rh_mask` (X_CHOOSE_THEN `pc:idx->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `M:rh_mask` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[VECTOR_NEG_NEG; RH_PL_SUP_APPLY];
    ASM_SMT_TAC[VECTOR_NEG_NEG]]);;

let RH_LOCAL_DATA_TAG_VALID_SUP = prove
 (`!(r:A ring) (k:B ring) p D TT n x f g.
        field k /\ ring_char k = 0 /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_tag_valid r k p D TT n x f /\
        rh_local_data_tag_valid r k p D TT n x g
        ==> rh_local_data_tag_valid r k p D TT n x (rh_pl_sup f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RH_TAG_VALID_ALT] THEN
  MAP_EVERY X_GEN_TAC [`UU:(A)rh_bose`; `e:idx->idx`; `eta_r:idx->(idx->num)->A`;
                       `w:idx->(idx->num)->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_L) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_local_data_test]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h:pl` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_TAG_MAXIMUM_SPLITTING) THEN
  DISCH_THEN(X_CHOOSE_THEN `M:rh_mask` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "split")))) THEN
  MATCH_MP_TAC RH_LOCAL_DATA_MASK_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`M:rh_mask`; `eta_r:idx->(idx->num)->A`; `h:pl`] THEN
  ASM_SIMP_TAC[rh_bose_signals; rh_bose_weights; RH_BOSE_TAPPED_READ] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_X) THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (e:idx->idx) x IN
      ring_carrier (rh_signal_ring r (rh_bose_l TT) (rh_bose_x (UU:(A)rh_bose)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
    ASM_SMT_TAC[RH_SIGNAL_RENAME; rh_bose_signals];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_PHASE_IN)) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_mask r UU M (eta_r:idx->(idx->num)->A)) /\
    rh_bose_embeds r UU (rh_bose_mask r UU M eta_r) ixinl /\
    rh_mask_applied r M (rh_bose_mask r UU M eta_r) ixinr
      (rh_signal_rename r (rh_bose_l (UU:(A)rh_bose)) ixinl eta_r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_MASK; RH_BOSE_EMBEDS_MASK; RH_BOSE_APPLIED_MASK; rh_bose_signals];
      ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_mask_y M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_mask_valid]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)`]) THEN
  ABBREV_TAC `Ls = rh_bose_l (TT:(A)rh_bose)` THEN
  ABBREV_TAC `Ys = rh_bose_x (UU:(A)rh_bose)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_bose_weight_ring (k:B ring) (Ls:idx->bool) (Ys:idx->bool),
                       rh_bose_weight_ring k Ls (ixsum Ys (rh_mask_y M)))
                      (rh_bose_weight_rename k Ls ixinl) /\
    ring_homomorphism (rh_signal_ring (r:A ring) Ls Ys,
                       rh_signal_ring r Ls (ixsum Ys (rh_mask_y M)))
                      (rh_signal_rename r Ls ixinl)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hw") (LABEL_TAC "hs")) THENL
   [ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ABBREV_TAC `x1 = rh_signal_rename (r:A ring) (Ls:idx->bool) (e:idx->idx) x` THEN
  SUBGOAL_THEN
   `ring_mul (rh_signal_ring (r:A ring) (Ls:idx->bool) (Ys:idx->bool)) x1
       (eta_r:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring r Ls Ys) /\
    rh_signal_vanishes r Ls (ring_mul (rh_signal_ring r Ls Ys) x1 eta_r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RH_SIGNAL_VANISHES_MUL_LEFT];
    ALL_TAC] THEN
  USE_THEN "hw" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_RENAME_PHASE] THEN
  USE_THEN "hs" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ABBREV_TAC `Zs = ixsum (Ys:idx->bool) (rh_mask_y M)` THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl (eta_r:idx->(idx->num)->A) IN
      ring_carrier (rh_signal_ring r Ls (Zs:idx->bool)) /\
    rh_signal_rename r Ls ixinl (x1:idx->(idx->num)->A) IN
      ring_carrier (rh_signal_ring r Ls Zs)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Zs:idx->bool`; `M:rh_mask`; `ixinr`;
                 `rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl (eta_r:idx->(idx->num)->A)`]
    RH_MASK_SUM_SHARE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Zs" THEN REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ABBREV_TAC
   `sh = rh_mask_share (r:A ring) (Ls:idx->bool) (Zs:idx->bool) M ixinr
           (rh_signal_rename r Ls ixinl (eta_r:idx->(idx->num)->A))` THEN
  SUBGOAL_THEN
   `!c. c IN ixoption (rh_mask_y M)
        ==> (sh:idx->idx->(idx->num)->A) c IN
              ring_carrier (rh_signal_ring (r:A ring) (Ls:idx->bool) (Zs:idx->bool)) /\
            rh_signal_vanishes r Ls (sh c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:idx` THEN REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `y:idx` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    EXPAND_TAC "sh" THEN ASM_SMT_TAC[RH_MASK_SHARE_NONE; RH_MASK_SHARE_SOME; RH_SIGNAL_VANISHES_VAR;
      RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; RING_SUB; RING_SUM; RH_SIGNAL_VANISHES_SUB;
      RH_SIGNAL_VANISHES_RENAME; RH_SIGNAL_VANISHES_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ixoption (rh_mask_y M))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXOPTION]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `Zs:idx->bool`; `n:num`; `ixoption (rh_mask_y M)`;
                 `\c. ring_mul (rh_signal_ring (r:A ring) (Ls:idx->bool) (Zs:idx->bool))
                        (rh_signal_rename r Ls ixinl (x1:idx->(idx->num)->A))
                        ((sh:idx->idx->(idx->num)->A) c)`] RH_LOCAL_DATA_PHASE_SUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RH_SIGNAL_VANISHES_MUL_LEFT];
    DISCH_THEN SUBST1_TAC] THEN
  BETA_TAC THEN
  SUBGOAL_THEN `FINITE (Zs:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Zs" THEN MATCH_MP_TAC TR_BASIC_FINITE_IXSUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_GOOD_BALANCED THEN
  REWRITE_TAC[rh_bose_weights; RH_TAG_MAXIMUM_MASK_L] THEN
  RH_TAG_VALID_L_TAC `UU:(A)rh_bose` `TT:(A)rh_bose` THEN
  ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; RING_HOMOMORPHISM_IN_CARRIER] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
    `rh_bose_mask (r:A ring) UU M (eta_r:idx->(idx->num)->A)`;
    `rh_bose_weight_rename (k:B ring) (Ls:idx->bool) ixinl (w:idx->(idx->num)->B)`;
    `ixoption (rh_mask_y M)`] RH_LOCAL_DATA_GOOD_MUL_PROD) THEN
  REWRITE_TAC[rh_bose_weights; RH_TAG_MAXIMUM_MASK_L] THEN
  RH_TAG_VALID_L_TAC `UU:(A)rh_bose` `TT:(A)rh_bose` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
      `UU:(A)rh_bose`; `rh_bose_mask (r:A ring) UU M (eta_r:idx->(idx->num)->A)`;
      `ixinl`; `w:idx->(idx->num)->B`] RH_LOCAL_DATA_GOOD_RENAME) THEN
    REWRITE_TAC[rh_bose_weights; RH_TAG_MAXIMUM_MASK_L] THEN
    RH_TAG_VALID_L_TAC `UU:(A)rh_bose` `TT:(A)rh_bose` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:idx`; `v:idx->(idx->num)->B`] THEN STRIP_TAC THEN
  REMOVE_THEN "split" (MP_TAC o SPEC `c:idx`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:pl` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl (x1:idx->(idx->num)->A) =
    rh_signal_rename r Ls (ixinl o (e:idx->idx)) x`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_RENAME_RENAME; rh_bose_signals];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
    `rh_bose_mask (r:A ring) UU M (eta_r:idx->(idx->num)->A)`; `n:num`;
    `rh_signal_rename (r:A ring) (Ls:idx->bool) (ixinl o (e:idx->idx)) x`;
    `kk:pl`; `(sh:idx->idx->(idx->num)->A) c`; `v:idx->(idx->num)->B`]
    RH_LOCAL_DATA_TAG_VALID_GOOD) THEN
  REWRITE_TAC[rh_bose_weights; rh_bose_signals; RH_TAG_MAXIMUM_MASK_L] THEN
  RH_TAG_VALID_L_TAC `UU:(A)rh_bose` `TT:(A)rh_bose` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[RH_SIGNAL_RENAME; o_THM; TR_BASIC_IXINL_IN_IXSUM; rh_bose_signals];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_TAG_VALID_RENAME_GEN; RH_BOSE_EMBEDS_TRANS];
    ALL_TAC] THEN
  REWRITE_TAC[rh_local_data_test; RH_TAG_MAXIMUM_MASK_L] THEN
  RH_TAG_VALID_L_TAC `UU:(A)rh_bose` `TT:(A)rh_bose` THEN
  ASM_SIMP_TAC[] THEN
  EXISTS_TAC `rh_mask_clause M c` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:rh_mask`;
      `rh_bose_mask (r:A ring) UU M (eta_r:idx->(idx->num)->A)`; `ixinr`;
      `rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl (eta_r:idx->(idx->num)->A)`;
      `c:idx`] RH_MASK_APPLIED_TAPPED_SHARE) THEN
    REWRITE_TAC[RH_TAG_MAXIMUM_MASK_L] THEN
    RH_TAG_VALID_L_TAC `UU:(A)rh_bose` `TT:(A)rh_bose` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[]]);;
