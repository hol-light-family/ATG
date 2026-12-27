(* ========================================================================= *)
(* Occurrences of a mask in a system (rh_mask_applied) and the universal     *)
(* property of applying one mask or a family of masks: embeddings out of     *)
(* the extended system are an embedding of the old system plus an applied    *)
(* mask in the target (RH_BOSE_MASK_EMBEDS_IFF, RH_BOSE_MASKS_EMBEDS_IFF).   *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_apply.ml,                                   *)
(* RH/rh_pressure_bose_universal.ml).                                        *)
(*  - An occurrence of the mask M in TT, at the rows j and for the signal z, *)
(*    is rh_mask_applied r M TT j z; its first conjunct says also that j     *)
(*    maps the mask rows into the rows of TT.                                *)
(*  - The map f of the universal property is injective on the row format of  *)
(*    the extended system; its restriction to the old rows is f o ixinl, to  *)
(*    the rows of the mask i of a family \y. f (ixinr (ixpair i y)).         *)
(*  - RH_BOSE_EMBEDS_MASK and RH_BOSE_EMBEDS_MASKS are the embedding of the  *)
(*    old system into the extended one.                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_universal.ml";;
needs "RH/rh_pressure_mask_apply.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_MASK_RENAME_SHARE = prove
 (`!(r:A ring) Ls Xs Zs M j z c f.
        rh_mask_valid M /\ (!y. y IN rh_mask_y M ==> j y IN Xs) /\
        (!x. x IN Xs ==> f x IN Zs) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\
        c IN ixoption (rh_mask_y M)
        ==> rh_signal_rename r Ls f (rh_mask_share r Ls Xs M j z c) =
            rh_mask_share r Ls Zs M (f o j) (rh_signal_rename r Ls f z) c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_mask_y M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_mask_valid]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_signal_ring (r:A ring) (Ls:idx->bool) Xs,
                       rh_signal_ring r Ls Zs) (rh_signal_rename r Ls (f:idx->idx))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_SIGNAL_RENAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    REWRITE_RULE[ixoption; IN_INSERT; IN_IMAGE]) THEN
  ASM_SIMP_TAC[RH_MASK_SHARE_NONE; RH_MASK_SHARE_SOME; RH_SIGNAL_RENAME_VAR; RING_HOMOMORPHISM_SUB;
    RING_SUM; RING_HOMOMORPHISM_SUM; RH_SIGNAL_VAR; o_DEF]);;

let RH_MASK_RENAME_TAP_SIG = prove
 (`!(r:A ring) Ls Xs Zs M j z i f.
        rh_mask_valid M /\ (!y. y IN rh_mask_y M ==> j y IN Xs) /\
        (!x. x IN Xs ==> f x IN Zs) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\ i IN rh_mask_tap M
        ==> rh_signal_rename r Ls f (rh_mask_tap_sig r Ls Xs M j z i) =
            rh_mask_tap_sig r Ls Zs M (f o j) (rh_signal_rename r Ls f z) i`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_mask_tap; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXSIGMA] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_mask_tap_sig; TR_BASIC_IXCASE; TR_BASIC_IXPAIR] THENL
   [MATCH_MP_TAC RH_MASK_RENAME_SHARE THEN
    ASM_REWRITE_TAC[RH_MASK_IXOPTION_LEMMA];
    REWRITE_TAC[RH_SIGNAL_RENAME_VAR; o_THM]]);;

let rh_mask_applied = new_definition
 `rh_mask_applied (r:A ring) (M:rh_mask) (TT:(A)rh_bose) (j:idx->idx)
                  (z:idx->(idx->num)->A) <=>
    (!y. y IN rh_mask_y M
         ==> j y IN rh_bose_x TT /\ rh_bose_row TT (j y) = rh_mask_row M y) /\
    (!i. i IN rh_mask_tap M
         ==> rh_bose_taps r TT
               (rh_mask_tap_sig r (rh_bose_l TT) (rh_bose_x TT) M j z i)
               (rh_mask_tap_loc M i))`;;

let RH_MASK_APPLIED_HEAD = prove
 (`!(r:A ring) M TT j z i.
        rh_mask_applied r M TT j z /\ i IN rh_mask_i M
        ==> rh_bose_taps r TT
              (rh_mask_share r (rh_bose_l TT) (rh_bose_x TT) M j z ixnone)
              (rh_mask_head M i)`,
  REWRITE_TAC[rh_mask_applied] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ixinl i`) THEN
  ASM_SIMP_TAC[rh_mask_tap; TR_BASIC_IXINL_IN_IXSUM; rh_mask_tap_sig; TR_BASIC_IXCASE;
    RH_MASK_TAP_LOC]);;

let RH_MASK_APPLIED_SIDE = prove
 (`!(r:A ring) M TT j z y i.
        rh_mask_applied r M TT j z /\ y IN rh_mask_y M /\ i IN rh_mask_j M y
        ==> rh_bose_taps r TT (rh_signal_var r (rh_bose_l TT) (j y))
                         (rh_mask_side M y i)`,
  REWRITE_TAC[rh_mask_applied] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ixinr (ixpair y i)`) THEN
  ASM_SIMP_TAC[rh_mask_tap; TR_BASIC_IXINL_IN_IXSUM; rh_mask_tap_sig; TR_BASIC_IXCASE;
    RH_MASK_TAP_LOC; TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR]);;

let RH_MASK_APPLIED_SIDE_FACET = prove
 (`!(r:A ring) M TT j z y i.
        rh_mask_applied r M TT j z /\ y IN rh_mask_y M /\
        i IN ixoption (rh_mask_j M y)
        ==> rh_bose_taps r TT (rh_signal_var r (rh_bose_l TT) (j y))
                         (rh_mask_side_facet M y i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ixoption; IN_INSERT; IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RH_MASK_SIDE_FACET_NONE; RH_MASK_SIDE_FACET_SOME] THENL
   [UNDISCH_TAC `rh_mask_applied (r:A ring) M TT j z` THEN
    REWRITE_TAC[rh_mask_applied] THEN
    DISCH_THEN(MP_TAC o SPEC `y:idx` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_BOSE_TAPS_ROW_RULE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RH_MASK_APPLIED_SIDE THEN ASM_MESON_TAC[]]);;

let RH_MASK_APPLIED_RENAME = prove
 (`!(r:A ring) M TT UU j z f.
        rh_bose r TT /\ rh_bose r UU /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        rh_mask_applied r M TT j z /\ rh_bose_embeds r TT UU f
        ==> rh_mask_applied r M UU (f o j)
              (rh_signal_rename r (rh_bose_l TT) f z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_mask_applied] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose_embeds]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[o_THM; rh_bose_embeds];
    ALL_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) f
      (rh_mask_tap_sig r (rh_bose_l TT) (rh_bose_x TT) M j z i) =
    rh_mask_tap_sig r (rh_bose_l TT) (rh_bose_x (UU:(A)rh_bose)) M (f o j)
      (rh_signal_rename r (rh_bose_l TT) f z) i`
  (SUBST1_TAC o SYM) THENL
   [ASM_SMT_TAC[RH_MASK_RENAME_TAP_SIG; rh_bose_signals; rh_bose_embeds];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_TAPS THEN ASM_SIMP_TAC[]);;

let RH_MASK_SIG_RENAME_LEMMA = prove
 (`!(r:A ring) Ls Xs Zs M z f t.
        rh_mask_valid M /\ z IN ring_carrier (rh_signal_ring r Ls Xs) /\
        (!x. x IN ixsum Xs (rh_mask_y M) ==> f x IN Zs) /\
        t IN rh_mask_tap M
        ==> rh_signal_rename r Ls f
              (rh_mask_tap_sig r Ls (ixsum Xs (rh_mask_y M)) M ixinr
                 (rh_signal_rename r Ls ixinl z) t) =
            rh_mask_tap_sig r Ls Zs M (f o ixinr)
              (rh_signal_rename r Ls (f o ixinl) z) t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `ixsum Xs (rh_mask_y M)`;
                 `Zs:idx->bool`; `M:rh_mask`; `ixinr`;
                 `rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl
                    (z:idx->(idx->num)->A)`;
                 `t:idx`; `f:idx->idx`] RH_MASK_RENAME_TAP_SIG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RH_SIGNAL_RENAME_RENAME]);;

let RH_BOSE_MASK_EMBEDS_IFF = prove
 (`!(r:A ring) TT UU M z f.
        rh_bose r TT /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        (!u v. u IN ixsum (rh_bose_x TT) (rh_mask_y M) /\
               v IN ixsum (rh_bose_x TT) (rh_mask_y M) /\ f u = f v ==> u = v)
        ==> (rh_bose_embeds r (rh_bose_mask r TT M z) UU f <=>
             rh_bose_embeds r TT UU (f o ixinl) /\
             rh_mask_applied r M UU (f o ixinr)
               (rh_signal_rename r (rh_bose_l TT) (f o ixinl) z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_add_rows r TT (rh_mask_y M) (rh_mask_row M)) /\
    rh_bose_l (rh_bose_add_rows (r:A ring) TT (rh_mask_y M) (rh_mask_row M)) =
    rh_bose_l TT /\
    rh_bose_x (rh_bose_add_rows (r:A ring) TT (rh_mask_y M) (rh_mask_row M)) =
    ixsum (rh_bose_x TT) (rh_mask_y M)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl z IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT)
                    (ixsum (rh_bose_x TT) (rh_mask_y M)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                  (rh_bose_x TT)` THEN
    ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_mask] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `rh_bose_add_rows (r:A ring) TT (rh_mask_y M) (rh_mask_row M)`;
    `UU:(A)rh_bose`; `rh_mask_tap M`; `rh_mask_tap_loc M`;
    `rh_mask_tap_sig (r:A ring) (rh_bose_l (TT:(A)rh_bose))
       (ixsum (rh_bose_x TT) (rh_mask_y M)) M ixinr
       (rh_signal_rename r (rh_bose_l TT) ixinl z)`; `f:idx->idx`]
   RH_BOSE_ADD_TAPS_EMBEDS_IFF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; rh_mask_valid; rh_mask_tap; TR_BASIC_FINITE_IXSUM;
     TR_BASIC_FINITE_IXSIGMA; RH_MASK_TAP_SIG_IN; TR_BASIC_IXINL_IN_IXSUM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `z IN ring_carrier (rh_signal_ring (r:A ring)
                  (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM rh_bose_signals]; ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_bose_embeds]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `UU:(A)rh_bose`; `rh_mask_y M`;
                   `rh_mask_row M`; `f:idx->idx`] RH_BOSE_ADD_ROWS_EMBEDS_IFF) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o EQ_MP th)) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[rh_mask_applied; o_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM]; ALL_TAC] THEN
    X_GEN_TAC `t:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                   `rh_bose_x (UU:(A)rh_bose)`; `M:rh_mask`;
                   `z:idx->(idx->num)->A`; `f:idx->idx`; `t:idx`]
                  RH_MASK_SIG_RENAME_LEMMA) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose_embeds]; ALL_TAC] THEN
  UNDISCH_TAC `rh_mask_applied (r:A ring) M UU (f o ixinr)
                 (rh_signal_rename r (rh_bose_l (TT:(A)rh_bose)) (f o ixinl) z)` THEN
  ASM_REWRITE_TAC[rh_mask_applied; o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ixsum (rh_bose_x (TT:(A)rh_bose)) (rh_mask_y M)
        ==> f x IN rh_bose_x (UU:(A)rh_bose)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_BOSE_FORALL_IXSUM] THEN ASM_SMT_TAC[rh_bose_embeds; o_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ADD_ROWS_EMBEDS_IFF];
    ALL_TAC] THEN
  X_GEN_TAC `t:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `rh_bose_x (UU:(A)rh_bose)`; `M:rh_mask`;
                 `z:idx->(idx->num)->A`; `f:idx->idx`; `t:idx`]
                RH_MASK_SIG_RENAME_LEMMA) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[]);;

let RH_MASK_FORALL_IXSIGMA = prove
 (`!J B P. (!t. t IN ixsigma J B ==> P t) <=>
           (!a b. a IN J /\ b IN B a ==> P (ixpair a b))`,
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN MESON_TAC[]);;

let RH_MASK_SIG_RENAME_GEN = prove
 (`!(r:A ring) Ls Xs S Zs M j z f t.
        rh_mask_valid M /\ z IN ring_carrier (rh_signal_ring r Ls Xs) /\
        (!y. y IN rh_mask_y M ==> j y IN ixsum Xs S) /\
        (!x. x IN ixsum Xs S ==> f x IN Zs) /\
        t IN rh_mask_tap M
        ==> rh_signal_rename r Ls f
              (rh_mask_tap_sig r Ls (ixsum Xs S) M j
                 (rh_signal_rename r Ls ixinl z) t) =
            rh_mask_tap_sig r Ls Zs M (f o j)
              (rh_signal_rename r Ls (f o ixinl) z) t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `ixsum Xs S`;
                 `Zs:idx->bool`; `M:rh_mask`; `j:idx->idx`;
                 `rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl
                    (z:idx->(idx->num)->A)`;
                 `t:idx`; `f:idx->idx`] RH_MASK_RENAME_TAP_SIG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RH_SIGNAL_RENAME_RENAME]);;

let RH_BOSE_MASKS_EMBEDS_IFF = prove
 (`!(r:A ring) TT UU As M z f.
        rh_bose r TT /\ FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        (!u v. u IN ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i))) /\
               v IN ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i))) /\
               f u = f v ==> u = v)
        ==> (rh_bose_embeds r (rh_bose_masks r TT As M z) UU f <=>
             rh_bose_embeds r TT UU (f o ixinl) /\
             (!i. i IN As
                  ==> rh_mask_applied r (M i) UU (\y. f (ixinr (ixpair i y)))
                        (rh_signal_rename r (rh_bose_l TT) (f o ixinl) (z i))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_add_rows r TT
       (ixsigma As (\i. rh_mask_y (M i)))
       (\y. rh_mask_row (M (ixfst y)) (ixsnd y))) /\
    rh_bose_l (rh_bose_add_rows (r:A ring) TT
       (ixsigma As (\i. rh_mask_y (M i)))
       (\y. rh_mask_row (M (ixfst y)) (ixsnd y))) = rh_bose_l TT /\
    rh_bose_x (rh_bose_add_rows (r:A ring) TT
       (ixsigma As (\i. rh_mask_y (M i)))
       (\y. rh_mask_row (M (ixfst y)) (ixsnd y))) =
    ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN As ==> (z:idx->idx->(idx->num)->A) i IN
        ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                        (rh_bose_x TT))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM rh_bose_signals]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN As ==>
        rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
          ((z:idx->idx->(idx->num)->A) i) IN
        ring_carrier (rh_signal_ring r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i)))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                  (rh_bose_x TT)` THEN
    ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_masks] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `rh_bose_add_rows (r:A ring) TT (ixsigma As (\i. rh_mask_y (M i)))
       (\y. rh_mask_row (M (ixfst y)) (ixsnd y))`;
    `UU:(A)rh_bose`; `ixsigma As (\i. rh_mask_tap (M i))`;
    `\t. rh_mask_tap_loc (M (ixfst t)) (ixsnd t)`;
    `\t. rh_mask_tap_sig (r:A ring) (rh_bose_l (TT:(A)rh_bose))
           (ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i))))
           (M (ixfst t)) (\y. ixinr (ixpair (ixfst t) y))
           (rh_signal_rename r (rh_bose_l TT) ixinl (z (ixfst t))) (ixsnd t)`;
    `f:idx->idx`]
   RH_BOSE_ADD_TAPS_EMBEDS_IFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_signals] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_FINITE_IXSIGMA; rh_mask_valid; rh_mask_tap; TR_BASIC_FINITE_IXSUM];
      REWRITE_TAC[RH_MASK_FORALL_IXSIGMA; TR_BASIC_IXPAIR] THEN
      ASM_SMT_TAC[RH_MASK_TAP_SIG_IN; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RH_MASK_FORALL_IXSIGMA; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `!a. (f:idx->idx) o (\y. ixinr (ixpair a y)) = (\y. f (ixinr (ixpair a y)))`
  ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_bose_embeds]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `UU:(A)rh_bose`;
                   `ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i))`;
                   `\y. rh_mask_row ((M:idx->rh_mask) (ixfst y)) (ixsnd y)`;
                   `f:idx->idx`] RH_BOSE_ADD_ROWS_EMBEDS_IFF) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o EQ_MP th)) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[rh_mask_applied] THEN
    X_GEN_TAC `a:idx` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR];
      ALL_TAC] THEN
    X_GEN_TAC `t:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                   `ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i))`;
                   `rh_bose_x (UU:(A)rh_bose)`; `(M:idx->rh_mask) a`;
                   `\y:idx. ixinr (ixpair a y)`;
                   `(z:idx->idx->(idx->num)->A) a`; `f:idx->idx`; `t:idx`]
                  RH_MASK_SIG_RENAME_GEN) THEN
    ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose_embeds]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_mask_applied]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)`]) THEN
  SUBGOAL_THEN
   `!x. x IN ixsum (rh_bose_x (TT:(A)rh_bose)) (ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i)))
        ==> f x IN rh_bose_x (UU:(A)rh_bose)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_BOSE_FORALL_IXSUM; RH_MASK_FORALL_IXSIGMA] THEN
    ASM_SMT_TAC[rh_bose_embeds; o_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `UU:(A)rh_bose`;
                   `ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i))`;
                   `\y. rh_mask_row ((M:idx->rh_mask) (ixfst y)) (ixsnd y)`;
                   `f:idx->idx`] RH_BOSE_ADD_ROWS_EMBEDS_IFF) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RH_MASK_FORALL_IXSIGMA; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:idx`; `t:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i))`;
                 `rh_bose_x (UU:(A)rh_bose)`; `(M:idx->rh_mask) a`;
                 `\y:idx. ixinr (ixpair a y)`;
                 `(z:idx->idx->(idx->num)->A) a`; `f:idx->idx`; `t:idx`]
                RH_MASK_SIG_RENAME_GEN) THEN
  ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA]);;

let RH_BOSE_EMBEDS_MASK = prove
 (`!(r:A ring) TT M z.
        rh_bose r TT /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_embeds r TT (rh_bose_mask r TT M z) ixinl`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_mask] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1(ISPEC `ixinl` I_O_ID))] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_TRANS THEN
  EXISTS_TAC `rh_bose_add_rows (r:A ring) TT (rh_mask_y M) (rh_mask_row M)` THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; RH_BOSE_EMBEDS_ADD_ROWS] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_ADD_TAPS THEN ASM_SIMP_TAC[RH_BOSE_ADD_ROWS] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_mask_valid; rh_mask_tap; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_signals; rh_bose_add_rows; rh_bose_l; rh_bose_label;
              rh_bose_x] THEN
  REWRITE_TAC[GSYM rh_bose_l] THEN
  MATCH_MP_TAC RH_MASK_TAP_SIG_IN THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_APPLIED_MASK = prove
 (`!(r:A ring) TT M z.
        rh_bose r TT /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_mask_applied r M (rh_bose_mask r TT M z) ixinr
              (rh_signal_rename r (rh_bose_l TT) ixinl z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_l (rh_bose_mask (r:A ring) TT M z) = rh_bose_l TT /\
    rh_bose_x (rh_bose_mask (r:A ring) TT M z) =
    ixsum (rh_bose_x TT) (rh_mask_y M) /\
    (!y. rh_bose_row (rh_bose_mask (r:A ring) TT M z) y =
         RESTRICTION (ixsum (rh_bose_x TT) (rh_mask_y M))
           (ixcase (rh_bose_row TT) (rh_mask_row M)) y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_mask; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
                rh_bose_label; rh_bose_x; rh_bose_row];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_mask_applied; TR_BASIC_IXINL_IN_IXSUM; RESTRICTION; TR_BASIC_IXCASE; rh_bose_mask;
    RH_BOSE_TAPS_ADD_TAPS]);;

let RH_BOSE_EMBEDS_MASKS = prove
 (`!(r:A ring) TT As M z.
        rh_bose r TT /\ FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose_embeds r TT (rh_bose_masks r TT As M z) ixinl`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1(ISPEC `ixinl` I_O_ID))] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_TRANS THEN
  EXISTS_TAC `rh_bose_add_rows (r:A ring) TT (ixsigma As (\i. rh_mask_y (M i)))
                (\y. rh_mask_row (M (ixfst y)) (ixsnd y))` THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; RH_BOSE_EMBEDS_ADD_ROWS; rh_bose_masks] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_ADD_TAPS THEN ASM_SIMP_TAC[RH_BOSE_ADD_ROWS] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSIGMA; rh_mask_valid; rh_mask_tap; TR_BASIC_FINITE_IXSUM];
    ALL_TAC] THEN
  REWRITE_TAC[RH_MASK_FORALL_IXSIGMA; TR_BASIC_IXPAIR] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_signals; rh_bose_add_rows; rh_bose_l; rh_bose_label;
              rh_bose_x] THEN
  REWRITE_TAC[GSYM rh_bose_l] THEN
  MATCH_MP_TAC RH_MASK_TAP_SIG_IN THEN
  ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_APPLIED_MASKS = prove
 (`!(r:A ring) TT As M z i.
        rh_bose r TT /\ FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        i IN As
        ==> rh_mask_applied r (M i) (rh_bose_masks r TT As M z)
              (\y. ixinr (ixpair i y))
              (rh_signal_rename r (rh_bose_l TT) ixinl (z i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_l (rh_bose_masks (r:A ring) TT As M z) = rh_bose_l TT /\
    rh_bose_x (rh_bose_masks (r:A ring) TT As M z) =
    ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i))) /\
    (!y. rh_bose_row (rh_bose_masks (r:A ring) TT As M z) y =
         RESTRICTION (ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i))))
           (ixcase (rh_bose_row TT) (\y. rh_mask_row (M (ixfst y)) (ixsnd y)))
           y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
                rh_bose_label; rh_bose_x; rh_bose_row];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_mask_applied] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; RESTRICTION; TR_BASIC_IXCASE; TR_BASIC_IXPAIR_IN_IXSIGMA;
     TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  X_GEN_TAC `t:idx` THEN DISCH_TAC THEN REWRITE_TAC[rh_bose_masks] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `rh_bose_add_rows (r:A ring) TT (ixsigma As (\i. rh_mask_y (M i)))
       (\y. rh_mask_row (M (ixfst y)) (ixsnd y))`;
    `ixsigma As (\i. rh_mask_tap ((M:idx->rh_mask) i))`;
    `\t. rh_mask_tap_loc ((M:idx->rh_mask) (ixfst t)) (ixsnd t)`;
    `\t. rh_mask_tap_sig (r:A ring) (rh_bose_l (TT:(A)rh_bose))
           (ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i))))
           (M (ixfst t)) (\y. ixinr (ixpair (ixfst t) y))
           (rh_signal_rename r (rh_bose_l TT) ixinl (z (ixfst t))) (ixsnd t)`;
    `ixpair i t`] RH_BOSE_TAPS_ADD_TAPS) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXSIGMA]);;
