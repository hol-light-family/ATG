(* ========================================================================= *)
(* Comparing arbitrary mask families: the proof of the envelope law. The     *)
(* reference system adds the minus masks and normalizes; simple masks        *)
(* eligible for lowering are requested (exactly covering the excess); after  *)
(* lowering they are free in that system, and before lowering they cover the *)
(* plus masks (tag pressure comparison and the envelope bounds).             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_law.ml, RH/rh_pressure_mask_law.ml,     *)
(* RH/rh_pressure_tag_law.ml, RH/rh_pressure_exchange_tag_pressure.ml,       *)
(* RH/rh_pressure_mask_envelope.ml).                                         *)
(*  - RH_LOCAL_DATA_ENVELOPE states the envelope law itself (no constant     *)
(*    names it) for the coefficient type A and the field type B.             *)
(*  - The internal theorems are RH_LOCAL_DATA_ENVELOPE_TAG_COVER_RENAME (tag *)
(*    covers along embeddings) and _RELATIVE (relative to the base system),  *)
(*    with the helpers _COVER_READ (the read of a finite supremum, split on  *)
(*    an empty family), _FORALL_IXSIGMA and _ONE. The                        *)
(*    requested simple masks are indexed by the set ixsigma As S of a        *)
(*    Skolem function S.                                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_law.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_tag_law.ml";;
needs "RH/rh_pressure_exchange_tag_pressure.ml";;
needs "RH/rh_pressure_mask_envelope.ml";;
needs "RH/rh_pressure_tag_basic.ml";;
needs "RH/rh_pressure_tag_good.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tag covers along embeddings.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_ENVELOPE_TAG_COVER_RENAME = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT UU e z f g.
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_embeds r TT UU e /\
        rh_local_data_tag_cover r p D TT z f g
        ==> rh_local_data_tag_cover r p D UU
              (rh_signal_rename r (rh_bose_l TT) e z) f g`,
  ASM_SMT_TAC[rh_local_data_tag_cover; RH_BOSE_EMBEDS_TAG]);;

(* ------------------------------------------------------------------------- *)
(* Relative to the base system.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_ENVELOPE_COVER_READ = prove
 (`!(r:A ring) UU x G (S:idx->bool) Fp f.
        rh_bose r UU /\ FINITE S /\ rh_bose_read r UU x G /\
        (!j. j IN S ==> rh_bose_read r UU x (Fp j)) /\
        rh_pl_fun f (vec 0) < rh_pl_fun G (vec 0) /\
        (!P. rh_pl_fun f P <= rh_pl_fun G P \/
             ?j. j IN S /\ rh_pl_fun f P <= rh_pl_fun (Fp j) P)
        ==> ?g. rh_bose_read r UU x g /\
                rh_pl_fun f (vec 0) < rh_pl_fun g (vec 0) /\ rh_pl_le f g`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `S:idx->bool = {}` THENL
   [ASM_SMT_TAC[rh_pl_le];
    ALL_TAC] THEN
  EXISTS_TAC `rh_pl_sup G (rh_pl_finset_sup (S:idx->bool) Fp)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_READ_RULES; RH_BOSE_READ_SUP_PRIME];
    REWRITE_TAC[RH_PL_SUP_APPLY] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[rh_pl_le; RH_PL_SUP_APPLY] THEN X_GEN_TAC `P:real^2` THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `P:real^2`) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(REAL_ARITH `!a b c d. a <= b /\ b <= c ==> a <= max d c`) THEN
    EXISTS_TAC `rh_pl_fun ((Fp:idx->pl) j) P` THEN ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY] THEN
    MP_TAC(ISPEC `IMAGE (\i:idx. rh_pl_fun ((Fp:idx->pl) i) (P:real^2)) S`
                 SUP_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]]);;

let RH_LOCAL_DATA_ENVELOPE_FORALL_IXSIGMA = prove
 (`!A (B:idx->idx->bool) P.
        (!j. j IN ixsigma A B ==> P j) <=>
        (!i. i IN A ==> !b. b IN B i ==> P (ixpair i b))`,
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN MESON_TAC[]);;

let RH_LOCAL_DATA_ENVELOPE_RELATIVE = prove
 (`!(r:A ring) (k:B ring) p D TT As plus z g.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (plus i)) /\
        (!i. i IN As ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN As ==> rh_bose_read r TT (z i) (rh_pl_sup rh_pl_zero (g i))) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (plus i)) (vec 0) < &0) /\
        (!i. i IN As
             ==> rh_local_data_tag_cover r p D TT (z i)
                   (rh_mask_profile (plus i)) (g i))
        ==> rh_local_data_rel r k p D
              (\P t. rh_bose_norm_press r k TT P t As plus z
                       (ring_1 (rh_bose_weights k TT)))
              (\H t. rh_bose_press k TT H t (ring_1 (rh_bose_weights k TT)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN As
        ==> ?(s:idx->bool) (sm:idx->rh_pressure_exchange_simple_mask) n.
              FINITE s /\
              (!j. j IN s ==> rh_pressure_exchange_simple_mask_valid (sm j)) /\
              (!j. j IN s ==> rh_bose_eligible r TT p ((z:idx->idx->(idx->num)->A) i)
                                (sm j) (n j)) /\
              (!j. j IN s
                   ==> rh_pl_le
                         (rh_mask_profile (rh_local_data_lower p (D:(A,B)rh_local_data) (sm j) (n j)))
                         (rh_pl_sup rh_pl_zero ((g:idx->pl) i))) /\
              (!P. max (&0) (rh_pl_fun (g i) P) <
                   rh_pl_fun (rh_mask_profile ((plus:idx->rh_mask) i)) P
                   ==> ?j. j IN s /\
                           rh_pl_fun (rh_mask_profile (plus i)) P <=
                           rh_pl_fun (rh_pressure_exchange_simple_mask_profile
                                        (sm j)) P)`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_TAG_COVER_EXISTS_ELIGIBLE; RH_BOSE_READ_RULES; rh_pl_le;
      RH_PL_SUP_APPLY];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`S:idx->idx->bool`;
                       `SM:idx->idx->rh_pressure_exchange_simple_mask`;
                       `NN:idx->idx->num`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (ixsigma As (S:idx->idx->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXSIGMA THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN ixsigma As (S:idx->idx->bool)
        ==> rh_mask_valid ((\j:idx. rh_pressure_exchange_simple_mask_mask ((SM:idx->idx->rh_pressure_exchange_simple_mask) (ixfst j) (ixsnd j))) j) /\ rh_mask_valid ((\j:idx. rh_local_data_lower p (D:(A,B)rh_local_data) ((SM:idx->idx->rh_pressure_exchange_simple_mask) (ixfst j) (ixsnd j)) ((NN:idx->idx->num) (ixfst j) (ixsnd j))) j) /\
            (\j:idx. (z:idx->idx->(idx->num)->A) (ixfst j)) j IN ring_carrier (rh_bose_signals (r:A ring) TT) /\
            rh_pressure_exchange_simple_mask_valid ((\j:idx. (SM:idx->idx->rh_pressure_exchange_simple_mask) (ixfst j) (ixsnd j)) j) /\
            rh_bose_eligible r TT p ((\j:idx. (z:idx->idx->(idx->num)->A) (ixfst j)) j) ((\j:idx. (SM:idx->idx->rh_pressure_exchange_simple_mask) (ixfst j) (ixsnd j)) j) ((\j:idx. (NN:idx->idx->num) (ixfst j) (ixsnd j)) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_ENVELOPE_FORALL_IXSIGMA; TR_BASIC_IXPAIR;
      RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID; rh_local_data_lower; RH_MASK_SHIFT_VALID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `TT:(A)rh_bose`; `ring_1 (rh_bose_weights (k:B ring) (TT:(A)rh_bose))`; `ixsigma As (S:idx->idx->bool)`; `\j:idx. (z:idx->idx->(idx->num)->A) (ixfst j)`; `\j:idx. (SM:idx->idx->rh_pressure_exchange_simple_mask) (ixfst j) (ixsnd j)`; `\j:idx. (NN:idx->idx->num) (ixfst j) (ixsnd j)`]
                RH_LOCAL_DATA_TAG_PRESSURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_GOOD_ONE; RING_1]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_REL_MONO)) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  BETA_TAC THENL
   [MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_OF_READ THEN
    ASM_SIMP_TAC[RING_1] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_LOCAL_DATA_ENVELOPE_COVER_READ THEN
    MAP_EVERY EXISTS_TAC
     [`rh_pl_sup rh_pl_zero ((g:idx->pl) i)`; `(S:idx->idx->bool) i`;
      `\j. rh_pressure_exchange_simple_mask_profile
             ((SM:idx->idx->rh_pressure_exchange_simple_mask) i j)`] THEN
    ASM_SIMP_TAC[RH_BOSE_MASKS] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_EMBEDS_READ; RH_BOSE_MASKS; RH_BOSE_EMBEDS_MASKS];
      X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `ixsigma As (S:idx->idx->bool)`; `\j:idx. rh_pressure_exchange_simple_mask_mask ((SM:idx->idx->rh_pressure_exchange_simple_mask) (ixfst j) (ixsnd j))`; `\j:idx. (z:idx->idx->(idx->num)->A) (ixfst j)`;
                     `ixpair i j`] RH_BOSE_READ_MASKS) THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR;
        rh_pressure_exchange_simple_mask_profile];
      ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY];
      ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY]];
    MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_BASE_OF_READ THEN
    ASM_SIMP_TAC[RING_1] THEN
    REWRITE_TAC[RH_LOCAL_DATA_ENVELOPE_FORALL_IXSIGMA; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY; RH_BOSE_ELIGIBLE_LOWER_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* Comparison of envelopes.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_ENVELOPE_ONE = prove
 (`!(k:B ring) (TT:(A)rh_bose) Ys.
        FINITE (rh_bose_x TT)
        ==> rh_bose_weight_rename k (rh_bose_l TT) ixinl
              (ring_1 (rh_bose_weights k TT)) =
            ring_1 (rh_bose_weight_ring k (rh_bose_l TT)
                      (ixsum (rh_bose_x TT) Ys))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_weights] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN MATCH_MP_TAC RH_BOSE_WEIGHT_RENAME THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM]);;

let RH_LOCAL_DATA_ENVELOPE = prove
 (`!(r:A ring) (k:B ring) p D TT As plus minus z.
        field k /\ ring_char k = 0 /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\ FINITE As /\
        prime p /\ rh_local_data_valid r k p D /\ rh_bose r TT /\
        (!i. i IN As ==> rh_mask_valid (plus i) /\ rh_mask_valid (minus i)) /\
        (!i. i IN As ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN As ==> rh_bose_taps r TT (z i) (vec 0)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (plus i)) (vec 0) < &0) /\
        (!i. i IN As
             ==> rh_local_data_tag_cover r p D TT (z i)
                   (rh_mask_profile (plus i)) (rh_mask_profile (minus i)))
        ==> rh_local_data_rel r k p D
              (\P t. rh_bose_norm_press r k TT P t As plus z
                       (ring_1 (rh_bose_weights k TT)))
              (\H t. rh_bose_norm_press r k TT H t As minus z
                       (ring_1 (rh_bose_weights k TT)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
      (ring_1 (rh_bose_weights k TT)) = ring_1 (rh_bose_weights (k:B ring) (rh_bose_masks (r:A ring) (TT:(A)rh_bose) As (minus:idx->rh_mask) (z:idx->idx->(idx->num)->A)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_REINDEX_MASKS_PROJ; rh_bose_weights; RH_LOCAL_DATA_ENVELOPE_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `rh_bose_masks (r:A ring) (TT:(A)rh_bose) As (minus:idx->rh_mask) (z:idx->idx->(idx->num)->A)`; `As:idx->bool`; `plus:idx->rh_mask`; `\i:idx. rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl ((z:idx->idx->(idx->num)->A) i)`;
                 `\i:idx. rh_mask_profile ((minus:idx->rh_mask) i)`]
                RH_LOCAL_DATA_ENVELOPE_RELATIVE) THEN
  REWRITE_TAC[RH_BOSE_REINDEX_MASKS_PROJ] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; rh_bose_signals; RH_BOSE_REINDEX_MASKS_PROJ;
     RH_BOSE_REINDEX_SIGNAL_INL; RH_BOSE_READ_RULES; RH_BOSE_EMBEDS_READ; RH_PAIR_PL_ZERO;
     RH_BOSE_READ_MASKS; RH_LOCAL_DATA_ENVELOPE_TAG_COVER_RENAME; RH_BOSE_MASKS;
       RH_BOSE_EMBEDS_MASKS; TR_BASIC_FINITE_IXSIGMA; rh_mask_valid];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\t. sum As (\i. rh_mask_dummy ((minus:idx->rh_mask) i) t)` o
   MATCH_MP RH_LOCAL_DATA_REL_SUB) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_REL_MONO)) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  BETA_TAC THENL
   [MATCH_MP_TAC RH_BOSE_COMPARE_LE_SUB THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `P:pricing`;
                   `t:real`; `TT:(A)rh_bose`; `ring_1 (rh_bose_weights (k:B ring) (TT:(A)rh_bose))`;
                   `As:idx->bool`; `plus:idx->rh_mask`; `z:idx->idx->(idx->num)->A`;
                   `As:idx->bool`; `minus:idx->rh_mask`; `z:idx->idx->(idx->num)->A`]
                  RH_BOSE_NORM_PRESS_ADD_LE) THEN
    ASM_SIMP_TAC[RING_1];
    ASM_SIMP_TAC[rh_bose_norm_press; LIB_EREAL_LE_REFL]]);;
