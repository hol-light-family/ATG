(* ========================================================================= *)
(* Proof of the phase law RH_LOCAL_DATA_PHASE_LAW (phase reduction along     *)
(* certificates) from the paired-row cancellation law: the two-sided         *)
(* product case (paired rows, then separated weights), then induction on     *)
(* certificates.                                                             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_law.ml, RH/rh_pressure_mask_law.ml,          *)
(* RH/rh_pressure_tag_separate.ml, RH/rh_pressure_tag_maximum.ml,            *)
(* RH/rh_pressure_tag_tap.ml, RH/rh_pressure_tag_phase_integral.ml).         *)
(*  - RH_LOCAL_DATA_PHASE_LAW states the phase law itself (no constant       *)
(*    names it) for the coefficient type A and the field type B. The         *)
(*    paired-row cancellation law is not a hypothesis: the theorem           *)
(*    RH_LOCAL_DATA_PAIRED_LAW of RH/rh_pressure_exchange_paired.ml is       *)
(*    cited.                                                                 *)
(*  - Internal theorems: RH_TAG_PROOF_PAIRED, _MUL_ADD, _READ and _OF_TAG    *)
(*    (the last two by rule induction, RH_BOSE_READ_INDUCT and               *)
(*    RH_BOSE_TAG_INDUCT, carrying the typing of the signal along), with     *)
(*    the helpers _WEIGHT_INL, _IN_IXNUMS2, _PAIRED_WEIGHT_IN, _SIGNAL_INL,  *)
(*    _RENAME_MUL and _PAIR_ZERO. The variables of the two paired rows are   *)
(*    rh_signal_var of ixinr (Ixn 0) and of ixinr (Ixn 1); the signals of    *)
(*    the system are carried over by rh_signal_rename ixinl.                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_law.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_tag_separate.ml";;
needs "RH/rh_pressure_tag_maximum.ml";;
needs "RH/rh_pressure_tag_tap.ml";;
needs "RH/rh_pressure_tag_phase_integral.ml";;
needs "RH/rh_pressure_exchange_paired.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Helpers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_TAG_PROOF_WEIGHT_INL = prove
 (`!(k:B ring) (Ls:idx->bool) Xs Ys w.
        FINITE Xs /\ w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_rename k Ls ixinl w IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))`,
  MATCH_ACCEPT_TAC RH_BOSE_REINDEX_WEIGHT_INL);;

let RH_TAG_PROOF_IN_IXNUMS2 = prove
 (`Ixn 0 IN ixnums 2 /\ Ixn 1 IN ixnums 2`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN
  MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`]);;

let RH_TAG_PROOF_SIGNAL_INL = prove
 (`!(r:A ring) (Ls:idx->bool) Xs Ys z.
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_rename r Ls ixinl z IN
            ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))`,
  MATCH_ACCEPT_TAC RH_BOSE_REINDEX_SIGNAL_INL);;

let RH_TAG_PROOF_RENAME_MUL = prove
 (`!(r:A ring) TT Ys x y.
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT)
        ==> rh_signal_rename r (rh_bose_l TT) ixinl
              (ring_mul (rh_bose_signals r TT) x y) =
            ring_mul (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
              (rh_signal_rename r (rh_bose_l TT) ixinl x)
              (rh_signal_rename r (rh_bose_l TT) ixinl y)`,
  REWRITE_TAC[rh_bose_signals] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `ixsum (rh_bose_x (TT:(A)rh_bose)) Ys`; `ixinl`] RH_SIGNAL_RENAME) THEN
  ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; RING_HOMOMORPHISM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The two-sided product case (paired rows, then separated weights).         *)
(* ------------------------------------------------------------------------- *)

let RH_TAG_PROOF_PAIRED = prove
 (`!(r:A ring) (k:B ring) p D TT a b c C x y z w.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_tag_valid r k p D TT a x (rh_pl_const c) /\
        rh_local_data_tag_valid r k p D TT b y (rh_pl_const c) /\
        rh_bose_taps r TT x (vec 0) /\ rh_bose_taps r TT y (vec 0) /\
        &0 < c /\ rh_signal_vanishes r (rh_bose_l TT) x /\
        rh_bose_taps r TT x C /\ c <= rh_pair_b C /\
        rh_local_data_test r p D TT (a + b) (rh_pl_const c) z /\
        rh_local_data_good r k p D TT w
        ==> rh_local_data_balanced r k p D TT
              (ring_mul (rh_bose_weights k TT) w
                 (rh_local_data_phase k (rh_bose_l TT) D (a + b)
                    (ring_mul (rh_bose_signals r TT) x
                       (ring_mul (rh_bose_signals r TT) y z))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    MATCH_MP RH_LOCAL_DATA_TEST_OF_CONST) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_local_data_test]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB]) THEN
  MATCH_MP_TAC RH_LOCAL_DATA_PAIRED_LAW THEN
  MAP_EVERY EXISTS_TAC [`rh_pair_mk (rh_pair_site (C:real^(2,1)finite_sum)) (rh_pair_b C - &a * rh_local_data_beta p (D:(A,B)rh_local_data))`; `rh_pair_mk (vec 0) (&0 - &a * rh_local_data_beta p (D:(A,B)rh_local_data))`; `rh_pair_mk (vec 0) (d - &b * rh_local_data_beta p (D:(A,B)rh_local_data))`] THEN
  ASM_REWRITE_TAC[RH_PAIR_MK_PROJ] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_weights; RING_MUL; RH_LOCAL_DATA_PHASE_IN; rh_bose_signals];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_BALANCED_OF_SEPARATED THEN
  ASM_REWRITE_TAC[RH_PAIR_MK_PROJ; REAL_SUB_ADD; RH_BOSE_PAIR_MK_ZERO] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_VANISHES_MUL_LEFT];
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_ADD_LID] THEN
    MATCH_MP_TAC RH_BOSE_TAPS_MUL_RULE THEN
    ASM_REWRITE_TAC[RH_BOSE_PAIR_MK_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `rh_pair_mk (rh_pair_site (C:real^(2,1)finite_sum)) (rh_pair_b C - &a * rh_local_data_beta p (D:(A,B)rh_local_data))`; `rh_pair_mk (vec 0) (&0 - &a * rh_local_data_beta p (D:(A,B)rh_local_data))`; `rh_pair_mk (vec 0) (d - &b * rh_local_data_beta p (D:(A,B)rh_local_data))`]
                RH_TAG_PAIRED_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_signals r (rh_bose_paired (r:A ring) (TT:(A)rh_bose) (rh_pair_mk (rh_pair_site (C:real^(2,1)finite_sum)) (rh_pair_b C - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (&0 - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (d - &b * rh_local_data_beta p (D:(A,B)rh_local_data)))) = rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2)) /\ rh_bose_weights k (rh_bose_paired (r:A ring) (TT:(A)rh_bose) (rh_pair_mk (rh_pair_site (C:real^(2,1)finite_sum)) (rh_pair_b C - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (&0 - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (d - &b * rh_local_data_beta p (D:(A,B)rh_local_data)))) = rh_bose_weight_ring (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_signals; rh_bose_weights]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (x:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) /\ rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (y:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) /\
    rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (z:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) /\ rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 0)) IN ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) /\
    rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 1)) IN ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TAG_PROOF_SIGNAL_INL; rh_bose_signals; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM;
     RH_TAG_PROOF_IN_IXNUMS2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_local_data_separated; ISPECL [`r:A ring`; `TT:(A)rh_bose`;
    `ixnums 2`] RH_TAG_PROOF_RENAME_MUL] THEN
  SUBGOAL_THEN
   `ring_mul (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) (ring_mul (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) (rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (y:idx->(idx->num)->A)) (rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (z:idx->(idx->num)->A))) (rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 0))) =
    ring_mul (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) (rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (y:idx->(idx->num)->A)) (ring_mul (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) (rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (z:idx->(idx->num)->A)) (rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 0))))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_ASSOC]; ALL_TAC] THEN
  UNDISCH_TAC
   `rh_local_data_tag_valid (r:A ring) (k:B ring) p D TT b y (rh_pl_const c)` THEN
  REWRITE_TAC[rh_local_data_tag_valid] THEN
  DISCH_THEN(MP_TAC o SPECL [`rh_bose_paired (r:A ring) (TT:(A)rh_bose) (rh_pair_mk (rh_pair_site (C:real^(2,1)finite_sum)) (rh_pair_b C - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (&0 - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (d - &b * rh_local_data_beta p (D:(A,B)rh_local_data)))`; `ixinl`]) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXNUMS] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mul (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) (rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (z:idx->(idx->num)->A)) (rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 0)))`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC RH_LOCAL_DATA_TEST_MK_CONST THEN
    EXISTS_TAC `d + (&0 - &a * rh_local_data_beta p (D:(A,B)rh_local_data))` THEN
    ASM_SMT_TAC[RH_SIGNAL_VANISHES_MUL_LEFT; RH_SIGNAL_VANISHES_VAR; RH_BOSE_EMBEDS_TAPS;
      RH_BOSE_TAPS_RULES; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mul (rh_bose_weight_ring (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) (rh_local_data_paired_weight (r:A ring) (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT) (D:(A,B)rh_local_data) (w:idx->(idx->num)->B)) (rh_local_data_phase (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (D:(A,B)rh_local_data) a (ring_mul (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixsum (rh_bose_x TT) (ixnums 2))) (rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (x:idx->(idx->num)->A)) (rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 1)))))`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RH_TAG_SEPARATE_PAIRED_WEIGHT_IN; rh_bose_weights;
        RH_LOCAL_DATA_PHASE_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                   `rh_bose_paired (r:A ring) (TT:(A)rh_bose) (rh_pair_mk (rh_pair_site (C:real^(2,1)finite_sum)) (rh_pair_b C - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (&0 - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (d - &b * rh_local_data_beta p (D:(A,B)rh_local_data)))`; `a:num`; `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (x:idx->(idx->num)->A)`; `rh_pl_const c`; `rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 1))`; `rh_local_data_paired_weight (r:A ring) (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT) (D:(A,B)rh_local_data) (w:idx->(idx->num)->B)`]
                  RH_LOCAL_DATA_TAG_VALID_GOOD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXNUMS] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_TAG_SEPARATE_PAIRED_WEIGHT_IN; GSYM rh_bose_weights];
      ASM_SIMP_TAC[RH_LOCAL_DATA_TAG_VALID_RENAME; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXNUMS];
      MATCH_MP_TAC RH_LOCAL_DATA_TEST_MK_CONST THEN
      EXISTS_TAC `d - &b * rh_local_data_beta p (D:(A,B)rh_local_data)` THEN
      ASM_REWRITE_TAC[RH_SIGNAL_VANISHES_VAR] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `rh_bose_paired (r:A ring) (TT:(A)rh_bose) (rh_pair_mk (rh_pair_site (C:real^(2,1)finite_sum)) (rh_pair_b C - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (&0 - &a * rh_local_data_beta p (D:(A,B)rh_local_data))) (rh_pair_mk (vec 0) (d - &b * rh_local_data_beta p (D:(A,B)rh_local_data)))`; `ixinr (Ixn 1)`] RH_BOSE_TAPS_ROW_RULE) THEN
        ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_TAG_PROOF_IN_IXNUMS2];
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[rh_local_data_paired_weight] THEN
      ASM_SMT_TAC[RH_LOCAL_DATA_GOOD_MUL; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXNUMS;
        RH_TAG_PROOF_WEIGHT_INL; rh_bose_weights; RH_LOCAL_DATA_PHASE_IN; RING_MUL; RING_NEG;
        RH_LOCAL_DATA_GOOD_RENAME; RH_LOCAL_DATA_INTEGRAL_PHASE_UNSCALED;
        RH_SIGNAL_VANISHES_MUL_LEFT; RH_SIGNAL_VANISHES_VAR]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let RH_TAG_PROOF_MUL_ADD = prove
 (`!(r:A ring) (k:B ring) p D TT a b c C x y.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_tag_valid r k p D TT a x (rh_pl_const c) /\
        rh_local_data_tag_valid r k p D TT b y (rh_pl_const c) /\
        rh_bose_taps r TT x (vec 0) /\ rh_bose_taps r TT y (vec 0) /\
        &0 < c /\ rh_signal_vanishes r (rh_bose_l TT) x /\
        rh_bose_taps r TT x C /\ c <= rh_pair_b C
        ==> rh_local_data_tag_valid r k p D TT (a + b)
              (ring_mul (rh_bose_signals r TT) x y) (rh_pl_const c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_tag_valid] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `z:idx->(idx->num)->A` THEN STRIP_TAC THEN
  X_GEN_TAC `w:idx->(idx->num)->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `rh_bose_x (UU:(A)rh_bose)`; `e:idx->idx`] RH_SIGNAL_RENAME) THEN
  ASM_SMT_TAC[rh_bose_signals; RING_HOMOMORPHISM_MUL; RING_MUL_ASSOC; RH_TAG_PROOF_PAIRED;
    RH_LOCAL_DATA_TAG_VALID_RENAME; RH_BOSE_EMBEDS_TAPS; RH_SIGNAL_VANISHES_RENAME;
    RING_HOMOMORPHISM_IN_CARRIER; rh_bose_embeds]);;

(* ------------------------------------------------------------------------- *)
(* Validity of reads and of certificates.                                    *)
(* ------------------------------------------------------------------------- *)

let RH_TAG_PROOF_READ = prove
 (`!(r:A ring) (k:B ring) p D TT.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\ rh_bose r TT /\ FINITE (rh_bose_l TT)
        ==> !x f. rh_bose_read r TT x f
                  ==> x IN ring_carrier (rh_bose_signals r TT) /\
                      !n. rh_local_data_tag_valid r k p D TT n x f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_READ_INDUCT THEN ASM_SMT_TAC[RH_BOSE_TAPS_SIGNAL;
    RH_LOCAL_DATA_TAG_VALID_TAP; RING_ADD; RH_LOCAL_DATA_TAG_VALID_ADD; RH_LOCAL_DATA_TAG_VALID_SUP;
    RH_LOCAL_DATA_TAG_VALID_MONO]);;

let RH_TAG_PROOF_OF_TAG = prove
 (`!(r:A ring) (k:B ring) p D TT.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT)
        ==> !n x f. rh_bose_tag r TT p n x f
                    ==> x IN ring_carrier (rh_bose_signals r TT) /\
                        (n <= p ==> rh_local_data_tag_valid r k p D TT n x f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TAG_PROOF_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_BOSE_TAG_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_TAG_VALID_BOTTOM];
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[RING_DIVIDES_IN_CARRIER; RH_LOCAL_DATA_TAG_VALID_DVD];
    ASM_SMT_TAC[RH_LOCAL_DATA_TAG_VALID_FROB];
    ASM_SIMP_TAC[RING_ADD; RH_LOCAL_DATA_TAG_VALID_ADD];
    ASM_SIMP_TAC[RH_LOCAL_DATA_TAG_VALID_SUP];
    ASM_SMT_TAC[RH_LOCAL_DATA_TAG_VALID_MONO];
    ASM_SMT_TAC[rh_bose_signals; RH_BOSE_SIGNAL_C_IN; RING_MUL; RH_LOCAL_DATA_TAG_VALID_SMUL];
    ASM_SMT_TAC[RH_BOSE_TAPS_SIGNAL; RING_MUL; RH_LOCAL_DATA_TAG_VALID_MUL];
    ASM_SMT_TAC[RING_MUL; RH_TAG_PROOF_MUL_ADD; rh_signal_vanishes]]);;

(* ------------------------------------------------------------------------- *)
(* Phase reduction along certificates.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_PHASE_LAW = prove
 (`!(r:A ring) (k:B ring) p D TT w n x y f g.
        field k /\ ring_char k = 0 /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        prime p /\ rh_local_data_valid r k p D /\ rh_bose r TT /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_good r k p D TT w /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_bose_tag r TT p n x f /\ n <= p /\
        rh_bose_tapped r TT y g /\
        (!l. l IN rh_bose_l TT ==> y l monomial_1 = ring_0 r) /\
        (?delta. &0 < delta /\
                 !P. &n * rh_local_data_beta p D + delta <=
                     rh_pl_fun f P + rh_pl_fun g (--P))
        ==> rh_local_data_good r k p D TT
              (ring_mul (rh_bose_weights k TT) w
                 (rh_local_data_phase k (rh_bose_l TT) D n
                    (ring_mul (rh_bose_signals r TT) x y)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_LOCAL_DATA_TAG_VALID_GOOD THEN EXISTS_TAC `f:pl` THEN
  ASM_SMT_TAC[rh_local_data_test; rh_signal_vanishes; RH_TAG_PROOF_OF_TAG]);;
