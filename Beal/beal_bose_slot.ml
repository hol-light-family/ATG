(* ========================================================================= *)
(* The test price of the Teichmuller letter and of the slot letter (the      *)
(* letter of the q - 1 roots of unity with one duplicate) of a local model:  *)
(* the gap to the potential is at most the Bose cost at the score q s, plus, *)
(* for the slot, the entropy fee of the bit that reveals the duplicate; so   *)
(* the test price of the slot letters tends to the potential.                *)
(*                                                                           *)
(*   beal_lm_bose_impl_teich_label p Lm k emb n                              *)
(*                                  the residues of the Teichmuller list     *)
(*   beal_lm_bose_impl_slot_label p Lm k emb n                               *)
(*                                  the residues of the slot values          *)
(*   beal_lm_bose_impl_slot_bit z   the bit that reveals the duplicate label *)
(*   beal_lm_bose_impl_slot_fee m b                                          *)
(*                                  its entropy fee (beal_lm_bose_impl_fee   *)
(*                                  is the fee of Beal/beal_bose_shears.ml)  *)
(*   BEAL_LM_BOSE_IMPL_TEICH_LABEL, _SLOT_LABEL                              *)
(*                                  typing of the labels                     *)
(*   BEAL_LM_BOSE_IMPL_TEICH_AUX, _TEICH_BOUND                               *)
(*                                  the gap bound for the Teichmuller letter *)
(*   BEAL_LM_BOSE_IMPL_SLOT_FEE_BUDGET, _SLOT_FEE_SUM, _SLOT_FEE_BOUND,      *)
(*   _BIT_FEE_NONNEG                the fee                                  *)
(*   BEAL_LM_BOSE_IMPL_RECOVERS_TEICH, _SLOT_BOUND                           *)
(*                                  the gap bound for the slot letter        *)
(*   BEAL_LM_BOSE_IMPL_TENDS_BIT_FEE, _TENDS_SLOT                            *)
(*                                  the test price of the slot letters tends *)
(*                                  to the potential                         *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose_radial_bounds.ml (requests and test prices    *)
(* Lm si X f h s) and Beal/beal_bose_seed_basic.ml (the seed vocabulary).    *)
(* - The algebraically closed field of the seed vocabulary is k:A ring with  *)
(*   algebraically_closed_field k /\ ring_char k = 0; it is mapped to the    *)
(*   field of the model by emb with                                          *)
(*   ring_homomorphism (k,the field of the model) emb, as in the law         *)
(*   beal_lm_bose_laws_ask_seed of Beal/beal_bose.ml.                        *)
(* - The labels. The letter of the requests is the constant family           *)
(*   \i. ixnums (beal_bose_seed_q p n). beal_lm_bose_impl_teich_label and    *)
(*   beal_lm_bose_impl_slot_label are families of labels: functions          *)
(*   (B)beal_lm_iota->idx->idx, defined with the abstraction on the right so *)
(*   that REWRITE_TAC unfolds them where they stand as the argument f of a   *)
(*   request. The prime p of the local model is an argument (as in           *)
(*   beal_lm_threshold p Lm), and so is the field k. The labels have values  *)
(*   in ring_carrier (beal_lm_r Lm i) for EVERY argument (BEAL_LM_RED): no   *)
(*   typing hypothesis is needed.                                            *)
(* - The bit beal_lm_bose_impl_slot_bit z is z = Ixn 0 (the code of the      *)
(*   label 0), of type bool; in BEAL_LM_BOSE_IMPL_SLOT_FEE_BUDGET a is any   *)
(*   set of booleans a:bool->bool. The tapped function of beal_pc_read_tap   *)
(*   is \i. beal_lm_bose_impl_slot_bit (a tap takes values in any type).     *)
(* - The logarithm is lib_rlog: in beal_lm_bose_impl_slot_fee (of m), and    *)
(*   in BEAL_LM_BOSE_IMPL_TEICH_AUX for minus the logarithm of the absolute  *)
(*   value of p, which is positive (BEAL_LM_AV_P_POS); p enters the field by *)
(*   ring_of_num. The bit fee is beal_bose_seed_bit_fee of                   *)
(*   Beal/beal_bose.ml. The sum over the labels is sum (ixnums m). The       *)
(*   limits in n are along sequentially.                                     *)
(* Inputs: Beal/beal_bose_conservation.ml, Beal/beal_bose_recovery.ml        *)
(* (through them the residue labels of Beal/beal_bose_residue_labels.ml:     *)
(* BEAL_LM_TEICH_EXTN, BEAL_LM_TEICH_MEM, BEAL_LM_TEICH_SEP),                *)
(* Beal/beal_cone.ml (the cost laws BEAL_CONE_COSTS_...).                    *)
(* Proofs: BEAL_LM_BOSE_IMPL_TEICH_AUX from BEAL_LM_TEICH_EXTN,              *)
(* BEAL_LM_BOSE_IMPL_TEST_PRICE_GAP, _EVENTUALLY_SEP, _TEST_PRICE_EQUIV and  *)
(* _TEST_PRICE_NOISE at the lab scalar p; BEAL_LM_BOSE_IMPL_TEICH_BOUND by   *)
(* the limit of the Bose cost at infinity along the ray; the fee statements  *)
(* by elementary real analysis and BEAL_PC_READ_TAP_BOUND;                   *)
(* BEAL_LM_BOSE_IMPL_SLOT_BOUND from _TEICH_BOUND, _RECOVERS_TEICH and       *)
(* _SLOT_FEE_BOUND by BEAL_BOSE_RECOVERY_TEST_PRICE_SUP_BOUND.               *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_conservation.ml";;
needs "Beal/beal_bose_recovery.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The labels.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The residues of the Teichmuller list *)
let beal_lm_bose_impl_teich_label = new_definition
 `beal_lm_bose_impl_teich_label (p:num) (Lm:beal_lm) (k:A ring) (emb:A->B)
                                (n:num) =
    \(i:(B)beal_lm_iota) (z:idx).
        beal_lm_red Lm i (emb (beal_bose_seed_teich k p n z))`;;

(* The residues of the slot values *)
let beal_lm_bose_impl_slot_label = new_definition
 `beal_lm_bose_impl_slot_label (p:num) (Lm:beal_lm) (k:A ring) (emb:A->B)
                               (n:num) =
    \(i:(B)beal_lm_iota) (z:idx).
        beal_lm_red Lm i (emb (beal_bose_seed_slot k p n z))`;;

(* typing of the labels (for every z) *)
let BEAL_LM_BOSE_IMPL_TEICH_LABEL = prove
 (`!p (Lm:beal_lm) (k:A ring) emb (n:num) i z.
        beal_lm_local_model p Lm
        ==> beal_lm_bose_impl_teich_label p Lm k emb n i z IN
            ring_carrier (beal_lm_r Lm i)`,
  REWRITE_TAC[beal_lm_bose_impl_teich_label; BEAL_LM_RED]);;

let BEAL_LM_BOSE_IMPL_SLOT_LABEL = prove
 (`!p (Lm:beal_lm) (k:A ring) emb (n:num) i z.
        beal_lm_local_model p Lm
        ==> beal_lm_bose_impl_slot_label p Lm k emb n i z IN
            ring_carrier (beal_lm_r Lm i)`,
  REWRITE_TAC[beal_lm_bose_impl_slot_label; BEAL_LM_RED]);;

(* ------------------------------------------------------------------------- *)
(* The gap bound for the Teichmuller letter.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_TEICH_AUX = prove
 (`!p (Lm:beal_lm) si (k:A ring) emb (n:num) h s.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 < h /\ &0 < s
        ==> beal_lm_pot Lm si h s -
            beal_bose_cost h (&(beal_bose_seed_q p n) * s) <=
            beal_lm_bose_impl_test_price Lm si
              (\i. ixnums (beal_bose_seed_q p n))
              (beal_lm_bose_impl_teich_label p Lm k emb n) h s +
            beal_bose_cost h
              (--(lib_rlog (beal_cone_pm_av (beal_lm_pm Lm)
                              (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_AV_SETTING) THEN
  SUBGOAL_THEN
   `FINITE (ixnums (beal_bose_seed_q p n)) /\
    ~(ixnums (beal_bose_seed_q p n) = {}) /\ 0 < beal_bose_seed_q p n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; BEAL_BOSE_SEED_Q_NE_ZERO; TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k:A ring`; `emb:A->B`; `n:num`]
    BEAL_LM_TEICH_EXTN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B)beal_lm_iota->beal_extn`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "ev"))) THEN
  REWRITE_TAC[beal_lm_extn; RING_ADDITIVE_GROUP; FORALL_AND_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i z. z IN group_carrier (beal_lm_extn_x ((e:(B)beal_lm_iota->beal_extn) i))
           ==> beal_lm_extn_f (e i) z IN ring_carrier (beal_lm_r (Lm:beal_lm) i)) /\
    (!i z. z IN ixprod (ixnums (beal_bose_seed_q p n))
                       (beal_lm_extn_y ((e:(B)beal_lm_iota->beal_extn) i))
           ==> beal_lm_extn_equiv (e i) z IN
               group_carrier (beal_lm_extn_x (e i))) /\
    (!i z. beal_lm_bose_impl_teich_label p (Lm:beal_lm) (k:A ring) emb n i z IN
           ring_carrier (beal_lm_r Lm i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER; RING_ADDITIVE_GROUP; BIJ; INJ;
     BEAL_LM_BOSE_IMPL_TEICH_LABEL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_lm_extn_x ((e:(B)beal_lm_iota->beal_extn) i)`;
    `\i:(B)beal_lm_iota. beal_lm_extn_f ((e:(B)beal_lm_iota->beal_extn) i)`;
    `beal_bose_seed_q p n`;
    `beal_lm_bose_impl_teich_label p (Lm:beal_lm) (k:A ring) emb n`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_GAP) THEN
  ASM_REWRITE_TAC[beal_pc_groups] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "ev" (MATCH_MP_TAC o
        MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO)) THEN
      SIMP_TAC[beal_lm_bose_impl_teich_label];
      ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_EVENTUALLY_SEP; beal_lm_bose_impl_teich_label;
        BEAL_LM_TEICH_MEM; BEAL_LM_TEICH_SEP]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota.
        group_carrier (beal_lm_extn_x ((e:(B)beal_lm_iota->beal_extn) i))`;
    `\i:(B)beal_lm_iota.
        ixprod (ixnums (beal_bose_seed_q p n))
               (beal_lm_extn_y ((e:(B)beal_lm_iota->beal_extn) i))`;
    `\i:(B)beal_lm_iota. beal_lm_extn_f ((e:(B)beal_lm_iota->beal_extn) i)`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_lm_extn_f ((e:(B)beal_lm_iota->beal_extn) i)
          (beal_lm_extn_equiv (e i) z)`;
    `\i:(B)beal_lm_iota.
        beal_lm_extn_equiv ((e:(B)beal_lm_iota->beal_extn) i)`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_EQUIV) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
    GROUP_CARRIER_NONEMPTY] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ixnums (beal_bose_seed_q p n)`;
    `\i:(B)beal_lm_iota. beal_lm_extn_y ((e:(B)beal_lm_iota->beal_extn) i)`;
    `beal_lm_bose_impl_teich_label p (Lm:beal_lm) (k:A ring) emb n`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_lm_extn_f ((e:(B)beal_lm_iota->beal_extn) i)
          (beal_lm_extn_equiv (e i) z)`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_lm_extn_noise ((e:(B)beal_lm_iota->beal_extn) i) (ixsnd z)`;
    `ring_of_num (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) p`;
    `h:real`; `s:real`;
    `--(lib_rlog (beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
                   (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)))`]
   BEAL_LM_BOSE_IMPL_TEST_PRICE_NOISE) THEN
  ASM_SIMP_TAC[REAL_NEG_NEG; LIB_RLOG_POS; EXP_LOG] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[LOG_1; LOG_MONO_LT_IMP];
    ASM_SIMP_TAC[IN_SUBRING_NUM];
    USE_THEN "ev" (MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO)) THEN
    ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      beal_lm_bose_impl_teich_label; BEAL_LM_RED_NAT_CAST]]);;

(* Sharp gap bound for the Teichmuller letter *)
let BEAL_LM_BOSE_IMPL_TEICH_BOUND = prove
 (`!p (Lm:beal_lm) si (k:A ring) emb (n:num) h s.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 < h /\ &0 < s
        ==> beal_lm_pot Lm si h s -
            beal_bose_cost h (&(beal_bose_seed_q p n) * s) <=
            beal_lm_bose_impl_test_price Lm si
              (\i. ixnums (beal_bose_seed_q p n))
              (beal_lm_bose_impl_teich_label p Lm k emb n) h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_AV_SETTING) THEN
  SUBGOAL_THEN
   `&0 < --(lib_rlog (beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
                   (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LIB_RLOG_POS; LOG_1; LOG_MONO_LT_IMP];
    ALL_TAC] THEN
  MP_TAC(GEN `h:real` (ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `k:A ring`; `emb:A->B`;
    `n:num`; `h:real`] BEAL_LM_BOSE_IMPL_TEICH_AUX)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `kk = --(lib_rlog (beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
                   (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)))` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_LBOUND) THEN
  EXISTS_TAC
   `\r:real. beal_lm_bose_impl_test_price (Lm:beal_lm) si
               (\i. ixnums (beal_bose_seed_q p n))
               (beal_lm_bose_impl_teich_label p Lm (k:A ring) emb n) h s +
             beal_bose_cost h r` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
     [GSYM REAL_ADD_RID] THEN
    ASM_SIMP_TAC[REALLIM_ADD; REALLIM_CONST; ETA_AX; BEAL_BOSE_COST_TENDSTO_AT_TOP];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `kk:real` THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  ABBREV_TAC `t = kk / r` THEN
  SUBGOAL_THEN `&0 < t /\ t <= &1 /\ t * r = kk` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_DIV_RMUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t * h:real`; `t * s:real`]) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; BEAL_LM_BOSE_IMPL_POT_SCALE;
    REAL_ARITH `&(beal_bose_seed_q p n) * t * s = t * &(beal_bose_seed_q p n) * s`]
    THEN
  UNDISCH_THEN `t * r = kk` (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_SCALE; REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. ixnums (beal_bose_seed_q p n)):(B)beal_lm_iota->idx->bool`;
    `beal_lm_bose_impl_teich_label p (Lm:beal_lm) (k:A ring) emb n`;
    `h:real`; `s:real`; `t:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_SCALE_LE) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ;
     BEAL_BOSE_SEED_Q_NE_ZERO; BEAL_LM_BOSE_IMPL_TEICH_LABEL];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  GEN_REWRITE_TAC I
   [GSYM(MATCH_MP REAL_LE_LMUL_EQ (ASSUME `&0 < t`))] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bit that reveals the duplicate label, and its entropy fee.            *)
(* ------------------------------------------------------------------------- *)

(* The bit: z is the label 0 *)
let beal_lm_bose_impl_slot_bit = new_definition
 `beal_lm_bose_impl_slot_bit (z:idx) <=> z = Ixn 0`;;

let beal_lm_bose_impl_slot_fee = new_definition
 `beal_lm_bose_impl_slot_fee (m:num) (b:bool) =
    if b then lib_rlog (&m) else &1 / (&m - &1)`;;

(* a is any set of booleans *)
let BEAL_LM_BOSE_IMPL_SLOT_FEE_BUDGET = prove
 (`!(m:num) (a:bool->bool).
        1 < m
        ==> sum a (\b. exp(--(beal_lm_bose_impl_slot_fee m b))) <= &1`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum {T,F} (\b. exp(--(beal_lm_bose_impl_slot_fee m b)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUBSET_SIMPLE; FINITE_INSERT; FINITE_EMPTY; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING; NOT_IN_EMPTY;
    REAL_ADD_RID; beal_lm_bose_impl_slot_fee] THEN
  SUBGOAL_THEN `&1 < &m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; REAL_EXP_NEG; EXP_LOG] THEN
  TRANS_TAC REAL_LE_TRANS `inv(&m) + inv(&1 + &1 / (&m - &1))` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LADD; REAL_LE_INV2; REAL_EXP_LE_X; REAL_LT_DIV];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&1 < &m` THEN CONV_TAC REAL_FIELD]);;

(* The sum of the fees over the labels *)
let BEAL_LM_BOSE_IMPL_SLOT_FEE_SUM = prove
 (`!(m:num).
        1 < m
        ==> sum (ixnums m)
                (\z. beal_lm_bose_impl_slot_fee m
                       (beal_lm_bose_impl_slot_bit z)) =
            lib_rlog (&m) + &1`,
  REPEAT STRIP_TAC THEN SIMP_TAC[ixnums; SUM_IMAGE; TR_BASIC_IDX_INJ; o_DEF;
    beal_lm_bose_impl_slot_bit; beal_lm_bose_impl_slot_fee] THEN
  SUBGOAL_THEN
   `!i:num. (if i = 0 then lib_rlog(&m) else &1 / (&m - &1)) =
            &1 / (&m - &1) +
            (if i = 0 then lib_rlog(&m) - &1 / (&m - &1) else &0)`
   (fun th -> ONCE_REWRITE_TAC[th])
  THENL [GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT; SUM_DELTA;
    IN_ELIM_THM; ARITH_RULE `1 < m ==> 0 < m`] THEN
  SUBGOAL_THEN `&1 < &m` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; CONV_TAC REAL_FIELD]);;

let BEAL_LM_BOSE_IMPL_BIT_FEE_NONNEG = prove
 (`!(m:num). 1 <= m ==> &0 <= beal_bose_seed_bit_fee m`,
  ASM_SMT_TAC[beal_bose_seed_bit_fee; REAL_LE_DIV; LIB_RLOG_NONNEG]);;

let BEAL_LM_BOSE_IMPL_SLOT_FEE_BOUND = prove
 (`!p (Lm:beal_lm) si (m:num) h.
        beal_lm_local_model p Lm /\ 1 < m /\ &0 <= h
        ==> beal_pc_read_bound (beal_lm_series Lm)
              (\i. beal_cone_env_atom si (ixnums m))
              (beal_pc_read_tap (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si (ixnums m))
                 (beal_cone_up h)
                 (\i:(B)beal_lm_iota. beal_lm_bose_impl_slot_bit))
              (beal_pc_read_bot (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si (ixnums m)))
              (\i. h * beal_bose_seed_bit_fee m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:(B)beal_lm_iota. beal_cone_env_atom si (ixnums m))`
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_PC_ENVS_ATOM; TR_BASIC_FINITE_IXNUMS] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (ixnums m)`;
    `si:beal_sector`; `beal_cone_up h`; `vec 0:real^2`;
    `\i:(B)beal_lm_iota. beal_lm_bose_impl_slot_bit`;
    `\i:(B)beal_lm_iota. beal_lm_bose_impl_slot_fee m`]
   BEAL_PC_READ_TAP_BOUND) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_LM_BOSE_IMPL_ETYPE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_LM_BOSE_IMPL_SLOT_FEE_BUDGET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_ZERO; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO;
               REAL_SUB_RZERO; BEAL_CONE_ENV_ATOM; TR_BASIC_CARD_IXNUMS;
               BEAL_LM_BOSE_IMPL_SLOT_FEE_SUM;
               REAL_ARITH `&0 <= h ==> max h (&0) = h`;
               BEAL_CONE_SECTOR_WIDTH_CONST] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_PC_READ_BOUND_WEAKEN THEN
  EXISTS_TAC
   `\i:(B)beal_lm_iota.
        (beal_cone_sector_mass si * h) * (lib_rlog (&m) + &1) / &m` THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_ASYM_CONST_LE; BEAL_LM_U;
    GSYM beal_bose_seed_bit_fee] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_CONE_SECTOR_MASS_LE_ONE) THEN
    DISCH_THEN(MP_TAC o SPEC `h:real` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      REAL_LE_RMUL)) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_BIT_FEE_NONNEG]]);;

(* ------------------------------------------------------------------------- *)
(* The slot with a duplicate unit.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_RECOVERS_TEICH = prove
 (`!p (Lm:beal_lm) si (k:A ring) emb (n:num) h s.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 <= s
        ==> beal_pc_read_le
              (beal_lm_bose_impl_request Lm si
                 (\i. ixnums (beal_bose_seed_q p n))
                 (beal_lm_bose_impl_teich_label p Lm k emb n) h s)
              (beal_pc_read_sup
                 (beal_lm_bose_impl_request Lm si
                    (\i. ixnums (beal_bose_seed_q p n))
                    (beal_lm_bose_impl_slot_label p Lm k emb n) h s)
                 (beal_pc_read_tap (beal_lm_series Lm)
                    (\i. beal_cone_env_atom si (ixnums (beal_bose_seed_q p n)))
                    (beal_cone_up h)
                    (\i:(B)beal_lm_iota. beal_lm_bose_impl_slot_bit)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  SUBGOAL_THEN
   `!i:(B)beal_lm_iota. FINITE (ixnums (beal_bose_seed_q p n)) /\
                        ~(ixnums (beal_bose_seed_q p n) = {})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS;
     BEAL_BOSE_SEED_Q_NE_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_lm_bose_impl_teich_label p (Lm:beal_lm) (k:A ring) emb n =
    (\i z. ring_mul (beal_lm_r Lm i)
             (beal_lm_bose_impl_slot_label p Lm k emb n i z)
             ((\(i:(B)beal_lm_iota) (b:bool).
                  if b then ring_0 (beal_lm_r Lm i)
                  else ring_1 (beal_lm_r Lm i)) i
              (beal_lm_bose_impl_slot_bit z)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_lm_bose_impl_teich_label;
                beal_lm_bose_impl_slot_label; beal_lm_bose_impl_slot_bit;
                beal_bose_seed_teich] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; BEAL_LM_RED_ZERO; RING_MUL_RZERO; BEAL_LM_RED;
      RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. ixnums (beal_bose_seed_q p n)):(B)beal_lm_iota->idx->bool`;
    `beal_lm_bose_impl_slot_label p (Lm:beal_lm) (k:A ring) emb n`;
    `\(i:(B)beal_lm_iota) (z:idx).
        (\(i:(B)beal_lm_iota) (b:bool).
            if b then ring_0 (beal_lm_r (Lm:beal_lm) i)
            else ring_1 (beal_lm_r Lm i)) i
        (beal_lm_bose_impl_slot_bit z)`;
    `h:real`; `s:real`; `&0`] BEAL_LM_BOSE_IMPL_REQUEST_MUL) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. ixnums (beal_bose_seed_q p n)):(B)beal_lm_iota->idx->bool`;
    `(\i. beal_lm_bose_impl_slot_bit):(B)beal_lm_iota->idx->bool`;
    `\(i:(B)beal_lm_iota) (b:bool).
        if b then ring_0 (beal_lm_r (Lm:beal_lm) i)
        else ring_1 (beal_lm_r Lm i)`;
    `h:real`; `&0`] BEAL_LM_BOSE_IMPL_REQUEST_LE_TAP) THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_SLOT_LABEL; RING_0;
    RING_1; beal_pc_read_le; beal_pc_read_sup]);;

(* Gap bound for the slot with a duplicate unit *)
let BEAL_LM_BOSE_IMPL_SLOT_BOUND = prove
 (`!p (Lm:beal_lm) si (k:A ring) emb (n:num) h s.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 < h /\ &0 < s
        ==> beal_lm_pot Lm si h s <=
            beal_lm_bose_impl_test_price Lm si
              (\i. ixnums (beal_bose_seed_q p n))
              (beal_lm_bose_impl_slot_label p Lm k emb n) h s +
            (beal_bose_cost h (&(beal_bose_seed_q p n) * s) +
             h * beal_bose_seed_bit_fee (beal_bose_seed_q p n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  SUBGOAL_THEN
   `!i:(B)beal_lm_iota. FINITE (ixnums (beal_bose_seed_q p n)) /\
                        ~(ixnums (beal_bose_seed_q p n) = {})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS;
     BEAL_BOSE_SEED_Q_NE_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_TEICH_BOUND) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `b <= c + f ==> a - d <= b ==> a <= c + (d + f)`) THEN
  (* the Teichmuller letter is recovered from the slot and the bit *)
  MATCH_MP_TAC BEAL_BOSE_RECOVERY_TEST_PRICE_SUP_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`;
    `beal_pc_read_tap (beal_lm_series (Lm:beal_lm))
       (\i. beal_cone_env_atom si (ixnums (beal_bose_seed_q p n)))
       (beal_cone_up h)
       (\i:(B)beal_lm_iota. beal_lm_bose_impl_slot_bit)`] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEICH_LABEL; BEAL_LM_BOSE_IMPL_SLOT_LABEL;
               BEAL_PC_READ_TAP; BEAL_PC_ENVS_ATOM;
               BEAL_LM_BOSE_IMPL_RECOVERS_TEICH;
               BEAL_LM_BOSE_IMPL_SLOT_FEE_BOUND; BEAL_BOSE_SEED_ONE_LT_Q;
               REAL_LT_IMP_LE]);;

let BEAL_LM_BOSE_IMPL_TENDS_BIT_FEE = prove
 (`((\m:num. beal_bose_seed_bit_fee m) ---> &0) sequentially`,
  SUBGOAL_THEN
   `(\m:num. beal_bose_seed_bit_fee m) = (\m. log(&m) / &m + inv(&m))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_bose_seed_bit_fee; LIB_RLOG_NUM; REAL_INV_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[REALLIM_ADD; REALLIM_LOG_OVER_N; REALLIM_1_OVER_N]);;

let BEAL_LM_BOSE_IMPL_TENDS_SLOT = prove
 (`!p (Lm:beal_lm) si (k:A ring) emb h s.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 < h /\ &0 < s
        ==> ((\n:num. beal_lm_bose_impl_test_price Lm si
                        (\i. ixnums (beal_bose_seed_q p n))
                        (beal_lm_bose_impl_slot_label p Lm k emb n) h s) --->
             beal_lm_pot Lm si h s)
            sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  SUBGOAL_THEN
   `((\n:num. beal_lm_pot (Lm:beal_lm) si h s -
              (beal_bose_cost h (&(beal_bose_seed_q p n) * s) +
               h * beal_bose_seed_bit_fee (beal_bose_seed_q p n))) --->
     beal_lm_pot Lm si h s) sequentially`
  MP_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
     [REAL_ARITH `x = x - (&0 + h * &0)`] THEN
    MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_LM_BOSE_IMPL_TENDS_TAIL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REALLIM_LMUL THEN
      MP_TAC BEAL_LM_BOSE_IMPL_TENDS_BIT_FEE THEN
      REWRITE_TAC[tendsto_real] THEN
      ASM_SMT_TAC[BEAL_BOSE_SEED_TENDS_Q; lib_tendsto]];
    ALL_TAC] THEN
  REWRITE_TAC[tendsto_real] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_SLOT_BOUND) THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_TEST_PRICE_LE; TR_BASIC_FINITE_IXNUMS;
    TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ; BEAL_BOSE_SEED_Q_NE_ZERO;
    BEAL_LM_BOSE_IMPL_SLOT_LABEL]);;

type_invention_error := false;;
