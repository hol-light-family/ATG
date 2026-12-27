(* ========================================================================= *)
(* The branch fee.                                                           *)
(* A natural number m that is a unit of the laboratory has m roots of unity  *)
(* with distinct residues, so that the potential at the score s exceeds the  *)
(* potential at the score m s by about mass h log m (Vandermonde from below, *)
(* conservation over the half plane from above); with the multiples          *)
(* m = p k + 1 this compares the potentials at any two positive scores: the  *)
(* corrected potential pot h s + mass h log s moves by at most 2 s + t       *)
(* between the scores s and t.                                               *)
(*                                                                           *)
(*   BEAL_LM_BOSE_IMPL_TEST_PRICE_VANDERMONDE                                *)
(*                              the elementary branch fee: mass h log m -    *)
(*                              (m - 1) s is below the test price of m       *)
(*                              labels with distinct residues                *)
(*   BEAL_LM_BOSE_IMPL_POT_GE_TEST_PRICE_ADD                                 *)
(*                              that fee and the test price of the slot      *)
(*                              labels at m s are below the potential at s   *)
(*   BEAL_LM_BOSE_IMPL_RATIO_LOWER, _RATIO_UPPER                             *)
(*                              pot h s - pot h (m s) from below and above   *)
(*   BEAL_LM_BOSE_IMPL_GOOD_INT the numbers p k + 1 are units                *)
(*   beal_lm_bose_impl_corr Lm si h s                                        *)
(*                              the corrected potential                      *)
(*   BEAL_LM_BOSE_IMPL_CORR_MUL_LOW, _CORR_MUL_UP                            *)
(*                              the corrected potential at s and at m s      *)
(*   BEAL_LM_BOSE_IMPL_BOUNDS   a multiple (p k + 1) a between t - p a and t *)
(*   BEAL_LM_BOSE_IMPL_RATIO_BOUND                                           *)
(*                              the corrected potential at s and at t        *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose_radial_bounds.ml, Beal/beal_bose_slot.ml and  *)
(* Beal/beal_bose_seed_test.ml (the local model Lm:beal_lm with              *)
(* beal_lm_local_model p Lm, the potential beal_lm_pot Lm si h s, the test   *)
(* price beal_lm_bose_impl_test_price Lm si X f h s of the labels f on the   *)
(* letter X, the field k:A ring with emb). Further:                          *)
(* - The natural number m is m:num; the cast of m into the reals is &m, the  *)
(*   cast into the field B of the laboratory is ring_of_num of that field,   *)
(*   so that m is a unit of the laboratory is beal_cone_pm_av (beal_lm_pm    *)
(*   Lm) (ring_of_num (..) m) = &1, the form of BEAL_LM_BRANCHES             *)
(*   (Beal/beal_bose_residue_labels.ml).                                     *)
(* - The labels of BEAL_LM_BOSE_IMPL_TEST_PRICE_VANDERMONDE are              *)
(*   f:(B)beal_lm_iota->idx->idx on the letter \i. ixnums m, typed into      *)
(*   ring_carrier (beal_lm_r Lm i) at EVERY i (the rule of                   *)
(*   Beal/beal_bose_radial_bounds.ml); that their residues are distinct is   *)
(*   !j k. j IN ixnums m /\ k IN ixnums m /\ ~(j = k) ==> .. (the form of    *)
(*   BEAL_LM_BOSE_IMPL_UB_TAP_READ_ASK and of                                *)
(*   BEAL_LM_BOSE_IMPL_EVENTUALLY_SEP).                                      *)
(* - The test price of the slot labels is the test price on the letter       *)
(*   \i. ixnums (beal_bose_seed_q p n) of the labels                         *)
(*   beal_lm_bose_impl_slot_label p Lm k emb n (Beal/beal_bose_slot.ml).     *)
(* - The logarithm is lib_rlog (it is log at positive arguments:             *)
(*   LIB_RLOG_POS), as in the files below; the statements have the           *)
(*   logarithms of &m with 0 < m and of positive scores.                     *)
(* - BEAL_LM_BOSE_IMPL_BOUNDS: the natural floor of (t / a - 1) / p (its     *)
(*   argument is nonnegative under the hypotheses) is                        *)
(*   num_of_int(int_of_real(floor ..)).                                      *)
(* Inputs: Beal/beal_bose_seed_test.ml (and through it the files of the      *)
(* theorems named below), Beal/beal_cone.ml (the cost laws).                 *)
(* The proofs: BEAL_LM_BOSE_IMPL_TEST_PRICE_VANDERMONDE from                 *)
(* BEAL_LM_BOSE_IMPL_UB_TAP_READ_ASK (at the letter \i. ixnums m with the    *)
(* identity), BEAL_PC_READ_UB_COST, BEAL_LM_BOSE_IMPL_COST_TAP,              *)
(* BEAL_LM_BOSE_IMPL_COST_REQUEST; BEAL_LM_BOSE_IMPL_POT_GE_TEST_PRICE_ADD   *)
(* from BEAL_LM_BRANCHES, the m-th roots of the slot values                  *)
(* (ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT),                                    *)
(* BEAL_LM_BOSE_IMPL_TEST_PRICE_VANDERMONDE,                                 *)
(* BEAL_LM_BOSE_IMPL_EVENTUALLY_SEP, BEAL_LM_BOSE_IMPL_TEST_PRICE_JOINT on   *)
(* the product letter \i. ixprod (ixnums m) (ixnums (beal_bose_seed_q p n))  *)
(* with BEAL_LM_BOSE_IMPL_REQUEST_CONGR and BEAL_LM_BOSE_IMPL_REQUEST_POW,   *)
(* BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT, BEAL_LM_BOSE_IMPL_INV_FIN_ORDER,       *)
(* BEAL_LM_BOSE_IMPL_TEST_PRICE_LE; BEAL_LM_BOSE_IMPL_RATIO_LOWER from       *)
(* BEAL_LM_BOSE_IMPL_TENDS_SLOT over algebraic_numbers;                      *)
(* BEAL_LM_BOSE_IMPL_RATIO_UPPER from BEAL_LM_BOSE_IMPL_ANGULAR_POT,         *)
(* BEAL_LM_BOSE_IMPL_TENDS_POT, BEAL_LM_BOSE_IMPL_TENDS_MASS,                *)
(* BEAL_LM_BOSE_IMPL_EVENTUALLY_SPLIT, BEAL_BOSE_COST_SUB_NAT_LE;            *)
(* BEAL_LM_BOSE_IMPL_GOOD_INT from the ultrametric inequality;               *)
(* BEAL_LM_BOSE_IMPL_BOUNDS from the floor; BEAL_LM_BOSE_IMPL_RATIO_BOUND    *)
(* along the sequence of the scores s / (p i + 1).                           *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_seed_test.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The elementary branch fee.                                                *)
(* ------------------------------------------------------------------------- *)

(* Elementary branch fee, Vandermonde *)
let BEAL_LM_BOSE_IMPL_TEST_PRICE_VANDERMONDE = prove
 (`!p (Lm:beal_lm) si (m:num) f h s.
        beal_lm_local_model p Lm /\ ~(m = 0) /\ &0 < h /\ &0 < s /\
        (!i j. j IN ixnums m ==> f i j IN ring_carrier (beal_lm_r Lm i)) /\
        eventually
         (\i. !j k. j IN ixnums m /\ k IN ixnums m /\ ~(j = k)
                    ==> beal_cone_pm_av (beal_lm_pm Lm)
                          (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                             (beal_lm_lift Lm i (f i j))
                             (beal_lm_lift Lm i (f i k))) = &1)
         beal_lm_u
        ==> beal_cone_sector_mass si * h * lib_rlog(&m) - (&m - &1) * s <=
            beal_lm_bose_impl_test_price Lm si (\i. ixnums m) f h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN `FINITE (ixnums m) /\ ~(ixnums m = {})` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS;
                    TR_TENSOR_FLAT_PROFILE_IXNUMS_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:(B)beal_lm_iota. beal_cone_env_atom si (ixnums m))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[BEAL_PC_ENVS_ATOM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `vec 0:real^2`;
    `beal_cone_up h`; `s:real`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (ixnums m)`; `ixnums m`;
    `\(i:(B)beal_lm_iota) (x:idx). x`; `f:(B)beal_lm_iota->idx->idx`]
   BEAL_LM_BOSE_IMPL_UB_TAP_READ_ASK) THEN
  ASM_REWRITE_TAC[BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE;
                  TR_BASIC_CARD_IXNUMS; ETA_AX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_COST)) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP; BEAL_LM_SERIES_CLAUSES] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
      `(\i. ixnums m):(B)beal_lm_iota->idx->bool`;
      `f:(B)beal_lm_iota->idx->idx`; `h:real`; `s:real`]
     BEAL_LM_BOSE_IMPL_REQUEST) THEN
    ASM_REWRITE_TAC[beal_lm_bose_impl_request; beal_lm_bose_impl_radial_ask];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. ixnums m):(B)beal_lm_iota->idx->bool`;
    `f:(B)beal_lm_iota->idx->idx`; `h:real`; `s:real`]
   BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_request; beal_lm_bose_impl_radial_ask] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `ixnums m`; `h:real`]
   BEAL_LM_BOSE_IMPL_COST_TAP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; TR_BASIC_CARD_IXNUMS] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_POT_GE_TEST_PRICE_ADD = prove
 (`!p (Lm:beal_lm) si (k:A ring) emb (n:num) (m:num) h s.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 < h /\ &0 < s /\ 0 < m /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) m) = &1
        ==> beal_cone_sector_mass si * h * lib_rlog(&m) - (&m - &1) * s +
            beal_lm_bose_impl_test_price Lm si
              (\i. ixnums (beal_bose_seed_q p n))
              (beal_lm_bose_impl_slot_label p Lm k emb n) h (&m * s) <=
            beal_lm_pot Lm si h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_FIELD) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m * s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`] BEAL_LM_RED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `kb = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  SUBGOAL_THEN
   `(!i:(B)beal_lm_iota. FINITE (ixnums m) /\ ~(ixnums m = {})) /\
    (!i:(B)beal_lm_iota. FINITE (ixnums (beal_bose_seed_q p n)) /\
                         ~(ixnums (beal_bose_seed_q p n) = {}))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; TR_TENSOR_FLAT_PROFILE_IXNUMS_EMPTY;
                 BEAL_BOSE_SEED_Q_NE_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_BRANCHES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:idx->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?y:idx->A. !z. y z IN ring_carrier k /\
                   ring_pow k (y z) m = beal_bose_seed_slot k p n z`
  (X_CHOOSE_TAC `y:idx->A`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN
   ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT; BEAL_BOSE_SEED_SLOT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:idx. ?d. 0 < d /\ ring_pow k ((y:idx->A) z) d = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_BOSE_SEED_SLOT_FIN_ORDER; RING_POW_MUL; LT_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:idx. ring_mul k ((y:idx->A) z) (ring_inv k (y z)) = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_MUL_RINV; RING_POW_ZERO; field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i. (!j. j IN ixnums m ==> (x:idx->B) j IN beal_lm_s (Lm:beal_lm) i) /\
          (!z. z IN ixnums (beal_bose_seed_q p n)
               ==> emb ((y:idx->A) z) IN beal_lm_s Lm i) /\
          (!z. z IN ixnums (beal_bose_seed_q p n)
               ==> emb (ring_inv k (y z)) IN beal_lm_s Lm i))
     beal_lm_u`
  (LABEL_TAC "ev") THENL
   [ASM_SIMP_TAC[EVENTUALLY_AND; EVENTUALLY_FORALL; BEAL_LM_EVENTUALLY_MEM_S;
      BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_INV_FIN_ORDER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `m:num`;
    `\(i:(B)beal_lm_iota) (j:idx). beal_lm_red (Lm:beal_lm) i ((x:idx->B) j)`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_VANDERMONDE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_EVENTUALLY_SEP) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. ixprod (ixnums m) (ixnums (beal_bose_seed_q p n))):
     (B)beal_lm_iota->idx->bool`;
    `\(i:(B)beal_lm_iota) (w:idx).
        ring_mul (beal_lm_r (Lm:beal_lm) i)
          (beal_lm_red Lm i ((x:idx->B) (ixfst w)))
          (beal_lm_red Lm i ((emb:A->B) ((y:idx->A) (ixsnd w))))`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_LE) THEN
  ASM_SIMP_TAC[RING_MUL; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. ixnums m):(B)beal_lm_iota->idx->bool`;
    `(\i. ixnums (beal_bose_seed_q p n)):(B)beal_lm_iota->idx->bool`;
    `\(i:(B)beal_lm_iota) (j:idx). beal_lm_red (Lm:beal_lm) i ((x:idx->B) j)`;
    `beal_lm_bose_impl_slot_label p (Lm:beal_lm) (k:A ring) emb n`;
    `\(i:(B)beal_lm_iota) (w:idx).
        ring_mul (beal_lm_r (Lm:beal_lm) i)
          (beal_lm_red Lm i ((x:idx->B) (ixfst w)))
          (beal_lm_red Lm i ((emb:A->B) ((y:idx->A) (ixsnd w))))`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_lm_red (Lm:beal_lm) i ((emb:A->B) (ring_inv k ((y:idx->A) z)))`;
    `h:real`; `s:real`; `&m * s`] BEAL_LM_BOSE_IMPL_TEST_PRICE_JOINT) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k:A ring`; `emb:A->B`; `n:num`]
    BEAL_LM_BOSE_IMPL_SLOT_LABEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
      `(\i. ixprod (ixnums m) (ixnums (beal_bose_seed_q p n))):
       (B)beal_lm_iota->idx->bool`;
      `\(i:(B)beal_lm_iota) (w:idx).
          ring_mul (beal_lm_r (Lm:beal_lm) i)
            (beal_lm_red Lm i ((x:idx->B) (ixfst w)))
            (beal_lm_red Lm i ((emb:A->B) ((y:idx->A) (ixsnd w))))`;
      `h:real`; `s:real`; `m:num`] BEAL_LM_BOSE_IMPL_REQUEST_POW) THEN
    ASM_SIMP_TAC[RING_MUL; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
                 REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_REQUEST_CONGR THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; TR_BASIC_FINITE_IXPROD;
                 TR_BASIC_IXPROD_EQ_EMPTY] THEN
    USE_THEN "ev" MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    X_GEN_TAC `w:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:idx` (X_CHOOSE_THEN `z:idx`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR; beal_lm_bose_impl_slot_label] THEN
    ASM_SMT_TAC[RING_MUL_POW; BEAL_LM_RED_POW; BEAL_LM_RED_ONE; RING_MUL_LID;
      RING_HOMOMORPHISM_POW];
    ASM_SMT_TAC[EVENTUALLY_MONO; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR;
      RING_MUL_ASSOC; BEAL_LM_RED_MUL; RING_HOMOMORPHISM_MUL; RING_INV;
      RING_HOMOMORPHISM_1; BEAL_LM_RED_ONE; RING_MUL_RID]]);;

let BEAL_LM_BOSE_IMPL_RATIO_LOWER = prove
 (`!p (Lm:beal_lm) si (m:num) h s.
        beal_lm_local_model p Lm /\ &0 < h /\ &0 < s /\ 0 < m /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) m) = &1
        ==> beal_cone_sector_mass si * h * lib_rlog(&m) - (&m - &1) * s <=
            beal_lm_pot Lm si h s - beal_lm_pot Lm si h (&m * s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `emb:complex->B` o MATCH_MP BEAL_LM_HAS_QBAR) THEN
  REWRITE_TAC[REAL_ARITH `a <= b - c <=> a + c <= b`] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
  EXISTS_TAC
   `\n:num. beal_cone_sector_mass si * h * lib_rlog(&m) - (&m - &1) * s +
            beal_lm_bose_impl_test_price (Lm:beal_lm) si
              (\i. ixnums (beal_bose_seed_q p n))
              (beal_lm_bose_impl_slot_label p Lm algebraic_numbers emb n)
              h (&m * s)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_TENDS_SLOT THEN
    ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS;
      RING_CHAR_ALGEBRAIC_NUMBERS; REAL_LT_MUL];
    ASM_SIMP_TAC[ALWAYS_EVENTUALLY; BEAL_LM_BOSE_IMPL_POT_GE_TEST_PRICE_ADD;
      ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS;
      RING_CHAR_ALGEBRAIC_NUMBERS]]);;

let BEAL_LM_BOSE_IMPL_RATIO_UPPER = prove
 (`!p (Lm:beal_lm) si (m:num) h s.
        beal_lm_local_model p Lm /\ &0 < h /\ &0 < s /\ 0 < m /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) m) = &1
        ==> beal_lm_pot Lm si h s - beal_lm_pot Lm si h (&m * s) <=
            beal_cone_sector_mass si * h * lib_rlog(&m) +
            &2 * ((&m - &1) * s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &m * s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = \sj. beal_lm_pot (Lm:beal_lm) sj h s - beal_lm_pot Lm sj h (&m * s)` THEN
  SUBGOAL_THEN `beal_lm_bose_impl_angular d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_ANGULAR_SUB THEN
    CONJ_TAC THEN ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_ANGULAR_POT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sj. beal_cone_sector_mass sj * h * lib_rlog(&m) - (&m - &1) * s <=
         (d:beal_sector->real) sj`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RATIO_LOWER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\sd. (d:beal_sector->real) sd -
           beal_cone_sector_mass sd * h * lib_rlog(&m)) --->
     (beal_bose_cost h s - beal_bose_cost h (&m * s)) -
     &1 * h * lib_rlog(&m))
    (beal_nets_at_top (:beal_sector) beal_cone_sector_le)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[REALLIM_SUB; BEAL_LM_BOSE_IMPL_TENDS_POT];
      ASM_SIMP_TAC[REALLIM_RMUL; BEAL_LM_BOSE_IMPL_TENDS_MASS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_nets_at_top (:beal_sector) beal_cone_sector_le`;
    `\sd. (d:beal_sector->real) sd -
          beal_cone_sector_mass sd * h * lib_rlog(&m)`;
    `(beal_bose_cost h s - beal_bose_cost h (&m * s)) -
     &1 * h * lib_rlog(&m)`;
    `(d:beal_sector->real) si -
     beal_cone_sector_mass si * h * lib_rlog(&m) - &2 * ((&m - &1) * s)`]
   REALLIM_LBOUND) THEN
  ASM_REWRITE_TAC[BEAL_LM_BOSE_IMPL_SECTOR_AT_TOP_NONTRIVIAL] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_EVENTUALLY_SPLIT; EVENTUALLY_MONO;
     BEAL_LM_BOSE_IMPL_ANGULAR_MASS; beal_lm_bose_impl_angular];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_BOSE_COST_SUB_NAT_LE]);;

(* ------------------------------------------------------------------------- *)
(* The multiples p k + 1 and the corrected potential.                        *)
(* ------------------------------------------------------------------------- *)

(* The numbers p k + 1 are units of the laboratory *)
let BEAL_LM_BOSE_IMPL_GOOD_INT = prove
 (`!p (Lm:beal_lm) (k:num).
        beal_lm_local_model p Lm
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) (p * k + 1)) =
            &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_AV_SETTING) THEN
  ABBREV_TAC `kb = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  SUBGOAL_THEN `(av:B->real) (ring_1 kb) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_1];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
  SUBGOAL_THEN
   `ring_add kb (ring_mul kb (ring_of_num kb p) (ring_of_num kb k))
                (ring_1 kb):B =
    ring_add kb (ring_1 kb)
                (ring_mul kb (ring_of_num kb p) (ring_of_num kb k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_ADD_SYM THEN SIMP_TAC[RING_MUL; RING_OF_NUM; RING_1];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_1; ABSOLUTE_VALUE_MUL] THEN
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM; REAL_LE_LMUL]);;

(* The corrected potential *)
let beal_lm_bose_impl_corr = new_definition
 `beal_lm_bose_impl_corr (Lm:beal_lm) (si:beal_sector) (h:real) (s:real) =
    beal_lm_pot Lm si h s + beal_cone_sector_mass si * h * lib_rlog s`;;

let BEAL_LM_BOSE_IMPL_CORR_MUL_LOW = prove
 (`!p (Lm:beal_lm) si (m:num) h s.
        beal_lm_local_model p Lm /\ &0 < h /\ &0 < s /\ 0 < m /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) m) = &1
        ==> beal_lm_bose_impl_corr Lm si h s - &2 * (&m * s) <=
            beal_lm_bose_impl_corr Lm si h (&m * s)`,
  ASM_SMT_TAC[beal_lm_bose_impl_corr; BEAL_LM_BOSE_IMPL_RATIO_UPPER;
    LIB_RLOG_MUL]);;

let BEAL_LM_BOSE_IMPL_CORR_MUL_UP = prove
 (`!p (Lm:beal_lm) si (m:num) h s.
        beal_lm_local_model p Lm /\ &0 < h /\ &0 < s /\ 0 < m /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) m) = &1
        ==> beal_lm_bose_impl_corr Lm si h (&m * s) <=
            beal_lm_bose_impl_corr Lm si h s + &m * s`,
  ASM_SMT_TAC[beal_lm_bose_impl_corr; BEAL_LM_BOSE_IMPL_RATIO_LOWER;
    LIB_RLOG_MUL]);;

(* With k the natural floor of (t / a - 1) / p and m = p k + 1 the multiple  *)
(* m a of a lies in the interval from t - p a to t                           *)
let BEAL_LM_BOSE_IMPL_BOUNDS = prove
 (`!p a t.
        prime p /\ &0 < a /\ a <= t
        ==> t - &p * a <=
            &(p * num_of_int(int_of_real(floor((t / a - &1) / &p))) + 1) * a /\
            &(p * num_of_int(int_of_real(floor((t / a - &1) / &p))) + 1) * a <=
            t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  ABBREV_TAC `x = (t / a - &1) / &p` THEN
  SUBGOAL_THEN `&0 <= x` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_SUB_LE; REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(num_of_int(int_of_real(floor x))) = floor x` ASSUME_TAC
  THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC o MATCH_MP FLOOR_POS) THEN
    REWRITE_TAC[GSYM int_of_num; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN STRIP_TAC THEN
  SUBGOAL_THEN `t = (&p * x + &1) * a` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN
    UNDISCH_TAC `&0 < &p` THEN UNDISCH_TAC `&0 < a` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= a * p * (f + &1 - x)
      ==> (p * x + &1) * a - p * a <= (p * f + &1) * a`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= a * p * (x - f) ==> (p * f + &1) * a <= (p * x + &1) * a`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC]);;

(* A uniform quantitative version, comparing two positive scores by taking   *)
(* prime-to-p multiples of a much smaller score                              *)
let BEAL_LM_BOSE_IMPL_RATIO_BOUND = prove
 (`!p (Lm:beal_lm) si h s t.
        beal_lm_local_model p Lm /\ &0 < h /\ &0 < s /\ &0 < t
        ==> beal_lm_pot Lm si h t +
            beal_cone_sector_mass si * h * lib_rlog t <=
            beal_lm_pot Lm si h s +
            beal_cone_sector_mass si * h * lib_rlog s + &2 * s + t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC `a = \i:num. s / &(p * i + 1)` THEN
  ABBREV_TAC
   `m = \i:num. p * num_of_int(int_of_real(floor
                      ((t / (a:num->real) i - &1) / &p))) + 1` THEN
  SUBGOAL_THEN `!i:num. &0 < &(p * i + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. &0 < (a:num->real) i` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `((a:num->real) ---> &0) sequentially` ASSUME_TAC THENL
   [REWRITE_TAC[tendsto_real; REAL_SUB_RZERO; EVENTUALLY_SEQUENTIALLY] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    X_CHOOSE_TAC `N:num` (SPEC `s / e:real` REAL_ARCH_SIMPLE) THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < z ==> abs z = z`] THEN
    EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    SUBGOAL_THEN `s / e < &(p * n + 1)` MP_TAC THENL
     [TRANS_TAC REAL_LET_TRANS `&N` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
      MATCH_MP_TAC(ARITH_RULE `N <= n /\ 1 * n <= p * n ==> N < p * n + 1`) THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. 0 < (m:num->num) i` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "m" THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i:num. t - &p * (a:num->real) i <= &((m:num->num) i) * a i /\
              &(m i) * a i <= t) sequentially`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_LM_BOSE_IMPL_BOUNDS; tendsto_real];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\i:num. &((m:num->num) i) * (a:num->real) i) ---> t) sequentially`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REALLIM_NULL] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\i:num. &p * (a:num->real) i` THEN ASM_SMT_TAC[EVENTUALLY_MONO;
      REALLIM_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
  EXISTS_TAC
   `\i:num. beal_lm_pot (Lm:beal_lm) si h t +
            beal_cone_sector_mass si * h *
            lib_rlog (&((m:num->num) i) * (a:num->real) i)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_LMUL THEN
    SUBGOAL_THEN
     `(\i:num. lib_rlog (&((m:num->num) i) * (a:num->real) i)) =
      (\i. log (&(m i) * a i))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[LIB_RLOG_POS; REAL_LT_MUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[LIB_RLOG_POS; REALLIM_REAL_CONTINUOUS_FUNCTION;
      REAL_CONTINUOUS_AT_LOG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_conj o body o rand o rator o concl)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `h:real`;
    `&((m:num->num) i) * (a:num->real) i`; `t:real`]
   BEAL_LM_BOSE_IMPL_POT_ANTI) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `(m:num->num) i`; `h:real`;
    `(a:num->real) i`] BEAL_LM_BOSE_IMPL_CORR_MUL_UP) THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_CORR_MUL_LOW; BEAL_LM_BOSE_IMPL_GOOD_INT;
    REAL_DIV_LMUL; beal_lm_bose_impl_corr; REAL_LT_MUL]);;

type_invention_error := false;;
