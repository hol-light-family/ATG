(* ========================================================================= *)
(* Upgrading seeds in an extended tensor context. rh_birth_can runs all the  *)
(* jobs; nominal pricing keeps the birth error small enough for the birth    *)
(* and standalone saturation estimates; with the packet corrections and the  *)
(* merge this gives a full digit with the tag, peel, width and pricing       *)
(* properties. RH_CLOCK_UPGRADE_BATCH_CAN and RH_CLOCK_UPGRADE_BATCH_FINISH  *)
(* have the conclusion of the job theorem (one job) as a hypothesis;         *)
(* RH_CLOCK_UPGRADE_DIGIT cites the job theorem and the bit theorem          *)
(* (RH_CLOCK_JOB_THM, RH_CLOCK_BITS_THM).                                    *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_clock_upgrade_merge.ml,                            *)
(* RH/rh_clock_upgrade_packet.ml, RH/rh_resonance_contract.ml,               *)
(* RH/rh_resonance_seed_defs.ml, RH/rh_resonance_seed_saturation.ml).        *)
(*  - Cold prices: H over the model kh:A ring of Q and Jq over the integers  *)
(*    modulo q (integer_mod_ring q, type int), as in                         *)
(*    RH/rh_comparison_digit_circuit.ml. Births and rh_birth_can over all    *)
(*    cold prices have the phantom price types of                            *)
(*    RH/rh_resonance_birth_defs.ml; where H and Jq are compared they are    *)
(*    instantiated at (:A) and (:int) (in the batch predicate, the job       *)
(*    conclusion and the births); the spectral algebra phantoms (:K) (:B)    *)
(*    are free.                                                              *)
(*  - rh_clock_upgrade_has_digit q kh H Jq C s j Fp n (:K) (:B) is an        *)
(*    existential over V, J, lows, ob, z, with the existential body of       *)
(*    rh_has_digit_circuits (FINITE nonempty carrier, FINITE J:idx->bool,    *)
(*    lows valid on J, rh_full_digit).                                       *)
(*  - The batch theorems are RH_CLOCK_UPGRADE_BATCH_CAN, _BATCH_BUDGET,      *)
(*    _BATCH_BIRTH and _BATCH_FINISH. rh_clock_upgrade_batch_reads q s n b   *)
(*    is the view that joins (rh_view_join) the copies of the low residues   *)
(*    at their destinations, on the labels of the start state. The           *)
(*    conclusion of the job theorem is                                       *)
(*    rh_clock_job_conclusion (rh_clock_upgrade_batch_p q s b) (:K) (:B)     *)
(*    (:H) (:L); births are rh_birth_born.                                   *)
(*  - RH_CLOCK_UPGRADE_DIGIT has no hypothesis for the bit theorem and the   *)
(*    job theorem: the proof cites the theorem RH_CLOCK_JOB_THM at (:K) (:B) *)
(*    (:A) (:int) (this file needs RH/rh_clock_job_theorem.ml for it) and    *)
(*    the theorem RH_CLOCK_BITS_THM at (:A) (:int), for which this file      *)
(*    needs RH/rh_clock_bits_result.ml. Its hypotheses                       *)
(*    rh_resonance_can_low_digit and rh_resonance_can_seed are those of      *)
(*    RH/rh_resonance_contract.ml and RH/rh_resonance_seed_defs.ml; the      *)
(*    typing of q, H, Jq is explicit.                                        *)
(*  - The batch theorems assume rh_digit_prime q and rh_primes_scale q sa s  *)
(*    (RH_CLOCK_UPGRADE_BATCH_BUDGET only the second).                       *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_comparison_digit_circuit.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_clock_bits_statement.ml";;
needs "RH/rh_clock_job_success.ml";;
needs "RH/rh_resonance_contract.ml";;
needs "RH/rh_clock_upgrade_merge.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_resonance_seed_saturation.ml";;
needs "RH/rh_resonance_birth_can.ml";;
needs "RH/rh_resonance_birth_ops.ml";;
needs "RH/rh_resonance_seed_basic.ml";;
needs "RH/rh_clock_bits_result.ml";;
needs "RH/rh_read_cost_bounds.ml";;
needs "RH/rh_clock_job_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A full digit in a single instance.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_clock_upgrade_has_digit = new_definition
 `rh_clock_upgrade_has_digit (q:num) (kh:A ring)
      (H:plane_price)
      (Jq:plane_price_int) (C:num) (s:rh_scale)
      (j:num) (Fp:rh_profile) (n:num) (kty:K->bool) (bty:B->bool) <=>
    ?(V:(real^2)view) (J:idx->bool) (lows:idx->rh_low) (ob:num->idx->int)
     (z:num->idx->int).
       FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
       FINITE J /\
       (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
       rh_full_digit q kh H Jq C s j Fp V J lows n ob z kty bty`;;

(* ------------------------------------------------------------------------- *)
(* Running all the jobs of a batch.                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lanes: one construction for every index of a finite set and every number  *)
(* below n, each within e, give all of them together within the total.       *)
(* ------------------------------------------------------------------------- *)

let RH_BIRTH_CAN_LANES = prove
 (`!S (J:I->bool) n e d
    (P:I->num->(real^2)view->(idx->idx)->(idx->A)->bool)
    (kty:K->bool) (lty:L->bool).
        rh_birth_state S /\ FINITE J /\
        (!a j. a IN J /\ j < n ==> rh_birth_can S e (P a j) kty lty) /\
        &(CARD J) * &n * e <= d
        ==> rh_birth_can S d
              (\Tv f x. !a j. a IN J /\ j < n ==> P a j Tv f (\t. x t a j))
              kty lty`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BIRTH_CAN_MONO THEN
  EXISTS_TAC `sum (J:I->bool) (\a. sum {j:num | j < n} (\j. e))` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MP_TAC(ISPECL
   [`S:(real^2)view`; `J:I->bool`; `\a:I. sum {j:num | j < n} (\j. e)`;
    `\a Tv f (y:idx->num->A).
        !j. j IN {j:num | j < n}
            ==> (P:I->num->(real^2)view->(idx->idx)->(idx->A)->bool) a j Tv f
                  (\t. y t j)`;
    `kty:K->bool`; `lty:L->bool`] RH_BIRTH_CAN_PI) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `a:I` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`S:(real^2)view`; `{j:num | j < n}`; `\j:num. e:real`;
    `(P:I->num->(real^2)view->(idx->idx)->(idx->A)->bool) a`;
    `kty:K->bool`; `lty:L->bool`] RH_BIRTH_CAN_PI) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let RH_CLOCK_UPGRADE_BATCH_CAN = prove
 (`!q sa s C n (b:rh_clock_upgrade_batch) j (kty:K->bool) (bty:B->bool)
    (hty:H->bool) (lty:L->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_clock_upgrade_batch q s C n b kty bty hty lty /\
        rh_clock_job_conclusion (rh_clock_upgrade_batch_p q s b) kty bty hty lty /\
        j IN rh_digit s /\ ~rh_digit_low s j
        ==> rh_birth_can (rh_clock_upgrade_batch_start b)
              (&n * (&1 / rh_digit_big_r s j))
              (\Tv f (x:idx->idx->num->int).
                 !a jj. a IN rh_resonance_seed_bank_big_w
                               (rh_clock_upgrade_batch_bank b) /\ jj < n
                        ==> rh_clock_upgrade_correct q s j
                              (rh_clock_upgrade_batch_sz b) Tv
                              (rh_clock_bits_idx
                                 (rh_resonance_seed_bank_big_x
                                    (rh_clock_upgrade_batch_bank b))
                                 n (rh_clock_bits_big_bit
                                      (rh_clock_upgrade_batch_bits b))
                                 (rh_clock_upgrade_batch_p q s b))
                              (rh_clock_upgrade_batch_lows b f)
                              (\e. rh_resonance_seed_bank_w
                                     (rh_clock_upgrade_batch_bank b) a jj
                                     (rh_clock_upgrade_batch_back f e))
                              (\e. x e a jj) kty bty)
              hty lty`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_UPGRADE_BATCH_START) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_upgrade_batch]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_bits]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_resonance_seed_bank_valid]) THEN
  REWRITE_TAC[rh_resonance_seed_bank_valid_at; rh_resonance_seed_bank] THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_BIRTH_CAN_LANES THEN
  EXISTS_TAC `sum (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
                  (\k. rh_clock_params_tol (rh_clock_upgrade_batch_p q s b))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:idx->int`,`:A`] RH_BIRTH_CAN_MAP) THEN
    EXISTS_TAC
     `\Tv f (x:idx->idx->int).
        !k. k IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)
            ==> rh_clock_job_success (rh_clock_upgrade_batch_p q s b)
                  (rh_clock_upgrade_batch_gamma q s b)
                  (rh_clock_job_comap f (rh_clock_upgrade_batch_job b a jj k))
                  Tv (rh_clock_upgrade_batch_eta q s b) (\t. x t k)
                  (kty:K->bool) (bty:B->bool)` THEN
    EXISTS_TAC `\(u:idx) (r:idx->int). rh_clock_upgrade_batch_combine q s b j r` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_BIRTH_CAN_PI THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [rh_clock_job_conclusion]) THEN
      ASM_SIMP_TAC[RH_CLOCK_UPGRADE_BATCH_JOB; RH_CLOCK_UPGRADE_BATCH_HELD;
                   RH_CLOCK_UPGRADE_BATCH_SMALL; rh_clock_upgrade_batch_eta;
                   REAL_LE_MUL; REAL_POS; RH_DIGIT_PRIME_C_POS; REAL_LT_IMP_LE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_UPGRADE_BATCH_CORRECT]];
    ASM_SIMP_TAC[SUM_CONST; rh_clock_upgrade_batch_p] THEN
    ASM_SIMP_TAC[RH_CLOCK_UPGRADE_SIZE_TOTAL_ERROR; GSYM rh_clock_upgrade_batch_p]]);;

let RH_CLOCK_UPGRADE_BATCH_BUDGET = prove
 (`!q sa s C j n.
        rh_primes_scale q sa s /\ j IN rh_digit s
        ==> &n * (&1 / rh_digit_big_r s j) + &n * (&C / rh_digit_big_r s j) <=
            &n * (&(rh_clock_upgrade_d C) / rh_digit_big_r s j)`,
  ASM_SMT_TAC[RH_DIGIT_BIG_R_POS; REAL_ADD_LDISTRIB; rh_clock_upgrade_d; real_div;
    REAL_ADD_RDISTRIB; REAL_LE_RMUL; REAL_LE_INV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Prices: the low reads and the birth estimate.                             *)
(* ------------------------------------------------------------------------- *)

let rh_clock_upgrade_batch_reads = new_definition
 `rh_clock_upgrade_batch_reads (q:num) (s:rh_scale) (n:num)
                               (b:rh_clock_upgrade_batch) =
    rh_view_join (rh_view_carrier (rh_clock_upgrade_batch_start b))
      (rh_clock_bits_idx
         (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b)) n
         (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
         (rh_clock_upgrade_batch_p q s b))
      (\i. rh_view_copy (rh_view_carrier (rh_clock_upgrade_batch_start b))
             (rh_low_dest (rh_clock_bits_low (rh_clock_upgrade_batch_bits b) i))
             (rh_low_res q
                (rh_clock_bits_low (rh_clock_upgrade_batch_bits b) i)))`;;

let RH_CLOCK_UPGRADE_FINISH_COMAP_READS = prove
 (`!q (S:(real^2)view) (Tv:(real^2)view) (J:idx->bool) (lows:idx->rh_low) f.
        FINITE J /\ (!x. x IN rh_view_carrier Tv ==> f x IN rh_view_carrier S)
        ==> rh_view_sup Tv
              (rh_view_comap (rh_view_carrier Tv)
                 (rh_view_join (rh_view_carrier S) J
                    (\i. rh_view_copy (rh_view_carrier S) (rh_low_dest (lows i))
                                      (rh_low_res q (lows i)))) f) =
            rh_view_with_lows q Tv J (\i. rh_low_comap (lows i) f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_VIEW_EXT] THEN
  ASM_SMT_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY;
    RH_VIEW_REL_WITH_LOWS; RH_LOW_DEST_COMAP; RH_LOW_RES_COMAP; RH_VIEW_REL_IN]);;

let RH_CLOCK_UPGRADE_BATCH_BIRTH = prove
 (`!q sa s C n (b:rh_clock_upgrade_batch) j (kh:A ring) H Jq Tv f
    (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_clock_upgrade_batch q s C n b kty bty (:A) (:int) /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq /\
        j IN rh_digit s /\
        rh_price_center kh H (rh_clock_upgrade_batch_base b) <=
        rh_price_center (integer_mod_ring q) Jq
          (rh_clock_upgrade_batch_base b) +
        &n * (&C / rh_digit_big_r s j) /\
        rh_birth_born (rh_clock_upgrade_batch_start b) Tv f
          (&n * (&1 / rh_digit_big_r s j)) (:A) (:int)
        ==> rh_price_center kh H Tv +
            rh_charge q
              (rh_clock_bits_idx
                 (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b))
                 n (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
                 (rh_clock_upgrade_batch_p q s b))
              (rh_clock_upgrade_batch_lows b f) <=
            rh_price_center (integer_mod_ring q) Jq
              (rh_view_with_lows q Tv
                 (rh_clock_bits_idx
                    (rh_resonance_seed_bank_big_x
                       (rh_clock_upgrade_batch_bank b))
                    n (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
                    (rh_clock_upgrade_batch_p q s b))
                 (rh_clock_upgrade_batch_lows b f)) +
            &n * (&(rh_clock_upgrade_d C) / rh_digit_big_r s j)`,
  (REPEAT STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_upgrade_batch])) THEN
  (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_bits])) THEN
  (CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born])) THEN
  (ABBREV_TAC `J = rh_clock_bits_idx
     (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b)) n
     (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
     (rh_clock_upgrade_batch_p q s b)`) THEN
  (SUBGOAL_THEN `FINITE (J:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_low_ok]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`rh_clock_upgrade_batch_start b`; `Tv:(real^2)view`; `f:idx->idx`;
                 `b':real`; `&n * (&1 / rh_digit_big_r s j)`; `(:A)`; `(:int)`]
        RH_BIRTH_NOMINAL_INTERVAL)) THEN
  (ASM_REWRITE_TAC[rh_birth_increment]) THEN
  (DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPECL [`kh:A ring`;
     `H:plane_price`]) (K ALL_TAC))) THEN
  (ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`rh_clock_upgrade_batch_start b`; `Tv:(real^2)view`;
                 `rh_clock_upgrade_batch_reads q s n b`; `f:idx->idx`;
                 `b':real`; `&n * (&1 / rh_digit_big_r s j)`; `(:A)`; `(:int)`]
        RH_BIRTH_NOMINAL_INTERVAL_MORE)) THEN
  (ANTS_TAC THENL
   [ASM_SIMP_TAC[rh_clock_upgrade_batch_reads; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY] THEN SET_TAC[];
    ALL_TAC]) THEN
  (REWRITE_TAC[rh_birth_increment] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPECL [`integer_mod_ring q`;
     `Jq:plane_price_int`]))) THEN
  (ASM_REWRITE_TAC[IN_REAL_INTERVAL]) THEN
  (SUBGOAL_THEN
   `rh_view_sup (rh_clock_upgrade_batch_start b) (rh_clock_upgrade_batch_reads q s n b) =
    rh_view_with_lows q (rh_clock_upgrade_batch_start b)
      (J:idx->bool)
      (rh_clock_bits_low (rh_clock_upgrade_batch_bits b)) /\
    rh_view_sup Tv (rh_view_comap (rh_view_carrier Tv)
                     (rh_clock_upgrade_batch_reads q s n b) f) =
    rh_view_with_lows q Tv
      (J:idx->bool)
      (rh_clock_upgrade_batch_lows b f)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[rh_view_with_lows; rh_clock_upgrade_batch_reads];
      ASM_REWRITE_TAC[rh_clock_upgrade_batch_reads; rh_clock_upgrade_batch_lows] THEN
      MATCH_MP_TAC RH_CLOCK_UPGRADE_FINISH_COMAP_READS THEN
      ASM_SMT_TAC[rh_birth_hom]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `rh_flex_price (kh:A ring) (rh_triv_av kh)
                  (H:plane_price) /\
                rh_flex_price (integer_mod_ring q) (rh_triv_av (integer_mod_ring q))
                  (Jq:plane_price_int)` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_cold_price; rh_price]) THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_price_center (kh:A ring) (H:plane_price)
      (rh_clock_upgrade_batch_start b) =
    rh_price_center kh H (rh_clock_upgrade_batch_base b) +
    rh_price_center kh H (rh_clock_bits_fresh (rh_clock_upgrade_batch_bits b)) /\
    rh_price_center (integer_mod_ring q)
      (Jq:plane_price_int)
      (rh_view_with_lows q (rh_clock_upgrade_batch_start b)
        (J:idx->bool)
        (rh_clock_bits_low (rh_clock_upgrade_batch_bits b))) =
    rh_price_center (integer_mod_ring q) Jq (rh_clock_upgrade_batch_base b) +
    rh_price_center (integer_mod_ring q) Jq
      (rh_clock_bits_fresh_plus (rh_clock_upgrade_batch_bits b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_birth_state; rh_clock_upgrade_batch_start; RH_PRICE_CENTER_PROD];
    ALL_TAC]) THEN
  (REWRITE_TAC[rh_clock_upgrade_batch_lows; RH_CHARGE_COMAP; ETA_AX] THEN DISCH_TAC) THEN
  ASM_SMT_TAC[RH_CLOCK_UPGRADE_BATCH_BUDGET]);;

(* ------------------------------------------------------------------------- *)
(* The finite upgrade from a batch, given the job theorem.                   *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_UPGRADE_BATCH_FINISH = prove
 (`!q sa s C n (b:rh_clock_upgrade_batch) j Fp (kh:A ring) H Jq
    (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_clock_upgrade_batch q s C n b kty bty (:A) (:int) /\
        rh_clock_job_conclusion (rh_clock_upgrade_batch_p q s b) kty bty
          (:A) (:int) /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq /\
        j IN rh_digit s /\ ~rh_digit_low s j /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        (!i e. i < n /\ e IN rh_view_carrier (rh_clock_upgrade_batch_base b)
               ==> rh_width_le (rh_clock_upgrade_batch_o b i e)
                     (log(rh_digit_big_r s j) pow C)) /\
        rh_price_center kh H (rh_clock_upgrade_batch_base b) <=
        rh_price_center (integer_mod_ring q) Jq
          (rh_clock_upgrade_batch_base b) +
        &n * (&C / rh_digit_big_r s j) /\
        rh_saturation q Jq C s j Fp (rh_clock_upgrade_batch_base b) n
          (rh_clock_upgrade_batch_o b)
        ==> rh_clock_upgrade_has_digit q kh H Jq (rh_clock_upgrade_d C) s j Fp
              n kty bty`,
  (REPEAT STRIP_TAC) THEN
  (MP_TAC(ISPECL [`q:num`; `sa:num#real`; `s:rh_scale`; `C:num`; `n:num`;
   `b:rh_clock_upgrade_batch`; `j:num`; `kty:K->bool`; `bty:B->bool`;
   `(:A)`; `(:int)`] RH_CLOCK_UPGRADE_BATCH_CAN)) THEN
  (ASM_REWRITE_TAC[rh_birth_can]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x:idx->idx->num->int`))))) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born])) THEN
  (FIRST_X_ASSUM(MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`])) THEN
  (ASM_REWRITE_TAC[I_O_ID; RH_BIRTH_HOM_ID] THEN DISCH_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_upgrade_batch])) THEN
  (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_bits])) THEN
  (CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC) THEN
  (ABBREV_TAC `J = rh_clock_bits_idx
     (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b)) n
     (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
     (rh_clock_upgrade_batch_p q s b)`) THEN
  (SUBGOAL_THEN `FINITE (J:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_low_ok]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> rh_clock_upgrade_batch_back f e IN
                        rh_view_carrier (rh_clock_upgrade_batch_base b)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_upgrade_batch_back] THEN
    ASM_SMT_TAC[rh_birth_hom; rh_clock_upgrade_batch_start; RH_VIEW_REL_PROD; TR_BASIC_IN_IXPROD;
      TR_BASIC_IXPAIR];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`q:num`; `sa:num#real`; `s:rh_scale`; `C:num`; `n:num`; `Tv:(real^2)view`;
    `J:idx->bool`;
    `rh_clock_upgrade_batch_lows b f`;
    `\i e. rh_clock_upgrade_batch_o b i (rh_clock_upgrade_batch_back f e)`;
    `rh_clock_upgrade_batch_sz b`; `j:num`; `Fp:rh_profile`;
    `rh_resonance_seed_bank_pull (rh_clock_upgrade_batch_bank b)
       (rh_clock_upgrade_batch_back f)`;
    `\a jj e. (x:idx->idx->num->int) e a jj`; `kh:A ring`; `H:plane_price`;
    `Jq:plane_price_int`; `kty:K->bool`; `bty:B->bool`] RH_CLOCK_UPGRADE_MERGE)) THEN
  (REWRITE_TAC[]) THEN
  (SUBGOAL_THEN
   `(!S g. rh_resonance_seed_bank_big_w (rh_resonance_seed_bank_pull S g) =
           rh_resonance_seed_bank_big_w S) /\
    (!S g. rh_resonance_seed_bank_w (rh_resonance_seed_bank_pull S g) =
           \i j e. rh_resonance_seed_bank_w S i j (g e))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[rh_resonance_seed_bank_pull; rh_resonance_seed_bank_big_w;
                rh_resonance_seed_bank_w];
    ALL_TAC]) THEN
  (STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [rh_birth_state] (ASSUME
     `rh_birth_state (Tv:(real^2)view)`))) THEN
  (FIRST_ASSUM(LABEL_TAC "ble" o MATCH_MP RH_CLOCK_UPGRADE_BATCH_BASE_LE)) THEN
  (SUBGOAL_THEN
   `rh_resonance_seed_bank_valid n
      (rh_resonance_seed_bank_pull (rh_clock_upgrade_batch_bank b)
         (rh_clock_upgrade_batch_back f))
      q (rh_primes_scale_m s) C Tv
      (\i e. rh_clock_upgrade_batch_o b i (rh_clock_upgrade_batch_back f e))
      (kty:K->bool) (bty:B->bool)`
  ASSUME_TAC THENL
   [(REWRITE_TAC[rh_resonance_seed_bank_valid]) THEN
    (SUBGOAL_THEN
     `rh_resonance_seed_bank_big_m
        (rh_resonance_seed_bank_pull (rh_clock_upgrade_batch_bank b)
           (rh_clock_upgrade_batch_back f)) =
      rh_resonance_seed_bank_big_m (rh_clock_upgrade_batch_bank b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[rh_resonance_seed_bank_pull; rh_resonance_seed_bank_big_m];
      ALL_TAC]) THEN
    (MATCH_MP_TAC RH_RESONANCE_SEED_BANK_VALID_AT_PULL) THEN
    (EXISTS_TAC `rh_clock_upgrade_batch_base b`) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_seed_bank_valid]) THEN ASM_REWRITE_TAC[]) THEN
    (CONJ_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC]) THEN
    (USE_THEN "ble" MP_TAC THEN
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER] THEN
  MESON_TAC[]);
    ALL_TAC]) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[RH_CLOCK_UPGRADE_PACKET_P_FIELDS])) THEN
  (SUBGOAL_THEN
   `rh_view_le (rh_view_comap (rh_view_carrier Tv)
                  (rh_clock_upgrade_batch_start b) f) (rh_view_center Tv)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_low_ok Tv n
      (J:idx->bool)
      (rh_clock_upgrade_batch_lows b f)
      (&(rh_primes_scale_m s) * &(rh_primes_scale_b s) pow 10)
      (&(rh_primes_scale_m s) pow rh_clock_upgrade_d C)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_upgrade_batch_lows; rh_clock_upgrade_d] THEN
    MATCH_MP_TAC RH_LOW_OK_PULL THEN
    EXISTS_TAC `rh_clock_upgrade_batch_start b` THEN
    ASM_SIMP_TAC[rh_clock_upgrade_batch_start; ETA_AX];
    ALL_TAC]) THEN
  (MP_TAC(SPEC_ALL RH_CLOCK_UPGRADE_BATCH_BIRTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC) THEN
  (SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_PRIME; PRIME_IMP_NZ]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_saturation q Jq C s j Fp
      (rh_view_with_lows q (rh_clock_upgrade_batch_start b)
         (J:idx->bool)
         (rh_clock_bits_low (rh_clock_upgrade_batch_bits b)))
      n (\i e. rh_clock_upgrade_batch_o b i (ixfst e))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_clock_upgrade_batch_start] THEN
    UNDISCH_TAC `rh_saturation q Jq C s j Fp (rh_clock_upgrade_batch_base b) n
                   (rh_clock_upgrade_batch_o b)` THEN
    REWRITE_TAC[rh_saturation] THEN
    MATCH_MP_TAC(REAL_ARITH `y = x ==> a <= x ==> a <= y`) THEN
    MATCH_MP_TAC RH_COLD_PRICE_READ_COST_PROD_FST THEN ASM_SMT_TAC[rh_birth_state;
      RH_RESONANCE_LANE_GROUP; RH_RESONANCE_LANE_GROUP_FINITE; RH_RESONANCE_LANE_CODE_IN;
      rh_digit_prime_res];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_view_carrier (rh_clock_upgrade_batch_reads q s n b) =
    rh_view_carrier (rh_clock_upgrade_batch_start b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_upgrade_batch_reads; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY] THEN SET_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`rh_clock_upgrade_batch_start b`; `Tv:(real^2)view`;
                 `rh_clock_upgrade_batch_reads q s n b`; `f:idx->idx`;
                 `&n * (&1 / rh_digit_big_r s j)`; `(:A)`; `(:int)`]
        RH_BIRTH_BORN_MORE)) THEN
  (ASM_REWRITE_TAC[rh_birth_state_more] THEN DISCH_TAC) THEN
  (MP_TAC(ISPECL [`q:num`; `Jq:plane_price_int`;
   `C:num`; `rh_clock_upgrade_d C`; `s:rh_scale`; `j:num`; `Fp:rh_profile`;
   `n:num`;
   `rh_view_sup (rh_clock_upgrade_batch_start b) (rh_clock_upgrade_batch_reads q s n b)`;
   `rh_view_sup Tv (rh_view_comap (rh_view_carrier Tv)
                     (rh_clock_upgrade_batch_reads q s n b) f)`;
   `f:idx->idx`; `&n * (&1 / rh_digit_big_r s j)`;
   `\i e. rh_clock_upgrade_batch_o b i (ixfst e)`; `(:A)`] RH_SATURATION_PULL)) THEN
  (ASM_REWRITE_TAC[]) THEN
  (SUBGOAL_THEN
   `rh_view_sup (rh_clock_upgrade_batch_start b) (rh_clock_upgrade_batch_reads q s n b) =
    rh_view_with_lows q (rh_clock_upgrade_batch_start b)
      (J:idx->bool)
      (rh_clock_bits_low (rh_clock_upgrade_batch_bits b)) /\
    rh_view_sup Tv (rh_view_comap (rh_view_carrier Tv)
                     (rh_clock_upgrade_batch_reads q s n b) f) =
    rh_view_with_lows q Tv
      (J:idx->bool)
      (rh_clock_upgrade_batch_lows b f)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[rh_view_with_lows; rh_clock_upgrade_batch_reads];
      ASM_REWRITE_TAC[rh_clock_upgrade_batch_reads; rh_clock_upgrade_batch_lows] THEN
      MATCH_MP_TAC RH_CLOCK_UPGRADE_FINISH_COMAP_READS THEN
      ASM_SMT_TAC[rh_birth_hom]];
    ALL_TAC]) THEN
  (ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_UPGRADE_BATCH_BUDGET) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[GSYM(REWRITE_CONV[rh_clock_upgrade_batch_back] `rh_clock_upgrade_batch_back f e`)]
    THEN DISCH_TAC) THEN
  (ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SMT_TAC[rh_clock_upgrade_has_digit; rh_clock_upgrade_batch_lows; RH_LOW_COMAP;
      rh_clock_upgrade_batch_start; RH_VIEW_REL_PROD; rh_birth_hom]]));;

(* ------------------------------------------------------------------------- *)
(* The digit theorem from high seeds.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_UPGRADE_DIGIT = prove
 (`!q sa (kh:A ring) H Jq (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ 1000000 <= q /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq /\
        rh_resonance_can_low_digit q sa kh H Jq kty bty /\
        rh_resonance_can_seed q sa kh H Jq kty bty
        ==> rh_has_digit_circuits q sa kh H Jq kty bty`,
  (REPEAT STRIP_TAC) THEN
    (MP_TAC(SPEC `q:num` (ISPECL [`(:A)`; `(:int)`] RH_CLOCK_BITS_THM))) THEN
    (ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B1:num` (LABEL_TAC "bits"))) THEN
    (X_CHOOSE_THEN `B2:num` (LABEL_TAC "jobs")
       (ISPECL [`kty:K->bool`; `bty:B->bool`; `(:A)`; `(:int)`]
          RH_CLOCK_JOB_THM)) THEN
    (FIRST_X_ASSUM(X_CHOOSE_THEN `L:num` (LABEL_TAC "lo") o GEN_REWRITE_RULE I [rh_resonance_can_low_digit])) THEN
    (FIRST_X_ASSUM(X_CHOOSE_THEN `C:num` (LABEL_TAC "hi") o
    GEN_REWRITE_RULE I [rh_resonance_can_seed_at] o
    GEN_REWRITE_RULE I [rh_resonance_can_seed])) THEN
    (MP_TAC(SPECL [`q:num`; `sa:num#real`; `C:num`; `MAX B1 B2`]
    RH_CLOCK_UPGRADE_EVENTUALLY_SIZE) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sz")) THEN
    (REWRITE_TAC[rh_has_digit_circuits] THEN EXISTS_TAC `MAX L (rh_clock_upgrade_d C)`) THEN
    (REMOVE_THEN "lo" (fun lo -> REMOVE_THEN "hi" (fun hi -> REMOVE_THEN "sz" (fun sz ->
    MP_TAC(MATCH_MP RH_PRIMES_SCALE_LARGE_AND
      (CONJ lo (MATCH_MP RH_PRIMES_SCALE_LARGE_AND (CONJ hi sz)))))))) THEN
    (DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_PRIMES_SCALE_LARGE_MONO))) THEN
    (X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lo")
   (CONJUNCTS_THEN2 (LABEL_TAC "hi") (X_CHOOSE_THEN `B:num` STRIP_ASSUME_TAC)))) THEN
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  ASM_CASES_TAC `rh_digit_low s j` THENL
   [(REMOVE_THEN "lo" (MP_TAC o SPECL [`j:num`; `Fp:rh_profile`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_FULL_DIGIT_MONO THEN
  MAP_EVERY EXISTS_TAC [`sa:num#real`; `L:num`] THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);
    (REMOVE_THEN "hi" (MP_TAC o SPECL [`j:num`; `Fp:rh_profile`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_is_seed_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_TAC `S:rh_resonance_seed_bank`))))))) THEN
    SUBGOAL_THEN `rh_clock_upgrade_has_digit q (kh:A ring) H Jq (rh_clock_upgrade_d C) s j Fp n
                  (kty:K->bool) (bty:B->bool)` MP_TAC THENL
    [(FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_resonance_seed_bank_valid_at])) THEN
    (REWRITE_TAC[rh_resonance_seed_bank] THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `rh_clock_params (rh_clock_upgrade_size_params q s B
                   (rh_resonance_seed_bank_big_m S))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_UPGRADE_SIZE_PARAMS];
    ALL_TAC]) THEN
    (REMOVE_THEN "bits" (MP_TAC o SPECL
   [`rh_clock_upgrade_size_params q s B (rh_resonance_seed_bank_big_m S)`;
    `C:num`; `rh_primes_scale_b s`; `V:(real^2)view`; `n:num`;
    `rh_resonance_seed_bank_big_x S`; `rh_resonance_seed_bank_x S`;
    `rh_resonance_seed_bank_ux S`])) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[rh_clock_upgrade_size_params; rh_clock_params_q; rh_clock_params_m;
        rh_clock_params_big_m; rh_clock_params_big_b; rh_clock_params_z; rh_clock_upgrade_size;
        RH_PRIMES_SCALE_B_LE_M; RH_WIDTH_LE_MONO; rh_resonance_seed_bank_split_z];
      (DISCH_THEN(X_CHOOSE_TAC `bs:rh_clock_bits`)) THEN
    (MATCH_MP_TAC RH_CLOCK_UPGRADE_BATCH_FINISH THEN
    MAP_EVERY EXISTS_TAC
     [`sa:num#real`; `rh_clock_upgrade_batch_mk B V S ob bs`]) THEN
    (ASM_REWRITE_TAC[rh_clock_upgrade_batch; rh_clock_upgrade_batch_p; rh_clock_upgrade_batch_sz;
       rh_clock_upgrade_batch_base; rh_clock_upgrade_batch_bank; rh_clock_upgrade_batch_o;
       rh_clock_upgrade_batch_bits; rh_birth_state; rh_resonance_seed_bank_valid]) THEN
    (REMOVE_THEN "jobs" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[rh_clock_upgrade_size_params; rh_clock_params_big_b] THEN
  UNDISCH_TAC `MAX B1 B2 <= B` THEN ARITH_TAC)];
     (REWRITE_TAC[rh_clock_upgrade_has_digit] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_FULL_DIGIT_MONO THEN
  MAP_EVERY EXISTS_TAC [`sa:num#real`; `rh_clock_upgrade_d C`] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC)]]);;
