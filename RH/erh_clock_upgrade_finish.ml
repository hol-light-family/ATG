(* ========================================================================= *)
(* Upgrading seeds in an extended tensor context, for a general number       *)
(* field K. rh_birth_can runs all the jobs; nominal pricing keeps the birth  *)
(* error small enough for the birth and standalone saturation estimates;     *)
(* with the packet corrections and the merge this gives a full digit with    *)
(* the tag, peel, width and pricing properties.                              *)
(* ERH_CLOCK_UPGRADE_BATCH_CAN and ERH_CLOCK_UPGRADE_BATCH_FINISH have the   *)
(* conclusion of the job theorem (one job) as a hypothesis;                  *)
(* ERH_CLOCK_UPGRADE_DIGIT cites the job theorem and the bit theorem         *)
(* (ERH_CLOCK_JOB_THM, ERH_CLOCK_BITS_THM). General version of               *)
(* RH/rh_clock_upgrade_finish.ml (K = Q).                                    *)
(*                                                                           *)
(*   erh_clock_upgrade_has_digit kh Q H Jq C s j Fp n (:K) (:B)              *)
(*                                      a full digit in a single instance    *)
(*   ERH_CLOCK_UPGRADE_BATCH_CAN        running all the jobs of a batch      *)
(*   erh_clock_upgrade_batch_reads Q s n b  the view of the low reads        *)
(*   ERH_CLOCK_UPGRADE_BATCH_BIRTH      the birth estimate                   *)
(*   ERH_CLOCK_UPGRADE_BATCH_FINISH     the finite upgrade from a batch      *)
(*   ERH_CLOCK_UPGRADE_DIGIT            the digit theorem from high seeds    *)
(*                                                                           *)
(* Encoding (RH/erh_clock_upgrade_merge.ml,                                  *)
(* RH/erh_clock_upgrade_packet.ml, RH/erh_resonance_contract.ml,             *)
(* RH/erh_resonance_seed_defs.ml, RH/erh_comparison_digit_circuit.ml).       *)
(*  - The number field K is kh:A ring, O_K is ring_of_integers kh; the       *)
(*    digit prime is Q:(A)erh_digit_prime_data with erh_digit_prime kh Q.    *)
(*  - Cold prices: H over kh:A ring and Jq over the integers modulo q        *)
(*    (integer_mod_ring q, type int), as in                                  *)
(*    RH/erh_comparison_digit_circuit.ml. Births and rh_birth_can over all   *)
(*    cold prices have the phantom price types of                            *)
(*    RH/rh_resonance_birth_defs.ml; where H and Jq are compared they are    *)
(*    instantiated at (:A) and (:int) (in the batch predicate, the job       *)
(*    conclusion and the births); the spectral algebra phantoms (:K) (:B)    *)
(*    are free.                                                              *)
(*  - erh_clock_upgrade_has_digit kh Q H Jq C s j Fp n (:K) (:B) is an       *)
(*    existential over V, J, lows, ob, z, with the existential body of       *)
(*    erh_has_digit_circuits (FINITE nonempty carrier, FINITE J:idx->bool,   *)
(*    lows valid on J, erh_full_digit).                                      *)
(*  - erh_clock_upgrade_batch_reads Q s n b is the view that joins           *)
(*    (rh_view_join) the copies of the low residues at their destinations,   *)
(*    on the labels of the start state. The conclusion of the job theorem    *)
(*    is erh_clock_job_conclusion kh (erh_clock_upgrade_batch_p Q s b) (:K)  *)
(*    (:B) (:H) (:L); births are rh_birth_born.                              *)
(*  - ERH_CLOCK_UPGRADE_DIGIT has no hypothesis for the bit theorem and the  *)
(*    job theorem: the proof cites the theorem ERH_CLOCK_JOB_THM at (:A)     *)
(*    (:K) (:B) (:A) (:int) (the number fields on the type A of kh, the      *)
(*    price types of H and Jq; this file needs RH/erh_clock_job_theorem.ml   *)
(*    for it) and the theorem ERH_CLOCK_BITS_THM at (:A) (:A) (:int), for    *)
(*    which this file needs RH/erh_clock_bits_result.ml. Its hypotheses      *)
(*    erh_resonance_can_low_digit and erh_resonance_can_seed are those of    *)
(*    RH/erh_resonance_contract.ml and RH/erh_resonance_seed_defs.ml; the    *)
(*    typing of Q, H, Jq is explicit.                                        *)
(*  - Internal lemma ERH_CLOCK_UPGRADE_FINISH_COMAP_READS (the pulled low    *)
(*    reads give the view with the pulled lows).                             *)
(*    RH_CLOCK_UPGRADE_BATCH_BUDGET of RH/rh_clock_upgrade_finish.ml, which  *)
(*    does not depend on K, is reused at q = erh_digit_prime_q Q.            *)
(*  - The batch theorems assume erh_digit_prime kh Q and                     *)
(*    rh_primes_scale (erh_digit_prime_q Q) sa s.                            *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/erh_comparison_digit_circuit.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/erh_clock_bits_statement.ml";;
needs "RH/erh_clock_job_success.ml";;
needs "RH/erh_resonance_contract.ml";;
needs "RH/erh_clock_upgrade_merge.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/erh_resonance_seed_saturation.ml";;
needs "RH/rh_resonance_birth_can.ml";;
needs "RH/rh_resonance_birth_ops.ml";;
needs "RH/erh_resonance_seed_basic.ml";;
needs "RH/rh_clock_upgrade_finish.ml";;
needs "RH/erh_clock_bits_result.ml";;
needs "RH/erh_clock_job_theorem.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A full digit in a single instance.                                        *)
(* ------------------------------------------------------------------------- *)

let erh_clock_upgrade_has_digit = new_definition
 `erh_clock_upgrade_has_digit (kh:A ring) (Q:(A)erh_digit_prime_data)
      (H:plane_price)
      (Jq:plane_price_int) (C:num) (s:rh_scale)
      (j:num) (Fp:rh_profile) (n:num) (kty:K->bool) (bty:B->bool) <=>
    ?(V:(real^2)view) (J:idx->bool) (lows:idx->(A)erh_low) (ob:num->idx->A)
     (z:num->idx->A).
       FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
       FINITE J /\
       (!i. i IN J ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
       erh_full_digit kh Q H Jq C s j Fp V J lows n ob z kty bty`;;

(* ------------------------------------------------------------------------- *)
(* Running all the jobs of a batch.                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lanes: one construction for every index of a finite set and every number  *)
(* below n, each within e, give all of them together within the total.       *)
(* ------------------------------------------------------------------------- *)

let ERH_BIRTH_CAN_LANES = prove
 (`!S (J:I->bool) n e d
    (P:I->num->(real^2)view->(idx->idx)->(idx->A)->bool)
    (kty:K->bool) (lty:L->bool).
        rh_birth_state S /\ FINITE J /\
        (!a j. a IN J /\ j < n ==> rh_birth_can S e (P a j) kty lty) /\
        &(CARD J) * &n * e <= d
        ==> rh_birth_can S d
              (\Tv f x. !a j. a IN J /\ j < n ==> P a j Tv f (\t. x t a j))
              kty lty`,
  MATCH_ACCEPT_TAC RH_BIRTH_CAN_LANES);;

let ERH_CLOCK_UPGRADE_BATCH_CAN = prove
 (`!(kh:A ring) Q sa s C n (b:(A)erh_clock_upgrade_batch) j (kty:K->bool)
    (bty:B->bool) (hty:H->bool) (lty:L->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_batch kh Q s C n b kty bty hty lty /\
        erh_clock_job_conclusion kh (erh_clock_upgrade_batch_p Q s b)
          kty bty hty lty /\
        j IN rh_digit s /\ ~rh_digit_low s j
        ==> rh_birth_can (erh_clock_upgrade_batch_start b)
              (&n * (&1 / rh_digit_big_r s j))
              (\Tv f (x:idx->idx->num->A).
                 !a jj. a IN erh_resonance_seed_bank_big_w
                               (erh_clock_upgrade_batch_bank b) /\ jj < n
                        ==> erh_clock_upgrade_correct kh Q s j
                              (erh_clock_upgrade_batch_sz b) Tv
                              (rh_clock_bits_idx
                                 (erh_resonance_seed_bank_big_x
                                    (erh_clock_upgrade_batch_bank b))
                                 n (erh_clock_bits_big_bit
                                      (erh_clock_upgrade_batch_bits b))
                                 (erh_clock_upgrade_batch_p Q s b))
                              (erh_clock_upgrade_batch_lows b f)
                              (\e. erh_resonance_seed_bank_w
                                     (erh_clock_upgrade_batch_bank b) a jj
                                     (rh_clock_upgrade_batch_back f e))
                              (\e. x e a jj) kty bty)
              hty lty`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_CLOCK_UPGRADE_BATCH_START) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ERH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC THEN
  MATCH_MP_TAC ERH_BIRTH_CAN_LANES THEN
  EXISTS_TAC
   `sum (erh_clock_bits_big_bit
          (erh_clock_upgrade_batch_bits (b:(A)erh_clock_upgrade_batch)))
        (\k. rh_clock_params_tol
               (erh_clock_upgrade_batch_p (Q:(A)erh_digit_prime_data) s b))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:idx->A`,`:A`] RH_BIRTH_CAN_MAP) THEN
    EXISTS_TAC
     `\Tv f (x:idx->idx->A).
        !k. k IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b)
            ==> erh_clock_job_success (erh_clock_upgrade_batch_p Q s b) kh
                  (erh_clock_upgrade_batch_gamma Q s b)
                  (erh_clock_job_comap f (erh_clock_upgrade_batch_job b a jj k))
                  Tv (erh_clock_upgrade_batch_eta kh Q s b) (\t. x t k)
                  (kty:K->bool) (bty:B->bool)` THEN
    EXISTS_TAC `\(u:idx) (r:idx->A). erh_clock_upgrade_batch_combine kh Q s b j r` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_BIRTH_CAN_PI THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [erh_clock_job_conclusion]) THEN
      ASM_SIMP_TAC[ERH_CLOCK_UPGRADE_BATCH_JOB; ERH_CLOCK_UPGRADE_BATCH_HELD;
                   ERH_CLOCK_UPGRADE_BATCH_SMALL; erh_clock_upgrade_batch_eta;
                   REAL_LE_MUL; REAL_POS; ERH_DIGIT_PRIME_C_POS; REAL_LT_IMP_LE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ERH_CLOCK_UPGRADE_BATCH_CORRECT]];
    ASM_SIMP_TAC[SUM_CONST] THEN
    ASM_SMT_TAC[ERH_CLOCK_UPGRADE_SIZE_TOTAL_ERROR; erh_clock_upgrade_batch_p]]);;

(* ------------------------------------------------------------------------- *)
(* Prices: the low reads and the birth estimate.                             *)
(* ------------------------------------------------------------------------- *)

let erh_clock_upgrade_batch_reads = new_definition
 `erh_clock_upgrade_batch_reads (Q:(A)erh_digit_prime_data) (s:rh_scale)
                                (n:num) (b:(A)erh_clock_upgrade_batch) =
    rh_view_join (rh_view_carrier (erh_clock_upgrade_batch_start b))
      (rh_clock_bits_idx
         (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b)) n
         (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
         (erh_clock_upgrade_batch_p Q s b))
      (\i. rh_view_copy (rh_view_carrier (erh_clock_upgrade_batch_start b))
             (erh_low_dest
                (erh_clock_bits_low (erh_clock_upgrade_batch_bits b) i))
             (erh_low_res Q
                (erh_clock_bits_low (erh_clock_upgrade_batch_bits b) i)))`;;

let ERH_CLOCK_UPGRADE_FINISH_COMAP_READS = prove
 (`!(Q:(A)erh_digit_prime_data) (S:(real^2)view) (Tv:(real^2)view)
    (J:idx->bool) (lows:idx->(A)erh_low) f.
        FINITE J /\ (!x. x IN rh_view_carrier Tv ==> f x IN rh_view_carrier S)
        ==> rh_view_sup Tv
              (rh_view_comap (rh_view_carrier Tv)
                 (rh_view_join (rh_view_carrier S) J
                    (\i. rh_view_copy (rh_view_carrier S) (erh_low_dest (lows i))
                                      (erh_low_res Q (lows i)))) f) =
            erh_view_with_lows Q Tv J (\i. erh_low_comap (lows i) f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY; ERH_VIEW_REL_WITH_LOWS; ERH_LOW_DEST_COMAP;
    ERH_LOW_RES_COMAP] THEN
  ASM_SMT_TAC[RH_VIEW_REL_IN]);;

let ERH_CLOCK_UPGRADE_BATCH_BIRTH = prove
 (`!(kh:A ring) Q sa s C n (b:(A)erh_clock_upgrade_batch) j H Jq Tv f
    (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_batch kh Q s C n b kty bty (:A) (:int) /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        j IN rh_digit s /\
        rh_price_center kh H (erh_clock_upgrade_batch_base b) <=
        rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
          (erh_clock_upgrade_batch_base b) +
        &n * (&C / rh_digit_big_r s j) /\
        rh_birth_born (erh_clock_upgrade_batch_start b) Tv f
          (&n * (&1 / rh_digit_big_r s j)) (:A) (:int)
        ==> rh_price_center kh H Tv +
            erh_charge Q
              (rh_clock_bits_idx
                 (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b))
                 n (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
                 (erh_clock_upgrade_batch_p Q s b))
              (erh_clock_upgrade_batch_lows b f) <=
            rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
              (erh_view_with_lows Q Tv
                 (rh_clock_bits_idx
                    (erh_resonance_seed_bank_big_x
                       (erh_clock_upgrade_batch_bank b))
                    n (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
                    (erh_clock_upgrade_batch_p Q s b))
                 (erh_clock_upgrade_batch_lows b f)) +
            &n * (&(rh_clock_upgrade_d C) / rh_digit_big_r s j)`,
  (REPEAT STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_clock_upgrade_batch])) THEN
  (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_clock_bits])) THEN
  (CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born])) THEN
  (ABBREV_TAC `J = rh_clock_bits_idx
     (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b)) n
     (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
     (erh_clock_upgrade_batch_p (Q:(A)erh_digit_prime_data) s
       (b:(A)erh_clock_upgrade_batch))`) THEN
  (SUBGOAL_THEN `FINITE (J:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_low_ok]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch)`;
                 `Tv:(real^2)view`; `f:idx->idx`;
                 `b':real`; `&n * (&1 / rh_digit_big_r s j)`; `(:A)`; `(:int)`]
        RH_BIRTH_NOMINAL_INTERVAL)) THEN
  (ASM_REWRITE_TAC[rh_birth_increment]) THEN
  (DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPECL [`kh:A ring`;
     `H:plane_price`]) (K ALL_TAC))) THEN
  (ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch)`;
                 `Tv:(real^2)view`;
                 `erh_clock_upgrade_batch_reads (Q:(A)erh_digit_prime_data) s n
                    (b:(A)erh_clock_upgrade_batch)`; `f:idx->idx`;
                 `b':real`; `&n * (&1 / rh_digit_big_r s j)`; `(:A)`; `(:int)`]
        RH_BIRTH_NOMINAL_INTERVAL_MORE)) THEN
  (ANTS_TAC THENL
   [ASM_SIMP_TAC[erh_clock_upgrade_batch_reads; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY] THEN
    SET_TAC[];
    ALL_TAC]) THEN
  (REWRITE_TAC[rh_birth_increment] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPECL
    [`integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`;
     `Jq:plane_price_int`]))) THEN
  (ASM_REWRITE_TAC[IN_REAL_INTERVAL]) THEN
  (SUBGOAL_THEN
   `rh_view_sup (erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch))
      (erh_clock_upgrade_batch_reads (Q:(A)erh_digit_prime_data) s n b) =
    erh_view_with_lows Q (erh_clock_upgrade_batch_start b)
      (J:idx->bool)
      (erh_clock_bits_low (erh_clock_upgrade_batch_bits b)) /\
    rh_view_sup Tv (rh_view_comap (rh_view_carrier Tv)
                     (erh_clock_upgrade_batch_reads Q s n b) f) =
    erh_view_with_lows Q Tv
      (J:idx->bool)
      (erh_clock_upgrade_batch_lows b f)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[erh_view_with_lows; erh_clock_upgrade_batch_reads];
      ASM_REWRITE_TAC[erh_clock_upgrade_batch_reads; erh_clock_upgrade_batch_lows] THEN
      MATCH_MP_TAC ERH_CLOCK_UPGRADE_FINISH_COMAP_READS THEN
      ASM_SMT_TAC[rh_birth_hom]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `rh_flex_price (kh:A ring) (rh_triv_av kh)
                  (H:plane_price) /\
                rh_flex_price (integer_mod_ring (erh_digit_prime_q
                  (Q:(A)erh_digit_prime_data)))
                  (rh_triv_av (integer_mod_ring (erh_digit_prime_q Q)))
                  (Jq:plane_price_int)` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_cold_price; rh_price]) THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_price_center (kh:A ring) (H:plane_price)
      (erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch)) =
    rh_price_center kh H (erh_clock_upgrade_batch_base b) +
    rh_price_center kh H (erh_clock_bits_fresh (erh_clock_upgrade_batch_bits b)) /\
    rh_price_center (integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data)))
      (Jq:plane_price_int)
      (erh_view_with_lows Q (erh_clock_upgrade_batch_start b)
        (J:idx->bool)
        (erh_clock_bits_low (erh_clock_upgrade_batch_bits b))) =
    rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
      (erh_clock_upgrade_batch_base b) +
    rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
      (erh_clock_bits_fresh_plus (erh_clock_upgrade_batch_bits b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_birth_state; erh_clock_upgrade_batch_start; RH_PRICE_CENTER_PROD];
    ALL_TAC]) THEN
  (REWRITE_TAC[erh_clock_upgrade_batch_lows; ERH_CHARGE_COMAP; ETA_AX] THEN
   DISCH_TAC) THEN
  ASM_SMT_TAC[RH_CLOCK_UPGRADE_BATCH_BUDGET]);;

(* ------------------------------------------------------------------------- *)
(* The finite upgrade from a batch, given the job theorem.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_UPGRADE_BATCH_FINISH = prove
 (`!(kh:A ring) Q sa s C n (b:(A)erh_clock_upgrade_batch) j Fp H Jq
    (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_batch kh Q s C n b kty bty (:A) (:int) /\
        erh_clock_job_conclusion kh (erh_clock_upgrade_batch_p Q s b) kty bty
          (:A) (:int) /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        j IN rh_digit s /\ ~rh_digit_low s j /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        (!i e. i < n /\ e IN rh_view_carrier (erh_clock_upgrade_batch_base b)
               ==> erh_width_le (ring_of_integers kh)
                     (erh_clock_upgrade_batch_o b i e)
                     (log(rh_digit_big_r s j) pow C)) /\
        rh_price_center kh H (erh_clock_upgrade_batch_base b) <=
        rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
          (erh_clock_upgrade_batch_base b) +
        &n * (&C / rh_digit_big_r s j) /\
        erh_saturation Q Jq C s j Fp (erh_clock_upgrade_batch_base b) n
          (erh_clock_upgrade_batch_o b)
        ==> erh_clock_upgrade_has_digit kh Q H Jq (rh_clock_upgrade_d C) s j
              Fp n kty bty`,
  ((REPEAT STRIP_TAC) THEN
  (MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `sa:num#real`;
   `s:rh_scale`; `C:num`; `n:num`;
   `b:(A)erh_clock_upgrade_batch`; `j:num`; `kty:K->bool`; `bty:B->bool`;
   `(:A)`; `(:int)`] ERH_CLOCK_UPGRADE_BATCH_CAN)) THEN
  (ASM_REWRITE_TAC[rh_birth_can]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x:idx->idx->num->A`))))) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born])) THEN
  (FIRST_X_ASSUM(MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`])) THEN
  (ASM_REWRITE_TAC[I_O_ID; RH_BIRTH_HOM_ID] THEN DISCH_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_clock_upgrade_batch])) THEN
  (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_clock_bits])) THEN
  (CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC) THEN
  (ABBREV_TAC `J = rh_clock_bits_idx
     (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b)) n
     (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
     (erh_clock_upgrade_batch_p (Q:(A)erh_digit_prime_data) s
       (b:(A)erh_clock_upgrade_batch))`) THEN
  (SUBGOAL_THEN `FINITE (J:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_low_ok]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> rh_clock_upgrade_batch_back f e IN
                        rh_view_carrier (erh_clock_upgrade_batch_base
                                           (b:(A)erh_clock_upgrade_batch))`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_upgrade_batch_back] THEN
    ASM_SMT_TAC[rh_birth_hom; erh_clock_upgrade_batch_start; RH_VIEW_REL_PROD;
      TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR];
    ALL_TAC])) THEN
  ((MP_TAC(ISPECL
   [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `sa:num#real`; `s:rh_scale`;
    `C:num`; `n:num`; `Tv:(real^2)view`;
    `J:idx->bool`;
    `erh_clock_upgrade_batch_lows (b:(A)erh_clock_upgrade_batch) f`;
    `\i e. erh_clock_upgrade_batch_o (b:(A)erh_clock_upgrade_batch) i
             (rh_clock_upgrade_batch_back f e)`;
    `erh_clock_upgrade_batch_sz (b:(A)erh_clock_upgrade_batch)`; `j:num`; `Fp:rh_profile`;
    `erh_resonance_seed_bank_pull (erh_clock_upgrade_batch_bank
      (b:(A)erh_clock_upgrade_batch))
       (rh_clock_upgrade_batch_back f)`;
    `\a jj e. (x:idx->idx->num->A) e a jj`; `H:plane_price`; `Jq:plane_price_int`;
    `kty:K->bool`; `bty:B->bool`] ERH_CLOCK_UPGRADE_MERGE)) THEN
  (REWRITE_TAC[]) THEN
  (SUBGOAL_THEN
   `(!S g. erh_resonance_seed_bank_big_w (erh_resonance_seed_bank_pull S g) =
           erh_resonance_seed_bank_big_w (S:(A)erh_resonance_seed_bank)) /\
    (!S g. erh_resonance_seed_bank_w (erh_resonance_seed_bank_pull S g) =
           \i j e. erh_resonance_seed_bank_w (S:(A)erh_resonance_seed_bank) i j (g e))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[erh_resonance_seed_bank_pull; erh_resonance_seed_bank_big_w;
                erh_resonance_seed_bank_w];
    ALL_TAC]) THEN
  (STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [rh_birth_state] (ASSUME
     `rh_birth_state (Tv:(real^2)view)`))) THEN
  (FIRST_ASSUM(LABEL_TAC "ble" o MATCH_MP ERH_CLOCK_UPGRADE_BATCH_BASE_LE))) THEN
  (SUBGOAL_THEN
   `erh_resonance_seed_bank_valid (kh:A ring) n
      (erh_resonance_seed_bank_pull (erh_clock_upgrade_batch_bank
        (b:(A)erh_clock_upgrade_batch))
         (rh_clock_upgrade_batch_back f))
      (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) (rh_primes_scale_m s) C Tv
      (\i e. erh_clock_upgrade_batch_o b i (rh_clock_upgrade_batch_back f e))
      (kty:K->bool) (bty:B->bool)`
  ASSUME_TAC THENL
   [((REWRITE_TAC[erh_resonance_seed_bank_valid]) THEN
    (SUBGOAL_THEN
     `erh_resonance_seed_bank_big_m
        (erh_resonance_seed_bank_pull (erh_clock_upgrade_batch_bank
          (b:(A)erh_clock_upgrade_batch))
           (rh_clock_upgrade_batch_back f)) =
      erh_resonance_seed_bank_big_m (erh_clock_upgrade_batch_bank b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[erh_resonance_seed_bank_pull; erh_resonance_seed_bank_big_m];
      ALL_TAC]) THEN
    (MATCH_MP_TAC ERH_RESONANCE_SEED_BANK_VALID_AT_PULL) THEN
    (EXISTS_TAC `erh_clock_upgrade_batch_base (b:(A)erh_clock_upgrade_batch)`) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[erh_resonance_seed_bank_valid]) THEN
      ASM_REWRITE_TAC[])) THEN
    ((CONJ_TAC THENL [ASM_SMT_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD]; ALL_TAC]) THEN
  (CONJ_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC]) THEN
  (USE_THEN "ble" MP_TAC THEN
   REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER] THEN
   MESON_TAC[]));
    ALL_TAC]) THEN
  ((RULE_ASSUM_TAC(REWRITE_RULE[ERH_CLOCK_UPGRADE_PACKET_P_FIELDS])) THEN
  (SUBGOAL_THEN
   `rh_view_le (rh_view_comap (rh_view_carrier Tv)
                  (erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch)) f)
               (rh_view_center Tv)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `erh_low_ok Tv n (J:idx->bool)
      (erh_clock_upgrade_batch_lows (b:(A)erh_clock_upgrade_batch) f)
      (&(rh_primes_scale_m s) * &(rh_primes_scale_b s) pow 10)
      (&(rh_primes_scale_m s) pow rh_clock_upgrade_d C)`
  ASSUME_TAC THENL
   [REWRITE_TAC[erh_clock_upgrade_batch_lows; rh_clock_upgrade_d] THEN
    MATCH_MP_TAC ERH_LOW_OK_PULL THEN
    EXISTS_TAC `erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch)` THEN
    ASM_SIMP_TAC[erh_clock_upgrade_batch_start; ETA_AX];
    ALL_TAC]) THEN
  (MP_TAC(SPEC_ALL ERH_CLOCK_UPGRADE_BATCH_BIRTH) THEN ASM_REWRITE_TAC[] THEN
   DISCH_TAC) THEN
  (SUBGOAL_THEN `~(erh_digit_prime_q (Q:(A)erh_digit_prime_data) = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_PRIME_Q; PRIME_IMP_NZ]; ALL_TAC])) THEN
  (SUBGOAL_THEN
   `erh_saturation (Q:(A)erh_digit_prime_data) Jq C s j Fp
      (erh_view_with_lows Q (erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch))
         (J:idx->bool)
         (erh_clock_bits_low (erh_clock_upgrade_batch_bits b)))
      n (\i e. erh_clock_upgrade_batch_o b i (ixfst e))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[erh_clock_upgrade_batch_start] THEN
    UNDISCH_TAC `erh_saturation (Q:(A)erh_digit_prime_data) Jq C s j Fp
                   (erh_clock_upgrade_batch_base (b:(A)erh_clock_upgrade_batch)) n
                   (erh_clock_upgrade_batch_o b)` THEN
    REWRITE_TAC[erh_saturation] THEN
    MATCH_MP_TAC(REAL_ARITH `y = x ==> a <= x ==> a <= y`) THEN
    MATCH_MP_TAC RH_COLD_PRICE_READ_COST_PROD_FST THEN ASM_SMT_TAC[rh_birth_state;
      RH_RESONANCE_LANE_GROUP; RH_RESONANCE_LANE_GROUP_FINITE; RH_RESONANCE_LANE_CODE_IN;
      RING_HOMOMORPHISM_IN_CARRIER; ERH_DIGIT_PRIME_RES_HOM; erh_width_le;
      IN_INTEGER_MOD_RING_CARRIER];
    ALL_TAC]) THEN
  ((SUBGOAL_THEN
   `rh_view_carrier (erh_clock_upgrade_batch_reads (Q:(A)erh_digit_prime_data) s n
                       (b:(A)erh_clock_upgrade_batch)) =
    rh_view_carrier (erh_clock_upgrade_batch_start b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[erh_clock_upgrade_batch_reads; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY] THEN
    SET_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch)`;
                 `Tv:(real^2)view`;
                 `erh_clock_upgrade_batch_reads (Q:(A)erh_digit_prime_data) s n
                    (b:(A)erh_clock_upgrade_batch)`; `f:idx->idx`;
                 `&n * (&1 / rh_digit_big_r s j)`; `(:A)`; `(:int)`]
        RH_BIRTH_BORN_MORE)) THEN
  (ASM_REWRITE_TAC[rh_birth_state_more] THEN DISCH_TAC) THEN
  (MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `Jq:plane_price_int`;
   `C:num`; `rh_clock_upgrade_d C`; `s:rh_scale`; `j:num`; `Fp:rh_profile`;
   `n:num`;
   `rh_view_sup (erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch))
      (erh_clock_upgrade_batch_reads (Q:(A)erh_digit_prime_data) s n b)`;
   `rh_view_sup Tv (rh_view_comap (rh_view_carrier Tv)
                     (erh_clock_upgrade_batch_reads (Q:(A)erh_digit_prime_data) s n
                        (b:(A)erh_clock_upgrade_batch)) f)`;
   `f:idx->idx`; `&n * (&1 / rh_digit_big_r s j)`;
   `\i e. erh_clock_upgrade_batch_o (b:(A)erh_clock_upgrade_batch) i (ixfst e)`;
   `(:A)`] ERH_SATURATION_PULL)) THEN
  (ASM_REWRITE_TAC[])) THEN
  ((SUBGOAL_THEN
   `rh_view_sup (erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch))
      (erh_clock_upgrade_batch_reads (Q:(A)erh_digit_prime_data) s n b) =
    erh_view_with_lows Q (erh_clock_upgrade_batch_start b)
      (J:idx->bool)
      (erh_clock_bits_low (erh_clock_upgrade_batch_bits b)) /\
    rh_view_sup Tv (rh_view_comap (rh_view_carrier Tv)
                     (erh_clock_upgrade_batch_reads Q s n b) f) =
    erh_view_with_lows Q Tv
      (J:idx->bool)
      (erh_clock_upgrade_batch_lows b f)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[erh_view_with_lows; erh_clock_upgrade_batch_reads];
      ASM_REWRITE_TAC[erh_clock_upgrade_batch_reads; erh_clock_upgrade_batch_lows] THEN
      MATCH_MP_TAC ERH_CLOCK_UPGRADE_FINISH_COMAP_READS THEN
      ASM_SMT_TAC[rh_birth_hom]];
    ALL_TAC]) THEN
  (ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`; `sa:num#real`;
                 `s:rh_scale`; `C:num`; `j:num`; `n:num`]
    RH_CLOCK_UPGRADE_BATCH_BUDGET) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[GSYM(REWRITE_CONV[rh_clock_upgrade_batch_back]
    `rh_clock_upgrade_batch_back f e`)])) THEN
  ((ANTS_TAC THENL
   [ASM_SMT_TAC[erh_clock_upgrade_batch_start; RH_VIEW_REL_PROD;
     TR_BASIC_IXPROD_FST_SND; erh_width_le];
    DISCH_TAC]) THEN
  (ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[erh_clock_upgrade_has_digit; erh_clock_upgrade_batch_lows; ERH_LOW_COMAP;
      erh_clock_upgrade_batch_start; RH_VIEW_REL_PROD; rh_birth_hom]])));;

let ERH_CLOCK_UPGRADE_HAS_DIGIT_MONO = prove
 (`!(kh:A ring) Q sa H Jq C C' s j Fp n (kty:K->bool) (bty:B->bool).
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_clock_upgrade_has_digit kh Q H Jq C s j Fp n kty bty /\ C <= C'
        ==> erh_clock_upgrade_has_digit kh Q H Jq C' s j Fp n kty bty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_clock_upgrade_has_digit] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`V:(real^2)view`; `J:idx->bool`;
                        `lows:idx->(A)erh_low`; `ob:num->idx->A`;
                        `z:num->idx->A`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ERH_FULL_DIGIT_MONO THEN
  MAP_EVERY EXISTS_TAC [`sa:num#real`; `C:num`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The digit theorem from high seeds.                                        *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_UPGRADE_DIGIT = prove
 (`!(kh:A ring) Q sa H Jq (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        erh_resonance_can_low_digit kh Q sa H Jq kty bty /\
        erh_resonance_can_seed kh Q sa H Jq kty bty
        ==> erh_has_digit_circuits kh Q sa H Jq kty bty`,
  (REPEAT STRIP_TAC) THEN
  (MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`]
     (ISPECL [`(:A)`; `(:A)`; `(:int)`] ERH_CLOCK_BITS_THM))) THEN
  (ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B1:num` (LABEL_TAC "bits"))) THEN
  (MP_TAC(SPEC `kh:A ring`
     (ISPECL [`(:A)`; `kty:K->bool`; `bty:B->bool`; `(:A)`; `(:int)`]
        ERH_CLOCK_JOB_THM))) THEN
  (ANTS_TAC THENL
    [ASM_SMT_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD];
     DISCH_THEN(X_CHOOSE_THEN `B2:num` (LABEL_TAC "jobs"))]) THEN
  (FIRST_X_ASSUM(X_CHOOSE_THEN `L:num` (LABEL_TAC "lo") o
     GEN_REWRITE_RULE I [erh_resonance_can_low_digit])) THEN
  (FIRST_X_ASSUM(X_CHOOSE_THEN `C:num` (LABEL_TAC "hi") o
    GEN_REWRITE_RULE I [erh_resonance_can_seed_at] o
    GEN_REWRITE_RULE I [erh_resonance_can_seed])) THEN
  (MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `sa:num#real`; `C:num`;
                 `MAX B1 B2`] ERH_CLOCK_UPGRADE_EVENTUALLY_SIZE) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sz")) THEN
  (REWRITE_TAC[erh_has_digit_circuits] THEN
   EXISTS_TAC `MAX L (rh_clock_upgrade_d C)`) THEN
  (REMOVE_THEN "lo" (fun lo -> REMOVE_THEN "hi" (fun hi -> REMOVE_THEN "sz" (fun sz ->
    MP_TAC(MATCH_MP RH_PRIMES_SCALE_LARGE_AND
      (CONJ lo (MATCH_MP RH_PRIMES_SCALE_LARGE_AND (CONJ hi sz)))))))) THEN
  (DISCH_THEN(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RH_PRIMES_SCALE_LARGE_MONO))) THEN
  (X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lo")
    (CONJUNCTS_THEN2 (LABEL_TAC "hi") (X_CHOOSE_THEN `B:num` STRIP_ASSUME_TAC)))) THEN
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  ASM_CASES_TAC `rh_digit_low s j` THENL
   [(REMOVE_THEN "lo" (MP_TAC o SPECL [`j:num`; `Fp:rh_profile`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
     X_GEN_TAC `n:num` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
     REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ERH_FULL_DIGIT_MONO THEN
     MAP_EVERY EXISTS_TAC [`sa:num#real`; `L:num`] THEN ASM_REWRITE_TAC[] THEN
     ARITH_TAC);
    (REMOVE_THEN "hi" (MP_TAC o SPECL [`j:num`; `Fp:rh_profile`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
     X_GEN_TAC `n:num` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
     REPEAT GEN_TAC THEN
     REWRITE_TAC[erh_resonance_is_seed_at] THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_TAC `S:(A)erh_resonance_seed_bank`))))))) THEN
    REWRITE_TAC[GSYM erh_clock_upgrade_has_digit] THEN
    MATCH_MP_TAC ERH_CLOCK_UPGRADE_HAS_DIGIT_MONO THEN
    MAP_EVERY EXISTS_TAC [`sa:num#real`; `rh_clock_upgrade_d C`] THEN
    ASM_REWRITE_TAC[ARITH_RULE `d <= MAX L d`] THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_resonance_seed_bank_valid_at])) THEN
     (REWRITE_TAC[erh_resonance_seed_bank] THEN STRIP_TAC) THEN
     (SUBGOAL_THEN
       `rh_clock_params (rh_clock_upgrade_size_params
           (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) s B
           (erh_resonance_seed_bank_big_m (S:(A)erh_resonance_seed_bank)))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[ERH_CLOCK_UPGRADE_SIZE_PARAMS];
        ALL_TAC]) THEN
     (REMOVE_THEN "bits" (MP_TAC o SPECL
       [`rh_clock_upgrade_size_params (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) s B
           (erh_resonance_seed_bank_big_m (S:(A)erh_resonance_seed_bank))`;
        `C:num`; `rh_primes_scale_b s`; `V:(real^2)view`; `n:num`;
        `erh_resonance_seed_bank_big_x (S:(A)erh_resonance_seed_bank)`;
        `erh_resonance_seed_bank_x (S:(A)erh_resonance_seed_bank)`;
        `erh_resonance_seed_bank_ux (S:(A)erh_resonance_seed_bank)`])) THEN
     ANTS_TAC THENL
      [ASM_SMT_TAC[rh_clock_upgrade_size_params; rh_clock_params_q; rh_clock_params_m;
         rh_clock_params_big_m; rh_clock_params_big_b; rh_clock_params_z;
         erh_clock_upgrade_size; RH_PRIMES_SCALE_B_LE_M; ERH_WIDTH_LE_MONO;
         rh_resonance_seed_bank_split_z];
       (DISCH_THEN(X_CHOOSE_TAC `bs:(A)erh_clock_bits`)) THEN
       (MATCH_MP_TAC ERH_CLOCK_UPGRADE_BATCH_FINISH THEN
        MAP_EVERY EXISTS_TAC
         [`sa:num#real`;
          `erh_clock_upgrade_batch_mk B V (S:(A)erh_resonance_seed_bank) ob bs`]) THEN
       (ASM_REWRITE_TAC[erh_clock_upgrade_batch; erh_clock_upgrade_batch_p;
          erh_clock_upgrade_batch_sz; erh_clock_upgrade_batch_base;
          erh_clock_upgrade_batch_bank; erh_clock_upgrade_batch_o;
          erh_clock_upgrade_batch_bits; rh_birth_state; erh_resonance_seed_bank_valid]) THEN
       (REMOVE_THEN "jobs" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[rh_clock_upgrade_size_params; rh_clock_params_big_b] THEN
        UNDISCH_TAC `MAX B1 B2 <= B` THEN ARITH_TAC)]]);;
