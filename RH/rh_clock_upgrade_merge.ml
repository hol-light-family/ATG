(* ========================================================================= *)
(* Merging the corrected packets into a full digit                           *)
(* (RH_CLOCK_UPGRADE_MERGE). The output is the scaled observable minus the   *)
(* scrambled sum of the packet corrections (the same label-dependent lane    *)
(* permutations as for the packets). Widths do not depend on the number of   *)
(* lanes; knowledge on the positive horizontal profile survives scrambling   *)
(* since the controlling permutations are held far away; corrected packets   *)
(* pass tag m near horizontal frequency 1, which absorbs the small shift of  *)
(* the control signal.                                                       *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_digit_circuit.ml and the conventions    *)
(* of RH/rh_comparison_gain.ml, RH/rh_clock_upgrade_packet.ml,               *)
(* RH/rh_resonance_seed_bank.ml).                                            *)
(*  - The full digit is rh_full_digit q kh H Jq (rh_clock_upgrade_d C) s j   *)
(*    Fp V J lows n out z (:K) (:B): the price H over the model kh:A ring of *)
(*    Q, Jq over the integers modulo q (J is the low index set J:I->bool),   *)
(*    the profile Fp, the observable out and the output z:num->idx->int; the *)
(*    digit is j IN rh_digit s.                                              *)
(*  - That Fp is an aperture profile is                                      *)
(*    rh_aperture_profile (rh_profile_fun Fp), the saturation is             *)
(*    rh_saturation, the bank is valid by rh_resonance_seed_bank_valid at    *)
(*    the phantom types K, B of the tag fields, and the corrections are      *)
(*    corr:idx->num->idx->int.                                               *)
(*  - The labels of V and the low indices are finite:                        *)
(*    FINITE (rh_view_carrier V) and FINITE J; R is rh_digit_big_r s j       *)
(*    (R >= 1, so that log is the plain log).                                *)
(*  - Lemmas: RH_CLOCK_UPGRADE_MERGE_TRICHOTOMY, _PASS_SCRAMBLE and          *)
(*    _KNOWS_SCRAMBLE.                                                       *)
(*  - The theorem does not assume that H and Jq are cold prices (no          *)
(*    condition of rh_full_digit needs it).                                  *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_clock_upgrade_packet.ml";;
needs "RH/rh_comparison_digit_circuit.ml";;
needs "Tensor/rh_price_view_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: the trichotomy of momentum sums, passes of scrambled    *)
(* signals and knowledge of scrambled signals.                               *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_UPGRADE_MERGE_INV_LT = prove
 (`!(p:num->num) n i. p permutes {j | j < n} /\ i < n ==> inverse p i < n`,
  ASM_SMT_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE]);;

let RH_CLOCK_UPGRADE_MERGE_CLOSED_COORD = prove
 (`!(g:momentum#momentum#momentum->momentum) u t.
        continuous_map
          (prod_topology rh_momentum_topology
             (prod_topology rh_momentum_topology rh_momentum_topology),
           rh_momentum_topology) g
        ==> closed_in
              (prod_topology rh_momentum_topology
                 (prod_topology rh_momentum_topology rh_momentum_topology))
              {v | lib_ereal_le t (rh_momentum_coord (g v) u)} /\
            closed_in
              (prod_topology rh_momentum_topology
                 (prod_topology rh_momentum_topology rh_momentum_topology))
              {v | lib_ereal_le (rh_momentum_coord (g v) u) t}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `continuous_map
      (prod_topology rh_momentum_topology
         (prod_topology rh_momentum_topology rh_momentum_topology),
       lib_ereal_topology)
      (\v. rh_momentum_coord ((g:momentum#momentum#momentum->momentum) v) u)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\v. rh_momentum_coord ((g:momentum#momentum#momentum->momentum) v) u) =
      (\P. rh_momentum_coord P u) o g`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_COMPOSE; RH_MOMENTUM_CONTINUOUS_COORD];
    ALL_TAC] THEN
  CONJ_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE)) THENL
   [DISCH_THEN(MP_TAC o SPEC `{s | lib_ereal_le t s}`);
    DISCH_THEN(MP_TAC o SPEC `{s | lib_ereal_le s t}`)] THEN
  REWRITE_TAC[LIB_EREAL_CLOSED_HALFLINES; RH_MOMENTUM_CUBE_TOPSPACE; IN_UNIV;
              IN_ELIM_THM]);;

let RH_CLOCK_UPGRADE_MERGE_TRICHOTOMY = prove
 (`!X Y Z.
        rh_momentum_sums_to X Y Z
        ==> (lib_ereal_le (lib_ereal(&1))
               (rh_momentum_coord X (&1000 % rh_axis)) \/
             lib_ereal_le (lib_ereal(&1))
               (rh_momentum_coord X (--(&1000) % rh_axis))) \/
            rh_momentum_clock_horiz Y \/
            (lib_ereal_le (rh_momentum_s Z) (lib_ereal(&99 / &100)) \/
             lib_ereal_le (lib_ereal(&101 / &100)) (rh_momentum_s Z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\X Y Z:momentum.
       (lib_ereal_le (lib_ereal(&1)) (rh_momentum_coord X (&1000 % rh_axis)) \/
        lib_ereal_le (lib_ereal(&1))
          (rh_momentum_coord X (--(&1000) % rh_axis))) \/
       rh_momentum_clock_horiz Y \/
       (lib_ereal_le (rh_momentum_s Z) (lib_ereal(&99 / &100)) \/
        lib_ereal_le (lib_ereal(&101 / &100)) (rh_momentum_s Z))`;
    `X:momentum`; `Y:momentum`; `Z:momentum`]
    RH_MOMENTUM_SUMS_TO_INDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[rh_momentum_clock_horiz; rh_momentum_s;
      SET_RULE `{v:A | (a v \/ b v) \/ (c v /\ d v) \/ (e v \/ f v)} = (({v | a v} UNION {v | b v})
      UNION ({v | c v} INTER {v | d v})) UNION ({v | e v} UNION {v | f v})`] THEN
    REPEAT(MATCH_MP_TAC CLOSED_IN_UNION THEN CONJ_TAC) THEN
    ASM_SMT_TAC[CLOSED_IN_INTER; RH_MOMENTUM_CUBE_PROJ; RH_CLOCK_UPGRADE_MERGE_CLOSED_COORD];
    REWRITE_TAC[RH_MOMENTUM_OF_COORD; RH_MOMENTUM_OF_S; rh_momentum_clock_horiz; LIB_EREAL_LE;
      DOT_LMUL; rh_axis; DOT_2; VECTOR_2; VECTOR_ADD_COMPONENT] THEN
    REAL_ARITH_TAC]);;

let RH_CLOCK_UPGRADE_MERGE_CC_POS = prove
 (`!q. rh_digit_prime q ==> &0 < rh_digit_prime_cc q`,
  SIMP_TAC[rh_digit_prime]);;

let RH_CLOCK_UPGRADE_MERGE_RED_NEG_SUM = prove
 (`!(R:A ring) red (s:C->bool) f.
        ring_homomorphism (integer_ring,R) red /\ FINITE s
        ==> red (--(isum s f)) = ring_neg R (ring_sum R s (\a. red (f a)))`,
  ASM_SMT_TAC[INTEGER_RING; INTEGER_RING_SUM; RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_SUM;
    o_DEF]);;

let RH_CLOCK_UPGRADE_MERGE_FAR_TAC u =
  EXISTS_TAC u THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`rh_view_center (V:(real^2)view)`; u; `pm:idx->num->num`;
       `\s:num->num. (red:int->K) (if jj = inverse s i then &1 else &0)`]
       RH_VIEW_HOLDS_MAP) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(CONJUNCT1(SPECL [`lib_ereal(&3 / &4)`; `lib_ereal(&1)`;
       mk_comb(mk_comb(`rh_momentum_coord`,`X:momentum`),u)]
       LIB_EREAL_LT_TRANS)) THEN
    ASM_REWRITE_TAC[LIB_EREAL_LT] THEN CONV_TAC REAL_RAT_REDUCE_CONV];;

let RH_CLOCK_UPGRADE_MERGE_PASS_PERM_MUL = prove
 (`!(k:K ring) m (A:B ring) alg spec (V:(real^2)view) red ph
    (pm:idx->num->num) i jj (y:idx->int) Z.
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        rh_view_holds (rh_view_center V) (&1000 % rh_axis) pm /\
        rh_view_holds (rh_view_center V) (--(&1000) % rh_axis) pm /\
        (!P. rh_momentum_clock_horiz P
             ==> rh_spectral_algebra_pass spec m (rh_core_test_eval red ph y) P) /\
        rh_momentum_s Z = lib_ereal(&1)
        ==> rh_spectral_algebra_pass spec m
              (rh_core_test_eval red ph
                 (\e. (if jj = inverse (pm e) i then &1 else &0) * y e)) Z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  ASM_SIMP_TAC[RH_CORE_TEST_EVAL_HOM; rh_spectral_algebra_pass] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `m:num`; `A:B ring`; `alg:K->B`;
    `spec:num->B->momentum->bool`; `m:num`;
    `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
       (\e. if jj = inverse ((pm:idx->num->num) e) i then &1 else &0)`;
    `rh_core_test_eval (red:int->K) (ph:(idx->K)->B) y`; `Z:momentum`]
    RH_SPECTRAL_ALGEBRA_SPEC_MUL) THEN
  ASM_SIMP_TAC[RH_CORE_TEST_EVAL_HOM] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:momentum` (X_CHOOSE_THEN `Y:momentum`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CLOCK_UPGRADE_MERGE_TRICHOTOMY) THEN
  ASM_SIMP_TAC[LIB_EREAL_LE] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  STRIP_TAC THENL
   [ALL_TAC; ALL_TAC;
    ASM_SMT_TAC[rh_spectral_algebra_pass]] THEN
  UNDISCH_TAC `(X:momentum) IN (spec:num->B->momentum->bool) m (rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
       (\e. if jj = inverse ((pm:idx->num->num) e) i then &1 else &0))` THEN
  REWRITE_TAC[GSYM rh_spectral_algebra_pass; rh_core_test_eval] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CORE_TEST_RED o CONJUNCT1 o
    GEN_REWRITE_RULE I [rh_core_test]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] o
    GEN_REWRITE_RULE I [rh_core_test_available]) THENL
   [RH_CLOCK_UPGRADE_MERGE_FAR_TAC `&1000 % rh_axis`;
    RH_CLOCK_UPGRADE_MERGE_FAR_TAC `--(&1000) % rh_axis`]);;

let RH_CLOCK_UPGRADE_MERGE_PASS_SCRAMBLE = prove
 (`!(k:K ring) m (A:B ring) alg spec (V:(real^2)view) red ph
    (pm:idx->num->num) (x:num->idx->int) n i Z.
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        rh_view_holds (rh_view_center V) (&1000 % rh_axis) pm /\
        rh_view_holds (rh_view_center V) (--(&1000) % rh_axis) pm /\
        (!e. e IN rh_view_carrier V ==> pm e permutes {j | j < n}) /\
        (!jj P. jj < n /\ rh_momentum_clock_horiz P
                ==> rh_spectral_algebra_pass spec m
                      (rh_core_test_eval red ph (x jj)) P) /\
        i < n /\ rh_momentum_s Z = lib_ereal(&1)
        ==> rh_spectral_algebra_pass spec m
              (rh_core_test_eval red ph (\e. rh_resonance_scramble pm x i e)) Z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (\e. rh_resonance_scramble (pm:idx->num->num) (x:num->idx->int) i e) =
    rh_core_test_eval red ph
      (\e. isum {jj | jj < n}
             (\jj. (if jj = inverse (pm e) i then &1 else &0) * x jj e))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_UPGRADE_PACKET_EVAL_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `A:B ring`; `alg:K->B`;
                          `rh_view_carrier (V:(real^2)view)`] THEN
    ASM_REWRITE_TAC[RH_RESONANCE_SCRAMBLE_APPLY] THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COND_RAND; COND_RATOR; INT_MUL_LID; INT_MUL_LZERO] THEN
    ASM_SMT_TAC[ISUM_DELTA; RH_CLOCK_UPGRADE_MERGE_INV_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_CLOCK_UPGRADE_PACKET_PASS_ISUM; FINITE_NUMSEG_LT; IN_ELIM_THM;
    RH_CLOCK_UPGRADE_MERGE_PASS_PERM_MUL; ETA_AX]);;

let RH_CLOCK_UPGRADE_MERGE_KNOWS_SCRAMBLE = prove
 (`!(U:(real^2)view) q (R:A ring) red (pm:idx->num->num) (x:num->idx->int)
    n i.
        ring_homomorphism (integer_ring,R) red /\ FINITE (ring_carrier R) /\
        rh_view_holds (rh_view_center U) (&1000 % rh_axis) pm /\
        (!e. e IN rh_view_carrier U ==> pm e permutes {j | j < n}) /\
        (!jj. jj < n
              ==> rh_view_knows U q (ring_additive_group R) (\e. red (x jj e))
                    (\P:real^2. max (P$1) (&0))) /\
        i < n
        ==> rh_view_knows U q (ring_additive_group R)
              (\e. red (rh_resonance_scramble pm x i e))
              (\P:real^2. max (P$1) (&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CORE_TEST_RED) THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC
   `\e. group_sum (ring_additive_group (R:A ring)) {jj | jj < n}
          (\jj. ring_mul R
                  (if jj = inverse ((pm:idx->num->num) e) i
                   then ring_1 R else ring_0 R)
                  ((red:int->A) ((x:num->idx->int) jj e)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_SUM THEN
    REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`\P:real^2. max ((&1000 % rh_axis) dot P) (&0)`;
      `\P:real^2. max (P$1) (&0)`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_OF_HOLDS_SINGLE THEN
      REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_0];
        MP_TAC(ISPECL [`rh_view_center (U:(real^2)view)`; `&1000 % rh_axis`;
           `pm:idx->num->num`;
           `\s:num->num. if jj = inverse s i then ring_1 (R:A ring)
                         else ring_0 R`] RH_VIEW_HOLDS_MAP) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[DOT_LMUL; rh_axis; DOT_2; VECTOR_2; VECTOR_ADD_COMPONENT] THEN
      REAL_ARITH_TAC];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RH_RESONANCE_SCRAMBLE_APPLY; COND_RAND; COND_RATOR;
      RING_MUL_LID; RING_MUL_LZERO; RING_SUM_DELTA; IN_ELIM_THM;
      RH_CLOCK_UPGRADE_MERGE_INV_LT]]);;

let RH_CLOCK_UPGRADE_MERGE = prove
 (`!q sa s C n (V:(real^2)view) (J:I->bool) (lows:I->rh_low) out sz j Fp
    bank (corr:idx->num->idx->int) (kh:A ring) H Jq
    (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        FINITE (rh_view_carrier V) /\ FINITE J /\
        rh_clock_upgrade_size q s C sz /\
        j IN rh_digit s /\ ~rh_digit_low s j /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        (!i e. i < n /\ e IN rh_view_carrier V
               ==> rh_width_le (out i e) (log(rh_digit_big_r s j) pow C)) /\
        rh_resonance_seed_bank_valid n bank q (rh_primes_scale_m s) C V out
          kty bty /\
        (!a jj. a IN rh_resonance_seed_bank_big_w bank /\ jj < n
                ==> rh_clock_upgrade_correct q s j sz V J lows
                      (rh_resonance_seed_bank_w bank a jj) (corr a jj) kty bty) /\
        rh_low_ok V n J lows
          (&(rh_primes_scale_m s) * &(rh_primes_scale_b s) pow 10)
          (&(rh_primes_scale_m s) pow (rh_clock_upgrade_d C)) /\
        rh_price_center kh H V + rh_charge q J lows <=
        rh_price_center (integer_mod_ring q) Jq (rh_view_with_lows q V J lows) +
        &n * (&(rh_clock_upgrade_d C) / rh_digit_big_r s j) /\
        rh_saturation q Jq (rh_clock_upgrade_d C) s j Fp
          (rh_view_with_lows q V J lows) n out
        ==> ?z. rh_full_digit q kh H Jq (rh_clock_upgrade_d C) s j Fp V J lows
                  n out z kty bty`,
(REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_resonance_seed_bank_valid]) THEN
  REWRITE_TAC[rh_resonance_seed_bank_valid_at; rh_resonance_seed_bank] THEN
  STRIP_TAC) THEN
(EXISTS_TAC `\i e. rh_digit_prime_beta q j * (out:num->idx->int) i e -
     isum (rh_resonance_seed_bank_big_w bank)
       (\a. rh_resonance_scramble (rh_resonance_seed_bank_perm bank a)
              ((corr:idx->num->idx->int) a) i e)` THEN
  ASM_REWRITE_TAC[rh_full_digit]) THEN
(SUBGOAL_THEN `&0 <= log(rh_digit_big_r s j) pow C` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE; RH_DIGIT_ONE_LE_LOG_BIG_R];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_DIGIT_PRIME) THEN
  REPEAT CONJ_TAC) THENL
[REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_MUL_LID] THEN
  MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
  EXISTS_TAC `max ((&j * rh_digit_prime_c q + rh_digit_prime_cc q) +
                   log(rh_digit_big_r s j) pow C)
                  (&j * rh_digit_prime_c q) + log(&2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_WIDTH_LE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_WIDTH_LE_MUL THEN ASM_SIMP_TAC[RH_DIGIT_PRIME_WIDTH_BETA];
      MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
      EXISTS_TAC `(&j * rh_digit_prime_c q - &sz) + &sz` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RH_WIDTH_LE_SUM_OF_CARD THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
          REWRITE_TAC[RH_RESONANCE_SCRAMBLE_APPLY] THEN
          FIRST_ASSUM(MP_TAC o SPECL
            [`a:idx`; `inverse (rh_resonance_seed_bank_perm bank a e) i`] o
            check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_upgrade_correct")) THEN
          ASM_SMT_TAC[RH_CLOCK_UPGRADE_MERGE_INV_LT; rh_clock_upgrade_correct];
          ASM_SMT_TAC[REAL_OF_NUM_POW; rh_clock_upgrade_size]];
        REAL_ARITH_TAC]];
    ASM_SMT_TAC[rh_clock_upgrade_size; RH_CLOCK_UPGRADE_MERGE_CC_POS]];
REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_tag_test]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_tag_test_good]) THEN
  SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (\e. rh_digit_prime_beta q j * (out:num->idx->int) i e -
           isum (rh_resonance_seed_bank_big_w bank)
             (\a. rh_resonance_scramble (rh_resonance_seed_bank_perm bank a)
                    ((corr:idx->num->idx->int) a) i e)) =
    rh_core_test_eval red ph
      (\e. isum (rh_resonance_seed_bank_big_w bank)
             (\a. rh_resonance_scramble (rh_resonance_seed_bank_perm bank a)
                    (\jj e. rh_digit_prime_beta q j *
                            rh_resonance_seed_bank_w bank a jj e -
                            corr a jj e) i e))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_UPGRADE_PACKET_EVAL_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `A:B ring`; `alg:K->B`;
                          `rh_view_carrier (V:(real^2)view)`] THEN
    ASM_SIMP_TAC[RH_RESONANCE_SCRAMBLE_APPLY; ISUM_SUB; ISUM_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_UPGRADE_PACKET_PASS_ISUM THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_primes_scale_m s`; `A:B ring`;
                        `alg:K->B`; `rh_view_carrier (V:(real^2)view)`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_CLOCK_UPGRADE_MERGE_PASS_SCRAMBLE THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `A:B ring`; `alg:K->B`;
                        `V:(real^2)view`; `n:num`] THEN
  ASM_SIMP_TAC[RH_MOMENTUM_OF_S] THEN
  MAP_EVERY X_GEN_TAC [`jj:num`; `Q:momentum`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:idx`; `jj:num`] o
    check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_upgrade_correct")) THEN
  ASM_SMT_TAC[rh_clock_upgrade_correct];
X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC
   `\e. group_inv (ring_additive_group (integer_mod_ring (q EXP rh_primes_scale_n s)))
          (group_sum (ring_additive_group (integer_mod_ring (q EXP rh_primes_scale_n s)))
             (rh_resonance_seed_bank_big_w bank)
             (\a. rh_digit_prime_red q (rh_primes_scale_n s)
                    (rh_resonance_scramble (rh_resonance_seed_bank_perm bank a)
                       ((corr:idx->num->idx->int) a) i e)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max (P$1) (&0)` THEN CONJ_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC `rh_aperture_profile (rh_profile_fun Fp)` THEN
      SIMP_TAC[rh_aperture_profile]] THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_NEG THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_SUM THEN
    ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_CLOCK_UPGRADE_MERGE_KNOWS_SCRAMBLE THEN
    EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; EXP_EQ_0; PRIME_IMP_NZ;
                 RH_VIEW_REL_WITH_LOWS] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_VIEW_HOLDS_MONO; RH_VIEW_CENTER_MONO; RH_VIEW_LE_WITH_LOWS];
      X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`a:idx`; `jj:num`] o
        check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_upgrade_correct")) THEN
      ASM_SMT_TAC[rh_clock_upgrade_correct]];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INT_ARITH `(b - t) - b:int = --t`; RING_ADDITIVE_GROUP;
      GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[RH_CLOCK_UPGRADE_MERGE_RED_NEG_SUM]]]);;
