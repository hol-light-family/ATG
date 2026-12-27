(* ========================================================================= *)
(* Merging the corrected packets into a full digit, for a general number     *)
(* field K (ERH_CLOCK_UPGRADE_MERGE). The output is the scaled observable    *)
(* minus the scrambled sum of the packet corrections (the same               *)
(* label-dependent lane permutations as for the packets). Widths do not      *)
(* depend on the number of lanes; knowledge on the positive horizontal       *)
(* profile survives scrambling since the controlling permutations are held   *)
(* far away; corrected packets pass tag m near horizontal frequency 1,       *)
(* which absorbs the small shift of the control signal. General version of   *)
(* RH/rh_clock_upgrade_merge.ml (K = Q).                                     *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_digit_circuit.ml,                             *)
(* RH/erh_clock_upgrade_packet.ml, RH/erh_resonance_seed_bank.ml).           *)
(*  - The number field K is kh:A ring, O_K is ring_of_integers kh; the       *)
(*    digit prime is Q:(A)erh_digit_prime_data with erh_digit_prime kh Q.    *)
(*  - The full digit is erh_full_digit kh Q H Jq (rh_clock_upgrade_d C) s j  *)
(*    Fp V J lows n out z (:K) (:B): the price H over kh, Jq over the        *)
(*    integers modulo q (J is the low index set J:I->bool), the profile Fp,  *)
(*    the observable out and the output z:num->idx->A; the digit is          *)
(*    j IN rh_digit s.                                                       *)
(*  - That Fp is an aperture profile is                                      *)
(*    rh_aperture_profile (rh_profile_fun Fp), the saturation is             *)
(*    erh_saturation, the bank is valid by erh_resonance_seed_bank_valid at  *)
(*    the phantom types K, B of the tag fields (it includes the typing of    *)
(*    the bank), and the corrections are corr:idx->num->idx->A.              *)
(*  - The labels of V and the low indices are finite:                        *)
(*    FINITE (rh_view_carrier V) and FINITE J; R is rh_digit_big_r s j       *)
(*    (R >= 1, so that log is the plain log); the width bound on O_K is      *)
(*    erh_width_le (ring_of_integers kh).                                    *)
(*  - Lemmas: ERH_CLOCK_UPGRADE_MERGE_SCRAMBLE_SUM (a scramble as a sum of   *)
(*    selected lanes), _PASS_PERM_MUL with the tactic                        *)
(*    ERH_CLOCK_UPGRADE_MERGE_FAR_TAC, _PASS_SCRAMBLE and _KNOWS_SCRAMBLE,   *)
(*    _SUB_SUM, _RED_NEG_SUM and _CC_POS. The K-independent                  *)
(*    RH_CLOCK_UPGRADE_MERGE_INV_LT and _TRICHOTOMY of                       *)
(*    RH/rh_clock_upgrade_merge.ml are reused.                               *)
(*  - The theorem does not assume that H and Jq are cold prices (no          *)
(*    condition of erh_full_digit needs it).                                 *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/erh_clock_upgrade_packet.ml";;
needs "RH/rh_clock_upgrade_merge.ml";;
needs "RH/erh_comparison_digit_circuit.ml";;
needs "Tensor/rh_price_view_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: scrambles as selector sums, passes and knowledge of      *)
(* scrambled signals, the residue of the negated sum.                        *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_UPGRADE_MERGE_SCRAMBLE_SUM = prove
 (`!(kh:A ring) (pm:idx->num->num) (x:num->idx->A) n i e.
        pm e permutes {j | j < n} /\ i < n /\
        (!jj. jj < n ==> x jj e IN ring_carrier(ring_of_integers kh))
        ==> rh_resonance_scramble pm x i e =
            ring_sum (ring_of_integers kh) {jj | jj < n}
              (\jj. ring_mul kh
                      (if jj = inverse (pm e) i then ring_1 kh else ring_0 kh)
                      (x jj e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_RESONANCE_SCRAMBLE_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (ring_of_integers (kh:A ring)) {jj | jj < n}
      (\jj. if jj = inverse ((pm:idx->num->num) e) i
            then (x:num->idx->A) (inverse (pm e) i) e
            else ring_0 (ring_of_integers kh))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RH_CLOCK_UPGRADE_MERGE_INV_LT];
    ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INTEGERS; RING_MUL_LID; RING_MUL_LZERO]]);;

let ERH_CLOCK_UPGRADE_MERGE_FAR_TAC u =
  EXISTS_TAC u THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `e:idx` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ERH_CLOCK_UPGRADE_PACKET_OK];
    MP_TAC(ISPECL [`rh_view_center (V:(real^2)view)`; u; `pm:idx->num->num`;
       `\s:num->num. (red:A->K)
          (if jj = inverse s i then ring_1 (kh:A ring) else ring_0 kh)`]
       RH_VIEW_HOLDS_MAP) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(CONJUNCT1(SPECL [`lib_ereal(&3 / &4)`; `lib_ereal(&1)`;
       mk_comb(mk_comb(`rh_momentum_coord`,`X:momentum`),u)]
       LIB_EREAL_LT_TRANS)) THEN
    ASM_REWRITE_TAC[LIB_EREAL_LT] THEN CONV_TAC REAL_RAT_REDUCE_CONV];;

let ERH_CLOCK_UPGRADE_MERGE_PASS_PERM_MUL = prove
 (`!(kh:A ring) (k:K ring) m (A:B ring) alg spec (V:(real^2)view) red ph
    (pm:idx->num->num) i jj (y:idx->A) Z.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        rh_view_holds (rh_view_center V) (&1000 % rh_axis) pm /\
        rh_view_holds (rh_view_center V) (--(&1000) % rh_axis) pm /\
        (!e. e IN rh_view_carrier V
             ==> y e IN ring_carrier(ring_of_integers kh)) /\
        (!P. rh_momentum_clock_horiz P
             ==> rh_spectral_algebra_pass spec m (erh_core_test_eval red ph y) P) /\
        rh_momentum_s Z = lib_ereal(&1)
        ==> rh_spectral_algebra_pass spec m
              (erh_core_test_eval red ph
                 (\e. ring_mul kh
                        (if jj = inverse (pm e) i then ring_1 kh else ring_0 kh)
                        (y e))) Z`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                 `rh_view_carrier (V:(real^2)view)`;
                 `red:A->K`; `ph:(idx->K)->B`] ERH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> (if jj = inverse ((pm:idx->num->num) e) i then ring_1 (kh:A ring)
             else ring_0 kh) IN ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_CLOCK_UPGRADE_PACKET_OK];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]) THEN
  (REWRITE_TAC[rh_spectral_algebra_pass] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `m:num`; `A:B ring`; `alg:K->B`;
    `spec:num->B->momentum->bool`; `m:num`;
    `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
       (\e. if jj = inverse ((pm:idx->num->num) e) i then ring_1 (kh:A ring)
            else ring_0 kh)`;
    `erh_core_test_eval (red:A->K) (ph:(idx->K)->B) y`; `Z:momentum`]
    RH_SPECTRAL_ALGEBRA_SPEC_MUL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:momentum` (X_CHOOSE_THEN `Y:momentum`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CLOCK_UPGRADE_MERGE_TRICHOTOMY) THEN
  ASM_REWRITE_TAC[LIB_EREAL_LE] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  STRIP_TAC THENL
   [ALL_TAC; ALL_TAC;
    ASM_SMT_TAC[rh_spectral_algebra_pass]] THEN
  UNDISCH_TAC `(X:momentum) IN (spec:num->B->momentum->bool) m
     (erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
       (\e. if jj = inverse ((pm:idx->num->num) e) i then ring_1 (kh:A ring)
            else ring_0 kh))` THEN
  REWRITE_TAC[GSYM rh_spectral_algebra_pass; erh_core_test_eval]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_CORE_TEST_RED o CONJUNCT1 o
    GEN_REWRITE_RULE I [erh_core_test]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] o
    GEN_REWRITE_RULE I [rh_core_test_available]) THENL
   [ERH_CLOCK_UPGRADE_MERGE_FAR_TAC `&1000 % rh_axis`;
    ERH_CLOCK_UPGRADE_MERGE_FAR_TAC `--(&1000) % rh_axis`]);;

let ERH_CLOCK_UPGRADE_MERGE_PASS_SCRAMBLE = prove
 (`!(kh:A ring) (k:K ring) m (A:B ring) alg spec (V:(real^2)view) red ph
    (pm:idx->num->num) (x:num->idx->A) n i Z.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        rh_view_holds (rh_view_center V) (&1000 % rh_axis) pm /\
        rh_view_holds (rh_view_center V) (--(&1000) % rh_axis) pm /\
        (!e. e IN rh_view_carrier V ==> pm e permutes {j | j < n}) /\
        (!jj e. jj < n /\ e IN rh_view_carrier V
                ==> x jj e IN ring_carrier(ring_of_integers kh)) /\
        (!jj P. jj < n /\ rh_momentum_clock_horiz P
                ==> rh_spectral_algebra_pass spec m
                      (erh_core_test_eval red ph (x jj)) P) /\
        i < n /\ rh_momentum_s Z = lib_ereal(&1)
        ==> rh_spectral_algebra_pass spec m
              (erh_core_test_eval red ph (\e. rh_resonance_scramble pm x i e)) Z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. rh_resonance_scramble (pm:idx->num->num) (x:num->idx->A) i e) =
    erh_core_test_eval red ph
      (\e. ring_sum (ring_of_integers (kh:A ring)) {jj | jj < n}
             (\jj. ring_mul kh
                     (if jj = inverse (pm e) i then ring_1 kh else ring_0 kh)
                     (x jj e)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_CLOCK_TAG_JOB_EVAL_CONG THEN
    MAP_EVERY EXISTS_TAC [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                          `rh_view_carrier (V:(real^2)view)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_CLOCK_UPGRADE_MERGE_SCRAMBLE_SUM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_RSUM THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`; `A:B ring`; `alg:K->B`;
                        `rh_view_carrier (V:(real^2)view)`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_CLOCK_UPGRADE_PACKET_OK];
    X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_CLOCK_UPGRADE_MERGE_PASS_PERM_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `A:B ring`; `alg:K->B`; `V:(real^2)view`] THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let ERH_CLOCK_UPGRADE_MERGE_KNOWS_SCRAMBLE = prove
 (`!(kh:A ring) (U:(real^2)view) q (R:B ring) red (pm:idx->num->num)
    (x:num->idx->A) n i.
        ring_homomorphism (ring_of_integers kh,R) red /\
        FINITE (ring_carrier R) /\
        rh_view_holds (rh_view_center U) (&1000 % rh_axis) pm /\
        (!e. e IN rh_view_carrier U ==> pm e permutes {j | j < n}) /\
        (!jj e. jj < n /\ e IN rh_view_carrier U
                ==> x jj e IN ring_carrier(ring_of_integers kh)) /\
        (!jj. jj < n
              ==> rh_view_knows U q (ring_additive_group R) (\e. red (x jj e))
                    (\P:real^2. max (P$1) (&0))) /\
        i < n
        ==> rh_view_knows U q (ring_additive_group R)
              (\e. red (rh_resonance_scramble pm x i e))
              (\P:real^2. max (P$1) (&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_CORE_TEST_RED) THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC
   `\e. group_sum (ring_additive_group (R:B ring)) {jj | jj < n}
          (\jj. ring_mul R
                  (if jj = inverse ((pm:idx->num->num) e) i
                   then ring_1 R else ring_0 R)
                  ((red:A->B) ((x:num->idx->A) jj e)))` THEN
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
       [ASM_SMT_TAC[RING_0; RING_1];
        MP_TAC(ISPECL [`rh_view_center (U:(real^2)view)`; `&1000 % rh_axis`;
           `pm:idx->num->num`;
           `\s:num->num. if jj = inverse s i then ring_1 (R:B ring)
                         else ring_0 R`] RH_VIEW_HOLDS_MAP) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[DOT_LMUL; rh_axis; DOT_2; VECTOR_2; VECTOR_ADD_COMPONENT] THEN
      REAL_ARITH_TAC];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RH_RESONANCE_SCRAMBLE_APPLY] THEN
    SUBGOAL_THEN `inverse ((pm:idx->num->num) e) i < n` ASSUME_TAC THENL
     [MATCH_MP_TAC RH_CLOCK_UPGRADE_MERGE_INV_LT THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (R:B ring) {jj | jj < n}
        (\jj. if jj = inverse ((pm:idx->num->num) e) i
              then (red:A->B) ((x:num->idx->A) (inverse (pm e) i) e)
              else ring_0 R)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]]]);;

let ERH_CLOCK_UPGRADE_MERGE_SUB_SUM = prove
 (`!(kh:A ring) (s:C->bool) b x y.
     FINITE s /\ b IN ring_carrier(ring_of_integers kh) /\
     (!a. a IN s ==> x a IN ring_carrier(ring_of_integers kh) /\
                     y a IN ring_carrier(ring_of_integers kh))
     ==> ring_sum (ring_of_integers kh) s
           (\a. ring_sub kh (ring_mul kh b (x a)) (y a)) =
         ring_sub kh (ring_mul kh b (ring_sum kh s x))
           (ring_sum (ring_of_integers kh) s y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (kh:A ring)`;
                 `\a:C. ring_mul (kh:A ring) b ((x:C->A) a)`; `y:C->A`;
                 `s:C->bool`] RING_SUM_SUB) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[ERH_CLOCK_UPGRADE_PACKET_OK]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (kh:A ring)`; `x:C->A`; `b:A`; `s:C->bool`]
    RING_SUM_LMUL) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS]);;

let ERH_CLOCK_UPGRADE_MERGE_RED_NEG_SUM = prove
 (`!(kh:A ring) (R:B ring) red (s:C->bool) X f.
     ring_homomorphism (ring_of_integers kh,R) red /\ FINITE s /\
     X IN ring_carrier(ring_of_integers kh) /\
     (!a. a IN s ==> f a IN ring_carrier(ring_of_integers kh))
     ==> red (ring_sub kh (ring_sub kh X (ring_sum (ring_of_integers kh) s f)) X) =
         ring_neg R (ring_sum R s (\a. red (f a)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (kh:A ring)`; `X:A`;
                 `ring_sum (ring_of_integers (kh:A ring)) s (f:C->A)`]
    (RING_RULE `!r:A ring x y. x IN ring_carrier r /\ y IN ring_carrier r
                 ==> ring_sub r (ring_sub r x y) x = ring_neg r y`)) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_SUM; o_DEF;
    RING_SUM]);;

let ERH_CLOCK_UPGRADE_MERGE_CC_POS = prove
 (`!(kh:A ring) Q. erh_digit_prime kh Q ==> &0 < erh_digit_prime_cc Q`,
  SIMP_TAC[erh_digit_prime]);;

let ERH_CLOCK_UPGRADE_MERGE = prove
 (`!(kh:A ring) Q sa s C n (V:(real^2)view) (J:I->bool) (lows:I->(A)erh_low)
    out sz j Fp bank (corr:idx->num->idx->A) H Jq (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        FINITE (rh_view_carrier V) /\ FINITE J /\
        erh_clock_upgrade_size kh Q s C sz /\
        j IN rh_digit s /\ ~rh_digit_low s j /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        (!i e. i < n /\ e IN rh_view_carrier V
               ==> erh_width_le (ring_of_integers kh) (out i e)
                     (log(rh_digit_big_r s j) pow C)) /\
        erh_resonance_seed_bank_valid kh n bank (erh_digit_prime_q Q)
          (rh_primes_scale_m s) C V out kty bty /\
        (!a jj. a IN erh_resonance_seed_bank_big_w bank /\ jj < n
                ==> erh_clock_upgrade_correct kh Q s j sz V J lows
                      (erh_resonance_seed_bank_w bank a jj) (corr a jj)
                      kty bty) /\
        erh_low_ok V n J lows
          (&(rh_primes_scale_m s) * &(rh_primes_scale_b s) pow 10)
          (&(rh_primes_scale_m s) pow (rh_clock_upgrade_d C)) /\
        rh_price_center kh H V + erh_charge Q J lows <=
        rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
          (erh_view_with_lows Q V J lows) +
        &n * (&(rh_clock_upgrade_d C) / rh_digit_big_r s j) /\
        erh_saturation Q Jq (rh_clock_upgrade_d C) s j Fp
          (erh_view_with_lows Q V J lows) n out
        ==> ?z. erh_full_digit kh Q H Jq (rh_clock_upgrade_d C) s j Fp V J lows
                  n out z kty bty`,
  ((REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_resonance_seed_bank_valid]) THEN
  REWRITE_TAC[erh_resonance_seed_bank_valid_at; erh_resonance_seed_bank] THEN
  STRIP_TAC) THEN
  (EXISTS_TAC
    `\i e. ring_sub (kh:A ring)
             (ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
                ((out:num->idx->A) i e))
             (ring_sum (ring_of_integers kh) (erh_resonance_seed_bank_big_w
               (bank:(A)erh_resonance_seed_bank))
                (\a. rh_resonance_scramble (erh_resonance_seed_bank_perm bank a)
                       ((corr:idx->num->idx->A) a) i e))` THEN
  ASM_REWRITE_TAC[erh_full_digit]) THEN
  (SUBGOAL_THEN `&0 <= log(rh_digit_big_r s j) pow C` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE; RH_DIGIT_ONE_LE_LOG_BIG_R];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `prime (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) /\
     (!N. ring_homomorphism
            (ring_of_integers (kh:A ring),integer_mod_ring (erh_digit_prime_q Q EXP N))
            (erh_digit_prime_red Q N)) /\
     erh_digit_prime_beta Q j IN ring_carrier(ring_of_integers kh)`
   STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_PRIME_Q; ERH_DIGIT_PRIME_RED_HOM;
                  ERH_DIGIT_PRIME_BETA_IN]; ALL_TAC]) THEN
  (SUBGOAL_THEN
    `!a jj e. a IN erh_resonance_seed_bank_big_w (bank:(A)erh_resonance_seed_bank) /\ jj
      < n /\
              e IN rh_view_carrier (V:(real^2)view)
              ==> (corr:idx->num->idx->A) a jj e IN ring_carrier(ring_of_integers kh)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`a:idx`; `jj:num`] o
      check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_clock_upgrade_correct")) THEN
    ASM_SMT_TAC[erh_clock_upgrade_correct; erh_width_le];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
    `!a i e. a IN erh_resonance_seed_bank_big_w (bank:(A)erh_resonance_seed_bank) /\ i <
      n /\
             e IN rh_view_carrier (V:(real^2)view)
             ==> inverse (erh_resonance_seed_bank_perm bank a e) i < n`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_UPGRADE_MERGE_INV_LT];
    ALL_TAC]) THEN
  REPEAT CONJ_TAC) THENL
  [(REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_MUL_LID] THEN
  MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
  EXISTS_TAC `max ((&j * erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q) +
                   log(rh_digit_big_r s j) pow C)
                  (&j * erh_digit_prime_c kh Q) + log(&2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
      (ISPEC `ring_of_integers (kh:A ring)` ERH_WIDTH_LE_SUB)) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS; ERH_WIDTH_LE_MUL; ERH_DIGIT_PRIME_WIDTH_BETA];
      MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
      EXISTS_TAC `(&j * erh_digit_prime_c (kh:A ring) Q - &sz) + &sz` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ERH_WIDTH_LE_SUM_OF_CARD THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
          REWRITE_TAC[RH_RESONANCE_SCRAMBLE_APPLY] THEN
          FIRST_ASSUM(MP_TAC o SPECL
            [`a:idx`;
             `inverse (erh_resonance_seed_bank_perm (bank:(A)erh_resonance_seed_bank) a
               e) i`] o
            check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_clock_upgrade_correct")) THEN
          ASM_SMT_TAC[erh_clock_upgrade_correct];
          ASM_SMT_TAC[REAL_OF_NUM_POW; erh_clock_upgrade_size]];
        REAL_ARITH_TAC]];
    ASM_SMT_TAC[erh_clock_upgrade_size; ERH_CLOCK_UPGRADE_MERGE_CC_POS]]);
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `e:idx`] o check (fun th ->
    is_forall(concl th) &&
    RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_width_le" th &&
    RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_digit_big_r" th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[erh_width_le]]);
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_tag_test]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_tag_test_good]) THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_sub (kh:A ring)
             (ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
                ((out:num->idx->A) i e))
             (ring_sum (ring_of_integers kh)
                (erh_resonance_seed_bank_big_w (bank:(A)erh_resonance_seed_bank))
                (\a. rh_resonance_scramble (erh_resonance_seed_bank_perm bank a)
                       ((corr:idx->num->idx->A) a) i e))) =
    erh_core_test_eval red ph
      (\e. ring_sum (ring_of_integers kh) (erh_resonance_seed_bank_big_w bank)
             (\a. rh_resonance_scramble (erh_resonance_seed_bank_perm bank a)
                    (\jj e. ring_sub kh
                              (ring_mul kh (erh_digit_prime_beta Q j)
                                 (erh_resonance_seed_bank_w bank a jj e))
                              (corr a jj e)) i e))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_CLOCK_TAG_JOB_EVAL_CONG THEN
    MAP_EVERY EXISTS_TAC [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                          `rh_view_carrier (V:(real^2)view)`] THEN
    ASM_SIMP_TAC[RH_RESONANCE_SCRAMBLE_APPLY; ERH_CLOCK_UPGRADE_MERGE_SUB_SUM];
    ALL_TAC]) THEN
   (MATCH_MP_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_RSUM THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_primes_scale_m s`; `A:B ring`;
                        `alg:K->B`; `rh_view_carrier (V:(real^2)view)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_SCRAMBLE_APPLY; ERH_CLOCK_UPGRADE_PACKET_OK];
    X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_CLOCK_UPGRADE_MERGE_PASS_SCRAMBLE THEN
    MAP_EVERY EXISTS_TAC [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                          `V:(real^2)view`; `n:num`] THEN
    ASM_SIMP_TAC[RH_MOMENTUM_OF_S] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_CLOCK_UPGRADE_PACKET_OK];
      MAP_EVERY X_GEN_TAC [`jj:num`; `PP:momentum`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`a:idx`; `jj:num`] o
        check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_clock_upgrade_correct")) THEN
      ASM_SMT_TAC[erh_clock_upgrade_correct]]]);
   (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC
   `\e. group_inv (ring_additive_group (integer_mod_ring
                     (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP
                       rh_primes_scale_n s)))
          (group_sum (ring_additive_group (integer_mod_ring
                        (erh_digit_prime_q Q EXP rh_primes_scale_n s)))
             (erh_resonance_seed_bank_big_w (bank:(A)erh_resonance_seed_bank))
             (\a. erh_digit_prime_red Q (rh_primes_scale_n s)
                    (rh_resonance_scramble (erh_resonance_seed_bank_perm bank a)
                       ((corr:idx->num->idx->A) a) i e)))` THEN
  CONJ_TAC) THENL
   [(MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max (P$1) (&0)` THEN CONJ_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC `rh_aperture_profile (rh_profile_fun Fp)` THEN
      SIMP_TAC[rh_aperture_profile]] THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_NEG THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_SUM THEN
    ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_CLOCK_UPGRADE_MERGE_KNOWS_SCRAMBLE THEN
    MAP_EVERY EXISTS_TAC [`kh:A ring`; `n:num`] THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; EXP_EQ_0; PRIME_IMP_NZ;
                 ERH_VIEW_REL_WITH_LOWS]) THEN
    (CONJ_TAC THENL
     [ASM_SMT_TAC[RH_VIEW_HOLDS_MONO; RH_VIEW_CENTER_MONO; ERH_VIEW_LE_WITH_LOWS];
      X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`a:idx`; `jj:num`] o
        check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_clock_upgrade_correct")) THEN
      ASM_SMT_TAC[erh_clock_upgrade_correct]]);
    (X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN `e IN rh_view_carrier (V:(real^2)view)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_VIEW_REL_WITH_LOWS];
    ALL_TAC] THEN
  SIMP_TAC[RING_ADDITIVE_GROUP; GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  CONV_TAC SYM_CONV) THEN
    (MATCH_MP_TAC(ISPECL
     [`kh:A ring`;
      `integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP
                         rh_primes_scale_n s)`;
      `erh_digit_prime_red (Q:(A)erh_digit_prime_data) (rh_primes_scale_n s)`]
     ERH_CLOCK_UPGRADE_MERGE_RED_NEG_SUM) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_CLOCK_UPGRADE_PACKET_OK; erh_width_le];
    ASM_SMT_TAC[RH_RESONANCE_SCRAMBLE_APPLY]])]]);;
