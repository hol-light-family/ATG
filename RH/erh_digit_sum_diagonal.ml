(* ========================================================================= *)
(* Initializing with output labels, for a general number field K. The        *)
(* outputs concatenate two blocks of fresh digits (rep m of the first m      *)
(* digits plus beta m times rep (extra m) of a box of extra m further        *)
(* digits, in O_K), held as a pair at each anchor of the read frame; the     *)
(* initial ledger reads the first block, priced directly on this diagonal.   *)
(* General version of RH/rh_digit_sum_diagonal.ml.                           *)
(*                                                                           *)
(*   ERH_DIGIT_SUM_ATTAINABLE_INITIAL   the invariant is attainable at the   *)
(*                                      depth rh_primes_scale_m s            *)
(*                                                                           *)
(* Encoding (RH/erh_digit_sum_invariant.ml): the finite read law is no       *)
(* hypothesis: the proofs cite its conjuncts RH_COLD_PRICE_READ_COST_DIAG,   *)
(* _READ_COST_PROD_FST (RH/rh_read_cost_bounds.ml) at the type int, for the  *)
(* field integer_mod_ring q of the price Jq that is read; the typing of the  *)
(* parameters is explicit (erh_digit_prime kh Q, which includes              *)
(* number_field kh, rh_primes_scale q sa s for q = erh_digit_prime_q Q,      *)
(* the cold prices, rh_read_frame r); the fitting conditions are             *)
(* erh_digit_sum_fits kh Q D s and that the frame is good is                 *)
(* rh_read_frame_good r. rep, beta and extra are erh_digit_prime_rep Q,      *)
(* erh_digit_prime_beta Q and rh_digit_sum_extra.                            *)
(* Internal definition: erh_digit_sum_diagonal_out kh Q m n (the output      *)
(* at the lane i and the label t: rep m of the letter i of ixfst t plus      *)
(* beta m times rep (extra m) of the letter i of ixsnd t; the labels t are   *)
(* the pairs of mirror words). Internal lemmas:                              *)
(* ERH_DIGIT_SUM_DIAGONAL_O_CLOSED, _MOD_CARRIER, _OUT_IN, _RED_OUT,         *)
(* _OUT_INJ, _OUT_WIDTH, _TUPLE_INJ, _FINAL, _READ, _TAG. The                *)
(* lemmas of RH/rh_digit_sum_diagonal.ml that do not depend on K are used    *)
(* as well (RH_DIGIT_SUM_DIAGONAL_CENTER, _DIGIT_LT, _HULL_INSERT,           *)
(* _READ_COST_CONGR, _REL, _SPAN_MASS, _WORDS, _WORD_EQ).                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_digit_sum_invariant.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/erh_primes_digit_residue.ml";;
needs "RH/rh_price_geometry_width.ml";;
needs "RH/rh_digit_sum_diagonal.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_DIGIT_SUM_DIAGONAL_O_CLOSED = prove
 (`!(kh:A ring) x y.
        x IN ring_carrier(ring_of_integers kh) /\
        y IN ring_carrier(ring_of_integers kh)
        ==> ring_add kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_mul kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_sub kh x y IN ring_carrier(ring_of_integers kh) /\
            x IN ring_carrier kh`,
  ASM_SMT_TAC[RING_ADD; RING_MUL; RING_SUB; RING_OF_INTEGERS; RING_OF_INTEGERS_SUBSET]);;

let erh_digit_sum_diagonal_out = new_definition
 `erh_digit_sum_diagonal_out (kh:A ring) (Q:(A)erh_digit_prime_data)
                             (m:num) (n:num) =
    \(i:num) (t:idx).
      ring_add kh
        (erh_digit_prime_rep Q m (&(rh_reflection_mirror_word_of n (ixfst t) i)))
        (ring_mul kh (erh_digit_prime_beta Q m)
           (erh_digit_prime_rep Q (rh_digit_sum_extra m)
              (&(rh_reflection_mirror_word_of n (ixsnd t) i))))`;;

let ERH_DIGIT_SUM_DIAGONAL_MOD_CARRIER = prove
 (`!M (d:num). d < M ==> (&d:int) IN ring_carrier(integer_mod_ring M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0 < M` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM; INT_POS; INT_OF_NUM_LT]);;

let ERH_DIGIT_SUM_DIAGONAL_OUT_IN = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) m ex (d1:num) d2.
        erh_digit_prime kh Q /\ d1 < erh_digit_prime_q Q EXP m /\
        d2 < erh_digit_prime_q Q EXP ex
        ==> erh_digit_prime_rep Q m (&d1) IN ring_carrier(ring_of_integers kh) /\
            erh_digit_prime_rep Q ex (&d2) IN ring_carrier(ring_of_integers kh) /\
            erh_digit_prime_beta Q m IN ring_carrier(ring_of_integers kh) /\
            ring_add kh (erh_digit_prime_rep Q m (&d1))
              (ring_mul kh (erh_digit_prime_beta Q m)
                 (erh_digit_prime_rep Q ex (&d2))) IN
            ring_carrier(ring_of_integers kh)`,
  ASM_SMT_TAC[ERH_DIGIT_PRIME_REP_IN; ERH_DIGIT_SUM_DIAGONAL_MOD_CARRIER; ERH_DIGIT_PRIME_BETA_IN;
    ERH_DIGIT_SUM_DIAGONAL_O_CLOSED]);;

let ERH_DIGIT_SUM_DIAGONAL_RED_OUT = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) m ex (d1:num) d2.
        erh_digit_prime kh Q /\ d1 < erh_digit_prime_q Q EXP m /\
        d2 < erh_digit_prime_q Q EXP ex
        ==> erh_digit_prime_red Q m
              (ring_add kh (erh_digit_prime_rep Q m (&d1))
                 (ring_mul kh (erh_digit_prime_beta Q m)
                    (erh_digit_prime_rep Q ex (&d2)))) = &d1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `m:num` o MATCH_MP ERH_DIGIT_PRIME_RED_HOM) THEN
  REWRITE_TAC[ring_homomorphism; RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ERH_DIGIT_SUM_DIAGONAL_O_CLOSED; ERH_DIGIT_PRIME_RED_REP;
    ERH_DIGIT_SUM_DIAGONAL_MOD_CARRIER; ERH_DIGIT_PRIME_RED_BETA; INTEGER_MOD_RING_CLAUSES;
    INT_MUL_LZERO; INT_REM_ZERO; INT_ADD_RID; INT_REM_LT; INT_POS; INT_OF_NUM_LT;
      ERH_DIGIT_SUM_DIAGONAL_OUT_IN]);;

let ERH_DIGIT_SUM_DIAGONAL_OUT_INJ = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) m ex (d1:num) d2 d1' d2'.
        erh_digit_prime kh Q /\
        d1 < erh_digit_prime_q Q EXP m /\ d2 < erh_digit_prime_q Q EXP ex /\
        d1' < erh_digit_prime_q Q EXP m /\ d2' < erh_digit_prime_q Q EXP ex /\
        ring_add kh (erh_digit_prime_rep Q m (&d1))
          (ring_mul kh (erh_digit_prime_beta Q m)
             (erh_digit_prime_rep Q ex (&d2))) =
        ring_add kh (erh_digit_prime_rep Q m (&d1'))
          (ring_mul kh (erh_digit_prime_beta Q m)
             (erh_digit_prime_rep Q ex (&d2')))
        ==> d1 = d1' /\ d2 = d2'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `d1 = (d1':num)` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_SUM_DIAGONAL_RED_OUT];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `m:num`;
                `ex:num`; `d1':num`; `d2:num`]
    ERH_DIGIT_SUM_DIAGONAL_OUT_IN) THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `m:num`;
                `ex:num`; `d1':num`; `d2':num`]
    ERH_DIGIT_SUM_DIAGONAL_OUT_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `erh_digit_prime_rep Q ex (&d2) =
    erh_digit_prime_rep (Q:(A)erh_digit_prime_data) ex (&d2':int)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`kh:A ring`; `erh_digit_prime_beta (Q:(A)erh_digit_prime_data) m`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ERH_DIGIT_SUM_DIAGONAL_O_CLOSED;
      ERH_DIGIT_PRIME_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ERH_DIGIT_PRIME_BETA_NE_ZERO]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_ADD_LCANCEL; ERH_DIGIT_SUM_DIAGONAL_O_CLOSED];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_DIGIT_PRIME_RED_REP; ERH_DIGIT_SUM_DIAGONAL_MOD_CARRIER]);;

let ERH_DIGIT_SUM_DIAGONAL_OUT_WIDTH = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) m (d1:num) d2.
        erh_digit_prime kh Q /\ d1 < erh_digit_prime_q Q EXP m /\
        d2 < erh_digit_prime_q Q EXP (rh_digit_sum_extra m)
        ==> erh_width_le (ring_of_integers kh)
              (ring_add kh (erh_digit_prime_rep Q m (&d1))
                 (ring_mul kh (erh_digit_prime_beta Q m)
                    (erh_digit_prime_rep Q (rh_digit_sum_extra m) (&d2))))
              (erh_digit_sum_output_width kh Q m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_DIGIT_PRIME_C_POS) THEN
  SUBGOAL_THEN
   `erh_width_le (ring_of_integers kh)
      (erh_digit_prime_rep (Q:(A)erh_digit_prime_data) m (&d1))
      (&m * erh_digit_prime_c kh Q + erh_digit_prime_cc Q)`
  (LABEL_TAC "w1") THENL
   [ASM_SIMP_TAC[ERH_DIGIT_PRIME_WIDTH_REP; ERH_DIGIT_SUM_DIAGONAL_MOD_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_width_le (ring_of_integers kh)
      (erh_digit_prime_rep (Q:(A)erh_digit_prime_data) (rh_digit_sum_extra m)
         (&d2))
      (&(rh_digit_sum_extra m) * erh_digit_prime_c kh Q +
       erh_digit_prime_cc Q)`
  (LABEL_TAC "w2") THENL
   [ASM_SIMP_TAC[ERH_DIGIT_PRIME_WIDTH_REP; ERH_DIGIT_SUM_DIAGONAL_MOD_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_width_le (ring_of_integers kh)
      (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) m)
      (&m * erh_digit_prime_c kh Q + erh_digit_prime_cc Q)`
  (LABEL_TAC "wb") THENL
   [MATCH_MP_TAC ERH_DIGIT_PRIME_WIDTH_BETA THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "wb" (fun wb -> USE_THEN "w2" (fun w2 -> USE_THEN "w1" (fun w1 ->
    MP_TAC(MATCH_MP ERH_WIDTH_LE_ADD
      (CONJ w1 (MATCH_MP ERH_WIDTH_LE_MUL (CONJ wb w2))))))) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; erh_digit_sum_output_width;
    REAL_LE_MUL; erh_digit_prime]);;

let ERH_DIGIT_SUM_DIAGONAL_TUPLE_INJ = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) m n x y.
        erh_digit_prime kh Q /\
        x IN ixprod
               (rh_reflection_mirror_words (erh_digit_prime_q Q EXP m) n)
               (rh_reflection_mirror_words
                  (erh_digit_prime_q Q EXP rh_digit_sum_extra m) n) /\
        y IN ixprod
               (rh_reflection_mirror_words (erh_digit_prime_q Q EXP m) n)
               (rh_reflection_mirror_words
                  (erh_digit_prime_q Q EXP rh_digit_sum_extra m) n) /\
        (!i. i < n
             ==> erh_digit_sum_diagonal_out kh Q m n i x =
                 erh_digit_sum_diagonal_out kh Q m n i y)
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> rh_reflection_mirror_word_of n (ixfst x) i =
            rh_reflection_mirror_word_of n (ixfst y) i /\
            rh_reflection_mirror_word_of n (ixsnd x) i =
            rh_reflection_mirror_word_of n (ixsnd y) i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_DIGIT_SUM_DIAGONAL_OUT_INJ THEN
    MAP_EVERY EXISTS_TAC [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `m:num`;
                          `rh_digit_sum_extra m`] THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_DIAGONAL_DIGIT_LT; TR_BASIC_IXPROD_FST_SND] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[erh_digit_sum_diagonal_out];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_DIGIT_SUM_DIAGONAL_WORD_EQ; TR_BASIC_IXPROD_FST_SND]);;

let ERH_DIGIT_SUM_DIAGONAL_FINAL = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) m n (A:real^2->bool)
    (lows:idx->(A)erh_low).
        erh_digit_prime kh Q /\ FINITE A
        ==> erh_view_with_final Q
              (rh_view_prod
                 (rh_view_copies
                    (rh_reflection_mirror_words (erh_digit_prime_q Q EXP m) n)
                    A (\e. e))
                 (rh_view_copies
                    (rh_reflection_mirror_words
                       (erh_digit_prime_q Q EXP rh_digit_sum_extra m) n)
                    A (\e. e)))
              {} lows n (erh_digit_sum_diagonal_out kh Q m n) =
            rh_view_prod
              (rh_view_copies
                 (rh_reflection_mirror_words (erh_digit_prime_q Q EXP m) n)
                 (rh_final_site INSERT A) (\e. e))
              (rh_view_copies
                 (rh_reflection_mirror_words
                    (erh_digit_prime_q Q EXP rh_digit_sum_extra m) n)
                 (rh_final_site INSERT A) (\e. e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_VIEW_EXT] THEN
  MAP_EVERY X_GEN_TAC [`u:real^2`; `x:idx`; `y:idx`] THEN
  ASM_SIMP_TAC[erh_view_with_final; RH_VIEW_REL_SUP; ERH_VIEW_REL_WITH_LOWS; FINITE_EMPTY;
    NOT_IN_EMPTY; RH_DIGIT_SUM_DIAGONAL_REL; FINITE_INSERT; RH_VIEW_REL_COPY; IN_INSERT] THEN
  ASM_SMT_TAC[ERH_DIGIT_SUM_DIAGONAL_TUPLE_INJ]);;

let ERH_DIGIT_SUM_DIAGONAL_READ = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Jq m n (A:real^2->bool) f.
        erh_digit_prime kh Q /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        FINITE A
        ==> rh_cold_price_read_cost (integer_mod_ring (erh_digit_prime_q Q)) Jq
              (rh_resonance_lane_group (erh_digit_prime_q Q EXP m) n)
              (rh_view_prod
                 (rh_view_copies
                    (rh_reflection_mirror_words (erh_digit_prime_q Q EXP m) n)
                    A (\e. e))
                 (rh_view_copies
                    (rh_reflection_mirror_words
                       (erh_digit_prime_q Q EXP rh_digit_sum_extra m) n)
                    A (\e. e)))
              (erh_digit_sum_residue Q m n
                 (erh_digit_sum_diagonal_out kh Q m n))
              f =
            &n * (&m * log(&(erh_digit_prime_q Q))) *
            (rh_profile_mass (rh_profile_sup f (rh_profile_span A)) -
             rh_profile_mass (rh_profile_span A))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`; `m:num`;
                `n:num`] RH_DIGIT_SUM_DIAGONAL_WORDS) THEN
  MP_TAC(SPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                `rh_digit_sum_extra m`; `n:num`] RH_DIGIT_SUM_DIAGONAL_WORDS) THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `rh_cold_price_read_cost
      (integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))) Jq
      (rh_resonance_lane_group (erh_digit_prime_q Q EXP m) n)
      (rh_view_prod
         (rh_view_copies
            (rh_reflection_mirror_words (erh_digit_prime_q Q EXP m) n)
            A (\e. e))
         (rh_view_copies
            (rh_reflection_mirror_words
               (erh_digit_prime_q Q EXP rh_digit_sum_extra m) n)
            A (\e. e)))
      (\a. (\e:idx. e) (ixfst a)) f` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_DIGIT_SUM_DIAGONAL_READ_COST_CONGR THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_DIAGONAL_REL] THEN
    X_GEN_TAC `t:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
    ASM_SIMP_TAC[erh_digit_sum_residue; rh_resonance_lane_code; RH_RESONANCE_LANE_WORD_EQ] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[erh_digit_sum_diagonal_out] THEN
    ASM_SMT_TAC[ERH_DIGIT_SUM_DIAGONAL_RED_OUT; RH_DIGIT_SUM_DIAGONAL_DIGIT_LT];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`;
                 `Jq:plane_price_int`;
                 `rh_resonance_lane_group (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP m) n`;
                 `rh_view_copies (rh_reflection_mirror_words
                    (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP m) n)
                    (A:real^2->bool) (\e. e)`;
                 `rh_view_copies (rh_reflection_mirror_words
                    (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP
                     rh_digit_sum_extra m) n)
                    (A:real^2->bool) (\e. e)`;
                 `\e:idx. e`; `f:rh_profile`] RH_COLD_PRICE_READ_COST_PROD_FST) THEN
  ASM_SMT_TAC[RH_VIEW_REL_COPIES; RH_COLD_PRICE_READ_COST_DIAG; RH_RESONANCE_LANE_GROUP;
    EXP_EQ_0; ERH_DIGIT_PRIME_Q_POS]);;

let ERH_DIGIT_SUM_DIAGONAL_TAG = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg spec m Es red ph (x:idx->A) P.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg Es red ph /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh))
        ==> rh_spectral_algebra_pass spec m
              (erh_core_test_eval red ph (\e. ring_sub kh (x e) (x e))) P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[rh_spectral_algebra])
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_sub kh ((x:idx->A) e) (x e)) =
    erh_core_test_eval red ph (\e. ring_0 kh)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[erh_core_test_eval; ERH_CORE_TEST_PH_CONG; RING_SUB_REFL;
      ERH_DIGIT_SUM_DIAGONAL_O_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                 `Es:idx->bool`; `red:A->K`; `ph:(idx->K)->B`; `ring_0 kh:A`]
    ERH_CORE_TEST_EVAL_CONST) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_OF_INTEGERS];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [erh_core_test]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_OF_INTEGERS; rh_spectral_algebra_pass; RING_0]);;

let ERH_DIGIT_SUM_ATTAINABLE_INITIAL = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa s H Jq D r n
    (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        rh_read_frame r /\
        erh_digit_sum_fits kh Q D s /\ rh_read_frame_good r
        ==> erh_digit_sum_attainable kh Q s H Jq D r n (rh_primes_scale_m s)
                                     kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[erh_digit_sum_attainable] THEN
  SUBGOAL_THEN `~(erh_digit_prime_q (Q:(A)erh_digit_prime_data) = 0) /\
                2 <= erh_digit_prime_q Q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_PRIME_Q; PRIME_GE_2;
                  ARITH_RULE `2 <= q ==> ~(q = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_read_frame_anchors r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_read_frame]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`rh_view_prod
       (rh_view_copies
          (rh_reflection_mirror_words
             (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP
              rh_primes_scale_m s) n)
          (rh_read_frame_anchors r) (\e. e))
       (rh_view_copies
          (rh_reflection_mirror_words
             (erh_digit_prime_q Q EXP rh_digit_sum_extra (rh_primes_scale_m s))
             n)
          (rh_read_frame_anchors r) (\e. e))`;
    `{}:idx->bool`; `\i:idx. @a:(A)erh_low. T`;
    `erh_digit_sum_diagonal_out (kh:A ring) Q (rh_primes_scale_m s) n`;
    `erh_digit_sum_diagonal_out (kh:A ring) Q (rh_primes_scale_m s) n`] THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_DIAGONAL_REL; TR_BASIC_FINITE_IXPROD;
               TR_BASIC_IXPROD_EQ_EMPTY; RH_DIGIT_SUM_DIAGONAL_WORDS;
               FINITE_EMPTY; NOT_IN_EMPTY] THEN
  REWRITE_TAC[erh_digit_sum_progress] THEN
  ABBREV_TAC `m = rh_primes_scale_m s` THEN
  ABBREV_TAC `Anc = rh_read_frame_anchors r` THEN
  ASM_SIMP_TAC[ERH_DIGIT_SUM_DIAGONAL_FINAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[erh_low_ok; FINITE_EMPTY; SUM_CLAUSES; CARD_CLAUSES; REAL_LE_MUL;
     REAL_POW_LE];
    ASM_SMT_TAC[rh_view_has; RH_DIGIT_SUM_DIAGONAL_REL];
    ASM_SIMP_TAC[erh_digit_sum_diagonal_out; ERH_DIGIT_SUM_DIAGONAL_OUT_WIDTH;
      RH_DIGIT_SUM_DIAGONAL_REL; TR_BASIC_IXPROD_FST_SND; RH_DIGIT_SUM_DIAGONAL_DIGIT_LT];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `erh_digit_sum_output_width (kh:A ring) Q m <=
      erh_digit_sum_acc_width kh Q s m`
    MP_TAC THENL
     [UNDISCH_TAC `erh_digit_sum_fits (kh:A ring) Q D s` THEN
      ASM_SIMP_TAC[erh_digit_sum_fits];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ERH_WIDTH_LE_MONO) THEN
    REWRITE_TAC[erh_digit_sum_diagonal_out] THEN
    ASM_SMT_TAC[ERH_DIGIT_SUM_DIAGONAL_OUT_WIDTH; RH_DIGIT_SUM_DIAGONAL_REL;
      TR_BASIC_IXPROD_FST_SND; RH_DIGIT_SUM_DIAGONAL_DIGIT_LT];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ERH_DIGIT_SUM_DIAGONAL_TAG THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `A:B ring`; `alg:K->B`] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_tag_test]) THEN
    EXISTS_TAC `rh_view_carrier
      (rh_view_prod
        (rh_view_copies
          (rh_reflection_mirror_words (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP m) n)
          (Anc:real^2->bool) (\e. e))
        (rh_view_copies
          (rh_reflection_mirror_words
             (erh_digit_prime_q Q EXP rh_digit_sum_extra m) n)
          Anc (\e. e)))` THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_DIAGONAL_REL; TR_BASIC_IXPROD_FST_SND; erh_digit_sum_diagonal_out;
      ERH_DIGIT_SUM_DIAGONAL_OUT_IN; RH_DIGIT_SUM_DIAGONAL_DIGIT_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[erh_charge; SUM_CLAUSES; REAL_SUB_RZERO; FINITE_INSERT;
    RH_DIGIT_SUM_DIAGONAL_CENTER; ERH_DIGIT_SUM_DIAGONAL_READ;
    RH_DIGIT_SUM_DIAGONAL_SPAN_MASS] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SIMP_RULE
   [rh_read_frame_cell; RH_DIGIT_SUM_DIAGONAL_HULL_INSERT;
    ASSUME `rh_read_frame_anchors r = Anc`; RH_DIGIT_SUM_DIAGONAL_SPAN_MASS;
    ASSUME `FINITE(Anc:real^2->bool)`] o
    GEN_REWRITE_RULE I [rh_read_frame_good]) THEN
  SUBGOAL_THEN
   `rh_profile_mass (rh_profile_sup (rh_read_frame_f r) (rh_profile_span Anc)) <=
    rh_profile_mass (rh_profile_sup (rh_read_frame_f r)
                       (rh_profile_span (rh_final_site INSERT Anc)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_PROFILE_MASS_MONO THEN
    REWRITE_TAC[rh_profile_le; RH_PROFILE_SUP_APPLY] THEN ASM_SMT_TAC[RH_PROFILE_SPAN_MONO;
      FINITE_INSERT; rh_profile_le];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_digit_sum_quota] THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_LOG_Q_POS) THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_PENALTY_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= &n * (&m * log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data)))) /\
    &0 <= &n * (&(rh_digit_sum_extra m) * log(&(erh_digit_prime_q Q))) /\
    &0 <= &n * (rh_digit_sum_credit (rh_primes_scale_n s) m *
                rh_digit_sum_penalty (erh_digit_prime_q Q) D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; RH_DIGIT_SUM_CREDIT_NONNEG; RH_PRIMES_SCALE_M_LE_N];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;
