(* ========================================================================= *)
(* Initializing with output labels. The outputs concatenate two blocks of    *)
(* fresh digits (the first m digits and a box of extra m further digits),    *)
(* held as a pair at each anchor of the read frame; the initial ledger       *)
(* reads the first block, priced directly on this diagonal.                  *)
(*                                                                           *)
(*   RH_DIGIT_SUM_ATTAINABLE_INITIAL   the invariant is attainable at the    *)
(*                                     depth rh_primes_scale_m s             *)
(*                                                                           *)
(* Encoding (RH/rh_digit_sum_invariant.ml): the finite read law is no        *)
(* hypothesis: the proofs cite its conjuncts RH_COLD_PRICE_READ_COST_DIAG,   *)
(* _READ_COST_PROD_FST (RH/rh_read_cost_bounds.ml) at the type int, for the  *)
(* field integer_mod_ring q of the price Jq that is read; the typing of the  *)
(* parameters is explicit (rh_digit_prime q, rh_primes_scale q sa s, the     *)
(* cold prices, rh_read_frame r); the fitting conditions are                 *)
(* rh_digit_sum_fits q D s and that the frame is good is                     *)
(* rh_read_frame_good r.                                                     *)
(* Internal lemmas: RH_DIGIT_SUM_DIAGONAL_RED_OUT, _OUT_INJ, _OUT_WIDTH,     *)
(* _TUPLE_INJ, _FINAL, _READ; in RH_DIGIT_SUM_DIAGONAL_RED_OUT, _OUT_INJ     *)
(* and _OUT_WIDTH an output is written &d1 + &(q EXP m) * &d2 with           *)
(* d1 < q EXP m (and d2 < q EXP (rh_digit_sum_extra m) for the width).       *)
(* The other lemmas RH_DIGIT_SUM_DIAGONAL_... are used in the general        *)
(* version as well (RH/erh_digit_sum_diagonal.ml,                            *)
(* RH/erh_digit_sum_successor.ml).                                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_digit_sum_invariant.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_primes_digit_residue.ml";;
needs "RH/rh_price_geometry_width.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_DIGIT_SUM_DIAGONAL_RED_OUT = prove
 (`!q m (d1:num) d2.
        d1 < q EXP m
        ==> (&d1 + &(q EXP m) * &d2:int) rem &(q EXP m) = &d1`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[INT_REM_UNIQUE; INT_POS; INT_ABS_NUM; INT_OF_NUM_LT] THEN
  INTEGER_TAC);;

let RH_DIGIT_SUM_DIAGONAL_OUT_INJ = prove
 (`!q m (d1:num) d2 d1' d2'.
        d1 < q EXP m /\ d1' < q EXP m /\
        (&d1 + &(q EXP m) * &d2:int) = &d1' + &(q EXP m) * &d2'
        ==> d1 = d1' /\ d2 = d2'`,
  ASM_SMT_TAC[RH_DIGIT_SUM_DIAGONAL_RED_OUT; INT_EQ_ADD_LCANCEL; INT_EQ_MUL_LCANCEL]);;

let RH_DIGIT_SUM_DIAGONAL_OUT_WIDTH = prove
 (`!q m (d1:num) d2.
        rh_digit_prime q /\ d1 < q EXP m /\
        d2 < q EXP (rh_digit_sum_extra m)
        ==> rh_width_le (&d1 + &(q EXP m) * &d2)
                        (rh_digit_sum_output_width q m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_DIGIT_PRIME; PRIME_GE_2]; ALL_TAC] THEN
  ABBREV_TAC `ex = rh_digit_sum_extra m` THEN
  ASM_REWRITE_TAC[rh_width_le; rh_digit_sum_output_width; rh_digit_prime_c; rh_digit_prime_cc;
    rh_digit_cost; INT_OF_NUM_MUL; INT_OF_NUM_ADD; int_of_num_th; REAL_ABS_NUM] THEN
  SUBGOAL_THEN `d1 + q EXP m * d2 < q EXP (m + ex)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN
    TRANS_TAC LTE_TRANS `q EXP m * (d2 + 1)` THEN ASM_SMT_TAC[LE_MULT_LCANCEL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(q EXP (m + ex)):real` THEN ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_EXP_N;
    EXP_LOG; REAL_OF_NUM_LT; REAL_EXP_MONO_LE; LOG_POS]);;

let RH_DIGIT_SUM_DIAGONAL_REL = prove
 (`!(W1:idx->bool) W2 (A:real^2->bool).
        FINITE A
        ==> rh_view_carrier
              (rh_view_prod (rh_view_copies W1 A (\e. e))
                            (rh_view_copies W2 A (\e. e))) = ixprod W1 W2 /\
            !u x y. rh_view_rel
                      (rh_view_prod (rh_view_copies W1 A (\e. e))
                                    (rh_view_copies W2 A (\e. e))) u x y <=>
                    x IN ixprod W1 W2 /\ y IN ixprod W1 W2 /\
                    (u IN A ==> x = y)`,
  ASM_SMT_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_COPIES; TR_BASIC_IXPROD_FST_SND]);;

let RH_DIGIT_SUM_DIAGONAL_WORD_EQ = prove
 (`!m n w w'.
        w IN rh_reflection_mirror_words m n /\
        w' IN rh_reflection_mirror_words m n /\
        (!i. i < n ==> rh_reflection_mirror_word_of n w i =
                       rh_reflection_mirror_word_of n w' i)
        ==> w = w'`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_WORD_CODE_INJ]);;

let RH_DIGIT_SUM_DIAGONAL_DIGIT_LT = prove
 (`!m n w i. w IN rh_reflection_mirror_words m n /\ i < n
             ==> rh_reflection_mirror_word_of n w i < m`,
  SMT_TAC[RH_REFLECTION_MIRROR_WORDS]);;

let RH_DIGIT_SUM_DIAGONAL_TUPLE_INJ = prove
 (`!q m ex n x y.
        x IN ixprod (rh_reflection_mirror_words (q EXP m) n)
                    (rh_reflection_mirror_words (q EXP ex) n) /\
        y IN ixprod (rh_reflection_mirror_words (q EXP m) n)
                    (rh_reflection_mirror_words (q EXP ex) n) /\
        (!i. i < n
             ==> (&(rh_reflection_mirror_word_of n (ixfst x) i) +
                  &(q EXP m) * &(rh_reflection_mirror_word_of n (ixsnd x) i):int) =
                 &(rh_reflection_mirror_word_of n (ixfst y) i) +
                 &(q EXP m) * &(rh_reflection_mirror_word_of n (ixsnd y) i))
        ==> x = y`,
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; RH_DIGIT_SUM_DIAGONAL_OUT_INJ;
    RH_DIGIT_SUM_DIAGONAL_DIGIT_LT; RH_DIGIT_SUM_DIAGONAL_WORD_EQ]);;

let RH_DIGIT_SUM_DIAGONAL_FINAL = prove
 (`!q m ex n (A:real^2->bool) (lows:idx->rh_low).
        FINITE A
        ==> rh_view_with_final q
              (rh_view_prod
                 (rh_view_copies (rh_reflection_mirror_words (q EXP m) n) A
                                 (\e. e))
                 (rh_view_copies (rh_reflection_mirror_words (q EXP ex) n) A
                                 (\e. e)))
              {} lows n
              (\i t. &(rh_reflection_mirror_word_of n (ixfst t) i) +
                     &(q EXP m) * &(rh_reflection_mirror_word_of n (ixsnd t) i)) =
            rh_view_prod
              (rh_view_copies (rh_reflection_mirror_words (q EXP m) n)
                              (rh_final_site INSERT A) (\e. e))
              (rh_view_copies (rh_reflection_mirror_words (q EXP ex) n)
                              (rh_final_site INSERT A) (\e. e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_VIEW_EXT] THEN
  ASM_SMT_TAC[rh_view_with_final; RH_VIEW_REL_SUP; RH_VIEW_REL_WITH_LOWS; FINITE_EMPTY;
    RH_DIGIT_SUM_DIAGONAL_REL; FINITE_INSERT; RH_VIEW_REL_COPY; RH_DIGIT_SUM_DIAGONAL_TUPLE_INJ]);;

let RH_DIGIT_SUM_DIAGONAL_WORDS = prove
 (`!q m n. ~(q = 0)
           ==> FINITE (rh_reflection_mirror_words (q EXP m) n) /\
               ~(rh_reflection_mirror_words (q EXP m) n = {}) /\
               lib_rlog (&(CARD (rh_reflection_mirror_words (q EXP m) n))) =
               &n * (&m * log(&q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[RH_REFLECTION_MIRROR_WORDS; GSYM REAL_OF_NUM_POW; LIB_RLOG_POW] THEN
  ASM_SIMP_TAC[LIB_RLOG_NUM] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `rh_reflection_mirror_word_code n (\i. 0)` THEN
  MATCH_MP_TAC RH_RESONANCE_LANE_CODE_MEM THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < a <=> ~(a = 0)`; EXP_EQ_0]);;

let RH_DIGIT_SUM_DIAGONAL_CENTER = prove
 (`!(k:A ring) P q m ex n (A:real^2->bool).
        rh_cold_price k P /\ FINITE A /\ ~(q = 0)
        ==> rh_price_center k P
              (rh_view_prod
                 (rh_view_copies (rh_reflection_mirror_words (q EXP m) n) A
                                 (\e. e))
                 (rh_view_copies (rh_reflection_mirror_words (q EXP ex) n) A
                                 (\e. e))) =
            rh_cell_width (rh_cell_hull A) * (&n * (&m * log(&q))) +
            rh_cell_width (rh_cell_hull A) * (&n * (&ex * log(&q)))`,
  ASM_SMT_TAC[RH_COLD_PRICE_PRICE; RH_DIGIT_SUM_DIAGONAL_WORDS; RH_PRICE_CENTER_PROD;
    RH_VIEW_REL_COPIES; RH_PRICE_CENTER_COPIES; RH_CELL_WIDTH_HULL]);;

let RH_DIGIT_SUM_DIAGONAL_READ_CONGR = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx) y s.
        (!e. e IN rh_view_carrier V ==> x e = y e)
        ==> rh_view_read J g V x s = rh_view_read J g V y s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_shares (J:B->bool) g (rh_view_carrier (V:(real^2)view)) x =
                rh_shares J g (rh_view_carrier V) y`
    (fun th -> REWRITE_TAC[rh_view_read; th]) THEN
  REWRITE_TAC[rh_shares; EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let RH_DIGIT_SUM_DIAGONAL_READ_COST_CONGR = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) y f.
        (!e. e IN rh_view_carrier V ==> x e = y e)
        ==> rh_cold_price_read_cost k P g V x f =
            rh_cold_price_read_cost k P g V y f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(J:num->bool) s. rh_price_mask_cost (k:A ring) P J g (V:(real^2)view) x s =
                      rh_price_mask_cost k P J g V y s`
    (fun th -> REWRITE_TAC[rh_cold_price_read_cost; th]) THEN
  ASM_SMT_TAC[rh_price_mask_cost; RH_DIGIT_SUM_DIAGONAL_READ_CONGR]);;

let RH_DIGIT_SUM_DIAGONAL_READ = prove
 (`!Jq q m ex n (A:real^2->bool) f.
        rh_cold_price (integer_mod_ring q) Jq /\
        FINITE A /\ ~(q = 0)
        ==> rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP m) n)
              (rh_view_prod
                 (rh_view_copies (rh_reflection_mirror_words (q EXP m) n) A
                                 (\e. e))
                 (rh_view_copies (rh_reflection_mirror_words (q EXP ex) n) A
                                 (\e. e)))
              (rh_digit_sum_residue q m n
                 (\i t. &(rh_reflection_mirror_word_of n (ixfst t) i) +
                        &(q EXP m) * &(rh_reflection_mirror_word_of n (ixsnd t) i)))
              f =
            &n * (&m * log(&q)) *
            (rh_profile_mass (rh_profile_sup f (rh_profile_span A)) -
             rh_profile_mass (rh_profile_span A))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_DIAGONAL_WORDS) THEN
  MP_TAC(SPECL [`q:num`; `ex:num`; `n:num`] RH_DIGIT_SUM_DIAGONAL_WORDS) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `rh_cold_price_read_cost (integer_mod_ring q) Jq
      (rh_resonance_lane_group (q EXP m) n)
      (rh_view_prod
         (rh_view_copies (rh_reflection_mirror_words (q EXP m) n) A (\e. e))
         (rh_view_copies (rh_reflection_mirror_words (q EXP ex) n) A (\e. e)))
      (\a. (\e:idx. e) (ixfst a)) f` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_DIGIT_SUM_DIAGONAL_READ_COST_CONGR THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_DIAGONAL_REL] THEN
    X_GEN_TAC `t:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
    REWRITE_TAC[rh_digit_sum_residue; rh_resonance_lane_code] THEN
    ASM_SMT_TAC[RH_RESONANCE_LANE_WORD_EQ; rh_digit_prime_red; RH_DIGIT_SUM_DIAGONAL_RED_OUT;
      RH_DIGIT_SUM_DIAGONAL_DIGIT_LT];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `Jq:plane_price_int`;
                 `rh_resonance_lane_group (q EXP m) n`;
                 `rh_view_copies (rh_reflection_mirror_words (q EXP m) n)
                    (A:real^2->bool) (\e. e)`;
                 `rh_view_copies (rh_reflection_mirror_words (q EXP ex) n)
                    (A:real^2->bool) (\e. e)`;
                 `\e:idx. e`; `f:rh_profile`] RH_COLD_PRICE_READ_COST_PROD_FST) THEN
  ASM_SMT_TAC[RH_VIEW_REL_COPIES; RH_COLD_PRICE_READ_COST_DIAG; RH_RESONANCE_LANE_GROUP;
    EXP_EQ_0]);;

let RH_DIGIT_SUM_DIAGONAL_HULL_INSERT = prove
 (`!x (A:real^2->bool).
        rh_cell_sup (rh_cell_hull A) (rh_cell_seg x) = rh_cell_hull (x INSERT A)`,
  REWRITE_TAC[rh_cell_sup; rh_cell_seg; rh_cell_hull; GSYM HULL_UNION] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN
  SET_TAC[]);;

let RH_DIGIT_SUM_DIAGONAL_SPAN_MASS = prove
 (`!A:real^2->bool.
        FINITE A
        ==> rh_profile_mass (rh_profile_span A) = rh_cell_width (rh_cell_hull A)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CELL_WIDTH_EQ_ANGULAR; RH_CELL_HULL] THEN
  ASM_SMT_TAC[rh_profile_mass; rh_profile_span; FUN_EQ_THM; RH_CELL_PROFILE_APPLY; RH_CELL_HULL]);;

let RH_DIGIT_SUM_ATTAINABLE_INITIAL = prove
 (`!q sa s (kh:A ring) H Jq D r n (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq /\
        rh_read_frame r /\
        rh_digit_sum_fits q D s /\ rh_read_frame_good r
        ==> rh_digit_sum_attainable q s kh H Jq D r n (rh_primes_scale_m s)
                                    kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_digit_sum_attainable] THEN
  SUBGOAL_THEN `~(q = 0) /\ 2 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_DIGIT_PRIME; PRIME_GE_2; ARITH_RULE `2 <= q ==> ~(q = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_read_frame_anchors r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_read_frame]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`rh_view_prod
       (rh_view_copies (rh_reflection_mirror_words (q EXP rh_primes_scale_m s) n)
          (rh_read_frame_anchors r) (\e. e))
       (rh_view_copies (rh_reflection_mirror_words
          (q EXP rh_digit_sum_extra (rh_primes_scale_m s)) n)
          (rh_read_frame_anchors r) (\e. e))`;
    `{}:idx->bool`; `\i:idx. @a:rh_low. T`] THEN
  REPLICATE_TAC 2 (EXISTS_TAC
   `(\i t. &(rh_reflection_mirror_word_of n (ixfst t) i) +
           &(q EXP rh_primes_scale_m s) *
           &(rh_reflection_mirror_word_of n (ixsnd t) i)):num->idx->int`) THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_DIAGONAL_REL; TR_BASIC_FINITE_IXPROD;
               TR_BASIC_IXPROD_EQ_EMPTY; RH_DIGIT_SUM_DIAGONAL_WORDS;
               FINITE_EMPTY; NOT_IN_EMPTY] THEN
  REWRITE_TAC[rh_digit_sum_progress] THEN
  ABBREV_TAC `m = rh_primes_scale_m s` THEN
  ABBREV_TAC `ex = rh_digit_sum_extra m` THEN
  ABBREV_TAC `A = rh_read_frame_anchors r` THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_DIAGONAL_FINAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_low_ok; FINITE_EMPTY; SUM_CLAUSES; CARD_CLAUSES; REAL_LE_MUL;
     REAL_POW_LE];
    ASM_SMT_TAC[rh_view_has; RH_DIGIT_SUM_DIAGONAL_REL];
    ASM_SMT_TAC[RH_DIGIT_SUM_DIAGONAL_OUT_WIDTH; RH_DIGIT_SUM_DIAGONAL_REL;
      TR_BASIC_IXPROD_FST_SND; RH_DIGIT_SUM_DIAGONAL_DIGIT_LT];
    ASM_SMT_TAC[rh_digit_sum_fits; rh_width_le; REAL_LE_TRANS; REAL_EXP_MONO_LE;
      RH_DIGIT_SUM_DIAGONAL_OUT_WIDTH; RH_DIGIT_SUM_DIAGONAL_REL;
      TR_BASIC_IXPROD_FST_SND; RH_DIGIT_SUM_DIAGONAL_DIGIT_LT];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[INT_SUB_REFL; rh_spectral_algebra_pass] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_tag_test]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_CORE_TEST_EVAL_CONST th]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_spectral_algebra]) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_core_test]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; INTEGER_RING; RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_charge; SUM_CLAUSES; REAL_SUB_RZERO; RH_DIGIT_SUM_DIAGONAL_CENTER;
    RH_DIGIT_SUM_DIAGONAL_READ; FINITE_INSERT; RH_DIGIT_SUM_DIAGONAL_SPAN_MASS] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SIMP_RULE
   [rh_read_frame_cell; RH_DIGIT_SUM_DIAGONAL_HULL_INSERT;
    ASSUME `rh_read_frame_anchors r = A`; RH_DIGIT_SUM_DIAGONAL_SPAN_MASS;
    ASSUME `FINITE(A:real^2->bool)`] o
    GEN_REWRITE_RULE I [rh_read_frame_good]) THEN
  SUBGOAL_THEN
   `rh_profile_mass (rh_profile_sup (rh_read_frame_f r) (rh_profile_span A)) <=
    rh_profile_mass (rh_profile_sup (rh_read_frame_f r)
                       (rh_profile_span (rh_final_site INSERT A)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_PROFILE_MASS_MONO THEN
    REWRITE_TAC[rh_profile_le; RH_PROFILE_SUP_APPLY] THEN ASM_SMT_TAC[RH_PROFILE_SPAN_MONO;
      FINITE_INSERT; rh_profile_le];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_digit_sum_quota] THEN
  MP_TAC(SPEC `q:num` RH_DIGIT_SUM_LOG_Q_POS) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_PENALTY_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= &n * (&m * log(&q)) /\ &0 <= &n * (&ex * log(&q)) /\
    &0 <= &n * (rh_digit_sum_credit (rh_primes_scale_n s) m *
                rh_digit_sum_penalty q D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; RH_DIGIT_SUM_CREDIT_NONNEG; RH_PRIMES_SCALE_M_LE_N];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;
