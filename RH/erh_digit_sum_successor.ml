(* ========================================================================= *)
(* Multiplying in one digit tensor advances the ledger, for a general number *)
(* field K. From a ledger at depth j and a full digit circuit for the digit  *)
(* j (on the profile of the read frame), the product of the two tensors (low *)
(* signals of both, the running signal w + z) is a ledger at depth j + 1     *)
(* (ERH_DIGIT_SUM_ATTAINABLE_STEP). General version of                       *)
(* RH/rh_digit_sum_successor.ml.                                             *)
(*                                                                           *)
(* Encoding (RH/erh_digit_sum_invariant.ml and                               *)
(* RH/erh_comparison_digit_circuit.ml): the read-knowledge rules are no      *)
(* hypothesis (they are theorems of RH/rh_read_free_cost.ml, cited at the    *)
(* type int, for the field integer_mod_ring q of the price Jq that is read;  *)
(* H only enters through its central price); the typing of the parameters    *)
(* is explicit (erh_digit_prime kh Q, which includes number_field kh,        *)
(* rh_primes_scale q sa s for q = erh_digit_prime_q Q, the digit             *)
(* j IN rh_digit s, the cold prices, rh_read_frame r); the digit circuit     *)
(* lives on a view W (with a FINITE nonempty carrier) with low signals b on  *)
(* a FINITE set J':idx->bool (valid low signals on the carrier of W),        *)
(* observable ob and tagged signal z; its constant is D and its profile      *)
(* rh_read_frame_f r. The index set of the digit circuit is a set of idx,    *)
(* as in erh_has_digit_circuits.                                             *)
(* The lemmas of RH/rh_digit_sum_successor.ml that do not depend on K (lane  *)
(* codes, sums over ixsum, the schedule) and the read congruences of         *)
(* RH/rh_digit_sum_diagonal.ml are reused. Internal lemmas (credit and due   *)
(* estimates, the read step, low sums): ERH_DIGIT_SUM_SUCCESSOR_EXP_POS,     *)
(* _LAYER_SCALAR, _TRUNC_SCALAR, _CODED, _RED_IN, _RES_IN, _RES_CODE_IN,     *)
(* _COLLECT, _TRUNC_RESIDUE, _DEEP, _COLLECT_LAYER,                          *)
(* _O_CLOSED, _RED_ADD, _READ_STEP, _ON_SCHEDULE, _LOW_SUM, _CHARGE_SUM,     *)
(* _WITH_LOWS_CARRIER, _WITH_FINAL_CARRIER, _FINAL_PROD, _TAG. The signals   *)
(* are integral (in ring_of_integers kh, from the width bounds), as the      *)
(* general core test is only additive on integral signals.                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_digit_sum_invariant.ml";;
needs "RH/erh_comparison_digit_circuit.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_digit_sum_exact_sequence.ml";;
needs "RH/rh_digit_sum_triangular.ml";;
needs "RH/rh_comparison_aperture_mass.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_read_soundness.ml";;
needs "RH/rh_read_cost_comparison.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/erh_primes_digit_residue.ml";;
needs "RH/rh_digit_sum_successor.ml";;
needs "RH/rh_digit_sum_diagonal.ml";;
needs "RH/rh_read_cost_bounds.ml";;
needs "RH/rh_read_free_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_DIGIT_SUM_SUCCESSOR_EXP_POS = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q k.
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q
        ==> 0 < q /\ 0 < q EXP k`,
  ASM_SMT_TAC[ERH_DIGIT_PRIME_Q_POS; EXP_LT_0]);;

let ERH_DIGIT_SUM_SUCCESSOR_LAYER_SCALAR = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q j.
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q
        ==> (!a. a < q ==> &0 <= erh_digit_prime_layer kh Q j (&a) /\
                           erh_digit_prime_layer kh Q j (&a) <
                           &(q EXP (j + 1))) /\
            (!a b. a < q /\ b < q
                   ==> erh_digit_prime_layer kh Q j (&((a + b) MOD q)) =
                       (erh_digit_prime_layer kh Q j (&a) +
                        erh_digit_prime_layer kh Q j (&b)) rem
                       &(q EXP (j + 1))) /\
            (!a b. a < q /\ b < q /\
                   erh_digit_prime_layer kh Q j (&a) =
                   erh_digit_prime_layer kh Q j (&b)
                   ==> a = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `j:num`; `&a:int`]
      ERH_DIGIT_PRIME_LAYER_CARRIER) THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; INT_POS; INT_OF_NUM_LT;
      ERH_DIGIT_SUM_SUCCESSOR_EXP_POS];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `j:num`;
                   `&a:int`; `&b:int`] ERH_DIGIT_PRIME_LAYER_ADD) THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; INT_POS; INT_OF_NUM_LT;
      INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_ADD; INT_OF_NUM_REM; ERH_DIGIT_SUM_SUCCESSOR_EXP_POS];
    ASM_SMT_TAC[ERH_DIGIT_PRIME_LAYER_INJECTIVE; RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER]]);;

let ERH_DIGIT_SUM_SUCCESSOR_TRUNC_SCALAR = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q j.
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q
        ==> (!b. b < q EXP (j + 1)
                 ==> &0 <= erh_digit_prime_trunc Q j (&b) /\
                     erh_digit_prime_trunc Q j (&b) < &(q EXP j)) /\
            (!a b. a < q EXP (j + 1) /\ b < q EXP (j + 1)
                   ==> erh_digit_prime_trunc Q j
                         (&((a + b) MOD (q EXP (j + 1)))) =
                       (erh_digit_prime_trunc Q j (&a) +
                        erh_digit_prime_trunc Q j (&b)) rem &(q EXP j)) /\
            (!c. c < q EXP j
                 ==> ?a. a < q EXP (j + 1) /\
                         erh_digit_prime_trunc Q j (&a) = &c) /\
            (!b. b < q EXP (j + 1)
                 ==> &0 <= erh_digit_prime_trunc Q j (&b)) /\
            (!b. b < q EXP (j + 1)
                 ==> (erh_digit_prime_trunc Q j (&b) = &0 <=>
                      ?a. a < q /\ erh_digit_prime_layer kh Q j (&a) = &b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `q:num`; `j + 1`]
    ERH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `q:num`; `j:num`]
    ERH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!b. &0 <= erh_digit_prime_trunc (Q:(A)erh_digit_prime_data) j (&b) /\
                    erh_digit_prime_trunc Q j (&b) < &(q EXP j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[erh_digit_prime_trunc; INT_REM_POS_EQ; INT_POS; INT_LT_REM; INT_OF_NUM_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[erh_digit_prime_trunc; INT_OF_NUM_ADD; INT_OF_NUM_REM; EXP_ADD;
      MOD_MOD; MOD_ADD_MOD];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `j:num`; `j + 1`]
      ERH_DIGIT_PRIME_TRUNC_SURJECTIVE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `j <= j + 1`; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `&c:int`) THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `num_of_int x` THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `j:num`; `&b:int`]
      ERH_DIGIT_PRIME_LAYER_EXACT) THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[]) THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `num_of_int x` THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
      DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `&a:int` THEN ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]]]);;

let ERH_DIGIT_SUM_SUCCESSOR_CODED = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q j n.
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q
        ==> group_homomorphism
              (rh_resonance_lane_group q n,
               rh_resonance_lane_group (q EXP (j + 1)) n)
              (\w. rh_resonance_lane_code n
                     (\i. erh_digit_prime_layer kh Q j
                            (&(rh_reflection_mirror_word_of n w i)))) /\
            group_homomorphism
              (rh_resonance_lane_group (q EXP (j + 1)) n,
               rh_resonance_lane_group (q EXP j) n)
              (\w. rh_resonance_lane_code n
                     (\i. erh_digit_prime_trunc Q j
                            (&(rh_reflection_mirror_word_of n w i)))) /\
            (!v w. v IN group_carrier (rh_resonance_lane_group q n) /\
                   w IN group_carrier (rh_resonance_lane_group q n) /\
                   (\w. rh_resonance_lane_code n
                     (\i. erh_digit_prime_layer kh Q j
                            (&(rh_reflection_mirror_word_of n w i)))) v =
                   (\w. rh_resonance_lane_code n
                     (\i. erh_digit_prime_layer kh Q j
                            (&(rh_reflection_mirror_word_of n w i)))) w
                   ==> v = w) /\
            IMAGE (\w. rh_resonance_lane_code n
                     (\i. erh_digit_prime_trunc Q j
                            (&(rh_reflection_mirror_word_of n w i))))
                  (group_carrier (rh_resonance_lane_group (q EXP (j + 1)) n)) =
            group_carrier (rh_resonance_lane_group (q EXP j) n) /\
            (!B. B IN group_carrier (rh_resonance_lane_group (q EXP (j + 1)) n)
                 ==> ((\w. rh_resonance_lane_code n
                     (\i. erh_digit_prime_trunc Q j
                            (&(rh_reflection_mirror_word_of n w i)))) B =
                      group_id (rh_resonance_lane_group (q EXP j) n) <=>
                      ?A. A IN group_carrier (rh_resonance_lane_group q n) /\
                          (\w. rh_resonance_lane_code n
                     (\i. erh_digit_prime_layer kh Q j
                            (&(rh_reflection_mirror_word_of n w i)))) A = B))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `q:num`; `j + 1`]
    ERH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `q:num`; `j:num`]
    ERH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_SUCCESSOR_LAYER_SCALAR) THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_SUCCESSOR_TRUNC_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q EXP j = 0) /\ ~(q EXP (j + 1) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_LANE_GROUP) THEN
  MP_TAC(SPECL [`q EXP j`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  MP_TAC(SPECL [`q EXP (j + 1)`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_LANE_HOM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_LANE_HOM THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`q:num`; `n:num`; `erh_digit_prime_layer (kh:A ring) (Q:(A)erh_digit_prime_data) j`]
      RH_DIGIT_SUM_SUCCESSOR_LANE_INJ) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ERH_DIGIT_SUM_SUCCESSOR_LAYER_SCALAR]; SIMP_TAC[]];
    MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_LANE_SURJ THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`q:num`; `q EXP (j + 1)`; `q EXP j`; `n:num`;
                   `erh_digit_prime_layer (kh:A ring) (Q:(A)erh_digit_prime_data) j`;
                   `erh_digit_prime_trunc (Q:(A)erh_digit_prime_data) j`]
      RH_DIGIT_SUM_SUCCESSOR_LANE_EXACT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[RH_RESONANCE_LANE_GROUP]]]);;

let ERH_DIGIT_SUM_SUCCESSOR_RED_IN = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) N x.
        erh_digit_prime kh Q /\ x IN ring_carrier(ring_of_integers kh)
        ==> &0 <= erh_digit_prime_red Q N x /\
            erh_digit_prime_red Q N x < &(erh_digit_prime_q Q EXP N)`,
  MATCH_ACCEPT_TAC ERH_DIGIT_SUM_RED_IN);;

let ERH_DIGIT_SUM_SUCCESSOR_RES_IN = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) x.
        erh_digit_prime kh Q /\ x IN ring_carrier(ring_of_integers kh)
        ==> &0 <= erh_digit_prime_res Q x /\
            erh_digit_prime_res Q x < &(erh_digit_prime_q Q)`,
  ASM_SMT_TAC[erh_digit_prime_res; ERH_DIGIT_SUM_SUCCESSOR_RED_IN; EXP_1]);;

let ERH_DIGIT_SUM_SUCCESSOR_RES_CODE_IN = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q n (ob:num->idx->A) e.
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q /\
        (!i. i < n ==> ob i e IN ring_carrier(ring_of_integers kh))
        ==> rh_resonance_lane_code n (\i. erh_digit_prime_res Q (ob i e)) IN
            rh_reflection_mirror_words q n`,
  ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_IN; ERH_DIGIT_SUM_SUCCESSOR_RES_IN]);;

let ERH_DIGIT_SUM_SUCCESSOR_COLLECT = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q sa s Jq D r j (W:(real^2)view)
    n (ob:num->idx->A) (V:(real^2)view) (u:idx->idx).
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q /\
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_cold_price (integer_mod_ring q) Jq /\
        rh_read_frame_good r /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        erh_saturation Q Jq D s j (rh_read_frame_f r) W n ob /\
        (!i e. i < n /\ e IN rh_view_carrier W
               ==> ob i e IN ring_carrier(ring_of_integers kh)) /\
        (!e. e IN rh_view_carrier V
             ==> u e IN group_carrier (rh_resonance_lane_group q n))
        ==> &n * (rh_aperture_mass * log(&q) -
                  rh_digit_tau s j * (&D + log(&q))) <=
            rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group q n) (rh_view_prod V W)
              (\t. group_mul (rh_resonance_lane_group q n) (u (ixfst t))
                     (rh_resonance_lane_code n
                        (\i. erh_digit_prime_res Q (ob i (ixsnd t)))))
              (rh_read_frame_f r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_Q_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `Jq:plane_price_int`;
    `rh_resonance_lane_group q n`; `V:(real^2)view`; `W:(real^2)view`;
    `u:idx->idx`;
    `\e:idx. rh_resonance_lane_code n
               (\i. erh_digit_prime_res (Q:(A)erh_digit_prime_data)
                      ((ob:num->idx->A) i e))`;
    `rh_read_frame_f r`; `rh_digit_tau s j`]
   RH_DIGIT_SUM_READ_COST_ADD_LOWER_BOUND) THEN
  ASM_SIMP_TAC[RH_RESONANCE_LANE_GROUP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS)] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_RES_CODE_IN];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_DIGIT_TAU_POS; RH_DIGIT_TAU_LE_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2(SPEC_ALL RH_REFLECTION_MIRROR_WORDS)); GSYM REAL_OF_NUM_POW;
    LIB_RLOG_POS; REAL_POW_LT; LOG_POW; REAL_OF_NUM_LT; LT_NZ] THEN
  ASM_SMT_TAC[erh_saturation; rh_profile_mass; RH_APERTURE_PROFILE_INTEGRAL_LE_ONE;
    RH_PROFILE_INTEGRABLE; rh_read_frame_good; RH_DIGIT_TAU_SQ; RH_DIGIT_TAU_POS;
    ERH_DIGIT_SUM_LOG_Q_POS; RH_DIGIT_SUM_SUCCESSOR_COLLECT_ARITH]);;

let ERH_DIGIT_SUM_SUCCESSOR_TRUNC_RESIDUE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) j n (w:num->idx->A) e.
        erh_digit_prime kh Q /\
        (!i. i < n ==> w i e IN ring_carrier(ring_of_integers kh))
        ==> rh_resonance_lane_code n
              (\i. erh_digit_prime_trunc Q j
                     (&(rh_reflection_mirror_word_of n
                          (erh_digit_sum_residue Q (j + 1) n w e) i))) =
            erh_digit_sum_residue Q j n w e`,
  ASM_SMT_TAC[erh_digit_sum_residue; rh_resonance_lane_code; RH_DIGIT_SUM_SUCCESSOR_CODE_EQ;
    RH_REFLECTION_MIRROR_WORD_OF_CODE; ERH_DIGIT_SUM_SUCCESSOR_RED_IN; ERH_DIGIT_PRIME_TRUNC_RED]);;

let ERH_DIGIT_SUM_SUCCESSOR_DEEP = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) j n (w:num->idx->A)
    (ob:num->idx->A) ab.
        erh_digit_prime kh Q /\
        (!i. i < n ==> w i (ixfst ab) IN ring_carrier(ring_of_integers kh)) /\
        (!i. i < n ==> ob i (ixsnd ab) IN ring_carrier(ring_of_integers kh))
        ==> group_mul
              (rh_resonance_lane_group (erh_digit_prime_q Q EXP (j + 1)) n)
              (erh_digit_sum_residue Q (j + 1) n w (ixfst ab))
              (rh_resonance_lane_code n
                 (\i. erh_digit_prime_layer kh Q j
                        (&(rh_reflection_mirror_word_of n
                             (rh_resonance_lane_code n
                                (\i. erh_digit_prime_res Q
                                       (ob i (ixsnd ab)))) i)))) =
            erh_digit_sum_residue Q (j + 1) n
              (\i t. ring_add kh (w i (ixfst t))
                       (ring_mul kh (erh_digit_prime_beta Q j) (ob i (ixsnd t))))
              ab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `q = erh_digit_prime_q (Q:(A)erh_digit_prime_data)` THEN
  SUBGOAL_THEN `~(q EXP (j + 1) = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_SUM_SUCCESSOR_EXP_POS; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`q EXP (j + 1)`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> &0 <= erh_digit_prime_red Q (j + 1) ((w:num->idx->A) i (ixfst ab)) /\
            erh_digit_prime_red Q (j + 1) (w i (ixfst ab)) < &(q EXP (j + 1)) /\
            &0 <= erh_digit_prime_res Q ((ob:num->idx->A) i (ixsnd ab)) /\
            erh_digit_prime_res Q (ob i (ixsnd ab)) < &q`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_RED_IN; ERH_DIGIT_SUM_SUCCESSOR_RES_IN];
    ALL_TAC] THEN
  W(fun (asl,w) -> USE_THEN "mul" (fun th ->
    MP_TAC(PART_MATCH (lhand o rand) th (lhand w)))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[erh_digit_sum_residue; RH_RESONANCE_LANE_CODE_IN];
      ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_IN; ERH_DIGIT_PRIME_LAYER_CARRIER;
        RH_DIGIT_SUM_SUCCESSOR_LANE_DIGIT; RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[erh_digit_sum_residue; rh_resonance_lane_code] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_CODE_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE; INT_OF_NUM_OF_INT;
               ERH_DIGIT_PRIME_LAYER_RES] THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `j + 1`;
                 `ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
                    ((ob:num->idx->A) i (ixsnd ab))`]
    ERH_DIGIT_SUM_SUCCESSOR_RED_IN) THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_BETA_MUL_IN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_NUM_ADD_MOD] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j + 1` o MATCH_MP ERH_DIGIT_PRIME_RED_HOM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; ERH_DIGIT_PRIME_BETA_MUL_IN; INTEGER_MOD_RING_CLAUSES]);;

let ERH_DIGIT_SUM_SUCCESSOR_COLLECT_LAYER = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q sa s Jq D r j (W:(real^2)view)
    n (ob:num->idx->A) (V:(real^2)view) (w:num->idx->A).
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q /\
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_cold_price (integer_mod_ring q) Jq /\
        rh_read_frame r /\ rh_read_frame_good r /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        erh_saturation Q Jq D s j (rh_read_frame_f r) W n ob /\
        (!i e. i < n /\ e IN rh_view_carrier V
               ==> w i e IN ring_carrier(ring_of_integers kh)) /\
        (!i e. i < n /\ e IN rh_view_carrier W
               ==> ob i e IN ring_carrier(ring_of_integers kh))
        ==> rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP j) n) V
              (erh_digit_sum_residue Q j n w) (rh_read_frame_f r) +
            &n * (rh_aperture_mass * log(&q) -
                  rh_digit_tau s j * (&D + log(&q))) <=
            rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP (j + 1)) n) (rh_view_prod V W)
              (erh_digit_sum_residue Q (j + 1) n
                 (\i t. ring_add kh (w i (ixfst t))
                          (ring_mul kh (erh_digit_prime_beta Q j)
                             (ob i (ixsnd t)))))
              (rh_read_frame_f r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q EXP j = 0) /\ ~(q EXP (j + 1) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_EXP_POS]; ALL_TAC] THEN
  ABBREV_TAC `X = erh_digit_sum_residue (Q:(A)erh_digit_prime_data) (j + 1) n w` THEN
  ABBREV_TAC `Y = \e:idx. rh_resonance_lane_code n
                    (\i. erh_digit_prime_res (Q:(A)erh_digit_prime_data)
                           ((ob:num->idx->A) i e))` THEN
  ABBREV_TAC `fm = \w:idx. rh_resonance_lane_code n
                     (\i. erh_digit_prime_layer (kh:A ring)
                            (Q:(A)erh_digit_prime_data) j
                            (&(rh_reflection_mirror_word_of n w i)))` THEN
  ABBREV_TAC `gm = \w:idx. rh_resonance_lane_code n
                     (\i. erh_digit_prime_trunc (Q:(A)erh_digit_prime_data) j
                            (&(rh_reflection_mirror_word_of n w i)))` THEN
  SUBGOAL_THEN
   `!M. ~(M = 0)
        ==> abelian_group (rh_resonance_lane_group M n) /\
            FINITE (group_carrier (rh_resonance_lane_group M n)) /\
            group_carrier (rh_resonance_lane_group M n) =
            rh_reflection_mirror_words M n`
  ASSUME_TAC THENL
   [SIMP_TAC[RH_RESONANCE_LANE_GROUP; RH_REFLECTION_MIRROR_WORDS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {i:num | i < 3} /\ ~({i:num | i < 3} = {}) /\
    (!i. i IN {i:num | i < 3} ==> FINITE (rh_read_frame_shares r i))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN
    ASM_SMT_TAC[rh_read_frame];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_SUCCESSOR_CODED) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!e. e IN rh_view_carrier (V:(real^2)view)
         ==> (X:idx->idx) e IN
             group_carrier (rh_resonance_lane_group (q EXP (j + 1)) n)) /\
    (!e. e IN rh_view_carrier V
         ==> erh_digit_sum_residue (Q:(A)erh_digit_prime_data) j n w e IN
             group_carrier (rh_resonance_lane_group (q EXP j) n)) /\
    (!e. e IN rh_view_carrier (W:(real^2)view)
         ==> (Y:idx->idx) e IN group_carrier (rh_resonance_lane_group q n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `e:idx` THEN
    DISCH_TAC THENL
     [EXPAND_TAC "X";
      ALL_TAC;
      EXPAND_TAC "Y" THEN
      MATCH_MP_TAC ERH_DIGIT_SUM_SUCCESSOR_RES_CODE_IN THEN
      EXISTS_TAC `kh:A ring` THEN ASM_SIMP_TAC[]] THEN
    REWRITE_TAC[erh_digit_sum_residue] THEN
    ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_IN; ERH_DIGIT_SUM_SUCCESSOR_RED_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `Jq:plane_price_int`;
    `rh_resonance_lane_group q n`;
    `rh_resonance_lane_group (q EXP (j + 1)) n`;
    `rh_resonance_lane_group (q EXP j) n`;
    `fm:idx->idx`; `gm:idx->idx`;
    `V:(real^2)view`; `W:(real^2)view`; `X:idx->idx`; `Y:idx->idx`;
    `{i:num | i < 3}`; `rh_read_frame_shares r`]
   RH_DIGIT_SUM_EXISTS_CARRY_READ_COST_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["fm"; "gm"] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM rh_read_frame_f]] THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> (gm:idx->idx) ((X:idx->idx) e) =
            erh_digit_sum_residue (Q:(A)erh_digit_prime_data) j n w e`
  (fun th -> MAP_EVERY (fun l ->
     ASSUME_TAC(REWRITE_RULE[ETA_AX] (MATCH_MP l th)))
    [INST_TYPE [`:num`,`:B`] RH_DIGIT_SUM_DIAGONAL_READ_CONGR;
     INST_TYPE [`:int`,`:A`] RH_DIGIT_SUM_DIAGONAL_READ_COST_CONGR;
     INST_TYPE [`:num`,`:B`] RH_READ_COST_COMPARISON_SHARES_CONGR]) THENL
   [X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["gm"; "X"] THEN
    ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_TRUNC_RESIDUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN rh_view_carrier (rh_view_prod V W:(real^2)view)
        ==> group_mul (rh_resonance_lane_group (q EXP (j + 1)) n)
              ((X:idx->idx) (ixfst t)) ((fm:idx->idx) ((Y:idx->idx) (ixsnd t))) =
            erh_digit_sum_residue (Q:(A)erh_digit_prime_data) (j + 1) n
              (\i t. ring_add kh ((w:num->idx->A) i (ixfst t))
                       (ring_mul kh (erh_digit_prime_beta Q j)
                          ((ob:num->idx->A) i (ixsnd t)))) t`
  (ASSUME_TAC o REWRITE_RULE[ETA_AX] o MATCH_MP
    (INST_TYPE [`:int`,`:A`] RH_DIGIT_SUM_DIAGONAL_READ_COST_CONGR)) THENL
   [X_GEN_TAC `t:idx` THEN REWRITE_TAC[RH_VIEW_REL_PROD] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
    MAP_EVERY EXPAND_TAC ["fm"; "X"; "Y"] THEN
    UNDISCH_TAC `erh_digit_prime_q (Q:(A)erh_digit_prime_data) = q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ERH_DIGIT_SUM_SUCCESSOR_DEEP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cost"))) THEN
  MP_TAC(ISPECL
   [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `q:num`; `sa:num#real`;
    `s:rh_scale`; `Jq:plane_price_int`; `D:num`;
    `r:(real^2->bool)#(num->real^2->bool)`; `j:num`; `W:(real^2)view`;
    `n:num`; `ob:num->idx->A`;
    `rh_view_read {i:num | i < 3} (rh_resonance_lane_group (q EXP j) n) V
       (erh_digit_sum_residue (Q:(A)erh_digit_prime_data) j n w)
       (rh_read_frame_shares r)`;
    `u:idx->idx`] ERH_DIGIT_SUM_SUCCESSOR_COLLECT) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_READ; RH_SHARES_FINITE; RH_SHARES_NONEMPTY] THEN
  REMOVE_THEN "cost" MP_TAC THEN EXPAND_TAC "Y" THEN ASM_SMT_TAC[]);;

let ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED = prove
 (`!(kh:A ring) x y.
        x IN ring_carrier(ring_of_integers kh) /\
        y IN ring_carrier(ring_of_integers kh)
        ==> ring_add kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_mul kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_sub kh x y IN ring_carrier(ring_of_integers kh)`,
  ASM_SMT_TAC[RING_ADD; RING_MUL; RING_SUB; RING_OF_INTEGERS]);;

let ERH_DIGIT_SUM_SUCCESSOR_RED_ADD = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) N x y.
        erh_digit_prime kh Q /\
        x IN ring_carrier(ring_of_integers kh) /\
        y IN ring_carrier(ring_of_integers kh)
        ==> erh_digit_prime_red Q N (ring_add kh x y) =
            (erh_digit_prime_red Q N x + erh_digit_prime_red Q N y) rem
            &(erh_digit_prime_q Q EXP N)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `N:num` o MATCH_MP ERH_DIGIT_PRIME_RED_HOM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; INTEGER_MOD_RING_CLAUSES]);;

let ERH_DIGIT_SUM_SUCCESSOR_READ_STEP = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q sa s Jq D r j (W:(real^2)view)
    n (ob:num->idx->A) (z:num->idx->A) (V:(real^2)view) (w:num->idx->A).
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q /\
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_cold_price (integer_mod_ring q) Jq /\
        rh_read_frame r /\ rh_read_frame_good r /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        erh_saturation Q Jq D s j (rh_read_frame_f r) W n ob /\
        (!i e. i < n /\ e IN rh_view_carrier V
               ==> w i e IN ring_carrier(ring_of_integers kh)) /\
        (!i e. i < n /\ e IN rh_view_carrier W
               ==> ob i e IN ring_carrier(ring_of_integers kh) /\
                   z i e IN ring_carrier(ring_of_integers kh)) /\
        (!i. i < n
             ==> rh_view_knows W q
                   (ring_additive_group
                      (integer_mod_ring (q EXP rh_primes_scale_n s)))
                   (\e. erh_digit_prime_red Q (rh_primes_scale_n s)
                          (ring_sub kh (z i e)
                             (ring_mul kh (erh_digit_prime_beta Q j) (ob i e))))
                   (rh_profile_fun (rh_read_frame_f r)))
        ==> rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP j) n) V
              (erh_digit_sum_residue Q j n w) (rh_read_frame_f r) +
            &n * (rh_aperture_mass * log(&q) -
                  rh_digit_tau s j * (&D + log(&q))) <=
            rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP (j + 1)) n) (rh_view_prod V W)
              (erh_digit_sum_residue Q (j + 1) n
                 (\i t. ring_add kh (w i (ixfst t)) (z i (ixsnd t))))
              (rh_read_frame_f r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_SUCCESSOR_COLLECT_LAYER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b:real = c ==> a <= b ==> a <= c`) THEN
  CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q EXP (j + 1) = 0) /\ j + 1 <= rh_primes_scale_n s`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `j IN rh_digit s` THEN REWRITE_TAC[rh_digit; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_EXP_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q EXP (j + 1)`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN
   `!t i. t IN ixprod (rh_view_carrier (V:(real^2)view))
                       (rh_view_carrier (W:(real^2)view)) /\ i < n
                ==> (w:num->idx->A) i (ixfst t) IN ring_carrier(ring_of_integers kh) /\
                    (ob:num->idx->A) i (ixsnd t) IN ring_carrier(ring_of_integers kh) /\
                    (z:num->idx->A) i (ixsnd t) IN ring_carrier(ring_of_integers kh) /\
                    ring_mul kh (erh_digit_prime_beta Q j) (ob i (ixsnd t)) IN
                    ring_carrier(ring_of_integers kh)`
  (LABEL_TAC "ty") THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; ERH_DIGIT_PRIME_BETA_MUL_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:num->idx->A) t.
        (!i. i < n ==> x i t IN ring_carrier(ring_of_integers kh))
        ==> erh_digit_sum_residue (Q:(A)erh_digit_prime_data) (j + 1) n x t IN
            rh_reflection_mirror_words (q EXP (j + 1)) n`
  (LABEL_TAC "resin") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[erh_digit_sum_residue] THEN
    ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_IN; ERH_DIGIT_SUM_SUCCESSOR_RED_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_COLD_PRICE_READ_COST_EQ_OF_SUB_VALID THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY;
    CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS)] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD];
    ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED];
    ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_VALID THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR;
                  CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS)] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_PRIME_Q]; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC
   `\t. rh_resonance_lane_code n
          (RESTRICTION {i:num | i < n}
             (\i. erh_digit_prime_trunc (Q:(A)erh_digit_prime_data) (j + 1)
                    (erh_digit_prime_red Q (rh_primes_scale_n s)
                       (ring_sub kh ((z:num->idx->A) i (ixsnd t))
                          (ring_mul kh (erh_digit_prime_beta Q j)
                             ((ob:num->idx->A) i (ixsnd t)))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_MAP_ANY THEN
    EXISTS_TAC `product_group {i:num | i < n}
      (\i:num. ring_additive_group (integer_mod_ring (q EXP (j + 1))))` THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_IDX_INFINITE;
      REWRITE_RULE[ETA_AX] RH_DIGIT_SUM_SUCCESSOR_PRODUCT_CODE_HOM] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP;
        FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT;
        FINITE_INTEGER_MOD_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_PI THEN
    ASM_SIMP_TAC[int_INFINITE; FINITE_NUMSEG_LT; ABELIAN_RING_ADDITIVE_GROUP;
      RING_ADDITIVE_GROUP; FINITE_INTEGER_MOD_RING] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_MAP THEN EXISTS_TAC
     `ring_additive_group (integer_mod_ring (q EXP rh_primes_scale_n s))` THEN
    GEN_REWRITE_TAC I [TAUT `a /\ b /\ c /\ d <=> d /\ a /\ b /\ c`] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INST [`ixsnd`,`t:idx->idx`] (SPEC_ALL
        (ONCE_REWRITE_RULE[IMP_CONJ_ALT] RH_VIEW_KNOWS_COMAP_OF_LE))) THEN
      REWRITE_TAC[RH_DIGIT_SUM_SUCCESSOR_PROD_LE];
      ASM_SMT_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
        FINITE_INTEGER_MOD_RING; ERH_DIGIT_SUM_SUCCESSOR_EXP_POS;
        GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; ERH_DIGIT_PRIME_TRUNC_HOM]];
    ALL_TAC] THEN
  X_GEN_TAC `t:idx` THEN REWRITE_TAC[RH_VIEW_REL_PROD] THEN DISCH_TAC THEN
  W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhs w,
    `rh_resonance_lane_code n
       (\i. erh_digit_prime_red (Q:(A)erh_digit_prime_data) (j + 1)
              (ring_sub kh ((z:num->idx->A) i (ixsnd t))
                 (ring_mul kh (erh_digit_prime_beta Q j)
                    ((ob:num->idx->A) i (ixsnd t)))))`)) SUBST1_TAC) THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_EQ; RESTRICTION; ERH_DIGIT_PRIME_TRUNC_RED;
     ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_DIV_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED; RH_RESONANCE_LANE_CODE_IN;
     ERH_DIGIT_SUM_SUCCESSOR_RED_IN];
    DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w) -> USE_THEN "mul" (fun th ->
    MP_TAC(PART_MATCH (lhand o rand) th (rhs w)))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED; RH_RESONANCE_LANE_CODE_IN;
     ERH_DIGIT_SUM_SUCCESSOR_RED_IN];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[erh_digit_sum_residue; rh_resonance_lane_code] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_CODE_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE] THEN
  USE_THEN "ty" (MP_TAC o SPECL [`t:idx`; `i:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL
     [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `j + 1`; t]
     ERH_DIGIT_SUM_SUCCESSOR_RED_IN))
   [`ring_add kh ((w:num->idx->A) i (ixfst t))
       (ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
          ((ob:num->idx->A) i (ixsnd t)))`;
    `ring_sub kh ((z:num->idx->A) i (ixsnd t))
       (ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
          ((ob:num->idx->A) i (ixsnd t)))`] THEN
  ASM_SIMP_TAC[ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_NUM_ADD_MOD] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `j + 1`;
                 `ring_add kh ((w:num->idx->A) i (ixfst t))
                    (ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
                       ((ob:num->idx->A) i (ixsnd t)))`;
                 `ring_sub kh ((z:num->idx->A) i (ixsnd t))
                    (ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
                       ((ob:num->idx->A) i (ixsnd t)))`]
    ERH_DIGIT_SUM_SUCCESSOR_RED_ADD) THEN
  ASM_SIMP_TAC[ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(w:num->idx->A) i (ixfst t) IN ring_carrier kh /\
    (z:num->idx->A) i (ixsnd t) IN ring_carrier kh /\
    erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j IN ring_carrier kh /\
    (ob:num->idx->A) i (ixsnd t) IN ring_carrier kh`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; ERH_DIGIT_PRIME_BETA_IN];
    ALL_TAC] THEN
  CONV_TAC RING_RULE);;

let ERH_DIGIT_SUM_SUCCESSOR_ON_SCHEDULE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) q sa s D j.
        erh_digit_prime kh Q /\ erh_digit_prime_q Q = q /\
        rh_primes_scale q sa s /\ j IN rh_digit s
        ==> rh_digit_sum_quota q s D (j + 1) + &D / rh_digit_big_r s j <=
            rh_digit_sum_quota q s D j +
            (rh_aperture_mass * log(&q) -
             rh_digit_tau s j * (&D + log(&q)))`,
  ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_ON_SCHEDULE; RH_DIGIT_PRIME; ERH_DIGIT_PRIME_PRIME_Q]);;

let ERH_DIGIT_SUM_SUCCESSOR_LOW_SUM = prove
 (`!(V:(real^2)view) n J J' (la:idx->(A)erh_low) (lb:idx->(A)erh_low) M B M' B'.
        erh_low_ok V n J la M B /\ erh_low_ok V n J' lb M' B' /\
        &0 <= B /\ &0 <= B'
        ==> erh_low_ok V n (ixsum J J') (ixcase la lb) (M + M') (B + B')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_low_ok] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_DIGIT_SUM_SUCCESSOR_FORALL_IXSUM;
               TR_BASIC_IXCASE; RH_DIGIT_SUM_SUCCESSOR_SUM_IXSUM;
               TR_BASIC_CARD_IXSUM] THEN
  ASM_SMT_TAC[]);;

let ERH_DIGIT_SUM_SUCCESSOR_CHARGE_SUM = prove
 (`!(Q:(A)erh_digit_prime_data) J J' (la:idx->(A)erh_low) (lb:idx->(A)erh_low).
        FINITE J /\ FINITE J'
        ==> erh_charge Q (ixsum J J') (ixcase la lb) =
            erh_charge Q J la + erh_charge Q J' lb`,
  SIMP_TAC[erh_charge; RH_DIGIT_SUM_SUCCESSOR_SUM_IXSUM; TR_BASIC_IXCASE]);;

let ERH_DIGIT_SUM_SUCCESSOR_WITH_LOWS_CARRIER = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low).
        FINITE J
        ==> rh_view_carrier (erh_view_with_lows Q V J lows) = rh_view_carrier V`,
  SIMP_TAC[ERH_VIEW_REL_WITH_LOWS]);;

let ERH_DIGIT_SUM_SUCCESSOR_WITH_FINAL_CARRIER = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low) n (y:num->idx->A).
        FINITE J
        ==> rh_view_carrier (erh_view_with_final Q V J lows n y) =
            rh_view_carrier V`,
  SIMP_TAC[erh_view_with_final; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
           ERH_VIEW_REL_WITH_LOWS; INTER_IDEMPOT]);;

let ERH_DIGIT_SUM_SUCCESSOR_FINAL_PROD = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (W:(real^2)view) J J'
    (a:idx->(A)erh_low) (b:idx->(A)erh_low) n (y:num->idx->A).
        FINITE J /\ FINITE J'
        ==> erh_view_with_final Q (rh_view_prod V W) (ixsum J J')
              (ixcase (\i. erh_low_comap (a i) ixfst)
                      (\i. erh_low_comap (b i) ixsnd))
              n (\i t. y i (ixfst t)) =
            rh_view_prod (erh_view_with_final Q V J a n y)
                         (erh_view_with_lows Q W J' b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_VIEW_EXT; erh_view_with_final; RH_VIEW_REL_SUP;
    RH_VIEW_REL_COPY; ERH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXSUM;
    INTER_IDEMPOT; IMP_CONJ; RH_DIGIT_SUM_SUCCESSOR_FORALL_IXSUM; TR_BASIC_IXCASE;
    ERH_LOW_DEST_COMAP; ERH_LOW_RES_COMAP] THEN
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]);;

let ERH_DIGIT_SUM_SUCCESSOR_TAG = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) s (V:(real^2)view)
    (W:(real^2)view) J J' (a:idx->(A)erh_low) (b:idx->(A)erh_low) n
    (y:num->idx->A) (w:num->idx->A) (z:num->idx->A).
     (!i e. i < n /\ e IN rh_view_carrier V
            ==> y i e IN ring_carrier(ring_of_integers kh) /\
                w i e IN ring_carrier(ring_of_integers kh)) /\
     (!i e. i < n /\ e IN rh_view_carrier W
            ==> z i e IN ring_carrier(ring_of_integers kh)) /\
     (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l /\
        erh_tag_test_good s k spec red ph l V J a
        ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (erh_core_test_eval red ph
                           (\e. ring_sub kh (w i e) (y i e)))
                        (rh_momentum_of P)) /\
     (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier W) red ph l /\
        erh_tag_test_good s k spec red ph l W J' b
        ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (erh_core_test_eval red ph (z i))
                        (rh_momentum_of P))
     ==> (!(k:K ring) (A:B ring) alg spec red ph l.
            rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
            erh_tag_test kh Q s k A alg (rh_view_carrier (rh_view_prod V W))
              red ph l /\
            erh_tag_test_good s k spec red ph l (rh_view_prod V W)
              (ixsum J J')
              (ixcase (\i. erh_low_comap (a i) ixfst)
                      (\i. erh_low_comap (b i) ixsnd))
            ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                      ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                            (erh_core_test_eval red ph
                               (\e. ring_sub kh
                                      (ring_add kh (w i (ixfst e))
                                                   (z i (ixsnd e)))
                                      (y i (ixfst e))))
                            (rh_momentum_of P))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tyV") (CONJUNCTS_THEN2
    (LABEL_TAC "tyW") (CONJUNCTS_THEN2 (LABEL_TAC "prog")
    (LABEL_TAC "dig")))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [erh_tag_test]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `erh_tag_test_good s (k:K ring) (spec:num->B->momentum->bool) (red:A->K)
      (rh_core_test_project (ph:(idx->K)->B) ixfst) l
      (V:(real^2)view) (J:idx->bool) (a:idx->(A)erh_low) /\
    erh_tag_test_good s k spec red (rh_core_test_project ph ixsnd) l
      (W:(real^2)view) (J':idx->bool) (b:idx->(A)erh_low)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:idx`,`:I`; `:idx`,`:M`]
      ERH_TAG_TEST_GOOD_PROJECT_OF_MEM) THEN
    ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_PROD_LE; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  MAP_EVERY (fun (l,f) -> REMOVE_THEN l (MP_TAC o SPECL
     [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
      `red:A->K`; mk_comb(`rh_core_test_project (ph:(idx->K)->B)`,f);
      `l:real`]))
   ["prog",`ixfst`; "dig",`ixsnd`] THEN
  ASM_SIMP_TAC[ERH_CORE_TEST_PROJECT_EVAL] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (rh_view_prod V W:(real^2)view)
        ==> ring_sub kh ((w:num->idx->A) i (ixfst e))
                        ((y:num->idx->A) i (ixfst e)) IN
            ring_carrier(ring_of_integers kh) /\
            (z:num->idx->A) i (ixsnd e) IN ring_carrier(ring_of_integers kh) /\
            w i (ixfst e) IN ring_carrier kh /\
            y i (ixfst e) IN ring_carrier kh /\
            z i (ixsnd e) IN ring_carrier kh`
  (LABEL_TAC "typ") THENL
   [ASM_SMT_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPROD_FST_SND; RING_OF_INTEGERS_SUBSET;
     ERH_DIGIT_SUM_SUCCESSOR_O_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_sub kh (ring_add kh ((w:num->idx->A) i (ixfst e))
                                    ((z:num->idx->A) i (ixsnd e)))
                       ((y:num->idx->A) i (ixfst e))) =
    erh_core_test_eval red ph
      (\e. ring_add kh (ring_sub kh (w i (ixfst e)) (y i (ixfst e)))
                       (z i (ixsnd e)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[erh_core_test_eval] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] ERH_CORE_TEST_PH_CONG)) THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    RING_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_DIGIT_SUM_PASS_ADD THEN
  ASM_SMT_TAC[ERH_TAG_TEST_PROJECT; RH_VIEW_REL_PROD; TR_BASIC_IXPROD_FST_SND]);;

let ERH_DIGIT_SUM_ATTAINABLE_STEP = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa s H Jq D r n j
    (W:(real^2)view) (J':idx->bool)
    (b:idx->(A)erh_low) (ob:num->idx->A) (z:num->idx->A)
    (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        rh_read_frame r /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        FINITE J' /\
        (!i. i IN J' ==> erh_low kh Q (rh_view_carrier W) (b i)) /\
        erh_digit_sum_attainable kh Q s H Jq D r n j kty bty /\
        erh_digit_sum_fits kh Q D s /\ rh_read_frame_good r /\
        erh_full_digit kh Q H Jq D s j (rh_read_frame_f r) W J' b n ob z
                       kty bty
        ==> erh_digit_sum_attainable kh Q s H Jq D r n (j + 1) kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `V:(real^2)view` (X_CHOOSE_THEN `J:idx->bool`
    (X_CHOOSE_THEN `a:idx->(A)erh_low` (X_CHOOSE_THEN `y:num->idx->A`
    (X_CHOOSE_THEN `w:num->idx->A` STRIP_ASSUME_TAC)))) o
    GEN_REWRITE_RULE I [erh_digit_sum_attainable]) THEN
  REWRITE_TAC[erh_digit_sum_attainable] THEN
  EXISTS_TAC `rh_view_prod V W:(real^2)view` THEN
  EXISTS_TAC `ixsum (J:idx->bool) J'` THEN
  EXISTS_TAC `ixcase (\i. erh_low_comap ((a:idx->(A)erh_low) i) ixfst)
                     (\i. erh_low_comap ((b:idx->(A)erh_low) i) ixsnd)` THEN
  EXISTS_TAC `\i t. (y:num->idx->A) i (ixfst t)` THEN
  EXISTS_TAC `\i t. ring_add kh ((w:num->idx->A) i (ixfst t))
                                ((z:num->idx->A) i (ixsnd t))` THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD;
               TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FINITE_IXSUM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RH_DIGIT_SUM_SUCCESSOR_FORALL_IXSUM; TR_BASIC_IXCASE] THEN
    ASM_SMT_TAC[ERH_LOW_COMAP; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MAP_EVERY (fun d -> FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    GEN_REWRITE_RULE I [d])) [erh_full_digit; erh_digit_sum_progress] THEN
  REWRITE_TAC[erh_digit_sum_progress] THEN
  SUBGOAL_THEN
   `!i e. i < n /\ e IN rh_view_carrier (V:(real^2)view)
          ==> (y:num->idx->A) i e IN ring_carrier(ring_of_integers kh) /\
              (w:num->idx->A) i e IN ring_carrier(ring_of_integers kh)`
  (LABEL_TAC "tyV") THENL
   [ASM_SMT_TAC[erh_width_le];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i e. i < n /\ e IN rh_view_carrier (W:(real^2)view)
          ==> (z:num->idx->A) i e IN ring_carrier(ring_of_integers kh)`
  (LABEL_TAC "tyW") THENL
   [ASM_SMT_TAC[erh_width_le];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    MATCH_MP_TAC ERH_DIGIT_SUM_SUCCESSOR_LOW_SUM THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ERH_LOW_OK_PULL; RH_DIGIT_SUM_SUCCESSOR_PROD_LE];
      ASM_SIMP_TAC[ERH_LOW_OK_PULL; RH_DIGIT_SUM_SUCCESSOR_PROD_LE];
      MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POS; REAL_POW_LE];
      SIMP_TAC[REAL_POS; REAL_POW_LE]];
    ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_PROD];
    ASM_SMT_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPROD_FST_SND; ERH_WIDTH_LE_ADD_OF_LE; RING_OF_INTEGERS;
      erh_digit_sum_fits];
    MATCH_MP_TAC ERH_DIGIT_SUM_SUCCESSOR_TAG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_DIGIT_SUM_SUCCESSOR_FINAL_PROD;
    ERH_DIGIT_SUM_SUCCESSOR_CHARGE_SUM; ERH_CHARGE_COMAP;
    ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`] RH_PRICE_CENTER_PROD;
    RH_DIGIT_SUM_SUCCESSOR_COLD_FLEX; ERH_DIGIT_SUM_SUCCESSOR_WITH_FINAL_CARRIER;
    ERH_DIGIT_SUM_SUCCESSOR_WITH_LOWS_CARRIER] THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`;
                `erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                `sa:num#real`; `s:rh_scale`; `Jq:plane_price_int`; `D:num`;
                `r:(real^2->bool)#(num->real^2->bool)`; `j:num`;
                `erh_view_with_lows (Q:(A)erh_digit_prime_data) W
                   (J':idx->bool) (b:idx->(A)erh_low)`;
                `n:num`; `ob:num->idx->A`; `z:num->idx->A`;
                `erh_view_with_final (Q:(A)erh_digit_prime_data) V
                   (J:idx->bool) (a:idx->(A)erh_low) n (y:num->idx->A)`;
                `w:num->idx->A`]
    ERH_DIGIT_SUM_SUCCESSOR_READ_STEP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_SUM_SUCCESSOR_WITH_FINAL_CARRIER;
     ERH_DIGIT_SUM_SUCCESSOR_WITH_LOWS_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`;
                `erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                `sa:num#real`; `s:rh_scale`; `D:num`; `j:num`]
    ERH_DIGIT_SUM_SUCCESSOR_ON_SCHEDULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o CONJ (SPEC `n:num` REAL_POS)) THEN
  ASM_SMT_TAC[]);;
