(* ========================================================================= *)
(* Multiplying in one digit tensor advances the ledger. From a ledger at     *)
(* depth j and a full digit circuit for the digit j (on the profile of the   *)
(* read frame), the product of the two tensors (low signals of both, the     *)
(* running signal w + z) is a ledger at depth j + 1                          *)
(* (RH_DIGIT_SUM_ATTAINABLE_STEP).                                           *)
(*                                                                           *)
(* Encoding (RH/rh_digit_sum_invariant.ml and                                *)
(* RH/rh_comparison_digit_circuit.ml): the price that is read is Jq, over    *)
(* the field integer_mod_ring q (type int); H only enters through its        *)
(* central price; the typing of the parameters is explicit                   *)
(* (rh_digit_prime q, rh_primes_scale q sa s, the digit j IN rh_digit s,     *)
(* the cold prices, rh_read_frame r); the digit circuit lives on a view W    *)
(* (with a FINITE nonempty carrier) with low signals b on a FINITE set       *)
(* J':idx->bool (valid low signals on the carrier of W), observable ob and   *)
(* tagged signal z; its constant is D and its profile rh_read_frame_f r.     *)
(* The index set of the digit circuit is a set of idx, as in                 *)
(* rh_has_digit_circuits.                                                    *)
(* The lemmas RH_DIGIT_SUM_SUCCESSOR_... (credit and due estimates, the      *)
(* read step, low sums) are internal.                                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_comparison_aperture_mass.ml";;
needs "RH/rh_comparison_digit_circuit.ml";;
needs "RH/rh_digit_sum_exact_sequence.ml";;
needs "RH/rh_digit_sum_invariant.ml";;
needs "RH/rh_digit_sum_triangular.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_primes_digit_residue.ml";;
needs "RH/rh_read_cost_comparison.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_read_soundness.ml";;
needs "RH/rh_read_cost_bounds.ml";;
needs "RH/rh_read_free_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_DIGIT_SUM_SUCCESSOR_CODE_EQ = prove
 (`!n (b:num->num) b'.
        (!i. i < n ==> b i = b' i)
        ==> rh_reflection_mirror_word_code n b = rh_reflection_mirror_word_code n b'`,
  SIMP_TAC[RH_REFLECTION_MIRROR_WORD_CODE_INJ]);;

let RH_DIGIT_SUM_SUCCESSOR_LANE_HOM = prove
 (`!M1 M2 n (fm:int->int).
        ~(M1 = 0) /\ ~(M2 = 0) /\
        (!a. a < M1 ==> &0 <= fm (&a) /\ fm (&a) < &M2) /\
        (!a b. a < M1 /\ b < M1
               ==> fm (&((a + b) MOD M1)) = (fm (&a) + fm (&b)) rem &M2)
        ==> group_homomorphism
              (rh_resonance_lane_group M1 n, rh_resonance_lane_group M2 n)
              (\w. rh_resonance_lane_code n
                     (\i. fm (&(rh_reflection_mirror_word_of n w i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M1:num`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  MP_TAC(SPECL [`M2:num`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN
   `!w. w IN rh_reflection_mirror_words M1 n
        ==> rh_resonance_lane_code n
              (\i. (fm:int->int) (&(rh_reflection_mirror_word_of n w i))) IN
            rh_reflection_mirror_words M2 n /\
            (!i. i < n
                 ==> rh_reflection_mirror_word_of n
                       (rh_resonance_lane_code n
                          (\i. fm (&(rh_reflection_mirror_word_of n w i)))) i =
                     num_of_int (fm (&(rh_reflection_mirror_word_of n w i))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_lane_code; RH_REFLECTION_MIRROR_WORD_OF_CODE;
     RH_RESONANCE_LANE_CODE_MEM; RH_REFLECTION_MIRROR_WORDS; INT_OF_NUM_LT;
     INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:idx`; `w:idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_lane_code] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_CODE_EQ THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE; RH_REFLECTION_MIRROR_WORDS;
    INT_OF_NUM_REM]);;

let RH_DIGIT_SUM_SUCCESSOR_WORD_EQ = prove
 (`!m n w w'.
        w IN rh_reflection_mirror_words m n /\
        w' IN rh_reflection_mirror_words m n /\
        (!i. i < n ==> rh_reflection_mirror_word_of n w i =
                       rh_reflection_mirror_word_of n w' i)
        ==> w = w'`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_WORD_CODE_INJ]);;

let RH_DIGIT_SUM_SUCCESSOR_DIGIT_LT = prove
 (`!m n w i. w IN rh_reflection_mirror_words m n /\ i < n
             ==> rh_reflection_mirror_word_of n w i < m`,
  SMT_TAC[RH_REFLECTION_MIRROR_WORDS]);;

let RH_DIGIT_SUM_SUCCESSOR_LANE_DIGIT = prove
 (`!n (y:num->int) i.
        i < n
        ==> rh_reflection_mirror_word_of n (rh_resonance_lane_code n y) i =
            num_of_int (y i)`,
  SIMP_TAC[rh_resonance_lane_code; RH_REFLECTION_MIRROR_WORD_OF_CODE]);;

let RH_DIGIT_SUM_SUCCESSOR_LANE_INJ = prove
 (`!M1 n (fm:int->int).
        (!a. a < M1 ==> &0 <= fm (&a)) /\
        (!a b. a < M1 /\ b < M1 /\ fm (&a) = fm (&b) ==> a = b)
        ==> !v w. v IN rh_reflection_mirror_words M1 n /\
                  w IN rh_reflection_mirror_words M1 n /\
                  rh_resonance_lane_code n
                    (\i. fm (&(rh_reflection_mirror_word_of n v i))) =
                  rh_resonance_lane_code n
                    (\i. fm (&(rh_reflection_mirror_word_of n w i)))
                  ==> v = w`,
  ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_WORD_EQ; RH_DIGIT_SUM_SUCCESSOR_DIGIT_LT;
    RH_DIGIT_SUM_SUCCESSOR_LANE_DIGIT]);;

let RH_DIGIT_SUM_SUCCESSOR_LANE_SURJ = prove
 (`!M1 M2 n (fm:int->int).
        (!a. a < M1 ==> &0 <= fm (&a) /\ fm (&a) < &M2) /\
        (!c. c < M2 ==> ?a. a < M1 /\ fm (&a) = &c)
        ==> IMAGE (\w. rh_resonance_lane_code n
                         (\i. fm (&(rh_reflection_mirror_word_of n w i))))
                  (rh_reflection_mirror_words M1 n) =
            rh_reflection_mirror_words M2 n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  X_GEN_TAC `w:idx` THEN EQ_TAC THENL
   [ASM_SMT_TAC[rh_resonance_lane_code; RH_RESONANCE_LANE_CODE_MEM;
     RH_DIGIT_SUM_SUCCESSOR_DIGIT_LT];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `?a. !i. i < n ==> a i < M1 /\
                     (fm:int->int) (&(a i)) =
                     &(rh_reflection_mirror_word_of n w i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_DIGIT_LT];
    ALL_TAC] THEN
  EXISTS_TAC `rh_reflection_mirror_word_code n a` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_WORD_EQ THEN
    ASM_SMT_TAC[rh_resonance_lane_code; RH_RESONANCE_LANE_CODE_MEM;
      RH_REFLECTION_MIRROR_WORD_OF_CODE];
    MATCH_MP_TAC RH_RESONANCE_LANE_CODE_MEM THEN ASM_SIMP_TAC[]]);;

let RH_DIGIT_SUM_SUCCESSOR_LANE_EXACT = prove
 (`!M0 M1 M2 n (f:int->int) (g:int->int).
        ~(M0 = 0) /\ ~(M1 = 0) /\ ~(M2 = 0) /\
        (!a. a < M0 ==> &0 <= f (&a) /\ f (&a) < &M1) /\
        (!b. b < M1 ==> &0 <= g (&b)) /\
        (!b. b < M1 ==> (g (&b) = &0 <=> ?a. a < M0 /\ f (&a) = &b))
        ==> !B. B IN rh_reflection_mirror_words M1 n
                ==> (rh_resonance_lane_code n
                       (\i. g (&(rh_reflection_mirror_word_of n B i))) =
                     group_id (rh_resonance_lane_group M2 n) <=>
                     ?A. A IN group_carrier (rh_resonance_lane_group M0 n) /\
                         rh_resonance_lane_code n
                           (\i. f (&(rh_reflection_mirror_word_of n A i))) = B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `B:idx` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`M0:num`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  MP_TAC(SPECL [`M2:num`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_resonance_lane_code;
    RH_REFLECTION_MIRROR_WORD_CODE_INJ] THEN
  SUBGOAL_THEN
   `(!i. i < n
         ==> num_of_int ((g:int->int) (&(rh_reflection_mirror_word_of n B i))) = 0) <=>
    (!i. i < n ==> ?a. a < M0 /\
                       (f:int->int) (&a) = &(rh_reflection_mirror_word_of n B i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_DIGIT_LT];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `?a. !i. i < n ==> a i < M0 /\
                       (f:int->int) (&(a i)) =
                       &(rh_reflection_mirror_word_of n B i)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `rh_reflection_mirror_word_code n a` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_LANE_CODE_MEM THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_WORD_EQ THEN
    MAP_EVERY EXISTS_TAC [`M1:num`; `n:num`] THEN
    ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_MEM; RH_REFLECTION_MIRROR_WORD_OF_CODE];
    ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_DIGIT_LT; RH_REFLECTION_MIRROR_WORD_OF_CODE]]);;

let RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER = prove
 (`!M x. 0 < M
         ==> (x IN ring_carrier (integer_mod_ring M) <=> &0 <= x /\ x < &M)`,
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM]);;

let RH_DIGIT_SUM_SUCCESSOR_EXP_POS = prove
 (`!q k. rh_digit_prime q ==> 0 < q /\ 0 < q EXP k`,
  MESON_TAC[RH_DIGIT_PRIME_Q_POS; EXP_LT_0; LT_NZ]);;

let RH_DIGIT_SUM_SUCCESSOR_LAYER_SCALAR = prove
 (`!q j. rh_digit_prime q
         ==> (!a. a < q ==> &0 <= rh_digit_prime_layer q j (&a) /\
                            rh_digit_prime_layer q j (&a) < &(q EXP (j + 1))) /\
             (!a b. a < q /\ b < q
                    ==> rh_digit_prime_layer q j (&((a + b) MOD q)) =
                        (rh_digit_prime_layer q j (&a) +
                         rh_digit_prime_layer q j (&b)) rem &(q EXP (j + 1))) /\
             (!a b. a < q /\ b < q /\
                    rh_digit_prime_layer q j (&a) = rh_digit_prime_layer q j (&b)
                    ==> a = b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `j + 1`] RH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_PRIME_LAYER_CARRIER; RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `j:num`; `&a:int`; `&b:int`]
      RH_DIGIT_PRIME_LAYER_ADD) THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; INT_POS; INT_OF_NUM_LT;
      INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_ADD; INT_OF_NUM_REM];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC RH_DIGIT_PRIME_LAYER_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `j:num`] THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; INT_POS; INT_OF_NUM_LT]]);;

let RH_DIGIT_SUM_SUCCESSOR_TRUNC_SCALAR = prove
 (`!q j. rh_digit_prime q
         ==> (!b. b < q EXP (j + 1)
                  ==> &0 <= rh_digit_prime_trunc q j (&b) /\
                      rh_digit_prime_trunc q j (&b) < &(q EXP j)) /\
             (!a b. a < q EXP (j + 1) /\ b < q EXP (j + 1)
                    ==> rh_digit_prime_trunc q j (&((a + b) MOD (q EXP (j + 1)))) =
                        (rh_digit_prime_trunc q j (&a) +
                         rh_digit_prime_trunc q j (&b)) rem &(q EXP j)) /\
             (!c. c < q EXP j
                  ==> ?a. a < q EXP (j + 1) /\
                          rh_digit_prime_trunc q j (&a) = &c) /\
             (!b. b < q EXP (j + 1)
                  ==> &0 <= rh_digit_prime_trunc q j (&b)) /\
             (!b. b < q EXP (j + 1)
                  ==> (rh_digit_prime_trunc q j (&b) = &0 <=>
                       ?a. a < q /\ rh_digit_prime_layer q j (&a) = &b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `j + 1`] RH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  MP_TAC(SPECL [`q:num`; `j:num`] RH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!b. &0 <= rh_digit_prime_trunc q j (&b) /\
                    rh_digit_prime_trunc q j (&b) < &(q EXP j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_digit_prime_trunc];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_digit_prime_trunc; INT_OF_NUM_ADD; INT_OF_NUM_REM; EXP_ADD;
      MOD_MOD; MOD_ADD_MOD];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `j:num`; `j + 1`] RH_DIGIT_PRIME_TRUNC_SURJECTIVE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `j <= j + 1`; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `&c:int`) THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `num_of_int x` THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `j:num`; `&b:int`] RH_DIGIT_PRIME_LAYER_EXACT) THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[]) THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `num_of_int x` THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
      DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `&a:int` THEN ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]]]);;

let RH_DIGIT_SUM_SUCCESSOR_CODED = prove
 (`!q j n.
        rh_digit_prime q
        ==> group_homomorphism
              (rh_resonance_lane_group q n,
               rh_resonance_lane_group (q EXP (j + 1)) n)
              (\w. rh_resonance_lane_code n
                     (\i. rh_digit_prime_layer q j
                            (&(rh_reflection_mirror_word_of n w i)))) /\
            group_homomorphism
              (rh_resonance_lane_group (q EXP (j + 1)) n,
               rh_resonance_lane_group (q EXP j) n)
              (\w. rh_resonance_lane_code n
                     (\i. rh_digit_prime_trunc q j
                            (&(rh_reflection_mirror_word_of n w i)))) /\
            (!v w. v IN group_carrier (rh_resonance_lane_group q n) /\
                   w IN group_carrier (rh_resonance_lane_group q n) /\
                   (\w. rh_resonance_lane_code n
                     (\i. rh_digit_prime_layer q j
                            (&(rh_reflection_mirror_word_of n w i)))) v =
                   (\w. rh_resonance_lane_code n
                     (\i. rh_digit_prime_layer q j
                            (&(rh_reflection_mirror_word_of n w i)))) w
                   ==> v = w) /\
            IMAGE (\w. rh_resonance_lane_code n
                     (\i. rh_digit_prime_trunc q j
                            (&(rh_reflection_mirror_word_of n w i))))
                  (group_carrier (rh_resonance_lane_group (q EXP (j + 1)) n)) =
            group_carrier (rh_resonance_lane_group (q EXP j) n) /\
            (!B. B IN group_carrier (rh_resonance_lane_group (q EXP (j + 1)) n)
                 ==> ((\w. rh_resonance_lane_code n
                     (\i. rh_digit_prime_trunc q j
                            (&(rh_reflection_mirror_word_of n w i)))) B =
                      group_id (rh_resonance_lane_group (q EXP j) n) <=>
                      ?A. A IN group_carrier (rh_resonance_lane_group q n) /\
                          (\w. rh_resonance_lane_code n
                     (\i. rh_digit_prime_layer q j
                            (&(rh_reflection_mirror_word_of n w i)))) A = B))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `j + 1`] RH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  MP_TAC(SPECL [`q:num`; `j:num`] RH_DIGIT_SUM_SUCCESSOR_EXP_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_SUCCESSOR_LAYER_SCALAR) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_SUCCESSOR_TRUNC_SCALAR) THEN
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
    MP_TAC(ISPECL [`q:num`; `n:num`; `rh_digit_prime_layer q j`]
      RH_DIGIT_SUM_SUCCESSOR_LANE_INJ) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[RH_DIGIT_SUM_SUCCESSOR_LAYER_SCALAR]; SIMP_TAC[]];
    MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_LANE_SURJ THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`q:num`; `q EXP (j + 1)`; `q EXP j`; `n:num`;
                   `rh_digit_prime_layer q j`; `rh_digit_prime_trunc q j`]
      RH_DIGIT_SUM_SUCCESSOR_LANE_EXACT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[RH_RESONANCE_LANE_GROUP]]]);;

let RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_REM = prove
 (`!M n (x:num->int).
        ~(M = 0)
        ==> rh_resonance_lane_code n (\i. x i rem &M) IN
            rh_reflection_mirror_words M n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_LANE_CODE_IN THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT; LT_NZ]);;

let RH_DIGIT_SUM_SUCCESSOR_COLLECT_ARITH = prove
 (`!N A L tw D R m RW RC_r.
        &0 < L /\ &0 < tw /\ tw pow 2 = inv R /\ m <= &1 /\ &0 <= N /\
        N * (tw * A * L - D / R) <= RW /\
        RW <= tw * (RC_r + (N * L) * tw * m)
        ==> N * (A * L - tw * (D + L)) <= RC_r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `D / R = D * tw pow 2`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[real_div]; ALL_TAC] THEN
  UNDISCH_THEN `tw pow 2 = inv R` (K ALL_TAC) THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `tw:real` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (N * L * tw pow 2) * (&1 - m)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_DIGIT_SUM_SUCCESSOR_COLLECT = prove
 (`!q sa s Jq D r j (W:(real^2)view) n (ob:num->idx->int)
    (V:(real^2)view) (u:idx->idx).
        rh_digit_prime q /\ rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_cold_price (integer_mod_ring q) Jq /\
        rh_read_frame_good r /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        rh_saturation q Jq D s j (rh_read_frame_f r) W n ob /\
        (!e. e IN rh_view_carrier V
             ==> u e IN group_carrier (rh_resonance_lane_group q n))
        ==> &n * (rh_aperture_mass * log(&q) -
                  rh_digit_tau s j * (&D + log(&q))) <=
            rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group q n) (rh_view_prod V W)
              (\t. group_mul (rh_resonance_lane_group q n) (u (ixfst t))
                     (rh_resonance_lane_code n
                        (\i. rh_digit_prime_res q (ob i (ixsnd t)))))
              (rh_read_frame_f r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_DIGIT_PRIME_Q_POS; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `Jq:plane_price_int`;
    `rh_resonance_lane_group q n`; `V:(real^2)view`; `W:(real^2)view`;
    `u:idx->idx`;
    `\e:idx. rh_resonance_lane_code n
               (\i. rh_digit_prime_res q ((ob:num->idx->int) i e))`;
    `rh_read_frame_f r`; `rh_digit_tau s j`]
   RH_DIGIT_SUM_READ_COST_ADD_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS); rh_digit_prime_res;
      RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_REM] THEN
    ASM_SMT_TAC[RH_DIGIT_TAU_POS; RH_DIGIT_TAU_LE_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2(SPEC_ALL RH_REFLECTION_MIRROR_WORDS));
    GSYM REAL_OF_NUM_POW; LIB_RLOG_POS; REAL_POW_LT; LOG_POW; REAL_OF_NUM_LT;
    LT_NZ] THEN
  ASM_SMT_TAC[rh_saturation; rh_profile_mass; RH_APERTURE_PROFILE_INTEGRAL_LE_ONE;
    RH_PROFILE_INTEGRABLE; rh_read_frame_good; RH_DIGIT_TAU_SQ; RH_DIGIT_TAU_POS;
    RH_DIGIT_SUM_LOG_Q_POS; RH_DIGIT_SUM_SUCCESSOR_COLLECT_ARITH]);;

let RH_DIGIT_SUM_SUCCESSOR_RED_NONNEG = prove
 (`!q k x. rh_digit_prime q ==> &0 <= rh_digit_prime_red q k x`,
  ASM_SMT_TAC[rh_digit_prime_red; RH_DIGIT_SUM_SUCCESSOR_EXP_POS]);;

let RH_DIGIT_SUM_SUCCESSOR_RES_NONNEG = prove
 (`!q x. rh_digit_prime q ==> &0 <= rh_digit_prime_res q x`,
  ASM_SMT_TAC[rh_digit_prime_res; RH_DIGIT_SUM_SUCCESSOR_EXP_POS]);;

let RH_DIGIT_SUM_SUCCESSOR_NUM_ADD_MOD = prove
 (`!a b M. &0 <= a /\ &0 <= b
           ==> (num_of_int a + num_of_int b) MOD M =
               num_of_int ((a + b) rem &M)`,
  ASM_SMT_TAC[INT_OF_NUM_REM]);;

let RH_DIGIT_SUM_SUCCESSOR_TRUNC_RESIDUE = prove
 (`!q j n (w:num->idx->int).
        rh_digit_prime q
        ==> (\e. rh_resonance_lane_code n
                   (\i. rh_digit_prime_trunc q j
                          (&(rh_reflection_mirror_word_of n
                               (rh_digit_sum_residue q (j + 1) n w e) i)))) =
            rh_digit_sum_residue q j n w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; rh_digit_sum_residue] THEN
  ASM_SMT_TAC[rh_resonance_lane_code; RH_DIGIT_SUM_SUCCESSOR_CODE_EQ;
    RH_REFLECTION_MIRROR_WORD_OF_CODE; RH_DIGIT_SUM_SUCCESSOR_RED_NONNEG;
      RH_DIGIT_PRIME_TRUNC_RED]);;

let RH_DIGIT_SUM_SUCCESSOR_DEEP = prove
 (`!q j n (w:num->idx->int) (ob:num->idx->int).
        rh_digit_prime q
        ==> (\ab. group_mul (rh_resonance_lane_group (q EXP (j + 1)) n)
                    (rh_digit_sum_residue q (j + 1) n w (ixfst ab))
                    (rh_resonance_lane_code n
                       (\i. rh_digit_prime_layer q j
                              (&(rh_reflection_mirror_word_of n
                                   (rh_resonance_lane_code n
                                      (\i. rh_digit_prime_res q
                                             (ob i (ixsnd ab)))) i))))) =
            rh_digit_sum_residue q (j + 1) n
              (\i t. w i (ixfst t) + rh_digit_prime_beta q j * ob i (ixsnd t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:idx` THEN
  SUBGOAL_THEN `~(q EXP (j + 1) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_DIGIT_SUM_SUCCESSOR_EXP_POS; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`q EXP (j + 1)`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (last(CONJUNCTS th)) o lhand o snd)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[rh_digit_sum_residue; rh_digit_prime_red;
        RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_REM];
      ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_IN; RH_DIGIT_PRIME_LAYER_CARRIER;
        RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_digit_sum_residue; rh_resonance_lane_code] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_CODE_EQ THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE; RH_DIGIT_SUM_SUCCESSOR_RES_NONNEG;
    RH_DIGIT_PRIME_LAYER_RES;
    RH_DIGIT_SUM_SUCCESSOR_NUM_ADD_MOD; rh_digit_prime_red; INT_ADD_REM]);;

let RH_DIGIT_SUM_SUCCESSOR_COLLECT_LAYER = prove
 (`!q sa s Jq D r j (W:(real^2)view) n (ob:num->idx->int)
    (V:(real^2)view) (w:num->idx->int).
        rh_digit_prime q /\ rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_cold_price (integer_mod_ring q) Jq /\
        rh_read_frame r /\ rh_read_frame_good r /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        rh_saturation q Jq D s j (rh_read_frame_f r) W n ob
        ==> rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP j) n) V
              (rh_digit_sum_residue q j n w) (rh_read_frame_f r) +
            &n * (rh_aperture_mass * log(&q) -
                  rh_digit_tau s j * (&D + log(&q))) <=
            rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP (j + 1)) n) (rh_view_prod V W)
              (rh_digit_sum_residue q (j + 1) n
                 (\i t. w i (ixfst t) +
                        rh_digit_prime_beta q j * ob i (ixsnd t)))
              (rh_read_frame_f r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`q:num`; t; `n:num`; `w:num->idx->int`;
      `r:(real^2->bool)#(num->real^2->bool)`] RH_DIGIT_SUM_LANE_SETTING))
   [`j:num`; `j + 1`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_SUCCESSOR_CODED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `Jq:plane_price_int`;
    `rh_resonance_lane_group q n`;
    `rh_resonance_lane_group (q EXP (j + 1)) n`;
    `rh_resonance_lane_group (q EXP j) n`;
    `\w. rh_resonance_lane_code n
           (\i. rh_digit_prime_layer q j
                  (&(rh_reflection_mirror_word_of n w i)))`;
    `\w. rh_resonance_lane_code n
           (\i. rh_digit_prime_trunc q j
                  (&(rh_reflection_mirror_word_of n w i)))`;
    `V:(real^2)view`; `W:(real^2)view`;
    `rh_digit_sum_residue q (j + 1) n w`;
    `\e:idx. rh_resonance_lane_code n
               (\i. rh_digit_prime_res q ((ob:num->idx->int) i e))`;
    `{i:num | i < 3}`; `rh_read_frame_shares r`]
   RH_DIGIT_SUM_EXISTS_CARRY_READ_COST_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_LANE_GROUP; rh_digit_prime_res;
                 CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS);
                 RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_REM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM rh_read_frame_f; RH_DIGIT_SUM_SUCCESSOR_TRUNC_RESIDUE;
    RH_DIGIT_SUM_SUCCESSOR_DEEP] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:idx->idx` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`q:num`; `sa:num#real`; `s:rh_scale`; `Jq:plane_price_int`; `D:num`;
    `r:(real^2->bool)#(num->real^2->bool)`; `j:num`; `W:(real^2)view`;
    `n:num`; `ob:num->idx->int`;
    `rh_view_read {i:num | i < 3} (rh_resonance_lane_group (q EXP j) n) V
       (rh_digit_sum_residue q j n w) (rh_read_frame_shares r)`;
    `u:idx->idx`] RH_DIGIT_SUM_SUCCESSOR_COLLECT) THEN
  ASM_SMT_TAC[RH_VIEW_REL_READ; RH_SHARES_FINITE; RH_SHARES_NONEMPTY]);;

let RH_DIGIT_SUM_SUCCESSOR_IDX_INFINITE = prove
 (`INFINITE(:idx)`,
  MATCH_MP_TAC INFINITE_SUPERSET THEN EXISTS_TAC `IMAGE Ixn (:num)` THEN
  ASM_SMT_TAC[INFINITE_IMAGE_INJ; num_INFINITE]);;

let RH_DIGIT_SUM_SUCCESSOR_PROD_LE = prove
 (`!V W:(real^2)view.
     rh_view_le (rh_view_comap (rh_view_carrier (rh_view_prod V W)) V ixfst)
                (rh_view_center (rh_view_prod V W)) /\
     rh_view_le (rh_view_comap (rh_view_carrier (rh_view_prod V W)) W ixsnd)
                (rh_view_center (rh_view_prod V W))`,
  ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER;
    RH_VIEW_REL_PROD]);;

let RH_DIGIT_SUM_SUCCESSOR_PRODUCT_CODE_HOM = prove
 (`!M n. ~(M = 0)
         ==> group_homomorphism
               (product_group {i:num | i < n}
                  (\i. ring_additive_group (integer_mod_ring M)),
                rh_resonance_lane_group M n)
               (\v. rh_resonance_lane_code n v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP;
    RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
    RH_DIGIT_SUM_SUCCESSOR_MOD_CARRIER; LT_NZ] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_IN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:num->int`; `w:num->int`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_LANE_CODE_IN; rh_resonance_lane_code] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_CODE_EQ THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE; RESTRICTION; IN_ELIM_THM;
    INTEGER_MOD_RING_CLAUSES; RH_DIGIT_SUM_SUCCESSOR_NUM_ADD_MOD]);;

let RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_EQ = prove
 (`!n (y:num->int) y'.
        (!i. i < n ==> y i = y' i)
        ==> rh_resonance_lane_code n y = rh_resonance_lane_code n y'`,
  ASM_SMT_TAC[rh_resonance_lane_code; RH_DIGIT_SUM_SUCCESSOR_CODE_EQ]);;

let RH_DIGIT_SUM_SUCCESSOR_READ_STEP = prove
 (`!q sa s Jq D r j (W:(real^2)view) n (ob:num->idx->int) (z:num->idx->int)
    (V:(real^2)view) (w:num->idx->int).
        rh_digit_prime q /\ rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_cold_price (integer_mod_ring q) Jq /\
        rh_read_frame r /\ rh_read_frame_good r /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        rh_saturation q Jq D s j (rh_read_frame_f r) W n ob /\
        (!i. i < n
             ==> rh_view_knows W q
                   (ring_additive_group
                      (integer_mod_ring (q EXP rh_primes_scale_n s)))
                   (\e. rh_digit_prime_red q (rh_primes_scale_n s)
                          (z i e - rh_digit_prime_beta q j * ob i e))
                   (rh_profile_fun (rh_read_frame_f r)))
        ==> rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP j) n) V
              (rh_digit_sum_residue q j n w) (rh_read_frame_f r) +
            &n * (rh_aperture_mass * log(&q) -
                  rh_digit_tau s j * (&D + log(&q))) <=
            rh_cold_price_read_cost (integer_mod_ring q) Jq
              (rh_resonance_lane_group (q EXP (j + 1)) n) (rh_view_prod V W)
              (rh_digit_sum_residue q (j + 1) n
                 (\i t. w i (ixfst t) + z i (ixsnd t)))
              (rh_read_frame_f r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_SUCCESSOR_COLLECT_LAYER) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b:real = c ==> a <= b ==> a <= c`) THEN
  CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q EXP (j + 1) = 0) /\ j + 1 <= rh_primes_scale_n s`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `j IN rh_digit s` THEN REWRITE_TAC[rh_digit; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_EXP_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q EXP (j + 1)`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_COLD_PRICE_READ_COST_EQ_OF_SUB_VALID THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY;
    CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS); rh_digit_sum_residue;
    rh_digit_prime_red; RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_REM] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD]; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_VALID THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR;
                  CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS)] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_digit_prime]);
    ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC
   `\t. rh_resonance_lane_code n
          (RESTRICTION {i:num | i < n}
             (\i. rh_digit_prime_trunc q (j + 1)
                    (rh_digit_prime_red q (rh_primes_scale_n s)
                       ((z:num->idx->int) i (ixsnd t) -
                        rh_digit_prime_beta q j *
                        (ob:num->idx->int) i (ixsnd t)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_MAP_ANY THEN
    EXISTS_TAC `product_group {i:num | i < n}
      (\i:num. ring_additive_group (integer_mod_ring (q EXP (j + 1))))` THEN
    ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_IDX_INFINITE;
      REWRITE_RULE[ETA_AX] RH_DIGIT_SUM_SUCCESSOR_PRODUCT_CODE_HOM] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; FINITE_CARTESIAN_PRODUCT_FINITE;
        FINITE_NUMSEG_LT; FINITE_INTEGER_MOD_RING];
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
        FINITE_INTEGER_MOD_RING; RH_DIGIT_SUM_SUCCESSOR_EXP_POS;
        GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; RH_DIGIT_PRIME_TRUNC_HOM]];
    ALL_TAC] THEN
  X_GEN_TAC `t:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhs w,
    `rh_resonance_lane_code n
       (\i. ((z:num->idx->int) i (ixsnd t) -
             rh_digit_prime_beta q j * (ob:num->idx->int) i (ixsnd t)) rem
            &(q EXP (j + 1)))`)) SUBST1_TAC) THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_EQ; RESTRICTION;
     RH_DIGIT_PRIME_TRUNC_RED; rh_digit_prime_red];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ; RH_DIGIT_SUM_SUCCESSOR_LANE_CODE_REM] THEN
  REWRITE_TAC[rh_resonance_lane_code] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_CODE_EQ THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE; RH_DIGIT_SUM_SUCCESSOR_NUM_ADD_MOD;
    INT_ADD_REM]);;

let RH_DIGIT_SUM_SUCCESSOR_ON_SCHEDULE = prove
 (`!q sa s D j.
        rh_digit_prime q /\ rh_primes_scale q sa s /\ j IN rh_digit s
        ==> rh_digit_sum_quota q s D (j + 1) + &D / rh_digit_big_r s j <=
            rh_digit_sum_quota q s D j +
            (rh_aperture_mass * log(&q) -
             rh_digit_tau s j * (&D + log(&q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_CREDIT_STEP_TAU) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_TAU_POS) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_TAU_LE_ONE) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_TAU_SQ) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_PENALTY_NONNEG) THEN
  ASM_REWRITE_TAC[rh_digit_sum_quota; GSYM REAL_OF_NUM_ADD; rh_digit_sum_penalty] THEN
  ABBREV_TAC `tw = rh_digit_tau s j` THEN
  ABBREV_TAC `c0 = rh_digit_sum_credit (rh_primes_scale_n s) j` THEN
  ABBREV_TAC `c1 = rh_digit_sum_credit (rh_primes_scale_n s) (j + 1)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c0 + tw) * (&2 * &D + log(&q)) <= c1 * (&2 * &D + log(&q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&D / rh_digit_big_r s j <= &D * tw` ASSUME_TAC THENL
   [REWRITE_TAC[real_div;
                GSYM(ASSUME `tw pow 2 = inv (rh_digit_big_r s j)`)] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS; REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_DIGIT_SUM_SUCCESSOR_FORALL_IXSUM = prove
 (`!X Y (P:idx->bool).
        (!a. a IN ixsum X Y ==> P a) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_DIGIT_SUM_SUCCESSOR_SUM_IXSUM = prove
 (`!X Y (f:idx->real).
        FINITE X /\ FINITE Y
        ==> sum (ixsum X Y) f =
            sum X (\x. f (ixinl x)) + sum Y (\y. f (ixinr y))`,
  MATCH_ACCEPT_TAC TR_BASIC_SUM_IXSUM);;

let RH_DIGIT_SUM_SUCCESSOR_LOW_SUM = prove
 (`!(V:(real^2)view) n J J' (la:idx->rh_low) (lb:idx->rh_low) M B M' B'.
        rh_low_ok V n J la M B /\ rh_low_ok V n J' lb M' B' /\
        &0 <= B /\ &0 <= B'
        ==> rh_low_ok V n (ixsum J J') (ixcase la lb) (M + M') (B + B')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_low_ok] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_DIGIT_SUM_SUCCESSOR_FORALL_IXSUM;
               TR_BASIC_IXCASE; RH_DIGIT_SUM_SUCCESSOR_SUM_IXSUM;
               TR_BASIC_CARD_IXSUM] THEN
  ASM_SMT_TAC[]);;

let RH_DIGIT_SUM_SUCCESSOR_CHARGE_SUM = prove
 (`!q J J' (la:idx->rh_low) (lb:idx->rh_low).
        FINITE J /\ FINITE J'
        ==> rh_charge q (ixsum J J') (ixcase la lb) =
            rh_charge q J la + rh_charge q J' lb`,
  SIMP_TAC[rh_charge; RH_DIGIT_SUM_SUCCESSOR_SUM_IXSUM; TR_BASIC_IXCASE]);;

let RH_DIGIT_SUM_SUCCESSOR_WITH_LOWS_CARRIER = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low).
        FINITE J
        ==> rh_view_carrier (rh_view_with_lows q V J lows) = rh_view_carrier V`,
  SIMP_TAC[RH_VIEW_REL_WITH_LOWS]);;

let RH_DIGIT_SUM_SUCCESSOR_WITH_FINAL_CARRIER = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low) n (y:num->idx->int).
        FINITE J
        ==> rh_view_carrier (rh_view_with_final q V J lows n y) =
            rh_view_carrier V`,
  SIMP_TAC[rh_view_with_final; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
           RH_VIEW_REL_WITH_LOWS; INTER_IDEMPOT]);;

let RH_DIGIT_SUM_SUCCESSOR_FINAL_PROD = prove
 (`!q (V:(real^2)view) (W:(real^2)view) J J' (a:idx->rh_low)
    (b:idx->rh_low) n (y:num->idx->int).
        FINITE J /\ FINITE J'
        ==> rh_view_with_final q (rh_view_prod V W) (ixsum J J')
              (ixcase (\i. rh_low_comap (a i) ixfst)
                      (\i. rh_low_comap (b i) ixsnd))
              n (\i t. y i (ixfst t)) =
            rh_view_prod (rh_view_with_final q V J a n y)
                         (rh_view_with_lows q W J' b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_VIEW_EXT; rh_view_with_final; RH_VIEW_REL_SUP;
    RH_VIEW_REL_COPY; RH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXSUM;
    INTER_IDEMPOT; IMP_CONJ; RH_DIGIT_SUM_SUCCESSOR_FORALL_IXSUM; TR_BASIC_IXCASE;
    RH_LOW_DEST_COMAP; RH_LOW_RES_COMAP] THEN
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]);;

let RH_DIGIT_SUM_SUCCESSOR_TAG = prove
 (`!q s (V:(real^2)view) (W:(real^2)view) J J' (a:idx->rh_low)
    (b:idx->rh_low) n (y:num->idx->int) (w:num->idx->int) (z:num->idx->int).
     (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
        rh_tag_test_good s k spec red ph l V J a
        ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (rh_core_test_eval red ph (\e. w i e - y i e))
                        (rh_momentum_of P)) /\
     (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier W) red ph l /\
        rh_tag_test_good s k spec red ph l W J' b
        ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (rh_core_test_eval red ph (z i))
                        (rh_momentum_of P))
     ==> (!(k:K ring) (A:B ring) alg spec red ph l.
            rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
            rh_tag_test q s k A alg (rh_view_carrier (rh_view_prod V W))
              red ph l /\
            rh_tag_test_good s k spec red ph l (rh_view_prod V W)
              (ixsum J J')
              (ixcase (\i. rh_low_comap (a i) ixfst)
                      (\i. rh_low_comap (b i) ixsnd))
            ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                      ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                            (rh_core_test_eval red ph
                               (\e. (w i (ixfst e) + z i (ixsnd e)) -
                                    y i (ixfst e)))
                            (rh_momentum_of P))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "prog") (LABEL_TAC "dig")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_tag_test q s (k:K ring) (A:B ring) (alg:K->B)
      (rh_view_carrier (V:(real^2)view))
      (red:int->K) (rh_core_test_project (ph:(idx->K)->B) ixfst) l /\
    rh_tag_test q s k A alg (rh_view_carrier (W:(real^2)view)) red
      (rh_core_test_project ph ixsnd) l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TAG_TEST_PROJECT; RH_VIEW_REL_PROD; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_tag_test_good s (k:K ring) (spec:num->B->momentum->bool) (red:int->K)
      (rh_core_test_project (ph:(idx->K)->B) ixfst) l
      (V:(real^2)view) (J:idx->bool) (a:idx->rh_low) /\
    rh_tag_test_good s k spec red (rh_core_test_project ph ixsnd) l
      (W:(real^2)view) (J':idx->bool) (b:idx->rh_low)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:idx`,`:I`; `:idx`,`:M`]
      RH_TAG_TEST_GOOD_PROJECT_OF_MEM) THEN
    MAP_EVERY EXISTS_TAC
     [`rh_view_prod V W:(real^2)view`; `ixsum (J:idx->bool) J'`;
      `ixcase (\i. rh_low_comap ((a:idx->rh_low) i) ixfst)
              (\i. rh_low_comap ((b:idx->rh_low) i) ixsnd)`] THEN
    ASM_REWRITE_TAC[RH_DIGIT_SUM_SUCCESSOR_PROD_LE] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THENL
     [EXISTS_TAC `ixinl i`; EXISTS_TAC `ixinr i`] THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,A) (alg:K->B) /\
    rh_core_test k A alg (rh_view_carrier (rh_view_prod V W:(real^2)view))
      (red:int->K) (ph:(idx->K)->B)`
  MP_TAC THENL
   [ASM_SMT_TAC[rh_tag_test; rh_spectral_algebra]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_CORE_TEST_EVAL_HOM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evadd" o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (\e. ((w:num->idx->int) (i:num) (ixfst e) + (z:num->idx->int) i (ixsnd e)) -
           (y:num->idx->int) i (ixfst e)) =
    ring_add (A:B ring)
      (rh_core_test_eval red (rh_core_test_project ph ixfst)
         (\e. w i e - y i e))
      (rh_core_test_eval red (rh_core_test_project ph ixsnd) (z i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RH_CORE_TEST_PROJECT_EVAL] THEN
    USE_THEN "evadd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_SPECTRAL_ALGEBRA_PASS_ADD; RH_CORE_TEST_PROJECT_EVAL]);;

let RH_DIGIT_SUM_SUCCESSOR_COLD_FLEX = prove
 (`!(k:A ring) P. rh_cold_price k P ==> rh_flex_price k (rh_triv_av k) P`,
  SIMP_TAC[rh_cold_price; rh_price]);;

let RH_DIGIT_SUM_ATTAINABLE_STEP = prove
 (`!q sa s (kh:A ring) H Jq D r n j (W:(real^2)view) (J':idx->bool)
    (b:idx->rh_low) (ob:num->idx->int) (z:num->idx->int)
    (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq /\
        rh_read_frame r /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        FINITE J' /\ (!i. i IN J' ==> rh_low q (rh_view_carrier W) (b i)) /\
        rh_digit_sum_attainable q s kh H Jq D r n j kty bty /\
        rh_digit_sum_fits q D s /\ rh_read_frame_good r /\
        rh_full_digit q kh H Jq D s j (rh_read_frame_f r) W J' b n ob z
                      kty bty
        ==> rh_digit_sum_attainable q s kh H Jq D r n (j + 1) kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `V:(real^2)view` (X_CHOOSE_THEN `J:idx->bool`
    (X_CHOOSE_THEN `a:idx->rh_low` (X_CHOOSE_THEN `y:num->idx->int`
    (X_CHOOSE_THEN `w:num->idx->int` STRIP_ASSUME_TAC)))) o
    GEN_REWRITE_RULE I [rh_digit_sum_attainable]) THEN
  REWRITE_TAC[rh_digit_sum_attainable] THEN
  EXISTS_TAC `rh_view_prod V W:(real^2)view` THEN
  EXISTS_TAC `ixsum (J:idx->bool) J'` THEN
  EXISTS_TAC `ixcase (\i. rh_low_comap ((a:idx->rh_low) i) ixfst)
                     (\i. rh_low_comap ((b:idx->rh_low) i) ixsnd)` THEN
  EXISTS_TAC `\i t. (y:num->idx->int) i (ixfst t)` THEN
  EXISTS_TAC `\i t. (w:num->idx->int) i (ixfst t) + (z:num->idx->int) i (ixsnd t)` THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
    TR_BASIC_FINITE_IXSUM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RH_DIGIT_SUM_SUCCESSOR_FORALL_IXSUM; TR_BASIC_IXCASE] THEN
    ASM_SMT_TAC[RH_LOW_COMAP; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MAP_EVERY (fun d -> FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    GEN_REWRITE_RULE I [d])) [rh_full_digit; rh_digit_sum_progress] THEN
  REWRITE_TAC[rh_digit_sum_progress] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_LOW_SUM THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_LOW_OK_PULL; RH_DIGIT_SUM_SUCCESSOR_PROD_LE];
      ASM_SIMP_TAC[RH_LOW_OK_PULL; RH_DIGIT_SUM_SUCCESSOR_PROD_LE];
      MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POS; REAL_POW_LE];
      SIMP_TAC[REAL_POS; REAL_POW_LE]];
    ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_PROD];
    ASM_SMT_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[RH_VIEW_REL_PROD; RH_WIDTH_LE_ADD_OF_LE; TR_BASIC_IXPROD_FST_SND;
      rh_digit_sum_fits];
    MATCH_MP_TAC RH_DIGIT_SUM_SUCCESSOR_TAG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_FINAL_PROD; RH_DIGIT_SUM_SUCCESSOR_CHARGE_SUM;
    RH_CHARGE_COMAP; ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`] RH_PRICE_CENTER_PROD;
    RH_DIGIT_SUM_SUCCESSOR_COLD_FLEX; RH_DIGIT_SUM_SUCCESSOR_WITH_FINAL_CARRIER;
    RH_DIGIT_SUM_SUCCESSOR_WITH_LOWS_CARRIER] THEN
  MP_TAC(SPECL [`q:num`; `sa:num#real`; `s:rh_scale`;
                `Jq:plane_price_int`; `D:num`;
                `r:(real^2->bool)#(num->real^2->bool)`; `j:num`;
                `rh_view_with_lows q W (J':idx->bool) (b:idx->rh_low)`;
                `n:num`; `ob:num->idx->int`; `z:num->idx->int`;
                `rh_view_with_final q V (J:idx->bool) (a:idx->rh_low) n y`;
                `w:num->idx->int`]
    RH_DIGIT_SUM_SUCCESSOR_READ_STEP) THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_SUCCESSOR_WITH_FINAL_CARRIER;
               RH_DIGIT_SUM_SUCCESSOR_WITH_LOWS_CARRIER] THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_SUCCESSOR_ON_SCHEDULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o CONJ (SPEC `n:num` REAL_POS)) THEN
  ASM_SMT_TAC[]);;
