(* ========================================================================= *)
(* Initial labels and scales of a pulse, for a general number field K.       *)
(* General version of RH/rh_resonance_integration_foundation.ml. The         *)
(* encoding of the three initial labels (a digit word Y, a lane permutation, *)
(* a digit word A) by pairs (lead, full) of algebraic integers (fixed        *)
(* representatives of the residues modulo the digit prime), the initial      *)
(* state (mirror base view times copies of A) with its variants for pricing  *)
(* (extra copies of A, the mirror reveal) and the toll of the extra copies,  *)
(* and the choice of tuned parameters for a digit with its numerical bounds. *)
(*                                                                           *)
(*   erh_resonance_initial_input kh Q n    the pairs (lead, full) on the     *)
(*                                         lanes and labels                  *)
(*   erh_resonance_initial_height kh Q     the width bound of these pairs    *)
(*   ERH_RESONANCE_INITIAL_HEIGHT_GE, _HEIGHT_POS, _WIDTH_FST, _WIDTH_SND,   *)
(*   _RES_FST, _RES_SND, _RESIDUAL, _HELD_INPUT                              *)
(*   erh_resonance_tuned kh Q s p j        the parameters p are tuned for    *)
(*                                         the digit j                       *)
(*   ERH_RESONANCE_EXISTS_TUNED            tuned parameters exist            *)
(*   ERH_RESONANCE_TUNED_K_LOW, _K_HIGH, _B_LOW, _TAU, _ACCURACY, _RAW_SIZE, *)
(*   _RAW_WIDTH, _RAW_BANK_WIDTH, _LOW_WIDTH  the numerical bounds           *)
(* The following do not mention K and are those of                           *)
(* RH/rh_resonance_integration_foundation.ml (K = Q), with                   *)
(* q = erh_digit_prime_q Q:                                                  *)
(*   rh_resonance_labels q n               the labels                        *)
(*   rh_resonance_initial_ctrl n e         the lane permutation of a label   *)
(*   rh_resonance_initial_start q p n      the initial state                 *)
(*   rh_resonance_initial_extra q n D      the extra copies of A             *)
(*   rh_resonance_initial_toll q p D       the toll of the extra copies      *)
(*   rh_resonance_initial_reveal q n       the mirror reveal                 *)
(*   rh_resonance_exponent                 the exponent of the bounds        *)
(*   RH_RESONANCE_INITIAL_EXTRA_EMPTY, _TOLL_EMPTY, _HOLDS_CTRL,             *)
(*   _START_EXTRA, _START_EXTRA_REVEAL, _START_STATE, _START_CARRIER         *)
(*                                                                           *)
(* Encoding (RH/erh_primes_digit_defs.ml, RH/erh_primes_digit_basic.ml,      *)
(* RH/erh_primes_digit_residue.ml).                                          *)
(* - The number field is kh:A ring, a digit prime Q:(A)erh_digit_prime_data  *)
(*   with erh_digit_prime kh Q (it includes number_field kh). Its data are   *)
(*   erh_digit_prime_q Q, erh_digit_prime_rep_one Q, erh_digit_prime_res Q,  *)
(*   erh_digit_prime_alpha Q, erh_digit_prime_c kh Q, erh_digit_prime_cc Q,  *)
(*   erh_digit_prime_quot_pow kh Q. O_K x O_K is prod_ring                   *)
(*   (ring_of_integers kh) (ring_of_integers kh) with the operations of kh.  *)
(* - Labels: as in RH/rh_resonance_integration_foundation.ml; the digit of   *)
(*   a word w at lane l (a residue modulo q) is the integer                  *)
(*   &(rh_reflection_mirror_word_of n w l) (in 0 .. q - 1 for the labels of  *)
(*   rh_resonance_labels q n and l < n).                                     *)
(* - Signals are num->idx->R on the lanes and labels                         *)
(*   (RH/rh_resonance_circuit.ml); erh_resonance_initial_input kh Q n is     *)
(*   num->idx->A#A. ERH_RESONANCE_INITIAL_WIDTH_FST, _WIDTH_SND, _RES_FST,   *)
(*   _RES_SND and _RESIDUAL assume l < n and a label in                      *)
(*   rh_resonance_labels q n: for a general K the representatives            *)
(*   erh_digit_prime_rep_one Q are only specified on the residues (for       *)
(*   K = Q the width lemmas hold for all labels). The width bound on O_K is  *)
(*   erh_width_le (ring_of_integers kh), which includes the typing.          *)
(* - erh_resonance_tuned kh Q s p j: a digit is a natural j in rh_digit s,   *)
(*   for a scale s with rh_primes_scale (erh_digit_prime_q Q) sa s; that it  *)
(*   is low, its R and its tau are rh_digit_low s j, rh_digit_big_r s j,     *)
(*   rh_digit_tau s j; m and b of the scale are rh_primes_scale_m s,         *)
(*   rh_primes_scale_b s. erh_resonance_tuned kh Q s p j is the conjunction  *)
(*   of the conditions (that the scale is valid and that j is a digit are    *)
(*   hypotheses of the theorems that need them). For all large scales is     *)
(*   rh_primes_scale_large (erh_digit_prime_q Q) sa; valid parameters are    *)
(*   rh_resonance_params (erh_digit_prime_q Q) p. The logarithms are of B,   *)
(*   R, m, which are positive. In ERH_RESONANCE_TUNED_LOW_WIDTH x is         *)
(*   multiplied (ring_mul kh) by                                             *)
(*   erh_digit_prime_quot_pow kh Q j 1 (rh_resonance_params_k p).            *)
(* - number_field kh is a hypothesis of the lemmas ERH_RESONANCE_TUNED_...   *)
(*   that do not assume erh_digit_prime kh Q (which includes it).            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_birth_defs.ml";;
needs "RH/rh_resonance_circuit.ml";;
needs "RH/rh_reflection_mirror_spec.ml";;
needs "RH/rh_comparison_digit_index.ml";;
needs "RH/erh_primes_digit_basic.ml";;
needs "RH/erh_primes_digit_residue.ml";;
needs "RH/rh_resonance_integration_foundation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of the initial labels.                                         *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_initial_input = new_definition
 `erh_resonance_initial_input (kh:A ring) (Q:(A)erh_digit_prime_data)
                              (n:num) =
    \l e. (erh_digit_prime_rep_one Q
             (&(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l)),
           ring_add kh
             (erh_digit_prime_rep_one Q
                (&(rh_reflection_mirror_word_of n (ixsnd e) l)))
             (ring_mul kh (erh_digit_prime_alpha Q)
                (erh_digit_prime_rep_one Q
                   (&(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l)))))`;;

let erh_resonance_initial_height = new_definition
 `erh_resonance_initial_height (kh:A ring) (Q:(A)erh_digit_prime_data) =
    &2 * (erh_digit_prime_c kh Q + erh_digit_prime_cc Q) + log(&2)`;;

let ERH_RESONANCE_INITIAL_CC_POS = prove
 (`!(kh:A ring) Q. erh_digit_prime kh Q ==> &0 < erh_digit_prime_cc Q`,
  SIMP_TAC[erh_digit_prime]);;

let ERH_RESONANCE_INITIAL_OK_OPS = prove
 (`!(kh:A ring) x y.
        x IN ring_carrier(ring_of_integers kh) /\
        y IN ring_carrier(ring_of_integers kh)
        ==> ring_add kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_mul kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_sub kh x y IN ring_carrier(ring_of_integers kh)`,
  ASM_SMT_TAC[RING_ADD; RING_MUL; RING_SUB; RING_OF_INTEGERS]);;

let ERH_RESONANCE_INITIAL_DIGIT_IN = prove
 (`!(kh:A ring) Q n l e.
        erh_digit_prime kh Q /\ l < n /\
        e IN rh_resonance_labels (erh_digit_prime_q Q) n
        ==> &(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l) IN
            ring_carrier(integer_mod_ring(erh_digit_prime_q Q)) /\
            &(rh_reflection_mirror_word_of n (ixsnd e) l) IN
            ring_carrier(integer_mod_ring(erh_digit_prime_q Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < erh_digit_prime_q (Q:(A)erh_digit_prime_data)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_PRIME_Q; PRIME_IMP_NZ; LE_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_RESONANCE_INTEGRATION_FOUNDATION_DIGIT_LT;
    INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM; INT_POS; INT_OF_NUM_LT]);;

let ERH_RESONANCE_INITIAL_WIDTH_ADD_SAME = prove
 (`!(kh:A ring) x y h.
        erh_width_le (ring_of_integers kh) x h /\
        erh_width_le (ring_of_integers kh) y h
        ==> erh_width_le (ring_of_integers kh) (ring_add kh x y)
              (h + log(&2))`,
  ASM_SMT_TAC[ERH_WIDTH_LE_ADD_SAME; RING_OF_INTEGERS]);;

let ERH_RESONANCE_INITIAL_WIDTH_MUL = prove
 (`!(kh:A ring) x y h h'.
        erh_width_le (ring_of_integers kh) x h /\
        erh_width_le (ring_of_integers kh) y h'
        ==> erh_width_le (ring_of_integers kh) (ring_mul kh x y) (h + h')`,
  ASM_SMT_TAC[ERH_WIDTH_LE_MUL; RING_OF_INTEGERS]);;

let ERH_RESONANCE_INITIAL_HEIGHT_GE = prove
 (`!(kh:A ring) Q.
        erh_digit_prime kh Q
        ==> erh_digit_prime_c kh Q + erh_digit_prime_cc Q <=
            erh_resonance_initial_height kh Q`,
  ASM_SMT_TAC[erh_resonance_initial_height; ERH_DIGIT_PRIME_C_POS;
    ERH_RESONANCE_INITIAL_CC_POS; LOG_POS]);;

let ERH_RESONANCE_INITIAL_HEIGHT_POS = prove
 (`!(kh:A ring) Q.
        erh_digit_prime kh Q ==> &0 < erh_resonance_initial_height kh Q`,
  ASM_SMT_TAC[ERH_RESONANCE_INITIAL_HEIGHT_GE; ERH_DIGIT_PRIME_C_POS;
    ERH_RESONANCE_INITIAL_CC_POS]);;

let ERH_RESONANCE_INITIAL_WIDTH_FST = prove
 (`!(kh:A ring) Q n l e.
        erh_digit_prime kh Q /\ l < n /\
        e IN rh_resonance_labels (erh_digit_prime_q Q) n
        ==> erh_width_le (ring_of_integers kh)
              (FST (erh_resonance_initial_input kh Q n l e))
              (erh_resonance_initial_height kh Q)`,
  ASM_SMT_TAC[erh_resonance_initial_input; ERH_WIDTH_LE_MONO;
    ERH_RESONANCE_INITIAL_HEIGHT_GE; ERH_DIGIT_PRIME_WIDTH_REP_ONE;
    ERH_RESONANCE_INITIAL_DIGIT_IN]);;

let ERH_RESONANCE_INITIAL_WIDTH_SND = prove
 (`!(kh:A ring) Q n l e.
        erh_digit_prime kh Q /\ l < n /\
        e IN rh_resonance_labels (erh_digit_prime_q Q) n
        ==> erh_width_le (ring_of_integers kh)
              (SND (erh_resonance_initial_input kh Q n l e))
              (erh_resonance_initial_height kh Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_resonance_initial_input] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_DIGIT_PRIME_C_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_RESONANCE_INITIAL_CC_POS) THEN
  MP_TAC(SPEC_ALL ERH_RESONANCE_INITIAL_DIGIT_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[erh_resonance_initial_height;
              REAL_ARITH `&2 * (a + b) + c = ((a + b) + (a + b)) + c`] THEN
  MATCH_MP_TAC ERH_RESONANCE_INITIAL_WIDTH_ADD_SAME THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_WIDTH_LE_MONO; ERH_DIGIT_PRIME_WIDTH_REP_ONE];
    MATCH_MP_TAC ERH_RESONANCE_INITIAL_WIDTH_MUL THEN
    ASM_SIMP_TAC[ERH_DIGIT_PRIME_WIDTH_REP_ONE; ERH_DIGIT_PRIME_WIDTH_ALPHA]]);;

let ERH_RESONANCE_INITIAL_RES_FST = prove
 (`!(kh:A ring) Q n l e.
        erh_digit_prime kh Q /\ l < n /\
        e IN rh_resonance_labels (erh_digit_prime_q Q) n
        ==> erh_digit_prime_res Q
              (FST (erh_resonance_initial_input kh Q n l e)) =
            &(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l)`,
  ASM_SIMP_TAC[erh_resonance_initial_input; ERH_DIGIT_PRIME_RES_REP_ONE;
    ERH_RESONANCE_INITIAL_DIGIT_IN]);;

let ERH_RESONANCE_INITIAL_RES_SND = prove
 (`!(kh:A ring) Q n l e.
        erh_digit_prime kh Q /\ l < n /\
        e IN rh_resonance_labels (erh_digit_prime_q Q) n
        ==> erh_digit_prime_res Q
              (SND (erh_resonance_initial_input kh Q n l e)) =
            &(rh_reflection_mirror_word_of n (ixsnd e) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_resonance_initial_input] THEN
  MP_TAC(SPEC_ALL ERH_RESONANCE_INITIAL_DIGIT_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `a = &(rh_reflection_mirror_word_of n (ixsnd e) l):int` THEN
  ABBREV_TAC `y = &(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l):int`
  THEN
  SUBGOAL_THEN
   `erh_digit_prime_rep_one (Q:(A)erh_digit_prime_data) a IN
    ring_carrier(ring_of_integers (kh:A ring)) /\
    erh_digit_prime_rep_one Q y IN ring_carrier(ring_of_integers kh) /\
    erh_digit_prime_alpha Q IN ring_carrier(ring_of_integers kh)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ERH_DIGIT_PRIME_REP_ONE_IN; erh_digit_prime_alpha;
                 ERH_DIGIT_PRIME_BETA_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`]
    ERH_DIGIT_PRIME_RES_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[ERH_RESONANCE_INITIAL_OK_OPS; ERH_DIGIT_PRIME_RES_REP_ONE;
               ERH_DIGIT_PRIME_RES_ALPHA] THEN
  SUBGOAL_THEN `0 < erh_digit_prime_q (Q:(A)erh_digit_prime_data)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_PRIME_Q; PRIME_IMP_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `a IN ring_carrier(integer_mod_ring
                 (erh_digit_prime_q (Q:(A)erh_digit_prime_data)))` THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM] THEN
  ASM_SMT_TAC[INT_REM_LT]);;

let ERH_RESONANCE_INITIAL_RESIDUAL = prove
 (`!(kh:A ring) Q n l e.
        erh_digit_prime kh Q /\ l < n /\
        e IN rh_resonance_labels (erh_digit_prime_q Q) n
        ==> ring_sub kh (SND (erh_resonance_initial_input kh Q n l e))
              (ring_mul kh (erh_digit_prime_alpha Q)
                 (FST (erh_resonance_initial_input kh Q n l e))) =
            erh_digit_prime_rep_one Q
              (erh_digit_prime_res Q
                 (SND (erh_resonance_initial_input kh Q n l e)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ERH_RESONANCE_INITIAL_RES_SND;
    erh_resonance_initial_input] THEN
  ABBREV_TAC `a = &(rh_reflection_mirror_word_of n (ixsnd e) l):int` THEN
  ABBREV_TAC `y = &(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l):int`
  THEN
  SUBGOAL_THEN
   `erh_digit_prime_rep_one (Q:(A)erh_digit_prime_data) a IN
    ring_carrier (kh:A ring) /\
    erh_digit_prime_rep_one Q y IN ring_carrier kh /\
    erh_digit_prime_alpha Q IN ring_carrier kh`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; ERH_DIGIT_PRIME_REP_ONE_IN;
     erh_digit_prime_alpha; ERH_DIGIT_PRIME_BETA_IN;
       ERH_RESONANCE_INITIAL_DIGIT_IN];
    ALL_TAC] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The initial state (rh_resonance_initial_start and its variants are those  *)
(* of RH/rh_resonance_integration_foundation.ml).                            *)
(* ------------------------------------------------------------------------- *)

let ERH_RESONANCE_INITIAL_HELD_INPUT = prove
 (`!(kh:A ring) Q (p:num#real) n.
        erh_digit_prime kh Q
        ==> rh_resonance_held
              (rh_resonance_initial_start (erh_digit_prime_q Q) p n)
              (rh_resonance_params_kin p) n (erh_resonance_initial_input kh Q n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_held] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_params_kin; rh_cell_hull] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_ON_CONVEX_HULL THEN
  ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_INSERT_ZERO; rh_view_holds_on; RH_VIEW_HAS_HOLDS;
    rh_view_has; RH_VIEW_REL_CENTER; rh_resonance_initial_start; RH_VIEW_REL_PROD;
    RH_REFLECTION_MIRROR_BASE_VIEW_REL; RH_RESONANCE_PARAMS_SITES_FINITE;
    RH_VIEW_REL_COPIES; erh_resonance_initial_input]);;

(* ------------------------------------------------------------------------- *)
(* Choosing parameters of pulses.                                            *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_tuned = new_definition
 `erh_resonance_tuned (kh:A ring) (Q:(A)erh_digit_prime_data) (s:rh_scale)
                      (p:num#real) (j:num) <=>
    10 EXP 6 <= erh_digit_prime_q Q /\
    rh_resonance_params_b p = rh_digit_big_r s j /\
    rh_resonance_params_k p =
      (if rh_digit_low s j then rh_primes_scale_m s else erh_digit_prime_q Q) /\
    erh_resonance_initial_height kh Q <= log(rh_resonance_params_b p) /\
    erh_resonance_initial_height kh Q <= &(rh_primes_scale_b s) /\
    &(erh_digit_prime_q Q) <= log(rh_resonance_params_b p) /\
    &1000 * &(erh_digit_prime_q Q) pow 2 <= rh_resonance_params_b p`;;

let ERH_RESONANCE_EXISTS_TUNED = prove
 (`!(kh:A ring) Q sa x.
        erh_digit_prime kh Q /\ 10 EXP 6 <= erh_digit_prime_q Q
        ==> rh_primes_scale_large (erh_digit_prime_q Q) sa
              (\s. !j. j IN rh_digit s
                       ==> ?p. rh_resonance_params (erh_digit_prime_q Q) p /\
                               erh_resonance_tuned kh Q s p j /\
                               x <= rh_resonance_params_b p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_resonance_tuned] THEN
  MATCH_MP_TAC RH_RESONANCE_EXISTS_TUNED_HEIGHT THEN ASM_REWRITE_TAC[]);;

let ERH_RESONANCE_TUNED_K_LOW = prove
 (`!(kh:A ring) Q s (p:num#real) j.
        number_field kh /\ erh_resonance_tuned kh Q s p j /\ rh_digit_low s j
        ==> rh_resonance_params_k p = rh_primes_scale_m s`,
  ASM_SMT_TAC[erh_resonance_tuned]);;

let ERH_RESONANCE_TUNED_K_HIGH = prove
 (`!(kh:A ring) Q s (p:num#real) j.
        number_field kh /\ erh_resonance_tuned kh Q s p j /\ ~rh_digit_low s j
        ==> rh_resonance_params_k p = erh_digit_prime_q Q`,
  ASM_SMT_TAC[erh_resonance_tuned]);;

let ERH_RESONANCE_TUNED_B_LOW = prove
 (`!(kh:A ring) Q s (p:num#real) j.
        number_field kh /\ erh_resonance_tuned kh Q s p j /\ rh_digit_low s j
        ==> rh_resonance_params_b p = &(rh_primes_scale_m s) pow 100`,
  ASM_SMT_TAC[erh_resonance_tuned; RH_DIGIT_BIG_R_LOW]);;

let ERH_RESONANCE_TUNED_TAU = prove
 (`!(kh:A ring) Q sa s (p:num#real) j.
        number_field kh /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_resonance_tuned kh Q s p j
        ==> inv(rh_resonance_params_b p) <= rh_digit_tau s j`,
  REWRITE_TAC[erh_resonance_tuned] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM RH_DIGIT_TAU_SQ] THEN
  MP_TAC(SPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                `sa:num#real`; `s:rh_scale`; `j:num`] RH_DIGIT_TAU_POS) THEN
  MP_TAC(SPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                `sa:num#real`; `s:rh_scale`; `j:num`] RH_DIGIT_TAU_LE_ONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[REAL_POW_2] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let ERH_RESONANCE_TUNED_ACCURACY = prove
 (`!(kh:A ring) Q sa s (p:num#real) j.
        number_field kh /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_resonance_tuned kh Q s p j
        ==> inv(rh_resonance_params_b p) <=
            &rh_resonance_exponent / rh_digit_big_r s j`,
  ASM_SMT_TAC[erh_resonance_tuned; rh_resonance_exponent; real_div;
    RH_DIGIT_BIG_R_POS; REAL_LE_INV]);;

let ERH_RESONANCE_TUNED_RAW_SIZE = prove
 (`!(kh:A ring) Q sa s (p:num#real) j.
        number_field kh /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_resonance_tuned kh Q s p j
        ==> rh_resonance_params_b p pow 2000 <=
            &(rh_primes_scale_m s) pow rh_resonance_exponent`,
  ASM_SMT_TAC[erh_resonance_tuned; rh_resonance_exponent; RH_DIGIT_BIG_R_POS;
    RH_DIGIT_BIG_R_UPPER; REAL_POW_POW; REAL_POW_LE2; REAL_LT_IMP_LE]);;

let ERH_RESONANCE_TUNED_RAW_WIDTH = prove
 (`!(kh:A ring) Q sa s (p:num#real) j.
        erh_digit_prime kh Q /\ rh_resonance_params (erh_digit_prime_q Q) p /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_resonance_tuned kh Q s p j /\ ~rh_digit_low s j
        ==> &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4 <=
            log(rh_digit_big_r s j) pow rh_resonance_exponent`,
  ASM_SMT_TAC[erh_resonance_tuned; RH_RESONANCE_TUNED_RAW_WIDTHS]);;

let ERH_RESONANCE_TUNED_RAW_BANK_WIDTH = prove
 (`!(kh:A ring) Q sa s (p:num#real) j.
        erh_digit_prime kh Q /\ rh_resonance_params (erh_digit_prime_q Q) p /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_resonance_tuned kh Q s p j /\ ~rh_digit_low s j
        ==> &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4 <=
            log(&(rh_primes_scale_m s)) pow rh_resonance_exponent`,
  ASM_SMT_TAC[erh_resonance_tuned; RH_RESONANCE_TUNED_RAW_WIDTHS]);;

let ERH_RESONANCE_TUNED_LOW_WIDTH = prove
 (`!(kh:A ring) Q sa s (p:num#real) j x.
        erh_digit_prime kh Q /\ rh_resonance_params (erh_digit_prime_q Q) p /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_resonance_tuned kh Q s p j /\ rh_digit_low s j /\
        erh_width_le (ring_of_integers kh) x
          (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4)
        ==> erh_width_le (ring_of_integers kh)
              (ring_mul kh
                 (erh_digit_prime_quot_pow kh Q j 1 (rh_resonance_params_k p)) x)
              (&j * erh_digit_prime_c kh Q +
               &(rh_primes_scale_m s) *
               log(rh_digit_big_r s j) pow rh_resonance_exponent)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
  EXISTS_TAC
   `(&j * erh_digit_prime_c (kh:A ring) Q -
     &(rh_resonance_params_k p) * (&1 * erh_digit_prime_c kh Q) +
     (&(rh_resonance_params_k p) + &1) * erh_digit_prime_cc Q) +
    &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ERH_RESONANCE_INITIAL_WIDTH_MUL; ERH_DIGIT_PRIME_WIDTH_QUOT_POW];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_DIGIT_PRIME_C_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_RESONANCE_INITIAL_CC_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_RESONANCE_INITIAL_HEIGHT_GE) THEN
  UNDISCH_TAC `erh_resonance_tuned (kh:A ring) Q s p j` THEN
  REWRITE_TAC[erh_resonance_tuned] THEN STRIP_TAC THEN
  ABBREV_TAC `q = erh_digit_prime_q (Q:(A)erh_digit_prime_data)` THEN
  SUBGOAL_THEN `&q <= log(rh_digit_big_r s j)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `erh_digit_prime_cc (Q:(A)erh_digit_prime_data) <=
                log(rh_digit_big_r s j)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_resonance_exponent] THEN
  SUBGOAL_THEN `&10 pow 6 <= &q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= &(rh_primes_scale_m s)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; RH_PRIMES_SCALE_M_GE]; ALL_TAC] THEN
  ABBREV_TAC `l = log(rh_digit_big_r s j)` THEN
  ABBREV_TAC `m = &(rh_primes_scale_m s)` THEN
  ABBREV_TAC `c = erh_digit_prime_c (kh:A ring) Q` THEN
  ABBREV_TAC `cc = erh_digit_prime_cc (Q:(A)erh_digit_prime_data)` THEN
  SUBGOAL_THEN `l <= l pow 4` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `l pow 1` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_1; REAL_LE_REFL];
      MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m + &1) * cc <= (&2 * m) * l pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(m * l pow 4) * &3 <= (m * l pow 4) * l` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `m * l pow 5 <= m * l pow 200000` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;
