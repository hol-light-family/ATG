(* ========================================================================= *)
(* Initial labels and scales of a pulse: the encoding of the three initial   *)
(* labels (a digit word Y, a lane permutation, a digit word A) by pairs      *)
(* (lead, full) of integers, the initial state (mirror base view times       *)
(* copies of A) with its variants for pricing (extra copies of A, the mirror *)
(* reveal) and the toll of the extra copies, and the choice of tuned         *)
(* parameters for a digit with its numerical bounds.                         *)
(*                                                                           *)
(*   rh_resonance_labels q n               the labels                        *)
(*   rh_resonance_initial_ctrl n e         the lane permutation of a label   *)
(*   rh_resonance_initial_input q n        the pairs (lead, full) on the     *)
(*                                         lanes and labels                  *)
(*   rh_resonance_initial_height q         the width bound of these pairs    *)
(*   rh_resonance_initial_start q p n      the initial state                 *)
(*   rh_resonance_initial_extra q n D      the extra copies of A             *)
(*   rh_resonance_initial_toll q p D       the toll of the extra copies      *)
(*   rh_resonance_initial_reveal q n       the mirror reveal                 *)
(*   rh_resonance_exponent                 the exponent of the bounds        *)
(*   rh_resonance_tuned q s p j            the parameters p are tuned for    *)
(*                                         the digit j                       *)
(*   RH_RESONANCE_INITIAL_HEIGHT_GE, _HEIGHT_POS, _WIDTH_FST, _WIDTH_SND,    *)
(*   _RES_FST, _RES_SND, _RESIDUAL, _START_STATE, _START_CARRIER,            *)
(*   _EXTRA_EMPTY, _TOLL_EMPTY, _HOLDS_CTRL, _HELD_INPUT, _START_EXTRA,      *)
(*   _START_EXTRA_REVEAL                                                     *)
(*   RH_RESONANCE_EXISTS_TUNED             tuned parameters exist            *)
(*   RH_RESONANCE_TUNED_K_LOW, _K_HIGH, _B_LOW, _TAU, _ACCURACY, _RAW_SIZE,  *)
(*   _RAW_WIDTH, _RAW_BANK_WIDTH, _LOW_WIDTH  the numerical bounds           *)
(*                                                                           *)
(* Encoding (K = Q: the integers of K are Z, a digit prime is a prime q with *)
(* rh_digit_prime q and the canonical data of RH/rh_primes_digit_defs.ml     *)
(* and RH/rh_primes_digit_basic.ml: rh_digit_prime_rep_one q,                *)
(* rh_digit_prime_res q, rh_digit_prime_alpha q, rh_digit_prime_c q,         *)
(* rh_digit_prime_cc q, rh_digit_prime_quot_pow q).                          *)
(* - Labels: the codes of RH/rh_reflection_mirror_spec.ml. The pairs of a    *)
(*   digit word and a lane permutation are the format                        *)
(*   rh_reflection_mirror_labels q n (pairs of a word code and a permutation *)
(*   code) and the digit words the format rh_reflection_mirror_words q n;    *)
(*   rh_resonance_labels q n is their product format. The three components   *)
(*   of a label e are ixfst (ixfst e), ixsnd (ixfst e), ixsnd e; the digit   *)
(*   of a word w at lane l (a residue modulo q) is the integer               *)
(*   &(rh_reflection_mirror_word_of n w l) and the permutation of a code c   *)
(*   is rh_reflection_mirror_perm_of n c (a permutation of the lanes).       *)
(* - Signals are num->idx->R on the lanes and labels                         *)
(*   (RH/rh_resonance_circuit.ml); rh_resonance_initial_input q n is         *)
(*   num->idx->int#int. RH_RESONANCE_INITIAL_WIDTH_FST, _WIDTH_SND and       *)
(*   _RESIDUAL hold for all labels; _RES_FST and _RES_SND assume l < n and a *)
(*   label in rh_resonance_labels q n.                                       *)
(* - Views: products, copies and the bottom view are rh_view_prod,           *)
(*   rh_view_copies, rh_view_copy, rh_view_bot (carrier explicit); the site  *)
(*   of the mirror reveal is vector[-- &1; &1]. The initial state is a birth *)
(*   state for prime q (RH_RESONANCE_INITIAL_START_STATE); its carrier is    *)
(*   rh_resonance_labels q n (RH_RESONANCE_INITIAL_START_CARRIER). The sets  *)
(*   D of sites of the plane have FINITE D where the proof needs it.         *)
(* - rh_resonance_initial_toll: the logarithm of q is log(&q) (q >= 2 for    *)
(*   valid parameters); the width, the sup and the hull of cells are         *)
(*   rh_cell_width, rh_cell_sup, rh_cell_hull.                               *)
(* - rh_resonance_tuned q s p j: a digit is a natural j in rh_digit s, for a *)
(*   scale s with rh_primes_scale q sa s (RH/rh_comparison_digit_index.ml);  *)
(*   that it is low, its R and its tau are rh_digit_low s j,                 *)
(*   rh_digit_big_r s j, rh_digit_tau s j; m and b of the scale are          *)
(*   rh_primes_scale_m s, rh_primes_scale_b s. rh_resonance_tuned q s p j is *)
(*   the conjunction of the conditions (that the scale is valid and that j   *)
(*   is a digit are hypotheses of the theorems that need them). For all      *)
(*   large scales is rh_primes_scale_large q sa; valid parameters are        *)
(*   rh_resonance_params q p. The logarithms are of B, R, m, which are       *)
(*   positive (parameter bounds, digit bounds).                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 39 theorems of this file are kept.  *)
type_invention_error := false;;
needs "RH/rh_resonance_birth_defs.ml";;
needs "RH/rh_resonance_circuit.ml";;
needs "RH/rh_reflection_mirror_spec.ml";;
needs "RH/rh_comparison_digit_index.ml";;
needs "RH/rh_primes_digit_basic.ml";;
needs "RH/rh_primes_digit_residue.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of the initial labels.                                         *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_labels = new_definition
 `rh_resonance_labels (q:num) (n:num) =
    ixprod (rh_reflection_mirror_labels q n) (rh_reflection_mirror_words q n)`;;

let rh_resonance_initial_ctrl = new_definition
 `rh_resonance_initial_ctrl (n:num) (e:idx) =
    rh_reflection_mirror_perm_of n (ixsnd (ixfst e))`;;

let rh_resonance_initial_input = new_definition
 `rh_resonance_initial_input (q:num) (n:num) =
    \l e. (rh_digit_prime_rep_one q
             (&(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l)),
           rh_digit_prime_rep_one q
             (&(rh_reflection_mirror_word_of n (ixsnd e) l)) +
           rh_digit_prime_alpha q *
           rh_digit_prime_rep_one q
             (&(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l)))`;;

let rh_resonance_initial_height = new_definition
 `rh_resonance_initial_height (q:num) =
    &2 * (rh_digit_prime_c q + rh_digit_prime_cc q) + log(&2)`;;

let RH_RESONANCE_INITIAL_HEIGHT_GE = prove
 (`!q. rh_digit_prime q
       ==> rh_digit_prime_c q + rh_digit_prime_cc q <=
           rh_resonance_initial_height q`,
  ASM_SMT_TAC[rh_resonance_initial_height; RH_DIGIT_PRIME_C_POS; LOG_POS;
    rh_digit_prime_cc]);;

let RH_RESONANCE_INITIAL_HEIGHT_POS = prove
 (`!q. rh_digit_prime q ==> &0 < rh_resonance_initial_height q`,
  ASM_SMT_TAC[RH_RESONANCE_INITIAL_HEIGHT_GE; RH_DIGIT_PRIME_C_POS;
    rh_digit_prime_cc]);;

let RH_RESONANCE_INITIAL_WIDTH_FST = prove
 (`!q n l e.
        rh_digit_prime q
        ==> rh_width_le (FST (rh_resonance_initial_input q n l e))
                        (rh_resonance_initial_height q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_initial_input] THEN
  ASM_SMT_TAC[RH_WIDTH_LE_MONO; RH_DIGIT_PRIME_WIDTH_REP_ONE;
    RH_RESONANCE_INITIAL_HEIGHT_GE]);;

let RH_RESONANCE_INITIAL_WIDTH_SND = prove
 (`!q n l e.
        rh_digit_prime q
        ==> rh_width_le (SND (rh_resonance_initial_input q n l e))
                        (rh_resonance_initial_height q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_initial_input] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_C_POS) THEN
  REWRITE_TAC[rh_resonance_initial_height;
            REAL_ARITH `&2 * (a + b) + c = ((a + b) + (a + b)) + c`] THEN
  ASM_SMT_TAC[RH_WIDTH_LE_ADD_SAME; RH_WIDTH_LE_MONO; RH_DIGIT_PRIME_WIDTH_REP_ONE;
    rh_digit_prime_cc; RH_WIDTH_LE_MUL; RH_DIGIT_PRIME_WIDTH_ALPHA]);;

let RH_RESONANCE_INTEGRATION_FOUNDATION_DIGIT_LT = prove
 (`!q n l e.
        l < n /\ e IN rh_resonance_labels q n
        ==> rh_reflection_mirror_word_of n (ixfst (ixfst e)) l < q /\
            rh_reflection_mirror_word_of n (ixsnd e) l < q`,
  ASM_SMT_TAC[rh_resonance_labels; rh_reflection_mirror_labels;
    TR_BASIC_IXPROD_FST_SND; RH_REFLECTION_MIRROR_WORDS]);;

let RH_RESONANCE_INITIAL_RES_FST = prove
 (`!q n l e.
        rh_digit_prime q /\ l < n /\ e IN rh_resonance_labels q n
        ==> rh_digit_prime_res q (FST (rh_resonance_initial_input q n l e)) =
            &(rh_reflection_mirror_word_of n (ixfst (ixfst e)) l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_INTEGRATION_FOUNDATION_DIGIT_LT o
  CONJ (ASSUME `(l:num) < n`)) THEN
  REWRITE_TAC[rh_resonance_initial_input; rh_digit_prime_res;
            rh_digit_prime_rep_one; rh_digit_prime_rep; EXP_1] THEN
  ASM_SMT_TAC[INT_REM_EQ_SELF]);;

let RH_RESONANCE_INITIAL_RES_SND = prove
 (`!q n l e.
        rh_digit_prime q /\ l < n /\ e IN rh_resonance_labels q n
        ==> rh_digit_prime_res q (SND (rh_resonance_initial_input q n l e)) =
            &(rh_reflection_mirror_word_of n (ixsnd e) l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_INTEGRATION_FOUNDATION_DIGIT_LT o
  CONJ (ASSUME `(l:num) < n`)) THEN
  REWRITE_TAC[rh_resonance_initial_input; rh_digit_prime_res;
            rh_digit_prime_rep_one; rh_digit_prime_rep; rh_digit_prime_alpha;
            rh_digit_prime_beta; EXP_1; INT_POW_1] THEN
  ASM_SMT_TAC[INT_REM_MUL_ADD; INT_REM_EQ_SELF]);;

let RH_RESONANCE_INITIAL_RESIDUAL = prove
 (`!q n l e.
        rh_digit_prime q
        ==> SND (rh_resonance_initial_input q n l e) -
            rh_digit_prime_alpha q * FST (rh_resonance_initial_input q n l e) =
            rh_digit_prime_rep_one q
              (rh_digit_prime_res q (SND (rh_resonance_initial_input q n l e)))`,
  REWRITE_TAC[rh_resonance_initial_input; rh_digit_prime_res;
    rh_digit_prime_rep_one; rh_digit_prime_rep; rh_digit_prime_alpha;
    rh_digit_prime_beta; EXP_1; INT_POW_1; INT_REM_MUL_ADD; INT_REM_REM] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The initial state, its variants for pricing, and the toll.                *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_initial_start = new_definition
 `rh_resonance_initial_start (q:num) (p:num#real) (n:num) =
    rh_view_prod
      (rh_reflection_mirror_base_view q n (rh_resonance_params_ssites p)
         (rh_resonance_params_kinsites p))
      (rh_view_copies (rh_reflection_mirror_words q n)
         (rh_resonance_params_kinsites p) (\x:idx. x))`;;

let RH_RESONANCE_INITIAL_START_CARRIER = prove
 (`!q (p:num#real) n.
        rh_view_carrier (rh_resonance_initial_start q p n) =
        rh_resonance_labels q n`,
  ASM_SMT_TAC[rh_resonance_initial_start; RH_VIEW_REL_PROD; rh_resonance_labels;
    RH_REFLECTION_MIRROR_BASE_VIEW_REL; RH_RESONANCE_PARAMS_SITES_FINITE;
    RH_VIEW_REL_COPIES]);;

let RH_RESONANCE_INITIAL_START_STATE = prove
 (`!q (p:num#real) n.
        prime q ==> rh_birth_state (rh_resonance_initial_start q p n)`,
  ASM_SMT_TAC[rh_birth_state; RH_RESONANCE_INITIAL_START_CARRIER;
    rh_resonance_labels; PRIME_IMP_NZ; TR_BASIC_FINITE_IXPROD;
    RH_REFLECTION_MIRROR_LABELS; RH_REFLECTION_MIRROR_WORDS;
    TR_BASIC_IXPROD_EQ_EMPTY; CARD_CLAUSES; EXP_EQ_0]);;

let rh_resonance_initial_extra = new_definition
 `rh_resonance_initial_extra (q:num) (n:num) (D:real^2->bool) =
    rh_view_copies (rh_resonance_labels q n) D ixsnd`;;

let rh_resonance_initial_toll = new_definition
 `rh_resonance_initial_toll (q:num) (p:num#real) (D:real^2->bool) =
    log(&q) *
    (rh_cell_width (rh_cell_sup (rh_resonance_params_kin p) (rh_cell_hull D)) -
     rh_cell_width (rh_resonance_params_kin p))`;;

let rh_resonance_initial_reveal = new_definition
 `rh_resonance_initial_reveal (q:num) (n:num) =
    rh_view_copy (rh_resonance_labels q n) (vector[-- &1; &1]:real^2)
      (\e. rh_reflection_mirror_permuted n (ixfst e))`;;

let RH_RESONANCE_INITIAL_EXTRA_EMPTY = prove
 (`!q n. rh_resonance_initial_extra q n {} =
         rh_view_bot (rh_resonance_labels q n)`,
  REWRITE_TAC[rh_resonance_initial_extra; RH_VIEW_EXT] THEN
  ASM_SMT_TAC[RH_VIEW_REL_COPIES; FINITE_EMPTY; RH_VIEW_REL_BOT]);;

let RH_RESONANCE_INITIAL_TOLL_EMPTY = prove
 (`!q (p:num#real). rh_resonance_initial_toll q p {} = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_initial_toll] THEN
  SUBGOAL_THEN
   `rh_cell_sup (rh_resonance_params_kin p) (rh_cell_hull {}) =
  rh_resonance_params_kin p`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_cell_sup; rh_cell_hull; CONVEX_HULL_SING] THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_CELLS; RH_CELL_ZERO_MEM; CONVEX_HULL_EQ;
    RH_CELL_CONVEX];
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO]]);;

let RH_RESONANCE_INITIAL_HOLDS_CTRL = prove
 (`!q (p:num#real) n.
        rh_view_holds_on (rh_view_center (rh_resonance_initial_start q p n))
          (rh_resonance_params_s p) (rh_resonance_initial_ctrl n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_params_s; rh_cell_hull] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_ON_CONVEX_HULL THEN
  ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_INSERT_ZERO; rh_view_holds_on; RH_VIEW_HAS_HOLDS;
    rh_view_has; RH_VIEW_REL_CENTER; rh_resonance_initial_start; RH_VIEW_REL_PROD;
    RH_REFLECTION_MIRROR_BASE_VIEW_REL; RH_RESONANCE_PARAMS_SITES_FINITE;
    rh_resonance_initial_ctrl]);;

let RH_RESONANCE_INITIAL_HELD_INPUT = prove
 (`!q (p:num#real) n.
        rh_digit_prime q
        ==> rh_resonance_held (rh_resonance_initial_start q p n)
              (rh_resonance_params_kin p) n (rh_resonance_initial_input q n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_held] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_params_kin; rh_cell_hull] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_ON_CONVEX_HULL THEN
  REWRITE_TAC[rh_view_holds_on] THEN X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_VIEW_HAS_HOLDS THEN
  SIMP_TAC[rh_view_has; RH_VIEW_REL_CENTER; rh_resonance_initial_start;
    RH_VIEW_REL_PROD; RH_REFLECTION_MIRROR_BASE_VIEW_REL;
    RH_RESONANCE_PARAMS_SITES_FINITE; RH_VIEW_REL_COPIES] THEN
  ASM_SMT_TAC[rh_resonance_initial_input]);;

let RH_RESONANCE_INITIAL_START_EXTRA = prove
 (`!q (p:num#real) n D.
        FINITE D
        ==> rh_view_sup (rh_resonance_initial_start q p n)
                        (rh_resonance_initial_extra q n D) =
            rh_view_prod
              (rh_reflection_mirror_base_view q n (rh_resonance_params_ssites p)
                 (rh_resonance_params_kinsites p))
              (rh_view_copies (rh_reflection_mirror_words q n)
                 (rh_resonance_params_kinsites p UNION D) (\x:idx. x))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[rh_resonance_initial_start; rh_resonance_initial_extra; RH_VIEW_EXT;
    RH_VIEW_REL_SUP; RH_VIEW_REL_PROD; RH_REFLECTION_MIRROR_BASE_VIEW_REL;
    RH_RESONANCE_PARAMS_SITES_FINITE; RH_VIEW_REL_COPIES; FINITE_UNION;
    rh_resonance_labels]);;

let RH_RESONANCE_INITIAL_START_EXTRA_REVEAL = prove
 (`!q (p:num#real) n D.
        FINITE D
        ==> rh_view_sup
              (rh_view_sup (rh_resonance_initial_start q p n)
                           (rh_resonance_initial_extra q n D))
              (rh_resonance_initial_reveal q n) =
            rh_view_prod
              (rh_view_sup
                 (rh_reflection_mirror_base_view q n (rh_resonance_params_ssites p)
                    (rh_resonance_params_kinsites p))
                 (rh_view_copy (rh_reflection_mirror_labels q n)
                    (vector[-- &1; &1]:real^2) (rh_reflection_mirror_permuted n)))
              (rh_view_copies (rh_reflection_mirror_words q n)
                 (rh_resonance_params_kinsites p UNION D) (\x:idx. x))`,
  ASM_SIMP_TAC[RH_RESONANCE_INITIAL_START_EXTRA] THEN
  REWRITE_TAC[rh_resonance_initial_reveal; RH_VIEW_EXT; RH_VIEW_REL_SUP;
            RH_VIEW_REL_PROD; RH_VIEW_REL_COPY] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_BASE_VIEW_REL; RH_RESONANCE_PARAMS_SITES_FINITE;
    RH_VIEW_REL_COPIES; FINITE_UNION; rh_resonance_labels; INTER_IDEMPOT]);;

(* ------------------------------------------------------------------------- *)
(* Choosing parameters of pulses.                                            *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_exponent = new_definition
 `rh_resonance_exponent = 200000`;;

let rh_resonance_tuned = new_definition
 `rh_resonance_tuned (q:num) (s:rh_scale) (p:num#real) (j:num) <=>
    10 EXP 6 <= q /\
    rh_resonance_params_b p = rh_digit_big_r s j /\
    rh_resonance_params_k p =
      (if rh_digit_low s j then rh_primes_scale_m s else q) /\
    rh_resonance_initial_height q <= log(rh_resonance_params_b p) /\
    rh_resonance_initial_height q <= &(rh_primes_scale_b s) /\
    &q <= log(rh_resonance_params_b p) /\
    &1000 * &q pow 2 <= rh_resonance_params_b p`;;

(* The tuning conditions with any real h in the place of the height of the   *)
(* input: for large scales every digit has parameters that meet them.        *)

let RH_RESONANCE_EXISTS_TUNED_HEIGHT = prove
 (`!q h sa x.
        10 EXP 6 <= q
        ==> rh_primes_scale_large q sa
              (\s. !j. j IN rh_digit s
                       ==> ?p. rh_resonance_params q p /\
                               (10 EXP 6 <= q /\
                                rh_resonance_params_b p = rh_digit_big_r s j /\
                                rh_resonance_params_k p =
                                  (if rh_digit_low s j then rh_primes_scale_m s
                                   else q) /\
                                h <= log(rh_resonance_params_b p) /\
                                h <= &(rh_primes_scale_b s) /\
                                &q <= log(rh_resonance_params_b p) /\
                                &1000 * &q pow 2 <= rh_resonance_params_b p) /\
                               x <= rh_resonance_params_b p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= q /\ &10 pow 6 <= &q` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `sa:num#real`; `&1000 * &q pow 2`]
       RH_DIGIT_EVENTUALLY_BIG_R_GE) THEN
  MP_TAC(ISPECL [`q:num`; `sa:num#real`; `exp(&q)`]
       RH_DIGIT_EVENTUALLY_BIG_R_GE) THEN
  MP_TAC(ISPECL [`q:num`; `sa:num#real`; `exp h`]
       RH_DIGIT_EVENTUALLY_BIG_R_GE) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_EVENTUALLY_BIG_R_GE) THEN
  MP_TAC(ISPECL [`q:num`; `sa:num#real`; `h:real`]
       RH_PRIMES_SCALE_TENDSTO_B_REAL) THEN
  REWRITE_TAC[rh_primes_scale_large] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `N3:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N4:num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `N5:num`) THEN
  EXISTS_TAC `(N1:num) + N2 + N3 + N4 + N5` THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `s:rh_scale`) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC]) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(fun th -> try MP (SPEC `j:num` th) (ASSUME `j IN rh_digit s`)
                         with _ -> th) THEN
  EXISTS_TAC `((if rh_digit_low s j then rh_primes_scale_m s else q),
             rh_digit_big_r s j)` THEN
  ASM_REWRITE_TAC[rh_resonance_params; rh_resonance_params_k;
    rh_resonance_params_b] THEN
  SUBGOAL_THEN
   `&q <= log(rh_digit_big_r s j) /\ h <= log(rh_digit_big_r s j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&q <= &q pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_M_GE];
    ASM_SMT_TAC[rh_primes_scale; EXP_1];
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RH_DIGIT_BIG_R_LOW] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&(rh_primes_scale_m s) pow 1` THEN ASM_SMT_TAC[REAL_POW_MONO;
        RH_PRIMES_SCALE_M_GE];
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_EXISTS_TUNED = prove
 (`!q sa x.
        rh_digit_prime q /\ 10 EXP 6 <= q
        ==> rh_primes_scale_large q sa
              (\s. !j. j IN rh_digit s
                       ==> ?p. rh_resonance_params q p /\
                               rh_resonance_tuned q s p j /\
                               x <= rh_resonance_params_b p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tuned] THEN
  MATCH_MP_TAC RH_RESONANCE_EXISTS_TUNED_HEIGHT THEN ASM_REWRITE_TAC[]);;

let RH_RESONANCE_TUNED_K_LOW = prove
 (`!q s (p:num#real) j.
        rh_resonance_tuned q s p j /\ rh_digit_low s j
        ==> rh_resonance_params_k p = rh_primes_scale_m s`,
  REWRITE_TAC[rh_resonance_tuned] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let RH_RESONANCE_TUNED_K_HIGH = prove
 (`!q s (p:num#real) j.
        rh_resonance_tuned q s p j /\ ~rh_digit_low s j
        ==> rh_resonance_params_k p = q`,
  REWRITE_TAC[rh_resonance_tuned] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let RH_RESONANCE_TUNED_B_LOW = prove
 (`!q s (p:num#real) j.
        rh_resonance_tuned q s p j /\ rh_digit_low s j
        ==> rh_resonance_params_b p = &(rh_primes_scale_m s) pow 100`,
  ASM_SMT_TAC[rh_resonance_tuned; RH_DIGIT_BIG_R_LOW]);;

let RH_RESONANCE_TUNED_TAU = prove
 (`!q sa s (p:num#real) j.
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_resonance_tuned q s p j
        ==> inv(rh_resonance_params_b p) <= rh_digit_tau s j`,
  REWRITE_TAC[rh_resonance_tuned] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM RH_DIGIT_TAU_SQ] THEN
  MP_TAC(SPEC_ALL RH_DIGIT_TAU_POS) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_TAU_LE_ONE) THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[REAL_POW_2] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let RH_RESONANCE_TUNED_ACCURACY = prove
 (`!q sa s (p:num#real) j.
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_resonance_tuned q s p j
        ==> inv(rh_resonance_params_b p) <=
            &rh_resonance_exponent / rh_digit_big_r s j`,
  ASM_SMT_TAC[rh_resonance_tuned; rh_resonance_exponent; real_div;
    RH_DIGIT_BIG_R_POS; REAL_LE_INV]);;

let RH_RESONANCE_TUNED_RAW_SIZE = prove
 (`!q sa s (p:num#real) j.
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_resonance_tuned q s p j
        ==> rh_resonance_params_b p pow 2000 <=
            &(rh_primes_scale_m s) pow rh_resonance_exponent`,
  REWRITE_TAC[rh_resonance_tuned] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_resonance_exponent] THEN
  MP_TAC(SPEC_ALL RH_DIGIT_BIG_R_POS) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_BIG_R_UPPER) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `200000 = 100 * 2000` SUBST1_TAC THENL
   [ARITH_TAC; REWRITE_TAC[GSYM REAL_POW_POW]] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* The two width bounds of a high digit from the tuning conditions that they *)
(* use (the conditions on the height of the input are not among them).       *)

let RH_RESONANCE_TUNED_RAW_WIDTHS = prove
 (`!q sa s (p:num#real) j.
        rh_primes_scale q sa s /\ j IN rh_digit s /\ 10 EXP 6 <= q /\
        rh_resonance_params_b p = rh_digit_big_r s j /\
        rh_resonance_params_k p = q /\
        &q <= log(rh_resonance_params_b p)
        ==> &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4 <=
            log(rh_digit_big_r s j) pow rh_resonance_exponent /\
            &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4 <=
            log(&(rh_primes_scale_m s)) pow rh_resonance_exponent`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&q <= log(rh_digit_big_r s j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_resonance_exponent] THEN
  MP_TAC(SPEC_ALL RH_DIGIT_ONE_LE_LOG_BIG_R) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_BIG_R_POS) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_BIG_R_UPPER) THEN
  MP_TAC(SPECL [`q:num`; `sa:num#real`; `s:rh_scale`] RH_PRIMES_SCALE_M_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `log(rh_digit_big_r s j) <= &100 * log(&(rh_primes_scale_m s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `&10 pow 6 <= &q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  ABBREV_TAC `l = log(rh_digit_big_r s j)` THEN
  ABBREV_TAC `L = log(&(rh_primes_scale_m s))` THEN
  SUBGOAL_THEN `&100 <= L /\ &q * l pow 4 <= l pow 5` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `5 = SUC 4`; real_pow] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&1 <= l ==> &0 <= l`];
    ALL_TAC] THEN
  CONJ_TAC THEN TRANS_TAC REAL_LE_TRANS `l pow 5` THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(L pow 2) pow 5` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`&100`; `L:real`; `L:real`] REAL_LE_RMUL) THEN
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[REAL_POW_POW; REAL_POW_MONO]]);;

let RH_RESONANCE_TUNED_RAW_WIDTH = prove
 (`!q sa s (p:num#real) j.
        rh_digit_prime q /\ rh_resonance_params q p /\
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_resonance_tuned q s p j /\ ~rh_digit_low s j
        ==> &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4 <=
            log(rh_digit_big_r s j) pow rh_resonance_exponent`,
  ASM_SMT_TAC[rh_resonance_tuned; RH_RESONANCE_TUNED_RAW_WIDTHS]);;

let RH_RESONANCE_TUNED_RAW_BANK_WIDTH = prove
 (`!q sa s (p:num#real) j.
        rh_digit_prime q /\ rh_resonance_params q p /\
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_resonance_tuned q s p j /\ ~rh_digit_low s j
        ==> &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4 <=
            log(&(rh_primes_scale_m s)) pow rh_resonance_exponent`,
  ASM_SMT_TAC[rh_resonance_tuned; RH_RESONANCE_TUNED_RAW_WIDTHS]);;

let RH_RESONANCE_TUNED_LOW_WIDTH = prove
 (`!q sa s (p:num#real) j x.
        rh_digit_prime q /\ rh_resonance_params q p /\
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_resonance_tuned q s p j /\ rh_digit_low s j /\
        rh_width_le x (&(rh_resonance_params_k p) *
                       log(rh_resonance_params_b p) pow 4)
        ==> rh_width_le
              (rh_digit_prime_quot_pow q j 1 (rh_resonance_params_k p) * x)
              (&j * rh_digit_prime_c q +
               &(rh_primes_scale_m s) *
               log(rh_digit_big_r s j) pow rh_resonance_exponent)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
  EXISTS_TAC
   `(&j * rh_digit_prime_c q -
   &(rh_resonance_params_k p) * (&1 * rh_digit_prime_c q) +
   (&(rh_resonance_params_k p) + &1) * rh_digit_prime_cc q) +
  &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_WIDTH_LE_MUL; RH_DIGIT_PRIME_WIDTH_QUOT_POW];
  ALL_TAC] THEN
  UNDISCH_TAC `rh_resonance_tuned q s p j` THEN
  REWRITE_TAC[rh_resonance_tuned] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_resonance_exponent; rh_digit_prime_cc] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_C_POS) THEN
  ABBREV_TAC `l = log(rh_digit_big_r s j)` THEN
  ABBREV_TAC `m = &(rh_primes_scale_m s)` THEN
  ABBREV_TAC `c = rh_digit_prime_c q` THEN
  MP_TAC(ISPECL [`m:real`; `c:real`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`m:real`; `&1`; `l pow 4`] REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`m * l pow 4`; `&3`; `l:real`] REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`m:real`; `l pow 5`; `l pow 200000`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[REAL_POW_MONO; RH_PRIMES_SCALE_M_GE;
    REAL_POW_LE_1]);;
