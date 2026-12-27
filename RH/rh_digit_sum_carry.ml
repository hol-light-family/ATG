(* ========================================================================= *)
(* Closing the ledger. A ledger that reached full precision N is converted   *)
(* into an admissible configuration with large gain: share the accumulated   *)
(* signal on the read frame (with small mass outside the aperture), send     *)
(* the carry to the final site, and bound the gain below by the quota.       *)
(*                                                                           *)
(*   RH_DIGIT_SUM_UNBOUNDED_GAIN_OF_FULL_PRECISION                           *)
(*                      rh_unbounded_gain, if full precision is attainable   *)
(*                      at all large scales                                  *)
(*                                                                           *)
(* Encoding (RH/rh_digit_sum_invariant.ml, RH/rh_comparison_gain.ml):        *)
(* the typing of the parameters is explicit (rh_digit_prime q,               *)
(* rh_primes_scale_params sa, the cold prices); a good read frame is r       *)
(* with rh_read_frame r /\ rh_read_frame_good r; n is nonzero by             *)
(* ~(n = 0); the full precision N is rh_primes_scale_n s. The lemmas         *)
(* RH_DIGIT_SUM_CARRY_... (carries, the closing view, the margin and gain    *)
(* estimates) are internal. The degree [K:Q] is 1 (K = Q).                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_comparison_aperture_mass.ml";;
needs "RH/rh_comparison_frame_existence.ml";;
needs "RH/rh_digit_sum_invariant.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_primes_digit_box.ml";;
needs "RH/rh_primes_digit_residue.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_DIGIT_SUM_CARRY_MOD_CARRIER = prove
 (`!M x. 0 < M
         ==> (x IN ring_carrier (integer_mod_ring M) <=> &0 <= x /\ x < &M)`,
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM]);;

let RH_DIGIT_SUM_CARRY_EXP_POS = prove
 (`!q k. rh_digit_prime q ==> 0 < q /\ 0 < q EXP k`,
  MESON_TAC[RH_DIGIT_PRIME_Q_POS; EXP_LT_0; LT_NZ]);;

let RH_DIGIT_SUM_CARRY_DIGIT_LT = prove
 (`!m n w i. w IN rh_reflection_mirror_words m n /\ i < n
             ==> rh_reflection_mirror_word_of n w i < m`,
  SMT_TAC[RH_REFLECTION_MIRROR_WORDS]);;

let RH_DIGIT_SUM_CARRY_LANE_DIGIT = prove
 (`!n (y:num->int) i.
        i < n
        ==> rh_reflection_mirror_word_of n (rh_resonance_lane_code n y) i =
            num_of_int (y i)`,
  SIMP_TAC[rh_resonance_lane_code; RH_REFLECTION_MIRROR_WORD_OF_CODE]);;

let RH_DIGIT_SUM_CARRY_RED_NONNEG = prove
 (`!q k x. rh_digit_prime q ==> &0 <= rh_digit_prime_red q k x`,
  ASM_SMT_TAC[rh_digit_prime_red; RH_DIGIT_SUM_CARRY_EXP_POS]);;

let RH_DIGIT_SUM_CARRY_WITH_FINAL_CARRIER = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low) n (y:num->idx->int).
        FINITE J
        ==> rh_view_carrier (rh_view_with_final q V J lows n y) =
            rh_view_carrier V`,
  SIMP_TAC[rh_view_with_final; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
           RH_VIEW_REL_WITH_LOWS; INTER_IDEMPOT]);;

let RH_DIGIT_SUM_CARRY_COLD_FLEX = prove
 (`!(k:A ring) P. rh_cold_price k P ==> rh_flex_price k (rh_triv_av k) P`,
  SIMP_TAC[rh_cold_price; rh_price]);;

let RH_DIGIT_SUM_CARRY_GROUP_SUM3 = prove
 (`!(G:A group) (f:num->A).
        abelian_group G /\ f 0 IN group_carrier G /\
        f 1 IN group_carrier G /\ f 2 IN group_carrier G
        ==> group_sum G {i | i < 3} f =
            group_mul G (f 0) (group_mul G (f 1) (f 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | i < 3} = 0 INSERT 1 INSERT {2}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `0`; `1 INSERT {2}`; `f:num->A`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  MP_TAC(ISPECL [`G:A group`; `1`; `{2}`; `f:num->A`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_INSERT; FINITE_SING; IN_INSERT; NOT_IN_EMPTY; ARITH_EQ;
    GROUP_SUM_SING]);;

let RH_DIGIT_SUM_CARRY_LANE_SUM3 = prove
 (`!M n p0 p1 p2 i.
        ~(M = 0) /\
        p0 IN rh_reflection_mirror_words M n /\
        p1 IN rh_reflection_mirror_words M n /\
        p2 IN rh_reflection_mirror_words M n /\ i < n
        ==> rh_reflection_mirror_word_of n
              (group_mul (rh_resonance_lane_group M n) p0
                 (group_mul (rh_resonance_lane_group M n) p1 p2)) i =
            (rh_reflection_mirror_word_of n p0 i +
             rh_reflection_mirror_word_of n p1 i +
             rh_reflection_mirror_word_of n p2 i) MOD M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_word_code n
      (\i. (rh_reflection_mirror_word_of n p1 i +
            rh_reflection_mirror_word_of n p2 i) MOD M) IN
    rh_reflection_mirror_words M n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_LANE_CODE_MEM THEN ASM_SIMP_TAC[MOD_LT_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE; MOD_ADD_MOD; MOD_MOD_REFL;
    RH_RESONANCE_LANE_GROUP]);;

let RH_DIGIT_SUM_CARRY_EXISTS = prove
 (`!q sa s n (V:(real^2)view) (w:num->idx->int).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        (!i e. i < n /\ e IN rh_view_carrier V
               ==> rh_width_le (w i e)
                     (rh_digit_sum_acc_width q s (rh_primes_scale_n s)))
        ==> ?c. !z i.
              z IN rh_shares {j:num | j < 3}
                     (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
                     (rh_view_carrier V)
                     (rh_digit_sum_residue q (rh_primes_scale_n s) n w) /\
              i < n
              ==> c z i IN rh_width_box
                    (rh_digit_sum_slack (rh_primes_scale_m s) +
                     (&2 + &2 * rh_digit_prime_cc q + log(&3) + log(&2))) /\
                  w i (rh_shares_base z) =
                  (rh_digit_prime_rep q (rh_primes_scale_n s)
                     (&(rh_reflection_mirror_word_of n
                          (rh_shares_part {j:num | j < 3} z 0) i)) +
                   rh_digit_prime_rep q (rh_primes_scale_n s)
                     (&(rh_reflection_mirror_word_of n
                          (rh_shares_part {j:num | j < 3} z 1) i)) +
                   rh_digit_prime_rep q (rh_primes_scale_n s)
                     (&(rh_reflection_mirror_word_of n
                          (rh_shares_part {j:num | j < 3} z 2) i))) +
                  rh_digit_prime_beta q (rh_primes_scale_n s) * c z i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `N = rh_primes_scale_n s` THEN
  SUBGOAL_THEN `~(q EXP N = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_DIGIT_SUM_CARRY_EXP_POS; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`q EXP N`; `n:num`] RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < 3}`; `rh_resonance_lane_group (q EXP N) n`;
                 `rh_view_carrier (V:(real^2)view)`;
                 `rh_digit_sum_residue q N n w`; `z:idx`] RH_SHARES_IN) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `p0 = rh_reflection_mirror_word_of n
                     (rh_shares_part {j:num | j < 3} z 0) i` THEN
  ABBREV_TAC `p1 = rh_reflection_mirror_word_of n
                     (rh_shares_part {j:num | j < 3} z 1) i` THEN
  ABBREV_TAC `p2 = rh_reflection_mirror_word_of n
                     (rh_shares_part {j:num | j < 3} z 2) i` THEN
  SUBGOAL_THEN
   `rh_digit_prime_red q N ((w:num->idx->int) i (rh_shares_base z)) =
    &((p0 + p1 + p2) MOD (q EXP N))`
  (LABEL_TAC "red") THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_CARRY_GROUP_SUM3; RH_DIGIT_SUM_CARRY_LANE_SUM3; rh_digit_sum_residue;
     RH_DIGIT_SUM_CARRY_LANE_DIGIT; RH_DIGIT_SUM_CARRY_RED_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `p0 < q EXP N /\ p1 < q EXP N /\ p2 < q EXP N`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_CARRY_DIGIT_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p < q EXP N
                    ==> rh_digit_prime_rep q N (&p) rem &(q EXP N) = &p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_digit_prime; RH_DIGIT_SUM_CARRY_MOD_CARRIER; rh_digit_prime_red];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_digit_prime_beta q N divides
    ((w:num->idx->int) i (rh_shares_base z) -
     (rh_digit_prime_rep q N (&p0) + rh_digit_prime_rep q N (&p1) +
      rh_digit_prime_rep q N (&p2)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2
      (GEN_REWRITE_RULE I [rh_digit_prime] th)))]) THEN
    MATCH_MP_TAC(INTEGER_RULE `(x:int == y) (mod n) ==> n divides (x - y)`) THEN
    REMOVE_THEN "red" MP_TAC THEN
    REWRITE_TAC[GSYM INT_REM_EQ; rh_digit_prime_red] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD; INT_REM_EQ] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(a:int == a') (mod n) /\ (b == b') (mod n) /\ (c == c') (mod n)
      ==> (a + b + c == a' + b' + c') (mod n)`) THEN
    ASM_SIMP_TAC[GSYM INT_REM_EQ; INT_REM_LT; INT_POS; INT_OF_NUM_LT];
    ALL_TAC] THEN
  ABBREV_TAC `L = rh_digit_prime_rep q N (&p0) +
                  rh_digit_prime_rep q N (&p1) +
                  rh_digit_prime_rep q N (&p2)` THEN
  EXISTS_TAC `rh_digit_prime_div q N
                ((w:num->idx->int) i (rh_shares_base z) - L)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_DIGIT_PRIME_MUL_DIV]] THEN
  REWRITE_TAC[rh_width_box; IN_ELIM_THM] THEN
  SUBGOAL_THEN `rh_width_le L (&N * rh_digit_prime_c q + rh_digit_prime_cc q +
                               log(&3))` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    MAP_EVERY (fun t -> MP_TAC(SPECL [`q:num`; `N:num`; t]
      RH_DIGIT_PRIME_WIDTH_REP)) [`&p0:int`; `&p1:int`; `&p2:int`] THEN
    ASM_SIMP_TAC[rh_width_le; int_add_th; REAL_EXP_ADD; EXP_LOG; REAL_ARITH `&0 < &3`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(w:num->idx->int) i (rh_shares_base z)`; `L:int`;
                `rh_digit_sum_acc_width q s N`;
                `&N * rh_digit_prime_c q + rh_digit_prime_cc q + log(&3)`]
    RH_WIDTH_LE_SUB) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_DIGIT_PRIME_WIDTH_DIV o
    CONJ (ASSUME `rh_digit_prime q`)) THEN
  ASM_SMT_TAC[RH_WIDTH_LE_MONO; rh_digit_sum_acc_width; RH_DIGIT_SUM_CREDIT_END;
    RH_DIGIT_SUM_SLACK_NONNEG; RH_PRIMES_SCALE_M_POS; LOG_POS; rh_digit_prime]);;

let RH_DIGIT_SUM_CARRY_CLOSE_REL = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (u:real^2) (f:idx->A).
     FINITE J /\ (!i. i IN J ==> FINITE (s i))
     ==> rh_view_carrier
           (rh_view_sup (rh_view_read J g V x s)
              (rh_view_copy (rh_shares J g (rh_view_carrier V) x) u f)) =
         rh_shares J g (rh_view_carrier V) x /\
         !t z z'.
           rh_view_rel
             (rh_view_sup (rh_view_read J g V x s)
                (rh_view_copy (rh_shares J g (rh_view_carrier V) x) u f))
             t z z' <=>
           rh_view_rel (rh_view_read J g V x s) t z z' /\
           (t = u ==> f z = f z')`,
  SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; RH_VIEW_REL_READ;
           INTER_IDEMPOT] THEN
  SMT_TAC[]);;

let RH_DIGIT_SUM_CARRY_CLOSE_LE = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (u:real^2) (f:idx->A).
     FINITE J /\ (!i. i IN J ==> FINITE (s i))
     ==> rh_view_le
           (rh_view_comap
              (rh_view_carrier
                 (rh_view_sup (rh_view_read J g V x s)
                    (rh_view_copy (rh_shares J g (rh_view_carrier V) x) u f)))
              V rh_shares_base)
           (rh_view_center
              (rh_view_sup (rh_view_read J g V x s)
                 (rh_view_copy (rh_shares J g (rh_view_carrier V) x) u f)))`,
  ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER; RH_DIGIT_SUM_CARRY_CLOSE_REL;
    RH_VIEW_REL_READ]);;

let RH_DIGIT_SUM_CARRY_CLOSE_HAS_PART = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (u:real^2) (f:idx->A) i t (F:idx->C).
     FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\ i IN J /\ t IN s i
     ==> rh_view_has
           (rh_view_center
              (rh_view_sup (rh_view_read J g V x s)
                 (rh_view_copy (rh_shares J g (rh_view_carrier V) x) u f)))
           t (\z. F (rh_shares_part J z i))`,
  ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_CENTER; RH_DIGIT_SUM_CARRY_CLOSE_REL; RH_VIEW_REL_READ]);;

let RH_DIGIT_SUM_CARRY_CLOSE_HAS_BASE = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (u:real^2) (f:idx->A) t (h:idx->C).
     FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\ rh_view_has V t h
     ==> rh_view_has
           (rh_view_center
              (rh_view_sup (rh_view_read J g V x s)
                 (rh_view_copy (rh_shares J g (rh_view_carrier V) x) u f)))
           t (\z. h (rh_shares_base z))`,
  ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_CENTER; RH_DIGIT_SUM_CARRY_CLOSE_REL; RH_VIEW_REL_READ]);;

let RH_DIGIT_SUM_CARRY_ADMISSIBLE = prove
 (`!q sa s (kh:A ring) H Jq D r n (V:(real^2)view) (J:idx->bool)
    (a:idx->rh_low) (y:num->idx->int) (w:num->idx->int) (c:idx->num->int) (f:idx->idx) C
    (kty:K->bool) (bty:B->bool).
     rh_digit_prime q /\ rh_primes_scale q sa s /\
     rh_read_frame r /\ rh_read_frame_good r /\
     rh_digit_sum_progress q s kh H Jq D r (rh_primes_scale_n s) V J a n y w
       kty bty /\
     (!z i. z IN rh_shares {j:num | j < 3}
                   (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
                   (rh_view_carrier V)
                   (rh_digit_sum_residue q (rh_primes_scale_n s) n w) /\
            i < n
            ==> w i (rh_shares_base z) =
                (rh_digit_prime_rep q (rh_primes_scale_n s)
                   (&(rh_reflection_mirror_word_of n
                        (rh_shares_part {j:num | j < 3} z 0) i)) +
                 rh_digit_prime_rep q (rh_primes_scale_n s)
                   (&(rh_reflection_mirror_word_of n
                        (rh_shares_part {j:num | j < 3} z 1) i)) +
                 rh_digit_prime_rep q (rh_primes_scale_n s)
                   (&(rh_reflection_mirror_word_of n
                        (rh_shares_part {j:num | j < 3} z 2) i))) +
                rh_digit_prime_beta q (rh_primes_scale_n s) * c z i) /\
     (!z z' i. z IN rh_shares {j:num | j < 3}
                      (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
                      (rh_view_carrier V)
                      (rh_digit_sum_residue q (rh_primes_scale_n s) n w) /\
               z' IN rh_shares {j:num | j < 3}
                      (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
                      (rh_view_carrier V)
                      (rh_digit_sum_residue q (rh_primes_scale_n s) n w) /\
               f z = f z' /\ i < n
               ==> c z i = c z' i) /\
     D + 3 <= C /\
     rh_digit_sum_output_width q (rh_primes_scale_m s) <=
     &(rh_primes_scale_m s) * rh_digit_prime_c q +
     &C * sqrt(log(&(rh_primes_scale_m s)))
     ==> rh_admissible q s C
           (rh_view_sup
              (rh_view_read {j:num | j < 3}
                 (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n) V
                 (rh_digit_sum_residue q (rh_primes_scale_n s) n w)
                 (rh_read_frame_shares r))
              (rh_view_copy
                 (rh_shares {j:num | j < 3}
                    (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
                    (rh_view_carrier V)
                    (rh_digit_sum_residue q (rh_primes_scale_n s) n w))
                 rh_axis f))
           J (\i. rh_low_comap (a i) rh_shares_base) n
           (\i z. y i (rh_shares_base z)) kty bty`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dec") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE {j:num | j < 3} /\
                (!i. i IN {j:num | j < 3} ==> FINITE (rh_read_frame_shares r i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; rh_read_frame];
    ALL_TAC] THEN
  MP_TAC(end_itlist CONJ (map (ISPECL
   [`{j:num | j < 3}`;
    `rh_resonance_lane_group (q EXP rh_primes_scale_n s) n`;
    `V:(real^2)view`; `rh_digit_sum_residue q (rh_primes_scale_n s) n w`;
    `rh_read_frame_shares r`; `rh_axis`; `f:idx->idx`] o
    INST_TYPE [`:int`,`:C`])
   [RH_DIGIT_SUM_CARRY_CLOSE_REL; RH_DIGIT_SUM_CARRY_CLOSE_LE;
    RH_DIGIT_SUM_CARRY_CLOSE_HAS_BASE; RH_DIGIT_SUM_CARRY_CLOSE_HAS_PART])) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ABBREV_TAC
   `E = rh_shares {j:num | j < 3}
          (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
          (rh_view_carrier (V:(real^2)view))
          (rh_digit_sum_residue q (rh_primes_scale_n s) n w)` THEN
  ABBREV_TAC
   `W = rh_view_sup
          (rh_view_read {j:num | j < 3}
             (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n) V
             (rh_digit_sum_residue q (rh_primes_scale_n s) n w)
             (rh_read_frame_shares r))
          (rh_view_copy E rh_axis (f:idx->idx))` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "carW") (LABEL_TAC "relW"))
   (CONJUNCTS_THEN2 (LABEL_TAC "leW")
     (CONJUNCTS_THEN2 (LABEL_TAC "hasb") (LABEL_TAC "hasp")))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_digit_sum_progress]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "plow") (CONJUNCTS_THEN2
    (LABEL_TAC "phas") (CONJUNCTS_THEN2 (LABEL_TAC "pout")
    (CONJUNCTS_THEN2 (LABEL_TAC "pwidth") (CONJUNCTS_THEN2
    (LABEL_TAC "ptag") (LABEL_TAC "pprice")))))) THEN
  REWRITE_TAC[rh_admissible] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "plow" (fun th -> USE_THEN "leW"
      (MP_TAC o MATCH_MP RH_LOW_OK_PULL o CONJ th)) THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] RH_LOW_OK_MONO) THEN
    MP_TAC(SPEC_ALL RH_DIGIT_SUM_SCALE_FACTS) THEN
    MP_TAC(SPEC_ALL RH_PRIMES_SCALE_N_LE) THEN
    MP_TAC(SPECL [`q:num`; `sa:num#real`; `s:rh_scale`] RH_PRIMES_SCALE_M_POS) THEN
    MP_TAC(SPECL [`q:num`; `sa:num#real`; `s:rh_scale`] RH_PRIMES_SCALE_B_POS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `&(rh_primes_scale_n s) =
                    &(rh_primes_scale_m s) * &(rh_primes_scale_b s) pow 2`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `(m * b2) * m * b10 = (m pow 2) * (b2 * b10)`] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2; REAL_POW_ADD; REAL_POW_MONO];
      TRANS_TAC REAL_LE_TRANS
       `&(rh_primes_scale_m s) pow 3 * &(rh_primes_scale_m s) pow D` THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE; REAL_POW_ADD; REAL_POW_MONO]];
    ASM_SMT_TAC[RH_WIDTH_LE_MONO; RH_SHARES_IN];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_core_test (k:K ring) (A:B ring) alg (rh_view_carrier (W:(real^2)view))
      red ph /\
    rh_core_test_available k spec (rh_primes_scale_m s) ph W /\
    ring_homomorphism (k,A) alg`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_tag_test; rh_tag_test_good; rh_spectral_algebra];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CORE_TEST_EVAL_HOM o
    CONJ (ASSUME `ring_homomorphism (k,A) (alg:K->B)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "evin") (CONJUNCTS_THEN2
    (LABEL_TAC "evadd") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!x y. (!e. e IN (E:idx->bool) ==> x e = y e)
          ==> rh_core_test_eval (red:int->K) (ph:(idx->K)->B) x =
              rh_core_test_eval red ph y`
  (LABEL_TAC "evcongr") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[rh_core_test_eval] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [rh_core_test]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u h. rh_view_has (rh_view_center (W:(real^2)view)) u h /\
          lib_ereal_lt (lib_ereal(&3 / &4)) (rh_momentum_coord P u)
          ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                (rh_core_test_eval (red:int->K) (ph:(idx->K)->B) h) P`
  (LABEL_TAC "avail") THENL
   [ASM_SMT_TAC[RH_CORE_TEST_AVAILABLE_PASS; RH_VIEW_HAS_HOLDS];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:momentum` o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o GEN_REWRITE_RULE I [rh_read_frame_good]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `u:real^2` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `x:real^2` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (ASSUME_TAC o SYM) (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sh")))))) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "ptag" (MP_TAC o SPECL
   [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
    `red:int->K`; `rh_core_test_project (ph:(idx->K)->B) rh_shares_base`;
    `l:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_TAG_TEST_PROJECT; RH_SHARES_IN];
      ASM_SIMP_TAC[RH_TAG_TEST_GOOD_PROJECT]];
    DISCH_THEN(MP_TAC o SPECL [`j:num`; `x:real^2`]) THEN
    ASM_REWRITE_TAC[RH_CORE_TEST_PROJECT_EVAL] THEN
    DISCH_THEN(LABEL_TAC "hdiff")] THEN
  SUBGOAL_THEN
   `!i. i < 3
        ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
              (rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
                 (\z. rh_digit_prime_rep q (rh_primes_scale_n s)
                        (&(rh_reflection_mirror_word_of n
                             (rh_shares_part {j:num | j < 3} z i) j))))
              P`
  (LABEL_TAC "lpass") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REMOVE_THEN "sh" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:real^2` STRIP_ASSUME_TAC) THEN
    USE_THEN "avail" MATCH_MP_TAC THEN EXISTS_TAC `t:real^2` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "hasp" (MP_TAC o SPECL [`i:num`; `t:real^2`;
      `\p. rh_digit_prime_rep q (rh_primes_scale_n s)
             (&(rh_reflection_mirror_word_of n p j))`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_spectral_algebra_pass spec (rh_primes_scale_m s)
      (rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
         (\z. rh_digit_prime_beta q (rh_primes_scale_n s) *
              (c:idx->num->int) z j))
      P`
  (LABEL_TAC "cpass") THENL
   [USE_THEN "avail" MATCH_MP_TAC THEN EXISTS_TAC `rh_axis` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rh_view_has; RH_VIEW_REL_CENTER] THEN
      USE_THEN "relW" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RH_VIEW_REL_READ] THEN REPEAT STRIP_TAC THEN
      AP_TERM_TAC THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[RH_MOMENTUM_OF_COORD; rh_axis; DOT_2; VECTOR_2; LIB_EREAL_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (\z. (y:num->idx->int) j (rh_shares_base z)) =
    ring_sub (A:B ring)
      (rh_core_test_eval red ph (\z. (w:num->idx->int) j (rh_shares_base z)))
      (rh_core_test_eval red ph
         (\e. w j (rh_shares_base e) - y j (rh_shares_base e)))`
  SUBST1_TAC THENL
   [USE_THEN "evadd" (MP_TAC o SPECL
     [`\e. (w:num->idx->int) j (rh_shares_base e) -
           (y:num->idx->int) j (rh_shares_base e)`;
      `\z. (y:num->idx->int) j (rh_shares_base z)`]) THEN
    REWRITE_TAC[INT_ARITH `(a - b) + b:int = a`] THEN
    DISCH_THEN SUBST1_TAC THEN
    RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SUB THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_primes_scale_m s`; `alg:K->B`] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "dec" (MP_TAC o SPEC `j:num` o
    ONCE_REWRITE_RULE[SWAP_FORALL_THM]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    USE_THEN "evcongr" (fun ec -> SUBST1_TAC(MATCH_MP ec th))) THEN
  MAP_EVERY (fun t -> USE_THEN "lpass" (MP_TAC o SPEC t)) [`0`; `1`; `2`] THEN
  REWRITE_TAC[ARITH] THEN ASM_SIMP_TAC[RH_SPECTRAL_ALGEBRA_PASS_ADD; RING_ADD]);;

let RH_DIGIT_SUM_CARRY_FINAL_LE = prove
 (`!q (V:(real^2)view) (J:idx->bool) (a:idx->rh_low) n (y:num->idx->int)
    (Jr:B->bool) (g:idx group) (x:idx->idx) (s:B->real^2->bool) (u:real^2)
    (f:idx->C).
    FINITE J /\ FINITE Jr /\ (!i. i IN Jr ==> FINITE (s i))
    ==> rh_view_carrier
          (rh_view_with_final q
             (rh_view_sup (rh_view_read Jr g V x s)
                (rh_view_copy (rh_shares Jr g (rh_view_carrier V) x) u f))
             J (\i. rh_low_comap (a i) rh_shares_base) n
             (\i z. y i (rh_shares_base z))) =
        rh_view_carrier
          (rh_view_read Jr g (rh_view_with_final q V J a n y) x s) /\
        rh_view_le
          (rh_view_read Jr g (rh_view_with_final q V J a n y) x s)
          (rh_view_with_final q
             (rh_view_sup (rh_view_read Jr g V x s)
                (rh_view_copy (rh_shares Jr g (rh_view_carrier V) x) u f))
             J (\i. rh_low_comap (a i) rh_shares_base) n
             (\i z. y i (rh_shares_base z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_CARRY_WITH_FINAL_CARRIER; RH_DIGIT_SUM_CARRY_CLOSE_REL;
    RH_VIEW_REL_READ; RH_VIEW_LE_DEF; rh_view_with_final; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
    RH_VIEW_REL_WITH_LOWS; RH_LOW_DEST_COMAP; RH_LOW_RES_COMAP] THEN
  ASM_SMT_TAC[RH_SHARES_IN]);;

let RH_DIGIT_SUM_CARRY_GAIN = prove
 (`!q sa s (kh:A ring) H Jq D r n (V:(real^2)view) (J:idx->bool)
    (a:idx->rh_low) (y:num->idx->int) (w:num->idx->int) (f:idx->idx) M
    (kty:K->bool) (bty:B->bool).
     rh_digit_prime q /\ rh_primes_scale q sa s /\
     rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq /\
     rh_read_frame r /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
     FINITE J /\ ~(n = 0) /\ ~(M = 0) /\
     rh_digit_sum_progress q s kh H Jq D r (rh_primes_scale_n s) V J a n y w
       kty bty /\
     (!z. z IN rh_shares {j:num | j < 3}
                 (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
                 (rh_view_carrier V)
                 (rh_digit_sum_residue q (rh_primes_scale_n s) n w)
          ==> f z IN rh_reflection_mirror_words M n)
     ==> rh_digit_sum_quota q s D (rh_primes_scale_n s) -
         &(rh_primes_scale_n s) * log(&q) *
         rh_profile_mass (rh_read_frame_f r) -
         log(&M) <=
         rh_gain kh H q Jq
           (rh_view_sup
              (rh_view_read {j:num | j < 3}
                 (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n) V
                 (rh_digit_sum_residue q (rh_primes_scale_n s) n w)
                 (rh_read_frame_shares r))
              (rh_view_copy
                 (rh_shares {j:num | j < 3}
                    (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
                    (rh_view_carrier V)
                    (rh_digit_sum_residue q (rh_primes_scale_n s) n w))
                 rh_axis f))
           J (\i. rh_low_comap (a i) rh_shares_base) n
           (\i z. y i (rh_shares_base z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `rh_primes_scale_n s`; `n:num`; `w:num->idx->int`;
                `r:(real^2->bool)#(num->real^2->bool)`]
    RH_DIGIT_SUM_LANE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [rh_digit_sum_progress]) THEN
  ABBREV_TAC `g = rh_resonance_lane_group (q EXP rh_primes_scale_n s) n` THEN
  ABBREV_TAC `x = rh_digit_sum_residue q (rh_primes_scale_n s) n w` THEN
  ABBREV_TAC
   `E = rh_shares {j:num | j < 3} g (rh_view_carrier (V:(real^2)view)) x` THEN
  MP_TAC(ISPECL [`kh:A ring`; `H:plane_price`;
                 `g:idx group`; `V:(real^2)view`; `x:idx->idx`;
                 `rh_read_frame_f r`] RH_COLD_PRICE_READ_COST_LE) THEN
  MP_TAC(ISPECL [`kh:A ring`; `rh_triv_av (kh:A ring)`; `H:plane_price`;
                 `rh_view_read {j:num | j < 3} g V x (rh_read_frame_shares r)`;
                 `rh_view_copy E rh_axis (f:idx->idx)`]
    RH_PRICE_CENTER_SUP_LE) THEN
  MP_TAC(ISPECL [`kh:A ring`; `tr_tensor_flat_width`; `rh_triv_av (kh:A ring)`;
                 `H:plane_price`; `E:idx->bool`;
                 `rh_axis`; `f:idx->idx`; `rh_reflection_mirror_words M n`]
    RH_PRICE_CENTER_COPY_LE) THEN
  MP_TAC(ISPECL [`q:num`; `V:(real^2)view`; `J:idx->bool`; `a:idx->rh_low`;
                 `n:num`; `y:num->idx->int`; `{j:num | j < 3}`; `g:idx group`;
                 `x:idx->idx`; `rh_read_frame_shares r`; `rh_axis`;
                 `f:idx->idx`] RH_DIGIT_SUM_CARRY_FINAL_LE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
   (ISPECL [`integer_mod_ring q`; `rh_triv_av (integer_mod_ring q)`;
            `Jq:plane_price_int`] RH_PRICE_CENTER_MONO))) THEN
  ASM_SIMP_TAC[rh_gain; rh_read_frame_f; RH_COLD_PRICE_READ_COST_MASK;
               rh_price_mask_cost; RH_COLD_PRICE_BASELINE_EQ;
               RH_DIGIT_SUM_CARRY_WITH_FINAL_CARRIER;
               RH_DIGIT_SUM_CARRY_COLD_FLEX; RH_VIEW_REL_READ; RH_VIEW_REL_COPY;
               REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LT_NZ; RH_CHARGE_COMAP;
               TR_TENSOR_FLAT_CAP_WIDTH_PAIR; DIST_0; RH_NORM_AXIS;
               CONJUNCT1(CONJUNCT2(SPEC_ALL RH_REFLECTION_MIRROR_WORDS));
               CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS);
               GSYM REAL_OF_NUM_POW; LIB_RLOG_POS; REAL_POW_LT; LOG_POW] THEN
  ASM_SMT_TAC[rh_cold_price; RH_SHARES_FINITE]);;

let RH_DIGIT_SUM_CARRY_CODE = prove
 (`!K n (b:num->int).
      (!i. i < n ==> --(&K) <= b i /\ b i <= &K)
      ==> rh_resonance_lane_code n (\i. b i + &K) IN
          rh_reflection_mirror_words (2 * K + 1) n /\
          (!i. i < n
               ==> &(rh_reflection_mirror_word_of n
                       (rh_resonance_lane_code n (\i. b i + &K)) i) - &K =
                   b i)`,
  ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_IN; RH_DIGIT_SUM_CARRY_LANE_DIGIT]);;

let RH_DIGIT_SUM_CARRY_LOG_BOX = prove
 (`!h K. &0 <= h /\ &K <= exp h ==> log(&(2 * K + 1)) <= h + log(&3)`,
  ASM_SMT_TAC[REAL_EXP_0; LOG_MONO_LE_IMP; LOG_MUL; REAL_EXP_POS_LT; LOG_EXP]);;

let RH_DIGIT_SUM_CARRY_MARGIN = prove
 (`!q sa D R.
     rh_digit_prime q
     ==> rh_primes_scale_large q sa
           (\s. ?r. rh_read_frame r /\ rh_read_frame_good r /\
                    !K. &K <= exp (rh_digit_sum_slack (rh_primes_scale_m s) +
                                   (&2 + &2 * rh_digit_prime_cc q + log(&3) +
                                    log(&2)))
                        ==> R <= rh_digit_sum_quota q s D (rh_primes_scale_n s) -
                                 &(rh_primes_scale_n s) * log(&q) *
                                 rh_profile_mass (rh_read_frame_f r) -
                                 log(&(2 * K + 1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`R + &2 * rh_digit_sum_penalty q D + log(&q) +
     ((&2 + &2 * rh_digit_prime_cc q + log(&3) + log(&2)) + log(&3))`;
    `&1`; `rh_aperture_mass * log(&q) / &100`]
   RH_DIGIT_SUM_EVENTUALLY_EXTRA_DOMINATES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; RH_APERTURE_MASS_POS;
                 REAL_ARITH `&0 < &100`; RH_DIGIT_SUM_LOG_Q_POS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M0:num`) THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. M0 <= rh_primes_scale_m s` THEN
  REWRITE_TAC[RH_PRIMES_SCALE_TENDSTO_M] THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < rh_primes_scale_m s /\
                &0 < &(rh_primes_scale_n s)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_M_POS; RH_PRIMES_SCALE_M_LE_N];
    ALL_TAC] THEN
  MP_TAC(SPEC `inv(&(rh_primes_scale_n s))` RH_READ_FRAME_EXISTS_GOOD) THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(real^2->bool)#(num->real^2->bool)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:(real^2->bool)#(num->real^2->bool)` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `K:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rh_primes_scale_m s`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&(rh_primes_scale_n s) * log(&q) * rh_profile_mass (rh_read_frame_f r) <=
    &(rh_primes_scale_n s) * log(&q) * rh_aperture_mass + log(&q)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `&(rh_primes_scale_n s) * log(&q) *
      (rh_aperture_mass + inv(&(rh_primes_scale_n s)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; RH_DIGIT_SUM_LOG_Q_POS];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < &(rh_primes_scale_n s)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_digit_sum_quota; RH_DIGIT_SUM_CREDIT_END; RH_DIGIT_SUM_CARRY_LOG_BOX; LOG_POS;
    rh_digit_prime; RH_DIGIT_SUM_SLACK_NONNEG]);;

let RH_DIGIT_SUM_UNBOUNDED_GAIN_OF_FULL_PRECISION = prove
 (`!q sa (kh:A ring) H Jq D (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_primes_scale_params sa /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq /\
        rh_primes_scale_large q sa
          (\s. !r. rh_read_frame r /\ rh_read_frame_good r
                   ==> ?n. ~(n = 0) /\
                           rh_digit_sum_attainable q s kh H Jq D r n
                             (rh_primes_scale_n s) kty bty)
        ==> rh_unbounded_gain q sa kh H Jq kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_unbounded_gain] THEN
  MP_TAC(SPEC `max (rh_digit_prime_c q) (&D + &3)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `C0:num`) THEN
  EXISTS_TAC `C0 + 1` THEN X_GEN_TAC `R:real` THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_CARRY_MARGIN) THEN
  MP_TAC(SPECL [`q:num`; `&(C0 + 1)`]
    RH_DIGIT_SUM_EVENTUALLY_OUTPUT_WIDTH_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M1:num`) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o
    MATCH_MP RH_PRIMES_SCALE_LARGE_AND o CONJ th)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_PRIMES_SCALE_LARGE_AND o CONJ
    (SPECL [`q:num`; `sa:num#real`; `M1:num`] RH_PRIMES_SCALE_TENDSTO_M)) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] RH_PRIMES_SCALE_LARGE_MONO) THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `r:(real^2->bool)#(num->real^2->bool)`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "marg"))))
     (MP_TAC o SPEC `r:(real^2->bool)#(num->real^2->bool)`)))) THEN
  ASM_REWRITE_TAC[rh_digit_sum_attainable] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `V:(real^2)view` (X_CHOOSE_THEN `J:idx->bool`
     (X_CHOOSE_THEN `a:idx->rh_low` (X_CHOOSE_THEN `y:num->idx->int`
      (X_CHOOSE_THEN `w:num->idx->int` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_CARRY_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_digit_sum_progress];
    ALL_TAC] THEN
  X_CHOOSE_THEN `K:num` (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "Kle"))
   (SPEC `rh_digit_sum_slack (rh_primes_scale_m s) +
          (&2 + &2 * rh_digit_prime_cc q + log(&3) + log(&2))`
      RH_WIDTH_BOX_EQ_SEG) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:idx->num->int` (LABEL_TAC "carry")) THEN
  MP_TAC(SPECL [`q:num`; `rh_primes_scale_n s`; `n:num`; `w:num->idx->int`;
                `r:(real^2->bool)#(num->real^2->bool)`]
    RH_DIGIT_SUM_LANE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `rh_view_sup
      (rh_view_read {j:num | j < 3}
         (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n) V
         (rh_digit_sum_residue q (rh_primes_scale_n s) n w)
         (rh_read_frame_shares r))
      (rh_view_copy
         (rh_shares {j:num | j < 3}
            (rh_resonance_lane_group (q EXP rh_primes_scale_n s) n)
            (rh_view_carrier V)
            (rh_digit_sum_residue q (rh_primes_scale_n s) n w))
         rh_axis
         (\z. rh_resonance_lane_code n (\i. (c:idx->num->int) z i + &K)))` THEN
  EXISTS_TAC `J:idx->bool` THEN
  EXISTS_TAC `\i. rh_low_comap ((a:idx->rh_low) i) rh_shares_base` THEN
  EXISTS_TAC `n:num` THEN
  EXISTS_TAC `\i z. (y:num->idx->int) i (rh_shares_base z)` THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_CARRY_CLOSE_REL; RH_SHARES_FINITE;
               RH_SHARES_NONEMPTY] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN MATCH_MP_TAC RH_LOW_COMAP THEN
    EXISTS_TAC `rh_view_carrier (V:(real^2)view)` THEN
    ASM_SIMP_TAC[RH_SHARES_IN];
    MATCH_MP_TAC RH_DIGIT_SUM_CARRY_ADMISSIBLE THEN
    MAP_EVERY EXISTS_TAC [`sa:num#real`; `kh:A ring`; `H:plane_price`;
      `Jq:plane_price_int`; `D:num`; `c:idx->num->int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`K:num`; `n:num`; `(c:idx->num->int) z'`]
        RH_DIGIT_SUM_CARRY_CODE) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[];
        DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2)] THEN
      MP_TAC(ISPECL [`K:num`; `n:num`; `(c:idx->num->int) z`]
        RH_DIGIT_SUM_CARRY_CODE) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    TRANS_TAC REAL_LE_TRANS
     `rh_digit_sum_quota q s D (rh_primes_scale_n s) -
      &(rh_primes_scale_n s) * log(&q) * rh_profile_mass (rh_read_frame_f r) -
      log(&(2 * K + 1))` THEN
    CONJ_TAC THENL
     [USE_THEN "marg" MATCH_MP_TAC THEN USE_THEN "Kle" ACCEPT_TAC;
      ASM_SIMP_TAC[RH_DIGIT_SUM_CARRY_GAIN; ARITH_RULE `~(2 * K + 1 = 0)`;
        RH_DIGIT_SUM_CARRY_CODE]]]);;
