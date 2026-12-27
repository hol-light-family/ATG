(* ========================================================================= *)
(* Closing the ledger, for a general number field K. A ledger that reached   *)
(* full precision N is converted into an admissible configuration with       *)
(* large gain: share the accumulated signal on the read frame (with small    *)
(* mass outside the aperture), send the carry (an element of a width box of  *)
(* O_K) to the final site, and bound the gain below by the quota. General    *)
(* version of RH/rh_digit_sum_carry.ml.                                      *)
(*                                                                           *)
(*   ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_FULL_PRECISION                          *)
(*                      erh_unbounded_gain, if full precision is attainable  *)
(*                      at all large scales                                  *)
(*                                                                           *)
(* Encoding (RH/erh_digit_sum_invariant.ml, RH/erh_comparison_gain.ml):      *)
(* the finite read law is no hypothesis: the proofs cite its conjuncts       *)
(* RH_COLD_PRICE_READ_COST_MASK, RH_COLD_PRICE_BASELINE_EQ                   *)
(* (RH/rh_read_cost_bounds.ml) at the field types of both prices (:A for     *)
(* H, :int for Jq); the typing of the parameters is explicit                 *)
(* (erh_digit_prime kh Q, which includes number_field kh,                    *)
(* rh_primes_scale_params sa, the cold prices); a good read frame is r with  *)
(* rh_read_frame r /\ rh_read_frame_good r; n is nonzero by ~(n = 0); the    *)
(* full precision N is rh_primes_scale_n s. The carry alphabet is a width    *)
(* box erh_width_box kh h, whose log card is at most [K:Q] times the log     *)
(* width plus log 3 (RH/erh_primes_digit_box.ml). The lemmas                 *)
(* RH_DIGIT_SUM_CARRY_... of RH/rh_digit_sum_carry.ml that do not depend     *)
(* on K are used here. The carry is copied at the axis as the tuple          *)
(* \i. if i < n then c z i else ARB, with alphabet                           *)
(* erh_digit_sum_carry_tuples (the box to the power n).                      *)
(* Internal definitions: erh_digit_sum_carry_part, erh_digit_sum_carry_lift  *)
(* (the lift of part t of z, and the sum of the lifts of the three parts),   *)
(* erh_digit_sum_carry_tuples. Internal lemmas (carries, the closing view,   *)
(* the margin and gain estimates): ERH_DIGIT_SUM_CARRY_O_CLOSED, _RED_IN,    *)
(* _EXISTS (the carries), _WITH_FINAL_CARRIER, _FINAL_LE,                    *)
(* _ADMISSIBLE, _GAIN (the gain estimate), _TUPLES, _MARGIN (the margin      *)
(* estimate).                                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/erh_digit_sum_invariant.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_comparison_frame_existence.ml";;
needs "RH/rh_comparison_aperture_mass.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/erh_primes_digit_box.ml";;
needs "RH/erh_primes_digit_residue.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
needs "RH/rh_digit_sum_carry.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_DIGIT_SUM_CARRY_O_CLOSED = prove
 (`!(kh:A ring) x y.
        x IN ring_carrier(ring_of_integers kh) /\
        y IN ring_carrier(ring_of_integers kh)
        ==> ring_add kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_mul kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_sub kh x y IN ring_carrier(ring_of_integers kh) /\
            x IN ring_carrier kh`,
  ASM_SMT_TAC[RING_ADD; RING_MUL; RING_SUB; RING_OF_INTEGERS; RING_OF_INTEGERS_SUBSET]);;

let erh_digit_sum_carry_part = new_definition
 `erh_digit_sum_carry_part (Q:(A)erh_digit_prime_data) (N:num) (n:num)
                           (z:idx) (t:num) (i:num) =
    erh_digit_prime_rep Q N
      (&(rh_reflection_mirror_word_of n (rh_shares_part {j:num | j < 3} z t)
                                      i))`;;

let erh_digit_sum_carry_lift = new_definition
 `erh_digit_sum_carry_lift (kh:A ring) (Q:(A)erh_digit_prime_data) (N:num)
                           (n:num) (z:idx) (i:num) =
    ring_add kh (erh_digit_sum_carry_part Q N n z 0 i)
      (ring_add kh (erh_digit_sum_carry_part Q N n z 1 i)
                   (erh_digit_sum_carry_part Q N n z 2 i))`;;

let ERH_DIGIT_SUM_CARRY_RED_IN = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) N x.
        erh_digit_prime kh Q /\ x IN ring_carrier(ring_of_integers kh)
        ==> &0 <= erh_digit_prime_red Q N x /\
            erh_digit_prime_red Q N x < &(erh_digit_prime_q Q EXP N)`,
  MATCH_ACCEPT_TAC ERH_DIGIT_SUM_RED_IN);;

let ERH_DIGIT_SUM_CARRY_EXISTS = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa s n (V:(real^2)view)
    (w:num->idx->A).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        (!i e. i < n /\ e IN rh_view_carrier V
               ==> erh_width_le (ring_of_integers kh) (w i e)
                     (erh_digit_sum_acc_width kh Q s (rh_primes_scale_n s)))
        ==> ?c. !z i.
              z IN rh_shares {j:num | j < 3}
                     (rh_resonance_lane_group
                        (erh_digit_prime_q Q EXP rh_primes_scale_n s) n)
                     (rh_view_carrier V)
                     (erh_digit_sum_residue Q (rh_primes_scale_n s) n w) /\
              i < n
              ==> c z i IN erh_width_box kh
                    (rh_digit_sum_slack (rh_primes_scale_m s) +
                     (&2 + &2 * erh_digit_prime_cc Q + log(&3) + log(&2))) /\
                  w i (rh_shares_base z) =
                  ring_add kh
                    (erh_digit_sum_carry_lift kh Q (rh_primes_scale_n s) n z i)
                    (ring_mul kh (erh_digit_prime_beta Q (rh_primes_scale_n s))
                       (c z i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `N = rh_primes_scale_n s` THEN
  SUBGOAL_THEN `~(erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP N = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_Q_POS; EXP_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP N`; `n:num`]
    RH_RESONANCE_LANE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < 3}`;
                 `rh_resonance_lane_group
                    (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP N) n`;
                 `rh_view_carrier (V:(real^2)view)`;
                 `erh_digit_sum_residue (Q:(A)erh_digit_prime_data) N n w`;
                 `z:idx`] RH_SHARES_IN) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:num->idx->A) i (rh_shares_base z) IN
                ring_carrier(ring_of_integers kh)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_width_le];
    ALL_TAC] THEN
  ABBREV_TAC `p0 = rh_reflection_mirror_word_of n
                     (rh_shares_part {j:num | j < 3} z 0) i` THEN
  ABBREV_TAC `p1 = rh_reflection_mirror_word_of n
                     (rh_shares_part {j:num | j < 3} z 1) i` THEN
  ABBREV_TAC `p2 = rh_reflection_mirror_word_of n
                     (rh_shares_part {j:num | j < 3} z 2) i` THEN
  SUBGOAL_THEN
   `erh_digit_prime_red Q N ((w:num->idx->A) i (rh_shares_base z)) =
    &((p0 + p1 + p2) MOD (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP N))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_CARRY_GROUP_SUM3; RH_DIGIT_SUM_CARRY_LANE_SUM3; erh_digit_sum_residue;
     RH_DIGIT_SUM_CARRY_LANE_DIGIT; ERH_DIGIT_SUM_CARRY_RED_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `p0 < erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP N /\
                p1 < erh_digit_prime_q Q EXP N /\ p2 < erh_digit_prime_q Q EXP N`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_CARRY_DIGIT_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t < 3
        ==> erh_digit_sum_carry_part (Q:(A)erh_digit_prime_data) N n z t i IN
            ring_carrier(ring_of_integers kh) /\
            erh_digit_prime_red Q N (erh_digit_sum_carry_part Q N n z t i) =
            &(rh_reflection_mirror_word_of n
                (rh_shares_part {j:num | j < 3} z t) i) /\
            erh_width_le (ring_of_integers kh)
              (erh_digit_sum_carry_part Q N n z t i)
              (&N * erh_digit_prime_c kh Q + erh_digit_prime_cc Q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_CARRY_MOD_CARRIER; erh_digit_sum_carry_part; ERH_DIGIT_PRIME_REP_IN;
     ERH_DIGIT_PRIME_RED_REP; ERH_DIGIT_PRIME_WIDTH_REP];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `2`) THEN REWRITE_TAC[ARITH] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM CONJ_ASSOC]) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM CONJ_ASSOC]) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM CONJ_ASSOC]) THEN
  SUBGOAL_THEN `erh_digit_sum_carry_lift kh (Q:(A)erh_digit_prime_data) N n z i IN
                ring_carrier(ring_of_integers kh)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[erh_digit_sum_carry_lift; ERH_DIGIT_SUM_CARRY_O_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_digit_prime_red Q N
                  (erh_digit_sum_carry_lift kh (Q:(A)erh_digit_prime_data) N n z i) =
                &((p0 + p1 + p2) MOD (erh_digit_prime_q Q EXP N))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `N:num` o MATCH_MP ERH_DIGIT_PRIME_RED_HOM) THEN
    REWRITE_TAC[ring_homomorphism; RING_OF_INTEGERS] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[erh_digit_sum_carry_lift; ERH_DIGIT_SUM_CARRY_O_CLOSED; INTEGER_MOD_RING_CLAUSES;
      GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD; INT_REM_EQ] THEN
    MP_TAC(SPECL [`&p1 + &p2:int`;
                  `&(erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP N):int`]
      INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers kh)
      (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) N)
      (ring_sub kh ((w:num->idx->A) i (rh_shares_base z))
                   (erh_digit_sum_carry_lift kh Q N n z i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM ERH_DIGIT_PRIME_RED_EQ_ZERO; ERH_DIGIT_SUM_CARRY_O_CLOSED] THEN
    FIRST_ASSUM(MP_TAC o SPEC `N:num` o MATCH_MP ERH_DIGIT_PRIME_RED_HOM) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; INTEGER_MOD_RING_CLAUSES; INT_SUB_REFL; INT_REM_ZERO];
    ALL_TAC] THEN
  EXISTS_TAC `erh_digit_prime_div kh (Q:(A)erh_digit_prime_data) N
                (ring_sub kh ((w:num->idx->A) i (rh_shares_base z))
                   (erh_digit_sum_carry_lift kh Q N n z i))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[ERH_DIGIT_PRIME_MUL_DIV] THEN
    RING_TAC THEN
    ASM_MESON_TAC[ERH_DIGIT_SUM_CARRY_O_CLOSED]] THEN
  REWRITE_TAC[ERH_IN_WIDTH_BOX] THEN
  SUBGOAL_THEN
   `erh_width_le (ring_of_integers kh)
      (erh_digit_sum_carry_lift kh (Q:(A)erh_digit_prime_data) N n z i)
      (&N * erh_digit_prime_c kh Q + erh_digit_prime_cc Q + log(&3))`
  ASSUME_TAC THENL
   [REWRITE_TAC[erh_digit_sum_carry_lift] THEN
    MP_TAC(ISPECL [`ring_of_integers kh:A ring`] ERH_WIDTH_LE_ADD_OF_LE) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`&N * erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q`;
      `&N * erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q + log(&2)`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers kh:A ring`] ERH_WIDTH_LE_ADD_OF_LE) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`&N * erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q`;
        `&N * erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q`] THEN
      ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG; REAL_ARITH `&0 < &2`] THEN
      REAL_ARITH_TAC;
      ASM_SMT_TAC[REAL_EXP_ADD; EXP_LOG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers kh:A ring`;
                 `(w:num->idx->A) i (rh_shares_base z)`;
                 `erh_digit_sum_carry_lift kh (Q:(A)erh_digit_prime_data) N n z i`;
                 `erh_digit_sum_acc_width kh (Q:(A)erh_digit_prime_data) s N`;
                 `&N * erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q +
                  log(&3)`] ERH_WIDTH_LE_SUB) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ERH_DIGIT_PRIME_WIDTH_DIV o
    CONJ (ASSUME `erh_digit_prime kh (Q:(A)erh_digit_prime_data)`)) THEN
  ASM_SMT_TAC[ERH_WIDTH_LE_MONO; erh_digit_sum_acc_width; RH_DIGIT_SUM_CREDIT_END;
    RH_DIGIT_SUM_SLACK_NONNEG; RH_PRIMES_SCALE_M_POS; LOG_POS; erh_digit_prime]);;

let ERH_DIGIT_SUM_CARRY_WITH_FINAL_CARRIER = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low) n (y:num->idx->A).
        FINITE J
        ==> rh_view_carrier (erh_view_with_final Q V J lows n y) =
            rh_view_carrier V`,
  SIMP_TAC[erh_view_with_final; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
           ERH_VIEW_REL_WITH_LOWS; INTER_IDEMPOT]);;

let ERH_DIGIT_SUM_CARRY_FINAL_LE = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:idx->bool)
    (a:idx->(A)erh_low) n (y:num->idx->A)
    (Jr:B->bool) (g:idx group) (x:idx->idx) (s:B->real^2->bool) (u:real^2)
    (f:idx->C).
    FINITE J /\ FINITE Jr /\ (!i. i IN Jr ==> FINITE (s i))
    ==> rh_view_carrier
          (erh_view_with_final Q
             (rh_view_sup (rh_view_read Jr g V x s)
                (rh_view_copy (rh_shares Jr g (rh_view_carrier V) x) u f))
             J (\i. erh_low_comap (a i) rh_shares_base) n
             (\i z. y i (rh_shares_base z))) =
        rh_view_carrier
          (rh_view_read Jr g (erh_view_with_final Q V J a n y) x s) /\
        rh_view_le
          (rh_view_read Jr g (erh_view_with_final Q V J a n y) x s)
          (erh_view_with_final Q
             (rh_view_sup (rh_view_read Jr g V x s)
                (rh_view_copy (rh_shares Jr g (rh_view_carrier V) x) u f))
             J (\i. erh_low_comap (a i) rh_shares_base) n
             (\i z. y i (rh_shares_base z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ERH_DIGIT_SUM_CARRY_WITH_FINAL_CARRIER; RH_DIGIT_SUM_CARRY_CLOSE_REL;
    RH_VIEW_REL_READ; RH_VIEW_LE_DEF; erh_view_with_final; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
    ERH_VIEW_REL_WITH_LOWS; ERH_LOW_DEST_COMAP; ERH_LOW_RES_COMAP] THEN
  ASM_SMT_TAC[RH_SHARES_IN]);;

let ERH_DIGIT_SUM_CARRY_ADMISSIBLE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa s H Jq D r n (V:(real^2)view)
    (J:idx->bool) (a:idx->(A)erh_low) (y:num->idx->A) (w:num->idx->A)
    (c:idx->num->A) (f:idx->C) C (kty:K->bool) (bty:B->bool).
     erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
     rh_read_frame r /\ rh_read_frame_good r /\
     erh_digit_sum_progress kh Q s H Jq D r (rh_primes_scale_n s) V J a n y w
       kty bty /\
     (!z i. z IN rh_shares {j:num | j < 3}
                   (rh_resonance_lane_group
                      (erh_digit_prime_q Q EXP rh_primes_scale_n s) n)
                   (rh_view_carrier V)
                   (erh_digit_sum_residue Q (rh_primes_scale_n s) n w) /\
            i < n
            ==> c z i IN ring_carrier(ring_of_integers kh) /\
                w i (rh_shares_base z) =
                ring_add kh
                  (erh_digit_sum_carry_lift kh Q (rh_primes_scale_n s) n z i)
                  (ring_mul kh (erh_digit_prime_beta Q (rh_primes_scale_n s))
                     (c z i))) /\
     (!z z' i. z IN rh_shares {j:num | j < 3}
                      (rh_resonance_lane_group
                         (erh_digit_prime_q Q EXP rh_primes_scale_n s) n)
                      (rh_view_carrier V)
                      (erh_digit_sum_residue Q (rh_primes_scale_n s) n w) /\
               z' IN rh_shares {j:num | j < 3}
                      (rh_resonance_lane_group
                         (erh_digit_prime_q Q EXP rh_primes_scale_n s) n)
                      (rh_view_carrier V)
                      (erh_digit_sum_residue Q (rh_primes_scale_n s) n w) /\
               f z = f z' /\ i < n
               ==> c z i = c z' i) /\
     D + 3 <= C /\
     erh_digit_sum_output_width kh Q (rh_primes_scale_m s) <=
     &(rh_primes_scale_m s) * erh_digit_prime_c kh Q +
     &C * sqrt(log(&(rh_primes_scale_m s)))
     ==> erh_admissible kh Q s C
           (rh_view_sup
              (rh_view_read {j:num | j < 3}
                 (rh_resonance_lane_group
                    (erh_digit_prime_q Q EXP rh_primes_scale_n s) n) V
                 (erh_digit_sum_residue Q (rh_primes_scale_n s) n w)
                 (rh_read_frame_shares r))
              (rh_view_copy
                 (rh_shares {j:num | j < 3}
                    (rh_resonance_lane_group
                       (erh_digit_prime_q Q EXP rh_primes_scale_n s) n)
                    (rh_view_carrier V)
                    (erh_digit_sum_residue Q (rh_primes_scale_n s) n w))
                 rh_axis f))
           J (\i. erh_low_comap (a i) rh_shares_base) n
           (\i z. y i (rh_shares_base z)) kty bty`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec" o GSYM) o REWRITE_RULE
     [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM])
   STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_digit_sum_progress]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "plow") (CONJUNCTS_THEN2
    (LABEL_TAC "phas") (CONJUNCTS_THEN2 (LABEL_TAC "pout")
    (CONJUNCTS_THEN2 (LABEL_TAC "pwidth") (LABEL_TAC "ptag" o CONJUNCT1))))) THEN
  MP_TAC(ISPECL
   [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `rh_primes_scale_n s`; `n:num`;
    `w:num->idx->A`;
    `erh_digit_sum_acc_width (kh:A ring) Q s (rh_primes_scale_n s)`;
    `r:(real^2->bool)#(num->real^2->bool)`;
    `rh_view_carrier (V:(real^2)view)`] ERH_DIGIT_SUM_LANE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(end_itlist CONJ (map (ISPECL
   [`{j:num | j < 3}`;
    `rh_resonance_lane_group
       (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP rh_primes_scale_n s) n`;
    `V:(real^2)view`;
    `erh_digit_sum_residue (Q:(A)erh_digit_prime_data) (rh_primes_scale_n s) n w`;
    `rh_read_frame_shares r`; `rh_axis`; `f:idx->C`] o
    INST_TYPE [`:A`,`:C`; `:C`,`:A`])
   [RH_DIGIT_SUM_CARRY_CLOSE_REL; RH_DIGIT_SUM_CARRY_CLOSE_LE;
    RH_DIGIT_SUM_CARRY_CLOSE_HAS_BASE; RH_DIGIT_SUM_CARRY_CLOSE_HAS_PART])) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ABBREV_TAC
   `E = rh_shares {j:num | j < 3}
          (rh_resonance_lane_group
             (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP
              rh_primes_scale_n s) n)
          (rh_view_carrier (V:(real^2)view))
          (erh_digit_sum_residue Q (rh_primes_scale_n s) n w)` THEN
  SUBGOAL_THEN
   `(!z. z IN (E:idx->bool)
         ==> rh_shares_base z IN rh_view_carrier (V:(real^2)view)) /\
    (!z i. z IN E /\ i < n
           ==> (y:num->idx->A) i (rh_shares_base z) IN
               ring_carrier(ring_of_integers kh) /\
               (w:num->idx->A) i (rh_shares_base z) IN
               ring_carrier(ring_of_integers kh) /\
               (!t. t < 3
                    ==> erh_digit_sum_carry_part (Q:(A)erh_digit_prime_data)
                          (rh_primes_scale_n s) n z t i IN
                        ring_carrier(ring_of_integers kh)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    SIMP_TAC[RH_SHARES_IN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_RESONANCE_LANE_GROUP; erh_width_le; erh_digit_sum_carry_part;
      ERH_DIGIT_PRIME_REP_IN; RH_DIGIT_SUM_CARRY_MOD_CARRIER; INT_OF_NUM_LT;
      RH_DIGIT_SUM_CARRY_DIGIT_LT];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = rh_view_sup
          (rh_view_read {j:num | j < 3}
             (rh_resonance_lane_group
                (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP
                 rh_primes_scale_n s) n) V
             (erh_digit_sum_residue Q (rh_primes_scale_n s) n w)
             (rh_read_frame_shares r))
          (rh_view_copy E rh_axis (f:idx->C))` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "carW") (LABEL_TAC "relW"))
   (CONJUNCTS_THEN2 (LABEL_TAC "leW")
     (CONJUNCTS_THEN2 (LABEL_TAC "hasb") (LABEL_TAC "hasp")))) THEN
  ASM_REWRITE_TAC[erh_admissible] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "plow" (fun th -> USE_THEN "leW"
      (MP_TAC o MATCH_MP ERH_LOW_OK_PULL o CONJ th)) THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] ERH_LOW_OK_MONO) THEN
    MAP_EVERY (fun th -> MP_TAC(SPECL
      [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`; `sa:num#real`;
       `s:rh_scale`] th))
     [RH_DIGIT_SUM_SCALE_FACTS; RH_PRIMES_SCALE_N_LE; RH_PRIMES_SCALE_M_POS;
      RH_PRIMES_SCALE_B_POS] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `&(rh_primes_scale_n s) =
                    &(rh_primes_scale_m s) * &(rh_primes_scale_b s) pow 2`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `(m * b2) * m * b10 = (m pow 2) * (b2 * b10)`] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2; REAL_POW_ADD; REAL_POW_MONO];
      TRANS_TAC REAL_LE_TRANS
       `&(rh_primes_scale_m s) pow 3 * &(rh_primes_scale_m s) pow D` THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE; REAL_POW_ADD; REAL_POW_MONO]];
    ASM_SMT_TAC[ERH_WIDTH_LE_MONO];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [erh_tag_test]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [erh_tag_test_good]) THEN
  SUBGOAL_THEN
   `!u h. (!e. e IN (E:idx->bool)
               ==> h e IN ring_carrier(ring_of_integers (kh:A ring))) /\
          rh_view_has (rh_view_center (W:(real^2)view)) u h /\
          lib_ereal_lt (lib_ereal(&3 / &4)) (rh_momentum_coord P u)
          ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                (erh_core_test_eval (red:A->K) (ph:(idx->K)->B) h) P`
  (LABEL_TAC "avail") THENL
   [ASM_SMT_TAC[ERH_CORE_TEST_AVAILABLE_PASS; RH_VIEW_HAS_HOLDS];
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
    `red:A->K`; `rh_core_test_project (ph:(idx->K)->B) rh_shares_base`;
    `l:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_TAG_TEST_PROJECT];
      ASM_SIMP_TAC[ERH_TAG_TEST_GOOD_PROJECT]];
    DISCH_THEN(MP_TAC o SPECL [`j:num`; `x:real^2`]) THEN
    ASM_REWRITE_TAC[ERH_CORE_TEST_PROJECT_EVAL] THEN
    DISCH_THEN(LABEL_TAC "hdiff")] THEN
  SUBGOAL_THEN
   `!i. i < 3
        ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
              (erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
                 (\z. erh_digit_sum_carry_part (Q:(A)erh_digit_prime_data)
                        (rh_primes_scale_n s) n z i j))
              P`
  (LABEL_TAC "lpass") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REMOVE_THEN "sh" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:real^2` STRIP_ASSUME_TAC) THEN
    USE_THEN "avail" MATCH_MP_TAC THEN EXISTS_TAC `t:real^2` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[erh_digit_sum_carry_part] THEN
    REMOVE_THEN "hasp" (MP_TAC o SPECL [`i:num`; `t:real^2`;
      `\p. erh_digit_prime_rep (Q:(A)erh_digit_prime_data) (rh_primes_scale_n s)
             (&(rh_reflection_mirror_word_of n p j))`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_spectral_algebra_pass spec (rh_primes_scale_m s)
      (erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
         (\z. ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data)
                             (rh_primes_scale_n s))
                          ((c:idx->num->A) z j)))
      P`
  (LABEL_TAC "cpass") THENL
   [USE_THEN "avail" MATCH_MP_TAC THEN EXISTS_TAC `rh_axis` THEN
    ASM_SIMP_TAC[ERH_DIGIT_SUM_CARRY_O_CLOSED; ERH_DIGIT_PRIME_BETA_IN] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rh_view_has; RH_VIEW_REL_CENTER] THEN
      USE_THEN "relW" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RH_VIEW_REL_READ] THEN REPEAT STRIP_TAC THEN
      AP_TERM_TAC THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[RH_MOMENTUM_OF_COORD; rh_axis; DOT_2; VECTOR_2; LIB_EREAL_LT]];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_DIGIT_SUM_PASS_OF_SUB THEN
  MAP_EVERY EXISTS_TAC
   [`kh:A ring`; `k:K ring`; `rh_primes_scale_m s`; `A:B ring`; `alg:K->B`;
    `E:idx->bool`; `\z. (w:num->idx->A) j (rh_shares_base z)`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\z. (w:num->idx->A) j (rh_shares_base z)) =
    erh_core_test_eval red ph
      (\z. ring_add kh
             (erh_digit_sum_carry_lift kh (Q:(A)erh_digit_prime_data)
                (rh_primes_scale_n s) n z j)
             (ring_mul kh (erh_digit_prime_beta Q (rh_primes_scale_n s))
                ((c:idx->num->A) z j)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[erh_core_test_eval; ERH_CORE_TEST_PH_CONG];
    REWRITE_TAC[erh_digit_sum_carry_lift]] THEN
  REPEAT(MATCH_MP_TAC ERH_DIGIT_SUM_PASS_ADD THEN
         MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_primes_scale_m s`; `A:B ring`;
                               `alg:K->B`; `E:idx->bool`] THEN
         ASM_SIMP_TAC[ERH_DIGIT_SUM_CARRY_O_CLOSED; ERH_DIGIT_PRIME_BETA_IN;
                      ARITH]));;

let ERH_DIGIT_SUM_CARRY_GAIN = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa s H Jq D r n (V:(real^2)view)
    (J:idx->bool) (a:idx->(A)erh_low) (y:num->idx->A) (w:num->idx->A)
    (f:idx->C) (Fs:C->bool) M (kty:K->bool) (bty:B->bool).
     erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
     rh_cold_price kh H /\
     rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
     rh_read_frame r /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
     FINITE J /\ ~(n = 0) /\ ~(M = 0) /\
     erh_digit_sum_progress kh Q s H Jq D r (rh_primes_scale_n s) V J a n y w
       kty bty /\
     FINITE Fs /\ CARD Fs = M EXP n /\
     (!z. z IN rh_shares {j:num | j < 3}
                 (rh_resonance_lane_group
                    (erh_digit_prime_q Q EXP rh_primes_scale_n s) n)
                 (rh_view_carrier V)
                 (erh_digit_sum_residue Q (rh_primes_scale_n s) n w)
          ==> f z IN Fs)
     ==> rh_digit_sum_quota (erh_digit_prime_q Q) s D (rh_primes_scale_n s) -
         &(rh_primes_scale_n s) * log(&(erh_digit_prime_q Q)) *
         rh_profile_mass (rh_read_frame_f r) -
         log(&M) <=
         erh_gain kh H Q Jq
           (rh_view_sup
              (rh_view_read {j:num | j < 3}
                 (rh_resonance_lane_group
                    (erh_digit_prime_q Q EXP rh_primes_scale_n s) n) V
                 (erh_digit_sum_residue Q (rh_primes_scale_n s) n w)
                 (rh_read_frame_shares r))
              (rh_view_copy
                 (rh_shares {j:num | j < 3}
                    (rh_resonance_lane_group
                       (erh_digit_prime_q Q EXP rh_primes_scale_n s) n)
                    (rh_view_carrier V)
                    (erh_digit_sum_residue Q (rh_primes_scale_n s) n w))
                 rh_axis f))
           J (\i. erh_low_comap (a i) rh_shares_base) n
           (\i z. y i (rh_shares_base z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [erh_digit_sum_progress]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `rh_primes_scale_n s`; `n:num`;
    `w:num->idx->A`;
    `erh_digit_sum_acc_width (kh:A ring) Q s (rh_primes_scale_n s)`;
    `r:(real^2->bool)#(num->real^2->bool)`;
    `rh_view_carrier (V:(real^2)view)`] ERH_DIGIT_SUM_LANE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `g = rh_resonance_lane_group
    (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP rh_primes_scale_n s) n` THEN
  ABBREV_TAC `x = erh_digit_sum_residue (Q:(A)erh_digit_prime_data)
                    (rh_primes_scale_n s) n w` THEN
  ABBREV_TAC
   `E = rh_shares {j:num | j < 3} g (rh_view_carrier (V:(real^2)view)) x` THEN
  MP_TAC(ISPECL [`kh:A ring`; `H:plane_price`;
                 `g:idx group`; `V:(real^2)view`; `x:idx->idx`;
                 `rh_read_frame_f r`] RH_COLD_PRICE_READ_COST_LE) THEN
  MP_TAC(ISPECL [`kh:A ring`; `rh_triv_av (kh:A ring)`; `H:plane_price`;
                 `rh_view_read {j:num | j < 3} g V x (rh_read_frame_shares r)`;
                 `rh_view_copy E rh_axis (f:idx->C)`]
    RH_PRICE_CENTER_SUP_LE) THEN
  MP_TAC(ISPECL [`kh:A ring`; `tr_tensor_flat_width`; `rh_triv_av (kh:A ring)`;
                 `H:plane_price`; `E:idx->bool`;
                 `rh_axis`; `f:idx->C`; `Fs:C->bool`]
    RH_PRICE_CENTER_COPY_LE) THEN
  MP_TAC(ISPECL [`Q:(A)erh_digit_prime_data`; `V:(real^2)view`; `J:idx->bool`;
                 `a:idx->(A)erh_low`; `n:num`; `y:num->idx->A`;
                 `{j:num | j < 3}`; `g:idx group`; `x:idx->idx`;
                 `rh_read_frame_shares r`; `rh_axis`; `f:idx->C`]
    ERH_DIGIT_SUM_CARRY_FINAL_LE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
   (ISPECL [`integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`;
            `rh_triv_av (integer_mod_ring
               (erh_digit_prime_q (Q:(A)erh_digit_prime_data)))`;
            `Jq:plane_price_int`] RH_PRICE_CENTER_MONO))) THEN
  ASM_SIMP_TAC[erh_gain; rh_read_frame_f; RH_COLD_PRICE_READ_COST_MASK;
               rh_price_mask_cost; RH_COLD_PRICE_BASELINE_EQ;
               ERH_DIGIT_SUM_CARRY_WITH_FINAL_CARRIER;
               RH_DIGIT_SUM_CARRY_COLD_FLEX; RH_VIEW_REL_READ; RH_VIEW_REL_COPY;
               REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LT_NZ; ERH_CHARGE_COMAP;
               TR_TENSOR_FLAT_CAP_WIDTH_PAIR; DIST_0; RH_NORM_AXIS;
               GSYM REAL_OF_NUM_POW; LIB_RLOG_POS; REAL_POW_LT; LOG_POW] THEN
  ASM_SMT_TAC[rh_cold_price; RH_SHARES_FINITE]);;

let erh_digit_sum_carry_tuples = new_definition
 `erh_digit_sum_carry_tuples (S:A->bool) (n:num) =
    {t:num->A | (!i. i < n ==> t i IN S) /\ (!i. ~(i < n) ==> t i = ARB)}`;;

let ERH_DIGIT_SUM_CARRY_TUPLES = prove
 (`!(S:A->bool) n.
        FINITE S
        ==> FINITE (erh_digit_sum_carry_tuples S n) /\
            CARD (erh_digit_sum_carry_tuples S n) = CARD S EXP n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ARB:A`; `CARD(S:A->bool)`; `S:A->bool`; `n:num`;
                 `{i:num | i < n}`] HAS_SIZE_FUNSPACE) THEN
  ASM_SIMP_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE; IN_ELIM_THM; erh_digit_sum_carry_tuples]);;

let ERH_DIGIT_SUM_CARRY_MARGIN = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa D R.
     erh_digit_prime kh Q
     ==> rh_primes_scale_large (erh_digit_prime_q Q) sa
           (\s. ?r. rh_read_frame r /\ rh_read_frame_good r /\
                    R <= rh_digit_sum_quota (erh_digit_prime_q Q) s D
                           (rh_primes_scale_n s) -
                         &(rh_primes_scale_n s) * log(&(erh_digit_prime_q Q)) *
                         rh_profile_mass (rh_read_frame_f r) -
                         log(&(CARD(erh_width_box kh
                           (rh_digit_sum_slack (rh_primes_scale_m s) +
                            (&2 + &2 * erh_digit_prime_cc Q + log(&3) +
                             log(&2)))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_LOG_Q_POS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < erh_digit_prime_cc (Q:(A)erh_digit_prime_data)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_digit_prime]; ALL_TAC] THEN
  SUBGOAL_THEN `number_field (kh:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD]; ALL_TAC] THEN
  ABBREV_TAC `dg = &(extension_degree (subfield_generated (kh:A ring) {},kh) I)` THEN
  MP_TAC(SPECL
   [`R + &2 * rh_digit_sum_penalty (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) D +
     log(&(erh_digit_prime_q Q)) +
     dg * ((&2 + &2 * erh_digit_prime_cc Q + log(&3) + log(&2)) + log(&3))`;
    `dg:real`; `rh_aperture_mass * log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data))) / &100`]
   RH_DIGIT_SUM_EVENTUALLY_EXTRA_DOMINATES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; RH_APERTURE_MASS_POS;
                 REAL_ARITH `&0 < &100`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (LABEL_TAC "dom")) THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. M0 <= rh_primes_scale_m s` THEN
  REWRITE_TAC[RH_PRIMES_SCALE_TENDSTO_M] THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < rh_primes_scale_m s /\
                &0 < &(rh_primes_scale_n s)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_M_POS; RH_PRIMES_SCALE_M_LE_N];
    ALL_TAC] THEN
  MP_TAC(SPEC `inv(&(rh_primes_scale_n s))` RH_READ_FRAME_EXISTS_GOOD) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(real^2->bool)#(num->real^2->bool)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:(real^2->bool)#(num->real^2->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kh:A ring`;
                 `rh_digit_sum_slack (rh_primes_scale_m s) +
                  (&2 + &2 * erh_digit_prime_cc (Q:(A)erh_digit_prime_data) +
                   log(&3) + log(&2))`] ERH_LOG_CARD_WIDTH_BOX_LE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[LOG_POS; RH_DIGIT_SUM_SLACK_NONNEG];
    DISCH_TAC] THEN
  REMOVE_THEN "dom" (MP_TAC o SPEC `rh_primes_scale_m s`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&(rh_primes_scale_n s) * log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data))) *
    rh_profile_mass (rh_read_frame_f r) <=
    &(rh_primes_scale_n s) * log(&(erh_digit_prime_q Q)) * rh_aperture_mass +
    log(&(erh_digit_prime_q Q))`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `&(rh_primes_scale_n s) * log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data))) *
      (rh_aperture_mass + inv(&(rh_primes_scale_n s)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < &(rh_primes_scale_n s)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_digit_sum_quota; RH_DIGIT_SUM_CREDIT_END]);;

let ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_FULL_PRECISION = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa H Jq D
    (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ rh_primes_scale_params sa /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        rh_primes_scale_large (erh_digit_prime_q Q) sa
          (\s. !r. rh_read_frame r /\ rh_read_frame_good r
                   ==> ?n. ~(n = 0) /\
                           erh_digit_sum_attainable kh Q s H Jq D r n
                             (rh_primes_scale_n s) kty bty)
        ==> erh_unbounded_gain kh Q sa H Jq kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[erh_unbounded_gain] THEN
  MP_TAC(SPEC `max (erh_digit_prime_c (kh:A ring) Q) (&D + &3)`
    REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `C0:num`) THEN
  EXISTS_TAC `C0 + 1` THEN X_GEN_TAC `R:real` THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_CARRY_MARGIN) THEN
  MP_TAC(SPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `&(C0 + 1)`]
    ERH_DIGIT_SUM_EVENTUALLY_OUTPUT_WIDTH_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M1:num`) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o
    MATCH_MP RH_PRIMES_SCALE_LARGE_AND o CONJ th)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_PRIMES_SCALE_LARGE_AND o CONJ
    (SPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`; `sa:num#real`;
            `M1:num`] RH_PRIMES_SCALE_TENDSTO_M)) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] RH_PRIMES_SCALE_LARGE_MONO) THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `r:(real^2->bool)#(num->real^2->bool)`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "marg"))))
     (MP_TAC o SPEC `r:(real^2->bool)#(num->real^2->bool)`)))) THEN
  ASM_REWRITE_TAC[erh_digit_sum_attainable] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `V:(real^2)view` (X_CHOOSE_THEN `J:idx->bool`
     (X_CHOOSE_THEN `a:idx->(A)erh_low` (X_CHOOSE_THEN `y:num->idx->A`
      (X_CHOOSE_THEN `w:num->idx->A` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_SUM_CARRY_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[erh_digit_sum_progress];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:idx->num->A` (LABEL_TAC "carry")) THEN
  SUBGOAL_THEN
   `FINITE (erh_width_box (kh:A ring)
              (rh_digit_sum_slack (rh_primes_scale_m s) +
               (&2 + &2 * erh_digit_prime_cc (Q:(A)erh_digit_prime_data) +
                log(&3) + log(&2)))) /\
    ~(CARD (erh_width_box kh
              (rh_digit_sum_slack (rh_primes_scale_m s) +
               (&2 + &2 * erh_digit_prime_cc Q + log(&3) + log(&2)))) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_WIDTH_BOX_FINITE; CARD_EQ_0; ERH_WIDTH_BOX_NONEMPTY;
      ERH_DIGIT_PRIME_NUMBER_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o el 3 o CONJUNCTS o
    GEN_REWRITE_RULE I [erh_digit_sum_progress]) THEN
  MP_TAC(ISPECL
   [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `rh_primes_scale_n s`; `n:num`;
    `w:num->idx->A`;
    `erh_digit_sum_acc_width (kh:A ring) Q s (rh_primes_scale_n s)`;
    `r:(real^2->bool)#(num->real^2->bool)`;
    `rh_view_carrier (V:(real^2)view)`] ERH_DIGIT_SUM_LANE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `rh_view_sup
      (rh_view_read {j:num | j < 3}
         (rh_resonance_lane_group
            (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP
             rh_primes_scale_n s) n) V
         (erh_digit_sum_residue Q (rh_primes_scale_n s) n w)
         (rh_read_frame_shares r))
      (rh_view_copy
         (rh_shares {j:num | j < 3}
            (rh_resonance_lane_group
               (erh_digit_prime_q Q EXP rh_primes_scale_n s) n)
            (rh_view_carrier V)
            (erh_digit_sum_residue Q (rh_primes_scale_n s) n w))
         rh_axis
         (\z i. if i < n then (c:idx->num->A) z i else (ARB:A)))` THEN
  EXISTS_TAC `J:idx->bool` THEN
  EXISTS_TAC `\i. erh_low_comap ((a:idx->(A)erh_low) i) rh_shares_base` THEN
  EXISTS_TAC `n:num` THEN
  EXISTS_TAC `\i z. (y:num->idx->A) i (rh_shares_base z)` THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_CARRY_CLOSE_REL; RH_SHARES_FINITE;
               RH_SHARES_NONEMPTY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_LOW_COMAP; RH_SHARES_IN];
    MATCH_MP_TAC ERH_DIGIT_SUM_CARRY_ADMISSIBLE THEN
    ASM_SMT_TAC[ERH_IN_WIDTH_BOX; erh_width_le];
    TRANS_TAC REAL_LE_TRANS
     `rh_digit_sum_quota (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) s D
        (rh_primes_scale_n s) -
      &(rh_primes_scale_n s) * log(&(erh_digit_prime_q Q)) *
      rh_profile_mass (rh_read_frame_f r) -
      log(&(CARD(erh_width_box (kh:A ring)
        (rh_digit_sum_slack (rh_primes_scale_m s) +
         (&2 + &2 * erh_digit_prime_cc Q + log(&3) + log(&2))))))` THEN
    CONJ_TAC THENL
     [USE_THEN "marg" ACCEPT_TAC;
      MATCH_MP_TAC ERH_DIGIT_SUM_CARRY_GAIN THEN
      MAP_EVERY EXISTS_TAC [`sa:num#real`;
        `erh_digit_sum_carry_tuples
           (erh_width_box (kh:A ring)
              (rh_digit_sum_slack (rh_primes_scale_m s) +
               (&2 + &2 * erh_digit_prime_cc (Q:(A)erh_digit_prime_data) +
                log(&3) + log(&2)))) n`;
        `kty:K->bool`; `bty:B->bool`] THEN
      ASM_SIMP_TAC[ERH_DIGIT_SUM_CARRY_TUPLES; erh_digit_sum_carry_tuples; IN_ELIM_THM]]]);;
