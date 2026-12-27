(* ========================================================================= *)
(* Localizing the first factors of a high seed. Each distinct shared first   *)
(* factor is re-split, separately in each lane, along a fan with one middle  *)
(* sector (the open clock sector of the factor); only the middle piece is    *)
(* kept: the product of a discarded piece with the anchor misses all         *)
(* endpoints by separation. With a polynomial fan parameter the error of     *)
(* all the re-splits is small and the widths stay polylog; the observable    *)
(* is pulled back unchanged, its saturation by RH_SATURATION_PULL.           *)
(*                                                                           *)
(*   RH_RESONANCE_CAN_RAW_SEED_TO_CAN_SEED   rh_resonance_can_raw_seed       *)
(*                                           implies rh_resonance_can_seed   *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_resonance_seed_defs.ml,                            *)
(* RH/rh_resonance_seed_saturation.ml, RH/rh_reflection_fan_splitting.ml,    *)
(* RH/rh_read_finite_read.ml).                                               *)
(* - The fan splitting theorem is not a hypothesis: the proof cites the      *)
(*   theorem RH_FAN_SPLITTING (RH/rh_reflection_fan_theorem.ml, which this   *)
(*   file also needs) at (:A) (:int) (its births must control the cold       *)
(*   price H over the model kh:A ring of Q and the cold price Jq). The       *)
(*   typing of q, H and Jq is explicit (rh_digit_prime q,                    *)
(*   rh_cold_price kh H, rh_cold_price (integer_mod_ring q) Jq). The         *)
(*   phantom types (:K) (:B) of the seeds are those of                       *)
(*   rh_resonance_can_raw_seed and rh_resonance_can_seed (the theorem holds  *)
(*   for all K and B).                                                       *)
(* - Lemmas: the fan of a clock sector (RH_RESONANCE_LOCALIZE_FAN,           *)
(*   _MEM_INSIDE_MID), the planar separation lemmas (_GAP, _SMALL,           *)
(*   _SEPARATE), _PASS_MUL_Y, _RAW_LE_SPLIT, _RESPLIT, _SETTINGS and         *)
(*   _EXISTS_SPLIT.                                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_seed_defs.ml";;
needs "RH/rh_reflection_fan_splitting.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_resonance_seed_basic.ml";;
needs "RH/rh_resonance_seed_endpoint_stable.ml";;
needs "RH/rh_resonance_seed_rigid_support.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_primes_digit_width.ml";;
needs "RH/rh_resonance_birth_can.ml";;
needs "RH/rh_resonance_seed_saturation.ml";;
needs "RH/rh_reflection_fan_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Apply an implication whose first hypothesis is one of the assumptions.    *)

let RH_RESONANCE_LOCALIZE_ASM_TAC th =
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th));;

let RH_RESONANCE_LOCALIZE_FAN = prove
 (`!sec:real#real.
        rh_clock_sector sec
        ==> rh_fan 1 (vector[&1; &0]) (vector[&0; &1])
              (\i. if i = 0 then FST sec else SND sec)`,
  ASM_SMT_TAC[rh_clock_sector; rh_fan; VECTOR_2; VEC_COMPONENT;
    VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT]);;

let RH_RESONANCE_LOCALIZE_MEM_INSIDE_MID = prove
 (`!(sec:real#real) (P:real^2).
        P IN rh_fan_inside 1 (vector[&1; &0]) (vector[&0; &1])
               (\i. if i = 0 then FST sec else SND sec) (rh_fan_bin_mid 0) <=>
        rh_clock_sector_interior sec P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_fan_inside; IN_ELIM_THM; rh_clock_sector_interior; DOT_2;
              VECTOR_2; ARITH_RULE `0 + 1 = 1`; ARITH_RULE `~(1 = 0)`] THEN
  ASM_SMT_TAC[REAL_LT_RDIV_EQ;
              REAL_LT_LDIV_EQ]);;

let RH_RESONANCE_LOCALIZE_GAP = prove
 (`!q M (Ix:real#real) Iy Iw a.
        rh_clock_triple q M Ix Iy Iw /\ &1 <= q /\ &1000 * q <= M /\
        FST Iw <= a /\ a <= SND Iw
        ==> &500 <= M pow 2 * (FST Iy - a)`,
  REWRITE_TAC[rh_clock_triple; rh_clock_sector; rh_clock_sector_m_bound] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < M` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `g = FST(Iy:real#real) - SND(Ix:real#real)` THEN
  TRANS_TAC REAL_LE_TRANS `M pow 2 * (inv M / (&2 * q))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `M pow 2 * (inv M / (&2 * q)) = M / (&2 * q)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < M` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_RDIV_EQ];
    MATCH_MP_TAC REAL_LE_LMUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; ASSUME `&0 < M`] THEN
    TRANS_TAC REAL_LE_TRANS `g / (&2 * q)` THEN
    ASM_SMT_TAC[real_div; REAL_LE_RMUL; REAL_LE_LDIV_EQ; REAL_LT_INV_EQ]]);;

let RH_RESONANCE_LOCALIZE_SMALL = prove
 (`!(Iy:real#real) M (A:real^2).
        rh_clock_sector Iy /\ rh_clock_sector_m_bound Iy M /\ &1000 <= M
        ==> M pow 2 * (FST Iy * A$1 - A$2) <= &2 * (M pow 10 * norm A)`,
  REWRITE_TAC[rh_clock_sector; rh_clock_sector_m_bound] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(FST(Iy:real#real)) <= M` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`A:real^2`; `1`] COMPONENT_LE_NORM) THEN
  MP_TAC(ISPECL [`A:real^2`; `2`] COMPONENT_LE_NORM) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FST(Iy:real#real) * (A:real^2)$1 - A$2 <= (M + &1) * norm A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `abs(x * y) <= M * n /\ abs z <= n ==> x * y - z <= (M + &1) * n`) THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_LE_MUL2; REAL_ABS_POS]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `M pow 2 * (M + &1) * norm(A:real^2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  SUBGOAL_THEN `&1 <= M` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `M pow 3 <= M pow 10 /\ M pow 2 <= M pow 10` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_SMT_TAC[]]);;

let RH_RESONANCE_LOCALIZE_SEPARATE = prove
 (`!q M (Ix:real#real) Iy Iw (A:real^2) B.
        rh_clock_triple q M Ix Iy Iw /\ &1 <= q /\ &1000 * q <= M /\
        M pow 10 * norm A <= &1 /\
        (~rh_clock_sector_interior Iy B ==> M pow 10 * norm B <= &1) /\
        &9 / &10 <= (A + B)$1
        ==> ~rh_clock_sector_interior Iw (A + B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_sector_interior] THEN STRIP_TAC THEN
  SUBGOAL_THEN `M pow 2 * (FST(Iy:real#real) * (A:real^2)$1 - A$2) <= &2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_LOCALIZE_SMALL; rh_clock_triple];
    ALL_TAC] THEN
  SUBGOAL_THEN `M pow 2 * (FST(Iy:real#real) * (B:real^2)$1 - B$2) <= &2`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `rh_clock_sector_interior Iy (B:real^2)` THENL
     [UNDISCH_TAC `rh_clock_sector_interior Iy (B:real^2)` THEN
      REWRITE_TAC[rh_clock_sector_interior] THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `&0` THEN
      CONV_TAC(RAND_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= m * --x ==> m * x <= &0`) THEN
      ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_LT_RDIV_EQ];
      ASM_SMT_TAC[RH_RESONANCE_LOCALIZE_SMALL; rh_clock_triple]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:real`; `M:real`; `Ix:real#real`; `Iy:real#real`; `Iw:real#real`;
                 `((A:real^2) + B)$2 / (A + B)$1`] RH_RESONANCE_LOCALIZE_GAP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&450 <= M pow 2 * (FST(Iy:real#real) * ((A:real^2) + B)$1 - (A + B)$2)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `M pow 2 * (FST(Iy:real#real) * ((A:real^2) + B)$1 - (A + B)$2) =
      (M pow 2 * (FST Iy - (A + B)$2 / (A + B)$1)) * (A + B)$1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < ((A:real^2) + B)$1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&500 * &9 / &10` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[VECTOR_ADD_COMPONENT] THEN ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_LOCALIZE_PASS_MUL_Y = prove
 (`!n S q m C Z (V:(real^2)view) out (kty:K->bool) (bty:B->bool) (x:idx->int) U
    (k:K ring) (A:B ring) alg spec red ph i j P.
        rh_resonance_seed_bank_valid_at n S q m C Z V out kty bty /\ &1 <= &q /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x /\
        (!p. rh_resonance_seed_bank_big_m S pow 10 * norm p <=
             rh_pl_fun (rh_cell_support U) p) /\
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        i IN rh_resonance_seed_bank_big_w S /\ j < n /\
        rh_clock_sector_endpoint (rh_resonance_seed_bank_iw S i) P
        ==> rh_spectral_algebra_pass spec m
              (rh_core_test_eval red ph
                 (\e. x e * rh_resonance_seed_bank_y S i j e)) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[rh_resonance_seed_bank] o
                                    GEN_REWRITE_RULE I [rh_resonance_seed_bank_valid_at]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_spectral_algebra_pass; RH_CORE_TEST_EVAL_HOM] THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:num`; `rh_core_test_eval (red:int->K) (ph:(idx->K)->B) x`;
    `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
       (rh_resonance_seed_bank_y S i j)`; `P:momentum`]) THEN
  ASM_SIMP_TAC[NOT_EXISTS_THM; RH_CORE_TEST_EVAL_HOM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `m:num`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                 `rh_view_carrier (V:(real^2)view)`; `red:int->K`; `ph:(idx->K)->B`;
                 `V:(real^2)view`; `U:real^2->bool`; `x:idx->int`; `a + 1`; `X:momentum`]
         RH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rh_clock_sector_endpoint (rh_resonance_seed_bank_iw S i)`;
                 `P:momentum`] RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ASM_SMT_TAC[RH_CLOCK_SECTOR_STABLE_ENDPOINT; RH_MOMENTUM_SUMS_TO_REALIZE;
    RH_CLOCK_SECTOR_ENDPOINT_OF; RH_RESONANCE_LOCALIZE_SEPARATE;
      RH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE]);;

let RH_RESONANCE_LOCALIZE_EVAL_ISUM = prove
 (`!(k:K ring) (A:B ring) alg Es red ph (Ts:I->bool) (f:I->idx->int).
        ring_homomorphism (k,A) alg /\ rh_core_test k A alg Es red ph /\ FINITE Ts
        ==> rh_core_test_eval red ph (\e. isum Ts (\b. f b e)) =
            ring_sum A Ts (\b. rh_core_test_eval red ph (f b))`,
  MATCH_ACCEPT_TAC RH_RESONANCE_EXTRACT_EVAL_ISUM);;

let RH_RESONANCE_LOCALIZE_RAW_LE_SPLIT = prove
 (`!m M. &1 <= M /\ 1 <= m
         ==> M pow 10 <= rh_resonance_seed_bank_split_z m M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_seed_bank_split_z] THEN
  TRANS_TAC REAL_LE_TRANS `M pow 60` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SMT_TAC[REAL_LE_RMUL]]);;

let RH_RESONANCE_LOCALIZE_LARGE = prove
 (`!n S q m C (V:(real^2)view) out (kty:K->bool) (bty:B->bool)
    (U:idx->rh_fan_bin->real^2->bool) a b (p:real^2).
     rh_resonance_seed_bank_raw n S q m C V out kty bty /\ 1 <= m /\ &1 <= &q /\
     a IN rh_resonance_seed_bank_big_x S /\ b IN rh_fan_bins 1 /\
     ~(b = rh_fan_bin_mid 0) /\ rh_cell (U a b) /\
     (!p. ~(p IN rh_fan_inside 1 (vector[&1; &0]) (vector[&0; &1])
                   (\l. if l = 0 then FST (rh_resonance_seed_bank_ix S a)
                        else SND (rh_resonance_seed_bank_ix S a)) b)
          ==> rh_resonance_seed_bank_split_z m (rh_resonance_seed_bank_big_m S) *
              norm p <= rh_pl_fun (rh_cell_support (U a b)) p)
     ==> rh_resonance_seed_bank_big_m S pow 10 * norm p <=
         rh_pl_fun (rh_cell_support
                      (rh_cell_sup (rh_resonance_seed_bank_ux S a) (U a b))) p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_seed_bank_raw; rh_resonance_seed_bank_valid_at;
              rh_resonance_seed_bank; rh_resonance_seed_bank_raw_z] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `rh_clock_sector_interior (rh_resonance_seed_bank_ix S a) p` THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_CELL_SUPPORT_MONO; RH_CELL_LE_SUP; rh_pl_le; RH_CELL_SUP]] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `rh_pl_fun (rh_cell_support ((U:idx->rh_fan_bin->real^2->bool) a b)) p` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_CELL_SUPPORT_MONO; RH_CELL_LE_SUP; rh_pl_le; RH_CELL_SUP]] THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_seed_bank_split_z m (rh_resonance_seed_bank_big_m S) *
    norm(p:real^2)` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; RH_RESONANCE_LOCALIZE_RAW_LE_SPLIT;
    RH_RESONANCE_LOCALIZE_MEM_INSIDE_MID; RH_FAN_UNIQUE; RH_FAN_BINS_MEMBER;
    RH_RESONANCE_LOCALIZE_FAN; RH_FAN_INSIDE_SUBSET_COVER]);;

let RH_RESONANCE_LOCALIZE_EVAL_CONGR = prove
 (`!(k:K ring) (A:B ring) alg Es red ph x y.
        rh_core_test k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> rh_core_test_eval red ph x = rh_core_test_eval red ph y`,
  MATCH_ACCEPT_TAC RH_RESONANCE_EXTRACT_EVAL_CONGR);;

let RH_RESONANCE_LOCALIZE_RESPLIT = prove
 (`!n S q m C (V:(real^2)view) out (kty:K->bool) (bty:B->bool)
    (U:idx->rh_fan_bin->real^2->bool) (z:idx->num->rh_fan_bin->idx->int).
     rh_resonance_seed_bank_raw n S q m C V out kty bty /\ &1 <= &q /\ 1 <= m /\
     (!a b. a IN rh_resonance_seed_bank_big_x S /\ b IN rh_fan_bins 1
            ==> rh_cell (U a b)) /\
     (!a b p. a IN rh_resonance_seed_bank_big_x S /\ b IN rh_fan_bins 1 /\
              ~(p IN rh_fan_inside 1 (vector[&1; &0]) (vector[&0; &1]) (\l. if l = 0 then FST (rh_resonance_seed_bank_ix S a) else SND (rh_resonance_seed_bank_ix S a)) b)
              ==> rh_resonance_seed_bank_split_z m (rh_resonance_seed_bank_big_m S) *
                  norm p <= rh_pl_fun (rh_cell_support (U a b)) p) /\
     (!a j e. a IN rh_resonance_seed_bank_big_x S /\ j < n /\ e IN rh_view_carrier V
              ==> isum (rh_fan_bins 1) (\b. z a j b e) = rh_resonance_seed_bank_x S a j e) /\
     (!a j b. a IN rh_resonance_seed_bank_big_x S /\ j < n /\ b IN rh_fan_bins 1
              ==> rh_view_holds_on (rh_view_center V)
                    (rh_cell_sup (rh_resonance_seed_bank_ux S a) (U a b)) (z a j b)) /\
     (!a j b e. a IN rh_resonance_seed_bank_big_x S /\ j < n /\ b IN rh_fan_bins 1 /\
                e IN rh_view_carrier V
                ==> rh_width_le (z a j b e) (log(&m) pow C))
     ==> ?S'. rh_resonance_seed_bank_valid n S' q m C V out kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_fan_bin_mid 0 IN rh_fan_bins 1` ASSUME_TAC THENL
   [REWRITE_TAC[RH_FAN_BINS_MEMBER] THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `rh_resonance_seed_bank_mk (rh_resonance_seed_bank_big_m S) (rh_resonance_seed_bank_big_x S)
      (rh_resonance_seed_bank_big_w S) (rh_resonance_seed_bank_key S)
      (rh_resonance_seed_bank_ix S) (rh_resonance_seed_bank_iy S) (rh_resonance_seed_bank_iw S)
      (\a. rh_cell_sup (rh_resonance_seed_bank_ux S a)
             ((U:idx->rh_fan_bin->real^2->bool) a (rh_fan_bin_mid 0)))
      (rh_resonance_seed_bank_uy S)
      (\a j e. (z:idx->num->rh_fan_bin->idx->int) a j (rh_fan_bin_mid 0) e)
      (rh_resonance_seed_bank_y S) (rh_resonance_seed_bank_w S) (rh_resonance_seed_bank_perm S)` THEN
  UNDISCH_TAC `rh_resonance_seed_bank_raw n S q m C (V:(real^2)view) out
                 (kty:K->bool) (bty:B->bool)` THEN
  REWRITE_TAC[rh_resonance_seed_bank_raw; rh_resonance_seed_bank_valid;
              rh_resonance_seed_bank_valid_at; rh_resonance_seed_bank;
              rh_resonance_seed_bank_raw_z; rh_resonance_seed_bank_big_m; rh_resonance_seed_bank_big_x; rh_resonance_seed_bank_big_w; rh_resonance_seed_bank_key; rh_resonance_seed_bank_ix; rh_resonance_seed_bank_iy; rh_resonance_seed_bank_iw; rh_resonance_seed_bank_ux; rh_resonance_seed_bank_uy; rh_resonance_seed_bank_x; rh_resonance_seed_bank_y; rh_resonance_seed_bank_w; rh_resonance_seed_bank_perm] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RH_CELL_SUP; ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_LOCALIZE_MEM_INSIDE_MID; RH_CELL_SUPPORT_MONO;
      RH_CELL_LE_SUP; rh_pl_le; RH_CELL_SUP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `rh_view_carrier (V:(real^2)view)`;
                 `red:int->K`; `ph:(idx->K)->B`] RH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `a = rh_resonance_seed_bank_key S i` THEN
  SUBGOAL_THEN `a IN rh_resonance_seed_bank_big_x S` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (\e. rh_resonance_seed_bank_w S i j e -
           (z:idx->num->rh_fan_bin->idx->int) a j (rh_fan_bin_mid 0) e *
           rh_resonance_seed_bank_y S i j e) =
    rh_core_test_eval red ph
      (\e. (rh_resonance_seed_bank_w S i j e -
            rh_resonance_seed_bank_x S a j e * rh_resonance_seed_bank_y S i j e) +
           isum (rh_fan_bins 1 DELETE rh_fan_bin_mid 0)
             (\b. z a j b e * rh_resonance_seed_bank_y S i j e))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_LOCALIZE_EVAL_CONGR; ISUM_RMUL; ISUM_DELETE; RH_FAN_BIN_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `rh_view_carrier (V:(real^2)view)`;
                 `red:int->K`; `ph:(idx->K)->B`] RH_CORE_TEST_EVAL_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  ASM_SIMP_TAC[RH_RESONANCE_LOCALIZE_EVAL_ISUM; FINITE_DELETE; RH_FAN_BIN_CARD] THEN
  RH_RESONANCE_LOCALIZE_ASM_TAC RH_SPECTRAL_ALGEBRA_PASS_ADD THEN
  ASM_SIMP_TAC[RING_SUM] THEN CONJ_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  RH_RESONANCE_LOCALIZE_ASM_TAC RH_SPECTRAL_ALGEBRA_PASS_SUM THEN
  ASM_REWRITE_TAC[FINITE_DELETE; RH_FAN_BIN_CARD] THEN
  X_GEN_TAC `b:rh_fan_bin` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_LOCALIZE_PASS_MUL_Y THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `q:num`; `C:num`;
    `rh_resonance_seed_bank_raw_z m (rh_resonance_seed_bank_big_m S)`;
    `V:(real^2)view`; `out:num->idx->int`; `kty:K->bool`; `bty:B->bool`;
    `rh_cell_sup (rh_resonance_seed_bank_ux S a)
       ((U:idx->rh_fan_bin->real^2->bool) a b)`; `k:K ring`; `A:B ring`;
    `alg:K->B`] THEN
  ASM_SIMP_TAC[RH_CELL_SUP; ETA_AX] THEN ASM_SMT_TAC[rh_resonance_seed_bank_valid_at;
    rh_resonance_seed_bank; rh_resonance_seed_bank_raw_z; RH_RESONANCE_LOCALIZE_LARGE;
    rh_resonance_seed_bank_raw]);;

let RH_RESONANCE_LOCALIZE_SETTINGS = prove
 (`!C threshold. ?N. !m. N <= m
     ==> 1 <= m /\ &1 <= log(&m) /\
         ?B. &1 <= B /\ threshold <= B /\
             (&m * &m pow C) pow 60 <= B /\
             log(&m) pow C <= B /\
             log(&m) pow C + &10000 * log(B) pow 2 <= log(&m) pow (C + 5) /\
             &m pow C * (&1 / B) <= &1 / &m pow 100`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `K0 = &10000 * (&160 + &60 * &C) pow 2` THEN
  MP_TAC(SPEC `max threshold (exp(max (&2) (&2 * K0)))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  EXISTS_TAC `N0 + 3` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&N0 <= &m /\ &3 <= &m` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m /\ &1 <= &m` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `max (&2) (&2 * K0) <= log(&m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ABBREV_TAC `L = log(&m)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `X = (&m * &m pow C) pow 60` THEN
  SUBGOAL_THEN `&1 <= &m pow C /\ &1 <= &m pow 100 /\ &m <= &m pow 100`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m pow C <= X /\ &1 <= X` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    SUBGOAL_THEN `&1 <= &m * &m pow C` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 * &1 <= x ==> &1 <= x`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]] THEN
    TRANS_TAC REAL_LE_TRANS `&m * &m pow C` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 * y <= x * y ==> y <= x * y`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `&m pow 100 * X` THEN
  SUBGOAL_THEN `X <= &m pow 100 * X /\ &m pow 100 <= &m pow 100 * X`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 * x <= m * x ==> x <= m * x`);
      MATCH_MP_TAC(REAL_ARITH `m * &1 <= m * x ==> m <= m * x`)] THEN
    ((MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC) ORELSE
     (MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC));
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `&m pow C` THEN ASM_SMT_TAC[REAL_POW_LE2;
      LOG_LT_X];
    SUBGOAL_THEN `log(&m pow 100 * X) = (&160 + &60 * &C) * L` SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_LT_MUL; LOG_MUL; LOG_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `&10000 * ((&160 + &60 * &C) * L) pow 2 = K0 * L pow 2`
    SUBST1_TAC THENL [EXPAND_TAC "K0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&2 <= L /\ &2 * K0 <= L` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&2 * L pow C <= L pow (C + 5)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_ADD] THEN
      MATCH_MP_TAC(REAL_ARITH `a * &2 <= a * b ==> &2 * a <= a * b`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&2 pow 5` THEN
      CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * K0 * L pow 2 <= L pow (C + 5)` ASSUME_TAC THENL
     [SUBGOAL_THEN `L pow (C + 5) = L pow 2 * L pow (C + 3)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `L <= L pow (C + 3)` ASSUME_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
        MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ARITH_TAC];
        ALL_TAC] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &m pow 100` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&m pow C * (&1 / (&m pow 100 * X)) =
                  (&m pow C / X) * (&1 / &m pow 100)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < &m pow 100` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_LDIV_EQ; REAL_LE_DIV]]);;

let RH_RESONANCE_LOCALIZE_EXISTS_SPLIT = prove
 (`!(S:(real^2)view) n q m C out bank (kty:K->bool) (bty:B->bool) Bq (aty:A->bool).
     rh_birth_state S /\
     rh_resonance_seed_bank_raw n bank q m C S out kty bty /\
     &1 <= &q /\ 1 <= m /\ &1 <= log(&m) /\
     rh_fan_splitting Bq aty (:int) /\ &1 <= Bq /\
     (&m * &m pow C) pow 60 <= Bq /\ log(&m) pow C <= Bq /\
     log(&m) pow C + &10000 * log(Bq) pow 2 <= log(&m) pow (C + 5)
     ==> ?Tv f. rh_birth_born S Tv f (&n * (&m pow C * (&1 / Bq))) aty (:int) /\
                ?b. rh_resonance_seed_bank_valid n b q m (C + 5) Tv
                      (\i e. out i (f e)) kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rh_resonance_seed_bank_valid_at;
                                              rh_resonance_seed_bank] o
                                              GEN_REWRITE_RULE I [rh_resonance_seed_bank_raw]) THEN
  SUBGOAL_THEN
   `?U:idx->rh_fan_bin->real^2->bool.
      !a. a IN rh_resonance_seed_bank_big_x bank
          ==> (!b. b IN rh_fan_bins 1 ==> rh_cell (U a b)) /\
              (!b P. b IN rh_fan_bins 1 /\
                     ~(P IN rh_fan_inside 1 (vector[&1; &0]:real^2) (vector[&0; &1]:real^2) (\l. if l = 0 then FST (rh_resonance_seed_bank_ix bank a) else SND (rh_resonance_seed_bank_ix bank a)) b)
                     ==> Bq * norm P <= rh_pl_fun (rh_cell_support (U a b)) P) /\
              (!(S':(real^2)view) (U':real^2->bool) (x:idx->int) (h:real).
                  rh_birth_state S' /\ rh_cell U' /\ &0 <= h /\ h <= Bq /\
                  (!e. e IN rh_view_carrier S' ==> rh_width_le (x e) h) /\
                  rh_view_holds_on (rh_view_center S') U' x
                  ==> rh_birth_can S' (&1 / Bq)
                        (\(Tv:(real^2)view) (g:idx->idx) (y:idx->rh_fan_bin->int).
                            (!e. e IN rh_view_carrier Tv
                                 ==> isum (rh_fan_bins 1) (y e) = x (g e)) /\
                            (!b. b IN rh_fan_bins 1
                                 ==> rh_view_holds_on (rh_view_center Tv)
                                       (rh_cell_sup U' (U a b)) (\e. y e b)) /\
                            (!e b. e IN rh_view_carrier Tv /\ b IN rh_fan_bins 1
                                   ==> rh_width_le (y e b)
                                         (h + &10000 * lib_rlog Bq pow 2)))
                        (aty:A->bool) (:int))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[rh_fan_splitting; RH_RESONANCE_LOCALIZE_FAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_birth_can (S:(real^2)view)
      (sum (rh_resonance_seed_bank_big_x bank CROSS {j:num | j < n}) (\i. &1 / Bq))
      (\Tv f (x:idx->idx#num->rh_fan_bin->int).
          !i. i IN rh_resonance_seed_bank_big_x bank CROSS {j:num | j < n}
              ==> (\(i:idx#num) (Tv:(real^2)view) (g:idx->idx) (y:idx->rh_fan_bin->int).
       (!e. e IN rh_view_carrier Tv
            ==> isum (rh_fan_bins 1) (y e) =
                rh_resonance_seed_bank_x bank (FST i) (SND i) (g e)) /\
       (!b. b IN rh_fan_bins 1
            ==> rh_view_holds_on (rh_view_center Tv)
                  (rh_cell_sup (rh_resonance_seed_bank_ux bank (FST i))
                     ((U:idx->rh_fan_bin->real^2->bool) (FST i) b))
                  (\e. y e b)) /\
       (!e b. e IN rh_view_carrier Tv /\ b IN rh_fan_bins 1
              ==> rh_width_le (y e b) (log(&m) pow C + &10000 * lib_rlog Bq pow 2))) i Tv f (\t. x t i))
      (aty:A->bool) (:int)`
  MP_TAC THENL
   [MATCH_MP_TAC RH_BIRTH_CAN_PI THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS;
                 IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:idx`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:idx` o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "rh_birth_can"))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`S:(real^2)view`; `rh_resonance_seed_bank_ux bank a`;
       `rh_resonance_seed_bank_x bank a j`; `log(&m) pow C`]) THEN
    ASM_SMT_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_birth_can] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:idx->idx#num->rh_fan_bin->int`)))) THEN
  MAP_EVERY EXISTS_TAC [`Tv:(real^2)view`; `f:idx->idx`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
  ASM_REWRITE_TAC[RH_BIRTH_HOM_ID; I_O_ID] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [RH_RESONANCE_LOCALIZE_ASM_TAC RH_BIRTH_BORN_MONO THEN
    ASM_SIMP_TAC[SUM_CONST; FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS;
                 CARD_NUMSEG_LT] THEN
    ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_OF_NUM_POW; REAL_LE_DIV];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_RESONANCE_LOCALIZE_RESPLIT THEN
  MAP_EVERY EXISTS_TAC
   [`rh_resonance_seed_bank_pull bank f`;
    `U:idx->rh_fan_bin->real^2->bool`;
    `\a j b e. (y:idx->idx#num->rh_fan_bin->int) e (a,j) b`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_seed_bank_raw] THEN
    MATCH_MP_TAC RH_RESONANCE_SEED_BANK_VALID_AT_MONO THEN
    EXISTS_TAC `C:num` THEN ASM_REWRITE_TAC[ARITH_RULE `C <= C + 5`] THEN
    SUBGOAL_THEN `rh_resonance_seed_bank_big_m (rh_resonance_seed_bank_pull bank f) =
                  rh_resonance_seed_bank_big_m bank` SUBST1_TAC THENL
     [REWRITE_TAC[rh_resonance_seed_bank_pull; rh_resonance_seed_bank_big_m];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_RESONANCE_SEED_BANK_VALID_AT_PULL THEN
    EXISTS_TAC `S:(real^2)view` THEN
    ASM_SMT_TAC[rh_birth_hom; rh_resonance_seed_bank_raw];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_resonance_seed_bank_pull; rh_resonance_seed_bank_big_m;
    rh_resonance_seed_bank_big_x; rh_resonance_seed_bank_ix; rh_resonance_seed_bank_ux;
    rh_resonance_seed_bank_x] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `y:idx->idx#num->rh_fan_bin->int`)) (concl th) &&
    is_forall (concl th))) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `Bq * norm(p:real^2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE; rh_resonance_seed_bank_split_z] THEN
      TRANS_TAC REAL_LE_TRANS `(&m * &m pow C) pow 60` THEN
      ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; REAL_LE_LMUL];
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[ETA_AX];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[RH_WIDTH_LE_MONO; LIB_RLOG_POS]]);;

let RH_RESONANCE_CAN_RAW_SEED_TO_CAN_SEED = prove
 (`!q sa (kh:A ring) (H:plane_price)
    (Jq:plane_price_int) (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring q) Jq /\
        rh_resonance_can_raw_seed q sa kh H Jq kty bty
        ==> rh_resonance_can_seed q sa kh H Jq kty bty`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_can_raw_seed; rh_resonance_can_seed;
              rh_resonance_can_seed_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C:num`)))) THEN
  MP_TAC(ISPECL [`(:A)`; `(:int)`] RH_FAN_SPLITTING) THEN
  DISCH_THEN(X_CHOOSE_TAC `C0:real`) THEN
  EXISTS_TAC `C + 5` THEN
  MP_TAC(SPECL [`C:num`; `C0:real`] RH_RESONANCE_LOCALIZE_SETTINGS) THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. (!j Fp. j IN rh_digit s /\ ~rh_digit_low s j /\
                          rh_aperture_profile (rh_profile_fun Fp)
                          ==> ?N:num. !n. N <= n
                                ==> ?(V:(real^2)view) (ob:num->idx->int).
                                      FINITE (rh_view_carrier V) /\
                                      ~(rh_view_carrier V = {}) /\
                                      rh_resonance_is_seed_at
                                        rh_resonance_seed_bank_raw_z q (kh:A ring)
                                        (H:plane_price)
                                        (Jq:plane_price_int) C s j Fp
                                        V n ob (kty:K->bool) (bty:B->bool)) /\
                  N0 <= rh_primes_scale_m s` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_PRIMES_SCALE_LARGE_AND; RH_PRIMES_SCALE_TENDSTO_M]; ALL_TAC] THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rh_primes_scale_m s` o check (fun th ->
    can (find_term ((=) `N0:num`)) (concl th) && is_forall (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `Bq:real` STRIP_ASSUME_TAC))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `Fp:rh_profile`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(real^2)view` (X_CHOOSE_THEN `ob:num->idx->int`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `rh_resonance_is_seed_at rh_resonance_seed_bank_raw_z q (kh:A ring) H Jq C
                 s j Fp (V:(real^2)view) n ob (kty:K->bool) (bty:B->bool)` THEN
  REWRITE_TAC[rh_resonance_is_seed_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `bank:rh_resonance_seed_bank`)))) THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `n:num`; `q:num`; `rh_primes_scale_m s`; `C:num`;
                 `ob:num->idx->int`; `bank:rh_resonance_seed_bank`;
                 `kty:K->bool`; `bty:B->bool`; `Bq:real`; `(:A)`]
         RH_RESONANCE_LOCALIZE_EXISTS_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_birth_state; rh_resonance_seed_bank_raw; rh_digit_prime; PRIME_GE_2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `bank2:rh_resonance_seed_bank`)))) THEN
  MAP_EVERY EXISTS_TAC [`Tv:(real^2)view`; `\i (e:idx). (ob:num->idx->int) i ((f:idx->idx) e)`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born]) THEN
  UNDISCH_TAC `rh_birth_state Tv` THEN REWRITE_TAC[rh_birth_state] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < rh_digit_big_r s j /\
                rh_digit_big_r s j <= &(rh_primes_scale_m s) pow 100 /\
                &1 <= log(rh_digit_big_r s j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_BIG_R_POS; RH_DIGIT_BIG_R_UPPER;
                  RH_DIGIT_ONE_LE_LOG_BIG_R];
    ALL_TAC] THEN
  ABBREV_TAC `R = rh_digit_big_r s j` THEN
  ABBREV_TAC `eps = &n * (&(rh_primes_scale_m s) pow C * (&1 / Bq))` THEN
  SUBGOAL_THEN `eps + &n * (&C / R) <= &n * (&(C + 5) / R)` ASSUME_TAC THENL
   [EXPAND_TAC "eps" THEN REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `&1 / R + &C / R` THEN
    ASM_SMT_TAC[REAL_LE_TRANS; real_div; REAL_MUL_LID; REAL_LE_INV2; REAL_LE_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`V:(real^2)view`; `Tv:(real^2)view`; `f:idx->idx`; `b:real`;
                   `eps:real`; `(:A)`; `(:int)`] RH_BIRTH_NOMINAL_INTERVAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[rh_birth_state]; REWRITE_TAC[rh_birth_increment]] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o SPECL [`kh:A ring`; `H:plane_price`])
      (MP_TAC o SPECL [`integer_mod_ring q`; `Jq:plane_price_int`])) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(INST_TYPE [`:A`,`:K`] RH_SATURATION_PULL) THEN
    MAP_EVERY EXISTS_TAC [`C:num`; `V:(real^2)view`; `eps:real`] THEN
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
    EXISTS_TAC `log R pow C` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[rh_birth_hom];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    EXISTS_TAC `bank2:rh_resonance_seed_bank` THEN
    ASM_SMT_TAC[rh_resonance_seed_bank_valid]]);;
