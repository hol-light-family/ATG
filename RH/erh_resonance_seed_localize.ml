(* ========================================================================= *)
(* Localizing the first factors of a high seed, for a general number field   *)
(* K. General version of RH/rh_resonance_seed_localize.ml. Each distinct     *)
(* shared first factor is re-split, separately in each lane, along a fan     *)
(* with one middle sector (the open clock sector of the factor); only the    *)
(* middle piece is kept: the product of a discarded piece with the anchor    *)
(* misses all endpoints by separation. With a polynomial fan parameter the   *)
(* error of all the re-splits is small and the widths stay polylog; the      *)
(* observable is pulled back unchanged, its saturation by                    *)
(* ERH_SATURATION_PULL.                                                      *)
(*                                                                           *)
(*   ERH_RESONANCE_CAN_RAW_SEED_TO_CAN_SEED   erh_resonance_can_raw_seed     *)
(*                                            implies erh_resonance_can_seed *)
(*                                                                           *)
(* Encoding (RH/erh_resonance_seed_defs.ml,                                  *)
(* RH/erh_resonance_seed_saturation.ml,                                      *)
(* RH/erh_reflection_fan_splitting.ml, RH/rh_read_finite_read.ml).           *)
(* - The number field is kh:A ring, the digit prime                          *)
(*   Q:(A)erh_digit_prime_data. The fan splitting theorem is not a           *)
(*   hypothesis: the proof cites the theorem ERH_FAN_SPLITTING               *)
(*   (RH/erh_reflection_fan_theorem.ml, which this file also needs) at       *)
(*   (:A) (:A) (:int): the number fields on the type A, and births that      *)
(*   control the cold price H over kh:A ring and the cold price Jq. The      *)
(*   typing of Q, H and Jq is explicit (erh_digit_prime kh Q,                *)
(*   rh_cold_price kh H,                                                     *)
(*   rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq). The         *)
(*   phantom types (:K) (:B) of the seeds are those of                       *)
(*   erh_resonance_can_raw_seed and erh_resonance_can_seed (the theorem      *)
(*   holds for all K and B).                                                 *)
(* - The fan of a clock sector (RH_RESONANCE_LOCALIZE_FAN,                   *)
(*   _MEM_INSIDE_MID), the planar separation lemma _SEPARATE, _RAW_LE_SPLIT  *)
(*   and _SETTINGS do not mention K: they are those of                       *)
(*   RH/rh_resonance_seed_localize.ml. Internal lemmas:                      *)
(*   ERH_RESONANCE_LOCALIZE_PASS_MUL_Y, _LARGE, _RESPLIT, _EXISTS_SPLIT,     *)
(*   with the core-test bookkeeping _EVAL_SUM, _EVAL_CONGR, which are the    *)
(*   lemmas ERH_RESONANCE_EXTRACT_EVAL_SUM, _EVAL_CONGR of                   *)
(*   RH/erh_comparison_core_test.ml (the lemmas                              *)
(*   ERH_RESONANCE_OK_... on O_K of RH/erh_resonance_construct_spec.ml       *)
(*   are used).                                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/erh_resonance_seed_defs.ml";;
needs "RH/erh_reflection_fan_splitting.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/erh_resonance_seed_basic.ml";;
needs "RH/rh_resonance_seed_endpoint_stable.ml";;
needs "RH/erh_resonance_seed_rigid_support.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/erh_primes_digit_width.ml";;
needs "RH/rh_resonance_birth_can.ml";;
needs "RH/erh_resonance_seed_saturation.ml";;
needs "RH/rh_resonance_seed_localize.ml";;
needs "RH/erh_resonance_construct_spec.ml";;
needs "RH/erh_reflection_fan_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_RESONANCE_LOCALIZE_PASS_MUL_Y = prove
 (`!(kh:A ring) n (S:(A)erh_resonance_seed_bank) q m C Z (V:(real^2)view) out
    (kty:K->bool) (bty:B->bool) (x:idx->A) U (k:K ring) (A:B ring) alg spec
    red ph i j P.
        number_field kh /\
        erh_resonance_seed_bank_valid_at kh n S q m C Z V out kty bty /\
        &1 <= &q /\
        (!e. e IN rh_view_carrier V
             ==> x e IN ring_carrier(ring_of_integers kh)) /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x /\
        (!p. erh_resonance_seed_bank_big_m S pow 10 * norm p <=
             rh_pl_fun (rh_cell_support U) p) /\
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        i IN erh_resonance_seed_bank_big_w S /\ j < n /\
        rh_clock_sector_endpoint (erh_resonance_seed_bank_iw S i) P
        ==> rh_spectral_algebra_pass spec m
              (erh_core_test_eval red ph
                 (\e. ring_mul kh (x e) (erh_resonance_seed_bank_y S i j e)))
              P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[erh_resonance_seed_bank] o
    GEN_REWRITE_RULE I [erh_resonance_seed_bank_valid_at]) THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_spectral_algebra_pass] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:num`; `erh_core_test_eval (red:A->K) (ph:(idx->K)->B) x`;
    `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
       (erh_resonance_seed_bank_y (S:(A)erh_resonance_seed_bank) i j)`;
    `P:momentum`]) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_clock_sector_endpoint
                    (erh_resonance_seed_bank_iw (S:(A)erh_resonance_seed_bank) i)`;
                 `P:momentum`] RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ASM_SMT_TAC[RH_CLOCK_SECTOR_STABLE_ENDPOINT; ERH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE;
    RH_MOMENTUM_SUMS_TO_REALIZE; RH_CLOCK_SECTOR_ENDPOINT_OF; RH_RESONANCE_LOCALIZE_SEPARATE;
      ERH_CORE_TEST_EVAL_HOM]);;

let ERH_RESONANCE_LOCALIZE_EVAL_SUM = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph (Ts:I->bool)
    (f:I->idx->A).
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph /\
        FINITE Ts /\
        (!b e. b IN Ts /\ e IN Es
               ==> f b e IN ring_carrier(ring_of_integers kh))
        ==> erh_core_test_eval red ph (\e. ring_sum kh Ts (\b. f b e)) =
            ring_sum A Ts (\b. erh_core_test_eval red ph (f b))`,
  MATCH_ACCEPT_TAC ERH_RESONANCE_EXTRACT_EVAL_SUM);;

let ERH_RESONANCE_LOCALIZE_EVAL_CONGR = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph x y.
        erh_core_test kh k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> erh_core_test_eval red ph x = erh_core_test_eval red ph y`,
  MATCH_ACCEPT_TAC ERH_RESONANCE_EXTRACT_EVAL_CONGR);;

let ERH_RESONANCE_LOCALIZE_LARGE = prove
 (`!(kh:A ring) n (S:(A)erh_resonance_seed_bank) q m C (V:(real^2)view) out
    (kty:K->bool) (bty:B->bool) (U:idx->rh_fan_bin->real^2->bool) a b
    (p:real^2).
     erh_resonance_seed_bank_raw kh n S q m C V out kty bty /\ 1 <= m /\
     &1 <= &q /\
     a IN erh_resonance_seed_bank_big_x S /\ b IN rh_fan_bins 1 /\
     ~(b = rh_fan_bin_mid 0) /\ rh_cell (U a b) /\
     (!p. ~(p IN rh_fan_inside 1 (vector[&1; &0]) (vector[&0; &1])
                   (\l. if l = 0 then FST (erh_resonance_seed_bank_ix S a)
                        else SND (erh_resonance_seed_bank_ix S a)) b)
          ==> rh_resonance_seed_bank_split_z m (erh_resonance_seed_bank_big_m S) *
              norm p <= rh_pl_fun (rh_cell_support (U a b)) p)
     ==> erh_resonance_seed_bank_big_m S pow 10 * norm p <=
         rh_pl_fun (rh_cell_support
                      (rh_cell_sup (erh_resonance_seed_bank_ux S a) (U a b))) p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[erh_resonance_seed_bank_raw; erh_resonance_seed_bank_valid_at;
              erh_resonance_seed_bank; rh_resonance_seed_bank_raw_z] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `rh_clock_sector_interior
      (erh_resonance_seed_bank_ix (S:(A)erh_resonance_seed_bank) a) p` THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_CELL_SUPPORT_MONO; RH_CELL_LE_SUP; rh_pl_le; RH_CELL_SUP]] THEN
  TRANS_TAC REAL_LE_TRANS `rh_pl_fun (rh_cell_support ((U:idx->rh_fan_bin->real^2->bool) a b)) p`
    THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_CELL_SUPPORT_MONO; RH_CELL_LE_SUP; rh_pl_le; RH_CELL_SUP]] THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_seed_bank_split_z m (erh_resonance_seed_bank_big_m
    (S:(A)erh_resonance_seed_bank)) * norm(p:real^2)` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; RH_RESONANCE_LOCALIZE_RAW_LE_SPLIT;
    RH_RESONANCE_LOCALIZE_MEM_INSIDE_MID; RH_FAN_UNIQUE; RH_FAN_BINS_MEMBER;
    RH_RESONANCE_LOCALIZE_FAN; RH_FAN_INSIDE_SUBSET_COVER]);;

let ERH_RESONANCE_LOCALIZE_RESPLIT = prove
 (`!(kh:A ring) n (S:(A)erh_resonance_seed_bank) q m C (V:(real^2)view) out
    (kty:K->bool) (bty:B->bool) (U:idx->rh_fan_bin->real^2->bool)
    (z:idx->num->rh_fan_bin->idx->A).
     number_field kh /\
     erh_resonance_seed_bank_raw kh n S q m C V out kty bty /\ &1 <= &q /\
     1 <= m /\
     (!a b. a IN erh_resonance_seed_bank_big_x S /\ b IN rh_fan_bins 1
            ==> rh_cell (U a b)) /\
     (!a b p. a IN erh_resonance_seed_bank_big_x S /\ b IN rh_fan_bins 1 /\
              ~(p IN rh_fan_inside 1 (vector[&1; &0]) (vector[&0; &1])
                  (\l. if l = 0 then FST (erh_resonance_seed_bank_ix S a)
                       else SND (erh_resonance_seed_bank_ix S a)) b)
              ==> rh_resonance_seed_bank_split_z m
                    (erh_resonance_seed_bank_big_m S) *
                  norm p <= rh_pl_fun (rh_cell_support (U a b)) p) /\
     (!a j e. a IN erh_resonance_seed_bank_big_x S /\ j < n /\
              e IN rh_view_carrier V
              ==> ring_sum kh (rh_fan_bins 1) (\b. z a j b e) =
                  erh_resonance_seed_bank_x S a j e) /\
     (!a j b. a IN erh_resonance_seed_bank_big_x S /\ j < n /\
              b IN rh_fan_bins 1
              ==> rh_view_holds_on (rh_view_center V)
                    (rh_cell_sup (erh_resonance_seed_bank_ux S a) (U a b))
                    (z a j b)) /\
     (!a j b e. a IN erh_resonance_seed_bank_big_x S /\ j < n /\
                b IN rh_fan_bins 1 /\ e IN rh_view_carrier V
                ==> erh_width_le (ring_of_integers kh) (z a j b e)
                      (log(&m) pow C))
     ==> ?S'. erh_resonance_seed_bank_valid kh n S' q m C V out kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_fan_bin_mid 0 IN rh_fan_bins 1` ASSUME_TAC THENL
   [REWRITE_TAC[RH_FAN_BINS_MEMBER] THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `erh_resonance_seed_bank_mk (erh_resonance_seed_bank_big_m S)
      (erh_resonance_seed_bank_big_x S)
      (erh_resonance_seed_bank_big_w S) (erh_resonance_seed_bank_key S)
      (erh_resonance_seed_bank_ix S) (erh_resonance_seed_bank_iy S)
      (erh_resonance_seed_bank_iw S)
      (\a. rh_cell_sup (erh_resonance_seed_bank_ux S a)
             ((U:idx->rh_fan_bin->real^2->bool) a (rh_fan_bin_mid 0)))
      (erh_resonance_seed_bank_uy S)
      (\a j e. (z:idx->num->rh_fan_bin->idx->A) a j (rh_fan_bin_mid 0) e)
      (erh_resonance_seed_bank_y S) (erh_resonance_seed_bank_w S)
      (erh_resonance_seed_bank_perm (S:(A)erh_resonance_seed_bank))` THEN
  UNDISCH_TAC `erh_resonance_seed_bank_raw (kh:A ring) n S q m C
                 (V:(real^2)view) out (kty:K->bool) (bty:B->bool)` THEN
  REWRITE_TAC[erh_resonance_seed_bank_raw; erh_resonance_seed_bank_valid;
              erh_resonance_seed_bank_valid_at; erh_resonance_seed_bank;
              rh_resonance_seed_bank_raw_z; erh_resonance_seed_bank_big_m;
              erh_resonance_seed_bank_big_x; erh_resonance_seed_bank_big_w;
              erh_resonance_seed_bank_key; erh_resonance_seed_bank_ix;
              erh_resonance_seed_bank_iy; erh_resonance_seed_bank_iw;
              erh_resonance_seed_bank_ux; erh_resonance_seed_bank_uy;
              erh_resonance_seed_bank_x; erh_resonance_seed_bank_y;
              erh_resonance_seed_bank_w; erh_resonance_seed_bank_perm] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RH_CELL_SUP; ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[erh_width_le];
    ASM_SMT_TAC[RH_RESONANCE_LOCALIZE_MEM_INSIDE_MID; RH_CELL_SUPPORT_MONO;
      RH_CELL_LE_SUP; rh_pl_le; RH_CELL_SUP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                 `rh_view_carrier (V:(real^2)view)`;
                 `red:A->K`; `ph:(idx->K)->B`] ERH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `a = erh_resonance_seed_bank_key (S:(A)erh_resonance_seed_bank) i`
  THEN
  SUBGOAL_THEN `a IN erh_resonance_seed_bank_big_x (S:(A)erh_resonance_seed_bank)`
  ASSUME_TAC THENL [EXPAND_TAC "a" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> erh_resonance_seed_bank_w (S:(A)erh_resonance_seed_bank) i j e IN
            ring_carrier(ring_of_integers (kh:A ring)) /\
            erh_resonance_seed_bank_y S i j e IN
            ring_carrier(ring_of_integers kh) /\
            erh_resonance_seed_bank_x S a j e IN
            ring_carrier(ring_of_integers kh) /\
            (!b. b IN rh_fan_bins 1
                 ==> (z:idx->num->rh_fan_bin->idx->A) a j b e IN
                     ring_carrier(ring_of_integers kh))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_width_le];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_sub kh (erh_resonance_seed_bank_w S i j e)
             (ring_mul kh ((z:idx->num->rh_fan_bin->idx->A) a j
                             (rh_fan_bin_mid 0) e)
                (erh_resonance_seed_bank_y S i j e))) =
    erh_core_test_eval red ph
      (\e. ring_add kh
             (ring_sub kh (erh_resonance_seed_bank_w S i j e)
                (ring_mul kh (erh_resonance_seed_bank_x S a j e)
                   (erh_resonance_seed_bank_y S i j e)))
             (ring_sum kh (rh_fan_bins 1 DELETE rh_fan_bin_mid 0)
                (\b. ring_mul kh (z a j b e)
                       (erh_resonance_seed_bank_y S i j e))))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ERH_RESONANCE_LOCALIZE_EVAL_CONGR)) THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:idx`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_RMUL; RING_SUM_DELETE; FINITE_DELETE; IN_DELETE;
      RH_FAN_BIN_CARD; ERH_RESONANCE_OK_CARRIER; RING_RULE
     `!r w x y z:A.
        w IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_add r (ring_sub r w (ring_mul r x y))
                       (ring_mul r (ring_sub r x z) y) =
            ring_sub r w (ring_mul r z y)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> ring_sub kh (erh_resonance_seed_bank_w
                           (S:(A)erh_resonance_seed_bank) i j e)
              (ring_mul kh (erh_resonance_seed_bank_x S a j e)
                 (erh_resonance_seed_bank_y S i j e)) IN
            ring_carrier(ring_of_integers (kh:A ring)) /\
            ring_sum kh (rh_fan_bins 1 DELETE rh_fan_bin_mid 0)
              (\b. ring_mul kh ((z:idx->num->rh_fan_bin->idx->A) a j b e)
                     (erh_resonance_seed_bank_y S i j e)) IN
            ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ERH_RESONANCE_OK_OPS; ERH_RESONANCE_OK_SUM; IN_DELETE];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[FINITE_DELETE; RH_FAN_BIN_CARD; IN_DELETE;
    ERH_RESONANCE_OK_OPS; MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`]
     ERH_RESONANCE_LOCALIZE_EVAL_SUM) th]) THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`; `alg:K->B`] THEN
  ASM_SIMP_TAC[RING_SUM] THEN CONJ_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SUM THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`; `alg:K->B`] THEN
  ASM_REWRITE_TAC[FINITE_DELETE; RH_FAN_BIN_CARD] THEN
  X_GEN_TAC `b:rh_fan_bin` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ERH_RESONANCE_OK_OPS];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_RESONANCE_LOCALIZE_PASS_MUL_Y THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `q:num`; `C:num`;
    `rh_resonance_seed_bank_raw_z m (erh_resonance_seed_bank_big_m
       (S:(A)erh_resonance_seed_bank))`;
    `V:(real^2)view`; `out:num->idx->A`; `kty:K->bool`; `bty:B->bool`;
    `rh_cell_sup (erh_resonance_seed_bank_ux (S:(A)erh_resonance_seed_bank) a)
       ((U:idx->rh_fan_bin->real^2->bool) a b)`; `k:K ring`; `A:B ring`;
    `alg:K->B`] THEN
  ASM_SIMP_TAC[RH_CELL_SUP; ETA_AX] THEN ASM_SMT_TAC[erh_resonance_seed_bank_valid_at;
    erh_resonance_seed_bank; rh_resonance_seed_bank_raw_z; ERH_RESONANCE_LOCALIZE_LARGE;
    erh_resonance_seed_bank_raw]);;

let ERH_RESONANCE_LOCALIZE_EXISTS_SPLIT = prove
 (`!(kh:A ring) (S:(real^2)view) n q m C (out:num->idx->A)
    (bank:(A)erh_resonance_seed_bank) (kty:K->bool) (bty:B->bool) Bq.
     number_field kh /\ rh_birth_state S /\
     erh_resonance_seed_bank_raw kh n bank q m C S out kty bty /\
     &1 <= &q /\ 1 <= m /\ &1 <= log(&m) /\
     erh_fan_splitting kh Bq (:A) (:int) /\ &1 <= Bq /\
     (&m * &m pow C) pow 60 <= Bq /\ log(&m) pow C <= Bq /\
     log(&m) pow C + &10000 * log(Bq) pow 2 <= log(&m) pow (C + 5)
     ==> ?Tv f. rh_birth_born S Tv f (&n * (&m pow C * (&1 / Bq))) (:A) (:int)
                /\
                ?b. erh_resonance_seed_bank_valid kh n b q m (C + 5) Tv
                      (\i e. out i (f e)) kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [erh_resonance_seed_bank_valid_at; erh_resonance_seed_bank] o
    GEN_REWRITE_RULE I [erh_resonance_seed_bank_raw]) THEN
  SUBGOAL_THEN
   `?U:idx->rh_fan_bin->real^2->bool.
      !a. a IN erh_resonance_seed_bank_big_x (bank:(A)erh_resonance_seed_bank)
          ==> (!b. b IN rh_fan_bins 1 ==> rh_cell (U a b)) /\
              (!b P. b IN rh_fan_bins 1 /\
                     ~(P IN rh_fan_inside 1 (vector[&1; &0]:real^2)
                          (vector[&0; &1]:real^2)
                          (\l. if l = 0
                               then FST (erh_resonance_seed_bank_ix bank a)
                               else SND (erh_resonance_seed_bank_ix bank a)) b)
                     ==> Bq * norm P <= rh_pl_fun (rh_cell_support (U a b)) P)
              /\
              (!(S':(real^2)view) (U':real^2->bool) (x:idx->A) (h:real).
                  rh_birth_state S' /\ rh_cell U' /\ &0 <= h /\ h <= Bq /\
                  (!e. e IN rh_view_carrier S'
                       ==> erh_width_le (ring_of_integers kh) (x e) h) /\
                  rh_view_holds_on (rh_view_center S') U' x
                  ==> rh_birth_can S' (&1 / Bq)
                        (\(Tv:(real^2)view) (g:idx->idx)
                          (y:idx->rh_fan_bin->A).
                            (!e. e IN rh_view_carrier Tv
                                 ==> ring_sum (ring_of_integers kh)
                                       (rh_fan_bins 1) (y e) = x (g e)) /\
                            (!b. b IN rh_fan_bins 1
                                 ==> rh_view_holds_on (rh_view_center Tv)
                                       (rh_cell_sup U' (U a b)) (\e. y e b)) /\
                            (!e b. e IN rh_view_carrier Tv /\ b IN rh_fan_bins 1
                                   ==> erh_width_le (ring_of_integers kh)
                                         (y e b)
                                         (h + &10000 * lib_rlog Bq pow 2)))
                        (:A) (:int))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[erh_fan_splitting; RH_RESONANCE_LOCALIZE_FAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_birth_can (S:(real^2)view)
      (sum (erh_resonance_seed_bank_big_x (bank:(A)erh_resonance_seed_bank)
              CROSS {j:num | j < n}) (\i. &1 / Bq))
      (\Tv f (x:idx->idx#num->rh_fan_bin->A).
          !i. i IN erh_resonance_seed_bank_big_x bank CROSS {j:num | j < n}
              ==> (\(i:idx#num) (Tv:(real^2)view) (g:idx->idx)
                    (y:idx->rh_fan_bin->A).
       (!e. e IN rh_view_carrier Tv
            ==> ring_sum (ring_of_integers kh) (rh_fan_bins 1) (y e) =
                erh_resonance_seed_bank_x bank (FST i) (SND i) (g e)) /\
       (!b. b IN rh_fan_bins 1
            ==> rh_view_holds_on (rh_view_center Tv)
                  (rh_cell_sup (erh_resonance_seed_bank_ux bank (FST i))
                     ((U:idx->rh_fan_bin->real^2->bool) (FST i) b))
                  (\e. y e b)) /\
       (!e b. e IN rh_view_carrier Tv /\ b IN rh_fan_bins 1
              ==> erh_width_le (ring_of_integers kh) (y e b)
                    (log(&m) pow C + &10000 * lib_rlog Bq pow 2)))
                 i Tv f (\t. x t i))
      (:A) (:int)`
  MP_TAC THENL
   [MATCH_MP_TAC RH_BIRTH_CAN_PI THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS;
                 IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:idx`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:idx` o check (fun th ->
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "rh_birth_can"))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`S:(real^2)view`; `erh_resonance_seed_bank_ux
                            (bank:(A)erh_resonance_seed_bank) a`;
       `erh_resonance_seed_bank_x (bank:(A)erh_resonance_seed_bank) a j`;
       `log(&m) pow C`]) THEN
    ASM_SMT_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_birth_can] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `y:idx->idx#num->rh_fan_bin->A`)))) THEN
  MAP_EVERY EXISTS_TAC [`Tv:(real^2)view`; `f:idx->idx`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
  ASM_REWRITE_TAC[RH_BIRTH_HOM_ID; I_O_ID] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BIRTH_BORN_MONO THEN
    EXISTS_TAC `sum (erh_resonance_seed_bank_big_x
                       (bank:(A)erh_resonance_seed_bank) CROSS {j:num | j < n})
                    (\i. &1 / Bq)` THEN
    ASM_SIMP_TAC[SUM_CONST; FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT] THEN
    ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_OF_NUM_POW; REAL_LE_DIV];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_RESONANCE_LOCALIZE_RESPLIT THEN
  MAP_EVERY EXISTS_TAC
   [`erh_resonance_seed_bank_pull (bank:(A)erh_resonance_seed_bank) f`;
    `U:idx->rh_fan_bin->real^2->bool`;
    `\a j b e. (y:idx->idx#num->rh_fan_bin->A) e (a,j) b`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[erh_resonance_seed_bank_raw] THEN
    MATCH_MP_TAC ERH_RESONANCE_SEED_BANK_VALID_AT_MONO THEN
    EXISTS_TAC `C:num` THEN ASM_REWRITE_TAC[ARITH_RULE `C <= C + 5`] THEN
    SUBGOAL_THEN
     `erh_resonance_seed_bank_big_m (erh_resonance_seed_bank_pull
        (bank:(A)erh_resonance_seed_bank) f) =
      erh_resonance_seed_bank_big_m bank` SUBST1_TAC THENL
     [REWRITE_TAC[erh_resonance_seed_bank_pull; erh_resonance_seed_bank_big_m];
      ALL_TAC] THEN
    MATCH_MP_TAC ERH_RESONANCE_SEED_BANK_VALID_AT_PULL THEN
    EXISTS_TAC `S:(real^2)view` THEN ASM_SMT_TAC[rh_birth_hom; erh_resonance_seed_bank_raw];
    ALL_TAC] THEN
  REWRITE_TAC[erh_resonance_seed_bank_pull; erh_resonance_seed_bank_big_m;
              erh_resonance_seed_bank_big_x; erh_resonance_seed_bank_ix;
              erh_resonance_seed_bank_ux; erh_resonance_seed_bank_x] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `y:idx->idx#num->rh_fan_bin->A`)) (concl th) &&
    is_forall (concl th))) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `Bq * norm(p:real^2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE; rh_resonance_seed_bank_split_z] THEN
      TRANS_TAC REAL_LE_TRANS `(&m * &m pow C) pow 60` THEN
      ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; REAL_LE_LMUL];
      ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) ERH_RESONANCE_OK_SUM_EQ o lhand o snd)
    THEN ANTS_TAC THENL
     [ASM_SMT_TAC[erh_width_le];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[ETA_AX];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[ERH_WIDTH_LE_MONO; LIB_RLOG_POS]]);;

let ERH_RESONANCE_CAN_RAW_SEED_TO_CAN_SEED = prove
 (`!(kh:A ring) Q sa (H:plane_price)
    (Jq:plane_price_int) (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        erh_resonance_can_raw_seed kh Q sa H Jq kty bty
        ==> erh_resonance_can_seed kh Q sa H Jq kty bty`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[erh_resonance_can_raw_seed; erh_resonance_can_seed;
              erh_resonance_can_seed_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C:num`)))) THEN
  SUBGOAL_THEN `number_field (kh:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC `kh:A ring`
    (ISPECL [`(:A)`; `(:A)`; `(:int)`] ERH_FAN_SPLITTING)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C0:real`) THEN
  EXISTS_TAC `C + 5` THEN
  MP_TAC(SPECL [`C:num`; `C0:real`] RH_RESONANCE_LOCALIZE_SETTINGS) THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. (!j Fp. j IN rh_digit s /\ ~rh_digit_low s j /\
                          rh_aperture_profile (rh_profile_fun Fp)
                          ==> ?N:num. !n. N <= n
                                ==> ?(V:(real^2)view) (ob:num->idx->A).
                                      FINITE (rh_view_carrier V) /\
                                      ~(rh_view_carrier V = {}) /\
                                      erh_resonance_is_seed_at (kh:A ring)
                                        rh_resonance_seed_bank_raw_z Q
                                        (H:plane_price)
                                        (Jq:plane_price_int)
                                        C s j Fp V n ob (kty:K->bool)
                                        (bty:B->bool)) /\
                  N0 <= rh_primes_scale_m s` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_PRIMES_SCALE_LARGE_AND; RH_PRIMES_SCALE_TENDSTO_M];
    ALL_TAC] THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN DISCH_TAC THEN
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
  DISCH_THEN(X_CHOOSE_THEN `V:(real^2)view` (X_CHOOSE_THEN `ob:num->idx->A`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `erh_resonance_is_seed_at (kh:A ring)
                 rh_resonance_seed_bank_raw_z Q H Jq C
                 s j Fp (V:(real^2)view) n ob (kty:K->bool) (bty:B->bool)` THEN
  REWRITE_TAC[erh_resonance_is_seed_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `bank:(A)erh_resonance_seed_bank`)))) THEN
  MP_TAC(ISPECL [`kh:A ring`; `V:(real^2)view`; `n:num`;
    `(erh_digit_prime_q (Q:(A)erh_digit_prime_data))`;
                 `rh_primes_scale_m s`; `C:num`;
                 `ob:num->idx->A`; `bank:(A)erh_resonance_seed_bank`;
                 `kty:K->bool`; `bty:B->bool`; `Bq:real`]
         ERH_RESONANCE_LOCALIZE_EXISTS_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_birth_state; erh_resonance_seed_bank_raw; ERH_DIGIT_PRIME_PRIME_Q; PRIME_GE_2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `bank2:(A)erh_resonance_seed_bank`)))) THEN
  MAP_EVERY EXISTS_TAC [`Tv:(real^2)view`;
                        `\i (e:idx). (ob:num->idx->A) i ((f:idx->idx) e)`] THEN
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
   [MP_TAC(ISPECL [`V:(real^2)view`; `Tv:(real^2)view`; `f:idx->idx`;
                   `b:real`; `eps:real`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[rh_birth_state]; REWRITE_TAC[rh_birth_increment]] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o SPECL [`kh:A ring`; `H:plane_price`])
      (MP_TAC o SPECL [`integer_mod_ring ((erh_digit_prime_q (Q:(A)erh_digit_prime_data)))`;
                       `Jq:plane_price_int`])) THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(INST_TYPE [`:A`,`:K`] ERH_SATURATION_PULL) THEN
    ASM_SMT_TAC[erh_width_le];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
    EXISTS_TAC `log R pow C` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[rh_birth_hom];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[] THEN ARITH_TAC];
    EXISTS_TAC `bank2:(A)erh_resonance_seed_bank` THEN
    ASM_SMT_TAC[erh_resonance_seed_bank_valid]]);;
