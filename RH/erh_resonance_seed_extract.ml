(* ========================================================================= *)
(* The packet structure of a high seed, extracted from the last fork         *)
(* (Geometry of the last multiplication, ERH paper), for a general number    *)
(* field K. General version of RH/rh_resonance_seed_extract.ml. The first    *)
(* factors (keys: a branch and a regular bin) and the output packets (a      *)
(* branch and a retained triple) of the final fork over O_K x O_K, with      *)
(* their clock sectors and wall bounds, form a raw seed bank for the leading *)
(* output.                                                                   *)
(*                                                                           *)
(*   rh_resonance_extract_keys p        the keys                             *)
(*   rh_resonance_extract_triples p     the retained triples                 *)
(*   RH_RESONANCE_EXTRACT_CARD_LE       the bounds of their numbers          *)
(*     (these three do not mention K: they are those of                      *)
(*     RH/rh_resonance_seed_extract.ml)                                      *)
(*   ERH_RESONANCE_FORK_FINAL_SEED      the raw seed bank of the final fork  *)
(*                                                                           *)
(* Encoding (RH/erh_resonance_seed_bank.ml,                                  *)
(* RH/erh_resonance_construct_spec.ml; the circuits of                       *)
(* RH/rh_resonance_circuit.ml at the ring                                    *)
(* prod_ring (ring_of_integers kh) (ring_of_integers kh), that is            *)
(* O_K x O_K).                                                               *)
(* - The numerical clock geometry and the keys and triples of the last fork  *)
(*   do not mention K: they are those of RH/rh_resonance_seed_extract.ml     *)
(*   (rh_resonance_params_bin, rh_resonance_params_bin_reg,                  *)
(*   rh_resonance_params_bin_retain, the keys, the triples and               *)
(*   RH_RESONANCE_EXTRACT_CARD_LE as described there).                       *)
(* - ERH_RESONANCE_FORK_FINAL_SEED: the number field is kh:A ring with the   *)
(*   hypothesis number_field kh; the typing of p and of the setup is         *)
(*   explicit; that a branch of the fork g is narrow with the bound h is     *)
(*   erh_resonance_branch_narrow (ring_of_integers kh) p n                   *)
(*   (rh_view_carrier V) (FST g) h; the logarithm of m is log(&m) as in the  *)
(*   seed bank; the raw seed bank is                                         *)
(*   erh_resonance_seed_bank_raw kh n S q m C V out (:K) (:B), with the      *)
(*   phantom types of the agreement and localization conditions of the seed  *)
(*   bank (the theorem holds for all K and B); the leading output is         *)
(*   rh_resonance_lead of rh_resonance_fork_raw.                             *)
(* - The packet lemmas and their ring bookkeeping are internal:              *)
(*   ERH_RESONANCE_EXTRACT_PASS, _LOCALIZE, _AGREE, _INVERSE_LANE, _EQ,      *)
(*   _SUM_BOOL, _OF_PACKETS, _BRANCH_OUT_OK, _FLIP_OUT, _TYPED_KH,           *)
(*   _TYPED_FST, _OK_NEG (the laws ERH_RESONANCE_EXTRACT_EVAL_ZERO,          *)
(*   _EVAL_SUM, _EVAL_CONGR of the evaluation of a core test stand in        *)
(*   RH/erh_comparison_core_test.ml; ERH_RESONANCE_EXTRACT_OUT_EQ, the       *)
(*   output as a sum over the retained triples in any ring, stands in        *)
(*   RH/rh_resonance_seed_extract.ml);                                       *)
(*   the lemmas that do not mention K (RH_RESONANCE_EXTRACT_OVERLAP and the  *)
(*   codes of keys and triples, _CODE_EXISTS) are those of                   *)
(*   RH/rh_resonance_seed_extract.ml.                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_resonance_seed_bank.ml";;
needs "RH/erh_resonance_construct_spec.ml";;
needs "RH/rh_resonance_seed_endpoint_stable.ml";;
needs "RH/erh_resonance_seed_rigid_support.ml";;
needs "RH/rh_resonance_geometry_wall.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_resonance_circuit_map.ml";;
needs "RH/erh_primes_digit_width.ml";;
needs "RH/rh_resonance_seed_extract.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_RESONANCE_EXTRACT_PASS = prove
 (`!(kh:A ring) q p (V:(real^2)view) walls (k:K ring) m (A:B ring) alg spec
    red ph (z:idx->A) i P.
        number_field kh /\
        rh_resonance_params q p /\ rh_resonance_walls p walls /\
        i IN rh_resonance_params_bin p /\
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        (!e. e IN rh_view_carrier V
             ==> z e IN ring_carrier(ring_of_integers kh)) /\
        rh_view_holds_on (rh_view_center V) (walls i) z /\
        rh_momentum_clock_horiz P /\
        eventually (\r. ~(r IN rh_resonance_params_bin_sector p i))
                   (rh_momentum_rigid P)
        ==> rh_spectral_algebra_pass spec m (erh_core_test_eval red ph z) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_spectral_algebra_pass] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `m:num`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`;
                 `rh_view_carrier (V:(real^2)view)`; `red:A->K`;
                 `ph:(idx->K)->B`; `V:(real^2)view`;
                 `(walls:rh_fan_bin->real^2->bool) i`; `z:idx->A`;
                 `m:num`; `P:momentum`]
         ERH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rh_momentum_rigid P`;
                 `\r:real^2. rh_pl_fun (rh_cell_support
                   ((walls:rh_fan_bin->real^2->bool) i)) r <= &3 / &4 /\
                   rh_momentum_clock_horiz (rh_momentum_of r) /\
                   ~(r IN rh_resonance_params_bin_sector p i)`]
         EVENTUALLY_HAPPENS) THEN
  ASM_SIMP_TAC[EVENTUALLY_AND; RH_MOMENTUM_RIGID_NE_BOT; ETA_AX; RH_MOMENTUM_CLOCK_HORIZ_OF;
    RH_MOMENTUM_STABLE_EVENTUALLY; RH_MOMENTUM_STABLE_CLOCK_HORIZ] THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_WALL_SECTOR; RH_RESONANCE_EXTRACT_SMALL;
    rh_resonance_walls]);;

let ERH_RESONANCE_EXTRACT_LOCALIZE = prove
 (`!(kh:A ring) q p (V:(real^2)view) walls (k:K ring) m (A:B ring) alg spec
    red ph (z:idx->A) i P.
        number_field kh /\
        rh_resonance_params q p /\ rh_resonance_walls p walls /\
        i IN rh_resonance_params_bin p /\ rh_resonance_params_bin_reg i /\
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        (!e. e IN rh_view_carrier V
             ==> z e IN ring_carrier(ring_of_integers kh)) /\
        rh_view_holds_on (rh_view_center V) (walls i) z /\
        rh_momentum_clock_horiz P /\
        ~rh_clock_sector_endpoint (rh_resonance_params_bin_lo p i,
                                   rh_resonance_params_bin_hi p i) P
        ==> rh_spectral_algebra_pass spec m (erh_core_test_eval red ph z) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ERH_RESONANCE_EXTRACT_PASS THEN
  MAP_EVERY EXISTS_TAC [`kh:A ring`; `q:num`; `p:num#real`; `V:(real^2)view`;
                        `walls:rh_fan_bin->real^2->bool`; `k:K ring`;
                        `A:B ring`; `alg:K->B`; `i:rh_fan_bin`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rh_momentum_clock_horiz`; `P:momentum`]
         RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ASM_REWRITE_TAC[RH_MOMENTUM_STABLE_CLOCK_HORIZ] THEN
  MP_TAC(ISPECL [`\P:momentum. ~rh_clock_sector_endpoint
                    (rh_resonance_params_bin_lo p i,
                     rh_resonance_params_bin_hi p i) P`;
                 `P:momentum`] RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ASM_SIMP_TAC[RH_MOMENTUM_STABLE_NOT; RH_CLOCK_SECTOR_STABLE_ENDPOINT; ETA_AX; IMP_IMP;
    GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; RH_MOMENTUM_CLOCK_HORIZ_OF; RH_CLOCK_SECTOR_ENDPOINT_OF;
    RH_RESONANCE_EXTRACT_REG_CLOCK]);;

let ERH_RESONANCE_EXTRACT_AGREE = prove
 (`!(kh:A ring) q p (V:(real^2)view) n walls (k:K ring) m (A:B ring) alg spec
    red ph (z:rh_fan_bin->num->idx->A) x y i j P.
        number_field kh /\
        rh_resonance_params q p /\ rh_resonance_walls p walls /\
        i IN rh_resonance_params_bin p /\ rh_resonance_params_bin_reg i /\
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        (!l a e. l IN rh_resonance_params_bin p /\ a < n /\
                 e IN rh_view_carrier V
                 ==> z l a e IN ring_carrier(ring_of_integers kh)) /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier(ring_of_integers kh) /\
                   y a e IN ring_carrier(ring_of_integers kh)) /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> ring_sum kh (rh_resonance_params_bin p) (\l. z l a e) =
                   ring_mul kh (x a e) (y a e)) /\
        (!l. l IN rh_resonance_params_bin p
             ==> rh_resonance_held V (walls l) n (z l)) /\
        j < n /\
        rh_clock_sector_endpoint (rh_resonance_params_bin_lo p i,
                                  rh_resonance_params_bin_hi p i) P
        ==> rh_spectral_algebra_pass spec m
              (erh_core_test_eval red ph
                 (\e. ring_sub kh (z i j e) (ring_mul kh (x j e) (y j e)))) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_resonance_params_bin p)` ASSUME_TAC THENL
   [REWRITE_TAC[RH_RESONANCE_PARAMS_CARD_BIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> ring_sum kh (rh_resonance_params_bin p DELETE i)
              (\l. (z:rh_fan_bin->num->idx->A) l j e) IN
            ring_carrier(ring_of_integers (kh:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_RESONANCE_OK_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_sub kh ((z:rh_fan_bin->num->idx->A) i j e)
             (ring_mul kh ((x:num->idx->A) j e) ((y:num->idx->A) j e))) =
    erh_core_test_eval red ph
      (\e. ring_mul kh (ring_neg kh (ring_1 kh))
             (ring_sum kh (rh_resonance_params_bin p DELETE i)
                (\l. z l j e)))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ERH_RESONANCE_EXTRACT_EVAL_CONGR)) THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUM_DELETE; ERH_RESONANCE_OK_CARRIER; RING_RULE
     `!r z x y:A.
        z IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r z (ring_mul r x y) =
            ring_mul r (ring_neg r (ring_1 r))
                       (ring_sub r (ring_mul r x y) z)`];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[ERH_RESONANCE_OK_OPS; ERH_RESONANCE_OK_0;
    MATCH_MP (REWRITE_RULE[IMP_CONJ] ERH_CORE_TEST_EVAL_SMUL) th]) THEN
  MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                 `rh_view_carrier (V:(real^2)view)`; `red:A->K`;
                 `ph:(idx->K)->B`] ERH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SMUL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`] THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP ERH_CORE_TEST_RED o
      CONJUNCT1 o GEN_REWRITE_RULE I [erh_core_test]) THEN
    SIMP_TAC[ERH_RESONANCE_OK_OPS; ERH_RESONANCE_OK_0];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; MATCH_MP
   (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`]
     ERH_RESONANCE_EXTRACT_EVAL_SUM) th]) THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SUM THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`; `alg:K->B`] THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
  X_GEN_TAC `l:rh_fan_bin` THEN STRIP_TAC THEN
  MATCH_MP_TAC ERH_RESONANCE_EXTRACT_PASS THEN
  MAP_EVERY EXISTS_TAC [`kh:A ring`; `q:num`; `p:num#real`; `V:(real^2)view`;
                        `walls:rh_fan_bin->real^2->bool`; `k:K ring`;
                        `A:B ring`; `alg:K->B`; `l:rh_fan_bin`] THEN
  ASM_SIMP_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_resonance_held];
    ASM_SMT_TAC[rh_clock_sector_endpoint];
    ASM_SMT_TAC[RH_MOMENTUM_STABLE_EVENTUALLY; RH_CLOCK_SECTOR_STABLE_ENDPOINT; EVENTUALLY_MONO;
      RH_CLOCK_SECTOR_ENDPOINT_OF; RH_RESONANCE_EXTRACT_REG_CLOCK;
      RH_RESONANCE_PARAMS_BIN_EQ_OF_SECTOR]]);;

let ERH_RESONANCE_EXTRACT_INVERSE_LANE = prove
 (`!(pm:num->num) n j. pm permutes {j | j < n} /\ j < n ==> inverse pm j < n`,
  ASM_SMT_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE]);;

let ERH_RESONANCE_EXTRACT_EQ = prove
 (`!(r:A ring) (p:num#real) n (V:(real^2)view)
    (WC:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin->idx)
    (WD:idx->bool#rh_fan_bin#rh_fan_bin#rh_fan_bin)
    (G:bool->(A)rh_resonance_branch) (pm:bool->idx->num->num)
    (out:num->idx->A).
     (!t. t IN (:bool) CROSS rh_resonance_extract_triples p ==> WD (WC t) = t)
     /\
     (!b e. e IN rh_view_carrier V ==> pm b e permutes {j | j < n}) /\
     (!b x y w a e. x IN rh_resonance_params_bin p /\
                    y IN rh_resonance_params_bin p /\
                    w IN rh_resonance_params_bin p /\ a < n /\
                    e IN rh_view_carrier V
                    ==> rh_resonance_branch_w (G b) x y w a e IN
                        ring_carrier r) /\
     (!j e. j < n /\ e IN rh_view_carrier V
            ==> out j e =
                ring_sum r (:bool) (\b. rh_resonance_scramble (pm b)
                   (rh_resonance_branch_out r p (G b)
                      (rh_resonance_params_k p)) j e))
     ==> !j e. j < n /\ e IN rh_view_carrier V
            ==> out j e =
                ring_sum r (IMAGE WC ((:bool) CROSS rh_resonance_extract_triples p))
                  (\i. rh_resonance_scramble (pm (FST (WD i)))
                         (rh_resonance_branch_w (G (FST (WD i)))
                            (FST (SND (WD i))) (FST (SND (SND (WD i))))
                            (SND (SND (SND (WD i))))) j e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUM_IMAGE (rand w))) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `!b t. t IN rh_resonance_extract_triples p
          ==> rh_resonance_scramble (pm b)
                (rh_resonance_branch_w ((G:bool->(A)rh_resonance_branch) b)
                   (FST t) (FST (SND t)) (SND (SND t))) j (e:idx) IN
              ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; RH_RESONANCE_EXTRACT_MEM_TRIPLES; rh_resonance_scramble;
      ERH_RESONANCE_EXTRACT_INVERSE_LANE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r ((:bool) CROSS rh_resonance_extract_triples p)
      (\t. rh_resonance_scramble (pm (FST t))
             (rh_resonance_branch_w ((G:bool->(A)rh_resonance_branch) (FST t))
                (FST (SND t)) (FST (SND (SND t))) (SND (SND (SND t)))) j
             (e:idx))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (:bool) (\b. ring_sum r (rh_resonance_extract_triples p)
       (\t. rh_resonance_scramble (pm b)
              (rh_resonance_branch_w ((G:bool->(A)rh_resonance_branch) b)
                 (FST t) (FST (SND t)) (SND (SND t))) j (e:idx)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:bool` THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[rh_resonance_scramble; rh_resonance_branch_out] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ERH_RESONANCE_EXTRACT_OUT_EQ o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ERH_RESONANCE_EXTRACT_INVERSE_LANE];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SUM_PRODUCT; FINITE_BOOL; RH_RESONANCE_EXTRACT_FINITE; GSYM CROSS] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]);;

let ERH_RESONANCE_EXTRACT_SUM_BOOL = prove
 (`!(r:A ring) (f:bool->A).
        f T IN ring_carrier r /\ f F IN ring_carrier r
        ==> ring_sum r (:bool) f = ring_add r (f T) (f F)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(:bool) = T INSERT {F}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_SING; IN_SING; RING_SUM_SING]);;

let ERH_RESONANCE_EXTRACT_OF_PACKETS = prove
 (`!(kh:A ring) q (p:num#real) (V:(real^2)view) n m C
    (walls:rh_fan_bin->real^2->bool) (G:bool->(A)rh_resonance_branch)
    (pm:bool->idx->num->num) (out:num->idx->A) (kty:K->bool) (bty:B->bool).
        number_field kh /\
        rh_resonance_params q p /\ rh_resonance_params_k p = q /\
        rh_resonance_params_b p pow 2000 <= &m pow C /\
        rh_resonance_walls p walls /\
        (!b i. i IN rh_resonance_params_bin p
               ==> rh_resonance_held V (walls i) n
                     (rh_resonance_branch_x (G b) i)) /\
        (!b i. i IN rh_resonance_params_bin p
               ==> rh_resonance_held V (walls i) n
                     (rh_resonance_branch_y (G b) i)) /\
        (!b i i' i''. i IN rh_resonance_params_bin p /\
                      i' IN rh_resonance_params_bin p /\
                      i'' IN rh_resonance_params_bin p
               ==> rh_resonance_held V (walls i'') n
                     (rh_resonance_branch_w (G b) i i' i'')) /\
        (!b. rh_view_holds_on (rh_view_center V) (rh_resonance_params_s p)
                              (pm b)) /\
        (!b e. e IN rh_view_carrier V ==> pm b e permutes {j | j < n}) /\
        (!b i i' i'' a e. i IN rh_resonance_params_bin p /\
                          i' IN rh_resonance_params_bin p /\
                          i'' IN rh_resonance_params_bin p /\ a < n /\
                          e IN rh_view_carrier V
               ==> rh_resonance_branch_w (G b) i i' i'' a e IN
                   ring_carrier(ring_of_integers kh)) /\
        (!b i i' a e. i IN rh_resonance_params_bin p /\
                      i' IN rh_resonance_params_bin p /\ a < n /\
                      e IN rh_view_carrier V
               ==> ring_sum kh (rh_resonance_params_bin p)
                     (\i''. rh_resonance_branch_w (G b) i i' i'' a e) =
                   ring_mul kh (rh_resonance_branch_x (G b) i a e)
                     (rh_resonance_branch_y (G b) i' a e)) /\
        (!b i j e. i IN rh_resonance_params_bin p /\ j < n /\
                   e IN rh_view_carrier V
               ==> erh_width_le (ring_of_integers kh)
                     (rh_resonance_branch_x (G b) i j e) (log(&m) pow C)) /\
        (!b i j e. i IN rh_resonance_params_bin p /\ j < n /\
                   e IN rh_view_carrier V
               ==> erh_width_le (ring_of_integers kh)
                     (rh_resonance_branch_y (G b) i j e) (log(&m) pow C)) /\
        (!j e. j < n /\ e IN rh_view_carrier V
               ==> out j e =
                   ring_sum kh (:bool) (\b. rh_resonance_scramble (pm b)
                     (rh_resonance_branch_out kh p (G b)
                        (rh_resonance_params_k p)) j e))
        ==> ?S. erh_resonance_seed_bank_raw kh n S q m C V out kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `KC:bool#rh_fan_bin->idx`
   (X_CHOOSE_THEN `WC:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin->idx`
     (X_CHOOSE_THEN `KD:idx->bool#rh_fan_bin`
       (X_CHOOSE_THEN `WD:idx->bool#rh_fan_bin#rh_fan_bin#rh_fan_bin`
          (fun th -> STRIP_ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE
            [FORALL_PAIR_THM; RH_RESONANCE_EXTRACT_MEM_KEYS;
             RH_RESONANCE_EXTRACT_MEM_CROSS] th)))))
   (SPEC_ALL RH_RESONANCE_EXTRACT_CODE_EXISTS) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_EXTRACT_SEED_M) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `erh_resonance_seed_bank_mk (rh_resonance_params_b p pow 210)
     (IMAGE (KC:bool#rh_fan_bin->idx) (rh_resonance_extract_keys p))
     (IMAGE (WC:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin->idx)
            ((:bool) CROSS rh_resonance_extract_triples p))
     (\a. KC (FST (WD a), FST (SND (WD a))))
     (\a. rh_resonance_params_bin_lo p (SND (KD a)),
          rh_resonance_params_bin_hi p (SND (KD a)))
     (\a. rh_resonance_params_bin_lo p (FST (SND (SND (WD a)))),
          rh_resonance_params_bin_hi p (FST (SND (SND (WD a)))))
     (\a. rh_resonance_params_bin_lo p (SND (SND (SND (WD a)))),
          rh_resonance_params_bin_hi p (SND (SND (SND (WD a)))))
     (\a. walls (SND (KD a)))
     (\a. walls (FST (SND (SND (WD a)))))
     (\a. rh_resonance_branch_x ((G:bool->(A)rh_resonance_branch) (FST (KD a)))
            (SND (KD a)))
     (\a. rh_resonance_branch_y (G (FST (WD a))) (FST (SND (SND (WD a)))))
     (\a. rh_resonance_branch_w (G (FST (WD a))) (FST (SND (WD a)))
            (FST (SND (SND (WD a)))) (SND (SND (SND (WD a)))))
     (\a. pm (FST (WD a)))` THEN
  REWRITE_TAC[erh_resonance_seed_bank_raw; erh_resonance_seed_bank_valid_at;
    erh_resonance_seed_bank; rh_resonance_seed_bank_raw_z; erh_resonance_seed_bank_big_m;
    erh_resonance_seed_bank_big_x; erh_resonance_seed_bank_big_w; erh_resonance_seed_bank_key;
    erh_resonance_seed_bank_ix; erh_resonance_seed_bank_iy; erh_resonance_seed_bank_iw;
    erh_resonance_seed_bank_ux; erh_resonance_seed_bank_uy; erh_resonance_seed_bank_x;
    erh_resonance_seed_bank_y; erh_resonance_seed_bank_w; erh_resonance_seed_bank_perm; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; FORALL_PAIR_THM; RH_RESONANCE_EXTRACT_MEM_KEYS;
    RH_RESONANCE_EXTRACT_MEM_CROSS] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; RH_RESONANCE_EXTRACT_FINITE];
    SIMP_TAC[FINITE_IMAGE; RH_RESONANCE_EXTRACT_FINITE];
    ASM_SMT_TAC[FUN_IN_IMAGE; RH_RESONANCE_EXTRACT_MEM_KEYS];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_REG_CLOCK];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_REG_CLOCK];
    ASM_SMT_TAC[rh_resonance_walls];
    ASM_SMT_TAC[rh_resonance_walls];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[erh_width_le];
    ASM_SMT_TAC[erh_width_le];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[CARD_IMAGE_LE; RH_RESONANCE_EXTRACT_FINITE;
      RH_RESONANCE_EXTRACT_CARD_LE];
    ASM_SMT_TAC[CARD_IMAGE_LE; RH_RESONANCE_EXTRACT_FINITE;
      RH_RESONANCE_EXTRACT_CARD_LE];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_TO_CLOCK];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_REG_CLOCK];
    GEN_TAC THEN ASM_SIMP_TAC[RH_RESONANCE_EXTRACT_OVERLAP];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[rh_resonance_held];
    ASM_SMT_TAC[rh_resonance_held];
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; RH_RESONANCE_EXTRACT_REG_CLOCK; rh_resonance_walls;
      rh_resonance_params_bin_wall];
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; RH_RESONANCE_EXTRACT_REG_CLOCK; rh_resonance_walls;
      rh_resonance_params_bin_wall];
    ASM_SMT_TAC[rh_view_holds_on; RH_RESONANCE_PARAMS_SMUL_AXIS_MEM_S];
    ASM_SMT_TAC[rh_view_holds_on; RH_RESONANCE_PARAMS_NEG_SMUL_AXIS_MEM_S];
    REWRITE_TAC[IMP_IMP; GSYM RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC ERH_RESONANCE_EXTRACT_EQ THEN
    ASM_SMT_TAC[ERH_RESONANCE_OK_CARRIER];
    ALL_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `w:rh_fan_bin` THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC ERH_RESONANCE_EXTRACT_AGREE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `p:num#real`; `V:(real^2)view`; `n:num`;
      `walls:rh_fan_bin->real^2->bool`; `k:K ring`; `A:B ring`;
      `alg:K->B`] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[erh_width_le];
    MATCH_MP_TAC ERH_RESONANCE_EXTRACT_LOCALIZE THEN
    MAP_EVERY EXISTS_TAC [`kh:A ring`; `q:num`; `p:num#real`;
      `V:(real^2)view`; `walls:rh_fan_bin->real^2->bool`; `k:K ring`;
      `A:B ring`; `alg:K->B`; `w:rh_fan_bin`] THEN
    ASM_SMT_TAC[rh_resonance_held]]);;

let ERH_RESONANCE_EXTRACT_BRANCH_OUT_OK = prove
 (`!(kh:A ring) (p:num#real) Es n (g:(A)rh_resonance_branch) d a e.
        rh_resonance_branch_typed (ring_of_integers kh) p Es n g /\
        a < n /\ e IN Es
        ==> rh_resonance_branch_out (ring_of_integers kh) p g d a e =
            rh_resonance_branch_out kh p g d a e /\
            rh_resonance_branch_out kh p g d a e IN
            ring_carrier(ring_of_integers kh)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_branch_typed] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_resonance_branch_out] THEN
  SUBGOAL_THEN
   `!i j. i IN rh_resonance_params_bin p /\ j IN rh_resonance_params_bin p
          ==> ring_sum (ring_of_integers kh) (rh_resonance_retained p d i j)
                (\l. rh_resonance_branch_w (g:(A)rh_resonance_branch)
                       i j l a e) =
              ring_sum kh (rh_resonance_retained p d i j)
                (\l. rh_resonance_branch_w g i j l a e) /\
              ring_sum kh (rh_resonance_retained p d i j)
                (\l. rh_resonance_branch_w g i j l a e) IN
              ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_MEM_RETAINED; ERH_RESONANCE_OK_SUM_EQ; ERH_RESONANCE_OK_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN rh_resonance_params_bin p
        ==> ring_sum (ring_of_integers kh) (rh_resonance_params_bin p)
              (\j. ring_sum (ring_of_integers kh)
                     (rh_resonance_retained p d i j)
                     (\l. rh_resonance_branch_w (g:(A)rh_resonance_branch)
                            i j l a e)) =
            ring_sum kh (rh_resonance_params_bin p)
              (\j. ring_sum kh (rh_resonance_retained p d i j)
                     (\l. rh_resonance_branch_w g i j l a e)) /\
            ring_sum kh (rh_resonance_params_bin p)
              (\j. ring_sum kh (rh_resonance_retained p d i j)
                     (\l. rh_resonance_branch_w g i j l a e)) IN
            ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; ERH_RESONANCE_OK_SUM_EQ; ERH_RESONANCE_OK_SUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; ERH_RESONANCE_OK_SUM_EQ; ERH_RESONANCE_OK_SUM]);;

let ERH_RESONANCE_EXTRACT_FLIP_OUT = prove
 (`!(r:A ring) (p:num#real) Es n (g:(A)rh_resonance_branch) d a e.
        rh_resonance_branch_typed r p Es n g /\ a < n /\ e IN Es
        ==> rh_resonance_branch_out r p
              (rh_resonance_branch_mk (rh_resonance_branch_x g)
                 (\j a e. ring_neg r (rh_resonance_branch_y g j a e))
                 (\i j l a e. ring_neg r (rh_resonance_branch_w g i j l a e)))
              d a e =
            ring_neg r (rh_resonance_branch_out r p g d a e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_branch_typed] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_resonance_branch_out; rh_resonance_branch_w]
  THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (rh_resonance_params_bin p)
      (\i. ring_neg r (ring_sum r (rh_resonance_params_bin p)
             (\j. ring_sum r (rh_resonance_retained p d i j)
                    (\l. rh_resonance_branch_w (g:(A)rh_resonance_branch)
                           i j l a e))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:rh_fan_bin` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (rh_resonance_params_bin p)
        (\j. ring_neg r (ring_sum r (rh_resonance_retained p d i j)
               (\l. rh_resonance_branch_w (g:(A)rh_resonance_branch)
                      i j l a e)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_NEG; RH_RESONANCE_RETAINED_FINITE];
      ASM_SIMP_TAC[RING_SUM_NEG; RH_RESONANCE_PARAMS_CARD_BIN; RING_SUM]];
    ASM_SIMP_TAC[RING_SUM_NEG; RH_RESONANCE_PARAMS_CARD_BIN; RING_SUM]]);;

let ERH_RESONANCE_EXTRACT_TYPED_KH = prove
 (`!(kh:A ring) p Es n (g:(A)rh_resonance_branch).
        rh_resonance_branch_typed (ring_of_integers kh) p Es n g
        ==> rh_resonance_branch_typed kh p Es n g`,
  ASM_SIMP_TAC[rh_resonance_branch_typed; ERH_RESONANCE_OK_CARRIER]);;

let ERH_RESONANCE_EXTRACT_TYPED_FST = prove
 (`!(r:A ring) p Es n (g:(A#A)rh_resonance_branch).
        rh_resonance_branch_typed (prod_ring r r) p Es n g
        ==> rh_resonance_branch_typed r p Es n (rh_resonance_branch_map FST g) /\
            (!i a e. i IN rh_resonance_params_bin p /\ a < n /\ e IN Es
                     ==> FST (rh_resonance_branch_x g i a e) IN ring_carrier r /\
                         FST (rh_resonance_branch_y g i a e) IN ring_carrier r) /\
            (!i j l a e. i IN rh_resonance_params_bin p /\
                         j IN rh_resonance_params_bin p /\
                         l IN rh_resonance_params_bin p /\ a < n /\ e IN Es
                         ==> FST (rh_resonance_branch_w g i j l a e) IN
                             ring_carrier r)`,
  ASM_SIMP_TAC[rh_resonance_branch_typed; rh_resonance_branch_map; rh_resonance_branch_x;
    rh_resonance_branch_y; rh_resonance_branch_w; rh_resonance_sig_map; PROD_RING;
    IN_CROSS_FST_SND]);;

let ERH_RESONANCE_EXTRACT_OK_NEG = prove
 (`!(kh:A ring) x.
        x IN ring_carrier(ring_of_integers kh)
        ==> ring_neg kh x IN ring_carrier(ring_of_integers kh)`,
  MESON_TAC[ERH_RESONANCE_OK_OPS]);;

let ERH_RESONANCE_EXTRACT_NORM_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_branch_map; rh_resonance_branch_x;
    rh_resonance_branch_y; rh_resonance_branch_w; rh_resonance_sig_map]) THEN
  REWRITE_TAC[rh_resonance_branch_map; rh_resonance_branch_x;
    rh_resonance_branch_y; rh_resonance_branch_w; rh_resonance_sig_map];;

let ERH_RESONANCE_FORK_FINAL_SEED = prove
 (`!(kh:A ring) q (p:num#real) (V:(real^2)view) n m C setup g h
    (kty:K->bool) (bty:B->bool).
        number_field kh /\ rh_resonance_params q p /\
        rh_resonance_setup
          (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p V n setup /\
        rh_resonance_fork_final
          (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p V n g
          setup /\
        erh_resonance_branch_narrow (ring_of_integers kh) p n
          (rh_view_carrier V) (FST g) h /\
        erh_resonance_branch_narrow (ring_of_integers kh) p n
          (rh_view_carrier V) (SND g) h /\
        h <= log(&m) pow C /\ rh_resonance_params_k p = q /\
        rh_resonance_params_b p pow 2000 <= &m pow C
        ==> ?S. erh_resonance_seed_bank_raw kh n S q m C V
                  (rh_resonance_lead
                     (rh_resonance_fork_raw
                        (prod_ring (ring_of_integers kh) (ring_of_integers kh))
                        p g (rh_resonance_setup_ctrl setup)
                        (rh_resonance_params_k p)))
                  kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_setup]) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `u:num->idx->A#A`
    (X_CHOOSE_THEN `a:num->idx->A#A`
      (X_CHOOSE_THEN `v:num->idx->A#A` STRIP_ASSUME_TAC)) o
    GEN_REWRITE_RULE I [rh_resonance_fork_final]) THEN
  SUBGOAL_THEN
   `rh_resonance_branch_typed
      (prod_ring (ring_of_integers kh) (ring_of_integers (kh:A ring))) p
      (rh_view_carrier (V:(real^2)view)) n
      (FST (g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch)) /\
    rh_resonance_branch_typed
      (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p
      (rh_view_carrier V) n (SND g)`
   (CONJUNCTS_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(MATCH_MP ERH_RESONANCE_EXTRACT_TYPED_FST th))) THENL
   [ASM_SMT_TAC[rh_resonance_fork_valid; rh_resonance_branch_valid];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[erh_resonance_branch_narrow;
    erh_resonance_narrow]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE
   [RING_HOMOMORPHISM_FST; RH_VIEW_LE_REFL] (ISPECL
     [`prod_ring (ring_of_integers kh) (ring_of_integers (kh:A ring))`;
      `ring_of_integers (kh:A ring)`; `FST:A#A->A`; `p:num#real`;
      `V:(real^2)view`; `V:(real^2)view`] RH_RESONANCE_FORK_VALID_MAP))) THEN
  REWRITE_TAC[rh_resonance_fork_valid; rh_resonance_fork_map;
              rh_resonance_setup_map; rh_resonance_setup_walls;
              rh_resonance_branch_valid; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ERH_RESONANCE_EXTRACT_OF_PACKETS THEN
  MAP_EVERY EXISTS_TAC
   [`p:num#real`;
    `rh_resonance_setup_walls (setup:(A#A)rh_resonance_setup)`;
    `\b. if b then rh_resonance_branch_map (FST:A#A->A)
                     (FST
                       (g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch))
         else rh_resonance_branch_mk
                (rh_resonance_branch_x (rh_resonance_branch_map
                  (FST:A#A->A) (SND g)))
                (\j a e. ring_neg kh (rh_resonance_branch_y
                              (rh_resonance_branch_map (FST:A#A->A) (SND g))
                              j a e))
                (\i j l a e. ring_neg kh (rh_resonance_branch_w
                              (rh_resonance_branch_map (FST:A#A->A) (SND g))
                              i j l a e))`;
    `\b. if b then rh_resonance_setup_ctrl (setup:(A#A)rh_resonance_setup)
         else (\e:idx. I:num->num)`] THEN
  ASM_REWRITE_TAC[FORALL_BOOL_THM; rh_resonance_branch_x;
                  rh_resonance_branch_y; rh_resonance_branch_w] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_HELD_POSTCOMP THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_HELD_POSTCOMP THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    REWRITE_TAC[rh_view_holds_on; RH_VIEW_HOLDS_CONST];
    REWRITE_TAC[PERMUTES_I];
    ERH_RESONANCE_EXTRACT_NORM_TAC THEN ASM_SIMP_TAC[];
    ERH_RESONANCE_EXTRACT_NORM_TAC THEN
    ASM_SIMP_TAC[ERH_RESONANCE_EXTRACT_OK_NEG];
    ERH_RESONANCE_EXTRACT_NORM_TAC THEN ASM_SMT_TAC[ERH_RESONANCE_OK_SUM_EQ];
    ERH_RESONANCE_EXTRACT_NORM_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_NEG; RH_RESONANCE_PARAMS_CARD_BIN; ERH_RESONANCE_OK_CARRIER] THEN
    ASM_SMT_TAC[ERH_RESONANCE_OK_SUM_EQ; RING_MUL_RNEG;
      ERH_RESONANCE_OK_CARRIER];
    ERH_RESONANCE_EXTRACT_NORM_TAC THEN ASM_SMT_TAC[ERH_WIDTH_LE_MONO];
    ERH_RESONANCE_EXTRACT_NORM_TAC THEN ASM_SMT_TAC[ERH_WIDTH_LE_MONO];
    ERH_RESONANCE_EXTRACT_NORM_TAC THEN ASM_SMT_TAC[ERH_WIDTH_LE_MONO];
    ERH_RESONANCE_EXTRACT_NORM_TAC THEN
    ASM_SMT_TAC[ERH_RESONANCE_OK_WIDTH; ERH_WIDTH_LE_MONO];
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ERH_RESONANCE_EXTRACT_SUM_BOOL o
      rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[rh_resonance_scramble; rh_resonance_branch_out; RING_SUM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [RH_RESONANCE_SCRAMBLE_APPLY] THEN
    REWRITE_TAC[INVERSE_I; I_THM] THEN
    MP_TAC(ISPECL [`kh:A ring`; `p:num#real`;
        `rh_view_carrier (V:(real^2)view)`; `n:num`;
        `rh_resonance_branch_map (FST:A#A->A)
          (SND (g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch))`;
        `q:num`; `j:num`; `e:idx`]
      ERH_RESONANCE_EXTRACT_FLIP_OUT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ERH_RESONANCE_EXTRACT_TYPED_KH];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`prod_ring (ring_of_integers kh) (ring_of_integers (kh:A ring))`;
      `ring_of_integers (kh:A ring)`; `FST:A#A->A`; `p:num#real`;
      `rh_view_carrier (V:(real^2)view)`; `n:num`;
      `g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch`;
      `rh_resonance_setup_ctrl (setup:(A#A)rh_resonance_setup)`;
      `q:num`; `j:num`; `e:idx`]
      RH_RESONANCE_FORK_MAP_RAW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
    REWRITE_TAC[rh_resonance_sig_map; rh_resonance_lead] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[rh_resonance_fork_raw; rh_resonance_fork_map;
                RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[RH_RESONANCE_SCRAMBLE_APPLY; ring_sub;
      ERH_RESONANCE_EXTRACT_INVERSE_LANE; ERH_RESONANCE_EXTRACT_BRANCH_OUT_OK]]);;
