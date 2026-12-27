(* ========================================================================= *)
(* The sweep entropy bound holds for every sufficiently large slack          *)
(* (BEAL_STAP_SWEEP_ENTROPY). The inputs are replaced by box variables on    *)
(* the testing sector (the shadow lemma BEAL_STAP_EXISTS_CAST), for which    *)
(* the literal bound BEAL_STAP_RESIDUAL_LITERAL_BOUND of                     *)
(* Beal/beal_sector_tap_sweep_raise.ml applies; BEAL_STAP_TRANSFER carries   *)
(* the literal bound upstairs back to the exact sector taps of the original  *)
(* inputs.                                                                   *)
(*                                                                           *)
(*   BEAL_STAP_TRANSFER                  from the literal bound upstairs to  *)
(*                                       the exact sector taps downstairs    *)
(*   BEAL_STAP_FEE_SMALL, BEAL_STAP_OVERHEAD                                 *)
(*                                       two numerical lemmas                *)
(*   BEAL_STAP_SWEEP_ENTROPY             the sweep entropy bound for         *)
(*                                       sufficiently large slack            *)
(* Lemmas: BEAL_STAP_SWEEP_SUM_IN, BEAL_STAP_SWEEP_MUL_IN,                   *)
(* BEAL_STAP_SWEEP_SUM_SPLIT (sums and products of integers of k),           *)
(* BEAL_STAP_SWEEP_FLIP (the sign flip of one row of the box variable as a   *)
(* bijection of a product carrier).                                          *)
(*                                                                           *)
(* Encoding (Beal/beal_sector_tap_sweep_definitions.ml,                      *)
(* Beal/beal_sector_tap_sweep_raise.ml, Beal/beal_sector_tap_casting.ml,     *)
(* Beal/beal_sector_tap_extension.ml have the details).                      *)
(* - The number field is k:K ring with number_field k; the index set is a    *)
(*   finite set A:M->bool; the matrix is B:M->M->K with integral entries on  *)
(*   A; h:M->real.                                                           *)
(* - BEAL_STAP_TRANSFER: the environments are E, E':beal_env; E has a finite *)
(*   nonempty carrier, E' has one because e is a reading on \i. E'. The      *)
(*   inputs are f:M->idx->K, proj:idx->idx (it maps the carrier of E' into   *)
(*   that of E by BEAL_STAP_EXTENSION_MAP) and y:idx->M->K; the              *)
(*   function-valued tap of y and its typing are those of                    *)
(*   \x. RESTRICTION A (y x) (as in BEAL_STAP_RESIDUAL_LITERAL_BOUND). The   *)
(*   extension is the hypothesis beal_stap_extension L E E' proj e dl, with  *)
(*   beal_pc_read L (\i. E') e beside it (the typing of e is not part of the *)
(*   predicate). In the hypothesis on the taps of the differences the value  *)
(*   z is typed by beal_pc_world_sees W e z (a reading is normalized), the   *)
(*   sample variable is v and the difference of integers of k is ring_sub k. *)
(*   The constant bound p is \i. p.                                          *)
(* - BEAL_STAP_TRANSFER has the hypothesis                                   *)
(*   ~beal_countable_inter_filter (FST L) (the proof uses                    *)
(*   BEAL_PC_WORLD_SEES_TAP_MOD and BEAL_PC_WORLD_HAS_TAP_MOD_IFF_AT).       *)
(* - BEAL_STAP_FEE_SMALL and BEAL_STAP_OVERHEAD are statements about real    *)
(*   numbers: d, R, H, n, m are real (n, m stand for the numbers of rows and *)
(*   of embeddings); the fee is beal_stap_fee.                               *)
(* - BEAL_STAP_SWEEP_ENTROPY: for all sufficiently large real d is           *)
(*   eventually (\d. ..) at_posinfinity (as in                               *)
(*   Beal/beal_sector_tap_sweep_basis.ml); the bound is                      *)
(*   beal_stap_sweep_entropy (:A) (:I) k d, for the series of the types A    *)
(*   and I of the theorem (the phantom arguments of the definition).         *)
(* - The threshold for d in BEAL_STAP_SWEEP_ENTROPY is found for the series  *)
(*   of two given types, the finite index sets of idx and the environments   *)
(*   (the quantifiers of beal_stap_sweep_entropy). The proof gives a         *)
(*   threshold that depends on k only (BEAL_STAP_SWEEP_BASIS and two         *)
(*   numerical conditions on d), but the statement does not say so.          *)
(* - The typing hypotheses are written out.                                  *)
(* Inputs: Beal/beal_sector_tap_sweep_definitions.ml                         *)
(* (beal_stap_sweep_entropy), Beal/beal_sector_tap_sweep_raise.ml            *)
(* (BEAL_STAP_RESIDUAL_LITERAL_BOUND), Beal/beal_sector_tap_sweep_basis.ml   *)
(* (BEAL_STAP_SWEEP_BASIS), Beal/beal_sector_tap_casting.ml                  *)
(* (BEAL_STAP_EXISTS_CAST, beal_stap_fee; through it                         *)
(* Beal/beal_sector_tap_box.ml: BEAL_STAP_BOX_EXISTS_FLIP, _VAL_BOUND, and   *)
(* Beal/beal_sector_tap_extension.ml), Beal/beal_cone_geometry.ml            *)
(* (BEAL_CONE_SECTOR_MASS_POS).                                              *)
(* Proofs. BEAL_STAP_TRANSFER: BEAL_STAP_EXTENSION_OF_SEES on the bound      *)
(* upstairs, BEAL_PC_WORLD_SEES_FINSET_SUP, _SEES_TAP, _SEES_TAP_MOD,        *)
(* BEAL_PC_WORLD_AT_PI, BEAL_PC_WORLD_HAS_TAP_MOD_IFF_AT, _SUM, _MUL_LEFT,   *)
(* _MONO, _ADD_EQ, _SUB_EQ, _AT_EXACT, BEAL_STAP_BASIC_ASSIGNS_POST.         *)
(* BEAL_STAP_SWEEP_ENTROPY:                                                  *)
(* BEAL_STAP_SWEEP_BASIS, BEAL_STAP_EXISTS_CAST with the radii w a + d + d,  *)
(* BEAL_STAP_SWEEP_FLIP (from BEAL_STAP_BOX_EXISTS_FLIP),                    *)
(* BEAL_STAP_BOX_VAL_BOUND, BEAL_STAP_RESIDUAL_LITERAL_BOUND with q = 5 d,   *)
(* BEAL_STAP_TRANSFER, BEAL_STAP_OVERHEAD, BEAL_STAP_FEE_SMALL.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_sweep_definitions.ml";;
needs "Beal/beal_sector_tap_sweep_raise.ml";;
needs "Beal/beal_sector_tap_sweep_basis.ml";;
needs "Beal/beal_sector_tap_casting.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* From the literal bound upstairs to the exact sector taps downstairs.      *)
(* ------------------------------------------------------------------------- *)

(* Lemmas for BEAL_STAP_TRANSFER: sums and products of integers of k         *)
let BEAL_STAP_SWEEP_SUM_IN = prove
 (`!(k:K ring) (A:M->bool) g.
        (!b. b IN A ==> g b IN ring_carrier (ring_of_integers k))
        ==> ring_sum k A g IN ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_SUM]);;

let BEAL_STAP_SWEEP_MUL_IN = prove
 (`!(k:K ring) u v.
        u IN ring_carrier (ring_of_integers k) /\
        v IN ring_carrier (ring_of_integers k)
        ==> ring_mul k u v IN ring_carrier (ring_of_integers k) /\
            ring_sub k u v IN ring_carrier (ring_of_integers k) /\
            ring_add k u v IN ring_carrier (ring_of_integers k) /\
            u IN ring_carrier k`,
  ASM_SMT_TAC[RING_MUL; RING_SUB; RING_ADD; RING_OF_INTEGERS_SUBSET;
    RING_OF_INTEGERS]);;

let BEAL_STAP_SWEEP_SUM_SPLIT = prove
 (`!(k:K ring) (A:M->bool) (bb:M->K) ff yy.
        FINITE A /\
        (!b. b IN A ==> bb b IN ring_carrier (ring_of_integers k) /\
                        ff b IN ring_carrier (ring_of_integers k) /\
                        yy b IN ring_carrier (ring_of_integers k))
        ==> ring_add k
              (ring_sum k A (\b. ring_mul k (bb b) (ring_sub k (ff b) (yy b))))
              (ring_sum k A (\b. ring_mul k (bb b) (yy b))) =
            ring_sum k A (\b. ring_mul k (bb b) (ff b))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_STAP_SWEEP_MUL_IN]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `b:M` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `!r u f y:A.
      u IN ring_carrier r /\ f IN ring_carrier r /\ y IN ring_carrier r
      ==> ring_add r (ring_mul r u (ring_sub r f y)) (ring_mul r u y) =
          ring_mul r u f`) THEN
  ASM_MESON_TAC[BEAL_STAP_SWEEP_MUL_IN]);;

(* The transfer: E' is the environment upstairs, e a reading on it, proj     *)
(* maps its carrier into that of E, y is the shadow of f                     *)
let BEAL_STAP_TRANSFER = prove
 (`!(L:beal_series) (k:K ring) (A:M->bool) B h E E' c
    (t:real) (H:real) (dl:real) (f:M->idx->K) proj (y:idx->M->K) e (p:real).
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\ FINITE A /\
        (!a b. a IN A /\ b IN A
               ==> B a b IN ring_carrier (ring_of_integers k)) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        (!a x. a IN A /\ x IN beal_cone_env_carrier E
               ==> f a x IN ring_carrier (ring_of_integers k)) /\
        (!x a. x IN beal_cone_env_carrier E' /\ a IN A
               ==> y x a IN ring_carrier (ring_of_integers k)) /\
        t <= H /\ (!a. a IN A ==> h a <= H) /\
        (!a. a IN A ==> beal_cone_env_typed E (beal_cut_i c) (f a)) /\
        beal_cone_env_typed E' (beal_cut_j c) (\x. RESTRICTION A (y x)) /\
        beal_pc_read L (\i. E') e /\
        beal_stap_extension L E E' proj e dl /\
        (!W z. beal_pc_world_sees W e z
               ==> !a. a IN A
                       ==> beal_pc_world_has_tap_mod L k W c H 0
                             (\i v. ring_sub k (f a (proj (z i v)))
                                               (y (z i v) a))) /\
        beal_pc_read_bound L (\i. E')
          (beal_pc_read_fsup L (\i. E') A
             (\a. beal_pc_read_tap L (\i. E') (beal_cone_up (h a))
                    (\i x. ring_sum k A (\b. ring_mul k (B a b) (y x b)))))
          (beal_pc_read_tap L (\i. E') (beal_cone_up t)
             (\i x. RESTRICTION A (y x)))
          (\i. p)
        ==> beal_pc_read_bound L (\i. E)
              (beal_pc_read_fsup L (\i. E) A
                 (\a. beal_pc_read_tap_mod L k E c (h a) 0
                        (\x. ring_sum k A
                               (\b. ring_mul k (B a b) (f b x)))))
              (beal_pc_read_fsup L (\i. E) A
                 (\a. beal_pc_read_tap_mod L k E c t 0 (f a)))
              (\i. p + dl)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `beal_pc_envs (\i:I. (E:beal_env)) /\
                beal_pc_envs (\i:I. (E':beal_env))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[beal_pc_envs]; ASM_SMT_TAC[BEAL_PC_READ_ENVS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN A
        ==> (!x. x IN beal_cone_env_carrier E
                 ==> ring_sum (k:K ring) (A:M->bool)
                       (\b. ring_mul k (B a b) ((f:M->idx->K) b x)) IN
                     ring_carrier (ring_of_integers k)) /\
            beal_cone_env_typed E (beal_cut_i c)
              (\x. ring_sum k A (\b. ring_mul k (B a b) (f b x)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_STAP_SWEEP_SUM_IN; BEAL_STAP_SWEEP_MUL_IN;
     beal_cone_env_typed; RING_SUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x'. beal_cone_env_rel E' (beal_cut_j c) x x'
           ==> !b. b IN A ==> (y:idx->M->K) x b = y x' b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_env_typed; RESTRICTION];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o BETA_RULE o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] (CONJUNCT2 BEAL_STAP_EXTENSION_OF_SEES))) THEN
  MAP_EVERY EXISTS_TAC [`proj:idx->idx`; `e:beal_probe`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_FSUP; BEAL_PC_READ_TAP_MOD; BEAL_PC_READ_TAP] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`W:beal_pc_world`; `z:beal_val`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_PC_WORLD_SEES_TAP;
               BEAL_PC_WORLD_SEES_TAP_MOD; BEAL_PC_WORLD_AT_PI;
               beal_pc_val] THEN
  CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `a:M` THEN DISCH_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_ADD_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`\(i:I) (v:beal_pc_samples).
          ring_sum (k:K ring) (A:M->bool)
            (\b. ring_mul k (B (a:M) b)
                   (ring_sub k ((f:M->idx->K) b (proj ((z:beal_val) i v)))
                               ((y:idx->M->K) (z i v) b)))`;
      `\(i:I) (v:beal_pc_samples).
          ring_sum (k:K ring) (A:M->bool)
            (\b. ring_mul k (B (a:M) b)
                   ((y:idx->M->K) ((z:beal_val) i v) b))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `b:M` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT THEN
      ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_MONO];
      MP_TAC(ISPECL
       [`L:beal_series`; `W:beal_pc_world`; `E':beal_env`; `beal_cut_j c`;
        `z:beal_val`;
        `\x:idx. ring_sum (k:K ring) (A:M->bool)
            (\b. ring_mul k (B (a:M) b) ((y:idx->M->K) x b))`]
       BEAL_STAP_BASIC_ASSIGNS_POST) THEN
      ASM_SMT_TAC[beal_cone_env_typed; RING_SUM_EQ;
        BEAL_PC_WORLD_HAS_TAP_MOD_IFF_AT; BEAL_STAP_SWEEP_SUM_IN;
        BEAL_STAP_SWEEP_MUL_IN];
      ASM_SIMP_TAC[BEAL_STAP_SWEEP_SUM_SPLIT]];
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_AT_EXACT THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `c:beal_cut`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SUB_EQ THEN
      MAP_EVERY EXISTS_TAC
       [`\(i:I) (v:beal_pc_samples).
            (f:M->idx->K) a (proj ((z:beal_val) i v))`;
        `\(i:I) (v:beal_pc_samples).
            ring_sub (k:K ring) ((f:M->idx->K) a (proj ((z:beal_val) i v)))
                     ((y:idx->M->K) (z i v) a)`] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_MONO];
        REPEAT GEN_TAC THEN MATCH_MP_TAC(RING_RULE
         `!r a u:A. a IN ring_carrier r /\ u IN ring_carrier r
                    ==> ring_sub r a (ring_sub r a u) = u`) THEN
        ASM_SMT_TAC[BEAL_STAP_SWEEP_MUL_IN]];
      MP_TAC(ISPECL
       [`L:beal_series`; `W:beal_pc_world`; `E':beal_env`; `beal_cut_j c`;
        `z:beal_val`; `\x:idx. (y:idx->M->K) x a`]
       BEAL_STAP_BASIC_ASSIGNS_POST) THEN
      ASM_SMT_TAC[beal_cone_env_typed]]]);;

(* ------------------------------------------------------------------------- *)
(* Two numerical lemmas (all variables are real).                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_STAP_FEE_SMALL = prove
 (`!(d:real) (R:real) (H:real) (n:real) (m:real).
        &50 <= d /\ &8 * m <= d /\ d <= R /\ &0 <= H /\ &0 <= n /\ &0 <= m
        ==> &2 * beal_stap_fee (n * m) H (&2) (&3 * R) d <=
            n * (d * H * R * exp(--d / &4))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_stap_fee] THEN
  ABBREV_TAC `E = exp(--d / &4)` THEN
  TRANS_TAC REAL_LE_TRANS `n * ((&8 * m) * (H * R * E))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH
      `&2 * H * (n * m) * x * E = (n * m * H * E) * (&2 * x)`;
     REAL_ARITH
      `n * (&8 * m) * H * R * E = (n * m * H * E) * (&8 * R)`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_EXP_POS_LE];
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_EXP_POS_LE]]);;

let BEAL_STAP_OVERHEAD = prove
 (`!(d:real) (m:real).
        &50 <= d /\ &8 * m <= d /\ &0 <= m
        ==> m * (&5 * d + &7) <= d pow 2`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `m * (&8 * d)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `m * &8 * d = (&8 * m) * d`; REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sweep entropy bound.                                                  *)
(* ------------------------------------------------------------------------- *)

(* Lemma for BEAL_STAP_SWEEP_ENTROPY. The sign flip of one row of the box    *)
(* variable, on the carrier of the product environment (from the bijection   *)
(* of BEAL_STAP_BOX_EXISTS_FLIP)                                             *)
let BEAL_STAP_SWEEP_FLIP = prove
 (`!(k:K ring) (A:idx->bool) (n:num) bb rr (X:idx->bool) a.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n bb /\
        FINITE A /\ a IN A
        ==> ?g. BIJ g (ixprod X (beal_stap_box A {q | q < n} rr))
                      (ixprod X (beal_stap_box A {q | q < n} rr)) /\
                (!x. x IN ixprod X (beal_stap_box A {q | q < n} rr)
                     ==> beal_stap_box_val k A n bb (ixsnd (g x)) a =
                         ring_neg k (beal_stap_box_val k A n bb (ixsnd x) a)) /\
                (!x b. x IN ixprod X (beal_stap_box A {q | q < n} rr) /\
                       b IN A /\ ~(b = a)
                       ==> beal_stap_box_val k A n bb (ixsnd (g x)) b =
                           beal_stap_box_val k A n bb (ixsnd x) b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `A:idx->bool`; `n:num`; `bb:num->K`; `rr:idx->real`;
    `a:idx`] BEAL_STAP_BOX_EXISTS_FLIP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `bx = beal_stap_box (A:idx->bool) {q:num | q < n} rr` THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `fl:idx->idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\z:idx. ixpair (ixfst z) ((fl:idx->idx) (ixsnd z))` THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?u. u IN bx /\ (fl:idx->idx) u = ixsnd (x:idx)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]; ALL_TAC] THEN
    EXISTS_TAC `ixpair (ixfst (x:idx)) (u:idx)` THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_BASIC_IXPROD_FST_SND];
    ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND]]);;

(* The sweep entropy bound for sufficiently large slack *)
let BEAL_STAP_SWEEP_ENTROPY = prove
 (`!(k:K ring).
        number_field k
        ==> eventually (\d. beal_stap_sweep_entropy (:A) (:I) k d)
                       at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_STAP_SWEEP_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  DISCH_THEN(X_CHOOSE_TAC `d0:real`) THEN
  EXISTS_TAC `abs d0 + &50 + &8 * &n` THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `d >= d0 /\ &50 <= d /\ &8 * &n <= d /\ &0 <= d`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:num->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "out")))) THEN
  REWRITE_TAC[beal_stap_sweep_entropy] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `rad = \a:idx. (w:idx->real) a + d + d` THEN
  SUBGOAL_THEN
   `(!a. a IN A ==> &0 <= (rad:idx->real) a) /\
    (!a. a IN A ==> rad a <= &3 * R) /\ &0 <= H /\ &0 <= R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `E:beal_env`; `c:beal_cut`; `A:idx->bool`;
    `n:num`; `bb:num->K`; `H:real`; `&2`; `&3 * R`; `d:real`;
    `rad:idx->real`; `\(x:idx) (a:idx). (f:idx->idx->K) a x`]
   BEAL_STAP_EXISTS_CAST) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[beal_cone_env_typed; FUN_EQ_THM; RESTRICTION];
      MAP_EVERY X_GEN_TAC [`x:idx`; `a:idx`; `q:num`] THEN STRIP_TAC THEN
      EXPAND_TAC "rad" THEN REWRITE_TAC[REAL_ADD_ASSOC] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `bxz = beal_stap_box (A:idx->bool) {q:num | q < n}
                        (\j. (rad:idx->real) j + d + d)` THEN
  DISCH_THEN(X_CHOOSE_THEN `G:beal_env` (X_CHOOSE_THEN `e:beal_probe`
   (X_CHOOSE_THEN `proj:idx->idx` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC
   `E' = beal_cone_env_prod G (beal_cone_env_atom (beal_cut_j c) bxz)` THEN
  SUBGOAL_THEN
   `beal_cone_env_carrier E' = ixprod (beal_cone_env_carrier G) bxz`
  ASSUME_TAC THENL
   [EXPAND_TAC "E'" THEN REWRITE_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ixprod (beal_cone_env_carrier G) bxz) /\
    ~(ixprod (beal_cone_env_carrier G) bxz = {}) /\
    (!x. x IN ixprod (beal_cone_env_carrier G) bxz ==> ixsnd x IN bxz)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_IXPROD_EQ_EMPTY] THEN EXPAND_TAC "bxz" THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; BEAL_STAP_BOX_FINITE; FINITE_NUMSEG_LT;
      BEAL_STAP_BOX_NONEMPTY; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_env_typed E' (beal_cut_j c)
      (\x. RESTRICTION (A:idx->bool)
             (beal_stap_box_val (k:K ring) A n bb (ixsnd x)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_env_typed; BEAL_CONE_ENVIRONMENT_PROD_REL;
     BEAL_CONE_ENV_ATOM; BEAL_CONE_SECTOR_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `A:idx->bool`; `B:idx->idx->K`;
    `h:idx->real`; `w:idx->real`; `len:(K->complex)->idx->real`;
    `r:(idx->num)#((K->complex)->idx->idx->complex)`; `E':beal_env`;
    `beal_cut_j c`; `t:real`; `&5 * d`;
    `\x:idx. beal_stap_box_val (k:K ring) (A:idx->bool) n bb (ixsnd x)`]
   BEAL_STAP_RESIDUAL_LITERAL_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_STAP_BOX_VAL] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `A:idx->bool`; `n:num`; `bb:num->K`;
        `\j. (rad:idx->real) j + d + d`; `beal_cone_env_carrier G`;
        `a:idx`] BEAL_STAP_SWEEP_FLIP) THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `w (a:idx) + &5 * d = (rad a + d + d) + d`
      SUBST1_TAC THENL
       [EXPAND_TAC "rad" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REMOVE_THEN "out" (MP_TAC o SPECL
       [`beal_stap_box_val (k:K ring) (A:idx->bool) n bb (ixsnd (x:idx)) a`;
        `(rad:idx->real) a + d + d`]) THEN
      ASM_SIMP_TAC[BEAL_STAP_BOX_VAL] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[BEAL_STAP_BOX_VAL_BOUND];
        DISCH_THEN MATCH_MP_TAC THEN
        UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
        SIMP_TAC[complex_embeddings; IN_ELIM_THM]]];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_BOUND_WEAKEN THEN
  EXISTS_TAC
   `\i:I. beal_cone_sector_mass (beal_cut_j c) *
          sum (A:idx->bool)
            (\a. (h a - t) *
                 (sum (complex_embeddings (k:K ring)) (\sg. len sg a) +
                  &n * (&5 * d + &7))) +
          &2 * beal_stap_fee (&(CARD((A:idx->bool) CROSS {q:num | q < n})))
                 H (&2) (&3 * R) d` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_TRANSFER THEN
    MAP_EVERY EXISTS_TAC
     [`E':beal_env`; `H:real`; `proj:idx->idx`;
      `\x:idx. beal_stap_box_val (k:K ring) (A:idx->bool) n bb (ixsnd x)`;
      `e:beal_probe`] THEN
    ASM_SIMP_TAC[BEAL_STAP_BOX_VAL];
    ALL_TAC] THEN
  UNDISCH_TAC `beal_pc_series (L:beal_series)` THEN
  REWRITE_TAC[beal_pc_series] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_ASYM_CONST_LE] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; BEAL_CONE_SECTOR_MASS_POS; SUM_LE;
     BEAL_STAP_OVERHEAD];
    ASM_SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                 GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC BEAL_STAP_FEE_SMALL THEN ASM_REWRITE_TAC[REAL_POS]]);;

type_invention_error := false;;
