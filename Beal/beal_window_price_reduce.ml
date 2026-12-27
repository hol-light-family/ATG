(* ========================================================================= *)
(* Reducing the tests needed to construct a pricing system: given a frame,   *)
(* it suffices to check the properties beal_wp_frame_ok on tests with        *)
(* LITERAL taps (finite residue taps without sector masking). The mask of a  *)
(* residue tap is grown by a noise atom at an exact surcharge                *)
(* (Beal/beal_window_price_unmask.ml), and exact taps are limits of residue  *)
(* taps.                                                                     *)
(*                                                                           *)
(*   beal_wp_tap_literal a           a is an ordinary (finite residue) tap   *)
(*                                   without sector masking                  *)
(*   beal_wp_test_literal t          the taps of t are literal               *)
(*   beal_wp_grow k A a sj' st       the tap across the larger sector sj' on *)
(*                                   the product of A with the noise atom on *)
(*                                   st                                      *)
(*   beal_wp_gaps si sj              the number of ends at which sj falls    *)
(*                                   short of si                             *)
(*   beal_wp_weight c                0 for a window; for a tap the gaps of   *)
(*                                   its cut, and 1 more if its modulus is 0 *)
(*   beal_wp_fuel t                  the sum of the weights of the commands  *)
(*                                   of t                                    *)
(* Theorems: BEAL_WP_GROW_COST; BEAL_WP_ALL_PULL, BEAL_WP_DISCOUNT_PULL,     *)
(* BEAL_WP_RMS_LEFT, BEAL_WP_FEE_LEFT; BEAL_WP_OK_GROW, BEAL_WP_TAP_LIMIT,   *)
(* BEAL_WP_OK_EXACT; BEAL_WP_GROW_SECTOR; BEAL_WP_FUEL_RUN,                  *)
(* BEAL_WP_FUEL_PULL; BEAL_WP_FRAME_REDUCE (it suffices to check literal     *)
(* tests).                                                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Tests, taps, commands: Beal/beal_window_price_test.ml; (c,h) IN t is    *)
(*   ~(t (c,h) = 0). A frame is fr:beal_wp_frame with beal_wp_frame k fr,    *)
(*   its properties are beal_wp_frame_ok k fr A t                            *)
(*   (Beal/beal_window_price_frame.ml). An oracle b that is simulated at     *)
(*   (v, kappa) is beal_wp_test_price_at (:B) (:I) k b v kappa.              *)
(* - Sectors: beal_cone_sector_le sj si; beal_cone_sector_bisect sj' sj st   *)
(*   (Beal/beal_probe_calculus_partition.ml), with st the sector of the      *)
(*   noise; the cut beal_cut_mk si sj'.                                      *)
(* - The residue ring modulo m, m not 0, is the finite ring                  *)
(*   beal_stap_mod_ring k m on idx, with the map beal_stap_mod_map k m       *)
(*   (Beal/beal_sector_tap_support_mod_o.ml); the noise atom is              *)
(*   beal_cone_env_atom st (ring_carrier (beal_stap_mod_ring k m)), the      *)
(*   product environment is beal_cone_env_prod A .., the components of z are *)
(*   ixfst z, ixsnd z and the local map to A is ixfst                        *)
(*   (BEAL_CONE_ENV_LOCAL_FST; as in Beal/beal_window_price_unmask.ml).      *)
(* - beal_wp_grow: the signal is a choice @ of an integer of k with the      *)
(*   residue asked for; the existence is BEAL_WP_GROW_X. The tap is built    *)
(*   with beal_wp_tap_mk (normalized signal on the product carrier). The     *)
(*   conditions on the sectors are hypotheses of the typing statement        *)
(*   BEAL_WP_GROW; the definition takes k and A and the two sectors.         *)
(* - The tap with the modulus n + 1 of BEAL_WP_TAP_LIMIT and                 *)
(*   BEAL_WP_OK_EXACT is the triple                                          *)
(*   (beal_wp_tap_cut a,beal_wp_tap_x a,n + 1) with n:num.                   *)
(* - The limit of a real sequence is (.. ---> l) sequentially.               *)
(* - beal_wp_gaps and beal_wp_weight are natural numbers; beal_wp_fuel is    *)
(*   the nsum of multiplicity times weight over all pairs (finite support),  *)
(*   in the style of beal_wp_multiset_sum; its additivity is                 *)
(*   BEAL_WP_FUEL_ADD.                                                       *)
(* - The logarithm of the number of residues is lib_rlog (&(CARD ..)), the   *)
(*   form of BEAL_WP_GROW_MASK (the cardinal is positive for m not 0).       *)
(* - The profile laws (Beal/beal_profile_existence.ml) are used by           *)
(*   BEAL_WP_GROW_COST, BEAL_WP_OK_GROW, BEAL_WP_TAP_LIMIT, BEAL_WP_OK_EXACT *)
(*   and BEAL_WP_FRAME_REDUCE (the window laws of a laboratory are           *)
(*   BEAL_PROFILES_LAWS, in BEAL_WP_GROW_COST and BEAL_WP_TAP_LIMIT).        *)
(* - BEAL_WP_ALL_PULL, BEAL_WP_DISCOUNT_PULL, BEAL_WP_FUEL_PULL have no      *)
(*   hypothesis beal_cone_env_local E A f (the pullbacks are defined for     *)
(*   every f and the statements are proved without it); the test is any      *)
(*   multiset (beal_wp_multiset t).                                          *)
(* - BEAL_WP_FRAME_REDUCE: the conclusion names the system (the triple of    *)
(*   the frame's C, W, v0), as BEAL_WP_FRAME_ASSEMBLE does. The phantom      *)
(*   types of the system are those of the frame.                             *)
(* - BEAL_WP_GROW_COST, BEAL_WP_OK_GROW: that the modulus is not zero is the *)
(*   hypothesis ~(beal_wp_tap_m a = 0).                                      *)
(* Lemmas: BEAL_WP_GROW_CLAUSES (the components cut and m of beal_wp_grow),  *)
(* BEAL_WP_GROW_X (the specification of the choice), BEAL_WP_GROW (its       *)
(* typing), BEAL_WP_FUEL_ADD (beal_wp_fuel is additive);                     *)
(* with the prefix BEAL_WP_REDUCE_: BEAL_WP_REDUCE_AT_NUMBER_FIELD (an       *)
(* oracle simulated at a place lives over a number field), _PRICE_EQ_ADD     *)
(* (prices of two tests in one laboratory from the costs of their readings), *)
(* _MAX_LMUL, _TAP_SET_M (the tap with another modulus is a tap),            *)
(* _TEST_SPLIT (a test with a command c at the top h is the sum of a test    *)
(* and the single run), _MULTISET_RUN (a single run and a single tap are     *)
(* multisets), _TAP_TRIPLE (the components of a tap written as a triple);    *)
(* BEAL_WP_GROW_ENV (the typing of the product environment of beal_wp_grow   *)
(* and of beal_wp_grow on it).                                               *)
(* Inputs: Beal/beal_window_price_frame.ml (beal_wp_frame,                   *)
(* beal_wp_frame_ok, BEAL_WP_FRAME_OK_LIMIT, BEAL_WP_FRAME_ASSEMBLE; through *)
(* it Beal/beal_window_price_system.ml and Beal/beal_window_price_read.ml),  *)
(* Beal/beal_window_price_standard.ml (BEAL_SM_CONST_TEST_PRICE,             *)
(* BEAL_SM_TEST_PRICE_LE, BEAL_SM_TEST_PRICE_LE_OF_UB; through it            *)
(* Beal/beal_window_price_local.ml), Beal/beal_window_price_unmask.ml        *)
(* (BEAL_WP_GROW_MASK), Beal/beal_profile_existence.ml (the profile laws).   *)
(* Proof notes. BEAL_WP_GROW_COST: BEAL_WP_TRANSFER_PRICE_TAC, then          *)
(* BEAL_WP_REDUCE_PRICE_EQ_ADD (from BEAL_SM_CONST_TEST_PRICE),              *)
(* BEAL_WP_TEST_READ_ADD, _READ_TAP, _READ_PULL, the case h <= 0 by          *)
(* BEAL_WP_TAP_READ_BOT and BEAL_PC_READ_COST_LEFT, the case 0 <= h by       *)
(* BEAL_PC_READ_TAP_MOD_NE_ZERO, BEAL_WP_GROW_X and BEAL_WP_GROW_MASK at the *)
(* group ring_additive_group (beal_stap_mod_ring k m). BEAL_WP_OK_GROW,      *)
(* BEAL_WP_OK_EXACT: BEAL_WP_FRAME_OK_LIMIT (BEAL_WP_OK_GROW with the        *)
(* constant sequence and ta the surcharge; BEAL_WP_ALL_PULL,                 *)
(* BEAL_WP_FEE_LEFT, BEAL_WP_DISCOUNT_PULL, BEAL_WP_GROW_COST).              *)
(* BEAL_WP_TAP_LIMIT: BEAL_PC_READ_TAP_MOD_UB, BEAL_PC_READ_TAP_MOD_DVD of   *)
(* Beal/beal_sector_tap_exact.ml. BEAL_WP_RMS_LEFT: the mean over ixprod of  *)
(* a function of the first coordinate is its mean over the first factor      *)
(* (BEAL_PCI_MEAN_PROD).                                                     *)
(* BEAL_WP_GROW_SECTOR: BEAL_CONE_SECTOR_LE_IFF,                             *)
(* BEAL_CONE_SECTOR_SPLIT_OF_LEFT, BEAL_CONE_SECTOR_SPLIT_OF_RIGHT.          *)
(* BEAL_WP_FRAME_REDUCE: BEAL_WP_FRAME_ASSEMBLE, then strong induction on    *)
(* beal_wp_fuel t (num_WF), the tap that is not literal split off by         *)
(* BEAL_WP_REDUCE_TEST_SPLIT.                                                *)
(* Arithmetic priority: real. Natural numbers: beal_wp_gaps, beal_wp_weight, *)
(* beal_wp_fuel and the modulus n + 1 with n:num annotated.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_frame.ml";;
needs "Beal/beal_window_price_standard.ml";;
needs "Beal/beal_window_price_unmask.ml";;
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Literal taps and tests.                                                   *)
(* ------------------------------------------------------------------------- *)

(* A literal tap: an ordinary (finite residue) tap without sector masking *)
let beal_wp_tap_literal = new_definition
 `beal_wp_tap_literal (a:beal_wp_tap) <=>
    ~(beal_wp_tap_m a = 0) /\
    beal_cut_j (beal_wp_tap_cut a) = beal_cut_i (beal_wp_tap_cut a)`;;

let beal_wp_test_literal = new_definition
 `beal_wp_test_literal (t:beal_wp_test) <=>
    !a h. ~(t (Beal_wp_cmd_tap a,h) = 0) ==> beal_wp_tap_literal a`;;

(* ------------------------------------------------------------------------- *)
(* Adding a noise atom to the value of a residue tap.                        *)
(* ------------------------------------------------------------------------- *)

(* The tap across the larger sector sj' on the product of A with the noise   *)
(* atom on st over the residue ring modulo the modulus of a; its signal is   *)
(* a chosen integer with the residue of the signal of a at ixfst z, plus     *)
(* ixsnd z                                                                   *)
let beal_wp_grow = new_definition
 `beal_wp_grow (k:K ring) (A:beal_env) (a:beal_wp_tap) (sj':beal_sector)
               (st:beal_sector) =
    beal_wp_tap_mk
      (beal_cone_env_prod A
         (beal_cone_env_atom st
            (ring_carrier (beal_stap_mod_ring k (beal_wp_tap_m a)))))
      (beal_cut_mk (beal_cut_i (beal_wp_tap_cut a)) sj')
      (\z. @y. y IN ring_carrier (ring_of_integers k) /\
               beal_stap_mod_map k (beal_wp_tap_m a) y =
               ring_add (beal_stap_mod_ring k (beal_wp_tap_m a))
                 (beal_stap_mod_map k (beal_wp_tap_m a)
                    (beal_wp_tap_x a (ixfst z)))
                 (ixsnd z))
      (beal_wp_tap_m a)`;;

(* The components cut and m of beal_wp_grow *)
let BEAL_WP_GROW_CLAUSES = prove
 (`!(k:K ring) A a sj' st.
        beal_wp_tap_cut (beal_wp_grow k A a sj' st) =
        beal_cut_mk (beal_cut_i (beal_wp_tap_cut a)) sj' /\
        beal_wp_tap_m (beal_wp_grow k A a sj' st) = beal_wp_tap_m a`,
  REWRITE_TAC[beal_wp_grow; BEAL_WP_TAP_MK_CLAUSES]);;

(* The component x of beal_wp_grow: the chosen integer has the residue asked *)
(* for                                                                       *)
let BEAL_WP_GROW_X = prove
 (`!(k:K ring) A a sj' st x y.
        number_field k /\ beal_wp_tap k A a /\ ~(beal_wp_tap_m a = 0) /\
        x IN beal_cone_env_carrier A /\
        y IN ring_carrier (beal_stap_mod_ring k (beal_wp_tap_m a))
        ==> beal_wp_tap_x (beal_wp_grow k A a sj' st) (ixpair x y) IN
            ring_carrier (ring_of_integers k) /\
            beal_stap_mod_map k (beal_wp_tap_m a)
              (beal_wp_tap_x (beal_wp_grow k A a sj' st) (ixpair x y)) =
            ring_add (beal_stap_mod_ring k (beal_wp_tap_m a))
              (beal_stap_mod_map k (beal_wp_tap_m a) (beal_wp_tap_x a x)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_wp_grow; BEAL_WP_TAP_MK_CLAUSES; RESTRICTION] THEN
  ASM_SMT_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_BASIC_IXPAIR; BEAL_STAP_MOD_MAP_SURJECTIVE; RING_ADD;
    BEAL_STAP_MOD_MAP_IN; BEAL_WP_TAP_X_INTEGER]);;

(* beal_wp_grow is a tap on the product environment *)
let BEAL_WP_GROW = prove
 (`!(k:K ring) A a sj' st.
        number_field k /\ beal_wp_tap k A a /\ ~(beal_wp_tap_m a = 0) /\
        beal_cone_sector_bisect sj' (beal_cut_j (beal_wp_tap_cut a)) st /\
        beal_cone_sector_le sj' (beal_cut_i (beal_wp_tap_cut a))
        ==> beal_wp_tap k
              (beal_cone_env_prod A
                 (beal_cone_env_atom st
                    (ring_carrier (beal_stap_mod_ring k (beal_wp_tap_m a)))))
              (beal_wp_grow k A a sj' st)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_grow] THEN
  MATCH_MP_TAC BEAL_WP_TAP_MK THEN ASM_SIMP_TAC[BEAL_CUT_MK;
    beal_cone_env_typed; BEAL_CONE_ENVIRONMENT_PROD_REL;
    BEAL_CONE_ENV_ATOM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; BEAL_STAP_MOD_MAP_SURJECTIVE; RING_ADD;
     BEAL_STAP_MOD_MAP_IN; BEAL_WP_TAP_X_INTEGER];
    MAP_EVERY X_GEN_TAC [`p:idx`; `q:idx`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `beal_wp_tap_x (a:beal_wp_tap) (ixfst p) = beal_wp_tap_x a (ixfst q) /\
      ixsnd p = ixsnd q`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[BEAL_WP_TAP_TYPED; beal_cone_env_typed;
      BEAL_CONE_SECTOR_LE_TRANS; BEAL_CONE_SECTOR_BISECT_RIGHT_LE]]);;

(* An oracle that is simulated at (v, kappa) lives over a number field (the  *)
(* family of the laboratories is not empty)                                  *)
let BEAL_WP_REDUCE_AT_NUMBER_FIELD = prove
 (`!(k:K ring) b v kappa.
        beal_wp_test_price_at (:B) (:I) k b v kappa ==> number_field k`,
  ASM_SMT_TAC[beal_wp_test_price_at; BEAL_WP_TEST_PRICE_TRANSFER_NONEMPTY;
    BEAL_SM_NUMBER_FIELD]);;

(* The prices of two tests (on two environments) in one laboratory differ by *)
(* the constant c when the costs of their readings do (BEAL_ASYM_CONST_INJ,  *)
(* BEAL_SM_CONST_TEST_PRICE)                                                 *)
let BEAL_WP_REDUCE_PRICE_EQ_ADD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A E t t' c.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_wp_test k A t /\ beal_wp_test k E t' /\
        beal_asym_eq (beal_sm_uu Z)
          (beal_pc_read_cost (beal_sm_series Z) (\z. E)
             (beal_wp_test_read k v kappa Z E t'))
          (\z. beal_pc_read_cost (beal_sm_series Z) (\z. A)
                 (beal_wp_test_read k v kappa Z A t) z + c)
        ==> beal_sm_test_price k v kappa Z E t' =
            beal_sm_test_price k v kappa Z A t + c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP BEAL_ASYM_CONST_INJ th)]) THEN
  MP_TAC(SPEC_ALL BEAL_SM_CONST_TEST_PRICE) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `E:beal_env`; `t':beal_wp_test`] BEAL_SM_CONST_TEST_PRICE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_WP_UNMASK_ASYM_TAC);;

(* The typing of the product E of A with the noise atom E0 of a residue tap  *)
(* (the two environments are named by equations) and of beal_wp_grow on it   *)
let BEAL_WP_GROW_ENV = prove
 (`!(k:K ring) A a sj' st E0 E.
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A a /\ ~(beal_wp_tap_m a = 0) /\
        beal_cone_sector_bisect sj' (beal_cut_j (beal_wp_tap_cut a)) st /\
        beal_cone_sector_le sj' (beal_cut_i (beal_wp_tap_cut a)) /\
        beal_cone_env_atom st
          (ring_carrier (beal_stap_mod_ring k (beal_wp_tap_m a))) = E0 /\
        beal_cone_env_prod A E0 = E
        ==> FINITE (beal_cone_env_carrier E0) /\
            ~(beal_cone_env_carrier E0 = {}) /\
            FINITE (beal_cone_env_carrier E) /\
            ~(beal_cone_env_carrier E = {}) /\
            beal_cone_env_local E A ixfst /\
            beal_wp_tap k E (beal_wp_grow k A a sj' st)`,
  ASM_SMT_TAC[BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_LOCAL_FST;
    BEAL_STAP_MOD_RING_FINITE; RING_CARRIER_NONEMPTY; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_IXPROD_EQ_EMPTY; BEAL_WP_GROW]);;

(* Uses the profile laws *)
let BEAL_WP_GROW_COST = prove
 (`!(k:K ring) b v kappa A a sj' st t h.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A a /\ ~(beal_wp_tap_m a = 0) /\
        beal_cone_sector_bisect sj' (beal_cut_j (beal_wp_tap_cut a)) st /\
        beal_cone_sector_le sj' (beal_cut_i (beal_wp_tap_cut a)) /\
        beal_wp_test k A t
        ==> b (beal_cone_env_prod A
                 (beal_cone_env_atom st
                    (ring_carrier (beal_stap_mod_ring k (beal_wp_tap_m a)))))
              (beal_wp_test_add
                 (beal_wp_test_pull
                    (beal_cone_env_prod A
                       (beal_cone_env_atom st
                          (ring_carrier
                             (beal_stap_mod_ring k (beal_wp_tap_m a)))))
                    ixfst t)
                 (beal_wp_test_tap (beal_wp_grow k A a sj' st) h)) =
            b A (beal_wp_test_add t (beal_wp_test_tap a h)) +
            beal_cone_sector_mass st * max h (&0) *
            lib_rlog (&(CARD (ring_carrier
                               (beal_stap_mod_ring k (beal_wp_tap_m a)))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `E0 = beal_cone_env_atom st
           (ring_carrier (beal_stap_mod_ring (k:K ring)
                            (beal_wp_tap_m (a:beal_wp_tap))))` THEN
  ABBREV_TAC `E = beal_cone_env_prod A E0` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_REDUCE_AT_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_WP_GROW_ENV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_wp_test (k:K ring) E
      (beal_wp_test_add (beal_wp_test_pull E ixfst t)
                        (beal_wp_test_tap (beal_wp_grow k A a sj' st) h)) /\
    beal_wp_test k A (beal_wp_test_add t (beal_wp_test_tap a h))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_WP_TEST_TAP; BEAL_WP_TEST_PULL];
    ALL_TAC] THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MATCH_MP_TAC BEAL_WP_REDUCE_PRICE_EQ_ADD THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_ADD; BEAL_WP_TEST_READ_TAP] THEN
  DISJ_CASES_TAC(REAL_ARITH `h <= &0 \/ &0 <= h`) THENL
   [ASM_SIMP_TAC[BEAL_WP_TAP_READ_BOT; BEAL_PC_READ_SUP_BOT; BEAL_WP_TEST_READ;
      BEAL_WP_TEST_PULL; REAL_ARITH `h <= &0 ==> max h (&0) = &0`;
      REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID; ETA_AX] THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_READ_PULL] THEN
    MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`;
                   `\z:beal_sm_iota. (A:beal_env)`;
                   `\z:beal_sm_iota. (E0:beal_env)`;
                   `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm) A t`]
           BEAL_PC_READ_COST_LEFT) THEN
    ASM_SIMP_TAC[beal_pc_envs; beal_pc_read_left; BEAL_SM_SERIES_U;
                 BEAL_WP_TEST_READ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= h ==> max h (&0) = h`; BEAL_WP_TEST_READ_PULL;
    beal_wp_tap_read; BEAL_PC_READ_TAP_MOD_NE_ZERO; BEAL_WP_GROW_CLAUSES;
    BEAL_CUT_MK] THEN
  ABBREV_TAC `m = beal_wp_tap_m (a:beal_wp_tap)` THEN
  ABBREV_TAC `si = beal_cut_i (beal_wp_tap_cut (a:beal_wp_tap))` THEN
  ABBREV_TAC `sj = beal_cut_j (beal_wp_tap_cut (a:beal_wp_tap))` THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `A:beal_env`;
    `ring_additive_group (beal_stap_mod_ring (k:K ring) m)`;
    `si:beal_sector`; `sj:beal_sector`; `sj':beal_sector`; `st:beal_sector`;
    `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm) A t`;
    `\x. beal_stap_mod_map (k:K ring) m (beal_wp_tap_x (a:beal_wp_tap) x)`;
    `h:real`] BEAL_WP_GROW_MASK) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; beal_pc_read_left; BEAL_SM_SERIES_U;
               ABELIAN_RING_ADDITIVE_GROUP; BEAL_WP_TEST_READ] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_STAP_MOD_RING_FINITE; BEAL_STAP_MOD_MAP_IN;
      BEAL_WP_TAP_X_INTEGER; BEAL_WP_TAP_TYPED; beal_cone_env_typed];
    ALL_TAC] THEN
  (* the signal of beal_wp_grow agrees with the noisy signal on E *)
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN REPLICATE_TAC 3 AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_PC_PROBE_READ_CONGR THEN
  ASM_REWRITE_TAC[beal_pc_envs; RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN
   `!c. c IN beal_cone_env_carrier E
        ==> beal_wp_tap_x (beal_wp_grow (k:K ring) A a sj' st) c IN
            ring_carrier (ring_of_integers k) /\
            beal_stap_mod_map k m
              (beal_wp_tap_x (beal_wp_grow k A a sj' st) c) =
            ring_add (beal_stap_mod_ring k m)
              (beal_stap_mod_map k m (beal_wp_tap_x a (ixfst c))) (ixsnd c)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
     TR_BASIC_IXPROD_FST_SND; BEAL_WP_GROW_X];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_MASK; beal_pc_groups; RING_ADDITIVE_GROUP;
    ABELIAN_RING_ADDITIVE_GROUP; BEAL_STAP_MOD_RING_FINITE;
    BEAL_STAP_MOD_MAP_IN; ALWAYS_EVENTUALLY; BEAL_WP_TAP_TYPED;
    BEAL_WP_GROW_CLAUSES; BEAL_CUT_MK; beal_cone_env_typed]);;

(* ------------------------------------------------------------------------- *)
(* Pullbacks.                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_ALL_PULL = prove
 (`!E f p (t:beal_wp_test).
        beal_wp_multiset t
        ==> (beal_wp_test_all p (beal_wp_test_pull E f t) <=>
             beal_wp_test_all (\w. p (beal_wp_win_pull E f w)) t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_wp_test_all; beal_wp_test_pull;
    BEAL_WP_MULTISET_MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN EQ_TAC THEN
  DISCH_TAC THENL
   [ASM_SMT_TAC[beal_wp_cmd_pull];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[BEAL_WP_CMD_INDUCT; beal_wp_cmd_pull]]);;

let BEAL_WP_DISCOUNT_PULL = prove
 (`!E f (t:beal_wp_test) d.
        beal_wp_multiset t
        ==> beal_wp_test_discount d (beal_wp_test_pull E f t) =
            beal_wp_test_pull E f (beal_wp_test_discount d t)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_test_discount; beal_wp_test_pull;
    BEAL_WP_MULTISET_MAP_MAP] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_MAP_CONGR THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  ASM_SMT_TAC[BEAL_WP_CMD_INDUCT; beal_wp_cmd_pull; beal_wp_cmd_discount;
    BEAL_WP_WIN_PULL_CLAUSES]);;

let BEAL_WP_RMS_LEFT = prove
 (`!(k:K ring) A E w.
        FINITE (beal_cone_env_carrier A) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_wp_win k A w
        ==> beal_wp_win_rms k (beal_cone_env_prod A E)
              (beal_wp_win_pull (beal_cone_env_prod A E) ixfst w) =
            beal_wp_win_rms k A w`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_win_rms; BEAL_WP_WIN_PULL_CLAUSES;
              BEAL_CONE_ENV_PROD] THEN
  SUBGOAL_THEN
   `!sg:K->complex.
       sum (ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier E))
       (\a. norm (sg (ring_div k
             (RESTRICTION
              (ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier E))
              (\y. beal_wp_win_x (w:beal_wp_win) (ixfst y)) a)
            (beal_wp_win_d w))) pow 2) /
       &(CARD (ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier E))) =
       sum (beal_cone_env_carrier A)
       (\a. norm (sg (ring_div k (beal_wp_win_x w a) (beal_wp_win_d w)))
            pow 2) /
       &(CARD (beal_cone_env_carrier A))`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier E))
        (\z. (\a. norm ((sg:K->complex)
                  (ring_div k (beal_wp_win_x (w:beal_wp_win) a)
                              (beal_wp_win_d w))) pow 2) (ixfst z)) /
    &(CARD (ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier E)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; RESTRICTION]; ASM_SIMP_TAC[BEAL_PCI_MEAN_PROD]]);;

let BEAL_WP_FEE_LEFT = prove
 (`!(k:K ring) A E t.
        FINITE (beal_cone_env_carrier A) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_wp_test k A t
        ==> beal_wp_test_fee k (beal_cone_env_prod A E)
              (beal_wp_test_pull (beal_cone_env_prod A E) ixfst t) =
            beal_wp_test_fee k A t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_test_fee; beal_wp_test_pull] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_TEST_MULTISET) THEN
  ASM_SIMP_TAC[BEAL_WP_MULTISET_SUM_MAP] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_SUM_CONGR THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[BEAL_WP_TEST_CMD; BEAL_WP_CMD_INDUCT; beal_wp_cmd;
    beal_wp_cmd_pull; beal_wp_cmd_fee; BEAL_WP_WIN_PULL_CLAUSES;
    BEAL_WP_RMS_LEFT]);;

(* ------------------------------------------------------------------------- *)
(* The steps (they use the profile laws).                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_REDUCE_MAX_LMUL = prove
 (`!g h. &0 < g ==> max (g * h) (&0) = g * max h (&0)`,
  ASM_SMT_TAC[real_max; REAL_LE_LMUL_EQ; REAL_MUL_RZERO]);;

(* A single run and a single tap are multisets *)
let BEAL_WP_REDUCE_MULTISET_RUN = prove
 (`(!(c:(K)beal_wp_cmd) u. beal_wp_multiset (beal_wp_test_run c u)) /\
   (!(a:beal_wp_tap) u. beal_wp_multiset (beal_wp_test_tap a u))`,
  REWRITE_TAC[beal_wp_test_tap; beal_wp_test_run; BEAL_WP_MULTISET_SING]);;

let BEAL_WP_OK_GROW = prove
 (`!(k:K ring) (fr:beal_wp_frame) A t a h sj' st.
        beal_wp_frame k fr /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\
        beal_wp_tap k A a /\ ~(beal_wp_tap_m a = 0) /\
        beal_cone_sector_bisect sj' (beal_cut_j (beal_wp_tap_cut a)) st /\
        beal_cone_sector_le sj' (beal_cut_i (beal_wp_tap_cut a)) /\
        beal_wp_frame_ok k fr
          (beal_cone_env_prod A
             (beal_cone_env_atom st
                (ring_carrier (beal_stap_mod_ring k (beal_wp_tap_m a)))))
          (beal_wp_test_add
             (beal_wp_test_pull
                (beal_cone_env_prod A
                   (beal_cone_env_atom st
                      (ring_carrier
                         (beal_stap_mod_ring k (beal_wp_tap_m a)))))
                ixfst t)
             (beal_wp_test_tap (beal_wp_grow k A a sj' st) h))
        ==> beal_wp_frame_ok k fr A
              (beal_wp_test_add t (beal_wp_test_tap a h))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `E0 = beal_cone_env_atom st
           (ring_carrier (beal_stap_mod_ring (k:K ring)
                            (beal_wp_tap_m (a:beal_wp_tap))))` THEN
  ABBREV_TAC `E = beal_cone_env_prod A E0` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_FRAME_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_WP_GROW_ENV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WP_FRAME_OK_LIMIT THEN
  MAP_EVERY EXISTS_TAC
   [`E:beal_env`;
    `\n:num. beal_wp_test_add (beal_wp_test_pull E ixfst (t:beal_wp_test))
               (beal_wp_test_tap (beal_wp_grow (k:K ring) A a sj' st) h)`;
    `beal_cone_sector_mass st * max h (&0) *
     lib_rlog (&(CARD (ring_carrier
                         (beal_stap_mod_ring (k:K ring)
                            (beal_wp_tap_m (a:beal_wp_tap))))))`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_TEST_MULTISET) THEN
  ASSUME_TAC(CONJUNCT1 BEAL_WP_REDUCE_MULTISET_RUN) THEN
  SUBGOAL_THEN `beal_wp_test (k:K ring) E (beal_wp_test_pull E ixfst t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_PULL]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_TEST_MULTISET) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_WP_TEST_TAP; beal_wp_test_taps;
    beal_wp_test_pure; beal_wp_test_covered; BEAL_WP_TEST_ALL_ADD;
    BEAL_WP_TEST_ALL_TAP; BEAL_WP_ALL_PULL; BEAL_WP_WIN_PULL_CLAUSES;
    beal_wp_test_tap; BEAL_WP_TEST_FEE_ADD; BEAL_WP_TEST_FEE_RUN;
    beal_wp_cmd_fee] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_FEE_LEFT];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_wp_multiset (beal_wp_test_discount d (t:beal_wp_test)) /\
    beal_wp_multiset
      (beal_wp_test_discount d (beal_wp_test_pull E ixfst (t:beal_wp_test)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_DISCOUNT]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_DISCOUNT_ADD; BEAL_WP_TEST_SCALE_ADD;
               BEAL_WP_TEST_DISCOUNT_RUN; BEAL_WP_TEST_SCALE_RUN;
               beal_wp_cmd_discount; BEAL_WP_DISCOUNT_PULL] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; GSYM beal_wp_test_tap] THEN
  REWRITE_TAC[beal_wp_test_tap] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE_ADD; GSYM BEAL_WP_TEST_PULL_SCALE;
    beal_wp_test_pull; BEAL_WP_MULTISET_MAP] THEN
  REWRITE_TAC[BEAL_WP_TEST_SCALE_RUN] THEN
  REWRITE_TAC[GSYM beal_wp_test_tap] THEN
  MP_TAC(INST
   [`beal_wp_test_scale g (beal_wp_test_discount d (t:beal_wp_test))`,
    `t:beal_wp_test`; `g * h:real`,`h:real`] (SPEC_ALL BEAL_WP_GROW_COST)) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE; BEAL_WP_TEST_DISCOUNT;
    beal_wp_test_pull] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_REDUCE_MAX_LMUL; REAL_ARITH `m * (g * x) * l = g * m * x
    * l`; REALLIM_CONST]);;

(* The tap a with another modulus is a tap (the validity does not look at    *)
(* the modulus)                                                              *)
let BEAL_WP_REDUCE_TAP_SET_M = prove
 (`!(k:K ring) A a m.
        beal_wp_tap k A a
        ==> beal_wp_tap k A (beal_wp_tap_cut a,beal_wp_tap_x a,m)`,
  REWRITE_TAC[beal_wp_tap; beal_wp_tap_cut; beal_wp_tap_x]);;

(* The components of a tap that is written as a triple *)
let BEAL_WP_REDUCE_TAP_TRIPLE = prove
 (`!(c:beal_cut) (x:idx->K) (m:num).
        beal_wp_tap_cut (c,x,m) = c /\ beal_wp_tap_x (c,x,m) = x /\
        beal_wp_tap_m (c,x,m) = m`,
  REWRITE_TAC[beal_wp_tap_cut; beal_wp_tap_x; beal_wp_tap_m]);;

(* Approximate an exact tap by residue taps with fixed moduli. The tap with  *)
(* the modulus n + 1 is the triple with the cut and the signal of a.         *)
let BEAL_WP_TAP_LIMIT = prove
 (`!(k:K ring) b v kappa A t a h.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\
        beal_wp_tap k A a /\ beal_wp_tap_m a = 0
        ==> ((\n:num. b A (beal_wp_test_add t
                            (beal_wp_test_tap
                               (beal_wp_tap_cut a,beal_wp_tap_x a,n + 1)
                               h))) --->
             b A (beal_wp_test_add t (beal_wp_test_tap a h))) sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_REDUCE_AT_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `(!n:num. beal_wp_test (k:K ring) A
              (beal_wp_test_add t
                 (beal_wp_test_tap
                    (beal_wp_tap_cut (a:beal_wp_tap),beal_wp_tap_x a,n + 1)
                    h))) /\
    beal_wp_test k A (beal_wp_test_add t (beal_wp_test_tap a h))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_WP_TEST_TAP; BEAL_WP_REDUCE_TAP_SET_M];
      ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:num. b A (beal_wp_test_add t
               (beal_wp_test_tap
                  (beal_wp_tap_cut (a:beal_wp_tap),beal_wp_tap_x a,n + 1)
                  h)) <=
            (b:beal_wp_test_price) A
              (beal_wp_test_add t (beal_wp_test_tap a h))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
    X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_SM_TEST_PRICE_LE THEN
    ASM_SIMP_TAC[BEAL_PROFILES_LAWS; BEAL_WP_TEST_READ_ADD;
      BEAL_WP_TEST_READ_TAP; beal_wp_tap_read; BEAL_WP_REDUCE_TAP_TRIPLE;
        BEAL_WP_REDUCE_TAP_SET_M] THEN
    MATCH_MP_TAC BEAL_PC_READ_SUP_MONO THEN
    REWRITE_TAC[BEAL_PC_READ_LE_REFL] THEN
    MATCH_MP_TAC BEAL_PC_READ_TAP_MOD_DVD THEN
    ASM_SIMP_TAC[BEAL_SM_SERIES_U; NUMBER_RULE `(n:num) divides 0`;
      BEAL_WP_TAP_X_INTEGER; BEAL_WP_TAP_TYPED] THEN
    ASM_SMT_TAC[BEAL_SM_SERIES; BEAL_SM_COUNTABLY_INCOMPLETE];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `beal_wp_tap_cut (a:beal_wp_tap)`;
                 `beal_wp_tap_x (a:beal_wp_tap)`; `h:real`; `e / &2`]
    (INST_TYPE [`:B`,`:A`; `:I#(B)beal_lm_iota`,`:I`]
       BEAL_PC_READ_TAP_MOD_UB)) THEN
  ASM_SIMP_TAC[REAL_HALF; EVENTUALLY_SEQUENTIALLY; BEAL_WP_TAP_X_INTEGER;
    BEAL_WP_TAP_TYPED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 < e /\ x <= l /\ l <= x + e / &2 ==> abs(x - l) < e`) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_SM_TEST_PRICE_LE_OF_UB THEN
  ASM_SIMP_TAC[BEAL_PROFILES_LAWS; BEAL_WP_TEST_READ_ADD;
    BEAL_WP_TEST_READ_TAP; beal_wp_tap_read; BEAL_WP_REDUCE_TAP_TRIPLE;
      BEAL_WP_REDUCE_TAP_SET_M] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_SUP_LEFT THEN
  ASM_SMT_TAC[BEAL_SM_SERIES; BEAL_WP_TEST_READ; BEAL_WP_TAP_READ;
    beal_wp_tap_read; BEAL_WP_REDUCE_TAP_TRIPLE; BEAL_WP_REDUCE_TAP_SET_M]);;

let BEAL_WP_OK_EXACT = prove
 (`!(k:K ring) (fr:beal_wp_frame) A t a h.
        beal_wp_frame k fr /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\
        beal_wp_tap k A a /\ beal_wp_tap_m a = 0 /\
        (!n:num. beal_wp_frame_ok k fr A
                   (beal_wp_test_add t
                      (beal_wp_test_tap
                         (beal_wp_tap_cut a,beal_wp_tap_x a,n + 1) h)))
        ==> beal_wp_frame_ok k fr A
              (beal_wp_test_add t (beal_wp_test_tap a h))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WP_FRAME_OK_LIMIT THEN
  MAP_EVERY EXISTS_TAC
   [`A:beal_env`;
    `\n:num. beal_wp_test_add (t:beal_wp_test)
               (beal_wp_test_tap
                  (beal_wp_tap_cut (a:beal_wp_tap),beal_wp_tap_x a,n + 1) h)`;
    `&0`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_TEST_MULTISET) THEN
  ASSUME_TAC(CONJUNCT2 BEAL_WP_REDUCE_MULTISET_RUN) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_WP_TEST_TAP; BEAL_WP_REDUCE_TAP_SET_M;
    beal_wp_test_taps; beal_wp_test_pure; beal_wp_test_covered;
    BEAL_WP_TEST_ALL_ADD; BEAL_WP_TEST_ALL_TAP; BEAL_WP_TEST_FEE_ADD;
    beal_wp_test_tap; BEAL_WP_TEST_FEE_RUN; beal_wp_cmd_fee] THEN
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1 BEAL_WP_REDUCE_MULTISET_RUN) THEN
  SUBGOAL_THEN `beal_wp_multiset (beal_wp_test_discount d (t:beal_wp_test))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_DISCOUNT]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_DISCOUNT_ADD; BEAL_WP_TEST_SCALE_ADD;
               BEAL_WP_TEST_DISCOUNT_RUN; BEAL_WP_TEST_SCALE_RUN;
               beal_wp_cmd_discount] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_SUB_RZERO;
              GSYM beal_wp_test_tap] THEN
  MATCH_MP_TAC BEAL_WP_TAP_LIMIT THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE; BEAL_WP_TEST_DISCOUNT]);;

(* ------------------------------------------------------------------------- *)
(* The measure of the induction: gaps of the mask, exact moduli.             *)
(* ------------------------------------------------------------------------- *)

(* The number of ends at which sj falls short of si *)
let beal_wp_gaps = new_definition
 `beal_wp_gaps (si:beal_sector) (sj:beal_sector) =
    (if beal_cone_sector_lo sj = beal_cone_sector_lo si then 0 else 1) +
    (if beal_cone_sector_hi sj = beal_cone_sector_hi si then 0 else 1)`;;

let BEAL_WP_GROW_SECTOR = prove
 (`!si sj. beal_cone_sector_le sj si /\ ~(sj = si)
           ==> ?sj' st. beal_cone_sector_bisect sj' sj st /\
                        beal_cone_sector_le sj' si /\
                        beal_wp_gaps si sj' < beal_wp_gaps si sj`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF; BEAL_CONE_SECTOR_EXT] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `beal_cone_sector_lo si = beal_cone_sector_lo sj` THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_SPLIT_OF_LEFT; beal_cone_sector_bisect;
      beal_wp_gaps];
    MP_TAC(SPECL [`beal_cone_sector_lo si`; `beal_cone_sector_hi sj`]
      BEAL_CONE_SECTOR_MK) THEN
    ASM_SMT_TAC[BEAL_CONE_SECTOR_LT; BEAL_CONE_SECTOR_SPLIT_OF_RIGHT;
      beal_cone_sector_bisect; beal_wp_gaps]]);;

let beal_wp_weight = define
 `(!w:beal_wp_win. !D. beal_wp_weight (Beal_wp_cmd_win w D) = 0) /\
  (!a:beal_wp_tap.
        beal_wp_weight (Beal_wp_cmd_tap a) =
        beal_wp_gaps (beal_cut_i (beal_wp_tap_cut a))
                     (beal_cut_j (beal_wp_tap_cut a)) +
        (if beal_wp_tap_m a = 0 then 1 else 0))`;;

(* The sum of the weights of the commands of the test (additive in the       *)
(* test)                                                                     *)
let beal_wp_fuel = new_definition
 `beal_wp_fuel (t:beal_wp_test) =
    nsum (:(K)beal_wp_cmd#real) (\p. t p * beal_wp_weight (FST p))`;;

let BEAL_WP_FUEL_ADD = prove
 (`!(s:beal_wp_test) t.
        beal_wp_multiset s /\ beal_wp_multiset t
        ==> beal_wp_fuel (beal_wp_test_add s t) =
            beal_wp_fuel s + beal_wp_fuel t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_fuel; beal_wp_test_add; RIGHT_ADD_DISTRIB] THEN
  MATCH_MP_TAC NSUM_ADD_GEN THEN
  REWRITE_TAC[IN_UNIV; MULT_EQ_0; DE_MORGAN_THM] THEN
  CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
   [EXISTS_TAC `{p | ~((s:beal_wp_test) p = 0)}`;
    EXISTS_TAC `{p | ~((t:beal_wp_test) p = 0)}`] THEN
  ASM_REWRITE_TAC[GSYM beal_wp_multiset] THEN SET_TAC[]);;

let BEAL_WP_FUEL_RUN = prove
 (`!(c:(K)beal_wp_cmd) h.
        beal_wp_fuel (beal_wp_test_run c h) = beal_wp_weight c`,
  SIMP_TAC[beal_wp_fuel; beal_wp_test_run; COND_RAND; COND_RATOR; MULT_CLAUSES;
    NSUM_DELTA; IN_UNIV]);;

let BEAL_WP_FUEL_PULL = prove
 (`!E f (t:beal_wp_test).
        beal_wp_multiset t
        ==> beal_wp_fuel (beal_wp_test_pull E f t) = beal_wp_fuel t`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[beal_wp_test_pull] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BEAL_WP_MULTISET_MAP_ZERO];
    REWRITE_TAC[FORALL_PAIR_THM; BEAL_WP_MULTISET_MAP_SING;
      GSYM beal_wp_test_run; BEAL_WP_FUEL_RUN] THEN
    MATCH_MP_TAC BEAL_WP_CMD_INDUCT THEN
    REWRITE_TAC[beal_wp_cmd_pull; beal_wp_weight; BEAL_WP_TAP_PULL_CLAUSES];
    ASM_SMT_TAC[BEAL_WP_MULTISET_MAP_ADD; BEAL_WP_FUEL_ADD;
      BEAL_WP_MULTISET_MAP; beal_wp_test_add]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction.                                                            *)
(* ------------------------------------------------------------------------- *)

(* A test with the command c at the top h is the sum of a test and the       *)
(* single run                                                                *)
let BEAL_WP_REDUCE_TEST_SPLIT = prove
 (`!(k:K ring) A t c h.
        beal_wp_test k A t /\ ~(t (c,h) = 0)
        ==> ?t'. beal_wp_test k A t' /\
                 t = beal_wp_test_add t' (beal_wp_test_run c h)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `(\p. if p = (c,h) then t p - 1 else t p):beal_wp_test` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `beal_wp_test (k:K ring) A t` THEN
    REWRITE_TAC[beal_wp_test; beal_wp_multiset] THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ASM_SMT_TAC[beal_wp_test_add; beal_wp_test_run; FUN_EQ_THM]]);;

(* It suffices to check literal tests (the system is named, as in            *)
(* BEAL_WP_FRAME_ASSEMBLE; uses the profile laws)                            *)
let BEAL_WP_FRAME_REDUCE = prove
 (`!(k:K ring) (fr:beal_wp_frame).
        beal_wp_frame k fr /\
        (!A t. FINITE (beal_cone_env_carrier A) /\
               ~(beal_cone_env_carrier A = {}) /\
               beal_wp_test k A t /\ beal_wp_test_literal t
               ==> beal_wp_frame_ok k fr A t)
        ==> beal_wp_system (:B) (:I) k
              (beal_wp_frame_c fr,beal_wp_frame_w fr,beal_wp_frame_v0 fr)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WP_FRAME_ASSEMBLE THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_FRAME_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `!n A t. FINITE (beal_cone_env_carrier A) /\
            ~(beal_cone_env_carrier A = {}) /\
            beal_wp_test (k:K ring) A t /\ beal_wp_fuel t = n
            ==> beal_wp_frame_ok k (fr:beal_wp_frame) A t`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `beal_wp_test_literal (t:beal_wp_test)` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE RAND_CONV [beal_wp_test_literal]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:beal_wp_tap`; `d:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `t:beal_wp_test`;
                 `Beal_wp_cmd_tap (a:beal_wp_tap):(K)beal_wp_cmd`; `d:real`]
        BEAL_WP_REDUCE_TEST_SPLIT) THEN
  ASM_REWRITE_TAC[GSYM beal_wp_test_tap] THEN
  DISCH_THEN(X_CHOOSE_THEN `t':beal_wp_test` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_TEST_MULTISET o
     check ((=) `t':beal_wp_test` o rand o concl)) THEN
  ASSUME_TAC(CONJUNCT2 BEAL_WP_REDUCE_MULTISET_RUN) THEN
  UNDISCH_TAC `beal_wp_fuel (t:beal_wp_test) = n` THEN
  UNDISCH_THEN
   `t = beal_wp_test_add t' (beal_wp_test_tap (a:beal_wp_tap) d)`
   SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_FUEL_ADD] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV o ONCE_DEPTH_CONV)
   [beal_wp_test_tap] THEN
  REWRITE_TAC[BEAL_WP_FUEL_RUN; beal_wp_weight] THEN DISCH_TAC THEN
  ASM_CASES_TAC `beal_wp_tap_m (a:beal_wp_tap) = 0` THENL
   [MATCH_MP_TAC BEAL_WP_OK_EXACT THEN ASM_SMT_TAC[BEAL_WP_FUEL_ADD;
     beal_wp_test_tap; BEAL_WP_FUEL_RUN; beal_wp_weight; beal_wp_tap_cut;
     beal_wp_tap_m; BEAL_WP_TEST_ADD; BEAL_WP_TEST_TAP;
     BEAL_WP_REDUCE_TAP_SET_M; BEAL_WP_TEST_CMD; beal_wp_cmd];
    ALL_TAC] THEN
  MP_TAC(SPECL [`beal_cut_i (beal_wp_tap_cut (a:beal_wp_tap))`;
                `beal_cut_j (beal_wp_tap_cut (a:beal_wp_tap))`]
    BEAL_WP_GROW_SECTOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CUT_LE; beal_wp_tap_literal];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WP_OK_GROW THEN
  MAP_EVERY EXISTS_TAC [`sj':beal_sector`; `st:beal_sector`] THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `E0 = beal_cone_env_atom st
           (ring_carrier (beal_stap_mod_ring (k:K ring)
                            (beal_wp_tap_m (a:beal_wp_tap))))` THEN
  ABBREV_TAC `E = beal_cone_env_prod A E0` THEN
  MP_TAC(SPEC_ALL BEAL_WP_GROW_ENV) THEN ASM_SMT_TAC[BEAL_WP_TEST_PULL;
    BEAL_WP_TEST_MULTISET; BEAL_WP_FUEL_ADD; BEAL_WP_FUEL_PULL;
    beal_wp_test_tap; BEAL_WP_FUEL_RUN; beal_wp_weight; BEAL_WP_GROW_CLAUSES;
    BEAL_CUT_MK; BEAL_WP_TEST_ADD; BEAL_WP_TEST_TAP; BEAL_WP_TEST_CMD;
    beal_wp_cmd]);;

type_invention_error := false;;
