(* ========================================================================= *)
(* Adding a tap is cheap under window coverage: if at cold every scaled      *)
(* model that sees a test T realizes the windows of all conjugates of a      *)
(* signal f on a family of bands that covers the positive frequencies up to  *)
(* powers of a large prime p, then T with the exact tap of f costs at most   *)
(* e / log p more than T (BEAL_NS_INCREMENT). The proof plays an             *)
(* independent residue class modulo p (the tile) against the signal.         *)
(*                                                                           *)
(*   beal_ns_play k n              the representative of a coded residue     *)
(*                                 class modulo n in the chosen integral     *)
(*                                 basis                                     *)
(*   beal_ns_tile k Y si t D n     the tile: the windows through height t on *)
(*                                 the bands D i (i IN Y) of the markers of  *)
(*                                 all conjugates of the played residue      *)
(*                                 class; a test on the atom of the residue  *)
(*                                 ring                                      *)
(*   beal_ns_has_windows k v kappa Z A Y c D t f tt                          *)
(*                                 coverage of the signal f through windows  *)
(*                                 by the test tt, in one scaled model       *)
(*   BEAL_NS_REFOCUS               a window realized across a cut is         *)
(*                                 realized on the full subsector            *)
(*   BEAL_NS_PLAY, _PLAY_MOD       beal_ns_play has integral values and is a *)
(*                                 section of the reduction modulo n         *)
(*   BEAL_NS_TILE, _TILE_PURE      the tile is a test, and pure              *)
(*   BEAL_NS_SEES_TILE             a world sees the tile at x exactly when   *)
(*                                 the windows of all conjugates of the      *)
(*                                 played value of x are realized            *)
(*   BEAL_NS_TILE_LOWER_LAB        inside one scaled model the reading of    *)
(*                                 the tile is above the identity tap of the *)
(*                                 atom at the height t                      *)
(*   BEAL_NS_TILE_LOWER            a lower bound for the cold price of the   *)
(*                                 tile at the residue prime of a place      *)
(*                                 where the discriminant is a unit          *)
(*   BEAL_NS_SUM_TYPED             the typing of the sum of f and the played *)
(*                                 class on the product environment          *)
(*   BEAL_NS_DECOUPLE_TAPS         the decoupling for readings of two        *)
(*                                 environments A and B: a reading R of A    *)
(*                                 with the exact tap of a sum f + g on the  *)
(*                                 product costs at least a reading S of A   *)
(*                                 plus a reading U of B that R and the taps *)
(*                                 force                                     *)
(*   BEAL_NS_DECOUPLE              in one scaled model with the window laws: *)
(*                                 the cost of T with the tap of f plus the  *)
(*                                 cost of the tile is at most the cost, on  *)
(*                                 the product environment, of T together    *)
(*                                 with the exact tap of the sum of f and    *)
(*                                 the played class                          *)
(*   BEAL_NS_DECOUPLE_UB           the cost of a left reading with the exact *)
(*                                 tap of a sum on the product, when the tap *)
(*                                 alone is bounded by d over the empty      *)
(*                                 reading                                   *)
(*   BEAL_NS_INCREMENT             adding a tap is cheap under window        *)
(*                                 coverage                                  *)
(*                                                                           *)
(* The laws. BEAL_NS_TILE_LOWER and BEAL_NS_INCREMENT use the profile laws   *)
(* of Beal/beal_profile_existence.ml and the jet laws of                     *)
(* Beal/beal_jet_bounds_local_jets.ml (in the way that                       *)
(* Beal/beal_profile_rules.ml and Beal/beal_jet_bounds_jet_laws.ml           *)
(* describe): the statements have the typing only (the system,               *)
(* galois_extension (subfield_generated k {},k) I). In the proofs the window *)
(* laws of a scaled model are MATCH_MP BEAL_PROFILES_LAWS (its typing):      *)
(* BEAL_NS_TILE_LOWER has them for the scaled models that simulate the       *)
(* prices, and BEAL_NS_INCREMENT uses them and BEAL_NS_TILE_LOWER. The jet   *)
(* law BEAL_JB_JET_API_COVERS (MATCH_MP BEAL_JETS_JETS ..) is used in the    *)
(* proof of BEAL_NS_TILE_LOWER_LAB. BEAL_NS_DECOUPLE is about one scaled     *)
(* model and has the window laws as the hypothesis                           *)
(* beal_sm_window_laws k v kappa Z.                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The file is for a number field of any type: k:K ring. A scaled model    *)
(*   is Z with beal_sm_scaled_model k v kappa Z; a system is P with          *)
(*   beal_wp_system (:B) (:I) k P; in BEAL_NS_INCREMENT the quantifier over  *)
(*   the scaled models at the place beal_wp_system_v0 P with kappa = 0 is    *)
(*   over the scaled models of the phantom types of P (the cold prices are   *)
(*   simulated by these: BEAL_WP_SYSTEM_C_TRANSFER).                         *)
(* - The residue ring modulo n (the carrier of the atom, the values of x)    *)
(*   is ring_carrier (beal_stap_mod_ring k n), the residue ring on codes     *)
(*   (Beal/beal_sector_tap_support_mod_o.ml), with the hypothesis            *)
(*   ~(n = 0); the atom on it is the environment beal_cone_env_atom si       *)
(*   (ring_carrier (beal_stap_mod_ring k n)).                                *)
(* - beal_ns_play k n is beal_stap_mod_rep k dg w n                          *)
(*   (Beal/beal_sector_tap_support_mod_rep.ml) with                          *)
(*   dg = extension_degree (subfield_generated k {},k) I and w THE CHOSEN    *)
(*   INTEGRAL BASIS, the term                                                *)
(*     @w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k) dg w *)
(*   that Beal/beal_calibration_sweep_prime.ml and                           *)
(*   Beal/beal_scaled_model_construction.ml also use; it is a basis for a    *)
(*   number field (RING_OF_INTEGERS_FREE), so BEAL_PC_READ_TILE_UB applies   *)
(*   at (dg,w).                                                              *)
(* - The index set of the bands is a finite set Y:J->bool of any type J,     *)
(*   with D:J->beal_band used on Y (the type variable J is quantified at     *)
(*   the top: in BEAL_NS_INCREMENT the bound R may be taken for one type;    *)
(*   Beal/beal_neutral_substitution_gap.ml uses J = num, Y = {i | i < m}).   *)
(*   That the bands cover at the residue prime of v is beal_ns_covers        *)
(*   (tr_arith_fin_place_res_prime k v) Y D. To apply the jet law            *)
(*   BEAL_JB_JET_API_COVERS (stated for index sets of idx) the proof of      *)
(*   BEAL_NS_TILE_LOWER_LAB moves Y to codes (BEAL_CONE_PRICE_FINITE_IDX of  *)
(*   Beal/beal_cone_price.ml).                                               *)
(* - beal_ns_tile is the double sum of tests beal_wp_test_sum over the       *)
(*   Galois group and over Y of the windows of the markers                   *)
(*   beal_wp_win_marker k atom si (\x. sg (beal_ns_play k n x)); its         *)
(*   arguments are k, the index set Y, then si t D n.                        *)
(* - beal_ns_has_windows has the arguments k v kappa Z of the scaled model,  *)
(*   the environment A and the index set Y, then c D t f tt. The quantifier  *)
(*   over the worlds and the values needs no typing: the reading of a test   *)
(*   is normalized.                                                          *)
(* - Costs of readings are sequences on beal_sm_iota up to beal_asym_eq:     *)
(*   the inequality of BEAL_NS_DECOUPLE is beal_asym_le (beal_sm_uu Z) with  *)
(*   the pointwise sum of the two costs on the left. The product of A with   *)
(*   the atom is beal_cone_env_prod A (beal_cone_env_atom ..), and the two   *)
(*   components of a point x of it are ixfst x, ixsnd x; a reading on A as   *)
(*   a reading on the product is beal_pc_read_left; the sup of readings is   *)
(*   beal_pc_read_sup; the tap modulo m as a reading is                      *)
(*   beal_pc_read_tap_mod (m = 0: an exact tap); the exact tap of f across   *)
(*   c is beal_wp_tap_mk A c f 0.                                            *)
(* - The degree of the field is                                              *)
(*   extension_degree (subfield_generated k {},k) I; that the discriminant   *)
(*   is a unit at v is tr_arith_fin_place_abv k v (ring_of_int k             *)
(*   (number_field_discriminant k)) = &1; the logarithm of the residue       *)
(*   prime is log(&(tr_arith_fin_place_res_prime k v)) (the argument is a    *)
(*   prime).                                                                 *)
(* - BEAL_NS_SEES_TILE: the world, the typing of x and FINITE Y are          *)
(*   hypotheses next to beal_pc_world_assigns (the right side is void for    *)
(*   Y = {}).                                                                *)
(* - Typing hypotheses: f integral on the carrier of A, T a test,            *)
(*   v IN tr_arith_fin_place k, FINITE Y, and ~(n = 0) in BEAL_NS_DECOUPLE.  *)
(* - BEAL_NS_INCREMENT: the bound is e / log p (log p > 0); the place v is   *)
(*   quantified after R, the index type J before R (above).                  *)
(* Inputs: Beal/beal_neutral_substitution_periods.ml (beal_ns_covers),       *)
(* Beal/beal_jet_bounds_jet_laws.ml (BEAL_JB_JET_API_COVERS),                *)
(* Beal/beal_window_price_local_laws.ml (through it the systems with         *)
(* BEAL_WP_SYSTEM_C_TRANSFER, _W_TRANSFER, _DOM of                           *)
(* Beal/beal_window_price_system.ml, and the readings of tests),             *)
(* Beal/beal_neutral_substitution_row_realization.ml (BEAL_NS_RR_INT,        *)
(* _INT_IN, _GAL, _UP_CONJ; through it BEAL_SM_REALIZES_PROFILE_SUB of       *)
(* Beal/beal_scaled_model_profile_closure.ml),                               *)
(* Beal/beal_probe_calculus_tuples.ml (BEAL_PC_WORLD_SEES_LEFT,              *)
(* _SEES_RIGHT, BEAL_PC_READ_COST_TAP_ID_ATOM_UP),                           *)
(* Beal/beal_sector_tap_tile.ml (BEAL_PC_READ_TILE_UB; through it            *)
(* Beal/beal_sector_tap_support_mod_rep.ml), the profile laws and the jet    *)
(* laws.                                                                     *)
(* Used in Beal/beal_neutral_substitution_gap.ml (BEAL_NS_INCREMENT,         *)
(* beal_ns_has_windows).                                                     *)
(* Proof notes. BEAL_NS_SEES_TILE: BEAL_WP_TEST_READ_SUM twice,              *)
(* BEAL_WP_TEST_READ_WIN, BEAL_WP_WIN_SEES_READ, BEAL_WP_WIN_SLOPE_ONE,      *)
(* BEAL_BAND_LID_ZERO, BEAL_WP_WIN_MARKER and _CLAUSES. BEAL_NS_TILE_LOWER:  *)
(* kappa with t * hi (D i) <= kappa * log p on the finite set Y;             *)
(* BEAL_WP_SYSTEM_DOM (BEAL_NS_TILE_PURE), the transfer                      *)
(* BEAL_WP_SYSTEM_W_TRANSFER, BEAL_PC_READ_COST_TAP_ID_ATOM_UP, the cardinal *)
(* of the residue ring (p EXP degree), BEAL_PC_READ_COST_MONO and            *)
(* BEAL_NS_TILE_LOWER_LAB (BEAL_PC_WORLD_SEES_TAP, BEAL_NS_SEES_TILE,        *)
(* BEAL_JB_JET_API_COVERS, BEAL_NS_PLAY_MOD). BEAL_NS_DECOUPLE_TAPS:         *)
(* BEAL_PC_READ_COST_DECOUPLE at the reading beal_pc_read_tap_mod .. c t 0 g *)
(* of B, with BEAL_PC_READ_NORMAL and, as conditional rewrites,              *)
(* BEAL_PC_WORLD_SEES_LEFT, _SEES_RIGHT, BEAL_PC_WORLD_SEES_TAP_MOD,         *)
(* BEAL_PC_WORLD_ASSIGNS_PROD; BEAL_PC_WORLD_HAS_TAP_MOD_SUB,                *)
(* BEAL_FONT_WITT_RING1 of Beal/beal_lib_fontaine_witt.ml, BEAL_NS_RR_INT,   *)
(* _INT_IN. BEAL_NS_DECOUPLE: BEAL_NS_DECOUPLE_TAPS at the atom of the       *)
(* residue ring and g = beal_ns_play k n; the reading of the test with the   *)
(* tap by BEAL_WP_TEST_READ_ADD, _TAP, BEAL_WP_TAP_SEES_READ; the tile by    *)
(* BEAL_PC_WORLD_ASSIGNS_ATOM, BEAL_NS_SEES_TILE, BEAL_NS_REFOCUS,           *)
(* BEAL_NS_RR_GAL, _UP_CONJ, BEAL_SM_REALIZES_PROFILE_SUB,                   *)
(* BEAL_FONT_WITT_RING1.                                                     *)
(* BEAL_NS_INCREMENT: BEAL_PC_READ_TILE_UB at the chosen basis gives the     *)
(* threshold N; R = log N; BEAL_NS_TILE_LOWER; the transfer                  *)
(* BEAL_WP_SYSTEM_C_TRANSFER for the sum of two costs; BEAL_NS_DECOUPLE;     *)
(* BEAL_NS_DECOUPLE_UB (BEAL_PC_READ_UB_SUP_LEFT, BEAL_PC_READ_SUP_BOT,      *)
(* BEAL_PC_READ_UB_COST and the cost of a left reading,                      *)
(* BEAL_PC_READ_COST_LEFT); the OCaml helpers beal_ns_tile_canon_conv,       *)
(* beal_ns_tile_asym_tac.                                                    *)
(* Arithmetic priority: real. The natural number n is annotated.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_periods.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_window_price_local_laws.ml";;
needs "Beal/beal_neutral_substitution_row_realization.ml";;
needs "Beal/beal_probe_calculus_tuples.ml";;
needs "Beal/beal_sector_tap_tile.ml";;
needs "Beal/beal_profile_existence.ml";;   (* the profile laws *)
needs "Beal/beal_jet_bounds_local_jets.ml";;   (* the jet laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A window realized across a cut is realized on the full subsector.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_REFOCUS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c g x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_realizes_profile k Z W c g x /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_j c) x
        ==> beal_sm_realizes_profile k Z W (beal_cut_full (beal_cut_j c)) g x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_realizes_profile] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CUT_FULL_I; BEAL_SM_VIEW_FULL; GSYM BEAL_SM_VIEW_RES;
    BEAL_PROF_SHAPE_ID_X; BEAL_PC_WORLD_HAS_RES; BEAL_CUT_LE; BEAL_SM_SERIES;
    BEAL_SM_VIEW_ID; BEAL_PC_WORLD_TYPED_MAP]);;

(* ------------------------------------------------------------------------- *)
(* The tile: a residue class modulo n, played through its representative.    *)
(* ------------------------------------------------------------------------- *)

(* The representative of a coded residue class in the chosen integral basis *)
let beal_ns_play = new_definition
 `beal_ns_play (k:K ring) (n:num) =
    beal_stap_mod_rep k (extension_degree (subfield_generated k {},k) I)
      (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
             (extension_degree (subfield_generated k {},k) I) w)
      n`;;

(* The values of beal_ns_play are integers of K *)
let BEAL_NS_PLAY = prove
 (`!(k:K ring) (n:num) x.
        number_field k /\ ~(n = 0) /\
        x IN ring_carrier (beal_stap_mod_ring k n)
        ==> beal_ns_play k n x IN ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_ns_play; BEAL_STAP_MOD_REP; RING_OF_INTEGERS_FREE]);;

(* beal_ns_play is a section of the reduction modulo n *)
let BEAL_NS_PLAY_MOD = prove
 (`!(k:K ring) (n:num) x.
        number_field k /\ ~(n = 0) /\
        x IN ring_carrier (beal_stap_mod_ring k n)
        ==> beal_stap_mod_map k n (beal_ns_play k n x) = x`,
  ASM_SMT_TAC[beal_ns_play; BEAL_STAP_MOD_MAP_REP; RING_OF_INTEGERS_FREE]);;

(* The tile: the windows through height t on the bands D i of the markers    *)
(* of all conjugates of the played residue class; a test on the atom of the  *)
(* residue ring. Y is the index set of the bands.                            *)
let beal_ns_tile = new_definition
 `beal_ns_tile (k:K ring) (Y:J->bool) (si:beal_sector) (t:real)
               (D:J->beal_band) (n:num) =
    beal_wp_test_sum k
      (beal_cone_env_atom si (ring_carrier (beal_stap_mod_ring k n)))
      (group_carrier (galois_group (subfield_generated k {},k) I))
      (\sg. beal_wp_test_sum k
              (beal_cone_env_atom si (ring_carrier (beal_stap_mod_ring k n)))
              Y
              (\i. beal_wp_test_win
                     (beal_wp_win_marker k
                        (beal_cone_env_atom si
                           (ring_carrier (beal_stap_mod_ring k n)))
                        si (\x. sg (beal_ns_play k n x)))
                     (D i) t))`;;

(* The tile is a test, for all arguments *)
let BEAL_NS_TILE = prove
 (`!(k:K ring) (Y:J->bool) si t D (n:num).
        beal_wp_test k
          (beal_cone_env_atom si (ring_carrier (beal_stap_mod_ring k n)))
          (beal_ns_tile k Y si t D n)`,
  REWRITE_TAC[beal_ns_tile; BEAL_WP_TEST_SUM]);;

(* The tile is pure (markers have denominator 1 and no discount), for all    *)
(* arguments                                                                 *)
let BEAL_NS_TILE_PURE = prove
 (`!(k:K ring) (Y:J->bool) si t D (n:num).
        beal_wp_test_pure k (beal_ns_tile k Y si t D n)`,
  ASM_SMT_TAC[beal_wp_test_pure; beal_ns_tile; BEAL_NS_TEST_ALL_SUM;
    BEAL_WP_TEST_ALL_WIN; BEAL_WP_WIN_MARKER_CLAUSES]);;

let BEAL_NS_SEES_TILE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (Y:J->bool) si t D (n:num) W x.
        beal_sm_scaled_model k v kappa Z /\
        FINITE Y /\ ~(n = 0) /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. ring_carrier (beal_stap_mod_ring k n)) x /\
        beal_pc_world_assigns (beal_sm_series Z) W
          (\z. beal_cone_env_atom si
                 (ring_carrier (beal_stap_mod_ring k n))) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z
                  (beal_cone_env_atom si
                     (ring_carrier (beal_stap_mod_ring k n)))
                  (beal_ns_tile k Y si t D n)) x <=>
             !sg i.
                 sg IN group_carrier
                         (galois_group (subfield_generated k {},k) I) /\
                 i IN Y
                 ==> beal_sm_realizes_profile k Z W (beal_cut_full si)
                       (beal_band_up (D i) (&0) t)
                       (\z w. sg (beal_ns_play k n (x z w))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  ABBREV_TAC
   `E = beal_cone_env_atom si (ring_carrier (beal_stap_mod_ring (k:K ring) n))` THEN
  SUBGOAL_THEN
   `beal_cone_env_carrier E = ring_carrier (beal_stap_mod_ring (k:K ring) n)`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[BEAL_CONE_ENV_ATOM]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_FINITE_GALOIS) THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                 (galois_group (subfield_generated (k:K ring) {},k) I)
         ==> beal_wp_win k E
               (beal_wp_win_marker k E si (\x. sg (beal_ns_play k n x)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_WIN_MARKER; BEAL_CONE_ENV_TYPED_ATOM;
     GALOIS_GROUP_RING_OF_INTEGERS; FUN_IN_IMAGE; BEAL_NS_PLAY];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC[beal_ns_tile; BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM;
               BEAL_WP_TEST_WIN; beal_pc_world_sees; beal_pc_read_fsup;
               beal_pc_read_bot; BEAL_WP_TEST_READ_WIN;
               REWRITE_RULE[beal_pc_world_sees] BEAL_WP_WIN_SEES_READ;
               BEAL_WP_WIN_SLOPE_ONE; BEAL_WP_WIN_MARKER_CLAUSES;
               BEAL_BAND_LID_ZERO; RESTRICTION; beal_pc_val;
                 BEAL_STAP_MOD_RING_FINITE; RING_CARRIER_NONEMPTY] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The part of BEAL_NS_TILE_LOWER inside one scaled model: a world that      *)
(* sees the tile assigns its value and has it at the height t                *)
(* (BEAL_NS_SEES_TILE, the jet law BEAL_JB_JET_API_COVERS on an index set    *)
(* of codes, BEAL_NS_PLAY_MOD).                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_TILE_LOWER_LAB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (Y:J->bool) si t D.
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        FINITE Y /\ &0 <= t /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_ns_covers (tr_arith_fin_place_res_prime k v) Y D /\
        (!i. i IN Y
             ==> t * beal_band_hi (D i) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v)))
        ==> beal_pc_read_le
              (beal_pc_read_tap (beal_sm_series Z)
                 (\z. beal_cone_env_atom si
                        (ring_carrier
                          (beal_stap_mod_ring k
                             (tr_arith_fin_place_res_prime k v))))
                 (beal_cone_up t) (\(z:beal_sm_iota) (x:idx). x))
              (beal_wp_test_read k v kappa Z
                 (beal_cone_env_atom si
                    (ring_carrier
                       (beal_stap_mod_ring k
                          (tr_arith_fin_place_res_prime k v))))
                 (beal_ns_tile k Y si t D
                    (tr_arith_fin_place_res_prime k v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC `X = ring_carrier (beal_stap_mod_ring (k:K ring) p)` THEN
  SUBGOAL_THEN `FINITE (X:idx->bool) /\ ~(X = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    ASM_SIMP_TAC[BEAL_STAP_MOD_RING_FINITE; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `\z:beal_sm_iota. beal_cone_env_atom si (X:idx->bool)`;
    `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm)
       (beal_cone_env_atom si X) (beal_ns_tile k (Y:J->bool) si t D p)`;
    `W:beal_sm_world`; `x:beal_sm_value`] BEAL_PC_READ_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_READ; BEAL_CONE_ENV_ATOM; BEAL_NS_TILE;
     beal_pc_world_sees];
    REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN STRIP_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP; beal_pc_envs; BEAL_CONE_ENV_ATOM] THEN
  MP_TAC(INST [`p:num`,`n:num`] (SPEC_ALL BEAL_NS_SEES_TILE)) THEN
  ASM_SIMP_TAC[beal_pc_val] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `Y:J->bool` BEAL_CONE_PRICE_FINITE_IDX) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y':idx->bool`
    (X_CHOOSE_THEN `dd:idx->J` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_JETS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_JB_JET_API_COVERS) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`Y':idx->bool`; `\j:idx. (D:J->beal_band) (dd j)`; `t:real`;
    `W:beal_sm_world`; `si:beal_sector`;
    `\z w. beal_ns_play (k:K ring) p ((x:beal_sm_value) z w)`]) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_ns_covers; BEAL_NS_PLAY; beal_pc_val];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[BEAL_NS_PLAY_MOD; beal_pc_val]]);;

(* The cold price of the tile at the residue prime of a place where the      *)
(* discriminant is a unit                                                    *)
let BEAL_NS_TILE_LOWER = prove
 (`!(k:K ring) P v (Y:J->bool) si t D.
        galois_extension (subfield_generated k {},k) I /\
        beal_wp_system (:B) (:I) k P /\
        v IN tr_arith_fin_place k /\
        FINITE Y /\
        &0 <= t /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_ns_covers (tr_arith_fin_place_res_prime k v) Y D
        ==> beal_cone_sector_mass si * t *
            &(extension_degree (subfield_generated k {},k) I) *
            log(&(tr_arith_fin_place_res_prime k v)) <=
            beal_wp_system_c P
              (beal_cone_env_atom si
                 (ring_carrier
                    (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v))))
              (beal_ns_tile k Y si t D (tr_arith_fin_place_res_prime k v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`] TR_ARITH_FIN_PLACE_RES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ &0 < &p /\ &0 < log(&p)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2; LOG_POS_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] BEAL_STAP_MOD_RING_CARD) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] BEAL_RESIDUE_MOD_O_CARD) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] BEAL_STAP_MOD_RING_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = ring_carrier (beal_stap_mod_ring (k:K ring) p)` THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((X:idx->bool) = {})` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[RING_CARRIER_NONEMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (beal_cone_env_carrier (beal_cone_env_atom si (X:idx->bool))) /\
    ~(beal_cone_env_carrier (beal_cone_env_atom si (X:idx->bool)) = {}) /\
    beal_wp_test (k:K ring) (beal_cone_env_atom si X)
      (beal_ns_tile k (Y:J->bool) si t D p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_ATOM; BEAL_NS_TILE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i:J. (t * beal_band_hi (D i)) / log(&p)`; `Y:J->bool`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `aa:real`) THEN
  ABBREV_TAC `kappa = max (&1) aa` THEN
  SUBGOAL_THEN
   `&0 < kappa /\
    !i:J. i IN Y ==> t * beal_band_hi (D i) <= kappa * log(&p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `P:beal_wp_system`; `beal_cone_env_atom si (X:idx->bool)`;
    `v:K->bool`; `kappa:real`; `beal_ns_tile (k:K ring) (Y:J->bool) si t D p`]
   BEAL_WP_SYSTEM_DOM) THEN
  ASM_REWRITE_TAC[BEAL_NS_TILE_PURE] THEN
  MATCH_MP_TAC(REAL_ARITH `c <= w ==> w <= cc ==> c <= cc`) THEN
  MP_TAC(SPEC_ALL BEAL_WP_SYSTEM_W_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at] th) THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
     [`beal_sm_uu (Z:beal_sm)`; lhand w; rand w] BEAL_ASYM_CONST_LE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC BEAL_ASYM_LE_TRANS `beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z.
    beal_cone_env_atom si (X:idx->bool)) (beal_pc_read_tap (beal_sm_series Z) (\z.
    beal_cone_env_atom si X) (beal_cone_up t) (\(z:beal_sm_iota) (x:idx). x))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`; `X:idx->bool`; `t:real`]
     BEAL_PC_READ_COST_TAP_ID_ATOM_UP) THEN
    ASM_SIMP_TAC[beal_asym_eq; BEAL_SM_SERIES_U; GSYM REAL_OF_NUM_POW; LIB_RLOG_POW;
      LIB_RLOG_POS; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  TRANS_TAC BEAL_ASYM_LE_TRANS `beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z.
    beal_cone_env_atom si (X:idx->bool)) (beal_wp_test_read (k:K ring) v kappa Z
    (beal_cone_env_atom si X) (beal_ns_tile k (Y:J->bool) si t D p))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM BEAL_SM_SERIES_U] THEN
    MATCH_MP_TAC BEAL_PC_READ_COST_MONO THEN
    ASM_SIMP_TAC[BEAL_PC_READ_TAP; BEAL_WP_TEST_READ; beal_pc_envs] THEN
    MP_TAC(SPEC_ALL BEAL_NS_TILE_LOWER_LAB) THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_SM_CONST_TEST_PRICE; beal_asym_eq]]);;

(* ------------------------------------------------------------------------- *)
(* Coverage of a signal through windows by a test.                           *)
(* ------------------------------------------------------------------------- *)

(* Coverage of the signal f through windows by the test tt, in one scaled    *)
(* model                                                                     *)
let beal_ns_has_windows = new_definition
 `beal_ns_has_windows (k:K ring) (v:K->bool) (kappa:real) (Z:beal_sm)
                      (A:beal_env) (Y:J->bool) (c:beal_cut)
                      (D:J->beal_band) (t:real) (f:idx->K)
                      (tt:beal_wp_test) <=>
    !W x. beal_pc_world_sees W (beal_wp_test_read k v kappa Z A tt) x
          ==> !sg i.
                 sg IN group_carrier
                         (galois_group (subfield_generated k {},k) I) /\
                 i IN Y
                 ==> beal_sm_realizes_profile k Z W c
                       (beal_band_up (D i) (&0) t)
                       (\z w. sg (f (x z w)))`;;

let BEAL_NS_SUM_TYPED = prove
 (`!(k:K ring) A c f (n:num).
        beal_cone_env_typed A (beal_cut_i c) f
        ==> beal_cone_env_typed
              (beal_cone_env_prod A
                 (beal_cone_env_atom (beal_cut_j c)
                    (ring_carrier (beal_stap_mod_ring k n))))
              (beal_cut_i c)
              (\x. ring_add k (f (ixfst x)) (beal_ns_play k n (ixsnd x)))`,
  ASM_SMT_TAC[beal_cone_env_typed; BEAL_CONE_ENV_REL_IN; BEAL_CONE_ENV_PROD;
    TR_BASIC_IN_IXPROD; BEAL_CONE_ENV_ATOM; BEAL_CUT_LE; TR_BASIC_IXPAIR]);;

(* The decoupling for taps: on the product of two environments A and B, a    *)
(* reading R of A together with the exact tap of the sum of f on A and g on  *)
(* B costs at least as much as a reading S of A and a reading U of B         *)
(* together, if a world that sees R at x and has the tap of f at x sees S at *)
(* x, and a world that sees R at x and has the tap of the sum at x and y     *)
(* sees U at y. The reading D of BEAL_PC_READ_COST_DECOUPLE is the tap of g. *)
let BEAL_NS_DECOUPLE_TAPS = prove
 (`!(L:beal_series) (k:K ring) A B c t f g R S U.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier B) /\ ~(beal_cone_env_carrier B = {}) /\
        (!x. x IN beal_cone_env_carrier A
             ==> f x IN ring_carrier (ring_of_integers k)) /\
        (!y. y IN beal_cone_env_carrier B
             ==> g y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed B (beal_cut_i c) g /\
        beal_cone_env_typed (beal_cone_env_prod A B) (beal_cut_i c)
          (\x. ring_add k (f (ixfst x)) (g (ixsnd x))) /\
        beal_pc_read L (\i. A) R /\ beal_pc_read L (\i. A) S /\
        beal_pc_read L (\i. B) U /\
        (!W x. (!i w. x i w IN beal_cone_env_carrier A) /\
               beal_pc_world_assigns L W (\i. A) x /\
               beal_pc_world_sees W R x /\
               beal_pc_world_has_tap_mod L k W c t 0 (\i w. f (x i w))
               ==> beal_pc_world_sees W S x) /\
        (!W x y. beal_pc_world L W /\
                 (!i w. x i w IN beal_cone_env_carrier A) /\
                 (!i w. y i w IN beal_cone_env_carrier B) /\
                 beal_pc_world_assigns L W (\i. B) y /\
                 beal_pc_world_sees W R x /\
                 beal_pc_world_has_tap_mod L k W c t 0
                   (\i w. ring_add k (f (x i w)) (g (y i w)))
                 ==> beal_pc_world_sees W U y)
        ==> beal_asym_le (FST L)
              (\i. beal_pc_read_cost L (\i. A) S i +
                   beal_pc_read_cost L (\i. B) U i)
              (beal_pc_read_cost L (\i. beal_cone_env_prod A B)
                 (beal_pc_read_sup
                    (beal_pc_read_left L (\i. A) (\i. B) R)
                    (beal_pc_read_tap_mod L k (beal_cone_env_prod A B) c t 0
                       (\x. ring_add k (f (ixfst x)) (g (ixsnd x))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. A:beal_env) /\ beal_pc_envs (\i:I. B:beal_env) /\
    (!x. x IN ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B)
         ==> ixfst x IN beal_cone_env_carrier A /\
             ixsnd x IN beal_cone_env_carrier B /\
             f (ixfst x) IN ring_carrier k /\ g (ixsnd x) IN ring_carrier k /\
             ring_add k (f (ixfst x)) (g (ixsnd x)) IN
             ring_carrier (ring_of_integers k)) /\
    beal_pc_read (L:beal_series) (\i. beal_cone_env_prod A B)
      (beal_pc_read_tap_mod L (k:K ring) (beal_cone_env_prod A B) c t 0
         (\x. ring_add k (f (ixfst x)) (g (ixsnd x))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_envs; TR_BASIC_IXPROD_FST_SND; BEAL_NS_RR_INT;
     BEAL_NS_RR_INT_IN; BEAL_PC_READ_TAP_MOD; BEAL_CONE_ENV_PROD;
     TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_COST_DECOUPLE THEN
  EXISTS_TAC `beal_pc_read_tap_mod (L:beal_series) (k:K ring) B c t 0 g` THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_LEFT; BEAL_PC_READ_TAP_MOD;
    BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MAP_FIRST (fun ws ->
    FIRST_ASSUM(fun rd -> MP_TAC(MATCH_MP
     (REWRITE_RULE[GSYM beal_pc_world_sees] BEAL_PC_READ_NORMAL)
     (CONJ rd ws)))) (CONJUNCTS th)) THEN
  REWRITE_TAC[IMP_CONJ; BEAL_CONE_ENV_PROD] THEN
  ASM_SIMP_TAC[beal_pc_val; BEAL_PC_WORLD_ASSIGNS_PROD;
               BEAL_PC_WORLD_SEES_LEFT; BEAL_PC_WORLD_SEES_RIGHT;
               BEAL_PC_WORLD_SEES_TAP_MOD; BEAL_PC_READ_TAP_MOD;
               TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
               BEAL_CONE_ENV_PROD] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [EXISTS_TAC `\(i:I) (w:beal_pc_samples). ixfst((x:beal_val) i w)` THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `k:K ring`; `W:beal_pc_world`; `c:beal_cut`; `t:real`;
      `0`;
      `\(i:I) (w:beal_pc_samples).
          ring_add (k:K ring) (f (ixfst((x:beal_val) i w))) (g (ixsnd(x i w)))`;
      `\(i:I) (w:beal_pc_samples). (g:idx->K) (ixsnd((x:beal_val) i w))`]
     BEAL_PC_WORLD_HAS_TAP_MOD_SUB) THEN
    ASM_SIMP_TAC[BEAL_FONT_WITT_RING1]]);;

let BEAL_NS_DECOUPLE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A (Y:J->bool) c D t f tt (n:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE Y /\ ~(n = 0) /\
        beal_wp_test k A tt /\
        (!x. x IN beal_cone_env_carrier A
             ==> f x IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        beal_ns_has_windows k v kappa Z A Y c D t f tt
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_pc_read_cost (beal_sm_series Z) (\z. A)
                     (beal_wp_test_read k v kappa Z A
                        (beal_wp_test_add tt
                           (beal_wp_test_tap (beal_wp_tap_mk A c f 0) t))) z +
                   beal_pc_read_cost (beal_sm_series Z)
                     (\z. beal_cone_env_atom (beal_cut_j c)
                            (ring_carrier (beal_stap_mod_ring k n)))
                     (beal_wp_test_read k v kappa Z
                        (beal_cone_env_atom (beal_cut_j c)
                           (ring_carrier (beal_stap_mod_ring k n)))
                        (beal_ns_tile k Y (beal_cut_j c) t D n)) z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_cone_env_prod A
                        (beal_cone_env_atom (beal_cut_j c)
                           (ring_carrier (beal_stap_mod_ring k n))))
                 (beal_pc_read_sup
                    (beal_pc_read_left (beal_sm_series Z) (\z. A)
                       (\z. beal_cone_env_atom (beal_cut_j c)
                              (ring_carrier (beal_stap_mod_ring k n)))
                       (beal_wp_test_read k v kappa Z A tt))
                    (beal_pc_read_tap_mod (beal_sm_series Z) k
                       (beal_cone_env_prod A
                          (beal_cone_env_atom (beal_cut_j c)
                             (ring_carrier (beal_stap_mod_ring k n))))
                       c t 0
                       (\x. ring_add k (f (ixfst x))
                                       (beal_ns_play k n (ixsnd x))))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ns_has_windows] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_COUNTABLY_INCOMPLETE) THEN
  REWRITE_TAC[GSYM BEAL_SM_SERIES_U] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `c:beal_cut`; `f:idx->K`; `0`]
    BEAL_WP_TAP_MK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_NS_DECOUPLE_TAPS THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; BEAL_STAP_MOD_RING_FINITE;
               RING_CARRIER_NONEMPTY; BEAL_NS_PLAY; BEAL_NS_SUM_TYPED;
               BEAL_WP_TEST_READ; BEAL_WP_TEST_ADD; BEAL_WP_TEST_TAP;
               BEAL_NS_TILE; ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_MONO; BEAL_CUT_LE; BEAL_CONE_ENV_TYPED_ATOM];
    ASM_SIMP_TAC[BEAL_WP_TEST_READ_ADD; BEAL_PC_WORLD_SEES_SUP;
      BEAL_WP_TEST_READ_TAP; BEAL_WP_TAP_SEES_READ; BEAL_WP_TAP_MK_CLAUSES;
      RESTRICTION; beal_pc_val];
    REWRITE_TAC[IMP_CONJ] THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_ASSIGNS_ATOM; BEAL_NS_SEES_TILE; beal_pc_val] THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_NS_RR_GAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_NS_REFOCUS THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`] THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
      `W:beal_sm_world`; `c:beal_cut`;
      `beal_band_up ((D:J->beal_band) i) (&0) t`;
      `\(z:beal_sm_iota) (w:beal_sm_samples).
          (sg:K->K) (ring_add k ((f:idx->K) (x z w))
                                (beal_ns_play k n (y z w)))`;
      `\(z:beal_sm_iota) (w:beal_sm_samples). (sg:K->K) ((f:idx->K) (x z w))`]
     BEAL_SM_REALIZES_PROFILE_SUB) THEN
    ASM_SIMP_TAC[BEAL_NS_RR_UP_CONJ] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[BEAL_FONT_WITT_RING1; BEAL_NS_RR_INT_IN; BEAL_NS_PLAY]]);;

(* ------------------------------------------------------------------------- *)
(* Adding a tap is cheap under window coverage.                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Helpers of the proof of BEAL_NS_INCREMENT: the bound variables of the     *)
(* families over the index type are renamed to one name, so that the costs   *)
(* of readings are the same atoms for the arithmetic tactic of asymptotic    *)
(* values; the tactic with the asymptotic assumptions.                       *)
(* ------------------------------------------------------------------------- *)

let beal_ns_tile_canon_conv ity =
  let z = mk_var("z",ity) in
  let rec conv tm =
    (match tm with
       Abs(v,b) ->
         (if type_of v = ity && not (v = z) && not (vfree_in z b)
          then ALPHA_CONV z else ALL_CONV) THENC ABS_CONV conv
     | Comb(_,_) -> COMB_CONV conv
     | _ -> ALL_CONV) tm in
  conv;;
let beal_ns_tile_asym_tac : tactic =
  W(fun (asl,w) ->
    let ity = fst(dest_fun_ty(type_of(lhand w))) in
    let cv = beal_ns_tile_canon_conv ity in
    let ok th = match concl th with
        Comb(Comb(Comb(Const("beal_asym_le",_),_),_),_) -> true
      | Comb(Comb(Comb(Const("beal_asym_eq",_),_),_),_) -> true
      | _ -> false in
    CONV_TAC cv THEN
    ASSUM_LIST(fun ths ->
      BEAL_ASYM_LINARITH_TAC(map (CONV_RULE cv) (filter ok ths))));;

(* The cost of a left reading together with the exact tap of a sum f + g on  *)
(* the product of two environments, when the tap alone is bounded by d over  *)
(* the empty reading: at most the cost of the reading on A plus d            *)
(* (BEAL_PC_READ_UB_SUP_LEFT, BEAL_PC_READ_UB_COST, BEAL_PC_READ_COST_LEFT). *)
let BEAL_NS_DECOUPLE_UB = prove
 (`!(L:beal_series) (k:K ring) A B c t f g R d.
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier B) /\ ~(beal_cone_env_carrier B = {}) /\
        (!x. x IN beal_cone_env_carrier A
             ==> f x IN ring_carrier (ring_of_integers k)) /\
        (!y. y IN beal_cone_env_carrier B
             ==> g y IN ring_carrier (ring_of_integers k)) /\
        beal_pc_read L (\i. A) R /\
        beal_pc_read_ub L (\i. beal_cone_env_prod A B)
          (beal_pc_read_tap_mod L k (beal_cone_env_prod A B) c t 0
             (\x. ring_add k (f (ixfst x)) (g (ixsnd x))))
          (beal_pc_read_bot L (\i. beal_cone_env_prod A B)) d
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_prod A B)
                 (beal_pc_read_sup
                    (beal_pc_read_left L (\i. A) (\i. B) R)
                    (beal_pc_read_tap_mod L k (beal_cone_env_prod A B) c t 0
                       (\x. ring_add k (f (ixfst x)) (g (ixsnd x))))))
              (\i. beal_pc_read_cost L (\i. A) R i + d i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. B:beal_env) /\
    beal_pc_envs (\i:I. beal_cone_env_prod A B) /\
    beal_pc_read (L:beal_series) (\i. beal_cone_env_prod A B)
      (beal_pc_read_tap_mod L (k:K ring) (beal_cone_env_prod A B) c t 0
         (\x. ring_add k (f (ixfst x)) (g (ixsnd x))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_envs; BEAL_CONE_ENV_PROD; TR_BASIC_FINITE_IXPROD;
     TR_BASIC_IXPROD_EQ_EMPTY; BEAL_PC_READ_TAP_MOD; TR_BASIC_IXPROD_FST_SND;
     BEAL_NS_RR_INT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `beal_pc_read_left (L:beal_series) (\i. A) (\i. B) R` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_SUP_LEFT)) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LEFT; BEAL_PC_READ_BOT; BEAL_PC_READ_SUP_BOT] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_COST)) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LEFT; BEAL_PC_READ_SUP] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. A:beal_env`; `\i:I. B:beal_env`; `R:beal_probe`]
   BEAL_PC_READ_COST_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_LINARITH_TAC[th1; th2])));;

let BEAL_NS_INCREMENT = prove
 (`!(k:K ring) P A c f t e.
        galois_extension (subfield_generated k {},k) I /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!x. x IN beal_cone_env_carrier A
             ==> f x IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        &0 <= t /\ &0 < e
        ==> ?R. !v. v IN tr_arith_fin_place k /\
                    tr_arith_fin_place_abv k v
                      (ring_of_int k (number_field_discriminant k)) = &1 /\
                    R <= log(&(tr_arith_fin_place_res_prime k v))
                    ==> !(Y:J->bool) D.
                           FINITE Y /\
                           beal_ns_covers (tr_arith_fin_place_res_prime k v)
                                          Y D
                           ==> !tt. beal_wp_test k A tt /\
                                    (!Z:beal_sm.
                                        beal_sm_scaled_model k
                                          (beal_wp_system_v0 P) (&0) Z
                                        ==> beal_ns_has_windows k
                                              (beal_wp_system_v0 P) (&0) Z
                                              A Y c D t f tt)
                                    ==> beal_wp_system_c P A
                                          (beal_wp_test_add tt
                                             (beal_wp_test_tap
                                                (beal_wp_tap_mk A c f 0) t)) <=
                                        beal_wp_system_c P A tt +
                                        e / log(&(tr_arith_fin_place_res_prime
                                                    k v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `A:beal_env`; `c:beal_cut`;
    `extension_degree (subfield_generated (k:K ring) {},k) I`;
    `@w. free_basis (integer_ring,ring_of_integers (k:K ring)) (ring_of_int k)
           (extension_degree (subfield_generated k {},k) I) w`;
    `t:real`; `f:idx->K`; `e:real`]
   (INST_TYPE [`:B`,`:A`; `:I#(B)beal_lm_iota`,`:I`] BEAL_PC_READ_TILE_UB)) THEN
  ASM_REWRITE_TAC[GSYM beal_ns_play] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_OF_INTEGERS_FREE) THEN
    DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `&N` THEN
  X_GEN_TAC `v:K->bool` THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `tt:beal_wp_test` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`] TR_ARITH_FIN_PLACE_RES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `P:beal_wp_system`; `v:K->bool`; `Y:J->bool`;
                 `beal_cut_j c`; `t:real`; `D:J->beal_band`]
    BEAL_NS_TILE_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ &0 < log(&p) /\ N <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      MP_TAC(SPEC `&p - &1` LOG_LE) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] BEAL_STAP_MOD_RING_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = ring_carrier (beal_stap_mod_ring (k:K ring) p)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~((X:idx->bool) = {})` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[RING_CARRIER_NONEMPTY]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
     can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "beal_ns_tile"))
         (concl th))) THEN
  MATCH_MP_TAC(REAL_ARITH
   `x + y <= z + (cap + ee) ==> cap <= y ==> x <= z + ee`) THEN
  SUBGOAL_THEN `beal_wp_tap (k:K ring) A (beal_wp_tap_mk A c f 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WP_TAP_MK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_wp_test (k:K ring) A
      (beal_wp_test_add tt (beal_wp_test_tap (beal_wp_tap_mk A c f 0) t)) /\
    FINITE (beal_cone_env_carrier
              (beal_cone_env_atom (beal_cut_j c) (X:idx->bool))) /\
    ~(beal_cone_env_carrier
        (beal_cone_env_atom (beal_cut_j c) (X:idx->bool)) = {}) /\
    beal_wp_test (k:K ring) (beal_cone_env_atom (beal_cut_j c) X)
      (beal_ns_tile k (Y:J->bool) (beal_cut_j c) t D p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_WP_TEST_TAP; BEAL_CONE_ENV_ATOM] THEN
    EXPAND_TAC "X" THEN REWRITE_TAC[BEAL_NS_TILE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WP_SYSTEM_C_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at] th) THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Z:beal_sm`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
     [`beal_sm_uu (Z:beal_sm)`; lhand w; rand w] BEAL_ASYM_CONST_LE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `lib_rlog(&p) = log(&p)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC LIB_RLOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (a,tm) -> MP_TAC(ISPECL
     [`k:K ring`; `beal_wp_system_v0 (P:beal_wp_system)`; `&0`; `Z:beal_sm`;
      a; tm] BEAL_SM_CONST_TEST_PRICE))
   [`A:beal_env`,
    `beal_wp_test_add tt (beal_wp_test_tap (beal_wp_tap_mk A c (f:idx->K) 0) t)`;
    `beal_cone_env_atom (beal_cut_j c) (X:idx->bool)`,
    `beal_ns_tile (k:K ring) (Y:J->bool) (beal_cut_j c) t D p`;
    `A:beal_env`,`tt:beal_wp_test`] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `beal_wp_system_v0 (P:beal_wp_system)`; `&0`; `Z:beal_sm`;
    `A:beal_env`; `Y:J->bool`; `c:beal_cut`; `D:J->beal_band`; `t:real`;
    `f:idx->K`; `tt:beal_wp_test`; `p:num`] BEAL_NS_DECOUPLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_sm_series (Z:beal_sm)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `beal_wp_test_read (k:K ring) (beal_wp_system_v0 P) (&0)
            (Z:beal_sm) A tt` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_NS_DECOUPLE_UB)) THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; BEAL_NS_PLAY; BEAL_WP_TEST_READ;
               BEAL_SM_SERIES_U] THEN
  DISCH_TAC THEN beal_ns_tile_asym_tac);;

type_invention_error := false;;
