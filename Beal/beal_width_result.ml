(* ========================================================================= *)
(* The result of the files Beal/beal_width_*.ml: the cold price of a pricing *)
(* system has the width API, given the Segre saturation of the matching cold *)
(* laboratories. The launch bound in one laboratory (the gate outputs of the *)
(* solo packet modulo the auxiliary place are the pure convolution           *)
(* coefficients), the reserve bound for the cold price, the claims           *)
(* beal_width_pricing for it, the slices of a packet on a product index (the *)
(* assembled environment, the markers and taps of the slices, the additivity *)
(* of the price), and the result BEAL_WIDTH_OF_SATURATED.                    *)
(*                                                                           *)
(*   beal_width_setup_solo k P      the solo packet: the packet of the one   *)
(*                                  leaf of the shape                        *)
(*   beal_width_setup_reshape P x   the two words of an assignment x of the  *)
(*                                  solo packet as a point of the Segre      *)
(*                                  environment                              *)
(*   beal_width_slices_assemble A J x                                        *)
(*                                  the assignment of a packet on ixprod A J *)
(*                                  from the assignments of its slices       *)
(* The theorems: BEAL_WIDTH_SETUP_RESHAPE_ISO, _LAUNCH_ROW, _LAUNCH,         *)
(* BEAL_WIDTH_RESERVE, BEAL_WIDTH_PRICING, BEAL_WIDTH_SLICES_ISO, _PROJ,     *)
(* _MARKERS, _TAPS, _PRICE, BEAL_WIDTH_OF_SATURATED.                         *)
(*                                                                           *)
(* The laws.                                                                 *)
(* - The width API and the claims of pricing are predicates on one price:    *)
(*   beal_width_api k c (Beal/beal_width_laws.ml) and beal_width_pricing k c *)
(*   (Beal/beal_width_gradient.ml). BEAL_WIDTH_PRICING and                   *)
(*   BEAL_WIDTH_OF_SATURATED conclude the predicates at the cold price       *)
(*   beal_wp_system_c C of a system.                                         *)
(* - The profile laws are used (Beal/beal_profile_existence.ml is needed     *)
(*   below): the statements have the typing only, and                        *)
(*   BEAL_WIDTH_PRICING takes the window laws of a scaled model from         *)
(*   BEAL_PROFILES_LAWS.                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A pricing system is C:beal_wp_system with the hypothesis                *)
(*   beal_wp_system (:B) (:I) k C (Beal/beal_window_price_system.ml; the     *)
(*   phantom types of the scaled models; it contains number_field k); its    *)
(*   cold price of a test t on an environment E is beal_wp_system_c C E t,   *)
(*   its base place is beal_wp_system_v0 C.                                  *)
(* - The saturation hypothesis of BEAL_WIDTH_PRICING and of                  *)
(*   BEAL_WIDTH_OF_SATURATED is !Z:beal_sm. beal_sm_scaled_model k           *)
(*   (beal_wp_system_v0 C) (&0) Z /\ beal_wp_test_price_same_taps k          *)
(*   (beal_sm_test_price k (beal_wp_system_v0 C) (&0) Z)                     *)
(*   (beal_wp_system_c C) ==> beal_segre_saturated (beal_sm_series Z), over  *)
(*   the scaled models of the phantom types B, I of the system: the          *)
(*   laboratories of its cold transfer. It is the conclusion of              *)
(*   BEAL_SEGRE_SATURATED (Beal/beal_segre.ml) at v = beal_wp_system_v0 C,   *)
(*   kappa = &0, which is how Beal/beal_calibration_calibrate.ml supplies    *)
(*   it.                                                                     *)
(* - In BEAL_WIDTH_SETUP_LAUNCH the laboratory is Z:beal_sm with             *)
(*   beal_sm_scaled_model k v (&0) Z; costs are sequences up to              *)
(*   beal_asym_eq (beal_sm_uu Z).                                            *)
(* - The index set of the solo packet is {ixunit}, the set of the one code   *)
(*   ixunit; the solo packet has the one leaf of the shape; the unit matrix  *)
(*   is the term \a a'. if a = a' then ring_1 O else ring_0 O of             *)
(*   Beal/beal_width_laws.ml (O = ring_of_integers k), and its row at ixunit *)
(*   the function \a'. if ixunit = a' then ring_1 O else ring_0 O.           *)
(* - beal_width_setup_reshape P x is the code in the Segre environment of    *)
(*   the function (b,j) |-> the j-th letter of the b-th word of x:           *)
(*   beal_segre_enc d of \u. beal_width_word d (beal_packet_letter {ixunit}  *)
(*   x ixunit (FST u)) (SND u), d the length of the shape; the convolution   *)
(*   coefficient n on the reshaped words is beal_segre_coeff of              *)
(*   beal_segre_dec d (beal_width_setup_reshape P x) at n. The bijectivity   *)
(*   of the map is inside beal_cone_env_is_iso.                              *)
(* - Slices: P is a packet on ixprod A J (J the index set of the slices, a   *)
(*   finite set of idx); the product of the environments of the slices is    *)
(*   beal_cone_env_pi J (\j. beal_packet_env A (beal_packet_slice P j)),     *)
(*   beal_width_slices_assemble A J x is the assignment with the letters     *)
(*   beal_packet_letter A (ixapp J x (ixsnd c)) (ixfst c) b at c in ixprod A *)
(*   J, the projection to the slice j is \x. ixapp J x j; the pullback of a  *)
(*   test t along f is beal_wp_test_pull E f t (the locality of f is not an  *)
(*   argument); sums of tests over J are beal_wp_test_sum k E J; the         *)
(*   Kronecker product of B with the unit matrix is the term of              *)
(*   Beal/beal_width_laws.ml. Equality of tests is HOL equality.             *)
(* - Arithmetic in O_K is written in ring_of_integers k; the degree of K     *)
(*   over Q is extension_degree (subfield_generated k {},k) I; the logarithm *)
(*   of m is log(&m) under ~(m = 0).                                         *)
(* - The statements about a packet P on a product index have its validity    *)
(*   beal_packet k q (ixprod A J) P, also BEAL_WIDTH_SLICES_ISO and _PROJ,   *)
(*   which do not have number_field k; BEAL_WIDTH_SLICES_TAPS has field k    *)
(*   only.                                                                   *)
(* - BEAL_WIDTH_SETUP_LAUNCH_ROW has the typing of x and                     *)
(*   n < beal_width_setup_q P.                                               *)
(* Further statements: BEAL_WIDTH_SLICES_ADD (the pullback equation of       *)
(* BEAL_WIDTH_SLICES_PRICE is additive in the test);                         *)
(* BEAL_WIDTH_SETUP_SOLO_CLAUSES, BEAL_WIDTH_SETUP_SOLO (the solo packet is  *)
(* a packet on the index set {ixunit}), BEAL_WIDTH_SETUP_RESHAPE             *)
(* (beal_width_setup_reshape P maps the assignments of the solo packet into  *)
(* the carrier of the Segre environment), BEAL_WIDTH_SLICES_ASSEMBLE         *)
(* (beal_width_slices_assemble A J maps the tuples of assignments of the     *)
(* slices to assignments of the packet).                                     *)
(* Inputs: Beal/beal_width_laws.ml (beal_width_api, beal_packet_slice);      *)
(* Beal/beal_window_price_system.ml (the system); Beal/beal_segre_laws.ml    *)
(* (beal_segre_saturated, the Segre environment);                            *)
(* Beal/beal_profile_rules.ml; Beal/beal_width_step.ml                       *)
(* (BEAL_WIDTH_RUN_STEP); Beal/beal_width_reduction.ml                       *)
(* (BEAL_WIDTH_PRICING_EVENTUAL); Beal/beal_packet_sees.ml                   *)
(* (BEAL_PACKET_SEES_TAPS); Beal/beal_window_price_price.ml                  *)
(* (BEAL_WP_TEST_PRICE_AT_COST_LE_OF_UB, _COST_ISO, _COST_PI: the laws of    *)
(* a price with beal_wp_test_price_at); Beal/beal_segre_read.ml              *)
(* (BEAL_SEGRE_SEES_OUTPUTS); Beal/beal_probe_calculus_residue_bound.ml      *)
(* (BEAL_PC_READ_TAP_MOD_GROW); the profile laws (the needs line of          *)
(* Beal/beal_profile_existence.ml).                                          *)
(* Used in Beal/beal_calibration_calibrate.ml: BEAL_WIDTH_OF_SATURATED with  *)
(* BEAL_SEGRE_SATURATED as its saturation hypothesis is the width API of     *)
(* the tree calibration.                                                     *)
(* Lemmas (BEAL_WIDTH_RESULT_...): the letters, signals, outputs and rows    *)
(* of an assembled assignment are those of the slices                        *)
(* (BEAL_WIDTH_RESULT_ASSEMBLE_LETTER, _ASSEMBLE_SIG, _ASSEMBLE_OUT,         *)
(* _ASSEMBLE_ROW, _SLICES_CARRIER); sums over a product index with the       *)
(* slices outermost (_NSUM_IXPROD, _TEST_SUM_IXPROD); the pullback of a      *)
(* double sum of tests (_PULL_SUM2), of a marker window and of a row tap     *)
(* along beal_width_slices_assemble A J (_PULL_MARKER_WIN, _PULL_ROW_TAP);   *)
(* the reading of the taps of a packet as a finite sup of sector taps        *)
(* (_READ_TAPS) and the cost of raising their heights (_ROW_GROW,            *)
(* _TAPS_GROW).                                                              *)
(* Proofs. That beal_width_setup_reshape P and beal_width_slices_assemble    *)
(* A J are bijections is proved from the laws of the codes;                  *)
(* BEAL_WIDTH_SLICES_MARKERS and BEAL_WIDTH_SLICES_TAPS are proved with the  *)
(* lemmas above.                                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_laws.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_segre_laws.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_width_step.ml";;
needs "Beal/beal_width_reduction.ml";;
needs "Beal/beal_packet_sees.ml";;
needs "Beal/beal_window_price_price.ml";;
needs "Beal/beal_segre_read.ml";;
needs "Beal/beal_probe_calculus_residue_bound.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The launch.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The solo packet: the packet of the one leaf of the shape *)
let beal_width_setup_solo = new_definition
 `beal_width_setup_solo (k:K ring) (P:beal_width_setup) =
    beal_width_setup_packet k P
      (\a. beal_width_shape_leaf k (beal_width_setup_aux P)
                                 (beal_width_setup_s P))`;;

(* The angle, the stage and the leaves of the solo packet *)
let BEAL_WIDTH_SETUP_SOLO_CLAUSES = prove
 (`!(k:K ring) P.
        beal_packet_angle (beal_width_setup_solo k P) =
        beal_width_setup_angle P /\
        beal_packet_stage (beal_width_setup_solo k P) =
        beal_width_setup_stage k P /\
        (!a. beal_packet_leaf (beal_width_setup_solo k P) a =
             beal_width_shape_leaf k (beal_width_setup_aux P)
                                   (beal_width_setup_s P))`,
  REWRITE_TAC[beal_width_setup_solo; beal_width_setup_packet;
              BEAL_PACKET_CLAUSES]);;

(* The solo packet is a packet on the index set {ixunit} *)
let BEAL_WIDTH_SETUP_SOLO = prove
 (`!(k:K ring) D P.
        number_field k /\ beal_width_setup k D P
        ==> beal_packet k (beal_width_setup_q P) {ixunit}
                        (beal_width_setup_solo k P)`,
  ASM_SMT_TAC[beal_width_setup_solo; BEAL_WIDTH_SETUP_PACKET; BEAL_WIDTH_SHAPE_LEAF;
    BEAL_WIDTH_SETUP_AUX; BEAL_WIDTH_SETUP_SHAPE]);;

(* The two words of an assignment of the solo packet as a point of the       *)
(* Segre environment                                                         *)
let beal_width_setup_reshape = new_definition
 `beal_width_setup_reshape (P:beal_width_setup) (x:idx) =
    beal_segre_enc (beal_width_shape_d (beal_width_setup_s P))
      (\u. beal_width_word (beal_width_shape_d (beal_width_setup_s P))
             (beal_packet_letter {ixunit} x ixunit (FST u)) (SND u))`;;

(* The typing of beal_width_setup_reshape *)
let BEAL_WIDTH_SETUP_RESHAPE = prove
 (`!(k:K ring) D P x.
        number_field k /\ beal_width_setup k D P /\
        x IN beal_packet_assign {ixunit} (beal_width_setup_solo k P)
        ==> beal_width_setup_reshape P x IN
            beal_cone_env_carrier
              (beal_segre_env (beal_width_setup_angle P)
                 (beal_width_shape_d (beal_width_setup_s P))
                 (ring_carrier (beal_width_res k (beal_width_setup_aux P))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_SEGRE_ENV_CARRIER; beal_width_setup_reshape;
              BEAL_SEGRE_ENC_IN] THEN
  ASM_SMT_TAC[BEAL_WIDTH_WORD; BEAL_PACKET_LETTER; FINITE_SING;
    BEAL_WIDTH_SETUP_SOLO_CLAUSES; BEAL_WIDTH_SHAPE_LEAF_CLAUSES]);;

let BEAL_WIDTH_SETUP_RESHAPE_ISO = prove
 (`!(k:K ring) D P.
        number_field k /\ beal_width_setup k D P
        ==> beal_cone_env_is_iso
              (beal_packet_env {ixunit} (beal_width_setup_solo k P))
              (beal_segre_env (beal_width_setup_angle P)
                 (beal_width_shape_d (beal_width_setup_s P))
                 (ring_carrier (beal_width_res k (beal_width_setup_aux P))))
              (beal_width_setup_reshape P)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[beal_cone_env_is_iso; BEAL_PACKET_ENV_CARRIER; FINITE_SING;
    BEAL_SEGRE_ENV_CARRIER] THEN
  SUBGOAL_THEN
   `!x. x IN beal_packet_assign {ixunit} (beal_width_setup_solo (k:K ring) P)
        ==> beal_width_setup_reshape P x IN
            ixpi (ixprod (ixnums 2)
                    (ixnums (beal_width_shape_d (beal_width_setup_s P))))
                 (\c. ring_carrier
                        (beal_width_res k (beal_width_setup_aux P)))`
  (LABEL_TAC "typ") THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SETUP_RESHAPE; BEAL_SEGRE_ENV_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = beal_width_shape_d (beal_width_setup_s (P:beal_width_setup))` THEN
  ABBREV_TAC
   `X = ring_carrier (beal_width_res (k:K ring) (beal_width_setup_aux P))` THEN
  SUBGOAL_THEN
   `!x b. x IN beal_packet_assign {ixunit} (beal_width_setup_solo (k:K ring) P)
          ==> beal_packet_letter {ixunit} x ixunit b IN beal_width_words d X`
  (LABEL_TAC "let") THENL
   [ASM_SMT_TAC[BEAL_PACKET_LETTER; FINITE_SING; BEAL_WIDTH_SETUP_SOLO_CLAUSES;
     BEAL_WIDTH_SHAPE_LEAF_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x b (i:num).
        i < d
        ==> beal_segre_dec d
              (beal_width_setup_reshape (P:beal_width_setup) x) (b,i) =
            beal_width_word d (beal_packet_letter {ixunit} x ixunit b) i`
  (LABEL_TAC "dec") THENL
   [ASM_SMT_TAC[beal_width_setup_reshape; BEAL_SEGRE_DEC_ENC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y b.
        x IN beal_packet_assign {ixunit} (beal_width_setup_solo (k:K ring) P) /\
        y IN beal_packet_assign {ixunit} (beal_width_setup_solo k P)
        ==> (beal_packet_letter {ixunit} x ixunit b =
             beal_packet_letter {ixunit} y ixunit b <=>
             !i:num. i < d
                     ==> beal_segre_dec d (beal_width_setup_reshape P x) (b,i) =
                         beal_segre_dec d (beal_width_setup_reshape P y) (b,i))`
  (LABEL_TAC "key") THENL
   [ASM_SMT_TAC[BEAL_WIDTH_WORD_EXT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ a /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[BEAL_PACKET_ASSIGN_EXT; FINITE_SING];
      X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
      EXISTS_TAC
       `beal_packet_assign_mk {ixunit}
          (\(a:idx) b. beal_width_word_mk d (\j. beal_segre_dec d y (b,j)))` THEN
      ASM_SIMP_TAC[BEAL_PACKET_ASSIGN_MK; FINITE_SING;
        BEAL_WIDTH_SETUP_SOLO_CLAUSES; BEAL_WIDTH_SHAPE_LEAF_CLAUSES;
        BEAL_WIDTH_WORD_MK; BEAL_SEGRE_DEC_IN] THEN
      MATCH_MP_TAC BEAL_SEGRE_DEC_EXT THEN
      MAP_EVERY EXISTS_TAC [`d:num`; `X:idx->bool`] THEN
      ASM_SMT_TAC[BEAL_PACKET_LETTER_MK; FINITE_SING; BEAL_WIDTH_WORD_WORD_MK;
        BEAL_PACKET_ASSIGN_MK; BEAL_WIDTH_SETUP_SOLO_CLAUSES;
        BEAL_WIDTH_SHAPE_LEAF_CLAUSES; BEAL_WIDTH_WORD_MK; BEAL_SEGRE_DEC_IN]];
    ASM_SMT_TAC[BEAL_PACKET_ENV_REL; FINITE_SING; BEAL_SEGRE_ENV_REL;
      BEAL_WIDTH_SETUP_SOLO_CLAUSES]]);;

(* At launch the gate outputs modulo the auxiliary place are the pure        *)
(* convolution coefficients on the reshaped words                            *)
let BEAL_WIDTH_SETUP_LAUNCH_ROW = prove
 (`!(k:K ring) D P (n:num) x.
        number_field k /\ beal_width_setup k D P /\
        n < beal_width_setup_q P /\
        x IN beal_packet_assign {ixunit} (beal_width_setup_solo k P)
        ==> beal_width_res_red k (beal_width_setup_aux P)
              (beal_packet_row k (beal_width_setup_q P) {ixunit}
                 (beal_width_setup_solo k P)
                 (\a'. if ixunit = a' then ring_1 (ring_of_integers k)
                       else ring_0 (ring_of_integers k))
                 n x) =
            beal_segre_coeff (beal_width_res k (beal_width_setup_aux P))
              (beal_width_shape_d (beal_width_setup_s P))
              (beal_segre_dec (beal_width_shape_d (beal_width_setup_s P))
                              (beal_width_setup_reshape P x))
              n`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[beal_packet_row; RING_SUM_SING; BEAL_PACKET_OUT; RING_MUL_LID] THEN
  REWRITE_TAC[beal_packet_out; BEAL_WIDTH_SETUP_SOLO_CLAUSES;
              BEAL_WIDTH_SHAPE_LEAF_CLAUSES] THEN
  ABBREV_TAC `d = beal_width_shape_d (beal_width_setup_s (P:beal_width_setup))` THEN
  SUBGOAL_THEN
   `!b. beal_packet_letter {ixunit} x ixunit b IN
        beal_width_words d
          (ring_carrier (beal_width_res (k:K ring) (beal_width_setup_aux P)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_LETTER; FINITE_SING; BEAL_WIDTH_SETUP_SOLO_CLAUSES;
     BEAL_WIDTH_SHAPE_LEAF_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `P:beal_width_setup`;
    `\u:bool#num. beal_width_word d
                    (beal_packet_letter {ixunit} x ixunit (FST u)) (SND u)`;
    `n:num`] BEAL_WIDTH_SETUP_LAUNCH_RED) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_WORD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. beal_width_word_mk d
          (\i. beal_width_word d (beal_packet_letter {ixunit} x ixunit b) i) =
        beal_packet_letter {ixunit} x ixunit b`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_WIDTH_WORD_EXT THEN
    ASM_SMT_TAC[BEAL_WIDTH_WORD_MK; BEAL_WIDTH_WORD; BEAL_WIDTH_WORD_WORD_MK];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SEGRE_COEFF_CONGR; beal_width_setup_reshape;
    BEAL_SEGRE_DEC_ENC]);;

let BEAL_WIDTH_SETUP_LAUNCH = prove
 (`!(k:K ring) v (Z:beal_sm) D P t.
        beal_sm_scaled_model k v (&0) Z /\ beal_width_setup k D P /\
        beal_segre_saturated (beal_sm_series Z) /\ &0 <= t
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_width_seg (beal_width_setup_angle P)
                     (beal_width_shape_d (beal_width_setup_s P)) t
                     (log(&(CARD(ring_carrier
                              (beal_width_res k
                                 (beal_width_setup_aux P)))))))
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_packet_env {ixunit} (beal_width_setup_solo k P))
                 (beal_wp_test_read k v (&0) Z
                    (beal_packet_env {ixunit} (beal_width_setup_solo k P))
                    (beal_packet_taps k (beal_width_setup_q P) {ixunit}
                       (beal_width_setup_solo k P)
                       (\a a'. if a = a' then ring_1 (ring_of_integers k)
                               else ring_0 (ring_of_integers k))
                       (\a. t) 0)))`,
  let serv = `beal_sm_series (Z:beal_sm)`
  and wv = `W:beal_sm_world`
  and xv = `x:beal_sm_value`
  and gv = `beal_width_setup_angle (P:beal_width_setup)`
  and dv = `beal_width_shape_d (beal_width_setup_s (P:beal_width_setup))`
  and ffv = `beal_width_res (k:K ring) (beal_width_setup_aux P)`
  and av = `\z:beal_sm_iota.
              beal_segre_env (beal_width_setup_angle (P:beal_width_setup))
                (beal_width_shape_d (beal_width_setup_s P))
                (ring_carrier (beal_width_res (k:K ring)
                                 (beal_width_setup_aux P)))`
  and bv = `\z:beal_sm_iota.
              beal_packet_env {ixunit} (beal_width_setup_solo (k:K ring) P)`
  and rv = `beal_segre_taps (beal_sm_series (Z:beal_sm))
              (beal_width_setup_angle (P:beal_width_setup))
              (beal_width_shape_d (beal_width_setup_s P))
              (beal_width_res (k:K ring) (beal_width_setup_aux P)) t`
  and fv = `\z:beal_sm_iota. beal_width_setup_reshape (P:beal_width_setup)`
  and trv = `beal_wp_test_read (k:K ring) v (&0) (Z:beal_sm)
              (beal_packet_env {ixunit} (beal_width_setup_solo k P))
              (beal_packet_taps k (beal_width_setup_q P) {ixunit}
                 (beal_width_setup_solo k P)
                 (\a a'. if a = a' then ring_1 (ring_of_integers k)
                         else ring_0 (ring_of_integers k))
                 (\a. t) 0)`
  and gpv = `\z:beal_sm_iota.
               ring_additive_group
                 (beal_width_res (k:K ring) (beal_width_setup_aux P))`
  and maskv = `beal_pc_probe_mask (beal_sm_series (Z:beal_sm))
                 (beal_angle_all (beal_width_setup_angle (P:beal_width_setup)))
                 (\z:beal_sm_iota.
                    ring_additive_group
                      (beal_width_res (k:K ring) (beal_width_setup_aux P)))
                 (beal_angle_mid (beal_width_setup_angle P)) (vec 0)
                 (beal_cone_up t)` in
  let cmv = list_mk_icomb "beal_pc_read_comap" [serv; av; bv; rv; fv] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_AUX) THEN
  SUBGOAL_THEN
   `!j:num. j < 2 * beal_width_shape_d
                     (beal_width_setup_s (P:beal_width_setup)) - 1
            ==> j < beal_width_setup_q P`
  (LABEL_TAC "len") THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SHAPE_LEN; BEAL_WIDTH_SETUP_SHAPE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_width_setup_aux (P:beal_width_setup)`]
    BEAL_WIDTH_RES_FIELD) THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_width_setup_aux (P:beal_width_setup)`]
    BEAL_WIDTH_RES_FINITE) THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_width_setup_aux (P:beal_width_setup)`]
    BEAL_WIDTH_RES_RED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_SOLO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_RESHAPE_ISO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_ENV_IS_ISO_LOCAL) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cone_env_is_iso]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT1 o
              REWRITE_RULE[BIJ; INJ]) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `beal_width_setup_q (P:beal_width_setup)`; `{ixunit}`;
    `beal_width_setup_solo (k:K ring) P`] BEAL_PACKET_ENV_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_SING] THEN STRIP_TAC THEN
  SUBGOAL_THEN (mk_comb(`beal_pc_groups:(beal_sm_iota->(idx)group)->bool`,gpv))
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
                    ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [serv; gv; dv; ffv; `t:real`] BEAL_SEGRE_TAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_comb(`beal_pc_envs:(beal_sm_iota->beal_env)->bool`,bv))
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  MP_TAC(ISPECL [serv; av; bv; rv; fv] BEAL_PC_READ_COMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `&0`; `Z:beal_sm`;
    `beal_packet_env {ixunit} (beal_width_setup_solo (k:K ring) P)`;
    `beal_packet_taps (k:K ring) (beal_width_setup_q P) {ixunit}
       (beal_width_setup_solo k P)
       (\a a'. if a = a' then ring_1 (ring_of_integers k)
               else ring_0 (ring_of_integers k))
       (\a. t) 0`] BEAL_WP_TEST_READ) THEN
  ASM_REWRITE_TAC[BEAL_PACKET_TAPS] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [gv; dv; ffv; `t:real`] o
    GEN_REWRITE_RULE I [beal_segre_saturated]) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U; GSYM REAL_MUL_ASSOC] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_LE_TRANS THEN
  EXISTS_TAC (list_mk_icomb "beal_pc_read_cost" [serv; av; rv]) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[beal_width_seg]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_LE_TRANS THEN
  EXISTS_TAC (list_mk_icomb "beal_pc_read_cost" [serv; bv; cmv]) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_COST_COMAP; BEAL_SM_SERIES_U; ALWAYS_EVENTUALLY;
     BEAL_ASYM_LE_ANTISYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [serv; bv; cmv; trv] BEAL_PC_READ_COST_MONO) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [serv; bv; trv; wv; xv] BEAL_PC_READ_NORMAL) THEN
  ASM_SIMP_TAC[GSYM beal_pc_world_sees; BEAL_PACKET_ENV_CARRIER; FINITE_SING] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `&0`; `Z:beal_sm`; wv;
    `beal_width_setup_q (P:beal_width_setup)`; `{ixunit}`;
    `beal_width_setup_solo (k:K ring) P`; xv;
    `\(a:idx) (a':idx). if a = a' then ring_1 (ring_of_integers (k:K ring))
                        else ring_0 (ring_of_integers k)`;
    `\a:idx. (t:real)`; `0`] BEAL_PACKET_SEES_TAPS) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; BEAL_WIDTH_SETUP_SOLO_CLAUSES] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [serv; wv; bv; av; rv; fv; xv] BEAL_PC_WORLD_SEES_COMAP) THEN
  ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER; FINITE_SING] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_segre_taps] THEN
  MP_TAC(ISPECL
   [serv; wv; gv; dv;
    `\z:beal_sm_iota. beal_width_res (k:K ring) (beal_width_setup_aux P)`;
    maskv;
    `\(i:beal_sm_iota) (w:beal_sm_samples).
        beal_width_setup_reshape (P:beal_width_setup)
          ((x:beal_sm_value) i w)`] BEAL_SEGRE_SEES_OUTPUTS) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_MASK] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_segre_vector; beal_pc_val; BEAL_WIDTH_SETUP_RESHAPE;
     BEAL_SEGRE_ENV_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_ASSIGNS_MAP; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ixunit`; `j:num`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [serv; `k:K ring`; wv; mk_comb(`beal_angle_cut`,gv); `t:real`;
    `\(z:beal_sm_iota) (om:beal_sm_samples).
        beal_packet_row (k:K ring) (beal_width_setup_q P) {ixunit}
          (beal_width_setup_solo k P)
          (\a'. if ixunit = a' then ring_1 (ring_of_integers k)
                else ring_0 (ring_of_integers k))
          j ((x:beal_sm_value) z om)`;
    gpv;
    `\z:beal_sm_iota.
        beal_width_res_red (k:K ring) (beal_width_setup_aux P)`]
    BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT) THEN
  ASM_REWRITE_TAC[BEAL_ANGLE_CUT_I; BEAL_ANGLE_CUT_J] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP];
    DISCH_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [serv; mk_comb(`beal_angle_all`,gv); gpv;
    `\(i:beal_sm_iota) (w:beal_sm_samples).
        beal_width_res_red (k:K ring) (beal_width_setup_aux P)
          (beal_packet_row k (beal_width_setup_q P) {ixunit}
             (beal_width_setup_solo k P)
             (\a'. if ixunit = a' then ring_1 (ring_of_integers k)
                   else ring_0 (ring_of_integers k))
             j ((x:beal_sm_value) i w))`] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_MASK; BEAL_SEGRE_PROD_COEFF;
    RING_ADDITIVE_GROUP; ALWAYS_EVENTUALLY; beal_segre_prod_coeff;
      BEAL_WIDTH_SETUP_LAUNCH_ROW; beal_pc_val]);;

(* ------------------------------------------------------------------------- *)
(* Reserve and pricing.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The reading of the taps of a packet as a finite sup of sector taps *)
let BEAL_WIDTH_RESULT_READ_TAPS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A P B hh (m:num).
        beal_sm_scaled_model k v kappa Z /\ FINITE A /\ beal_packet k q A P
        ==> beal_wp_test_read k v kappa Z (beal_packet_env A P)
              (beal_packet_taps k q A P B hh m) =
            beal_pc_read_fsup (beal_sm_series Z) (\z. beal_packet_env A P) A
              (\a. beal_pc_read_fsup (beal_sm_series Z)
                     (\z. beal_packet_env A P) {i | i < q}
                     (\i. beal_pc_read_tap_mod (beal_sm_series Z) k
                            (beal_packet_env A P)
                            (beal_angle_cut (beal_packet_angle P)) (hh a) m
                            (RESTRICTION
                               (beal_cone_env_carrier (beal_packet_env A P))
                               (beal_packet_row k q A P (B a) i))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_packet_taps; BEAL_WP_TEST_READ_SUM; BEAL_PACKET_TAP] THEN
  ASM_SIMP_TAC[beal_packet_tap; BEAL_WP_TEST_READ_SUM;
    FINITE_NUMSEG_LT; BEAL_WP_TEST_TAP; BEAL_PACKET_ROW_TAP; BEAL_WP_TEST_READ_TAP;
    beal_wp_tap_read; BEAL_PACKET_ROW_TAP_CLAUSES; BEAL_PACKET_ENV_FINITE]);;
(* One row tap modulo m: the typing of its reading and the cost of raising   *)
(* its height (BEAL_PC_READ_TAP_MOD_GROW at BEAL_PACKET_TYPED_ROW)           *)
let BEAL_WIDTH_RESULT_ROW_GROW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A P u (i:num) a b (m:num).
        beal_sm_scaled_model k v kappa Z /\ FINITE A /\ beal_packet k q A P /\
        a <= b /\ ~(m = 0)
        ==> beal_pc_read (beal_sm_series Z) (\z. beal_packet_env A P)
              (beal_pc_read_tap_mod (beal_sm_series Z) k (beal_packet_env A P)
                 (beal_angle_cut (beal_packet_angle P)) b m
                 (RESTRICTION (beal_cone_env_carrier (beal_packet_env A P))
                              (beal_packet_row k q A P u i))) /\
            beal_pc_read (beal_sm_series Z) (\z. beal_packet_env A P)
              (beal_pc_read_tap_mod (beal_sm_series Z) k (beal_packet_env A P)
                 (beal_angle_cut (beal_packet_angle P)) a m
                 (RESTRICTION (beal_cone_env_carrier (beal_packet_env A P))
                              (beal_packet_row k q A P u i))) /\
            beal_pc_read_ub (beal_sm_series Z) (\z. beal_packet_env A P)
              (beal_pc_read_tap_mod (beal_sm_series Z) k (beal_packet_env A P)
                 (beal_angle_cut (beal_packet_angle P)) b m
                 (RESTRICTION (beal_cone_env_carrier (beal_packet_env A P))
                              (beal_packet_row k q A P u i)))
              (beal_pc_read_tap_mod (beal_sm_series Z) k (beal_packet_env A P)
                 (beal_angle_cut (beal_packet_angle P)) a m
                 (RESTRICTION (beal_cone_env_carrier (beal_packet_env A P))
                              (beal_packet_row k q A P u i)))
              (\z. beal_angle_omega (beal_packet_angle P) * (b - a) *
                   (&(extension_degree (subfield_generated k {},k) I) *
                    log (&m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_TAP_MOD THEN ASM_SIMP_TAC[RESTRICTION;
      BEAL_PACKET_ROW; BEAL_PACKET_ENV_FINITE];
    MATCH_MP_TAC BEAL_PC_READ_TAP_MOD THEN ASM_SIMP_TAC[RESTRICTION;
      BEAL_PACKET_ROW; BEAL_PACKET_ENV_FINITE];
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `k:K ring`;
      `beal_packet_env A (P:beal_packet)`;
      `beal_angle_cut (beal_packet_angle (P:beal_packet))`;
      `RESTRICTION (beal_cone_env_carrier (beal_packet_env A (P:beal_packet)))
                   (beal_packet_row (k:K ring) q A P u i)`;
      `a:real`; `b:real`; `m:num`] BEAL_PC_READ_TAP_MOD_GROW) THEN
    ASM_SIMP_TAC[BEAL_WP_ENV_TYPED_RESTRICTION; BEAL_ANGLE_CUT_I; BEAL_ANGLE_CUT_J;
      BEAL_ANGLE_MASS_MID; LIB_RLOG_NUM; RESTRICTION; BEAL_PACKET_ROW;
      BEAL_PACKET_ENV_FINITE; BEAL_PACKET_TYPED_ROW]]);;

(* The cost of raising all the taps of a packet modulo m to the height H     *)
(* (for BEAL_WIDTH_RESERVE)                                                  *)
let BEAL_WIDTH_RESULT_TAPS_GROW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A P B h H (m:num).
        beal_sm_scaled_model k v kappa Z /\ FINITE A /\ beal_packet k q A P /\
        (!a. a IN A ==> h a <= H) /\ ~(m = 0)
        ==> beal_pc_read_ub (beal_sm_series Z) (\z. beal_packet_env A P)
              (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                 (beal_packet_taps k q A P B (\a. H) m))
              (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                 (beal_packet_taps k q A P B h m))
              (\z. beal_angle_omega (beal_packet_angle P) * &q *
                   sum A (\a. (H - h a) *
                              (&(extension_degree (subfield_generated k {},k) I) *
                               log (&m))))`,
  let serv = `beal_sm_series (Z:beal_sm)`
  and aav = `\z:beal_sm_iota. beal_packet_env A (P:beal_packet)` in
  let tapmod hv =
    list_mk_comb(`beal_pc_read_tap_mod:
       (beal_sm_iota)net#(beal_sm_iota->beal_pmb)->K ring->beal_env->beal_cut->
       real->num->(idx->K)->beal_sm_world->
       beal_sm_value->bool`,
     [serv; `k:K ring`; `beal_packet_env A (P:beal_packet)`;
      `beal_angle_cut (beal_packet_angle (P:beal_packet))`; hv; `m:num`;
      `RESTRICTION (beal_cone_env_carrier (beal_packet_env A (P:beal_packet)))
                   (beal_packet_row (k:K ring) q A P (B (a:idx)) i)`]) in
  let inner hv =
    list_mk_icomb "beal_pc_read_fsup"
     [serv; aav; `{i:num | i < q}`; mk_abs(`i:num`,tapmod hv)] in
  let einb = `\z:beal_sm_iota.
                beal_angle_omega (beal_packet_angle (P:beal_packet)) *
                (H - h (a:idx)) *
                (&(extension_degree (subfield_generated (k:K ring) {},k) I) *
                 log (&m))` in
  let ein = mk_abs(`i:num`,einb) in
  let eout = `\(a:idx) (z:beal_sm_iota).
                sum {i:num | i < q}
                 (\i. beal_angle_omega (beal_packet_angle (P:beal_packet)) *
                      (H - h a) *
                      (&(extension_degree (subfield_generated (k:K ring) {},k) I) *
                       log (&m)))` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN (mk_comb(`beal_pc_envs:(beal_sm_iota->beal_env)->bool`,aav))
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pc_envs; BEAL_PACKET_ENV_FINITE]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RESULT_READ_TAPS] THEN
  SUBGOAL_THEN
   `(\z:beal_sm_iota.
        beal_angle_omega (beal_packet_angle (P:beal_packet)) * &q *
        sum (A:idx->bool)
            (\a. (H - h a) *
                 (&(extension_degree (subfield_generated (k:K ring) {},k) I) *
                  log (&m)))) =
    (\z. sum A (\a. sum {i:num | i < q}
                 (\i. beal_angle_omega (beal_packet_angle P) *
                      (H - h a) *
                      (&(extension_degree (subfield_generated k {},k) I) *
                       log (&m)))))`
  SUBST1_TAC THENL
   [SIMP_TAC[FUN_EQ_THM; SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    ASM_SMT_TAC[SUM_LMUL; SUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(`a:idx`,mk_forall(`i:num`,
      mk_imp(`(a:idx) IN A`,
       list_mk_conj
        [list_mk_icomb "beal_pc_read" [serv; aav; tapmod `H:real`];
         list_mk_icomb "beal_pc_read" [serv; aav; tapmod `(h:idx->real) a`];
         list_mk_icomb "beal_pc_read_ub"
          [serv; aav; tapmod `H:real`; tapmod `(h:idx->real) a`;
           einb]]))))
  (LABEL_TAC "row") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_WIDTH_RESULT_ROW_GROW THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_UB_FINSET_SUP; BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT]);;

(* The reserve bound for the cold price *)
let BEAL_WIDTH_RESERVE = prove
 (`!(k:K ring) (C:beal_wp_system) (q:num) A P base B h H (m:num).
        beal_wp_system (:B) (:I) k C /\
        FINITE A /\ beal_packet k q A P /\
        beal_wp_test k (beal_packet_env A P) base /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k)) /\
        (!a. a IN A ==> h a <= H) /\ ~(m = 0)
        ==> beal_wp_system_c C (beal_packet_env A P)
              (beal_wp_test_add
                 (beal_wp_test_add base (beal_packet_taps k q A P B h 0))
                 (beal_packet_taps k q A P B (\a. H) m)) <=
            beal_wp_system_c C (beal_packet_env A P)
              (beal_wp_test_add base (beal_packet_taps k q A P B h 0)) +
            beal_angle_omega (beal_packet_angle P) * &q *
            sum A (\a. (H - h a) *
                       (&(extension_degree (subfield_generated k {},k) I) *
                        log (&m)))`,
  let serv = `beal_sm_series (Z:beal_sm)`
  and wv = `W:beal_sm_world`
  and xv = `x:beal_sm_value`
  and aav = `\z:beal_sm_iota. beal_packet_env A (P:beal_packet)`
  and rdv = `beal_wp_test_read (k:K ring) (beal_wp_system_v0 (C:beal_wp_system))
               (&0) (Z:beal_sm) (beal_packet_env A (P:beal_packet))`
  and cv = `\z:beal_sm_iota.
              beal_angle_omega (beal_packet_angle (P:beal_packet)) * &q *
              sum (A:idx->bool)
                  (\a. (H - h a) *
                       (&(extension_degree (subfield_generated (k:K ring) {},k)
                                           I) *
                        log (&m)))` in
  let rd t = mk_comb(rdv,t) in
  let rb = rd `base:beal_wp_test`
  and rh0 = rd `beal_packet_taps (k:K ring) q A P B h 0`
  and rhh = rd `beal_packet_taps (k:K ring) q A P B (\a:idx. (H:real)) m`
  and rhm = rd `beal_packet_taps (k:K ring) q A P B h m` in
  let sup r s = list_mk_icomb "beal_pc_read_sup" [r; s] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_C_TRANSFER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_PACKET_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WP_TEST_PRICE_AT_COST_LE_OF_UB THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `beal_wp_system_v0 (C:beal_wp_system)`;
    `&0`] THEN ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_PACKET_TAPS] THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  REWRITE_TAC[BEAL_WP_TEST_READ_ADD] THEN
  SUBGOAL_THEN
   (mk_forall(`t:beal_wp_test`,
      mk_imp(`beal_wp_test (k:K ring) (beal_packet_env A (P:beal_packet)) t`,
             list_mk_icomb "beal_pc_read" [serv; aav; rd `t:beal_wp_test`])))
  (LABEL_TAC "rd") THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_READ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_icomb "beal_pc_read_ub" [serv; aav; rhh; rhm; cv])
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_RESULT_TAPS_GROW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC [sup (sup rb rh0) rhh; sup (sup rb rh0) rhm] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PACKET_TAPS; BEAL_PC_READ_LE_REFL;
    BEAL_PC_READ_UB_SUP_LEFT] THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [serv; aav; rh0; wv; xv] BEAL_PC_READ_NORMAL) THEN
  ASM_SIMP_TAC[BEAL_PACKET_TAPS; GSYM beal_pc_world_sees; BEAL_PACKET_VAL_ENV] THEN
  ASM_SMT_TAC[BEAL_PACKET_SEES_TAPS; BEAL_PC_WORLD_HAS_TAP_MOD_DVD; DIVIDES_0]);;

(* The cold price of a system has the claims beal_width_pricing, given the   *)
(* Segre saturation of the matching cold laboratories                        *)
let BEAL_WIDTH_PRICING = prove
 (`!(k:K ring) (C:beal_wp_system).
        beal_wp_system (:B) (:I) k C /\
        (!Z:beal_sm.
            beal_sm_scaled_model k (beal_wp_system_v0 C) (&0) Z /\
            beal_wp_test_price_same_taps k
              (beal_sm_test_price k (beal_wp_system_v0 C) (&0) Z)
              (beal_wp_system_c C)
            ==> beal_segre_saturated (beal_sm_series Z))
        ==> beal_width_pricing k (beal_wp_system_c C)`,
  let lab_tac =
    FIRST_ASSUM(fun th ->
      BEAL_WP_TRANSFER_PRICE_TAC []
        (MATCH_MP BEAL_WP_SYSTEM_C_TRANSFER_P th)) THEN
    X_GEN_TAC `Z:beal_sm` THEN STRIP_TAC THEN
    REMOVE_THEN "sat" (MP_TAC o SPEC `Z:beal_sm`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `beal_wp_system_v0 (C:beal_wp_system)`; `&0`; `Z:beal_sm`]
     BEAL_PROFILES_LAWS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    BEAL_WP_REDUCE_TEST_COST_TAC `Z:beal_sm` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sat")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_width_pricing] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM beal_width_setup_solo] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `beal_width_setup_q (P:beal_width_setup)`; `{ixunit}`;
      `beal_width_setup_solo (k:K ring) P`] BEAL_PACKET_ENV_FINITE) THEN
    ASM_SIMP_TAC[FINITE_SING; BEAL_WIDTH_SETUP_SOLO] THEN STRIP_TAC THEN
    ASSUME_TAC(ISPECL
     [`k:K ring`; `beal_width_setup_q (P:beal_width_setup)`; `{ixunit}`;
      `beal_width_setup_solo (k:K ring) P`;
      `\(a:idx) (a':idx). if a = a' then ring_1 (ring_of_integers (k:K ring))
                          else ring_0 (ring_of_integers k)`;
      `\a:idx. (t:real)`; `0`] BEAL_PACKET_TAPS) THEN
    lab_tac THEN
    ASM_SIMP_TAC[BEAL_WIDTH_SETUP_LAUNCH];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
    MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_OLD) THEN
    MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_LARGE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `beal_width_setup_q (P:beal_width_setup)`; `A:idx->bool`;
      `beal_width_run_old (k:K ring) P r`] BEAL_PACKET_ENV_FINITE) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `beal_width_setup_q (P:beal_width_setup)`; `A:idx->bool`;
      `beal_width_run_large (k:K ring) D P r`] BEAL_PACKET_ENV_FINITE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASSUME_TAC(SPEC_ALL BEAL_WIDTH_RUN_BASE) THEN
    SUBGOAL_THEN
     `beal_wp_test (k:K ring) (beal_packet_env A (beal_width_run_large k D P r))
        (beal_wp_test_add (beal_width_run_core k D P A r)
                          (beal_width_run_reserve k D P A r))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_WIDTH_RUN_CORE; BEAL_WIDTH_RUN_RESERVE];
      ALL_TAC] THEN
    lab_tac THEN ASM_SMT_TAC[BEAL_WIDTH_RUN_STEP];
    ASM_SIMP_TAC[BEAL_WIDTH_RESERVE]]);;

(* ------------------------------------------------------------------------- *)
(* A packet on a product index and its slices.                               *)
(* ------------------------------------------------------------------------- *)

(* The assignment of the packet from the assignments of its slices *)
let beal_width_slices_assemble = new_definition
 `beal_width_slices_assemble (A:idx->bool) (J:idx->bool) (x:idx) =
    beal_packet_assign_mk (ixprod A J)
      (\c b. beal_packet_letter A (ixapp J x (ixsnd c)) (ixfst c) b)`;;

(* The typing of beal_width_slices_assemble *)
let BEAL_WIDTH_SLICES_ASSEMBLE = prove
 (`!A J (P:beal_packet) x.
        FINITE A /\ FINITE J /\
        x IN ixpi J (\j. beal_packet_assign A (beal_packet_slice P j))
        ==> beal_width_slices_assemble A J x IN
            beal_packet_assign (ixprod A J) P`,
  ASM_SMT_TAC[beal_width_slices_assemble; BEAL_PACKET_ASSIGN_MK;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; BEAL_PACKET_LETTER;
    BEAL_PACKET_SLICE_CLAUSES; TR_BASIC_IXAPP_IN_IXPI]);;

(* The letters of an assembled assignment                                    *)
let BEAL_WIDTH_RESULT_ASSEMBLE_LETTER = prove
 (`!A J x a j b.
        FINITE A /\ FINITE J /\ a IN A /\ j IN J
        ==> beal_packet_letter (ixprod A J) (beal_width_slices_assemble A J x)
                               (ixpair a j) b =
            beal_packet_letter A (ixapp J x j) a b`,
  ASM_SMT_TAC[beal_width_slices_assemble; BEAL_PACKET_LETTER_MK;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR]);;

let BEAL_WIDTH_SLICES_ISO = prove
 (`!(k:K ring) (q:num) A J P.
        FINITE A /\ FINITE J /\ beal_packet k q (ixprod A J) P
        ==> beal_cone_env_is_iso
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (beal_packet_env (ixprod A J) P)
              (beal_width_slices_assemble A J)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PI; BEAL_PACKET_ENV_CARRIER;
    TR_BASIC_FINITE_IXPROD] THEN
  SUBGOAL_THEN
   `!x j. x IN ixpi J (\j. beal_packet_assign A
                             (beal_packet_slice (P:beal_packet) j)) /\
          j IN J
          ==> ixapp J x j IN beal_packet_assign A (beal_packet_slice P j)`
  (LABEL_TAC "app") THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ixpi J (\j. beal_packet_assign A
                           (beal_packet_slice (P:beal_packet) j))
        ==> beal_width_slices_assemble A J x IN
            beal_packet_assign (ixprod A J) P`
  (LABEL_TAC "asm") THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SLICES_ASSEMBLE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ a /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[TR_BASIC_IXPI_EXT; BEAL_PACKET_ASSIGN_EXT;
        BEAL_WIDTH_RESULT_ASSEMBLE_LETTER];
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
      EXISTS_TAC
       `ixfun J (\j. beal_packet_assign_mk A
                       (\a b. beal_packet_letter (ixprod A J) z
                                                 (ixpair a j) b))` THEN
      ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; BEAL_PACKET_ASSIGN_MK;
        BEAL_PACKET_SLICE_CLAUSES; BEAL_PACKET_LETTER; BEAL_PACKET_ASSIGN_EXT;
          TR_BASIC_IN_IXPROD;
        BEAL_WIDTH_RESULT_ASSEMBLE_LETTER; TR_BASIC_IXAPP_IXFUN;
        BEAL_PACKET_LETTER_MK; TR_BASIC_FINITE_IXPROD]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_PACKET_ENV_REL; BEAL_PACKET_SLICE_CLAUSES; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_FINITE_IXPROD] THEN
    ASM_SMT_TAC[BEAL_WIDTH_RESULT_ASSEMBLE_LETTER]]);;

let BEAL_WIDTH_SLICES_PROJ = prove
 (`!(k:K ring) (q:num) A J P j.
        FINITE A /\ FINITE J /\ beal_packet k q (ixprod A J) P /\ j IN J
        ==> beal_cone_env_local
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (beal_packet_env A (beal_packet_slice P j))
              (\x. ixapp J x j)`,
  ASM_SMT_TAC[beal_cone_env_local; BEAL_CONE_ENV_PI]);;

(* A sum over a product index, slices outermost, for natural numbers and     *)
(* for tests                                                                 *)
let BEAL_WIDTH_RESULT_NSUM_IXPROD = prove
 (`!A J (g:idx->num).
        FINITE A /\ FINITE J
        ==> nsum (ixprod A J) g = nsum J (\j. nsum A (\a. g (ixpair a j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`J:idx->bool`; `\j:idx. (A:idx->bool)`;
    `\(j:idx) (a:idx). (g:idx->num) (ixpair a j)`] NSUM_NSUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\c:idx. (ixsnd c,ixfst c)` THEN
  EXISTS_TAC `\(j:idx,a:idx). ixpair a j` THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR]);;

let BEAL_WIDTH_RESULT_TEST_SUM_IXPROD = prove
 (`!(k:K ring) E A J (f:idx->beal_wp_test).
        FINITE A /\ FINITE J /\
        (!a j. a IN A /\ j IN J ==> beal_wp_test k E (f (ixpair a j)))
        ==> beal_wp_test_sum k E (ixprod A J) f =
            beal_wp_test_sum k E J
              (\j. beal_wp_test_sum k E A (\a. f (ixpair a j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FORALL_IN_IXPROD] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `E:beal_env`; `J:idx->bool`;
    `\j. beal_wp_test_sum (k:K ring) E A
           (\a. (f:idx->beal_wp_test) (ixpair a j))`]
   BEAL_WP_TEST_SUM_APPLY) THEN
  ASM_REWRITE_TAC[BEAL_WP_TEST_SUM] THEN ASM_SIMP_TAC[BEAL_WIDTH_RESULT_NSUM_IXPROD;
    BEAL_WP_TEST_SUM_APPLY]);;

(* The pullback of a double sum of tests                                     *)
let BEAL_WIDTH_RESULT_PULL_SUM2 = prove
 (`!(k:K ring) A E f (U:M->bool) (V:N->bool) (g:M->N->beal_wp_test).
        beal_cone_env_local E A f /\ FINITE U /\ FINITE V /\
        (!u v. u IN U /\ v IN V ==> beal_wp_test k A (g u v))
        ==> beal_wp_test_pull E f
              (beal_wp_test_sum k A U (\u. beal_wp_test_sum k A V (\v. g u v))) =
            beal_wp_test_sum k E U
              (\u. beal_wp_test_sum k E V (\v. beal_wp_test_pull E f (g u v)))`,
  ASM_SMT_TAC[BEAL_WP_TEST_PULL_SUM; BEAL_WP_TEST_SUM; BEAL_WP_TEST_SUM_EQ]);;

(* The signals, outputs and rows of an assembled assignment are those of the *)
(* slices                                                                    *)
let BEAL_WIDTH_RESULT_ASSEMBLE_SIG = prove
 (`!A J (P:beal_packet) a j b (i:num) y.
        FINITE A /\ FINITE J /\ a IN A /\ j IN J
        ==> beal_packet_sig (ixprod A J) P (ixpair a j) b i
                            (beal_width_slices_assemble A J y) =
            beal_packet_sig A (beal_packet_slice P j) a b i (ixapp J y j)`,
  ASM_SMT_TAC[beal_packet_sig; BEAL_PACKET_SLICE_CLAUSES;
    BEAL_WIDTH_RESULT_ASSEMBLE_LETTER]);;

let BEAL_WIDTH_RESULT_ASSEMBLE_OUT = prove
 (`!(k:K ring) (q:num) A J P a j (i:num) y.
        FINITE A /\ FINITE J /\ a IN A /\ j IN J
        ==> beal_packet_out k q (ixprod A J) P (ixpair a j) i
                            (beal_width_slices_assemble A J y) =
            beal_packet_out k q A (beal_packet_slice P j) a i (ixapp J y j)`,
  ASM_SMT_TAC[beal_packet_out; BEAL_PACKET_SLICE_CLAUSES;
    BEAL_WIDTH_RESULT_ASSEMBLE_LETTER]);;

let BEAL_WIDTH_RESULT_ASSEMBLE_ROW = prove
 (`!(k:K ring) (q:num) A J P B a j (i:num) y.
        FINITE A /\ FINITE J /\ a IN A /\ j IN J /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k))
        ==> beal_packet_row k q (ixprod A J) P
              (\c. ring_mul (ring_of_integers k) (B a (ixfst c))
                     (if j = ixsnd c then ring_1 (ring_of_integers k)
                      else ring_0 (ring_of_integers k)))
              i (beal_width_slices_assemble A J y) =
            beal_packet_row k q A (beal_packet_slice P j) (B a) i
                            (ixapp J y j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_packet_row] THEN
  TRANS_TAC EQ_TRANS `ring_sum (ring_of_integers (k:K ring)) (IMAGE (\a':idx. ixpair
    a' j) A) (\c. ring_mul (ring_of_integers k) (ring_mul (ring_of_integers k) (B
    (a:idx) (ixfst c)) (if j = ixsnd c then ring_1 (ring_of_integers k) else ring_0
    (ring_of_integers k))) (beal_packet_out k q (ixprod A J) P c i
    (beal_width_slices_assemble A J y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TR_BASIC_IXPAIR_IN_IXPROD];
      REWRITE_TAC[IMP_CONJ; TR_BASIC_FORALL_IN_IXPROD; IN_IMAGE] THEN
      ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_MUL_RZERO; RING_MUL_LZERO;
        BEAL_PACKET_OUT]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; TR_BASIC_IXPAIR; RING_SUM_EQ; o_THM; RING_MUL_RID;
    BEAL_WIDTH_RESULT_ASSEMBLE_OUT]);;

(* The typing of the points of the product environment of the slices         *)
let BEAL_WIDTH_RESULT_SLICES_CARRIER = prove
 (`!A J (P:beal_packet) y j.
        FINITE A /\ FINITE J /\ j IN J /\
        y IN beal_cone_env_carrier
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
        ==> beal_width_slices_assemble A J y IN
            beal_cone_env_carrier (beal_packet_env (ixprod A J) P) /\
            ixapp J y j IN
            beal_cone_env_carrier (beal_packet_env A (beal_packet_slice P j))`,
  ASM_SIMP_TAC[IMP_CONJ; BEAL_CONE_ENV_PI; BEAL_PACKET_ENV_CARRIER;
    TR_BASIC_FINITE_IXPROD; BEAL_WIDTH_SLICES_ASSEMBLE; TR_BASIC_IXAPP_IN_IXPI]);;

(* The pullbacks of a marker window and of a row tap of the packet along     *)
(* beal_width_slices_assemble A J are the pullbacks of those of the slice    *)
(* along the projection                                                      *)
let BEAL_WIDTH_RESULT_PULL_MARKER_WIN = prove
 (`!(k:K ring) A J P a j z b (i:num).
        FINITE A /\ FINITE J /\ a IN A /\ j IN J
        ==> beal_wp_win_pull
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (beal_width_slices_assemble A J)
              (beal_packet_marker_win k (ixprod A J) P (ixpair a j) z b i) =
            beal_wp_win_pull
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (\x. ixapp J x j)
              (beal_packet_marker_win k A (beal_packet_slice P j) a z b i)`,
  ASM_SIMP_TAC[BEAL_WP_WIN_EXT; BEAL_WP_WIN_PULL_CLAUSES;
    BEAL_PACKET_MARKER_WIN_CLAUSES; BEAL_PACKET_SLICE_CLAUSES; FUN_EQ_THM;
    RESTRICTION; BEAL_WIDTH_RESULT_SLICES_CARRIER;
    BEAL_WIDTH_RESULT_ASSEMBLE_SIG]);;

let BEAL_WIDTH_RESULT_PULL_ROW_TAP = prove
 (`!(k:K ring) (q:num) A J P B a j (i:num) (m:num).
        FINITE A /\ FINITE J /\ a IN A /\ j IN J /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k))
        ==> beal_wp_tap_pull
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (beal_width_slices_assemble A J)
              (beal_packet_row_tap k q (ixprod A J) P
                 (\c. ring_mul (ring_of_integers k) (B a (ixfst c))
                        (if j = ixsnd c then ring_1 (ring_of_integers k)
                         else ring_0 (ring_of_integers k)))
                 i m) =
            beal_wp_tap_pull
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (\x. ixapp J x j)
              (beal_packet_row_tap k q A (beal_packet_slice P j) (B a) i m)`,
  ASM_SIMP_TAC[BEAL_WP_TAP_EXT; BEAL_WP_TAP_PULL_CLAUSES;
    BEAL_PACKET_ROW_TAP_CLAUSES; BEAL_PACKET_SLICE_CLAUSES; FUN_EQ_THM; RESTRICTION;
    BEAL_WIDTH_RESULT_SLICES_CARRIER; BEAL_WIDTH_RESULT_ASSEMBLE_ROW]);;

let BEAL_WIDTH_SLICES_MARKERS = prove
 (`!(k:K ring) (q:num) A J P ss top.
        number_field k /\ FINITE A /\ FINITE J /\
        beal_packet k q (ixprod A J) P /\
        (!a. a IN A ==> beal_packet_slots k (ss a))
        ==> beal_wp_test_pull
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (beal_width_slices_assemble A J)
              (beal_packet_markers k q (ixprod A J) P
                 (\x. ss (ixfst x)) top) =
            beal_wp_test_sum k
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              J
              (\j. beal_wp_test_pull
                     (beal_cone_env_pi J
                        (\j. beal_packet_env A (beal_packet_slice P j)))
                     (\x. ixapp J x j)
                     (beal_packet_markers k q A (beal_packet_slice P j)
                                          ss top))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `E = beal_cone_env_pi J
          (\j. beal_packet_env A (beal_packet_slice (P:beal_packet) j))` THEN
  SUBGOAL_THEN `FINITE (ixprod (A:idx->bool) J)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_env_local E (beal_packet_env (ixprod A J) (P:beal_packet))
                        (beal_width_slices_assemble A J)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_IS_ISO_LOCAL; BEAL_WIDTH_SLICES_ISO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> beal_cone_env_local E
              (beal_packet_env A (beal_packet_slice (P:beal_packet) j))
              (\x. ixapp J x j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SLICES_PROJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN A ==> beal_wp_multiset ((ss:idx->beal_packet_slot->num) a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_SLOTS_MULTISET]; ALL_TAC] THEN
  REWRITE_TAC[beal_packet_markers] THEN
  SUBGOAL_THEN
   `!c. c IN ixprod A J
        ==> beal_wp_test (k:K ring) (beal_packet_env (ixprod A J) P)
              (beal_wp_multiset_bind (ss (ixfst c))
                 (\z. beal_packet_marker k q (ixprod A J) P c z top))`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[BEAL_WP_TEST_BIND; BEAL_PACKET_MARKER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_PULL_SUM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WIDTH_RESULT_TEST_SUM_IXPROD o
    lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_PULL; TR_BASIC_IXPAIR_IN_IXPROD];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; BEAL_WP_TEST_PULL_SUM; BEAL_WP_TEST_BIND;
    BEAL_PACKET_MARKER] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MAP_EVERY (fun side ->
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_TEST_PULL_BIND o side o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN MESON_TAC[BEAL_PACKET_MARKER; BEAL_WP_TEST_MULTISET];
      DISCH_THEN SUBST1_TAC]) [lhand; rand] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_BIND_CONGR THEN
  X_GEN_TAC `z:beal_packet_slot` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `beal_packet_slot (k:K ring) z` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_SLOTS_MEM]; ALL_TAC] THEN
  REWRITE_TAC[beal_packet_marker] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WIDTH_RESULT_PULL_SUM2 o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_BOOL; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_WIN; BEAL_PACKET_MARKER_WIN;
      TR_BASIC_IXPAIR_IN_IXPROD];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WIDTH_RESULT_PULL_SUM2 o
    rand o snd) THEN
  ASM_SIMP_TAC[FINITE_BOOL; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_WP_TEST_WIN; BEAL_PACKET_MARKER_WIN; BEAL_WP_TEST_SUM_EQ;
    beal_wp_test_win; BEAL_WP_TEST_PULL_RUN; beal_wp_cmd_pull;
    BEAL_PACKET_SLICE_CLAUSES; BEAL_WIDTH_RESULT_PULL_MARKER_WIN;
      BEAL_PACKET_SLICE]);;

let BEAL_WIDTH_SLICES_TAPS = prove
 (`!(k:K ring) (q:num) A J P B h (m:num).
        field k /\ FINITE A /\ FINITE J /\
        beal_packet k q (ixprod A J) P /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k))
        ==> beal_wp_test_pull
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (beal_width_slices_assemble A J)
              (beal_packet_taps k q (ixprod A J) P
                 (\x y. ring_mul (ring_of_integers k)
                          (B (ixfst x) (ixfst y))
                          (if ixsnd x = ixsnd y
                           then ring_1 (ring_of_integers k)
                           else ring_0 (ring_of_integers k)))
                 (\x. h (ixfst x)) m) =
            beal_wp_test_sum k
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              J
              (\j. beal_wp_test_pull
                     (beal_cone_env_pi J
                        (\j. beal_packet_env A (beal_packet_slice P j)))
                     (\x. ixapp J x j)
                     (beal_packet_taps k q A (beal_packet_slice P j)
                                       B h m))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `E = beal_cone_env_pi J
          (\j. beal_packet_env A (beal_packet_slice (P:beal_packet) j))` THEN
  SUBGOAL_THEN `FINITE (ixprod (A:idx->bool) J)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_env_local E (beal_packet_env (ixprod A J) (P:beal_packet))
                        (beal_width_slices_assemble A J)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_IS_ISO_LOCAL; BEAL_WIDTH_SLICES_ISO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> beal_cone_env_local E
              (beal_packet_env A (beal_packet_slice (P:beal_packet) j))
              (\x. ixapp J x j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SLICES_PROJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_packet_taps; BEAL_WP_TEST_PULL_SUM; BEAL_PACKET_TAP] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WIDTH_RESULT_TEST_SUM_IXPROD o
    lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_PULL; BEAL_PACKET_TAP];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; BEAL_WP_TEST_PULL_SUM; BEAL_PACKET_TAP] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_packet_tap] THEN
  MAP_EVERY (fun side ->
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_TEST_PULL_SUM o side o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_WP_TEST_TAP; BEAL_PACKET_ROW_TAP] THEN
    DISCH_THEN SUBST1_TAC) [lhand; rand] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_wp_test_tap; BEAL_WP_TEST_PULL_RUN; beal_wp_cmd_pull] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "E" THEN
  MATCH_MP_TAC BEAL_WIDTH_RESULT_PULL_ROW_TAP THEN ASM_REWRITE_TAC[]);;

(* The price is additive over the slices *)
let BEAL_WIDTH_SLICES_PRICE = prove
 (`!(k:K ring) (C:beal_wp_system) (q:num) A J P t s.
        beal_wp_system (:B) (:I) k C /\
        FINITE A /\ FINITE J /\ beal_packet k q (ixprod A J) P /\
        beal_wp_test k (beal_packet_env (ixprod A J) P) t /\
        (!j. j IN J
             ==> beal_wp_test k (beal_packet_env A (beal_packet_slice P j))
                              (s j)) /\
        beal_wp_test_pull
          (beal_cone_env_pi J
             (\j. beal_packet_env A (beal_packet_slice P j)))
          (beal_width_slices_assemble A J) t =
        beal_wp_test_sum k
          (beal_cone_env_pi J
             (\j. beal_packet_env A (beal_packet_slice P j)))
          J
          (\j. beal_wp_test_pull
                 (beal_cone_env_pi J
                    (\j. beal_packet_env A (beal_packet_slice P j)))
                 (\x. ixapp J x j) (s j))
        ==> beal_wp_system_c C (beal_packet_env (ixprod A J) P) t =
            sum J (\j. beal_wp_system_c C
                         (beal_packet_env A (beal_packet_slice P j)) (s j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_C_TRANSFER) THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> FINITE (beal_cone_env_carrier
                     (beal_packet_env A (beal_packet_slice (P:beal_packet) j))) /\
            ~(beal_cone_env_carrier
                (beal_packet_env A (beal_packet_slice P j)) = {})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_ENV_FINITE; BEAL_PACKET_SLICE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `beal_wp_system_c (C:beal_wp_system)`;
    `beal_wp_system_v0 (C:beal_wp_system)`; `&0`;
    `beal_packet_env (ixprod A J) (P:beal_packet)`;
    `beal_cone_env_pi J
       (\j. beal_packet_env A (beal_packet_slice (P:beal_packet) j))`;
    `beal_width_slices_assemble A J`; `t:beal_wp_test`]
   BEAL_WP_TEST_PRICE_AT_COST_ISO) THEN
  ASM_SIMP_TAC[BEAL_WP_PRICE_PI_ENV; BEAL_PACKET_ENV_FINITE;
    TR_BASIC_FINITE_IXPROD] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_SLICES_ISO];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `beal_wp_system_c (C:beal_wp_system)`;
    `beal_wp_system_v0 (C:beal_wp_system)`; `&0`;
    `J:idx->bool`;
    `\j. beal_packet_env A (beal_packet_slice (P:beal_packet) j)`;
    `s:idx->beal_wp_test`] BEAL_WP_TEST_PRICE_AT_COST_PI) THEN
  ASM_SIMP_TAC[]);;

(* The pullback of a sum of two tests along the slices *)
let BEAL_WIDTH_SLICES_ADD = prove
 (`!(k:K ring) (q:num) A J P t t' s s'.
        FINITE A /\ FINITE J /\ beal_packet k q (ixprod A J) P /\
        beal_wp_test k (beal_packet_env (ixprod A J) P) t /\
        beal_wp_test k (beal_packet_env (ixprod A J) P) t' /\
        (!j. j IN J
             ==> beal_wp_test k (beal_packet_env A (beal_packet_slice P j))
                              (s j) /\
                 beal_wp_test k (beal_packet_env A (beal_packet_slice P j))
                              (s' j)) /\
        beal_wp_test_pull
          (beal_cone_env_pi J
             (\j. beal_packet_env A (beal_packet_slice P j)))
          (beal_width_slices_assemble A J) t =
        beal_wp_test_sum k
          (beal_cone_env_pi J
             (\j. beal_packet_env A (beal_packet_slice P j)))
          J
          (\j. beal_wp_test_pull
                 (beal_cone_env_pi J
                    (\j. beal_packet_env A (beal_packet_slice P j)))
                 (\x. ixapp J x j) (s j)) /\
        beal_wp_test_pull
          (beal_cone_env_pi J
             (\j. beal_packet_env A (beal_packet_slice P j)))
          (beal_width_slices_assemble A J) t' =
        beal_wp_test_sum k
          (beal_cone_env_pi J
             (\j. beal_packet_env A (beal_packet_slice P j)))
          J
          (\j. beal_wp_test_pull
                 (beal_cone_env_pi J
                    (\j. beal_packet_env A (beal_packet_slice P j)))
                 (\x. ixapp J x j) (s' j))
        ==> beal_wp_test_pull
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              (beal_width_slices_assemble A J) (beal_wp_test_add t t') =
            beal_wp_test_sum k
              (beal_cone_env_pi J
                 (\j. beal_packet_env A (beal_packet_slice P j)))
              J
              (\j. beal_wp_test_pull
                     (beal_cone_env_pi J
                        (\j. beal_packet_env A (beal_packet_slice P j)))
                     (\x. ixapp J x j) (beal_wp_test_add (s j) (s' j)))`,
  ASM_SMT_TAC[BEAL_WP_TEST_PULL_ADD; BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_PULL;
    BEAL_WIDTH_SLICES_PROJ; BEAL_WP_TEST_SUM_ADD; BEAL_WP_TEST_SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The result.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The width API from the Segre saturation in the matching cold laboratories *)
let BEAL_WIDTH_OF_SATURATED = prove
 (`!(k:K ring) (C:beal_wp_system).
        beal_wp_system (:B) (:I) k C /\
        (!Z:beal_sm.
            beal_sm_scaled_model k (beal_wp_system_v0 C) (&0) Z /\
            beal_wp_test_price_same_taps k
              (beal_sm_test_price k (beal_wp_system_v0 C) (&0) Z)
              (beal_wp_system_c C)
            ==> beal_segre_saturated (beal_sm_series Z))
        ==> beal_width_api k (beal_wp_system_c C)`,
  let ts =
   [MATCH_MP_TAC BEAL_WP_TEST_ADD THEN
    REWRITE_TAC[BEAL_PACKET_MARKERS; BEAL_PACKET_TAPS];
    ASM_SMT_TAC[BEAL_WP_TEST_ADD; BEAL_PACKET_MARKERS; BEAL_PACKET_TAPS];
    MATCH_MP_TAC BEAL_WIDTH_SLICES_ADD THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[BEAL_PACKET_MARKERS; BEAL_PACKET_TAPS] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_WIDTH_SLICES_MARKERS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC BEAL_WIDTH_SLICES_TAPS THEN ASM_REWRITE_TAC[]]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_PRICING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (k:K ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  REWRITE_TAC[beal_width_api] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_WIDTH_SLICES_PRICE THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `q:num`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL ts;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_WIDTH_SLICES_PRICE THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `q:num`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_PACKET_MARKERS; BEAL_PACKET_TAPS];
      ASM_SMT_TAC[BEAL_WP_TEST_ADD; BEAL_PACKET_MARKERS; BEAL_PACKET_TAPS];
      MATCH_MP_TAC BEAL_WIDTH_SLICES_ADD THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[BEAL_PACKET_TAPS] THEN REPEAT CONJ_TAC THENL
      (ts @ [ASM_SIMP_TAC[BEAL_WIDTH_SLICES_TAPS]])];
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP BEAL_WIDTH_PRICING_RESERVE);
    ASM_SMT_TAC[BEAL_WIDTH_PRICING_EVENTUAL]]);;

type_invention_error := false;;
