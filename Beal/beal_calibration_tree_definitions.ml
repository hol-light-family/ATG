(* ========================================================================= *)
(* The vocabulary of the selection procedure (the tree): the bounds fixed    *)
(* while the rate is chosen; a run (a width family with its hypotheses); a   *)
(* node (a frame with the width index of every packet); the band multiplier  *)
(* and the band of a level; the moment generating function of the depths;    *)
(* the root node; the sweep data, the normalized price and the gap of a      *)
(* node; the invariant of a node at a level; the snapshot (a state) for      *)
(* pricing moves; the child of a node for a move; the baseline price; the    *)
(* set of the gaps of the valid nodes of a level; the chosen nodes; the      *)
(* test and the predicted charge of a move at a state; the certificate of a  *)
(* snapshot.                                                                 *)
(*                                                                           *)
(* The constants, and the projections of those that are conjunctions:        *)
(*   the bounds                    beal_cal_tree_bounds k s D g              *)
(*     its conjuncts               BEAL_CAL_TREE_BOUNDS_LETTERS, _DEGREE,    *)
(*                                   _BAND_LO, _BAND_HI, _BAND_LEN, _STEP    *)
(*   a run                         ITS FAMILY fam, with the validity         *)
(*                                 predicate                                 *)
(*                                 beal_cal_tree_run k s C D g e fam         *)
(*     its conjuncts               BEAL_CAL_TREE_RUN_FAM, _GOOD, _ONE,       *)
(*                                   _LOG_ONE, _BOUNDS, _WIDTH, _SWEEP       *)
(*   a node                        :beal_cal_tree_node, the PAIR (f,ix);     *)
(*                                 validity beal_cal_tree_node k A J x       *)
(*   its frame, its width indices  beal_cal_tree_node_f x, _node_ix x        *)
(*   the band multiplier           beal_cal_tree_freq g l                    *)
(*   the band of a level           beal_cal_tree_band s g l                  *)
(*   the moment generating         beal_cal_tree_mgf A g h                   *)
(*     function of the depths                                                *)
(*   the root node                 beal_cal_tree_run_root k g fam  (on the   *)
(*                                 index sets A = {ixunit}, J = {})          *)
(*   the sweep data of a node      beal_cal_tree_run_data g fam A J x        *)
(*   the denominator of the price  beal_cal_tree_run_denom fam A             *)
(*   the normalized price          beal_cal_tree_run_price k C g fam A J x   *)
(*   the gap                       beal_cal_tree_run_gap k C g fam A J x     *)
(*   the invariant                 beal_cal_tree_run_valid k s g fam A J l x *)
(*     its conjuncts               BEAL_CAL_TREE_RUN_VALID_LEVEL, _SOUND,    *)
(*                                   _IX, _SCALE, _TAGS, _LEN, _H, _REBATE,  *)
(*                                   _MOMENT                                 *)
(*   the snapshot                  beal_cal_tree_run_snap g fam J l x        *)
(*   the child                     beal_cal_tree_run_child k s D g A l x a   *)
(*   the baseline price            beal_cal_tree_run_ref_price               *)
(*                                   k s C D g fam A J x                     *)
(*   the gaps of the valid nodes   beal_cal_tree_run_heights k s C g fam l   *)
(*   the chosen nodes              beal_cal_tree_run_chosen                  *)
(*                                   k s C g fam A J l x                     *)
(*     its conjuncts               BEAL_CAL_TREE_RUN_CHOSEN_VALID, _ROOM,    *)
(*                                   _NEXT                                   *)
(*   the test of a move            beal_cal_tree_move_test k s q A st a      *)
(*   the predicted charge          beal_cal_tree_move_charge k s q A st a    *)
(*   the certificate of a snapshot beal_cal_tree_sharp                       *)
(*                                   k s q A st C D g e base                 *)
(*     its conjuncts               BEAL_CAL_TREE_SHARP_REGULAR, _DVD_POW,    *)
(*                                   _LOWER, _UPPER, _BARE                   *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_tree_frame.ml, _tree_move.ml,         *)
(* _state.ml, Beal/beal_width_laws.ml).                                      *)
(* - THE TREE HAS NO INDUCTIVE TYPE and no recursive function: the tree is   *)
(*   the family of the nodes on all finite index sets, related by the root,  *)
(*   the child and the erased node:                                          *)
(*   * a NODE on the index sets (A,J) (A the packets, J the marker labels;   *)
(*     sets of idx codes) is the pair x = (f,ix) of a frame f on (A,J) (a    *)
(*     tuple of Beal/beal_calibration_tree_frame.ml) and the width index     *)
(*     ix:idx->num of the packet at every a IN A, with                       *)
(*     beal_cal_tree_node k A J x (f is a frame on (A,J)). The index sets    *)
(*     are arguments of the operations and predicates, not components of x;  *)
(*     FINITE A, ~(A = {}), FINITE J are hypotheses of the statements;       *)
(*   * the ROOT beal_cal_tree_run_root k g fam is a node on ({ixunit},{});   *)
(*   * the CHILD beal_cal_tree_run_child k s D g A l x a of a node x on      *)
(*     (A,J) for a move a is a node on                                       *)
(*     (beal_cal_state_ix s A, ixsum J (beal_cal_tree_gal k)), that is on    *)
(*     the pairs of A and the letters and on the sum of J and the Galois     *)
(*     group: its frame is the tensor of the frame of x with the frame of    *)
(*     the move, its index is                                                *)
(*     \i. ix (ixfst i) + beal_cal_tree_inc (ixsnd i);                       *)
(*   * the ERASED node of x has NO CONSTANT: a frame is not constrained      *)
(*     outside its index sets, so the erased node is x ITSELF read on        *)
(*     (A,{}) (BEAL_CAL_TREE_NODE_ERASE; as the erased frame in              *)
(*     Beal/beal_calibration_tree_frame.ml): its invariant is                *)
(*     beal_cal_tree_run_valid k s g fam A {} l x, its gap is                *)
(*     beal_cal_tree_run_gap k C g fam A {} x, its price is                  *)
(*     beal_cal_tree_run_price k C g fam A {} x;                             *)
(*   * a RUN is its family fam (a width family, the tuple of                 *)
(*     Beal/beal_width_laws.ml; a run has no other data) with                *)
(*     beal_cal_tree_run k s C D g e fam, the conjunction of                 *)
(*     beal_width_family k fam and of six conditions; the q of a run is      *)
(*     beal_width_family_q fam; the cost of a test price C is the function   *)
(*     C itself;                                                             *)
(*   * the set beal_cal_tree_run_heights k s C g fam l quantifies over all   *)
(*     finite sets of idx A (nonempty), J and all nodes x on (A,J).          *)
(* - THE FIELD. A run, a snapshot, a move depend on the input s of the       *)
(*   spectral inequality: everything is at the type complex                  *)
(*   (k:complex ring, s:beal_input; a test price is                          *)
(*   C:beal_env->((complex)beal_wp_cmd#real->num)->real, written out).       *)
(*   Exceptions: the abbreviation beal_cal_tree_node and the three           *)
(*   constants of nodes are over the type variable K (k:K ring; do NOT       *)
(*   annotate a node variable with the abbreviation in a statement at        *)
(*   complex: its type is inferred); beal_cal_tree_run_data and              *)
(*   beal_cal_tree_run_denom do not mention k or s and are polymorphic in    *)
(*   the field type as well; beal_cal_tree_freq and beal_cal_tree_mgf have   *)
(*   no field.                                                               *)
(* - ARGUMENTS. An operation beal_cal_tree_run_.. takes k (when its          *)
(*   definition needs it), then those of the parameters s, C, D, g, e of     *)
(*   the run that its definition needs, in this order, then fam, then the    *)
(*   index sets A, J that it needs, then the arguments l, x, a. The table    *)
(*   above has every argument list. beal_cal_tree_move_test,                 *)
(*   beal_cal_tree_move_charge and beal_cal_tree_sharp take the state        *)
(*   first, as k s q A st.                                                   *)
(* - beal_cal_tree_run_child is defined with the band                        *)
(*   beal_cal_tree_band s g l, which is the band of the snapshot             *)
(*   (BEAL_CAL_TREE_RUN_SNAP_BAND); so the child needs neither fam nor J.    *)
(* - beal_cal_tree_bounds, beal_cal_tree_run_valid,                          *)
(*   beal_cal_tree_run_chosen and beal_cal_tree_sharp are conjunctions with  *)
(*   one projection per conjunct; the first conjunct of                      *)
(*   beal_cal_tree_run_chosen is beal_cal_tree_run_valid, that of            *)
(*   beal_cal_tree_sharp is beal_cal_state_regular. In the invariant the     *)
(*   tags are tag:idx->num, and that the pair of the tag and the             *)
(*   conjugation of the slot is injective is written out on J; the           *)
(*   embeddings sg range over complex_embeddings k. The quantifier over the  *)
(*   moves in BEAL_CAL_TREE_SHARP_UPPER and BEAL_CAL_TREE_SHARP_BARE is      *)
(*   over all tuples a with beal_cal_tree_move k s D a; that a move is       *)
(*   small is beal_cal_tree_move_small k s D a g; the mark of a move is the  *)
(*   boolean beal_cal_tree_move_mark a.                                      *)
(* - Junk values. The logarithm of a natural number D                        *)
(*   (BEAL_CAL_TREE_BOUNDS_STEP, BEAL_CAL_TREE_RUN_LOG_ONE) is               *)
(*   lib_rlog (&D), as in beal_width_family_good and in                      *)
(*   Beal/beal_calibration_tree_move.ml (log (&D) for ~(D = 0):              *)
(*   LIB_RLOG_NUM); the logarithms of the ends of the band of s are log      *)
(*   (the ends of a band are positive). The expectations over A are          *)
(*   sum A f / &(CARD A) (0 for A = {}); the degree of the field over Q is   *)
(*   extension_degree (subfield_generated k {},k) I; the number of the       *)
(*   letters is CARD (beal_cal_letter ..) (= 2 m + 8); the powers of the     *)
(*   rate g are beal_rate_r g (&n) (integer argument) and beal_rate_n g n;   *)
(*   that D divides a power of delta in the ring of integers is              *)
(*   ring_divides O (ring_of_num O D) (ring_pow O delta n),                  *)
(*   O = ring_of_integers k; D^2 is D EXP 2.                                 *)
(* Theorems besides the projections: the pair of a node and its frame        *)
(* (BEAL_CAL_TREE_NODE_CLAUSES, _NODE_F) and the erased node                 *)
(* (_NODE_ERASE); the positivity of beal_cal_tree_freq and the ends and the  *)
(* length of the band of a level (BEAL_CAL_TREE_FREQ_POS,                    *)
(* BEAL_CAL_TREE_BAND, _BAND_LEN); the components and the validity of the    *)
(* root, the data, the snapshot, the child (BEAL_CAL_TREE_RUN_ROOT_CLAUSES,  *)
(* _RUN_ROOT, _RUN_DATA_CLAUSES, _RUN_DATA, _RUN_SNAP_CLAUSES, _RUN_SNAP,    *)
(* _RUN_CHILD_CLAUSES, _RUN_CHILD) and the index sets of a child             *)
(* (_RUN_CHILD_IX); the prediction and the price of the data in terms of     *)
(* the frame (_RUN_DATA_PRED, _RUN_PRICE); the band of the snapshot          *)
(* (_RUN_SNAP_BAND); the membership in the gaps of a level (_RUN_HEIGHTS,    *)
(* _RUN_HEIGHTS_GAP).                                                        *)
(* Inputs: Beal/beal_calibration_tree_move.ml, Beal/beal_width_laws.ml,      *)
(* Beal/beal_calibration_polar.ml (with them the frames, moves, states,      *)
(* sweep data, rates, packets).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 72 of the 74 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_tree_move.ml";;
needs "Beal/beal_width_laws.ml";;
needs "Beal/beal_calibration_polar.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bounds for data fixed while choosing g (a conjunction with one            *)
(* projection per conjunct).                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_bounds = new_definition
 `beal_cal_tree_bounds (k:complex ring) (s:beal_input) (D:num)
                       (g:beal_rate) <=>
    &(CARD (beal_cal_letter (beal_spectral_input_m s))) <=
    beal_rate_r g (&1) /\
    &(extension_degree (subfield_generated k {},k) I) <= beal_rate_r g (&1) /\
    abs(log (beal_band_lo (beal_spectral_input_band s))) <=
    beal_rate_r g (&1) /\
    abs(log (beal_band_hi (beal_spectral_input_band s))) <=
    beal_rate_r g (&1) /\
    beal_band_len (beal_spectral_input_band s) <= beal_rate_r g (&1) /\
    lib_rlog (&D) <= beal_rate_r g (&1)`;;

let BEAL_CAL_TREE_BOUNDS_LETTERS = prove
 (`!k s (D:num) g.
        beal_cal_tree_bounds k s D g
        ==> &(CARD (beal_cal_letter (beal_spectral_input_m s))) <=
            beal_rate_r g (&1)`,
  ASM_SMT_TAC[beal_cal_tree_bounds]);;

let BEAL_CAL_TREE_BOUNDS_DEGREE = prove
 (`!k s (D:num) g.
        beal_cal_tree_bounds k s D g
        ==> &(extension_degree (subfield_generated k {},k) I) <= beal_rate_r g (&1)`,
  ASM_SMT_TAC[beal_cal_tree_bounds]);;

let BEAL_CAL_TREE_BOUNDS_BAND_LO = prove
 (`!k s (D:num) g.
        beal_cal_tree_bounds k s D g
        ==> abs(log (beal_band_lo (beal_spectral_input_band s))) <=
            beal_rate_r g (&1)`,
  ASM_SMT_TAC[beal_cal_tree_bounds]);;

let BEAL_CAL_TREE_BOUNDS_BAND_HI = prove
 (`!k s (D:num) g.
        beal_cal_tree_bounds k s D g
        ==> abs(log (beal_band_hi (beal_spectral_input_band s))) <=
            beal_rate_r g (&1)`,
  ASM_SMT_TAC[beal_cal_tree_bounds]);;

let BEAL_CAL_TREE_BOUNDS_BAND_LEN = prove
 (`!k s (D:num) g.
        beal_cal_tree_bounds k s D g
        ==> beal_band_len (beal_spectral_input_band s) <= beal_rate_r g (&1)`,
  ASM_SMT_TAC[beal_cal_tree_bounds]);;

let BEAL_CAL_TREE_BOUNDS_STEP = prove
 (`!k s (D:num) g.
        beal_cal_tree_bounds k s D g
        ==> lib_rlog (&D) <= beal_rate_r g (&1)`,
  ASM_SMT_TAC[beal_cal_tree_bounds]);;

(* ------------------------------------------------------------------------- *)
(* A run: inputs to the selection procedure. The run is its family fam; the  *)
(* predicate holds beal_width_family k fam and six conditions.               *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_run = new_definition
 `beal_cal_tree_run (k:complex ring) (s:beal_input)
                    (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
                    (D:num) (g:beal_rate) (e:real) fam <=>
    beal_width_family k fam /\
    beal_width_family_good k fam C g D e /\
    1 < D /\
    &1 <= lib_rlog (&D) /\
    beal_cal_tree_bounds k s D g /\
    beal_width_api k C /\
    beal_cal_sweep_upper k g C`;;

(* The family of a run is a width family *)
let BEAL_CAL_TREE_RUN_FAM = prove
 (`!k s C (D:num) g e fam.
        beal_cal_tree_run k s C D g e fam
        ==> beal_width_family k fam`,
  ASM_SMT_TAC[beal_cal_tree_run]);;

let BEAL_CAL_TREE_RUN_GOOD = prove
 (`!k s C (D:num) g e fam.
        beal_cal_tree_run k s C D g e fam
        ==> beal_width_family_good k fam C g D e`,
  ASM_SMT_TAC[beal_cal_tree_run]);;

let BEAL_CAL_TREE_RUN_ONE = prove
 (`!k s C (D:num) g e fam.
        beal_cal_tree_run k s C D g e fam
        ==> 1 < D`,
  ASM_SMT_TAC[beal_cal_tree_run]);;

let BEAL_CAL_TREE_RUN_LOG_ONE = prove
 (`!k s C (D:num) g e fam.
        beal_cal_tree_run k s C D g e fam
        ==> &1 <= lib_rlog (&D)`,
  ASM_SMT_TAC[beal_cal_tree_run]);;

let BEAL_CAL_TREE_RUN_BOUNDS = prove
 (`!k s C (D:num) g e fam.
        beal_cal_tree_run k s C D g e fam
        ==> beal_cal_tree_bounds k s D g`,
  ASM_SMT_TAC[beal_cal_tree_run]);;

let BEAL_CAL_TREE_RUN_WIDTH = prove
 (`!k s C (D:num) g e fam.
        beal_cal_tree_run k s C D g e fam
        ==> beal_width_api k C`,
  ASM_SMT_TAC[beal_cal_tree_run]);;

let BEAL_CAL_TREE_RUN_SWEEP = prove
 (`!k s C (D:num) g e fam.
        beal_cal_tree_run k s C D g e fam
        ==> beal_cal_sweep_upper k g C`,
  ASM_SMT_TAC[beal_cal_tree_run]);;

(* ------------------------------------------------------------------------- *)
(* A node: the pair (f,ix) of a frame and the width indices of the packets.  *)
(* Generic in the field type K.                                              *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_tree_node",`:beal_cal_tree_frame#(idx->num)`);;

let beal_cal_tree_node_f = new_definition
 `beal_cal_tree_node_f (x:beal_cal_tree_node) = FST x`;;

let beal_cal_tree_node_ix = new_definition
 `beal_cal_tree_node_ix (x:beal_cal_tree_node) = SND x`;;

(* x is a node on (A,J): its frame is a frame on (A,J) *)
let beal_cal_tree_node = new_definition
 `beal_cal_tree_node (k:K ring) (A:idx->bool) (J:idx->bool)
                     (x:beal_cal_tree_node) <=>
    beal_cal_tree_frame k A J (beal_cal_tree_node_f x)`;;

(* The components of an explicit node *)
let BEAL_CAL_TREE_NODE_CLAUSES = prove
 (`!(f:beal_cal_tree_frame) (ix:idx->num).
        beal_cal_tree_node_f (f,ix) = f /\ beal_cal_tree_node_ix (f,ix) = ix`,
  REWRITE_TAC[beal_cal_tree_node_f; beal_cal_tree_node_ix]);;

(* The frame of a node is a frame *)
let BEAL_CAL_TREE_NODE_F = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_node k A J x
        ==> beal_cal_tree_frame k A J (beal_cal_tree_node_f x)`,
  REWRITE_TAC[beal_cal_tree_node]);;

(* The erased node: a node x on (A,J) is a node on (A,{})                    *)
let BEAL_CAL_TREE_NODE_ERASE = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_node k A J x ==> beal_cal_tree_node k A {} x`,
  REWRITE_TAC[beal_cal_tree_node; BEAL_CAL_TREE_FRAME_ERASE]);;

(* ------------------------------------------------------------------------- *)
(* The band multiplier at a level, the band of a level, the moment           *)
(* generating function of the depths.                                        *)
(* ------------------------------------------------------------------------- *)

(* Band multiplier at a level *)
let beal_cal_tree_freq = new_definition
 `beal_cal_tree_freq (g:beal_rate) (l:num) =
    exp((beal_rate_r g (&10000) - &l) * beal_rate_r g (&50000))`;;

(* The band of a level *)
let beal_cal_tree_band = new_definition
 `beal_cal_tree_band (s:beal_input) (g:beal_rate) (l:num) =
    beal_band_scale (beal_spectral_input_band s) (beal_cal_tree_freq g l)`;;

(* The moment generating function of the depths *)
let beal_cal_tree_mgf = new_definition
 `beal_cal_tree_mgf (A:idx->bool) (g:beal_rate) (h:idx->real) =
    sum A (\i. exp(beal_rate_r g (-- &5200) *
                   (sum A (\j. h j) / &(CARD A) - h i))) /
    &(CARD A)`;;

(* The band multiplier is positive *)
let BEAL_CAL_TREE_FREQ_POS = prove
 (`!g (l:num). &0 < beal_cal_tree_freq g l`,
  REWRITE_TAC[beal_cal_tree_freq; REAL_EXP_POS_LT]);;

(* The ends of the band of a level *)
let BEAL_CAL_TREE_BAND = prove
 (`!s g (l:num).
        beal_band_lo (beal_cal_tree_band s g l) =
        beal_cal_tree_freq g l * beal_band_lo (beal_spectral_input_band s) /\
        beal_band_hi (beal_cal_tree_band s g l) =
        beal_cal_tree_freq g l * beal_band_hi (beal_spectral_input_band s)`,
  ASM_SMT_TAC[beal_cal_tree_band; BEAL_BAND_SCALE; BEAL_CAL_TREE_FREQ_POS]);;

(* The length of the band of a level *)
let BEAL_CAL_TREE_BAND_LEN = prove
 (`!s g (l:num).
        beal_band_len (beal_cal_tree_band s g l) =
        beal_band_len (beal_spectral_input_band s)`,
  ASM_SMT_TAC[beal_cal_tree_band; BEAL_BAND_LEN_SCALE; BEAL_CAL_TREE_FREQ_POS]);;

(* ------------------------------------------------------------------------- *)
(* The root, the data, the price and the gap of a node.                      *)
(* ------------------------------------------------------------------------- *)

(* The root node *)
let beal_cal_tree_run_root = new_definition
 `beal_cal_tree_run_root (k:complex ring) (g:beal_rate) fam =
    (beal_cal_tree_frame_root k (beal_rate_r g (&11000))
       (&2 * beal_packet_leaf_width k (beal_width_family_q fam)
               (beal_width_family_leaf fam (beal_rate_n g 500000))),
     (\a:idx. beal_rate_n g 500000))`;;

(* The components of the root *)
let BEAL_CAL_TREE_RUN_ROOT_CLAUSES = prove
 (`!k g fam.
        beal_cal_tree_node_f (beal_cal_tree_run_root k g fam) =
        beal_cal_tree_frame_root k (beal_rate_r g (&11000))
          (&2 * beal_packet_leaf_width k (beal_width_family_q fam)
                  (beal_width_family_leaf fam (beal_rate_n g 500000))) /\
        beal_cal_tree_node_ix (beal_cal_tree_run_root k g fam) =
        (\a. beal_rate_n g 500000)`,
  REWRITE_TAC[beal_cal_tree_run_root; BEAL_CAL_TREE_NODE_CLAUSES]);;

(* The root is a node on (A,{}), in particular for A = {ixunit} *)
let BEAL_CAL_TREE_RUN_ROOT = prove
 (`!k g fam A. beal_cal_tree_node k A {} (beal_cal_tree_run_root k g fam)`,
  REWRITE_TAC[beal_cal_tree_node; BEAL_CAL_TREE_RUN_ROOT_CLAUSES;
              BEAL_CAL_TREE_FRAME_ROOT]);;

(* The sweep data of a node: test priced at a node. Levels do not enter      *)
(* directly here; slots and widths have already been chosen.                 *)
let beal_cal_tree_run_data = new_definition
 `beal_cal_tree_run_data (g:beal_rate) (fam:beal_width_family)
                         (A:idx->bool) (J:idx->bool)
                         (x:beal_cal_tree_node) =
    (beal_width_family_packet fam (beal_cal_tree_node_ix x),
     beal_cal_tree_frame_mat (beal_cal_tree_node_f x),
     beal_cal_tree_frame_h (beal_cal_tree_node_f x),
     beal_rate_r g (&200000),
     beal_cal_tree_frame_slots J (beal_cal_tree_node_f x),
     beal_cal_tree_frame_reb (beal_cal_tree_node_f x),
     beal_cal_tree_frame_len (beal_cal_tree_node_f x),
     beal_cal_tree_frame_lo (beal_cal_tree_node_f x),
     beal_cal_tree_frame_rank (beal_cal_tree_node_f x),
     sum A (\a. beal_cal_tree_frame_h (beal_cal_tree_node_f x) a) / &(CARD A) -
     beal_rate_r g (&6000))`;;

(* The components of the data of a node *)
let BEAL_CAL_TREE_RUN_DATA_CLAUSES = prove
 (`!g (fam:beal_width_family) A J x.
        beal_cal_sweep_data_p (beal_cal_tree_run_data g fam A J x) =
        beal_width_family_packet fam (beal_cal_tree_node_ix x) /\
        beal_cal_sweep_data_mat_b (beal_cal_tree_run_data g fam A J x) =
        beal_cal_tree_frame_mat (beal_cal_tree_node_f x) /\
        beal_cal_sweep_data_h (beal_cal_tree_run_data g fam A J x) =
        beal_cal_tree_frame_h (beal_cal_tree_node_f x) /\
        beal_cal_sweep_data_top (beal_cal_tree_run_data g fam A J x) =
        beal_rate_r g (&200000) /\
        beal_cal_sweep_data_slots (beal_cal_tree_run_data g fam A J x) =
        beal_cal_tree_frame_slots J (beal_cal_tree_node_f x) /\
        beal_cal_sweep_data_reb (beal_cal_tree_run_data g fam A J x) =
        beal_cal_tree_frame_reb (beal_cal_tree_node_f x) /\
        beal_cal_sweep_data_len (beal_cal_tree_run_data g fam A J x) =
        beal_cal_tree_frame_len (beal_cal_tree_node_f x) /\
        beal_cal_sweep_data_lo (beal_cal_tree_run_data g fam A J x) =
        beal_cal_tree_frame_lo (beal_cal_tree_node_f x) /\
        beal_cal_sweep_data_rank (beal_cal_tree_run_data g fam A J x) =
        beal_cal_tree_frame_rank (beal_cal_tree_node_f x) /\
        beal_cal_sweep_data_base (beal_cal_tree_run_data g fam A J x) =
        sum A (\a. beal_cal_tree_frame_h (beal_cal_tree_node_f x) a) /
        &(CARD A) -
        beal_rate_r g (&6000)`,
  REWRITE_TAC[beal_cal_tree_run_data; BEAL_CAL_SWEEP_DATA_CLAUSES]);;

(* The data of a node are sweep data *)
let BEAL_CAL_TREE_RUN_DATA = prove
 (`!(k:K ring) g fam A J x.
        beal_width_family k fam /\ FINITE J /\ beal_cal_tree_node k A J x
        ==> beal_cal_sweep_data k (beal_width_family_q fam) A J
              (beal_cal_tree_run_data g fam A J x)`,
  ASM_SMT_TAC[beal_cal_tree_node; beal_cal_sweep_data;
    BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_WIDTH_FAMILY_PACKET;
    BEAL_CAL_TREE_FRAME_MAT_INTEGER; BEAL_CAL_TREE_FRAME_SLOTS;
    BEAL_CAL_TREE_FRAME_REB]);;

(* The prediction of the data is the prediction of the frame                 *)
let BEAL_CAL_TREE_RUN_DATA_PRED = prove
 (`!(k:K ring) g fam A J x.
        beal_cal_sweep_data_pred k A J (beal_cal_tree_run_data g fam A J x) =
        beal_cal_tree_frame_pred k A J (beal_cal_tree_node_f x)
                                 (beal_rate_r g (&200000))`,
  REWRITE_TAC[beal_cal_tree_run_data; BEAL_CAL_TREE_FRAME_PRED_SWEEP]);;

(* The denominator of the price *)
let beal_cal_tree_run_denom = new_definition
 `beal_cal_tree_run_denom (fam:beal_width_family) (A:idx->bool) =
    beal_angle_omega (beal_width_family_angle fam) *
    &(beal_width_family_q fam) * &(CARD A)`;;

(* The normalized price of a node *)
let beal_cal_tree_run_price = new_definition
 `beal_cal_tree_run_price
     (k:complex ring)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
     (g:beal_rate) fam (A:idx->bool) (J:idx->bool) x =
    C (beal_packet_env A
         (beal_cal_sweep_data_p (beal_cal_tree_run_data g fam A J x)))
      (beal_cal_sweep_data_test k (beal_width_family_q fam) A
         (beal_cal_tree_run_data g fam A J x)) /
    beal_cal_tree_run_denom fam A`;;

(* The price of a node in terms of its frame and of the packet               *)
let BEAL_CAL_TREE_RUN_PRICE = prove
 (`!k C g fam A J x.
        beal_cal_tree_run_price k C g fam A J x =
        C (beal_packet_env A
             (beal_width_family_packet fam (beal_cal_tree_node_ix x)))
          (beal_wp_test_add
             (beal_packet_markers k (beal_width_family_q fam) A
                (beal_width_family_packet fam (beal_cal_tree_node_ix x))
                (beal_cal_tree_frame_slots J (beal_cal_tree_node_f x))
                (beal_rate_r g (&200000)))
             (beal_packet_taps k (beal_width_family_q fam) A
                (beal_width_family_packet fam (beal_cal_tree_node_ix x))
                (beal_cal_tree_frame_mat (beal_cal_tree_node_f x))
                (beal_cal_tree_frame_h (beal_cal_tree_node_f x)) 0)) /
        (beal_angle_omega (beal_width_family_angle fam) *
         &(beal_width_family_q fam) * &(CARD A))`,
  REWRITE_TAC[beal_cal_tree_run_price; beal_cal_sweep_data_test;
              BEAL_CAL_TREE_RUN_DATA_CLAUSES; beal_cal_tree_run_denom]);;

(* The gap of a node *)
let beal_cal_tree_run_gap = new_definition
 `beal_cal_tree_run_gap
     (k:complex ring)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
     (g:beal_rate) fam (A:idx->bool) (J:idx->bool) x =
    beal_cal_tree_run_price k C g fam A J x -
    beal_cal_tree_frame_pred k A J (beal_cal_tree_node_f x)
                             (beal_rate_r g (&200000))`;;

(* ------------------------------------------------------------------------- *)
(* The invariant of a node at a level (a conjunction with one projection     *)
(* per conjunct). The tags witness that each label is for a particular band  *)
(* and conjugation, with no such pair used twice.                            *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_run_valid = new_definition
 `beal_cal_tree_run_valid (k:complex ring) (s:beal_input) (g:beal_rate)
                          fam (A:idx->bool) (J:idx->bool) (l:num) x <=>
    l <= beal_rate_n g 10000 /\
    beal_cal_tree_frame_sound k A J (beal_cal_tree_node_f x) /\
    (!a. a IN A
         ==> beal_rate_n g 500000 <= beal_cal_tree_node_ix x a /\
             beal_cal_tree_node_ix x a <= beal_rate_n g 500000 + 2 * l) /\
    (!a. a IN A
         ==> beal_cal_tree_frame_scale (beal_cal_tree_node_f x) a =
             &2 * beal_packet_leaf_width k (beal_width_family_q fam)
                    (beal_width_family_leaf fam
                       (beal_cal_tree_node_ix x a))) /\
    (?tag:idx->num.
        (!j. j IN J
             ==> tag j < l /\
                 beal_packet_slot_band
                   (beal_cal_rebate_slot
                      (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j)) =
                 beal_cal_tree_band s g (tag j)) /\
        (!j j'. j IN J /\ j' IN J /\ tag j = tag j' /\
                beal_packet_slot_sigma
                  (beal_cal_rebate_slot
                     (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j)) =
                beal_packet_slot_sigma
                  (beal_cal_rebate_slot
                     (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j'))
                ==> j = j')) /\
    (!sg a. sg IN complex_embeddings k /\ a IN A
            ==> abs(beal_cal_tree_frame_len (beal_cal_tree_node_f x) sg a -
                    &2 * beal_packet_leaf_width k (beal_width_family_q fam)
                           (beal_width_family_leaf fam
                              (beal_rate_n g 500000))) <=
                &l * beal_rate_r g (&1)) /\
    (!a. a IN A
         ==> abs(beal_cal_tree_frame_h (beal_cal_tree_node_f x) a -
                 beal_rate_r g (&11000)) <=
             &l * beal_rate_r g (&1)) /\
    (!j a. j IN J /\ a IN A
           ==> abs(beal_cal_rebate_f
                     (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j) a -
                   beal_rate_r g (&11000)) <=
               &l * beal_rate_r g (&1)) /\
    beal_cal_tree_mgf A g (beal_cal_tree_frame_h (beal_cal_tree_node_f x)) <=
    exp(&l * beal_rate_r g (-- &10100))`;;

let BEAL_CAL_TREE_RUN_VALID_LEVEL = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> l <= beal_rate_n g 10000`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

let BEAL_CAL_TREE_RUN_VALID_SOUND = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> beal_cal_tree_frame_sound k A J (beal_cal_tree_node_f x)`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

let BEAL_CAL_TREE_RUN_VALID_IX = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> (!a. a IN A
                 ==> beal_rate_n g 500000 <= beal_cal_tree_node_ix x a /\
                     beal_cal_tree_node_ix x a <= beal_rate_n g 500000 + 2 * l)`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

let BEAL_CAL_TREE_RUN_VALID_SCALE = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> (!a. a IN A
                 ==> beal_cal_tree_frame_scale (beal_cal_tree_node_f x) a =
                     &2 * beal_packet_leaf_width k (beal_width_family_q fam)
                            (beal_width_family_leaf fam
                               (beal_cal_tree_node_ix x a)))`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

let BEAL_CAL_TREE_RUN_VALID_TAGS = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> (?tag:idx->num.
                (!j. j IN J
                     ==> tag j < l /\
                         beal_packet_slot_band
                           (beal_cal_rebate_slot
                              (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j)) =
                         beal_cal_tree_band s g (tag j)) /\
                (!j j'. j IN J /\ j' IN J /\ tag j = tag j' /\
                        beal_packet_slot_sigma
                          (beal_cal_rebate_slot
                             (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j)) =
                        beal_packet_slot_sigma
                          (beal_cal_rebate_slot
                             (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j'))
                        ==> j = j'))`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

let BEAL_CAL_TREE_RUN_VALID_LEN = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> (!sg a. sg IN complex_embeddings k /\ a IN A
                    ==> abs(beal_cal_tree_frame_len (beal_cal_tree_node_f x) sg a -
                            &2 * beal_packet_leaf_width k (beal_width_family_q fam)
                                   (beal_width_family_leaf fam
                                      (beal_rate_n g 500000))) <=
                        &l * beal_rate_r g (&1))`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

let BEAL_CAL_TREE_RUN_VALID_H = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> (!a. a IN A
                 ==> abs(beal_cal_tree_frame_h (beal_cal_tree_node_f x) a -
                         beal_rate_r g (&11000)) <=
                     &l * beal_rate_r g (&1))`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

let BEAL_CAL_TREE_RUN_VALID_REBATE = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> (!j a. j IN J /\ a IN A
                   ==> abs(beal_cal_rebate_f
                             (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j) a -
                           beal_rate_r g (&11000)) <=
                       &l * beal_rate_r g (&1))`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

let BEAL_CAL_TREE_RUN_VALID_MOMENT = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> beal_cal_tree_mgf A g (beal_cal_tree_frame_h (beal_cal_tree_node_f x)) <=
            exp(&l * beal_rate_r g (-- &10100))`,
  ASM_SMT_TAC[beal_cal_tree_run_valid]);;

(* ------------------------------------------------------------------------- *)
(* The snapshot, the child, the baseline price.                              *)
(* ------------------------------------------------------------------------- *)

(* The snapshot for pricing moves. Packet width indices increment by 1       *)
(* or 2.                                                                     *)
let beal_cal_tree_run_snap = new_definition
 `beal_cal_tree_run_snap (g:beal_rate) fam (J:idx->bool) (l:num) x =
    ((beal_width_family_packet fam
        (\i. beal_cal_tree_node_ix x (ixfst i) + beal_cal_tree_inc (ixsnd i)),
      beal_cal_tree_frame_mat (beal_cal_tree_node_f x),
      beal_cal_tree_frame_h (beal_cal_tree_node_f x),
      beal_cal_tree_frame_slots J (beal_cal_tree_node_f x),
      beal_cal_tree_freq g l,
      beal_rate_r g (&200000)):beal_cal_state)`;;

(* The components of the snapshot *)
let BEAL_CAL_TREE_RUN_SNAP_CLAUSES = prove
 (`!g fam J (l:num) x.
        beal_cal_state_p (beal_cal_tree_run_snap g fam J l x) =
        beal_width_family_packet fam
          (\i. beal_cal_tree_node_ix x (ixfst i) +
               beal_cal_tree_inc (ixsnd i)) /\
        beal_cal_state_mat_b (beal_cal_tree_run_snap g fam J l x) =
        beal_cal_tree_frame_mat (beal_cal_tree_node_f x) /\
        beal_cal_state_d (beal_cal_tree_run_snap g fam J l x) =
        beal_cal_tree_frame_h (beal_cal_tree_node_f x) /\
        beal_cal_state_old (beal_cal_tree_run_snap g fam J l x) =
        beal_cal_tree_frame_slots J (beal_cal_tree_node_f x) /\
        beal_cal_state_kappa (beal_cal_tree_run_snap g fam J l x) =
        beal_cal_tree_freq g l /\
        beal_cal_state_top (beal_cal_tree_run_snap g fam J l x) =
        beal_rate_r g (&200000)`,
  REWRITE_TAC[beal_cal_tree_run_snap; BEAL_CAL_STATE_CLAUSES]);;

(* The snapshot is a state                                                   *)
let BEAL_CAL_TREE_RUN_SNAP = prove
 (`!k s g fam A J (l:num) x.
        beal_width_family k fam /\ FINITE J /\ beal_cal_tree_node k A J x
        ==> beal_cal_state k s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x)`,
  ASM_SMT_TAC[beal_cal_tree_node; beal_cal_tree_run_snap; BEAL_CAL_STATE_TUPLE;
    BEAL_CAL_TREE_FREQ_POS; BEAL_WIDTH_FAMILY_PACKET;
    BEAL_CAL_TREE_FRAME_MAT_INTEGER; BEAL_CAL_TREE_FRAME_SLOTS]);;

(* The band of the snapshot is the band of the level *)
let BEAL_CAL_TREE_RUN_SNAP_BAND = prove
 (`!s g fam J (l:num) x.
        beal_cal_state_band s (beal_cal_tree_run_snap g fam J l x) =
        beal_cal_tree_band s g l`,
  REWRITE_TAC[beal_cal_state_band; beal_cal_tree_band;
              BEAL_CAL_TREE_RUN_SNAP_CLAUSES]);;

(* The child for one move (accepts non-bounded moves too, which need not     *)
(* give valid children)                                                      *)
let beal_cal_tree_run_child = new_definition
 `beal_cal_tree_run_child (k:complex ring) (s:beal_input) (D:num)
                          (g:beal_rate) (A:idx->bool) (l:num) x
                          (a:beal_cal_tree_move) =
    (beal_cal_tree_frame_tensor k A
       (beal_cal_letter (beal_spectral_input_m s))
       (beal_cal_tree_node_f x)
       (beal_cal_tree_move_frame k s D a (beal_cal_tree_band s g l)),
     (\i. beal_cal_tree_node_ix x (ixfst i) + beal_cal_tree_inc (ixsnd i)))`;;

(* The components of the child *)
let BEAL_CAL_TREE_RUN_CHILD_CLAUSES = prove
 (`!k s (D:num) g A (l:num) x a.
        beal_cal_tree_node_f (beal_cal_tree_run_child k s D g A l x a) =
        beal_cal_tree_frame_tensor k A
          (beal_cal_letter (beal_spectral_input_m s))
          (beal_cal_tree_node_f x)
          (beal_cal_tree_move_frame k s D a (beal_cal_tree_band s g l)) /\
        beal_cal_tree_node_ix (beal_cal_tree_run_child k s D g A l x a) =
        (\i. beal_cal_tree_node_ix x (ixfst i) + beal_cal_tree_inc (ixsnd i))`,
  REWRITE_TAC[beal_cal_tree_run_child; BEAL_CAL_TREE_NODE_CLAUSES]);;

(* The child of a node on (A,J) for a move is a node *)
let BEAL_CAL_TREE_RUN_CHILD = prove
 (`!k emb s (D:num) g A J (l:num) x a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\ FINITE A /\
        beal_cal_tree_node k A J x /\ beal_cal_tree_move k s D a
        ==> beal_cal_tree_node k (beal_cal_state_ix s A)
              (ixsum J (beal_cal_tree_gal k))
              (beal_cal_tree_run_child k s D g A l x a)`,
  ASM_SMT_TAC[beal_cal_tree_node; BEAL_CAL_TREE_RUN_CHILD_CLAUSES; beal_cal_state_ix;
    BEAL_CAL_TREE_FRAME_TENSOR; BEAL_CAL_LETTER_FINITE; BEAL_CAL_TREE_MOVE_FRAME]);;

(* The index sets of a child: both are finite, the first is not empty        *)
let BEAL_CAL_TREE_RUN_CHILD_IX = prove
 (`!(k:complex ring) s A J.
        number_field k /\ FINITE A /\ ~(A = {}) /\ FINITE J
        ==> FINITE (beal_cal_state_ix s A) /\
            ~(beal_cal_state_ix s A = {}) /\
            FINITE (ixsum J (beal_cal_tree_gal k))`,
  ASM_SMT_TAC[BEAL_CAL_STATE_IX_FINITE; CARD_EQ_0;
    TR_BASIC_FINITE_IXSUM; BEAL_CAL_TREE_GAL_FINITE]);;

(* Baseline price to use on the snapshot: the parent price with a simple     *)
(* width adjustment, using the deepened packet family                        *)
let beal_cal_tree_run_ref_price = new_definition
 `beal_cal_tree_run_ref_price
     (k:complex ring) (s:beal_input)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
     (D:num) (g:beal_rate) fam (A:idx->bool) (J:idx->bool) x =
    &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
    beal_cal_tree_run_price k C g fam A J x +
    sum A (\j. beal_cal_tree_frame_h (beal_cal_tree_node_f x) j) / &(CARD A) *
    &(extension_degree (subfield_generated k {},k) I) *
    sum (beal_cal_letter (beal_spectral_input_m s))
        (\i. beal_cal_tree_shift D i)`;;

(* ------------------------------------------------------------------------- *)
(* The gaps of the valid nodes of a level; the chosen nodes.                 *)
(* ------------------------------------------------------------------------- *)

(* The gaps of the valid nodes at the level l *)
let beal_cal_tree_run_heights = new_definition
 `beal_cal_tree_run_heights
     (k:complex ring) (s:beal_input)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
     (g:beal_rate) fam (l:num) =
    {y | ?A J x. FINITE A /\ ~(A = {}) /\ FINITE J /\
                 beal_cal_tree_node k A J x /\
                 beal_cal_tree_run_valid k s g fam A J l x /\
                 y = beal_cal_tree_run_gap k C g fam A J x}`;;

(* The elements of beal_cal_tree_run_heights k s C g fam l *)
let BEAL_CAL_TREE_RUN_HEIGHTS = prove
 (`!k s C g fam (l:num) y.
        y IN beal_cal_tree_run_heights k s C g fam l <=>
        ?A J x. FINITE A /\ ~(A = {}) /\ FINITE J /\
                beal_cal_tree_node k A J x /\
                beal_cal_tree_run_valid k s g fam A J l x /\
                y = beal_cal_tree_run_gap k C g fam A J x`,
  REWRITE_TAC[beal_cal_tree_run_heights; IN_ELIM_THM]);;

(* The gap of a valid node is in beal_cal_tree_run_heights k s C g fam l     *)
let BEAL_CAL_TREE_RUN_HEIGHTS_GAP = prove
 (`!k s C g fam A J (l:num) x.
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_run_valid k s g fam A J l x
        ==> beal_cal_tree_run_gap k C g fam A J x IN
            beal_cal_tree_run_heights k s C g fam l`,
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_HEIGHTS]);;

(* The chosen nodes *)
let beal_cal_tree_run_chosen = new_definition
 `beal_cal_tree_run_chosen
     (k:complex ring) (s:beal_input)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
     (g:beal_rate) fam (A:idx->bool) (J:idx->bool) (l:num) x <=>
    beal_cal_tree_run_valid k s g fam A J l x /\
    l < beal_rate_n g 10000 /\
    (!y. y IN beal_cal_tree_run_heights k s C g fam (l + 1)
         ==> y <= beal_cal_tree_run_gap k C g fam A J x +
                  beal_rate_r g (-- &2000))`;;

let BEAL_CAL_TREE_RUN_CHOSEN_VALID = prove
 (`!k s C g fam A J (l:num) x.
        beal_cal_tree_run_chosen k s C g fam A J l x
        ==> beal_cal_tree_run_valid k s g fam A J l x`,
  ASM_SMT_TAC[beal_cal_tree_run_chosen]);;

let BEAL_CAL_TREE_RUN_CHOSEN_ROOM = prove
 (`!k s C g fam A J (l:num) x.
        beal_cal_tree_run_chosen k s C g fam A J l x
        ==> l < beal_rate_n g 10000`,
  ASM_SIMP_TAC[beal_cal_tree_run_chosen]);;

let BEAL_CAL_TREE_RUN_CHOSEN_NEXT = prove
 (`!k s C g fam A J (l:num) x.
        beal_cal_tree_run_chosen k s C g fam A J l x
        ==> (!y. y IN beal_cal_tree_run_heights k s C g fam (l + 1)
                 ==> y <= beal_cal_tree_run_gap k C g fam A J x +
                          beal_rate_r g (-- &2000))`,
  ASM_SIMP_TAC[beal_cal_tree_run_chosen]);;

(* ------------------------------------------------------------------------- *)
(* Selection target, without parent-node data: the test and the charge of a  *)
(* move at a state, and the certificate of a snapshot.                       *)
(* ------------------------------------------------------------------------- *)

(* The test of a move at a state *)
let beal_cal_tree_move_test = new_definition
 `beal_cal_tree_move_test (k:complex ring) (s:beal_input) (q:num)
                          (A:idx->bool) (st:beal_cal_state)
                          (a:beal_cal_tree_move) =
    beal_wp_test_add
      (if beal_cal_tree_move_mark a then beal_cal_state_marks k s q A st
       else beal_cal_state_old_marks k s q A st)
      (beal_cal_state_taps k s q A st (beal_cal_tree_move_act a))`;;

(* Additional predicted price for one move *)
let beal_cal_tree_move_charge = new_definition
 `beal_cal_tree_move_charge (k:complex ring) (s:beal_input) (q:num)
                            (A:idx->bool) (st:beal_cal_state)
                            (a:beal_cal_tree_move) =
    beal_cal_state_b k s q A st *
    sum (beal_cal_letter (beal_spectral_input_m s))
        (\i. beal_cal_act_h (beal_cal_tree_move_act a) i) +
    beal_cal_act_vol_pred k (beal_spectral_input_m s)
      (beal_cal_tree_move_act a) (beal_cal_tree_move_vol a) +
    (if beal_cal_tree_move_mark a
     then &2 * &(extension_degree (subfield_generated k {},k) I) *
          beal_band_len (beal_spectral_input_band s) *
          (beal_cal_state_top st -
           sum A (\x. beal_cal_state_d st x) / &(CARD A) -
           beal_cal_tree_move_t a)
     else &0)`;;

(* ------------------------------------------------------------------------- *)
(* Snapshot and price certificate (a conjunction with one projection per     *)
(* conjunct; the first conjunct is beal_cal_state_regular).                  *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_sharp = new_definition
 `beal_cal_tree_sharp
     (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
     (st:beal_cal_state)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
     (D:num) (g:beal_rate) (e:real) (base:real) <=>
    beal_cal_state_regular k s q A st g e /\
    (?n:num. ring_divides (ring_of_integers k)
               (ring_of_num (ring_of_integers k) D)
               (ring_pow (ring_of_integers k)
                  (beal_packet_stage_delta
                     (beal_packet_stage (beal_cal_state_p st))) n)) /\
    base - beal_rate_r g (-- &1500) <=
    beal_cal_state_res_net k s q A st C (beal_cal_act_idle k) (D EXP 2)
      (beal_rate_r g (&500000)) /\
    (!a. beal_cal_tree_move k s D a /\ beal_cal_tree_move_small k s D a g
         ==> beal_cal_state_cost s q A st C
               (beal_cal_tree_move_test k s q A st a) <=
             base + beal_cal_tree_move_charge k s q A st a +
             beal_rate_r g (-- &1500)) /\
    (!a. beal_cal_tree_move k s D a /\ beal_cal_tree_move_small k s D a g /\
         beal_cal_tree_move_mark a
         ==> beal_cal_state_cost s q A st C
               (beal_cal_state_taps k s q A st (beal_cal_tree_move_act a)) <=
             base + beal_cal_tree_move_charge k s q A st a -
             beal_cal_state_budget k s A st + beal_rate_r g (&30000))`;;

let BEAL_CAL_TREE_SHARP_REGULAR = prove
 (`!k s (q:num) A st C (D:num) g e base.
        beal_cal_tree_sharp k s q A st C D g e base
        ==> beal_cal_state_regular k s q A st g e`,
  ASM_SMT_TAC[beal_cal_tree_sharp]);;

let BEAL_CAL_TREE_SHARP_DVD_POW = prove
 (`!k s (q:num) A st C (D:num) g e base.
        beal_cal_tree_sharp k s q A st C D g e base
        ==> (?n:num. ring_divides (ring_of_integers k)
                       (ring_of_num (ring_of_integers k) D)
                       (ring_pow (ring_of_integers k)
                          (beal_packet_stage_delta
                             (beal_packet_stage (beal_cal_state_p st))) n))`,
  ASM_SMT_TAC[beal_cal_tree_sharp]);;

let BEAL_CAL_TREE_SHARP_LOWER = prove
 (`!k s (q:num) A st C (D:num) g e base.
        beal_cal_tree_sharp k s q A st C D g e base
        ==> base - beal_rate_r g (-- &1500) <=
            beal_cal_state_res_net k s q A st C (beal_cal_act_idle k) (D EXP 2)
              (beal_rate_r g (&500000))`,
  ASM_SMT_TAC[beal_cal_tree_sharp]);;

let BEAL_CAL_TREE_SHARP_UPPER = prove
 (`!k s (q:num) A st C (D:num) g e base.
        beal_cal_tree_sharp k s q A st C D g e base
        ==> (!a. beal_cal_tree_move k s D a /\ beal_cal_tree_move_small k s D a g
                 ==> beal_cal_state_cost s q A st C
                       (beal_cal_tree_move_test k s q A st a) <=
                     base + beal_cal_tree_move_charge k s q A st a +
                     beal_rate_r g (-- &1500))`,
  ASM_SMT_TAC[beal_cal_tree_sharp]);;

let BEAL_CAL_TREE_SHARP_BARE = prove
 (`!k s (q:num) A st C (D:num) g e base.
        beal_cal_tree_sharp k s q A st C D g e base
        ==> (!a. beal_cal_tree_move k s D a /\ beal_cal_tree_move_small k s D a g /\
                 beal_cal_tree_move_mark a
                 ==> beal_cal_state_cost s q A st C
                       (beal_cal_state_taps k s q A st (beal_cal_tree_move_act a)) <=
                     base + beal_cal_tree_move_charge k s q A st a -
                     beal_cal_state_budget k s A st + beal_rate_r g (&30000))`,
  ASM_SMT_TAC[beal_cal_tree_sharp]);;

type_invention_error := false;;
