(* ========================================================================= *)
(* A calibration state (a snapshot): a packet over the pairs of an element   *)
(* of A and a letter, a priming basis and basal depths on A, the old marker  *)
(* slots and the frequency scale of the current level; its marker and tap    *)
(* tests, its normalizations, and the scale conditions                       *)
(* beal_cal_state_regular.                                                   *)
(*                                                                           *)
(*   :beal_cal_state                 the states: the tuples                  *)
(*                                   (P,B,d,old,kappa,top); validity         *)
(*                                   beal_cal_state k s q A st               *)
(*   beal_cal_state_p st, _state_mat_b st, _state_d st, _state_old st,       *)
(*   _state_kappa st, _state_top st  the components P, B, d, old, kappa, top *)
(*   beal_cal_state_ix s A           the index set of the packet of a state  *)
(*   beal_cal_current_slots k s D i  the current slots                       *)
(*   beal_cal_state_band s st        the current band                        *)
(*   beal_cal_state_old_slots st j, beal_cal_state_new_slots k s st j        *)
(*                                   the old and the new slots at the index  *)
(*                                   j                                       *)
(*   beal_cal_state_denom q A st     the normalization of system costs       *)
(*   beal_cal_state_old_marks k s q A st, _state_new_marks, _state_marks     *)
(*                                   the marker tests                        *)
(*   beal_cal_state_taps k s q A st a                                        *)
(*                                   the exact taps after the priming basis  *)
(*                                   and the current move a                  *)
(*   beal_cal_state_reserve k s q A st a m H                                 *)
(*                                   the reserve after the priming basis and *)
(*                                   the current move                        *)
(*   beal_cal_state_res_cost k s A st a m H                                  *)
(*                                   the capacity increment from the exact   *)
(*                                   taps to the reserve                     *)
(*   beal_cal_state_h A st           the mean number of old markers per      *)
(*                                   packet per leaf                         *)
(*   beal_cal_state_width k q A st   the average X packet width              *)
(*   beal_cal_state_budget k s A st  the budget for all markers              *)
(*   beal_cal_state_b k s q A st     the effective coefficient per depth     *)
(*   beal_cal_state_regular k s q A st g e                                   *)
(*                                   the scale conditions                    *)
(* The priming basis B is beal_cal_state_mat_b; beal_cal_state_b is the      *)
(* effective coefficient per depth.                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The field is a subfield of the complex numbers, k:complex ring, and     *)
(*   s:beal_input (Beal/beal_spectral.ml): a state depends on s, so          *)
(*   everything in this file is at the type complex. The type abbreviation   *)
(*   beal_cal_state has no type variable and can annotate a variable.        *)
(* - A state is a TUPLE st = (P,B,d,old,kappa,top) with the validity         *)
(*   predicate beal_cal_state k s q A st (for an explicit tuple:             *)
(*   BEAL_CAL_STATE_TUPLE, with which                                        *)
(*   Beal/beal_calibration_tree_definitions.ml builds states), whose         *)
(*   conjuncts are the types of the components (P a packet on                *)
(*   beal_cal_state_ix s A; B integral on A; old x a multiset of slots for   *)
(*   x IN A) and 0 < kappa. A:idx->bool is the index set; FINITE A is a      *)
(*   hypothesis of the statements that need it, and is not part of the       *)
(*   predicate.                                                              *)
(* - The index set of the packet, the pairs of an element of A and a letter, *)
(*   is beal_cal_state_ix s A = ixprod A (beal_cal_letter                    *)
(*   (beal_spectral_input_m s)); an index is a code j with the components    *)
(*   ixfst j, ixsnd j, and the pair of x and i is ixpair x i. The            *)
(*   environment of the packet is beal_packet_env (beal_cal_state_ix s A)    *)
(*   (beal_cal_state_p st) and its assignments are beal_packet_assign of     *)
(*   the same arguments: no new constants, so that the statements of         *)
(*   Beal/beal_packet.ml and Beal/beal_packet_laws.ml apply as they stand.   *)
(* - Multisets of slots are multiplicity functions (Beal/beal_packet.ml):    *)
(*   beal_cal_current_slots k s D i is the indicator of the slots (ta,D)     *)
(*   with ta in the Galois group and i = ixinl (ixinl                        *)
(*   (beal_spectral_input_slot_ix s ta)); the number of elements of a        *)
(*   multiset mm is nsum (:slot) mm; that z is a member of old x is          *)
(*   ~(old x z = 0).                                                         *)
(* - The Kronecker product of the priming basis and the matrix of an action  *)
(*   is beal_cal_mat_kron over the ring ring_of_integers k                   *)
(*   (Beal/beal_calibration_support_matrix.ml); the last argument of         *)
(*   beal_packet_taps is always written (0 in beal_cal_state_taps).          *)
(* - Expectations over A are sum A f / &(CARD A) (0 for A empty); the        *)
(*   degree of the field over Q is extension_degree                          *)
(*   (subfield_generated k {},k) I; the number of letters is                 *)
(*   CARD (beal_cal_letter ..) (= 2 m + 8); the powers of a rate g are       *)
(*   beal_rate_r g (&n) (integer argument) and beal_rate_n g n; membership   *)
(*   in a closed interval is a pair of inequalities.                         *)
(* - The logarithm of m in beal_cal_state_res_cost is lib_rlog (&m), defined *)
(*   for every m (it is log (&m) for 0 < m: LIB_RLOG_NUM).                   *)
(* The statements: the tuple (BEAL_CAL_STATE_CLAUSES, _STATE_TUPLE) and the  *)
(* types of the components (BEAL_CAL_STATE_PACKET, _STATE_MAT_B_INTEGER,     *)
(* _STATE_OLD, _STATE_KAPPA_POS); the index set (BEAL_CAL_STATE_IX_FINITE,   *)
(* BEAL_CAL_IN_STATE_IX); the carrier of the environment of the packet is    *)
(* finite and not empty (BEAL_CAL_STATE_ENV_FINITE: what every statement     *)
(* about costs of tests on that environment needs); the band                 *)
(* (BEAL_CAL_STATE_BAND); the typing of the multisets and of the tests       *)
(* (BEAL_CAL_CURRENT_SLOTS, BEAL_CAL_STATE_OLD_SLOTS, _NEW_SLOTS,            *)
(* _OLD_MARKS, _NEW_MARKS, _MARKS, _TAPS, _RESERVE); ten of the eleven       *)
(* conjuncts of beal_cal_state_regular (BEAL_CAL_STATE_REGULAR_D_BOUNDS,     *)
(* _TOP, _Q_LO, _ETA, _WIDTH_LE, _WIDTH_FLAT, _SHAPED, _COUNT, _LEN, _FREQ). *)
(* Inputs: Beal/beal_packet.ml (packets, slots, markers, taps),              *)
(* Beal/beal_calibration_move.ml (letters, actions), Beal/beal_rate.ml       *)
(* (rates), Beal/beal_spectral.ml (the input),                               *)
(* Beal/beal_calibration_support_matrix.ml (the Kronecker product).          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 52 of the 53 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet.ml";;
needs "Beal/beal_calibration_move.ml";;
needs "Beal/beal_rate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A calibration snapshot with past data and a current band: the tuple       *)
(* (P,B,d,old,kappa,top). The index A carries the other tensor factors       *)
(* (outside the current level).                                              *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_state",
 `:(beal_angle#(complex#(num->num->complex))#
    (idx->(idx->bool)#(idx->num->complex)))#
   (idx->idx->complex)#(idx->real)#
   (idx->(complex->complex)#beal_band->num)#real#real`);;

let beal_cal_state_p = new_definition
 `beal_cal_state_p (st:beal_cal_state) = FST st`;;

(* B: priming basis on the A-index *)
let beal_cal_state_mat_b = new_definition
 `beal_cal_state_mat_b (st:beal_cal_state) = FST(SND st)`;;

(* d: basal tap depths *)
let beal_cal_state_d = new_definition
 `beal_cal_state_d (st:beal_cal_state) = FST(SND(SND st))`;;

(* old: priming marker slots, the same for all letters in the current        *)
(* factor                                                                    *)
let beal_cal_state_old = new_definition
 `beal_cal_state_old (st:beal_cal_state) = FST(SND(SND(SND st)))`;;

(* kappa: frequency scale for the current level *)
let beal_cal_state_kappa = new_definition
 `beal_cal_state_kappa (st:beal_cal_state) = FST(SND(SND(SND(SND st))))`;;

(* top: marker depth *)
let beal_cal_state_top = new_definition
 `beal_cal_state_top (st:beal_cal_state) = SND(SND(SND(SND(SND st))))`;;

(* The index set of the packet of a state: the pairs of an element of A and  *)
(* a letter                                                                  *)
let beal_cal_state_ix = new_definition
 `beal_cal_state_ix (s:beal_input) (A:idx->bool) =
    ixprod A (beal_cal_letter (beal_spectral_input_m s))`;;

(* The validity of a state: the types of the components P, B, old, and       *)
(* 0 < kappa                                                                 *)
let beal_cal_state = new_definition
 `beal_cal_state (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                 (st:beal_cal_state) <=>
    beal_packet k q (beal_cal_state_ix s A) (beal_cal_state_p st) /\
    (!x y. x IN A /\ y IN A
           ==> beal_cal_state_mat_b st x y IN
               ring_carrier (ring_of_integers k)) /\
    (!x. x IN A ==> beal_packet_slots k (beal_cal_state_old st x)) /\
    &0 < beal_cal_state_kappa st`;;

(* The components of an explicit state *)
let BEAL_CAL_STATE_CLAUSES = prove
 (`!P B d old kappa top.
        beal_cal_state_p (P,B,d,old,kappa,top) = P /\
        beal_cal_state_mat_b (P,B,d,old,kappa,top) = B /\
        beal_cal_state_d (P,B,d,old,kappa,top) = d /\
        beal_cal_state_old (P,B,d,old,kappa,top) = old /\
        beal_cal_state_kappa (P,B,d,old,kappa,top) = kappa /\
        beal_cal_state_top (P,B,d,old,kappa,top) = top`,
  REWRITE_TAC[beal_cal_state_p; beal_cal_state_mat_b; beal_cal_state_d;
              beal_cal_state_old; beal_cal_state_kappa; beal_cal_state_top]);;

(* The validity of an explicit state *)
let BEAL_CAL_STATE_TUPLE = prove
 (`!k s q A P B d old kappa top.
        beal_cal_state k s q A (P,B,d,old,kappa,top) <=>
        beal_packet k q (beal_cal_state_ix s A) P /\
        (!x y. x IN A /\ y IN A
               ==> B x y IN ring_carrier (ring_of_integers k)) /\
        (!x. x IN A ==> beal_packet_slots k (old x)) /\
        &0 < kappa`,
  REWRITE_TAC[beal_cal_state; BEAL_CAL_STATE_CLAUSES]);;

(* The type of the component P *)
let BEAL_CAL_STATE_PACKET = prove
 (`!k s q A st.
        beal_cal_state k s q A st
        ==> beal_packet k q (beal_cal_state_ix s A) (beal_cal_state_p st)`,
  SIMP_TAC[beal_cal_state]);;

(* The type of the component B *)
let BEAL_CAL_STATE_MAT_B_INTEGER = prove
 (`!k s q A st x y.
        beal_cal_state k s q A st /\ x IN A /\ y IN A
        ==> beal_cal_state_mat_b st x y IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_state]);;

(* The type of the component old *)
let BEAL_CAL_STATE_OLD = prove
 (`!k s q A st x.
        beal_cal_state k s q A st /\ x IN A
        ==> beal_packet_slots k (beal_cal_state_old st x)`,
  SIMP_TAC[beal_cal_state]);;

let BEAL_CAL_STATE_KAPPA_POS = prove
 (`!k s q A st. beal_cal_state k s q A st ==> &0 < beal_cal_state_kappa st`,
  SIMP_TAC[beal_cal_state]);;

(* The index set of the packet is finite; its cardinality *)
let BEAL_CAL_STATE_IX_FINITE = prove
 (`!s A. FINITE A
         ==> FINITE (beal_cal_state_ix s A) /\
             CARD (beal_cal_state_ix s A) =
             CARD A * (2 * beal_spectral_input_m s + 8)`,
  SIMP_TAC[beal_cal_state_ix; TR_BASIC_FINITE_IXPROD; TR_BASIC_CARD_IXPROD;
           BEAL_CAL_LETTER_FINITE]);;

(* The elements of the index set of the packet *)
let BEAL_CAL_IN_STATE_IX = prove
 (`!s A x i. ixpair x i IN beal_cal_state_ix s A <=>
             x IN A /\ i IN beal_cal_letter (beal_spectral_input_m s)`,
  REWRITE_TAC[beal_cal_state_ix; TR_BASIC_IXPAIR_IN_IXPROD]);;

(* The carrier of the environment of the packet is finite and nonempty (what *)
(* every statement about prices of tests on that environment needs)          *)
let BEAL_CAL_STATE_ENV_FINITE = prove
 (`!k s q A st.
        FINITE A /\ beal_cal_state k s q A st
        ==> FINITE (beal_cone_env_carrier
                      (beal_packet_env (beal_cal_state_ix s A)
                                       (beal_cal_state_p st))) /\
            ~(beal_cone_env_carrier
                (beal_packet_env (beal_cal_state_ix s A)
                                 (beal_cal_state_p st)) = {})`,
  ASM_SMT_TAC[BEAL_PACKET_ENV_FINITE; BEAL_CAL_STATE_IX_FINITE;
    BEAL_CAL_STATE_PACKET]);;

(* ------------------------------------------------------------------------- *)
(* The current slots assign the marker ta to the row slot ta in the first    *)
(* block of packets (the X letters).                                         *)
(* ------------------------------------------------------------------------- *)

(* The current slots, as a multiplicity function on the slots *)
let beal_cal_current_slots = new_definition
 `beal_cal_current_slots (k:complex ring) (s:beal_input) (D:beal_band)
                         (i:idx) =
    \z:(complex->complex)#beal_band.
       if beal_packet_slot_sigma z IN
          group_carrier (galois_group (subfield_generated k {},k) I) /\
          beal_packet_slot_band z = D /\
          i = ixinl (ixinl (beal_spectral_input_slot_ix s
                              (beal_packet_slot_sigma z)))
       then 1 else 0`;;

(* The current slots are a multiset of slots *)
let BEAL_CAL_CURRENT_SLOTS = prove
 (`!k s D i. number_field k
             ==> beal_packet_slots k (beal_cal_current_slots k s D i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_packet_slots; beal_cal_current_slots; beal_wp_multiset;
              beal_packet_slot] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\ta:complex->complex. (ta,D:beal_band))
            (group_carrier (galois_group (subfield_generated k {},k) I))` THEN
    ASM_SMT_TAC[FINITE_IMAGE; FINITE_GALOIS_GROUP; number_field; IN_IMAGE;
      beal_packet_slot_sigma;
      beal_packet_slot_band];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The band, the slots, the normalization, the tests.                        *)
(* ------------------------------------------------------------------------- *)

(* Current band (target, actual frequencies) *)
let beal_cal_state_band = new_definition
 `beal_cal_state_band (s:beal_input) (st:beal_cal_state) =
    beal_band_scale (beal_spectral_input_band s) (beal_cal_state_kappa st)`;;

(* The ends of the current band *)
let BEAL_CAL_STATE_BAND = prove
 (`!k s q A st.
        beal_cal_state k s q A st
        ==> beal_band_lo (beal_cal_state_band s st) =
            beal_cal_state_kappa st *
            beal_band_lo (beal_spectral_input_band s) /\
            beal_band_hi (beal_cal_state_band s st) =
            beal_cal_state_kappa st *
            beal_band_hi (beal_spectral_input_band s)`,
  ASM_SMT_TAC[beal_cal_state_band; BEAL_BAND_SCALE;
    BEAL_CAL_STATE_KAPPA_POS]);;

let beal_cal_state_old_slots = new_definition
 `beal_cal_state_old_slots (st:beal_cal_state) (j:idx) =
    beal_cal_state_old st (ixfst j)`;;

let beal_cal_state_new_slots = new_definition
 `beal_cal_state_new_slots (k:complex ring) (s:beal_input)
                           (st:beal_cal_state) (j:idx) =
    beal_cal_current_slots k s (beal_cal_state_band s st) (ixsnd j)`;;

(* The old slots are multisets of slots, on the index set of the packet *)
let BEAL_CAL_STATE_OLD_SLOTS = prove
 (`!k s q A st j.
        beal_cal_state k s q A st /\ j IN beal_cal_state_ix s A
        ==> beal_packet_slots k (beal_cal_state_old_slots st j)`,
  ASM_SMT_TAC[beal_cal_state_ix; TR_BASIC_IN_IXPROD; beal_cal_state_old_slots;
    TR_BASIC_IXPAIR; BEAL_CAL_STATE_OLD]);;

(* The new slots are multisets of slots *)
let BEAL_CAL_STATE_NEW_SLOTS = prove
 (`!k s st j. number_field k
              ==> beal_packet_slots k (beal_cal_state_new_slots k s st j)`,
  SIMP_TAC[beal_cal_state_new_slots; BEAL_CAL_CURRENT_SLOTS]);;

(* Normalize system costs by the output sector mass times batch size times   *)
(* #A (costs for different letters are summed, not averaged)                 *)
let beal_cal_state_denom = new_definition
 `beal_cal_state_denom (q:num) (A:idx->bool) (st:beal_cal_state) =
    beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * &q *
    &(CARD A)`;;

let beal_cal_state_old_marks = new_definition
 `beal_cal_state_old_marks (k:complex ring) (s:beal_input) (q:num)
                           (A:idx->bool) (st:beal_cal_state) =
    beal_packet_markers k q (beal_cal_state_ix s A) (beal_cal_state_p st)
      (beal_cal_state_old_slots st) (beal_cal_state_top st)`;;

let beal_cal_state_new_marks = new_definition
 `beal_cal_state_new_marks (k:complex ring) (s:beal_input) (q:num)
                           (A:idx->bool) (st:beal_cal_state) =
    beal_packet_markers k q (beal_cal_state_ix s A) (beal_cal_state_p st)
      (beal_cal_state_new_slots k s st) (beal_cal_state_top st)`;;

let beal_cal_state_marks = new_definition
 `beal_cal_state_marks (k:complex ring) (s:beal_input) (q:num)
                       (A:idx->bool) (st:beal_cal_state) =
    beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                     (beal_cal_state_new_marks k s q A st)`;;

(* Exact taps after priming basis and current move *)
let beal_cal_state_taps = new_definition
 `beal_cal_state_taps (k:complex ring) (s:beal_input) (q:num)
                      (A:idx->bool) (st:beal_cal_state) a =
    beal_packet_taps k q (beal_cal_state_ix s A) (beal_cal_state_p st)
      (beal_cal_mat_kron (ring_of_integers k) (beal_cal_state_mat_b st)
                         (beal_cal_act_mat a))
      (\j. beal_cal_state_d st (ixfst j) + beal_cal_act_h a (ixsnd j)) 0`;;

(* Reserve after priming basis and current move *)
let beal_cal_state_reserve = new_definition
 `beal_cal_state_reserve (k:complex ring) (s:beal_input) (q:num)
                         (A:idx->bool) (st:beal_cal_state) a (m:num)
                         (H:real) =
    beal_packet_taps k q (beal_cal_state_ix s A) (beal_cal_state_p st)
      (beal_cal_mat_kron (ring_of_integers k) (beal_cal_state_mat_b st)
                         (beal_cal_act_mat a))
      (\j:idx. H) m`;;

(* Capacity increment from the exact taps to the reserve, in system          *)
(* normalization (assuming H above all depths)                               *)
let beal_cal_state_res_cost = new_definition
 `beal_cal_state_res_cost (k:complex ring) (s:beal_input) (A:idx->bool)
                          (st:beal_cal_state)
                          (a:(idx->idx->complex)#(idx->real)) (m:num)
                          (H:real) =
    sum A (\x. sum (beal_cal_letter (beal_spectral_input_m s))
                   (\i. (H - (beal_cal_state_d st x + beal_cal_act_h a i)) *
                        (&(extension_degree (subfield_generated k {},k) I) *
                         lib_rlog (&m)))) /
    &(CARD A)`;;

(* Mean number of old markers per packet per leaf *)
let beal_cal_state_h = new_definition
 `beal_cal_state_h (A:idx->bool) (st:beal_cal_state) =
    sum A (\x. &(nsum (:(complex->complex)#beal_band)
                      (beal_cal_state_old st x))) /
    &(CARD A)`;;

(* Average X packet width (agreement across X letters is imposed)            *)
let beal_cal_state_width = new_definition
 `beal_cal_state_width (k:complex ring) (q:num) (A:idx->bool)
                       (st:beal_cal_state) =
    sum A (\x. beal_packet_leaf_width k q
                 (beal_packet_leaf (beal_cal_state_p st)
                                   (ixpair x (ixinl (ixinr (Ixn 0)))))) /
    &(CARD A)`;;

(* Budget for all markers, ignoring leaf band enlargement, normalized        *)
let beal_cal_state_budget = new_definition
 `beal_cal_state_budget (k:complex ring) (s:beal_input) (A:idx->bool)
                        (st:beal_cal_state) =
    &2 * beal_band_len (beal_spectral_input_band s) * beal_cal_state_top st *
    (&(CARD (beal_cal_letter (beal_spectral_input_m s))) *
     beal_cal_state_h A st +
     &(extension_degree (subfield_generated k {},k) I))`;;

(* Effective coefficient per depth, after old-slot corrections               *)
let beal_cal_state_b = new_definition
 `beal_cal_state_b (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                   (st:beal_cal_state) =
    &2 * &(extension_degree (subfield_generated k {},k) I) *
    beal_cal_state_width k q A st -
    &2 * beal_band_len (beal_spectral_input_band s) * beal_cal_state_h A st`;;

(* The old marks are a test on the packet environment, for all arguments *)
let BEAL_CAL_STATE_OLD_MARKS = prove
 (`!k s q A st.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_old_marks k s q A st)`,
  REWRITE_TAC[beal_cal_state_old_marks; BEAL_PACKET_MARKERS]);;

(* The new marks are a test *)
let BEAL_CAL_STATE_NEW_MARKS = prove
 (`!k s q A st.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_new_marks k s q A st)`,
  REWRITE_TAC[beal_cal_state_new_marks; BEAL_PACKET_MARKERS]);;

(* The marks are a test *)
let BEAL_CAL_STATE_MARKS = prove
 (`!k s q A st.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_marks k s q A st)`,
  ASM_SMT_TAC[beal_cal_state_marks; BEAL_WP_TEST_ADD; BEAL_CAL_STATE_OLD_MARKS;
    BEAL_CAL_STATE_NEW_MARKS]);;

(* The taps are a test *)
let BEAL_CAL_STATE_TAPS = prove
 (`!k s q A st a.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_taps k s q A st a)`,
  REWRITE_TAC[beal_cal_state_taps; BEAL_PACKET_TAPS]);;

(* The reserve is a test *)
let BEAL_CAL_STATE_RESERVE = prove
 (`!k s q A st a m H.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_reserve k s q A st a m H)`,
  REWRITE_TAC[beal_cal_state_reserve; BEAL_PACKET_TAPS]);;

(* ------------------------------------------------------------------------- *)
(* The scale conditions beal_cal_state_regular, also useful in calibration   *)
(* itself (a conjunction; BEAL_CAL_STATE_REGULAR_... are its conjuncts).     *)
(* ------------------------------------------------------------------------- *)

let beal_cal_state_regular = new_definition
 `beal_cal_state_regular (k:complex ring) (s:beal_input) (q:num)
                         (A:idx->bool) (st:beal_cal_state)
                         (g:beal_rate) (e:real) <=>
    (!x. x IN A
         ==> &0 <= beal_cal_state_d st x /\
             beal_cal_state_d st x <= beal_rate_r g (&12000)) /\
    beal_cal_state_top st = beal_rate_r g (&200000) /\
    beal_rate_n g 10000000 <= q /\
    q <= beal_rate_n g 100000000 /\
    beal_angle_eta (beal_packet_angle (beal_cal_state_p st)) =
    beal_rate_r g (-- &1000000000) /\
    (!i. i IN beal_cal_state_ix s A
         ==> beal_packet_leaf_width k q
               (beal_packet_leaf (beal_cal_state_p st) i) <=
             beal_rate_r g (&510000)) /\
    (!x i j. x IN A /\
             i IN beal_cal_coord (beal_spectral_input_m s) /\
             j IN beal_cal_coord (beal_spectral_input_m s)
             ==> beal_packet_leaf_width k q
                   (beal_packet_leaf (beal_cal_state_p st)
                                     (ixpair x (ixinl i))) =
                 beal_packet_leaf_width k q
                   (beal_packet_leaf (beal_cal_state_p st)
                                     (ixpair x (ixinl j)))) /\
    (!i. i IN beal_cal_state_ix s A
         ==> beal_packet_leaf_shaped k q
               (beal_packet_leaf (beal_cal_state_p st) i) e) /\
    (!x. x IN A
         ==> nsum (:(complex->complex)#beal_band)
                  (beal_cal_state_old st x) <=
             beal_rate_n g 12000) /\
    (!x z. x IN A /\ ~(beal_cal_state_old st x z = 0)
           ==> beal_band_len (beal_packet_slot_band z) =
               beal_band_len (beal_spectral_input_band s)) /\
    (!x z. x IN A /\ ~(beal_cal_state_old st x z = 0)
           ==> exp (beal_rate_r g (&49000)) <=
               beal_band_lo (beal_packet_slot_band z) /
               beal_cal_state_kappa st /\
               beal_band_lo (beal_packet_slot_band z) /
               beal_cal_state_kappa st <=
               exp (beal_rate_r g (&70000)))`;;

let BEAL_CAL_STATE_REGULAR_D_BOUNDS = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> (!x. x IN A
                 ==> &0 <= beal_cal_state_d st x /\
                     beal_cal_state_d st x <= beal_rate_r g (&12000))`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_TOP = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> beal_cal_state_top st = beal_rate_r g (&200000)`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_Q_LO = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> beal_rate_n g 10000000 <= q`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_ETA = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> beal_angle_eta (beal_packet_angle (beal_cal_state_p st)) =
            beal_rate_r g (-- &1000000000)`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_WIDTH_LE = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> (!i. i IN beal_cal_state_ix s A
                 ==> beal_packet_leaf_width k q
                       (beal_packet_leaf (beal_cal_state_p st) i) <=
                     beal_rate_r g (&510000))`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_WIDTH_FLAT = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> (!x i j. x IN A /\
                     i IN beal_cal_coord (beal_spectral_input_m s) /\
                     j IN beal_cal_coord (beal_spectral_input_m s)
                     ==> beal_packet_leaf_width k q
                           (beal_packet_leaf (beal_cal_state_p st)
                                             (ixpair x (ixinl i))) =
                         beal_packet_leaf_width k q
                           (beal_packet_leaf (beal_cal_state_p st)
                                             (ixpair x (ixinl j))))`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_SHAPED = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> (!i. i IN beal_cal_state_ix s A
                 ==> beal_packet_leaf_shaped k q
                       (beal_packet_leaf (beal_cal_state_p st) i) e)`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_COUNT = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> (!x. x IN A
                 ==> nsum (:(complex->complex)#beal_band)
                          (beal_cal_state_old st x) <=
                     beal_rate_n g 12000)`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_LEN = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> (!x z. x IN A /\ ~(beal_cal_state_old st x z = 0)
                   ==> beal_band_len (beal_packet_slot_band z) =
                       beal_band_len (beal_spectral_input_band s))`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

let BEAL_CAL_STATE_REGULAR_FREQ = prove
 (`!k s q A st g e.
        beal_cal_state_regular k s q A st g e
        ==> (!x z. x IN A /\ ~(beal_cal_state_old st x z = 0)
                   ==> exp (beal_rate_r g (&49000)) <=
                       beal_band_lo (beal_packet_slot_band z) /
                       beal_cal_state_kappa st /\
                       beal_band_lo (beal_packet_slot_band z) /
                       beal_cal_state_kappa st <=
                       exp (beal_rate_r g (&70000)))`,
  ASM_SMT_TAC[beal_cal_state_regular]);;

type_invention_error := false;;
