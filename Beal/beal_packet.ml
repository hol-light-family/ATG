(* ========================================================================= *)
(* Packets of leaves with a bilinear gate: a leaf is an alphabet with an     *)
(* integral signal of q batch coordinates, a stage a matrix and a wrap       *)
(* scalar that define the gate, a packet an angle, a stage and a family of   *)
(* leaves; the environment of the independent letters; markers and taps as   *)
(* tests of the window price.                                                *)
(*                                                                           *)
(* The types (tuples, each with a validity predicate):                       *)
(*   :beal_packet_leaf = (idx->bool)#(idx->num->K)                           *)
(*                                 a leaf, the pair (alphabet,signal);       *)
(*                                 valid: beal_packet_is_leaf k q R          *)
(*   :beal_packet_stage = K#(num->num->K)                                    *)
(*                                 a stage, the pair (delta,M);              *)
(*                                 valid: beal_packet_is_stage k q S         *)
(*   :beal_packet = beal_angle#beal_packet_stage#(idx->beal_packet_leaf)     *)
(*                                 a packet, the triple (angle,stage,leaf);  *)
(*                                 valid: beal_packet k q A P                *)
(*   :beal_packet_slot = (K->K)#beal_band                                    *)
(*                                 a slot, the pair (sigma,band);            *)
(*                                 valid: beal_packet_slot k s               *)
(* The constants:                                                            *)
(*   beal_angle_leaf g D           the marker band of a leaf window          *)
(*   beal_angle_cut g              the standard cut, ambient to middle       *)
(*   beal_packet_leaf_alpha R, beal_packet_leaf_sig R                        *)
(*                                 the alphabet and the signal of a leaf     *)
(*   beal_packet_stage_delta S, beal_packet_stage_m S                        *)
(*                                 the wrap scalar and the matrix of a stage *)
(*   beal_packet_angle P, beal_packet_stage P, beal_packet_leaf P a          *)
(*                                 the components of a packet                *)
(*   beal_packet_slot_sigma s, beal_packet_slot_band s                       *)
(*                                 the automorphism and the band of a slot   *)
(*   beal_packet_slots k mm        mm:beal_packet_slot->num is a multiset of *)
(*                                 slots                                     *)
(*   beal_packet_leaf_width k q R  the width of a leaf                       *)
(*   beal_packet_leaf_shaped k q R e                                         *)
(*                                 the leaf is shaped, with tolerance e      *)
(*   beal_packet_stage_mul k q S x y n                                       *)
(*                                 the twisted cyclic convolution            *)
(*   beal_packet_stage_gate k q S x y                                        *)
(*                                 the bilinear gate                         *)
(*   beal_packet_stage_tame k q S R c                                        *)
(*                                 size tolerance c for the gate and the     *)
(*                                 alphabet of R                             *)
(*   beal_packet_assign A P        the set of the assignments (a set of idx) *)
(*   beal_packet_letter A x a b    the letter of the assignment x at a, b    *)
(*   beal_packet_assign_mk A f     the assignment with the letters f a b     *)
(*   beal_packet_env A P           the environment of the independent        *)
(*                                 letters                                   *)
(*   beal_packet_sig A P a b i x   the signal of the leaf at a, at the       *)
(*                                 letter of x at a, b                       *)
(*   beal_packet_out k q A P a i x the output: the gate of the two signals   *)
(*                                 at a                                      *)
(*   beal_packet_row k q A P u i x the linear combination of the outputs     *)
(*                                 with the coefficients u                   *)
(*   beal_packet_marker_win k A P a s b i                                    *)
(*                                 the marker window of the signal,          *)
(*                                 conjugated by the slot s                  *)
(*   beal_packet_marker k q A P a s h                                        *)
(*                                 marks one slot on both leaves             *)
(*   beal_packet_markers k q A P ss h                                        *)
(*                                 marks slots on the packet leaves          *)
(*   beal_packet_row_tap k q A P u i m                                       *)
(*                                 the tap of a row across the standard cut  *)
(*   beal_packet_tap k q A P u h m taps all batch coordinates of the row,    *)
(*                                 exactly (m = 0) or modulo m               *)
(*   beal_packet_taps k q A P B h m                                          *)
(*                                 the array of taps after taking linear     *)
(*                                 combinations                              *)
(*   beal_packet_leaf_eq q R R', beal_packet_stage_eq q S S',                *)
(*   beal_packet_eq q A P P'       agreement on the carriers                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A packet is a TUPLE with a validity predicate, not a new type: its      *)
(*   conditions (integrality in K, the index set) depend on the field K,     *)
(*   the batch length q and the index set A. A packet is built as the        *)
(*   triple (g,S,lf) of an angle, a stage and a function for the leaves, a   *)
(*   leaf as the pair (al,sg), a stage as (d,M), a slot as (ta,D), and       *)
(*   taken apart with the accessors above (the _CLAUSES theorems evaluate    *)
(*   them on explicit tuples).                                               *)
(* - K is the TYPE of the number field, k:K ring with number_field k (as in  *)
(*   Beal/beal_window_price_test.ml, whose type abbreviations contain the    *)
(*   type variable K); the integers are ring_carrier (ring_of_integers k),   *)
(*   written O below.                                                        *)
(* - A batch coordinate is a number i:num with i < q, as in                  *)
(*   Beal/beal_segre_coefficients.ml and Beal/beal_degree_action.ml; a       *)
(*   vector of integers is x:num->K, a matrix is M:num->num->K, and the      *)
(*   product of M and x is rmatrix_apply O {i | i < q} {j | j < q} M x       *)
(*   (Library/rmatrix.ml). Where a batch coordinate stands inside an index   *)
(*   (a pair of an element of A and a coordinate), the index set is          *)
(*   ixprod A (ixnums q) and the coordinate of a code c is @i. c = Ixn i,    *)
(*   as in Tensor/rh_tensor_rate_triangle.ml.                                *)
(* - The index set of a packet is A:idx->bool, with elements a:idx;          *)
(*   FINITE A is a hypothesis of statements, not a part of                   *)
(*   beal_packet k q A P. The alphabet of a leaf is a finite nonempty set    *)
(*   of idx.                                                                 *)
(* - A truth value is b:bool (beal_angle_side g b, the arguments of          *)
(*   beal_packet_sig and beal_packet_marker_win, the sum over (:bool) in     *)
(*   beal_packet_marker), except AS AN INDEX: the index set of the truth     *)
(*   values is ixnums 2, false is Ixn 0 and true is Ixn 1 (the convention    *)
(*   of RH/rh_pressure_exchange_defs.ml). No constant is defined for the     *)
(*   code: it is written (if b then Ixn 1 else Ixn 0), and a code c is true  *)
(*   when c = Ixn 1.                                                         *)
(* - An assignment gives a letter of the alphabet of the leaf at a for       *)
(*   every a in A and every truth value: the set of the assignments is       *)
(*   beal_packet_assign A P = ixpi A (\a. ixpi (ixnums 2) (\b. alphabet a)), *)
(*   and beal_packet_env A P is beal_cone_env_pi over A of beal_cone_env_pi  *)
(*   over ixnums 2 of atoms; its carrier is the set of the assignments       *)
(*   (BEAL_PACKET_ENV_CARRIER) and its relation is BEAL_PACKET_ENV_REL. The  *)
(*   letter of x at a, b is beal_packet_letter A x a b and the assignment    *)
(*   with the letters f a b is beal_packet_assign_mk A f                     *)
(*   (f:idx->bool->idx); BEAL_PACKET_LETTER, _ASSIGN_MK, _LETTER_MK,         *)
(*   _ASSIGN_EXT tie them to the set.                                        *)
(* - The tuple is NOT normalized: the leaf function, the signals and the     *)
(*   matrix are only applied, the validity predicates constrain them on the  *)
(*   carriers (a IN A, x in the alphabet, i < q) and no definition looks     *)
(*   outside. Two packets that agree on the carriers are related by          *)
(*   beal_packet_eq q A P P', not by =; the congruence statements            *)
(*   BEAL_PACKET_EQ_... are those of the environment, of the signal, of the  *)
(*   marker and of the markers (the last also in the function argument ss,   *)
(*   which matters on A only).                                               *)
(* - Arithmetic in the integers is written in the ring                       *)
(*   O = ring_of_integers k (ring_mul O, ring_sum O, ring_0 O; the           *)
(*   operations of O are those of k). So the values of                       *)
(*   beal_packet_stage_mul, beal_packet_stage_gate, beal_packet_out,         *)
(*   beal_packet_row lie in O for ALL arguments (RING_SUM); they are the     *)
(*   intended values when the arguments are integral.                        *)
(* - A slot: sigma is an element of the Galois group                         *)
(*   galois_group (subfield_generated k {},k) I (Library/galois.ml: maps     *)
(*   K->K that are the identity outside the carrier, so equality of slots    *)
(*   is equality of pairs, as in Beal/beal_frobenius.ml), and the action of  *)
(*   the inverse of sigma on the integers is inverse sigma x. A multiset of  *)
(*   slots is a multiplicity function mm with beal_packet_slots k mm; the    *)
(*   sum of a multiset of tests in beal_packet_markers is                    *)
(*   beal_wp_multiset_bind (Beal/beal_window_price_support_multiset.ml); a   *)
(*   family of multisets of slots is ss:idx->beal_packet_slot->num, with     *)
(*   sum and zero pointwise.                                                 *)
(* - Sums of tests over the truth values, the batch coordinates and A are    *)
(*   beal_wp_test_sum k E J f with J = (:bool), {i | i < q}, A; they are     *)
(*   valid tests for all arguments (BEAL_WP_TEST_SUM), and they are the      *)
(*   intended sums when the summands are valid tests:                        *)
(*   BEAL_PACKET_MARKER_WIN, BEAL_PACKET_ROW_TAP.                            *)
(* - The expectations in beal_packet_leaf_shaped are sum / CARD over         *)
(*   {i | i < q}, over complex_embeddings k and over the alphabet, in the    *)
(*   shape of beal_wp_win_rms; the degree of K over Q is                     *)
(*   extension_degree (subfield_generated k {},k) I.                         *)
(* - Degenerate arguments. beal_packet_leaf_width: the argument of log is    *)
(*   the cardinal of the alphabet, at least 1 for a valid leaf; statements   *)
(*   about the width of a leaf have its validity. beal_packet_leaf_shaped:   *)
(*   the argument of the first log is at least 1 for all arguments and the   *)
(*   second is a positive constant. q = 0 gives 0 / 0 = 0 on both sides.     *)
(* - beal_packet_stage_tame quantifies sg over complex_embeddings k; all     *)
(*   its arguments lie in the carrier of k, so this is the same as all ring  *)
(*   homomorphisms from k to the complex numbers.                            *)
(*                                                                           *)
(* The theorems.                                                             *)
(* - The band and the cut: BEAL_ANGLE_LEAF_LO, _LEAF_HI, BEAL_ANGLE_CUT_I,   *)
(*   _CUT_J.                                                                 *)
(* - The components of explicit tuples (the _CLAUSES theorems) and of valid  *)
(*   ones: BEAL_PACKET_LEAF_SIG_INTEGER, _STAGE_DELTA_INTEGER,               *)
(*   _STAGE_M_INTEGER, _TUPLE, _STAGE, _LEAF, _SLOT_SIGMA.                   *)
(* - The action of the inverse of a slot on the integers                     *)
(*   (BEAL_PACKET_SLOT_INVERSE) and the multisets of slots                   *)
(*   (BEAL_PACKET_SLOTS_MULTISET, _SLOTS_MEM, _SLOTS_ZERO).                  *)
(* - Tameness: BEAL_PACKET_STAGE_TAME_OUTPUT.                                *)
(* - The typing of every operation: BEAL_PACKET_STAGE_MUL, _STAGE_GATE,      *)
(*   _SIG, _OUT, _ROW, _MARKER_WIN, _MARKER, _MARKERS, _TAP_MK, _ROW_TAP,    *)
(*   _TAP, _TAPS; the components of a marker window and of a row tap:        *)
(*   BEAL_PACKET_MARKER_WIN_CLAUSES, BEAL_PACKET_ROW_TAP_CLAUSES.            *)
(* - The code of the truth values: BEAL_PACKET_BOOL_CODE, _BOOL_CODE_CASES.  *)
(* - The assignments and the environment: BEAL_PACKET_ASSIGN_APP, _LETTER,   *)
(*   _ASSIGN_MK, _LETTER_MK, _ASSIGN_EXT, _ASSIGN_FINITE, _ASSIGN_NONEMPTY,  *)
(*   _ENV_CARRIER, _ENV_REL, _ENV_FINITE.                                    *)
(* - Typing for a sector (beal_cone_env_typed): the letters and the signals  *)
(*   for their side (BEAL_PACKET_TYPED_PROJ, _TYPED_SIG), every function of  *)
(*   the assignment for the ambient sector (BEAL_PACKET_TYPED, _TYPED_ROW).  *)
(*   These hold without the validity of P (the environment is defined for    *)
(*   every tuple); _TYPED_PROJ and _TYPED_SIG need a IN A.                   *)
(* - The congruences BEAL_PACKET_EQ_ENV, _EQ_SIG, _EQ_MARKER, _EQ_MARKERS,   *)
(*   with BEAL_PACKET_EQ_REFL and BEAL_PACKET_ENV_PI_CONGR (the congruence   *)
(*   of beal_cone_env_pi in the family of environments).                     *)
(* Proofs: BEAL_PACKET_ENV_CARRIER and BEAL_PACKET_ENV_REL (and through      *)
(* them the BEAL_PACKET_TYPED_... theorems, BEAL_PACKET_TAP_MK, _MARKER_WIN  *)
(* and the congruences of the tests) rest on BEAL_CONE_ENV_PI and            *)
(* BEAL_CONE_ENV_ATOM of Beal/beal_cone_environment.ml.                      *)
(* Inputs: Beal/beal_window_price_test.ml (taps, windows, tests, their sums; *)
(* with it Beal/beal_cut.ml, Beal/beal_band.ml,                              *)
(* Beal/beal_cone_environment.ml, Beal/beal_cone_sector.ml and               *)
(* Beal/beal_window_price_support_multiset.ml), Beal/beal_angle.ml           *)
(* (:beal_angle, beal_angle_eta, beal_angle_all, beal_angle_mid,             *)
(* beal_angle_side), Beal/beal_lib_log_root_disc.ml (beal_log_root_disc);    *)
(* rmatrix_apply (Library/rmatrix.ml), galois_group (Library/galois.ml),     *)
(* complex_embeddings, extension_degree, ring_sum, Tensor/tr_basic.ml (ixpi, *)
(* ixapp, ixfun, ixnums).                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 93 of the 112 theorems of this file are kept. *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_test.ml";;
needs "Beal/beal_lib_log_root_disc.ml";;
needs "Beal/beal_angle.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The marker band of a leaf window and the standard cut.                    *)
(* ------------------------------------------------------------------------- *)

(* Share-expanded half-frequency marker band *)
let beal_angle_leaf = new_definition
 `beal_angle_leaf (g:beal_angle) (D:beal_band) =
    beal_band_mk ((&1 - beal_angle_eta g) / &2 * beal_band_lo D)
                 ((&1 + beal_angle_eta g) / &2 * beal_band_hi D)`;;

(* The standard cut, ambient to middle *)
let beal_angle_cut = new_definition
 `beal_angle_cut (g:beal_angle) =
    beal_cut_mk (beal_angle_all g) (beal_angle_mid g)`;;

(* The two sectors of the standard cut *)
let BEAL_ANGLE_CUT_I = prove
 (`!g. beal_cut_i (beal_angle_cut g) = beal_angle_all g`,
  ASM_SMT_TAC[beal_angle_cut; BEAL_CUT_MK; BEAL_ANGLE_MID_LE]);;

let BEAL_ANGLE_CUT_J = prove
 (`!g. beal_cut_j (beal_angle_cut g) = beal_angle_mid g`,
  ASM_SMT_TAC[beal_angle_cut; BEAL_CUT_MK; BEAL_ANGLE_MID_LE]);;

let BEAL_ANGLE_LEAF_LO = prove
 (`!g D. beal_band_lo (beal_angle_leaf g D) =
         (&1 - beal_angle_eta g) / &2 * beal_band_lo D`,
  ASM_SMT_TAC[beal_angle_leaf; BEAL_BAND_MK; BEAL_ANGLE_POS; BEAL_ANGLE_SMALL;
    BEAL_BAND_POS; BEAL_BAND_LT; REAL_LT_MUL; REAL_LT_MUL2]);;

let BEAL_ANGLE_LEAF_HI = prove
 (`!g D. beal_band_hi (beal_angle_leaf g D) =
         (&1 + beal_angle_eta g) / &2 * beal_band_hi D`,
  ASM_SMT_TAC[beal_angle_leaf; BEAL_BAND_MK; BEAL_ANGLE_POS; BEAL_ANGLE_SMALL;
    BEAL_BAND_POS; BEAL_BAND_LT; REAL_LT_MUL; REAL_LT_MUL2]);;

(* ------------------------------------------------------------------------- *)
(* Leaves: input signal and alphabet, the pair (al,sg).                      *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_packet_leaf",`:(idx->bool)#(idx->num->K)`);;

(* The alphabet of a leaf, a set of idx *)
let beal_packet_leaf_alpha = new_definition
 `beal_packet_leaf_alpha (R:beal_packet_leaf) = FST R`;;

let beal_packet_leaf_sig = new_definition
 `beal_packet_leaf_sig (R:beal_packet_leaf) = SND R`;;

(* A valid leaf. The conjuncts: the alphabet is finite and not empty; the    *)
(* values of the signal are integers of K.                                   *)
let beal_packet_is_leaf = new_definition
 `beal_packet_is_leaf (k:K ring) (q:num) (R:beal_packet_leaf) <=>
    FINITE (beal_packet_leaf_alpha R) /\
    ~(beal_packet_leaf_alpha R = {}) /\
    (!x i. x IN beal_packet_leaf_alpha R /\ i < q
           ==> beal_packet_leaf_sig R x i IN
               ring_carrier (ring_of_integers k))`;;

(* The components of an explicit leaf *)
let BEAL_PACKET_LEAF_CLAUSES = prove
 (`!al (sg:idx->num->K).
        beal_packet_leaf_alpha (al,sg) = al /\
        beal_packet_leaf_sig (al,sg) = sg`,
  REWRITE_TAC[beal_packet_leaf_alpha; beal_packet_leaf_sig]);;

(* The values of the signal of a valid leaf are integers of K *)
let BEAL_PACKET_LEAF_SIG_INTEGER = prove
 (`!(k:K ring) q R x i.
        beal_packet_is_leaf k q R /\ x IN beal_packet_leaf_alpha R /\ i < q
        ==> beal_packet_leaf_sig R x i IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_packet_is_leaf]);;

(* ------------------------------------------------------------------------- *)
(* Stages: preliminary matrix and wrap-around scalar, the pair (delta,M).    *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_packet_stage",`:K#(num->num->K)`);;

let beal_packet_stage_delta = new_definition
 `beal_packet_stage_delta (S:beal_packet_stage) = FST S`;;

let beal_packet_stage_m = new_definition
 `beal_packet_stage_m (S:beal_packet_stage) = SND S`;;

(* A valid stage: the scalar and the entries of the matrix are integers of K *)
let beal_packet_is_stage = new_definition
 `beal_packet_is_stage (k:K ring) (q:num) (S:beal_packet_stage) <=>
    beal_packet_stage_delta S IN ring_carrier (ring_of_integers k) /\
    (!i j. i < q /\ j < q
           ==> beal_packet_stage_m S i j IN
               ring_carrier (ring_of_integers k))`;;

(* The components of an explicit stage *)
let BEAL_PACKET_STAGE_CLAUSES = prove
 (`!(d:K) M.
        beal_packet_stage_delta (d,M) = d /\ beal_packet_stage_m (d,M) = M`,
  REWRITE_TAC[beal_packet_stage_delta; beal_packet_stage_m]);;

(* The scalar of a valid stage is an integer of K *)
let BEAL_PACKET_STAGE_DELTA_INTEGER = prove
 (`!(k:K ring) q S.
        beal_packet_is_stage k q S
        ==> beal_packet_stage_delta S IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_packet_is_stage]);;

(* The entries of the matrix of a valid stage are integers of K *)
let BEAL_PACKET_STAGE_M_INTEGER = prove
 (`!(k:K ring) q S i j.
        beal_packet_is_stage k q S /\ i < q /\ j < q
        ==> beal_packet_stage_m S i j IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_packet_is_stage]);;

(* ------------------------------------------------------------------------- *)
(* Packets: whole array of packets, the triple (angle,stage,leaf).           *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_packet",
 `:beal_angle#beal_packet_stage#(idx->beal_packet_leaf)`);;

let beal_packet_angle = new_definition
 `beal_packet_angle (P:beal_packet) = FST P`;;

let beal_packet_stage = new_definition
 `beal_packet_stage (P:beal_packet) = FST(SND P)`;;

let beal_packet_leaf = new_definition
 `beal_packet_leaf (P:beal_packet) = SND(SND P)`;;

(* A valid packet: the stage is valid, and so is the leaf at every a in A *)
let beal_packet = new_definition
 `beal_packet (k:K ring) (q:num) (A:idx->bool) (P:beal_packet) <=>
    beal_packet_is_stage k q (beal_packet_stage P) /\
    (!a. a IN A ==> beal_packet_is_leaf k q (beal_packet_leaf P a))`;;

(* The components of an explicit packet *)
let BEAL_PACKET_CLAUSES = prove
 (`!g (S:beal_packet_stage) lf.
        beal_packet_angle (g,S,lf) = g /\
        beal_packet_stage (g,S,lf) = S /\
        beal_packet_leaf (g,S,lf) = lf`,
  REWRITE_TAC[beal_packet_angle; beal_packet_stage; beal_packet_leaf]);;

(* The validity of an explicit packet *)
let BEAL_PACKET_TUPLE = prove
 (`!(k:K ring) q A g S lf.
        beal_packet k q A (g,S,lf) <=>
        beal_packet_is_stage k q S /\
        (!a. a IN A ==> beal_packet_is_leaf k q (lf a))`,
  REWRITE_TAC[beal_packet; BEAL_PACKET_CLAUSES]);;

(* The stage of a valid packet is valid *)
let BEAL_PACKET_STAGE = prove
 (`!(k:K ring) q A P.
        beal_packet k q A P ==> beal_packet_is_stage k q (beal_packet_stage P)`,
  SIMP_TAC[beal_packet]);;

(* The leaves of a valid packet are valid *)
let BEAL_PACKET_LEAF = prove
 (`!(k:K ring) q A P a.
        beal_packet k q A P /\ a IN A
        ==> beal_packet_is_leaf k q (beal_packet_leaf P a)`,
  SIMP_TAC[beal_packet]);;

(* ------------------------------------------------------------------------- *)
(* Slots: an automorphism and a target band, the pair (sigma,band). The      *)
(* input signal is conjugated by the inverse of sigma and read across the    *)
(* leaf band of the angle.                                                   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_packet_slot",`:(K->K)#beal_band`);;

let beal_packet_slot_sigma = new_definition
 `beal_packet_slot_sigma (s:beal_packet_slot) = FST s`;;

let beal_packet_slot_band = new_definition
 `beal_packet_slot_band (s:beal_packet_slot) = SND s`;;

(* A valid slot: sigma is an automorphism of K over Q *)
let beal_packet_slot = new_definition
 `beal_packet_slot (k:K ring) (s:beal_packet_slot) <=>
    beal_packet_slot_sigma s IN
    group_carrier (galois_group (subfield_generated k {},k) I)`;;

(* The components of an explicit slot *)
let BEAL_PACKET_SLOT_CLAUSES = prove
 (`!(ta:K->K) D.
        beal_packet_slot_sigma (ta,D) = ta /\ beal_packet_slot_band (ta,D) = D`,
  REWRITE_TAC[beal_packet_slot_sigma; beal_packet_slot_band]);;

(* The automorphism of a valid slot is in the Galois group of K over Q *)
let BEAL_PACKET_SLOT_SIGMA = prove
 (`!(k:K ring) s.
        beal_packet_slot k s
        ==> beal_packet_slot_sigma s IN
            group_carrier (galois_group (subfield_generated k {},k) I)`,
  SIMP_TAC[beal_packet_slot]);;

(* The action of the inverse of sigma on the integers of K *)
let BEAL_PACKET_SLOT_INVERSE = prove
 (`!(k:K ring) s x.
        beal_packet_slot k s /\ x IN ring_carrier (ring_of_integers k)
        ==> inverse (beal_packet_slot_sigma s) x IN
            ring_carrier (ring_of_integers k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_packet_slot] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_INV) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GALOIS_GROUP)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  ASM SET_TAC[]);;

(* A multiset of slots, as a multiplicity function *)
let beal_packet_slots = new_definition
 `beal_packet_slots (k:K ring) (mm:beal_packet_slot->num) <=>
    beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> beal_packet_slot k z)`;;

(* A multiset of slots is a multiset *)
let BEAL_PACKET_SLOTS_MULTISET = prove
 (`!(k:K ring) mm. beal_packet_slots k mm ==> beal_wp_multiset mm`,
  SIMP_TAC[beal_packet_slots]);;

(* The members of a multiset of slots are slots *)
let BEAL_PACKET_SLOTS_MEM = prove
 (`!(k:K ring) mm z.
        beal_packet_slots k mm /\ ~(mm z = 0) ==> beal_packet_slot k z`,
  SIMP_TAC[beal_packet_slots]);;

(* The empty multiset of slots *)
let BEAL_PACKET_SLOTS_ZERO = prove
 (`!k:K ring. beal_packet_slots k (\z. 0)`,
  REWRITE_TAC[beal_packet_slots; BEAL_WP_MULTISET_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Leaves: width and shaping.                                                *)
(* ------------------------------------------------------------------------- *)

(* The width of a leaf *)
let beal_packet_leaf_width = new_definition
 `beal_packet_leaf_width (k:K ring) (q:num) (R:beal_packet_leaf) =
    log(&(CARD(beal_packet_leaf_alpha R))) /
    (&q * &(extension_degree (subfield_generated k {},k) I))`;;

(* A shaped leaf. The three expectations are sum / CARD, over the batch      *)
(* coordinates, the complex embeddings of K and the alphabet.                *)
let beal_packet_leaf_shaped = new_definition
 `beal_packet_leaf_shaped (k:K ring) (q:num) (R:beal_packet_leaf) (e:real) <=>
    log(&1 +
        sum {i | i < q}
            (\i. sum (complex_embeddings k)
                     (\sg. sum (beal_packet_leaf_alpha R)
                               (\x. norm(sg (beal_packet_leaf_sig R x i))
                                    pow 2) /
                           &(CARD(beal_packet_leaf_alpha R))) /
                 &(CARD(complex_embeddings k))) / &q) / &2 <=
    beal_packet_leaf_width k q R + beal_log_root_disc k / &2 -
    log(&2 * pi * exp(&1)) / &2 + e`;;

(* ------------------------------------------------------------------------- *)
(* Stages: the twisted cyclic convolution, the gate, tameness.               *)
(* ------------------------------------------------------------------------- *)

(* Twisted cyclic convolution: the coordinate n of the product of x and y *)
let beal_packet_stage_mul = new_definition
 `beal_packet_stage_mul (k:K ring) (q:num) (S:beal_packet_stage)
                        (x:num->K) (y:num->K) (n:num) =
    ring_sum (ring_of_integers k) {i | i < q}
      (\i. ring_sum (ring_of_integers k) {j | j < q}
             (\j. if i + j = n
                  then ring_mul (ring_of_integers k) (x i) (y j)
                  else if i + j = n + q
                  then ring_mul (ring_of_integers k)
                         (beal_packet_stage_delta S)
                         (ring_mul (ring_of_integers k) (x i) (y j))
                  else ring_0 (ring_of_integers k)))`;;

(* Bilinear gate *)
let beal_packet_stage_gate = new_definition
 `beal_packet_stage_gate (k:K ring) (q:num) (S:beal_packet_stage)
                         (x:num->K) (y:num->K) =
    beal_packet_stage_mul k q S
      (rmatrix_apply (ring_of_integers k) {i | i < q} {j | j < q}
                     (beal_packet_stage_m S) x)
      (rmatrix_apply (ring_of_integers k) {i | i < q} {j | j < q}
                     (beal_packet_stage_m S) y)`;;

(* Tameness: size tolerance c for this gate and alphabet (a conjunction of   *)
(* two conditions)                                                           *)
let beal_packet_stage_tame = new_definition
 `beal_packet_stage_tame (k:K ring) (q:num) (S:beal_packet_stage)
                         (R:beal_packet_leaf) (c:real) <=>
    (!sg x i. sg IN complex_embeddings k /\
              x IN beal_packet_leaf_alpha R /\ i < q
              ==> norm(sg (beal_packet_leaf_sig R x i)) <=
                  exp(beal_packet_leaf_width k q R + c)) /\
    (!sg x y i. sg IN complex_embeddings k /\
                x IN beal_packet_leaf_alpha R /\
                y IN beal_packet_leaf_alpha R /\ i < q
                ==> norm(sg (beal_packet_stage_gate k q S
                               (beal_packet_leaf_sig R x)
                               (beal_packet_leaf_sig R y) i)) <=
                    exp(&2 * beal_packet_leaf_width k q R + c))`;;

(* The convolution is an integer of K, for all arguments *)
let BEAL_PACKET_STAGE_MUL = prove
 (`!(k:K ring) q S x y n.
        beal_packet_stage_mul k q S x y n IN ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_packet_stage_mul; RING_SUM]);;

(* The gate is an integer of K, for all arguments *)
let BEAL_PACKET_STAGE_GATE = prove
 (`!(k:K ring) q S x y n.
        beal_packet_stage_gate k q S x y n IN
        ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_packet_stage_gate; BEAL_PACKET_STAGE_MUL]);;

let BEAL_PACKET_STAGE_TAME_OUTPUT = prove
 (`!(k:K ring) q S R c sg x y i.
        beal_packet_stage_tame k q S R c /\
        sg IN complex_embeddings k /\
        x IN beal_packet_leaf_alpha R /\
        y IN beal_packet_leaf_alpha R /\ i < q
        ==> norm(sg (beal_packet_stage_gate k q S
                       (beal_packet_leaf_sig R x)
                       (beal_packet_leaf_sig R y) i)) <=
            exp(&2 * beal_packet_leaf_width k q R + c)`,
  REWRITE_TAC[beal_packet_stage_tame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Packets: assignments and the environment of the independent variables.    *)
(* ------------------------------------------------------------------------- *)

(* The set of the assignments: a letter for every a in A and truth value *)
let beal_packet_assign = new_definition
 `beal_packet_assign (A:idx->bool) (P:beal_packet) =
    ixpi A (\a. ixpi (ixnums 2)
                     (\b:idx. beal_packet_leaf_alpha (beal_packet_leaf P a)))`;;

(* The letter of the assignment x at a, b *)
let beal_packet_letter = new_definition
 `beal_packet_letter (A:idx->bool) (x:idx) (a:idx) (b:bool) =
    ixapp (ixnums 2) (ixapp A x a) (if b then Ixn 1 else Ixn 0)`;;

(* The assignment with the letters f a b *)
let beal_packet_assign_mk = new_definition
 `beal_packet_assign_mk (A:idx->bool) (f:idx->bool->idx) =
    ixfun A (\a. ixfun (ixnums 2) (\b. f a (b = Ixn 1)))`;;

(* The environment: independent variables *)
let beal_packet_env = new_definition
 `beal_packet_env (A:idx->bool) (P:beal_packet) =
    beal_cone_env_pi A
      (\a. beal_cone_env_pi (ixnums 2)
             (\b. beal_cone_env_atom
                    (beal_angle_side (beal_packet_angle P) (b = Ixn 1))
                    (beal_packet_leaf_alpha (beal_packet_leaf P a))))`;;

(* The code of the truth values in ixnums 2 (false is Ixn 0, true is Ixn 1) *)
let BEAL_PACKET_BOOL_CODE = prove
 (`!b. (if b then Ixn 1 else Ixn 0) IN ixnums 2 /\
       ((if b then Ixn 1 else Ixn 0) = Ixn 1 <=> b)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]);;

(* Every element of ixnums 2 is the code of a truth value *)
let BEAL_PACKET_BOOL_CODE_CASES = prove
 (`!c. c IN ixnums 2 ==> (if c = Ixn 1 then Ixn 1 else Ixn 0) = c`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]);;

(* The components of an assignment, on the codes *)
let BEAL_PACKET_ASSIGN_APP = prove
 (`!A (P:beal_packet) x a.
        FINITE A /\ a IN A /\ x IN beal_packet_assign A P
        ==> ixapp A x a IN
            ixpi (ixnums 2)
              (\b:idx. beal_packet_leaf_alpha (beal_packet_leaf P a)) /\
            !c. c IN ixnums 2
                ==> ixapp (ixnums 2) (ixapp A x a) c IN
                    beal_packet_leaf_alpha (beal_packet_leaf P a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_packet_assign] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_FINITE_IXNUMS]);;

(* The letters of an assignment lie in the alphabets *)
let BEAL_PACKET_LETTER = prove
 (`!A (P:beal_packet) x a b.
        FINITE A /\ a IN A /\ x IN beal_packet_assign A P
        ==> beal_packet_letter A x a b IN
            beal_packet_leaf_alpha (beal_packet_leaf P a)`,
  ASM_SIMP_TAC[beal_packet_letter; BEAL_PACKET_ASSIGN_APP;
    BEAL_PACKET_BOOL_CODE]);;

(* The typing of an assignment given by its letters *)
let BEAL_PACKET_ASSIGN_MK = prove
 (`!A (P:beal_packet) f.
        FINITE A /\
        (!a b. a IN A
               ==> f a b IN beal_packet_leaf_alpha (beal_packet_leaf P a))
        ==> beal_packet_assign_mk A f IN beal_packet_assign A P`,
  ASM_SMT_TAC[beal_packet_assign; beal_packet_assign_mk; TR_BASIC_IXFUN_IN_IXPI;
    TR_BASIC_FINITE_IXNUMS]);;

(* The letters of an assignment given by its letters *)
let BEAL_PACKET_LETTER_MK = prove
 (`!A f a b.
        FINITE A /\ a IN A
        ==> beal_packet_letter A (beal_packet_assign_mk A f) a b = f a b`,
  ASM_SMT_TAC[beal_packet_letter; beal_packet_assign_mk; TR_BASIC_IXAPP_IXFUN;
    TR_BASIC_FINITE_IXNUMS; BEAL_PACKET_BOOL_CODE]);;

(* Assignments with the same letters are equal *)
let BEAL_PACKET_ASSIGN_EXT = prove
 (`!A (P:beal_packet) x y.
        FINITE A /\ x IN beal_packet_assign A P /\
        y IN beal_packet_assign A P /\
        (!a b. a IN A ==> beal_packet_letter A x a b = beal_packet_letter A y a b)
        ==> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_packet_letter] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`A:idx->bool`; `P:beal_packet`; `x:idx`]
    BEAL_PACKET_ASSIGN_APP) THEN
  MP_TAC(ISPECL [`A:idx->bool`; `P:beal_packet`; `y:idx`]
    BEAL_PACKET_ASSIGN_APP) THEN
  ASM_SMT_TAC[TR_BASIC_IXPI_EXT; beal_packet_assign; TR_BASIC_FINITE_IXNUMS;
    BEAL_PACKET_BOOL_CODE_CASES]);;

(* The set of the assignments is finite *)
let BEAL_PACKET_ASSIGN_FINITE = prove
 (`!A (P:beal_packet).
        FINITE A /\
        (!a. a IN A ==> FINITE (beal_packet_leaf_alpha (beal_packet_leaf P a)))
        ==> FINITE (beal_packet_assign A P)`,
  ASM_SMT_TAC[beal_packet_assign; TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXNUMS]);;

(* The set of the assignments is not empty *)
let BEAL_PACKET_ASSIGN_NONEMPTY = prove
 (`!A (P:beal_packet).
        (!a. a IN A ==> ~(beal_packet_leaf_alpha (beal_packet_leaf P a) = {}))
        ==> ~(beal_packet_assign A P = {})`,
  ASM_SMT_TAC[beal_packet_assign; TR_BASIC_IXPI_EQ_EMPTY]);;

(* The carrier of the environment is the set of the assignments *)
let BEAL_PACKET_ENV_CARRIER = prove
 (`!A (P:beal_packet).
        FINITE A
        ==> beal_cone_env_carrier (beal_packet_env A P) =
            beal_packet_assign A P`,
  SIMP_TAC[beal_packet_env; beal_packet_assign; BEAL_CONE_ENV_PI;
           TR_BASIC_FINITE_IXNUMS; BEAL_CONE_ENV_ATOM]);;

(* The relation of the environment: agreement on the letters whose side      *)
(* lies in the sector                                                        *)
let BEAL_PACKET_ENV_REL = prove
 (`!A (P:beal_packet) si x y.
        FINITE A
        ==> (beal_cone_env_rel (beal_packet_env A P) si x y <=>
             x IN beal_packet_assign A P /\ y IN beal_packet_assign A P /\
             !a b. a IN A /\
                   beal_cone_sector_le
                     (beal_angle_side (beal_packet_angle P) b) si
                   ==> beal_packet_letter A x a b =
                       beal_packet_letter A y a b)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_packet_env; BEAL_CONE_ENV_PI; TR_BASIC_FINITE_IXNUMS;
    BEAL_CONE_ENV_ATOM; GSYM beal_packet_assign] THEN
  ASM_CASES_TAC `x IN beal_packet_assign A (P:beal_packet)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y IN beal_packet_assign A (P:beal_packet)` THEN
  ASM_REWRITE_TAC[beal_packet_letter] THEN EQ_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_BOOL_CODE];
    ASM_SMT_TAC[BEAL_PACKET_ASSIGN_APP; BEAL_PACKET_BOOL_CODE_CASES]]);;

(* The environment of a packet has a finite nonempty carrier (what every     *)
(* statement about prices of tests on beal_packet_env A P needs)             *)
let BEAL_PACKET_ENV_FINITE = prove
 (`!(k:K ring) q A P.
        FINITE A /\ beal_packet k q A P
        ==> FINITE (beal_cone_env_carrier (beal_packet_env A P)) /\
            ~(beal_cone_env_carrier (beal_packet_env A P) = {})`,
  ASM_SMT_TAC[beal_packet; beal_packet_is_leaf; BEAL_PACKET_ENV_CARRIER;
    BEAL_PACKET_ASSIGN_FINITE; BEAL_PACKET_ASSIGN_NONEMPTY]);;

(* ------------------------------------------------------------------------- *)
(* Signals, outputs and rows.                                                *)
(* ------------------------------------------------------------------------- *)

let beal_packet_sig = new_definition
 `beal_packet_sig (A:idx->bool) (P:beal_packet) (a:idx) (b:bool) (i:num)
                  (x:idx) =
    beal_packet_leaf_sig (beal_packet_leaf P a)
                         (beal_packet_letter A x a b) i`;;

(* Output *)
let beal_packet_out = new_definition
 `beal_packet_out (k:K ring) (q:num) (A:idx->bool) (P:beal_packet)
                  (a:idx) (i:num) (x:idx) =
    beal_packet_stage_gate k q (beal_packet_stage P)
      (beal_packet_leaf_sig (beal_packet_leaf P a)
                            (beal_packet_letter A x a F))
      (beal_packet_leaf_sig (beal_packet_leaf P a)
                            (beal_packet_letter A x a T)) i`;;

(* Linear combination of outputs *)
let beal_packet_row = new_definition
 `beal_packet_row (k:K ring) (q:num) (A:idx->bool) (P:beal_packet)
                  (u:idx->K) (i:num) (x:idx) =
    ring_sum (ring_of_integers k) A
      (\a. ring_mul (ring_of_integers k) (u a)
                    (beal_packet_out k q A P a i x))`;;

(* The signal is an integer of K *)
let BEAL_PACKET_SIG = prove
 (`!(k:K ring) q A P a b i x.
        FINITE A /\ beal_packet k q A P /\ a IN A /\ i < q /\
        x IN beal_packet_assign A P
        ==> beal_packet_sig A P a b i x IN ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_packet_sig; BEAL_PACKET_LEAF_SIG_INTEGER; BEAL_PACKET_LEAF;
    BEAL_PACKET_LETTER]);;

(* The output is an integer of K, for all arguments *)
let BEAL_PACKET_OUT = prove
 (`!(k:K ring) q A P a i x.
        beal_packet_out k q A P a i x IN ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_packet_out; BEAL_PACKET_STAGE_GATE]);;

(* The row is an integer of K, for all arguments *)
let BEAL_PACKET_ROW = prove
 (`!(k:K ring) q A P u i x.
        beal_packet_row k q A P u i x IN ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_packet_row; RING_SUM]);;

let BEAL_PACKET_TYPED_PROJ = prove
 (`!A (P:beal_packet) a b.
        FINITE A /\ a IN A
        ==> beal_cone_env_typed (beal_packet_env A P)
              (beal_angle_side (beal_packet_angle P) b)
              (\x. beal_packet_letter A x a b)`,
  ASM_SMT_TAC[beal_cone_env_typed; BEAL_PACKET_ENV_REL; beal_cone_sector_le]);;

let BEAL_PACKET_TYPED_SIG = prove
 (`!A (P:beal_packet) a b i.
        FINITE A /\ a IN A
        ==> beal_cone_env_typed (beal_packet_env A P)
              (beal_angle_side (beal_packet_angle P) b)
              (beal_packet_sig A P a b i)`,
  ASM_SMT_TAC[BEAL_PACKET_TYPED_PROJ; beal_cone_env_typed; beal_packet_sig]);;

(* Every function of the assignment is typed for the ambient sector *)
let BEAL_PACKET_TYPED = prove
 (`!A (P:beal_packet) (f:idx->Y).
        FINITE A
        ==> beal_cone_env_typed (beal_packet_env A P)
              (beal_angle_all (beal_packet_angle P)) f`,
  ASM_SMT_TAC[beal_cone_env_typed; BEAL_PACKET_ENV_REL; BEAL_PACKET_ASSIGN_EXT;
    BEAL_ANGLE_SIDE_LE]);;

let BEAL_PACKET_TYPED_ROW = prove
 (`!(k:K ring) q A P u i.
        FINITE A
        ==> beal_cone_env_typed (beal_packet_env A P)
              (beal_angle_all (beal_packet_angle P))
              (beal_packet_row k q A P u i)`,
  SIMP_TAC[BEAL_PACKET_TYPED]);;

(* ------------------------------------------------------------------------- *)
(* Markers and taps as tests on the environment of the packet.               *)
(* ------------------------------------------------------------------------- *)

let beal_packet_marker_win = new_definition
 `beal_packet_marker_win (k:K ring) (A:idx->bool) (P:beal_packet)
                         (a:idx) (s:beal_packet_slot) (b:bool) (i:num) =
    beal_wp_win_marker k (beal_packet_env A P)
      (beal_angle_side (beal_packet_angle P) b)
      (\x. inverse (beal_packet_slot_sigma s) (beal_packet_sig A P a b i x))`;;

(* Mark one slot on both leaves *)
let beal_packet_marker = new_definition
 `beal_packet_marker (k:K ring) (q:num) (A:idx->bool) (P:beal_packet)
                     (a:idx) (s:beal_packet_slot) (h:real) =
    beal_wp_test_sum k (beal_packet_env A P) (:bool)
      (\b. beal_wp_test_sum k (beal_packet_env A P) {i | i < q}
             (\i. beal_wp_test_win
                    (beal_packet_marker_win k A P a s b i)
                    (beal_angle_leaf (beal_packet_angle P)
                                     (beal_packet_slot_band s)) h))`;;

(* Mark slots on the packet leaves *)
let beal_packet_markers = new_definition
 `beal_packet_markers (k:K ring) (q:num) (A:idx->bool) (P:beal_packet)
                      (ss:idx->beal_packet_slot->num) (h:real) =
    beal_wp_test_sum k (beal_packet_env A P) A
      (\a. beal_wp_multiset_bind (ss a)
             (\z. beal_packet_marker k q A P a z h))`;;

let beal_packet_row_tap = new_definition
 `beal_packet_row_tap (k:K ring) (q:num) (A:idx->bool) (P:beal_packet)
                      (u:idx->K) (i:num) (m:num) =
    beal_wp_tap_mk (beal_packet_env A P)
                   (beal_angle_cut (beal_packet_angle P))
                   (beal_packet_row k q A P u i) m`;;

(* Tap all batch coordinates of the row, exactly (m = 0) or modulo m *)
let beal_packet_tap = new_definition
 `beal_packet_tap (k:K ring) (q:num) (A:idx->bool) (P:beal_packet)
                  (u:idx->K) (h:real) (m:num) =
    beal_wp_test_sum k (beal_packet_env A P) {i | i < q}
      (\i. beal_wp_test_tap (beal_packet_row_tap k q A P u i m) h)`;;

(* Array of taps after taking linear combinations *)
let beal_packet_taps = new_definition
 `beal_packet_taps (k:K ring) (q:num) (A:idx->bool) (P:beal_packet)
                   (B:idx->idx->K) (h:idx->real) (m:num) =
    beal_wp_test_sum k (beal_packet_env A P) A
      (\a. beal_packet_tap k q A P (B a) (h a) m)`;;

(* The components of a marker window *)
let BEAL_PACKET_MARKER_WIN_CLAUSES = prove
 (`!(k:K ring) A P a s b i.
        beal_wp_win_cut (beal_packet_marker_win k A P a s b i) =
        beal_cut_full (beal_angle_side (beal_packet_angle P) b) /\
        beal_wp_win_x (beal_packet_marker_win k A P a s b i) =
        RESTRICTION (beal_cone_env_carrier (beal_packet_env A P))
          (\x. inverse (beal_packet_slot_sigma s)
                       (beal_packet_sig A P a b i x)) /\
        beal_wp_win_d (beal_packet_marker_win k A P a s b i) = ring_1 k /\
        beal_wp_win_tau (beal_packet_marker_win k A P a s b i) = &0`,
  REWRITE_TAC[beal_packet_marker_win; BEAL_WP_WIN_MARKER_CLAUSES]);;

(* The marker window is a valid window *)
let BEAL_PACKET_MARKER_WIN = prove
 (`!(k:K ring) q A P a s b i.
        number_field k /\ FINITE A /\ beal_packet k q A P /\ a IN A /\ i < q /\
        beal_packet_slot k s
        ==> beal_wp_win k (beal_packet_env A P)
                        (beal_packet_marker_win k A P a s b i)`,
  ASM_SMT_TAC[beal_packet_marker_win; BEAL_WP_WIN_MARKER; BEAL_PACKET_ENV_CARRIER;
    BEAL_PACKET_SLOT_INVERSE; BEAL_PACKET_SIG; BEAL_PACKET_TYPED_SIG;
    beal_cone_env_typed]);;

(* The marker is a valid test, for all arguments *)
let BEAL_PACKET_MARKER = prove
 (`!(k:K ring) q A P a s h.
        beal_wp_test k (beal_packet_env A P) (beal_packet_marker k q A P a s h)`,
  REWRITE_TAC[beal_packet_marker; BEAL_WP_TEST_SUM]);;

(* The markers are a valid test, for all arguments *)
let BEAL_PACKET_MARKERS = prove
 (`!(k:K ring) q A P ss h.
        beal_wp_test k (beal_packet_env A P)
                     (beal_packet_markers k q A P ss h)`,
  REWRITE_TAC[beal_packet_markers; BEAL_WP_TEST_SUM]);;

(* Every integral function of the assignment gives a tap across the cut of   *)
(* the angle (by BEAL_PACKET_TYPED)                                          *)
let BEAL_PACKET_TAP_MK = prove
 (`!(k:K ring) A (P:beal_packet) f m.
        FINITE A /\
        (!x. x IN beal_packet_assign A P
             ==> f x IN ring_carrier (ring_of_integers k))
        ==> beal_wp_tap k (beal_packet_env A P)
              (beal_wp_tap_mk (beal_packet_env A P)
                              (beal_angle_cut (beal_packet_angle P)) f m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WP_TAP_MK THEN
  ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER; BEAL_ANGLE_CUT_I; BEAL_PACKET_TYPED]);;

(* The components of a row tap *)
let BEAL_PACKET_ROW_TAP_CLAUSES = prove
 (`!(k:K ring) q A P u i m.
        beal_wp_tap_cut (beal_packet_row_tap k q A P u i m) =
        beal_angle_cut (beal_packet_angle P) /\
        beal_wp_tap_x (beal_packet_row_tap k q A P u i m) =
        RESTRICTION (beal_cone_env_carrier (beal_packet_env A P))
                    (beal_packet_row k q A P u i) /\
        beal_wp_tap_m (beal_packet_row_tap k q A P u i m) = m`,
  REWRITE_TAC[beal_packet_row_tap; BEAL_WP_TAP_MK_CLAUSES]);;

(* The row tap is a valid tap *)
let BEAL_PACKET_ROW_TAP = prove
 (`!(k:K ring) q A P u i m.
        FINITE A
        ==> beal_wp_tap k (beal_packet_env A P)
                        (beal_packet_row_tap k q A P u i m)`,
  ASM_SMT_TAC[beal_packet_row_tap; BEAL_PACKET_TAP_MK; BEAL_PACKET_ROW]);;

(* The tap is a valid test, for all arguments *)
let BEAL_PACKET_TAP = prove
 (`!(k:K ring) q A P u h m.
        beal_wp_test k (beal_packet_env A P) (beal_packet_tap k q A P u h m)`,
  REWRITE_TAC[beal_packet_tap; BEAL_WP_TEST_SUM]);;

(* The taps are a valid test, for all arguments *)
let BEAL_PACKET_TAPS = prove
 (`!(k:K ring) q A P B h m.
        beal_wp_test k (beal_packet_env A P) (beal_packet_taps k q A P B h m)`,
  REWRITE_TAC[beal_packet_taps; BEAL_WP_TEST_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Equality of leaves, stages and packets up to what lies outside the        *)
(* carriers (agreement on the carriers), and the congruences of the          *)
(* environment, of the signal and of the markers.                            *)
(* ------------------------------------------------------------------------- *)

let beal_packet_leaf_eq = new_definition
 `beal_packet_leaf_eq (q:num) (R:beal_packet_leaf) (R':beal_packet_leaf) <=>
    beal_packet_leaf_alpha R = beal_packet_leaf_alpha R' /\
    (!x i. x IN beal_packet_leaf_alpha R /\ i < q
           ==> beal_packet_leaf_sig R x i = beal_packet_leaf_sig R' x i)`;;

let beal_packet_stage_eq = new_definition
 `beal_packet_stage_eq (q:num) (S:beal_packet_stage) (S':beal_packet_stage) <=>
    beal_packet_stage_delta S = beal_packet_stage_delta S' /\
    (!i j. i < q /\ j < q
           ==> beal_packet_stage_m S i j = beal_packet_stage_m S' i j)`;;

let beal_packet_eq = new_definition
 `beal_packet_eq (q:num) (A:idx->bool) (P:beal_packet) (P':beal_packet) <=>
    beal_packet_angle P = beal_packet_angle P' /\
    beal_packet_stage_eq q (beal_packet_stage P) (beal_packet_stage P') /\
    (!a. a IN A
         ==> beal_packet_leaf_eq q (beal_packet_leaf P a)
                                   (beal_packet_leaf P' a))`;;

let BEAL_PACKET_EQ_REFL = prove
 (`!q A (P:beal_packet). beal_packet_eq q A P P`,
  REWRITE_TAC[beal_packet_eq; beal_packet_stage_eq; beal_packet_leaf_eq]);;

(* The congruence of beal_cone_env_pi in the family of environments (from    *)
(* its definition in Beal/beal_cone_environment.ml)                          *)
let BEAL_PACKET_ENV_PI_CONGR = prove
 (`!K E E'. (!k. k IN K ==> E k = E' k)
            ==> beal_cone_env_pi K E = beal_cone_env_pi K E'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_env_pi] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[TR_BASIC_IXPI_EQ; PAIR_EQ]);;

(* The assignments and the environment *)
let BEAL_PACKET_EQ_ENV = prove
 (`!q A (P:beal_packet) P'.
        beal_packet_eq q A P P'
        ==> beal_packet_assign A P = beal_packet_assign A P' /\
            beal_packet_env A P = beal_packet_env A P'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_packet_eq; beal_packet_leaf_eq] THEN
  STRIP_TAC THEN REWRITE_TAC[beal_packet_assign; beal_packet_env] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC BEAL_PACKET_ENV_PI_CONGR THEN ASM_SIMP_TAC[]]);;

(* The signal *)
let BEAL_PACKET_EQ_SIG = prove
 (`!q A (P:beal_packet) P' a b i x.
        beal_packet_eq q A P P' /\ FINITE A /\ a IN A /\ i < q /\
        x IN beal_packet_assign A P
        ==> beal_packet_sig A P a b i x = beal_packet_sig A P' a b i x`,
  ASM_SMT_TAC[beal_packet_eq; beal_packet_leaf_eq; beal_packet_sig;
    BEAL_PACKET_LETTER]);;

(* The marker *)
let BEAL_PACKET_EQ_MARKER = prove
 (`!(k:K ring) q A P P' a s h.
        beal_packet_eq q A P P' /\ FINITE A /\ a IN A
        ==> beal_packet_marker k q A P a s h =
            beal_packet_marker k q A P' a s h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_packet_marker] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PACKET_EQ_ENV) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_packet_eq]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `b:bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[beal_packet_marker_win; beal_wp_win_marker; beal_wp_win_mk;
    PAIR_EQ; FUN_EQ_THM; RESTRICTION] THEN ASM_SMT_TAC[BEAL_PACKET_EQ_SIG;
    BEAL_PACKET_ENV_CARRIER]);;

(* The markers, also in the family of multisets of slots *)
let BEAL_PACKET_EQ_MARKERS = prove
 (`!(k:K ring) q A P P' ss ss' h.
        beal_packet_eq q A P P' /\ FINITE A /\
        (!a. a IN A ==> ss a = ss' a)
        ==> beal_packet_markers k q A P ss h =
            beal_packet_markers k q A P' ss' h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_packet_markers] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PACKET_EQ_ENV) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `a:idx` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[BEAL_PACKET_EQ_MARKER]);;

type_invention_error := false;;
