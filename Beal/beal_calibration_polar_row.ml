(* ========================================================================= *)
(* The row form of the polar estimate. A row is a signal sig with values in  *)
(* vectors on the letters, tapped across a cut after an action; the forward  *)
(* action is the pure one, the backward action the negative one through a    *)
(* transmission T. The reading of the idle action at full depth H and        *)
(* modulus M is bounded above by a reading mid that interpolates, at 1/2,    *)
(* between the forward endpoint and the backward path, with the price of     *)
(* the residue upgrades (BEAL_CAL_POLAR_AUX_ROW_POLAR).                      *)
(*                                                                           *)
(* The constants (all with the prefix beal_cal_polar_aux_):                  *)
(*   :beal_cal_polar_aux_row     the rows: the tuples (c,sig,d,U,t,H,T,m,M); *)
(*                               validity beal_cal_polar_aux_row k s A r     *)
(*   _row_c r, _row_sig r, _row_d r, _row_u r, _row_t r, _row_h r,           *)
(*   _row_tt r, _row_m r, _row_mm r                                          *)
(*                               the components c, sig, d, U, t, H, T, m, M  *)
(*                               (_row_t, _row_tt are t, T and _row_m,       *)
(*                               _row_mm are m, M; T is the truth constant)  *)
(*   _row_ans k s r a x          the answer of the action a to the vector    *)
(*                               sig r x                                     *)
(*   _row_fwd k s r, _row_bwd k r                                            *)
(*                               the forward and the backward action         *)
(*   _row_taps L k s A r a h m   the sup over the letters i of the tap       *)
(*                               readings of the answers of a, at the depth  *)
(*                               h i and the modulus m                       *)
(*   _row_path L k s A r a       the taps at the depths d + beal_cal_act_h   *)
(*                               a i and the modulus 0                       *)
(*   _row_endpt L k s A r a m    the sup of the path and of the taps at the  *)
(*                               depth H and the modulus m                   *)
(*   _row_price k s r a m        the price of the action a at the modulus m  *)
(*   _row_hybrid k s r x i       the hybrid: cipher rows forward,            *)
(*                               transverse rows backward                    *)
(*   _row_mult r i               the N of T at the letters ixinl (ixinr j),  *)
(*                               1 at the other letters                      *)
(*   _row_bundle L k s A r i d y z                                           *)
(*                               the three interpolated supplies for the     *)
(*                               letter i                                    *)
(*   _row_hi k s r i, _row_lo k s r i                                        *)
(*                               the midpoint heights for m and for          *)
(*                               m * mult                                    *)
(*   _row_mid L k s A r          the midpoint reading                        *)
(*   _row_test_price k s r i     the price of the letter i                   *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_move.ml,                          *)
(* Beal/beal_calibration_move_bounds.ml, Beal/beal_calibration_primed.ml and *)
(* of the sector tap files).                                                 *)
(* - Everything is at the type complex (a row depends on an input s):        *)
(*   k:complex ring, s:beal_input with beal_spectral_field k /\              *)
(*   beal_spectral_input k emb s. The series L:beal_series (type variables   *)
(*   A of the laboratories and I of the index) is arbitrary:                 *)
(*   Beal/beal_calibration_polar_proof.ml uses the series of a scaled model. *)
(*   An action a is a pair (its type is inferred).                           *)
(* - A is ONE environment A:beal_env; the readings are readings on the       *)
(*   constant family \n. A (as beal_pc_read_tap_mod); its carrier is finite  *)
(*   and not empty: FINITE (beal_cone_env_carrier A) /\                      *)
(*   ~(beal_cone_env_carrier A = {}).                                        *)
(* - A row is the TUPLE r = (c,sig,d,U,t,H,T,m,M) with the validity          *)
(*   predicate beal_cal_polar_aux_row k s A r (for an explicit tuple:        *)
(*   BEAL_CAL_POLAR_AUX_ROW_TUPLE, with which                                *)
(*   Beal/beal_calibration_polar_proof.ml builds rows). Its conjuncts: the   *)
(*   type of sig (sig x i is an integer of k for x in the carrier of A and i *)
(*   a letter), the typing of sig, the type of T (beal_cal_trans k s), and   *)
(*   0 <= t, t <= U, d + U <= H, ~(M = 0), (m * N) divides M in this order   *)
(*   (N of T; BEAL_CAL_POLAR_AUX_ROW_HT, _HU, _HH, _HM_NE, _HM_DVD).         *)
(*   sig:idx->idx->complex is not normalized.                                *)
(* - The typing of the vector-valued sig is stated AT EACH LETTER:           *)
(*   !i. i IN letters ==> beal_cone_env_typed A (beal_cut_i c) (\x. sig x i) *)
(*   (BEAL_CAL_POLAR_AUX_ROW_TYPED). This is equivalent to the typing of     *)
(*   \x. RESTRICTION letters (sig x) (the convention of the sector tap files *)
(*   for function-valued signals) and is the form in which it is used        *)
(*   (BEAL_CAL_POLAR_AUX_ROW_TYPED_ANS) and supplied                         *)
(*   (Beal/beal_calibration_polar_proof.ml: BEAL_PACKET_TYPED).              *)
(* - beal_cal_polar_aux_row_ans k s r a x, the matrix of a applied to the    *)
(*   vector sig r x, is rmatrix_apply (ring_of_integers k) letters letters   *)
(*   (beal_cal_act_mat a) (sig r x): the very term of beal_cal_state_resp,   *)
(*   so that the answers of the row of a state are the responses of the      *)
(*   state by one unfolding (Beal/beal_calibration_polar_proof.ml). Its      *)
(*   values at the letters are integers for ALL arguments                    *)
(*   (BEAL_CAL_POLAR_AUX_ROW_ANS). Arithmetic of the integers of k is that   *)
(*   of ring_of_integers k (written O); the laws of sector taps              *)
(*   (Beal/beal_probe_calculus_tap_matrix.ml, Beal/beal_sector_tap_basic.ml) *)
(*   are written in the operations of k, which agree on integers             *)
(*   (RING_OF_INTEGERS, RING_SUM_RING_OF_INTEGERS).                          *)
(* - Letters: a letter is i IN beal_cal_letter (beal_spectral_input_m s);    *)
(*   the three kinds of letters are ixinl (ixinl j) with j IN                *)
(*   beal_cal_x_coord (..), ixinl (ixinr i) with i IN ixnums 2, and ixinr i  *)
(*   with i IN beal_cal_coord (..). The case distinctions on the letter      *)
(*   (beal_cal_polar_aux_row_hybrid, _row_mult) are nested ixcase, with      *)
(*   _CLAUSES theorems.                                                      *)
(* - A world value x is x:I->(A,I)beal_pc_samples->idx with                  *)
(*   beal_pc_val (\n. beal_cone_env_carrier A) x; a function f of it is      *)
(*   \n om. f (x n om) (the variable k is the field).                        *)
(* - That the matrix of an action a is a unit is                             *)
(*   ring_unit O (ring_det O letters (beal_cal_act_mat a)).                  *)
(* - Readings: R <= S is beal_pc_read_le R S, sup is beal_pc_read_sup, the   *)
(*   sup over the letters is beal_pc_read_fsup L (\n. A) letters; the        *)
(*   interpolation at 1/2 is beal_pc_read_interp L (\n. A) (&1 / &2); an     *)
(*   upper bound with a constant e is beal_pc_read_ub .. (\n. e).            *)
(* - The hypothesis ~beal_countable_inter_filter (FST L) stands in           *)
(*   BEAL_CAL_POLAR_AUX_ROW_SEES_BUNDLE, _SEES_TAPS (and their _FULL forms), *)
(*   _BUNDLE_FWD, _BUNDLE_BWD, _INTERP_MID, _BASE_LE_MID, _UB_LETTER,        *)
(*   _UB_MID, _POLAR.                                                        *)
(* - Logarithms: the logarithm of the natural numbers m, M, mult i in the    *)
(*   DEFINITIONS beal_cal_polar_aux_row_price and _row_test_price is         *)
(*   lib_rlog (&m) (defined for every m; the term of                         *)
(*   beal_cal_state_res_cost, so that the price identity of                  *)
(*   Beal/beal_calibration_polar_proof.ml is                                 *)
(*   BEAL_CAL_STATE_DENOM_MUL_RES_COST); the logarithm of N in               *)
(*   BEAL_CAL_POLAR_AUX_ROW_SUM_TEST_PRICE and _POLAR is                     *)
(*   log (&(beal_cal_trans_n T)) (N is positive by the validity of T; the    *)
(*   term of beal_cal_polar). The degree of the field over Q is              *)
(*   extension_degree (subfield_generated k {},k) I; the product             *)
(*   (U - t) * 2 * degree * log N associates as in beal_cal_polar.           *)
(* - BEAL_CAL_POLAR_AUX_ROW_POLAR: the existential reading carries           *)
(*   beal_pc_read L (\n. A) S inside the existential.                        *)
(* - Hypotheses. BEAL_CAL_POLAR_AUX_ROW_Z_EQ has none (the two block         *)
(*   matrices have the same rows on the Z letters); _MULT_DVD and _BWD_H     *)
(*   hold for every code i; _FWD_H, _TYPED_ANS, _TYPED_HYBRID need the       *)
(*   validity of the row only (every code i, every pair a);                  *)
(*   _BUNDLE_LE_MID needs i a letter only; the typing of the answers, of     *)
(*   the hybrid and of the readings (BEAL_CAL_POLAR_AUX_ROW_ANS, _HYBRID,    *)
(*   _TAPS, _PATH, _ENDPT, _BUNDLE, _MID) holds for every tuple r.           *)
(* - BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS, _SEES_BUNDLE: the world is not a      *)
(*   hypothesis (the right sides give it: a sector tap is normalized and the *)
(*   set of letters is not empty); the typing of x and                       *)
(*   beal_pc_world_assigns are.                                              *)
(* - Elsewhere the full hypothesis set (series, field, input, row, and       *)
(*   beal_cal_act for an action variable) is kept also where the proof does  *)
(*   not need all of it.                                                     *)
(* Inputs: Beal/beal_calibration_move_bounds.ml (beal_cal_trans,             *)
(* beal_cal_act_neg, the units, the depth increments),                       *)
(* Beal/beal_sector_tap_definitions.ml (beal_pc_world_has_tap_mod,           *)
(* beal_pc_read_tap_mod), Beal/beal_probe_calculus_reading_laws.ml (the      *)
(* public laws), Beal/beal_probe_calculus_tap_matrix.ml                      *)
(* (BEAL_PC_WORLD_HAS_TAP_MOD_NAT_CAST_MUL, _MUL_VEC, _MUL_VEC_IFF) and      *)
(* Beal/beal_probe_calculus_residue_bound.ml (BEAL_PC_READ_TAP_MOD_UPGRADE,  *)
(* _GROW), both cited in Beal/beal_calibration_polar_row_a.ml, not here,     *)
(* Beal/beal_sector_tap_exact.ml (BEAL_PC_WORLD_SEES_TAP_MOD),               *)
(* Beal/beal_sector_tap_interpolation.ml (BEAL_PC_READ_INTERP_TAP_MOD).      *)
(* The proofs. The part that does not mention a row is in the support file   *)
(* Beal/beal_calibration_polar_row_a.ml: the answer of an action to a        *)
(* vector, beal_cal_polar_aux_apply k m a v, of which                        *)
(* beal_cal_polar_aux_row_ans is the case v = sig r x                        *)
(* (BEAL_CAL_POLAR_AUX_ROW_ANS_APPLY), and the forms of                      *)
(* BEAL_CAL_POLAR_AUX_ROW_HAS_TRANS, _BASIS_CHANGE, _RECOVER for             *)
(* an arbitrary vector-valued world value; the three-step raise of a         *)
(* residue tap (the body of BEAL_CAL_POLAR_AUX_ROW_UB_LETTER).               *)
(* Lemmas of the proofs: BEAL_CAL_POLAR_AUX_ROW_ANS_APPLY,                   *)
(* _ROW_FWD_H_CLAUSES (the depth increments of the forward action at the     *)
(* three kinds of letters), _ROW_SEES_TAPS_FULL, _ROW_SEES_BUNDLE_FULL       *)
(* (BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS and _SEES_BUNDLE with the typing of the *)
(* value and beal_pc_world_assigns on the right side: equivalences for       *)
(* every world and value), _ROW_BUNDLE_INTERP (interpolation of bundles in   *)
(* their three depths), _ROW_PARTS_LE_MID (the three parts of the bundle of  *)
(* a letter are below the midpoint reading), BEAL_CAL_POLAR_AUX_READ_UB_LE   *)
(* (an upper bound by a reading is one by every reading above it).           *)
(* Tactics of the reading calculus used in the proofs: BEAL_PC_NORMAL_TAC    *)
(* (Beal/beal_probe_calculus_reading_laws.ml).                               *)
(* Arithmetic priority: real. Natural-number binders (m, M) annotated.       *)
(* ========================================================================= *)
(* Pruned for this repository: 75 of the 76 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_move_bounds.ml";;
needs "Beal/beal_sector_tap_definitions.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
needs "Beal/beal_probe_calculus_tap_matrix.ml";;
needs "Beal/beal_probe_calculus_residue_bound.ml";;
needs "Beal/beal_sector_tap_exact.ml";;
needs "Beal/beal_sector_tap_interpolation.ml";;
needs "Beal/beal_calibration_polar_row_a.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* One row of the polar estimate: the tuple (c,sig,d,U,t,H,T,m,M).           *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_polar_aux_row",
 `:beal_cut#(idx->idx->complex)#real#real#real#real#beal_cal_trans#num#num`);;

let beal_cal_polar_aux_row_c = new_definition
 `beal_cal_polar_aux_row_c (r:beal_cal_polar_aux_row) = FST r`;;

let beal_cal_polar_aux_row_sig = new_definition
 `beal_cal_polar_aux_row_sig (r:beal_cal_polar_aux_row) = FST(SND r)`;;

let beal_cal_polar_aux_row_d = new_definition
 `beal_cal_polar_aux_row_d (r:beal_cal_polar_aux_row) = FST(SND(SND r))`;;

let beal_cal_polar_aux_row_u = new_definition
 `beal_cal_polar_aux_row_u (r:beal_cal_polar_aux_row) =
    FST(SND(SND(SND r)))`;;

let beal_cal_polar_aux_row_t = new_definition
 `beal_cal_polar_aux_row_t (r:beal_cal_polar_aux_row) =
    FST(SND(SND(SND(SND r))))`;;

let beal_cal_polar_aux_row_h = new_definition
 `beal_cal_polar_aux_row_h (r:beal_cal_polar_aux_row) =
    FST(SND(SND(SND(SND(SND r)))))`;;

let beal_cal_polar_aux_row_tt = new_definition
 `beal_cal_polar_aux_row_tt (r:beal_cal_polar_aux_row) =
    FST(SND(SND(SND(SND(SND(SND r))))))`;;

let beal_cal_polar_aux_row_m = new_definition
 `beal_cal_polar_aux_row_m (r:beal_cal_polar_aux_row) =
    FST(SND(SND(SND(SND(SND(SND(SND r)))))))`;;

let beal_cal_polar_aux_row_mm = new_definition
 `beal_cal_polar_aux_row_mm (r:beal_cal_polar_aux_row) =
    SND(SND(SND(SND(SND(SND(SND(SND r)))))))`;;

(* The validity of a row: the type of sig, the typing of sig at each letter, *)
(* the type of T, and 0 <= t, t <= U, d + U <= H, ~(M = 0), m * N divides M  *)
let beal_cal_polar_aux_row = new_definition
 `beal_cal_polar_aux_row (k:complex ring) (s:beal_input) (A:beal_env)
                         (r:beal_cal_polar_aux_row) <=>
    (!x i. x IN beal_cone_env_carrier A /\
           i IN beal_cal_letter (beal_spectral_input_m s)
           ==> beal_cal_polar_aux_row_sig r x i IN
               ring_carrier (ring_of_integers k)) /\
    (!i. i IN beal_cal_letter (beal_spectral_input_m s)
         ==> beal_cone_env_typed A (beal_cut_i (beal_cal_polar_aux_row_c r))
               (\x. beal_cal_polar_aux_row_sig r x i)) /\
    beal_cal_trans k s (beal_cal_polar_aux_row_tt r) /\
    &0 <= beal_cal_polar_aux_row_t r /\
    beal_cal_polar_aux_row_t r <= beal_cal_polar_aux_row_u r /\
    beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_u r <=
    beal_cal_polar_aux_row_h r /\
    ~(beal_cal_polar_aux_row_mm r = 0) /\
    (beal_cal_polar_aux_row_m r *
     beal_cal_trans_n (beal_cal_polar_aux_row_tt r)) divides
    beal_cal_polar_aux_row_mm r`;;

(* The components of an explicit row *)
let BEAL_CAL_POLAR_AUX_ROW_CLAUSES = prove
 (`!(c:beal_cut) (sig:idx->idx->complex) (d:real) (U:real) (t:real) (H:real)
    (tt:beal_cal_trans) (m:num) (M:num).
        beal_cal_polar_aux_row_c (c,sig,d,U,t,H,tt,m,M) = c /\
        beal_cal_polar_aux_row_sig (c,sig,d,U,t,H,tt,m,M) = sig /\
        beal_cal_polar_aux_row_d (c,sig,d,U,t,H,tt,m,M) = d /\
        beal_cal_polar_aux_row_u (c,sig,d,U,t,H,tt,m,M) = U /\
        beal_cal_polar_aux_row_t (c,sig,d,U,t,H,tt,m,M) = t /\
        beal_cal_polar_aux_row_h (c,sig,d,U,t,H,tt,m,M) = H /\
        beal_cal_polar_aux_row_tt (c,sig,d,U,t,H,tt,m,M) = tt /\
        beal_cal_polar_aux_row_m (c,sig,d,U,t,H,tt,m,M) = m /\
        beal_cal_polar_aux_row_mm (c,sig,d,U,t,H,tt,m,M) = M`,
  REWRITE_TAC[beal_cal_polar_aux_row_c; beal_cal_polar_aux_row_sig;
              beal_cal_polar_aux_row_d; beal_cal_polar_aux_row_u;
              beal_cal_polar_aux_row_t; beal_cal_polar_aux_row_h;
              beal_cal_polar_aux_row_tt; beal_cal_polar_aux_row_m;
              beal_cal_polar_aux_row_mm]);;

(* The validity of an explicit row *)
let BEAL_CAL_POLAR_AUX_ROW_TUPLE = prove
 (`!k s A (c:beal_cut) (sig:idx->idx->complex) (d:real) (U:real) (t:real)
    (H:real) (tt:beal_cal_trans) (m:num) (M:num).
        beal_cal_polar_aux_row k s A (c,sig,d,U,t,H,tt,m,M) <=>
        (!x i. x IN beal_cone_env_carrier A /\
               i IN beal_cal_letter (beal_spectral_input_m s)
               ==> sig x i IN ring_carrier (ring_of_integers k)) /\
        (!i. i IN beal_cal_letter (beal_spectral_input_m s)
             ==> beal_cone_env_typed A (beal_cut_i c) (\x. sig x i)) /\
        beal_cal_trans k s tt /\
        &0 <= t /\ t <= U /\ d + U <= H /\ ~(M = 0) /\
        (m * beal_cal_trans_n tt) divides M`,
  REWRITE_TAC[beal_cal_polar_aux_row; BEAL_CAL_POLAR_AUX_ROW_CLAUSES]);;

(* The type of sig: an integer of k at every letter, on the carrier of A *)
let BEAL_CAL_POLAR_AUX_ROW_SIG_INTEGER = prove
 (`!k s A r x i.
        beal_cal_polar_aux_row k s A r /\
        x IN beal_cone_env_carrier A /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_polar_aux_row_sig r x i IN
            ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_polar_aux_row]);;

(* The typing of sig (at each letter) *)
let BEAL_CAL_POLAR_AUX_ROW_TYPED = prove
 (`!k s A r i.
        beal_cal_polar_aux_row k s A r /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cone_env_typed A (beal_cut_i (beal_cal_polar_aux_row_c r))
              (\x. beal_cal_polar_aux_row_sig r x i)`,
  SIMP_TAC[beal_cal_polar_aux_row]);;

(* The type of T: beal_cal_trans k s *)
let BEAL_CAL_POLAR_AUX_ROW_TRANS = prove
 (`!k s A r.
        beal_cal_polar_aux_row k s A r
        ==> beal_cal_trans k s (beal_cal_polar_aux_row_tt r)`,
  SIMP_TAC[beal_cal_polar_aux_row]);;

let BEAL_CAL_POLAR_AUX_ROW_HT = prove
 (`!k s A r.
        beal_cal_polar_aux_row k s A r ==> &0 <= beal_cal_polar_aux_row_t r`,
  SIMP_TAC[beal_cal_polar_aux_row]);;

let BEAL_CAL_POLAR_AUX_ROW_HU = prove
 (`!k s A r.
        beal_cal_polar_aux_row k s A r
        ==> beal_cal_polar_aux_row_t r <= beal_cal_polar_aux_row_u r`,
  SIMP_TAC[beal_cal_polar_aux_row]);;

let BEAL_CAL_POLAR_AUX_ROW_HH = prove
 (`!k s A r.
        beal_cal_polar_aux_row k s A r
        ==> beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_u r <=
            beal_cal_polar_aux_row_h r`,
  SIMP_TAC[beal_cal_polar_aux_row]);;

let BEAL_CAL_POLAR_AUX_ROW_HM_NE = prove
 (`!k s A r.
        beal_cal_polar_aux_row k s A r ==> ~(beal_cal_polar_aux_row_mm r = 0)`,
  SIMP_TAC[beal_cal_polar_aux_row]);;

let BEAL_CAL_POLAR_AUX_ROW_HM_DVD = prove
 (`!k s A r.
        beal_cal_polar_aux_row k s A r
        ==> (beal_cal_polar_aux_row_m r *
             beal_cal_trans_n (beal_cal_polar_aux_row_tt r)) divides
            beal_cal_polar_aux_row_mm r`,
  SIMP_TAC[beal_cal_polar_aux_row]);;

(* ------------------------------------------------------------------------- *)
(* The answers of an action, the forward and backward actions, the readings  *)
(* and the price.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The answer of the action a: its matrix applied to the vector sig r x *)
let beal_cal_polar_aux_row_ans = new_definition
 `beal_cal_polar_aux_row_ans (k:complex ring) (s:beal_input)
                             (r:beal_cal_polar_aux_row)
                             (a:(idx->idx->complex)#(idx->real)) (x:idx) =
    rmatrix_apply (ring_of_integers k)
      (beal_cal_letter (beal_spectral_input_m s))
      (beal_cal_letter (beal_spectral_input_m s))
      (beal_cal_act_mat a) (beal_cal_polar_aux_row_sig r x)`;;

let beal_cal_polar_aux_row_fwd = new_definition
 `beal_cal_polar_aux_row_fwd (k:complex ring) (s:beal_input)
                             (r:beal_cal_polar_aux_row) =
    beal_cal_act_pure k s (beal_cal_polar_aux_row_u r)
                          (beal_cal_polar_aux_row_t r)`;;

let beal_cal_polar_aux_row_bwd = new_definition
 `beal_cal_polar_aux_row_bwd (k:complex ring) (r:beal_cal_polar_aux_row) =
    beal_cal_act_neg k (beal_cal_polar_aux_row_u r)
                       (beal_cal_polar_aux_row_t r)
                       (beal_cal_polar_aux_row_tt r)`;;

(* The taps: the sup over the letters of the tap readings of the answers *)
let beal_cal_polar_aux_row_taps = new_definition
 `beal_cal_polar_aux_row_taps (L:beal_series) (k:complex ring)
                              (s:beal_input) (A:beal_env)
                              (r:beal_cal_polar_aux_row)
                              (a:(idx->idx->complex)#(idx->real))
                              (h:idx->real) (m:num) =
    beal_pc_read_fsup L (\z:I. A)
      (beal_cal_letter (beal_spectral_input_m s))
      (\i. beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r) (h i) m
             (\x. beal_cal_polar_aux_row_ans k s r a x i))`;;

(* The path: the taps at the depths d + beal_cal_act_h a i, modulus 0 *)
let beal_cal_polar_aux_row_path = new_definition
 `beal_cal_polar_aux_row_path (L:beal_series) (k:complex ring)
                              (s:beal_input) (A:beal_env)
                              (r:beal_cal_polar_aux_row)
                              (a:(idx->idx->complex)#(idx->real)) =
    beal_cal_polar_aux_row_taps L k s A r a
      (\i. beal_cal_polar_aux_row_d r + beal_cal_act_h a i) 0`;;

(* The endpoint: the sup of the path and the taps at depth H, modulus m *)
let beal_cal_polar_aux_row_endpt = new_definition
 `beal_cal_polar_aux_row_endpt (L:beal_series) (k:complex ring)
                               (s:beal_input) (A:beal_env)
                               (r:beal_cal_polar_aux_row)
                               (a:(idx->idx->complex)#(idx->real)) (m:num) =
    beal_pc_read_sup
      (beal_cal_polar_aux_row_path L k s A r a)
      (beal_cal_polar_aux_row_taps L k s A r a
         (\i:idx. beal_cal_polar_aux_row_h r) m)`;;

(* The price of an action at the modulus m *)
let beal_cal_polar_aux_row_price = new_definition
 `beal_cal_polar_aux_row_price (k:complex ring) (s:beal_input)
                               (r:beal_cal_polar_aux_row)
                               (a:(idx->idx->complex)#(idx->real)) (m:num) =
    sum (beal_cal_letter (beal_spectral_input_m s))
        (\i. beal_cone_sector_mass (beal_cut_j (beal_cal_polar_aux_row_c r)) *
             ((beal_cal_polar_aux_row_h r -
               (beal_cal_polar_aux_row_d r + beal_cal_act_h a i)) *
              (&(extension_degree (subfield_generated k {},k) I) *
               lib_rlog (&m))))`;;

(* The answer is an integer of k at every letter, for all arguments          *)
let BEAL_CAL_POLAR_AUX_ROW_ANS = prove
 (`!k s r a x i.
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_polar_aux_row_ans k s r a x i IN
            ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_polar_aux_row_ans; RMATRIX_APPLY_COMPONENT; RING_SUM]);;

(* The forward action is an action *)
let BEAL_CAL_POLAR_AUX_ROW_FWD = prove
 (`!k emb s r.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> beal_cal_act k (beal_spectral_input_m s)
                         (beal_cal_polar_aux_row_fwd k s r)`,
  REWRITE_TAC[beal_cal_polar_aux_row_fwd; BEAL_CAL_ACT_PURE]);;

(* The backward action is an action *)
let BEAL_CAL_POLAR_AUX_ROW_BWD = prove
 (`!k s A r.
        beal_cal_polar_aux_row k s A r
        ==> beal_cal_act k (beal_spectral_input_m s)
                         (beal_cal_polar_aux_row_bwd k r)`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_bwd; BEAL_CAL_ACT_NEG;
    BEAL_CAL_POLAR_AUX_ROW_TRANS]);;

(* The taps are a reading on the constant family (for every tuple r and      *)
(* every pair a)                                                             *)
let BEAL_CAL_POLAR_AUX_ROW_TAPS = prove
 (`!(L:beal_series) k s A r a h (m:num).
        beal_pc_series L /\ beal_spectral_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {})
        ==> beal_pc_read L (\z. A)
              (beal_cal_polar_aux_row_taps L k s A r a h m)`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_taps; BEAL_PC_READ_FSUP; beal_pc_envs;
    BEAL_CAL_LETTER_FINITE; BEAL_PC_READ_TAP_MOD;
    BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_CAL_POLAR_AUX_ROW_ANS]);;

(* The path is a reading *)
let BEAL_CAL_POLAR_AUX_ROW_PATH = prove
 (`!(L:beal_series) k s A r a.
        beal_pc_series L /\ beal_spectral_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {})
        ==> beal_pc_read L (\z. A)
              (beal_cal_polar_aux_row_path L k s A r a)`,
  SIMP_TAC[beal_cal_polar_aux_row_path; BEAL_CAL_POLAR_AUX_ROW_TAPS]);;

(* The endpoint is a reading *)
let BEAL_CAL_POLAR_AUX_ROW_ENDPT = prove
 (`!(L:beal_series) k s A r a (m:num).
        beal_pc_series L /\ beal_spectral_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {})
        ==> beal_pc_read L (\z. A)
              (beal_cal_polar_aux_row_endpt L k s A r a m)`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_endpt; BEAL_PC_READ_SUP;
    BEAL_CAL_POLAR_AUX_ROW_PATH; BEAL_CAL_POLAR_AUX_ROW_TAPS]);;

(* The answer of a row is the answer of the action to the vector sig r x *)
let BEAL_CAL_POLAR_AUX_ROW_ANS_APPLY = prove
 (`!k s r a x.
        beal_cal_polar_aux_row_ans k s r a x =
        beal_cal_polar_aux_apply k (beal_spectral_input_m s) a
          (beal_cal_polar_aux_row_sig r x)`,
  REWRITE_TAC[beal_cal_polar_aux_row_ans; beal_cal_polar_aux_apply]);;

(* On the Z letters the forward and the backward answers agree (for every x  *)
(* and every code i: the two block matrices have the same rows there)        *)
let BEAL_CAL_POLAR_AUX_ROW_Z_EQ = prove
 (`!k s r x i.
        beal_cal_polar_aux_row_ans k s r
          (beal_cal_polar_aux_row_fwd k s r) x (ixinr i) =
        beal_cal_polar_aux_row_ans k s r
          (beal_cal_polar_aux_row_bwd k r) x (ixinr i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cal_polar_aux_row_ans; rmatrix_apply; RESTRICTION] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN
  REWRITE_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cal_polar_aux_row_fwd; beal_cal_polar_aux_row_bwd;
                  BEAL_CAL_ACT_PURE_CLAUSES; BEAL_CAL_ACT_NEG_CLAUSES;
                  BEAL_CAL_MAT_FROM_BLOCKS]);;

(* The hybrid: cipher rows forward, transverse rows backward *)
let beal_cal_polar_aux_row_hybrid = new_definition
 `beal_cal_polar_aux_row_hybrid (k:complex ring) (s:beal_input)
                                (r:beal_cal_polar_aux_row) (x:idx) (i:idx) =
    ixcase
      (ixcase
         (\j:idx. beal_cal_polar_aux_row_ans k s r
                    (beal_cal_polar_aux_row_fwd k s r) x i)
         (\j:idx. beal_cal_polar_aux_row_ans k s r
                    (beal_cal_polar_aux_row_bwd k r) x i))
      (\j:idx. beal_cal_polar_aux_row_ans k s r
                 (beal_cal_polar_aux_row_fwd k s r) x i) i`;;

(* The three cases of the hybrid *)
let BEAL_CAL_POLAR_AUX_ROW_HYBRID_CLAUSES = prove
 (`(!k s r x j.
        beal_cal_polar_aux_row_hybrid k s r x (ixinl (ixinl j)) =
        beal_cal_polar_aux_row_ans k s r
          (beal_cal_polar_aux_row_fwd k s r) x (ixinl (ixinl j))) /\
   (!k s r x j.
        beal_cal_polar_aux_row_hybrid k s r x (ixinl (ixinr j)) =
        beal_cal_polar_aux_row_ans k s r
          (beal_cal_polar_aux_row_bwd k r) x (ixinl (ixinr j))) /\
   (!k s r x j.
        beal_cal_polar_aux_row_hybrid k s r x (ixinr j) =
        beal_cal_polar_aux_row_ans k s r
          (beal_cal_polar_aux_row_fwd k s r) x (ixinr j))`,
  REWRITE_TAC[beal_cal_polar_aux_row_hybrid; TR_BASIC_IXCASE]);;

(* The hybrid is an integer of k at every letter *)
let BEAL_CAL_POLAR_AUX_ROW_HYBRID = prove
 (`!k s r x i.
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_polar_aux_row_hybrid k s r x i IN
            ring_carrier (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_polar_aux_row_hybrid; ixcase] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_ROW_ANS]);;

let BEAL_CAL_POLAR_AUX_ROW_FWD_UNIT = prove
 (`!k emb s r.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k)
                 (beal_cal_letter (beal_spectral_input_m s))
                 (beal_cal_act_mat (beal_cal_polar_aux_row_fwd k s r)))`,
  REWRITE_TAC[beal_cal_polar_aux_row_fwd; BEAL_CAL_ACT_PURE_UNIT]);;

let BEAL_CAL_POLAR_AUX_ROW_BWD_UNIT = prove
 (`!k s A r.
        beal_cal_polar_aux_row k s A r
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k)
                 (beal_cal_letter (beal_spectral_input_m s))
                 (beal_cal_act_mat (beal_cal_polar_aux_row_bwd k r)))`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_bwd; BEAL_CAL_ACT_NEG_UNIT;
    BEAL_CAL_POLAR_AUX_ROW_TRANS]);;

(* The answers are typed (for every pair a and every code i) *)
let BEAL_CAL_POLAR_AUX_ROW_TYPED_ANS = prove
 (`!k s A r a i.
        beal_cal_polar_aux_row k s A r
        ==> beal_cone_env_typed A (beal_cut_i (beal_cal_polar_aux_row_c r))
              (\x. beal_cal_polar_aux_row_ans k s r a x i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_env_typed; beal_cal_polar_aux_row_ans;
              rmatrix_apply; RESTRICTION] THEN
  ASM_SMT_TAC[RING_SUM_EQ; BEAL_CAL_POLAR_AUX_ROW_TYPED; beal_cone_env_typed]);;

(* The hybrid is typed (for every code i) *)
let BEAL_CAL_POLAR_AUX_ROW_TYPED_HYBRID = prove
 (`!k s A r i.
        beal_cal_polar_aux_row k s A r
        ==> beal_cone_env_typed A (beal_cut_i (beal_cal_polar_aux_row_c r))
              (\x. beal_cal_polar_aux_row_hybrid k s r x i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_polar_aux_row_hybrid; ixcase] THEN
  ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_TYPED_ANS]);;

let beal_cal_polar_aux_row_mult = new_definition
 `beal_cal_polar_aux_row_mult (r:beal_cal_polar_aux_row) (i:idx) =
    ixcase
      (ixcase (\j:idx. 1)
              (\j:idx. beal_cal_trans_n (beal_cal_polar_aux_row_tt r)))
      (\j:idx. 1) i`;;

(* The three cases of beal_cal_polar_aux_row_mult *)
let BEAL_CAL_POLAR_AUX_ROW_MULT_CLAUSES = prove
 (`(!r j. beal_cal_polar_aux_row_mult r (ixinl (ixinl j)) = 1) /\
   (!r j. beal_cal_polar_aux_row_mult r (ixinl (ixinr j)) =
          beal_cal_trans_n (beal_cal_polar_aux_row_tt r)) /\
   (!r j. beal_cal_polar_aux_row_mult r (ixinr j) = 1)`,
  REWRITE_TAC[beal_cal_polar_aux_row_mult; TR_BASIC_IXCASE]);;

(* beal_cal_polar_aux_row_mult r i divides the N of T (for every code i) *)
let BEAL_CAL_POLAR_AUX_ROW_MULT_DVD = prove
 (`!r i. (beal_cal_polar_aux_row_mult r i) divides
         (beal_cal_trans_n (beal_cal_polar_aux_row_tt r))`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_mult; ixcase; DIVIDES_1; DIVIDES_REFL]);;

(* Backward depth increments: minus the forward ones (for every code i) *)
let BEAL_CAL_POLAR_AUX_ROW_BWD_H = prove
 (`!k s r i.
        beal_cal_act_h (beal_cal_polar_aux_row_bwd k r) i =
        --(beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i)`,
  REWRITE_TAC[beal_cal_polar_aux_row_bwd; beal_cal_polar_aux_row_fwd;
              BEAL_CAL_ACT_NEG_H]);;

(* The forward depth increments lie between 0 and U (for every code i) *)
let BEAL_CAL_POLAR_AUX_ROW_FWD_H = prove
 (`!k s A r i.
        beal_cal_polar_aux_row k s A r
        ==> &0 <= beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i /\
            beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i <=
            beal_cal_polar_aux_row_u r`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_fwd; BEAL_CAL_ACT_PURE_H_MEM;
    BEAL_CAL_POLAR_AUX_ROW_HT; BEAL_CAL_POLAR_AUX_ROW_HU]);;

(* ------------------------------------------------------------------------- *)
(* Supplies at a world. The value x is typed by beal_pc_val; the world       *)
(* follows from the hypotheses with a sector tap.                            *)
(* ------------------------------------------------------------------------- *)

(* The key transverse residue/tap supply *)
let BEAL_CAL_POLAR_AUX_ROW_HAS_TRANS = prove
 (`!(L:beal_series) k emb s A r W x i (t:real) (m:num).
        beal_pc_series L /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_polar_aux_row k s A r /\
        beal_pc_val (\n. beal_cone_env_carrier A) x /\
        i IN ixnums 2 /\
        beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) t m
          (\n om. beal_cal_polar_aux_row_ans k s r
                    (beal_cal_polar_aux_row_fwd k s r) (x n om)
                    (ixinl (ixinr i))) /\
        (!j. j IN beal_cal_x_coord (beal_spectral_input_m s)
             ==> beal_pc_world_has_tap_mod L k W
                   (beal_cal_polar_aux_row_c r) t 0
                   (\n om. beal_cal_polar_aux_row_ans k s r
                             (beal_cal_polar_aux_row_fwd k s r) (x n om)
                             (ixinl (ixinl j))))
        ==> beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) t
              (m * beal_cal_trans_n (beal_cal_polar_aux_row_tt r))
              (\n om. beal_cal_polar_aux_row_ans k s r
                        (beal_cal_polar_aux_row_bwd k r) (x n om)
                        (ixinl (ixinr i)))`,
  REWRITE_TAC[BEAL_CAL_POLAR_AUX_ROW_ANS_APPLY; beal_cal_polar_aux_row_fwd;
              beal_cal_polar_aux_row_bwd] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CAL_POLAR_AUX_APPLY_HAS_TRANS THEN
  ASM_SMT_TAC[beal_pc_val; BEAL_CAL_POLAR_AUX_ROW_TRANS;
    BEAL_CAL_POLAR_AUX_ROW_SIG_INTEGER]);;

let BEAL_CAL_POLAR_AUX_ROW_BASIS_CHANGE = prove
 (`!(L:beal_series) k emb s A r W x a (t:real) (m:num) b i.
        beal_pc_series L /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_polar_aux_row k s A r /\
        beal_pc_val (\n. beal_cone_env_carrier A) x /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        ring_unit (ring_of_integers k)
          (ring_det (ring_of_integers k)
             (beal_cal_letter (beal_spectral_input_m s))
             (beal_cal_act_mat a)) /\
        (!j. j IN beal_cal_letter (beal_spectral_input_m s)
             ==> beal_pc_world_has_tap_mod L k W
                   (beal_cal_polar_aux_row_c r) t m
                   (\n om. beal_cal_polar_aux_row_ans k s r a (x n om) j)) /\
        beal_cal_act k (beal_spectral_input_m s) b /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) t m
              (\n om. beal_cal_polar_aux_row_ans k s r b (x n om) i)`,
  REWRITE_TAC[BEAL_CAL_POLAR_AUX_ROW_ANS_APPLY] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CAL_POLAR_AUX_APPLY_BASIS_CHANGE THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; beal_pc_val;
    BEAL_CAL_POLAR_AUX_ROW_SIG_INTEGER]);;

(* Hybrid recoverability at any exact depth *)
let BEAL_CAL_POLAR_AUX_ROW_RECOVER = prove
 (`!(L:beal_series) k emb s A r W x (t:real) a i.
        beal_pc_series L /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_polar_aux_row k s A r /\
        beal_pc_val (\n. beal_cone_env_carrier A) x /\
        (!j. j IN beal_cal_letter (beal_spectral_input_m s)
             ==> beal_pc_world_has_tap_mod L k W
                   (beal_cal_polar_aux_row_c r) t 0
                   (\n om. beal_cal_polar_aux_row_hybrid k s r (x n om) j)) /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) t 0
              (\n om. beal_cal_polar_aux_row_ans k s r a (x n om) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:complex ring`;
    `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `beal_cal_polar_aux_row_tt r`; `beal_cal_polar_aux_row_u r`;
    `beal_cal_polar_aux_row_t r`; `W:beal_pc_world`;
    `beal_cal_polar_aux_row_c r`; `t:real`;
    `\(n:I) (om:beal_pc_samples).
        beal_cal_polar_aux_row_sig r ((x:beal_val) n om)`;
    `a:(idx->idx->complex)#(idx->real)`; `i:idx`]
   BEAL_CAL_POLAR_AUX_APPLY_RECOVER) THEN
  REWRITE_TAC[GSYM BEAL_CAL_POLAR_AUX_ROW_ANS_APPLY;
              GSYM beal_cal_polar_aux_row_fwd;
              GSYM beal_cal_polar_aux_row_bwd] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BEAL_CAL_FORALL_IN_LETTER]) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [BEAL_CAL_FORALL_IN_COORD] THEN
  REWRITE_TAC[BEAL_CAL_POLAR_AUX_ROW_HYBRID_CLAUSES] THEN ASM_SMT_TAC[beal_pc_val;
    BEAL_CAL_POLAR_AUX_ROW_TRANS; BEAL_CAL_POLAR_AUX_ROW_SIG_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* The three interpolated supplies for one letter.                           *)
(* ------------------------------------------------------------------------- *)

(* The bundle of a letter: three tap readings, at the depths d, y, z *)
let beal_cal_polar_aux_row_bundle = new_definition
 `beal_cal_polar_aux_row_bundle (L:beal_series) (k:complex ring)
                                (s:beal_input) (A:beal_env)
                                (r:beal_cal_polar_aux_row) (i:idx)
                                (d:real) (y:real) (z:real) =
    beal_pc_read_sup
      (beal_pc_read_sup
         (beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r) d 0
            (\x. beal_cal_polar_aux_row_hybrid k s r x i))
         (beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r) y
            (beal_cal_polar_aux_row_m r)
            (\x. beal_cal_polar_aux_row_ans k s r
                   (beal_cal_polar_aux_row_bwd k r) x i)))
      (beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r) z
         (beal_cal_polar_aux_row_m r * beal_cal_polar_aux_row_mult r i)
         (\x. beal_cal_polar_aux_row_ans k s r
                (beal_cal_polar_aux_row_bwd k r) x i))`;;

(* The bundle is a reading (for every tuple r, at every letter) *)
let BEAL_CAL_POLAR_AUX_ROW_BUNDLE = prove
 (`!(L:beal_series) k s A r i d y z.
        beal_pc_series L /\ beal_spectral_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_read L (\n. A)
              (beal_cal_polar_aux_row_bundle L k s A r i d y z)`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_bundle; BEAL_PC_READ_SUP;
    BEAL_PC_READ_TAP_MOD; BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
    BEAL_CAL_POLAR_AUX_ROW_ANS; BEAL_CAL_POLAR_AUX_ROW_HYBRID]);;

(* The set of the letters is not empty (used where a statement over all      *)
(* letters gives the world)                                                  *)
let BEAL_CAL_POLAR_AUX_LETTER_NONEMPTY = prove
 (`!m:num. ixinr (ixinr (Ixn 0)) IN beal_cal_letter m`,
  ASM_SMT_TAC[BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD; TR_BASIC_IN_IXNUMS]);;

let BEAL_CAL_POLAR_AUX_ROW_SEES_BUNDLE = prove
 (`!(L:beal_series) k emb s A r W x i d y z.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        beal_pc_val (\n. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns L W (\n. A) x /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> (beal_pc_world_sees W
               (beal_cal_polar_aux_row_bundle L k s A r i d y z) x <=>
             beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) d 0
               (\n om. beal_cal_polar_aux_row_hybrid k s r (x n om) i) /\
             beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) y
               (beal_cal_polar_aux_row_m r)
               (\n om. beal_cal_polar_aux_row_ans k s r
                         (beal_cal_polar_aux_row_bwd k r) (x n om) i) /\
             beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) z
               (beal_cal_polar_aux_row_m r * beal_cal_polar_aux_row_mult r i)
               (\n om. beal_cal_polar_aux_row_ans k s r
                         (beal_cal_polar_aux_row_bwd k r) (x n om) i))`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_bundle; BEAL_PC_WORLD_SEES_SUP;
    BEAL_PC_WORLD_SEES_TAP_MOD; BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
    BEAL_CAL_POLAR_AUX_ROW_ANS; BEAL_CAL_POLAR_AUX_ROW_HYBRID;
    BEAL_CAL_POLAR_AUX_ROW_TYPED_ANS; BEAL_CAL_POLAR_AUX_ROW_TYPED_HYBRID]);;

let BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS = prove
 (`!(L:beal_series) k emb s A r W x a t (m:num).
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        beal_pc_val (\n. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns L W (\n. A) x
        ==> (beal_pc_world_sees W
               (beal_cal_polar_aux_row_taps L k s A r a t m) x <=>
             !i. i IN beal_cal_letter (beal_spectral_input_m s)
                 ==> beal_pc_world_has_tap_mod L k W
                       (beal_cal_polar_aux_row_c r) (t i) m
                       (\n om. beal_cal_polar_aux_row_ans k s r a
                                 (x n om) i))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_polar_aux_row_taps] THEN
  ASM_SMT_TAC[beal_pc_world_sees; beal_pc_read_fsup; beal_pc_read_bot;
    BEAL_PC_WORLD_SEES_TAP_MOD; BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
    BEAL_CAL_POLAR_AUX_ROW_ANS; BEAL_CAL_POLAR_AUX_ROW_TYPED_ANS;
    BEAL_CAL_POLAR_AUX_LETTER_NONEMPTY; BEAL_PC_WORLD_HAS_TAP_MOD_WORLD]);;

(* The depth increments of the forward action at the three kinds of letters *)
let BEAL_CAL_POLAR_AUX_ROW_FWD_H_CLAUSES = prove
 (`(!k s r j. beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r)
                (ixinl (ixinl j)) = beal_cal_polar_aux_row_u r) /\
   (!k s r j. beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r)
                (ixinl (ixinr j)) = beal_cal_polar_aux_row_t r) /\
   (!k s r c. beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r)
                (ixinr c) = &0)`,
  REWRITE_TAC[beal_cal_polar_aux_row_fwd; BEAL_CAL_ACT_PURE_CLAUSES;
              TR_BASIC_IXCASE; BEAL_CAL_PURE_H]);;

(* BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS with the typing on the right side *)
let BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS_FULL = prove
 (`!(L:beal_series) k emb s A r W x a t (m:num).
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        beal_cal_act k (beal_spectral_input_m s) a
        ==> (beal_pc_world_sees W
               (beal_cal_polar_aux_row_taps L k s A r a t m) x <=>
             beal_pc_val (\n. beal_cone_env_carrier A) x /\
             beal_pc_world_assigns L W (\n. A) x /\
             !i. i IN beal_cal_letter (beal_spectral_input_m s)
                 ==> beal_pc_world_has_tap_mod L k W
                       (beal_cal_polar_aux_row_c r) (t i) m
                       (\n om. beal_cal_polar_aux_row_ans k s r a
                                 (x n om) i))`,
  ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_SEES_NORMAL; BEAL_CAL_POLAR_AUX_ROW_TAPS;
    BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS]);;

(* BEAL_CAL_POLAR_AUX_ROW_SEES_BUNDLE with the typing on the right side *)
let BEAL_CAL_POLAR_AUX_ROW_SEES_BUNDLE_FULL = prove
 (`!(L:beal_series) k emb s A r W x i d y z.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> (beal_pc_world_sees W
               (beal_cal_polar_aux_row_bundle L k s A r i d y z) x <=>
             beal_pc_val (\n. beal_cone_env_carrier A) x /\
             beal_pc_world_assigns L W (\n. A) x /\
             beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) d 0
               (\n om. beal_cal_polar_aux_row_hybrid k s r (x n om) i) /\
             beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) y
               (beal_cal_polar_aux_row_m r)
               (\n om. beal_cal_polar_aux_row_ans k s r
                         (beal_cal_polar_aux_row_bwd k r) (x n om) i) /\
             beal_pc_world_has_tap_mod L k W (beal_cal_polar_aux_row_c r) z
               (beal_cal_polar_aux_row_m r * beal_cal_polar_aux_row_mult r i)
               (\n om. beal_cal_polar_aux_row_ans k s r
                         (beal_cal_polar_aux_row_bwd k r) (x n om) i))`,
  ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_SEES_NORMAL; BEAL_CAL_POLAR_AUX_ROW_BUNDLE;
    BEAL_CAL_POLAR_AUX_ROW_SEES_BUNDLE]);;

let BEAL_CAL_POLAR_AUX_ROW_BUNDLE_FWD = prove
 (`!(L:beal_series) k emb s A r i.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_read_le
              (beal_cal_polar_aux_row_bundle L k s A r i
                 (beal_cal_polar_aux_row_d r +
                  beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i)
                 (beal_cal_polar_aux_row_h r)
                 (beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_u r))
              (beal_cal_polar_aux_row_endpt L k s A r
                 (beal_cal_polar_aux_row_fwd k s r)
                 (beal_cal_polar_aux_row_m r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_POLAR_AUX_ROW_FWD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_POLAR_AUX_ROW_BWD) THEN
  ASM_SIMP_TAC[beal_cal_polar_aux_row_endpt; beal_cal_polar_aux_row_path;
               BEAL_PC_WORLD_SEES_SUP; BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS_FULL;
               BEAL_CAL_POLAR_AUX_ROW_SEES_BUNDLE_FULL] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hp")))
   (LABEL_TAC "hm" o CONJUNCT2 o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `beal_pc_world_has_tap_mod (L:beal_series) k W
      (beal_cal_polar_aux_row_c r) (beal_cal_polar_aux_row_h r)
      (beal_cal_polar_aux_row_m r)
      (\n om. beal_cal_polar_aux_row_ans k s r
                (beal_cal_polar_aux_row_bwd k r) ((x:beal_val) n om) i)`
  (LABEL_TAC "hz") THENL
   [ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_BASIS_CHANGE;
     BEAL_CAL_POLAR_AUX_ROW_FWD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_t r <=
    beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_u r /\
    beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_u r <=
    beal_cal_polar_aux_row_h r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_HU; BEAL_CAL_POLAR_AUX_ROW_HH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_pc_world_has_tap_mod (L:beal_series) k W
      (beal_cal_polar_aux_row_c r)
      (beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_u r)
      (beal_cal_polar_aux_row_m r)
      (\n om. beal_cal_polar_aux_row_ans k s r
                (beal_cal_polar_aux_row_bwd k r) ((x:beal_val) n om) i)`
  (LABEL_TAC "hzu") THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_MONO];
    ALL_TAC] THEN
  FIRST_ASSUM(REPEAT_TCL DISJ_CASES_THEN MP_TAC o
    MATCH_MP BEAL_CAL_POLAR_AUX_LETTER_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[BEAL_CAL_POLAR_AUX_ROW_HYBRID_CLAUSES;
              BEAL_CAL_POLAR_AUX_ROW_MULT_CLAUSES;
              BEAL_CAL_POLAR_AUX_ROW_FWD_H_CLAUSES; MULT_CLAUSES] THENL
   [ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_FWD_H_CLAUSES];
    CONJ_TAC THENL
     [MP_TAC(INST
       [`j:idx`,`i:idx`; `0`,`m:num`;
        `beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_t r`,`t:real`]
       (SPEC_ALL BEAL_CAL_POLAR_AUX_ROW_HAS_TRANS)) THEN
      ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_FWD_H_CLAUSES;
        BEAL_PC_WORLD_HAS_TAP_MOD_MONO; BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD];
      MATCH_MP_TAC BEAL_CAL_POLAR_AUX_ROW_HAS_TRANS THEN
      MAP_EVERY EXISTS_TAC
       [`emb:(complex->bool)->complex->real`; `A:beal_env`] THEN
      ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_MONO;
        BEAL_CAL_POLAR_AUX_ROW_FWD_H_CLAUSES; BEAL_CAL_IN_LETTER;
        BEAL_CAL_IN_COORD]];
    ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_FWD_H_CLAUSES]]);;

let BEAL_CAL_POLAR_AUX_ROW_BUNDLE_BWD = prove
 (`!(L:beal_series) k emb s A r i.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_read_le
              (beal_cal_polar_aux_row_bundle L k s A r i
                 (beal_cal_polar_aux_row_d r +
                  beal_cal_act_h (beal_cal_polar_aux_row_bwd k r) i)
                 (beal_cal_polar_aux_row_d r +
                  beal_cal_act_h (beal_cal_polar_aux_row_bwd k r) i)
                 (beal_cal_polar_aux_row_d r +
                  beal_cal_act_h (beal_cal_polar_aux_row_bwd k r) i))
              (beal_cal_polar_aux_row_path L k s A r
                 (beal_cal_polar_aux_row_bwd k r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_POLAR_AUX_ROW_FWD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_POLAR_AUX_ROW_BWD) THEN
  ASM_SIMP_TAC[beal_cal_polar_aux_row_path;
               BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS_FULL;
               BEAL_CAL_POLAR_AUX_ROW_SEES_BUNDLE_FULL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))) THEN
  SUBGOAL_THEN
   `!q:num.
      beal_pc_world_has_tap_mod (L:beal_series) k W
        (beal_cal_polar_aux_row_c r)
        (beal_cal_polar_aux_row_d r +
         beal_cal_act_h (beal_cal_polar_aux_row_bwd k r) i) q
        (\n om. beal_cal_polar_aux_row_ans k s r
                  (beal_cal_polar_aux_row_bwd k r) ((x:beal_val) n om) i)`
  (fun th -> REWRITE_TAC[th] THEN LABEL_TAC "hi" th) THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_DVD; DIVIDES_0];
    ALL_TAC] THEN
  FIRST_ASSUM(REPEAT_TCL DISJ_CASES_THEN MP_TAC o
    MATCH_MP BEAL_CAL_POLAR_AUX_LETTER_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[BEAL_CAL_POLAR_AUX_ROW_HYBRID_CLAUSES] THENL
   [MATCH_MP_TAC BEAL_CAL_POLAR_AUX_ROW_BASIS_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`emb:(complex->bool)->complex->real`; `A:beal_env`;
      `beal_cal_polar_aux_row_bwd k r`] THEN
    ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_ROW_BWD_UNIT] THEN
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MONO THEN
    ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_BWD_H;
      BEAL_CAL_POLAR_AUX_ROW_FWD_H_CLAUSES; BEAL_CAL_POLAR_AUX_ROW_FWD_H];
    USE_THEN "hi" MATCH_ACCEPT_TAC;
    ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_ROW_Z_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The midpoint reading.                                                     *)
(* ------------------------------------------------------------------------- *)

(* Midpoint heights for m *)
let beal_cal_polar_aux_row_hi = new_definition
 `beal_cal_polar_aux_row_hi (k:complex ring) (s:beal_input)
                            (r:beal_cal_polar_aux_row) (i:idx) =
    beal_cal_polar_aux_row_d r +
    (beal_cal_polar_aux_row_h r -
     (beal_cal_polar_aux_row_d r +
      beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i)) / &2`;;

(* Midpoint heights for m * mult *)
let beal_cal_polar_aux_row_lo = new_definition
 `beal_cal_polar_aux_row_lo (k:complex ring) (s:beal_input)
                            (r:beal_cal_polar_aux_row) (i:idx) =
    beal_cal_polar_aux_row_d r +
    (beal_cal_polar_aux_row_u r -
     beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i) / &2`;;

let beal_cal_polar_aux_row_mid = new_definition
 `beal_cal_polar_aux_row_mid (L:beal_series) (k:complex ring)
                             (s:beal_input) (A:beal_env)
                             (r:beal_cal_polar_aux_row) =
    beal_pc_read_fsup L (\n:I. A)
      (beal_cal_letter (beal_spectral_input_m s))
      (\i. beal_cal_polar_aux_row_bundle L k s A r i
             (beal_cal_polar_aux_row_d r)
             (beal_cal_polar_aux_row_hi k s r i)
             (beal_cal_polar_aux_row_lo k s r i))`;;

(* The midpoint reading is a reading (for every tuple r) *)
let BEAL_CAL_POLAR_AUX_ROW_MID = prove
 (`!(L:beal_series) k s A r.
        beal_pc_series L /\ beal_spectral_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {})
        ==> beal_pc_read L (\n. A) (beal_cal_polar_aux_row_mid L k s A r)`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_mid; BEAL_PC_READ_FSUP; beal_pc_envs;
    BEAL_CAL_LETTER_FINITE; BEAL_CAL_POLAR_AUX_ROW_BUNDLE]);;

(* The interpolation of bundles in their three depths *)
let BEAL_CAL_POLAR_AUX_ROW_BUNDLE_INTERP = prove
 (`!(L:beal_series) k s A r i (t:real) (d0:real) (y0:real) (z0:real)
    (d1:real) (y1:real) (z1:real) (d:real) (y:real) (z:real).
        beal_pc_series L /\ beal_spectral_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        i IN beal_cal_letter (beal_spectral_input_m s) /\
        d = (&1 - t) * d0 + t * d1 /\
        y = (&1 - t) * y0 + t * y1 /\
        z = (&1 - t) * z0 + t * z1
        ==> beal_pc_read_interp L (\n. A) t
              (beal_cal_polar_aux_row_bundle L k s A r i d0 y0 z0)
              (beal_cal_polar_aux_row_bundle L k s A r i d1 y1 z1)
              (beal_cal_polar_aux_row_bundle L k s A r i d y z)`,
  ASM_SMT_TAC[beal_cal_polar_aux_row_bundle; BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
    BEAL_CAL_POLAR_AUX_ROW_ANS; BEAL_CAL_POLAR_AUX_ROW_HYBRID;
    BEAL_PC_READ_INTERP_SUP; BEAL_PC_READ_SUP; BEAL_PC_READ_TAP_MOD;
    BEAL_PC_READ_INTERP_TAP_MOD; BEAL_CAL_POLAR_AUX_ROW_TYPED_ANS;
    BEAL_CAL_POLAR_AUX_ROW_TYPED_HYBRID]);;

let BEAL_CAL_POLAR_AUX_ROW_INTERP_MID = prove
 (`!(L:beal_series) k emb s A r.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r
        ==> beal_pc_read_interp L (\n. A) (&1 / &2)
              (beal_cal_polar_aux_row_endpt L k s A r
                 (beal_cal_polar_aux_row_fwd k s r)
                 (beal_cal_polar_aux_row_m r))
              (beal_cal_polar_aux_row_path L k s A r
                 (beal_cal_polar_aux_row_bwd k r))
              (beal_cal_polar_aux_row_mid L k s A r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_fsup (L:beal_series) (\n:I. (A:beal_env))
       (beal_cal_letter (beal_spectral_input_m s))
       (\i. beal_cal_polar_aux_row_bundle L k s A r i
              (beal_cal_polar_aux_row_d r +
               beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i)
              (beal_cal_polar_aux_row_h r)
              (beal_cal_polar_aux_row_d r + beal_cal_polar_aux_row_u r))`;
    `beal_pc_read_fsup (L:beal_series) (\n:I. (A:beal_env))
       (beal_cal_letter (beal_spectral_input_m s))
       (\i. beal_cal_polar_aux_row_bundle L k s A r i
              (beal_cal_polar_aux_row_d r +
               beal_cal_act_h (beal_cal_polar_aux_row_bwd k r) i)
              (beal_cal_polar_aux_row_d r +
               beal_cal_act_h (beal_cal_polar_aux_row_bwd k r) i)
              (beal_cal_polar_aux_row_d r +
               beal_cal_act_h (beal_cal_polar_aux_row_bwd k r) i))`;
    `beal_pc_read_fsup (L:beal_series) (\n:I. (A:beal_env))
       (beal_cal_letter (beal_spectral_input_m s))
       (\i. beal_cal_polar_aux_row_bundle L k s A r i
              (beal_cal_polar_aux_row_d r)
              (beal_cal_polar_aux_row_hi k s r i)
              (beal_cal_polar_aux_row_lo k s r i))`] THEN
  ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_ROW_ENDPT; BEAL_CAL_POLAR_AUX_ROW_PATH;
    BEAL_CAL_POLAR_AUX_ROW_MID; GSYM beal_cal_polar_aux_row_mid;
    BEAL_PC_READ_LE_REFL; BEAL_PC_READ_FSUP; beal_pc_envs;
    BEAL_CAL_LETTER_FINITE; BEAL_CAL_POLAR_AUX_ROW_BUNDLE] THEN
  REWRITE_TAC[beal_cal_polar_aux_row_mid] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_INTERP_FINSET_SUP THEN
    ASM_SIMP_TAC[BEAL_CAL_LETTER_FINITE; BEAL_CAL_POLAR_AUX_ROW_BUNDLE;
      beal_pc_envs] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CAL_POLAR_AUX_ROW_BUNDLE_INTERP THEN
    ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_BWD_H; beal_cal_polar_aux_row_hi;
      beal_cal_polar_aux_row_lo];
    ASM_SMT_TAC[BEAL_PC_READ_FSUP_LE; BEAL_CAL_POLAR_AUX_ROW_ENDPT;
      BEAL_CAL_POLAR_AUX_ROW_BUNDLE_FWD];
    ASM_SMT_TAC[BEAL_PC_READ_FSUP_LE; BEAL_CAL_POLAR_AUX_ROW_PATH;
      BEAL_CAL_POLAR_AUX_ROW_BUNDLE_BWD]]);;

(* The bundle at the midpoint heights is below the midpoint reading (the     *)
(* definition of the finite sup: for every tuple, no hypothesis on the       *)
(* series)                                                                   *)
let BEAL_CAL_POLAR_AUX_ROW_BUNDLE_LE_MID = prove
 (`!(L:beal_series) k s A r i.
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_read_le
              (beal_cal_polar_aux_row_bundle L k s A r i
                 (beal_cal_polar_aux_row_d r)
                 (beal_cal_polar_aux_row_hi k s r i)
                 (beal_cal_polar_aux_row_lo k s r i))
              (beal_cal_polar_aux_row_mid L k s A r)`,
  ASM_SMT_TAC[beal_pc_read_le; beal_cal_polar_aux_row_mid; beal_pc_read_fsup]);;

let BEAL_CAL_POLAR_AUX_ROW_BASE_LE_MID = prove
 (`!(L:beal_series) k emb s A r a (m:num) i.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_read_le
              (beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r)
                 (beal_cal_polar_aux_row_d r) m
                 (\x. beal_cal_polar_aux_row_ans k s r a x i))
              (beal_cal_polar_aux_row_mid L k s A r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  BEAL_PC_NORMAL_TAC[BEAL_CAL_POLAR_AUX_ROW_MID] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_MONO;
    BEAL_CAL_POLAR_AUX_ROW_BUNDLE_LE_MID; BEAL_CAL_POLAR_AUX_ROW_SEES_BUNDLE_FULL;
    BEAL_PC_WORLD_SEES_TAP_MOD_OF; BEAL_CAL_POLAR_AUX_ROW_ANS;
    BEAL_CAL_POLAR_AUX_ROW_TYPED_ANS; BEAL_PC_WORLD_HAS_TAP_MOD_DVD; DIVIDES_0;
    BEAL_CAL_POLAR_AUX_ROW_RECOVER]);;

(* ------------------------------------------------------------------------- *)
(* The price of a letter and the upper bounds.                               *)
(* ------------------------------------------------------------------------- *)

let beal_cal_polar_aux_row_test_price = new_definition
 `beal_cal_polar_aux_row_test_price (k:complex ring) (s:beal_input)
                                    (r:beal_cal_polar_aux_row) (i:idx) =
    beal_cone_sector_mass (beal_cut_j (beal_cal_polar_aux_row_c r)) *
    ((beal_cal_polar_aux_row_h r - beal_cal_polar_aux_row_d r) *
     (&(extension_degree (subfield_generated k {},k) I) *
      lib_rlog (&(beal_cal_polar_aux_row_mm r)))) -
    (beal_cone_sector_mass (beal_cut_j (beal_cal_polar_aux_row_c r)) *
     ((beal_cal_polar_aux_row_h r -
       (beal_cal_polar_aux_row_d r +
        beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i)) *
      (&(extension_degree (subfield_generated k {},k) I) *
       lib_rlog (&(beal_cal_polar_aux_row_m r)))) +
     beal_cone_sector_mass (beal_cut_j (beal_cal_polar_aux_row_c r)) *
     ((beal_cal_polar_aux_row_u r -
       beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i) *
      (&(extension_degree (subfield_generated k {},k) I) *
       lib_rlog (&(beal_cal_polar_aux_row_mult r i))))) / &2`;;

(* The three parts of the bundle of a letter are below the midpoint reading *)
let BEAL_CAL_POLAR_AUX_ROW_PARTS_LE_MID = prove
 (`!(L:beal_series) k s A r i.
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_read_le
              (beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r)
                 (beal_cal_polar_aux_row_d r) 0
                 (\x. beal_cal_polar_aux_row_hybrid k s r x i))
              (beal_cal_polar_aux_row_mid L k s A r) /\
            beal_pc_read_le
              (beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r)
                 (beal_cal_polar_aux_row_hi k s r i)
                 (beal_cal_polar_aux_row_m r)
                 (\x. beal_cal_polar_aux_row_ans k s r
                        (beal_cal_polar_aux_row_bwd k r) x i))
              (beal_cal_polar_aux_row_mid L k s A r) /\
            beal_pc_read_le
              (beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r)
                 (beal_cal_polar_aux_row_lo k s r i)
                 (beal_cal_polar_aux_row_m r * beal_cal_polar_aux_row_mult r i)
                 (\x. beal_cal_polar_aux_row_ans k s r
                        (beal_cal_polar_aux_row_bwd k r) x i))
              (beal_cal_polar_aux_row_mid L k s A r)`,
  ASM_SIMP_TAC[beal_pc_read_le; beal_cal_polar_aux_row_mid; beal_pc_read_fsup;
    beal_cal_polar_aux_row_bundle; beal_pc_read_sup]);;

(* An upper bound by the reading S, with a constant allowance, is an upper   *)
(* bound by every reading above S                                            *)
let BEAL_CAL_POLAR_AUX_READ_UB_LE = prove
 (`!(L:beal_series) A R S S' (d:real) (e:real).
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A S' /\ beal_pc_read_le S S' /\ d = e
        ==> beal_pc_read_ub L A R S (\n. d)
            ==> beal_pc_read_ub L A R S' (\n. e)`,
  MESON_TAC[BEAL_PC_READ_UB_MONO; BEAL_PC_READ_LE_REFL]);;

let BEAL_CAL_POLAR_AUX_ROW_UB_LETTER = prove
 (`!(L:beal_series) k emb s A r i.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_read_ub L (\n. A)
              (beal_pc_read_tap_mod L k A (beal_cal_polar_aux_row_c r)
                 (beal_cal_polar_aux_row_h r) (beal_cal_polar_aux_row_mm r)
                 (\x. beal_cal_polar_aux_row_ans k s r
                        (beal_cal_polar_aux_row_bwd k r) x i))
              (beal_cal_polar_aux_row_mid L k s A r)
              (\n. beal_cal_polar_aux_row_test_price k s r i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_POLAR_AUX_ROW_ANS) THEN
  SUBGOAL_THEN
   `beal_cal_polar_aux_row_d r <= beal_cal_polar_aux_row_lo k s r i /\
    beal_cal_polar_aux_row_lo k s r i <= beal_cal_polar_aux_row_hi k s r i /\
    beal_cal_polar_aux_row_hi k s r i <= beal_cal_polar_aux_row_h r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_FWD_H; BEAL_CAL_POLAR_AUX_ROW_HH;
     beal_cal_polar_aux_row_lo; beal_cal_polar_aux_row_hi];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(beal_cal_polar_aux_row_mm r = 0) /\
    (beal_cal_polar_aux_row_m r * beal_cal_polar_aux_row_mult r i) divides
    beal_cal_polar_aux_row_mm r /\
    (beal_cal_polar_aux_row_m r) divides (beal_cal_polar_aux_row_mm r)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_CAL_POLAR_AUX_ROW_HM_NE) THEN
    MP_TAC(SPEC_ALL BEAL_CAL_POLAR_AUX_ROW_HM_DVD) THEN
    MP_TAC(SPEC_ALL BEAL_CAL_POLAR_AUX_ROW_MULT_DVD) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(beal_cal_polar_aux_row_m r = 0) /\
    ~(beal_cal_polar_aux_row_mult r i = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:complex ring`; `A:beal_env`;
    `beal_cal_polar_aux_row_c r`;
    `\x. beal_cal_polar_aux_row_ans k s r (beal_cal_polar_aux_row_bwd k r)
           x i`;
    `beal_cal_polar_aux_row_d r`; `beal_cal_polar_aux_row_lo k s r i`;
    `beal_cal_polar_aux_row_hi k s r i`; `beal_cal_polar_aux_row_h r`;
    `beal_cal_polar_aux_row_mm r`; `beal_cal_polar_aux_row_m r`;
    `beal_cal_polar_aux_row_m r * beal_cal_polar_aux_row_mult r i`]
   BEAL_CAL_POLAR_AUX_TAP_MOD_RAISE3) THEN
  ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_ROW_TYPED_ANS] THEN
  MATCH_MP_TAC BEAL_CAL_POLAR_AUX_READ_UB_LE THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_CAL_POLAR_AUX_ROW_MID;
               BEAL_PC_READ_TAP_MOD] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_PARTS_LE_MID; BEAL_PC_READ_SUP_LE;
      BEAL_CAL_POLAR_AUX_ROW_BASE_LE_MID; BEAL_CAL_POLAR_AUX_ROW_BWD];
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; LIB_RLOG_MUL; REAL_OF_NUM_EQ] THEN
    ASM_SMT_TAC[beal_cal_polar_aux_row_test_price; beal_cal_polar_aux_row_lo;
      beal_cal_polar_aux_row_hi]]);;

let BEAL_CAL_POLAR_AUX_ROW_UB_MID = prove
 (`!(L:beal_series) k emb s A r.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r
        ==> beal_pc_read_ub L (\n. A)
              (beal_cal_polar_aux_row_endpt L k s A r (beal_cal_act_idle k)
                 (beal_cal_polar_aux_row_mm r))
              (beal_cal_polar_aux_row_mid L k s A r)
              (\n. sum (beal_cal_letter (beal_spectral_input_m s))
                       (\i. beal_cal_polar_aux_row_test_price k s r i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_POLAR_AUX_ROW_BWD) THEN
  REWRITE_TAC[beal_cal_polar_aux_row_endpt] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_sup
       (beal_cal_polar_aux_row_path (L:beal_series) k s A r
          (beal_cal_act_idle k))
       (beal_cal_polar_aux_row_taps L k s A r (beal_cal_polar_aux_row_bwd k r)
          (\i:idx. beal_cal_polar_aux_row_h r) (beal_cal_polar_aux_row_mm r))`;
    `beal_pc_read_sup
       (beal_cal_polar_aux_row_path (L:beal_series) k s A r
          (beal_cal_act_idle k))
       (beal_cal_polar_aux_row_mid L k s A r)`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_CAL_POLAR_AUX_ROW_MID;
    BEAL_CAL_POLAR_AUX_ROW_TAPS; BEAL_CAL_POLAR_AUX_ROW_PATH] THEN
  REPEAT CONJ_TAC THENL
   [(* the bound for the taps of the backward action *)
    MATCH_MP_TAC BEAL_PC_READ_UB_SUP_LEFT THEN
    ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_ROW_MID; BEAL_CAL_POLAR_AUX_ROW_TAPS;
      BEAL_CAL_POLAR_AUX_ROW_PATH; beal_cal_polar_aux_row_taps] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `\n:I. (A:beal_env)`;
      `beal_cal_letter (beal_spectral_input_m s)`;
      `\i:idx. beal_pc_read_tap_mod (L:beal_series) k A
                 (beal_cal_polar_aux_row_c r) (beal_cal_polar_aux_row_h r)
                 (beal_cal_polar_aux_row_mm r)
                 (\x. beal_cal_polar_aux_row_ans k s r
                        (beal_cal_polar_aux_row_bwd k r) x i)`;
      `\i:idx. beal_cal_polar_aux_row_mid (L:beal_series) k s A r`;
      `\(i:idx) (n:I). beal_cal_polar_aux_row_test_price k s r i`]
     BEAL_PC_READ_UB_FINSET_SUP) THEN
    ASM_SIMP_TAC[BEAL_CAL_LETTER_FINITE; BEAL_PC_READ_TAP_MOD; beal_pc_envs;
                 BEAL_CAL_POLAR_AUX_ROW_ANS; BEAL_CAL_POLAR_AUX_ROW_MID;
                 BEAL_CAL_POLAR_AUX_ROW_UB_LETTER] THEN
    MATCH_MP_TAC BEAL_CAL_POLAR_AUX_READ_UB_LE THEN
    ASM_SIMP_TAC[BEAL_PC_READ_FSUP; BEAL_PC_READ_FSUP_LE; beal_pc_envs;
                 BEAL_PC_READ_LE_REFL; BEAL_CAL_LETTER_FINITE;
                 BEAL_PC_READ_TAP_MOD; BEAL_CAL_POLAR_AUX_ROW_ANS;
                 BEAL_CAL_POLAR_AUX_ROW_MID];
    MATCH_MP_TAC BEAL_PC_READ_SUP_MONO THEN
    REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
    REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_ROW_SEES_TAPS_FULL; BEAL_CAL_ACT_IDLE] THEN
    ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_ROW_BASIS_CHANGE;
      BEAL_CAL_POLAR_AUX_ROW_BWD_UNIT; BEAL_CAL_ACT_IDLE];
    MATCH_MP_TAC BEAL_PC_READ_SUP_LE THEN
    REWRITE_TAC[BEAL_PC_READ_LE_REFL; beal_cal_polar_aux_row_path;
      beal_cal_polar_aux_row_taps; BEAL_CAL_ACT_IDLE_CLAUSES; REAL_ADD_RID] THEN
    ASM_SMT_TAC[BEAL_PC_READ_FSUP_LE; BEAL_CAL_POLAR_AUX_ROW_BASE_LE_MID;
      BEAL_CAL_ACT_IDLE; BEAL_CAL_POLAR_AUX_ROW_MID]]);;

let BEAL_CAL_POLAR_AUX_ROW_SUM_TEST_PRICE = prove
 (`!k emb s A r.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_polar_aux_row k s A r
        ==> sum (beal_cal_letter (beal_spectral_input_m s))
                (\i. beal_cal_polar_aux_row_test_price k s r i) =
            beal_cal_polar_aux_row_price k s r (beal_cal_act_idle k)
              (beal_cal_polar_aux_row_mm r) -
            (beal_cal_polar_aux_row_price k s r
               (beal_cal_polar_aux_row_fwd k s r)
               (beal_cal_polar_aux_row_m r) +
             beal_cone_sector_mass
               (beal_cut_j (beal_cal_polar_aux_row_c r)) *
             ((beal_cal_polar_aux_row_u r - beal_cal_polar_aux_row_t r) *
              &2 * &(extension_degree (subfield_generated k {},k) I) *
              log (&(beal_cal_trans_n (beal_cal_polar_aux_row_tt r))))) / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum (beal_cal_letter (beal_spectral_input_m s))
      (\i. beal_cone_sector_mass (beal_cut_j (beal_cal_polar_aux_row_c r)) *
           ((beal_cal_polar_aux_row_u r -
             beal_cal_act_h (beal_cal_polar_aux_row_fwd k s r) i) *
            (&(extension_degree (subfield_generated k {},k) I) *
             lib_rlog (&(beal_cal_polar_aux_row_mult r i))))) =
    beal_cone_sector_mass (beal_cut_j (beal_cal_polar_aux_row_c r)) *
    ((beal_cal_polar_aux_row_u r - beal_cal_polar_aux_row_t r) *
     &2 * &(extension_degree (subfield_generated k {},k) I) *
     log (&(beal_cal_trans_n (beal_cal_polar_aux_row_tt r))))`
  ASSUME_TAC THENL
   [SIMP_TAC[beal_cal_letter; beal_cal_coord; CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA;
      TR_BASIC_FINITE_IXSUM; BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS;
      BEAL_CAL_POLAR_AUX_ROW_MULT_CLAUSES; BEAL_CAL_POLAR_AUX_ROW_FWD_H_CLAUSES;
      LIB_RLOG_1; REAL_MUL_RZERO; SUM_0; REAL_ADD_LID; REAL_ADD_RID] THEN
    ASM_SMT_TAC[SUM_CONST; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS;
      LIB_RLOG_NUM; BEAL_CAL_TRANS_POS; BEAL_CAL_POLAR_AUX_ROW_TRANS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cal_polar_aux_row_test_price; beal_cal_polar_aux_row_price;
    BEAL_CAL_ACT_IDLE_CLAUSES; REAL_ADD_RID; SUM_SUB; SUM_ADD;
    BEAL_CAL_LETTER_FINITE; real_div; SUM_RMUL]);;

(* Row form of the polar estimate, with an interpolation witness to permit   *)
(* summing over the rows                                                     *)
let BEAL_CAL_POLAR_AUX_ROW_POLAR = prove
 (`!(L:beal_series) k emb s A r.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_cal_polar_aux_row k s A r
        ==> ?S. beal_pc_read L (\n. A) S /\
                beal_pc_read_interp L (\n. A) (&1 / &2)
                  (beal_cal_polar_aux_row_endpt L k s A r
                     (beal_cal_polar_aux_row_fwd k s r)
                     (beal_cal_polar_aux_row_m r))
                  (beal_cal_polar_aux_row_path L k s A r
                     (beal_cal_polar_aux_row_bwd k r)) S /\
                beal_pc_read_ub L (\n. A)
                  (beal_cal_polar_aux_row_endpt L k s A r
                     (beal_cal_act_idle k) (beal_cal_polar_aux_row_mm r))
                  S
                  (\n. beal_cal_polar_aux_row_price k s r
                         (beal_cal_act_idle k)
                         (beal_cal_polar_aux_row_mm r) -
                       (beal_cal_polar_aux_row_price k s r
                          (beal_cal_polar_aux_row_fwd k s r)
                          (beal_cal_polar_aux_row_m r) +
                        beal_cone_sector_mass
                          (beal_cut_j (beal_cal_polar_aux_row_c r)) *
                        ((beal_cal_polar_aux_row_u r -
                          beal_cal_polar_aux_row_t r) *
                         &2 *
                         &(extension_degree (subfield_generated k {},k) I) *
                         log (&(beal_cal_trans_n
                                  (beal_cal_polar_aux_row_tt r))))) / &2)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `beal_cal_polar_aux_row_mid (L:beal_series) k s A r` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CAL_POLAR_AUX_ROW_MID THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_ROW_INTERP_MID];
    ASM_SIMP_TAC[GSYM BEAL_CAL_POLAR_AUX_ROW_SUM_TEST_PRICE;
      BEAL_CAL_POLAR_AUX_ROW_UB_MID]]);;

type_invention_error := false;;
