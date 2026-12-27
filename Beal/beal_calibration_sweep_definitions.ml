(* ========================================================================= *)
(* Rebates (the data witnessing that row taps receive rebates associated to  *)
(* a slot), the data of a sweep (packets and row data with a residual length *)
(* certificate), its costed test and predicted cost, the requirements        *)
(* beal_cal_sweep_data_valid, and the interface beal_cal_sweep_upper for the *)
(* sweep upper bound at a fixed rate.                                        *)
(*                                                                           *)
(*   :beal_cal_rebate              a rebate: the tuple                       *)
(*                                 (slot,active,f,F,C,D); validity (the      *)
(*                                 types of the components)                  *)
(*                                 beal_cal_rebate k A r                     *)
(*   beal_cal_rebate_slot r, _rebate_active r, _rebate_f r                   *)
(*                                 the components slot, active, f (depths)   *)
(*   beal_cal_rebate_mat_f r, _rebate_mat_c r, _rebate_mat_d r               *)
(*                                 the matrices F, C, D                      *)
(*   beal_cal_rebate_valid k A r B h                                         *)
(*                                 the requirements for a rebate; its        *)
(*                                 conditions BEAL_CAL_REBATE_VALID_FACTOR,  *)
(*                                 _INV, _ACTIVE_C, _ACTIVE_D, _TRI          *)
(*   :beal_cal_sweep_data          the data of a sweep: the tuple            *)
(*                                 (P,B,h,top,slots,reb,len,lo,rank,base);   *)
(*                                 validity beal_cal_sweep_data k q A J sd   *)
(*   beal_cal_sweep_data_p sd, _mat_b sd, _h sd, _top sd, _slots sd,         *)
(*   _reb sd, _len sd, _lo sd, _rank sd, _base sd                            *)
(*                                 its components                            *)
(*   beal_cal_sweep_data_test k q A sd                                       *)
(*                                 the costed test                           *)
(*   beal_cal_sweep_data_pred k A J sd                                       *)
(*                                 the predicted cost                        *)
(*   beal_cal_sweep_data_valid k q A J sd g                                  *)
(*                                 the requirements to apply the sweep       *)
(*                                 bound; its conditions                     *)
(*                                 BEAL_CAL_SWEEP_DATA_VALID_Q_POS, _ANGLE,  *)
(*                                 _TAME, _WIDTH, _BASE, _DEPTH, _TOP,       *)
(*                                 _SLOTS, _REBATE, _FREQ_LO, _FREQ_HI,      *)
(*                                 _APART, _COUNT, _DIAG, _TRI, _NORM_SQ,    *)
(*                                 _TOTAL, _LEN, _MEAN, _TAIL                *)
(*   beal_cal_sweep_upper k g C    the sweep upper bound at the rate g for   *)
(*                                 the test price C                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - THE FIELD. The file is for every number field (it has no input of the   *)
(*   spectral inequality): k:K ring over the type variable K, as             *)
(*   Beal/beal_packet.ml. The abbreviations beal_cal_rebate and              *)
(*   beal_cal_sweep_data contain K.                                          *)
(* - A, J are index sets of idx codes; the active set of a rebate is a       *)
(*   finite subset of A; matrices over the ring of integers on A are         *)
(*   functions idx->idx->K, integral on A by the validity predicates, not    *)
(*   normalized; matrix equations (BEAL_CAL_REBATE_VALID_FACTOR: F * B = C;  *)
(*   _INV: D * C = 1) are stated entry by entry on A in the ring             *)
(*   O = ring_of_integers k; that an entry is not 0 is ~(x = ring_0 O).      *)
(* - Rebates and sweep data are TUPLES with validity predicates that hold    *)
(*   the types of the components.                                            *)
(* - beal_cal_rebate_valid and beal_cal_sweep_data_valid are conjunctions,   *)
(*   with one projection theorem per condition. The embeddings sg of the     *)
(*   field into the complex numbers are the elements of                      *)
(*   complex_embeddings k; the matrix product of lo sg and the image of B    *)
(*   under sg is written out with vsum; multisets of slots are multiplicity  *)
(*   functions, so the condition BEAL_CAL_SWEEP_DATA_VALID_SLOTS (the slots  *)
(*   at a are the sum over j of the slot of the rebate j, for a active) is   *)
(*   the equation of the multiplicities, nsum J of the indicators.           *)
(* - beal_cal_sweep_upper k g C quantifies over all finite index sets A, J:  *)
(*   !q A J sd with FINITE A, ~(A = {}), FINITE J and the validity of sd.    *)
(*   C is a test price (as in Beal/beal_calibration_taper_definitions.ml),   *)
(*   here over the type variable K: C:beal_env->beal_wp_test->real, the type *)
(*   that Beal/beal_window_price_test_price.ml abbreviates as                *)
(*   beal_wp_test_price.                                                     *)
(* - Expectations over A are sum A f / &(CARD A); the powers of the rate g   *)
(*   are beal_rate_r g (&n) (real) and beal_rate_n g n (natural); membership *)
(*   in a closed interval is a pair of inequalities; the argument m = 0 of   *)
(*   beal_packet_taps is explicit.                                           *)
(* Inputs: Beal/beal_packet.ml, Beal/beal_rate.ml.                           *)
(* Beal/beal_calibration_sweep.ml (with                                      *)
(* Beal/beal_calibration_sweep_reduction.ml) proves beal_cal_sweep_upper for *)
(* the cold price of a system; Beal/beal_calibration_tree_definitions.ml and *)
(* Beal/beal_calibration_tree_select.ml use it.                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 61 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet.ml";;
needs "Beal/beal_rate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rebates: data witnessing that row taps should receive rebates associated  *)
(* to a slot. The slot is active on some subset of packets, and C describes  *)
(* a change of basis on that subset; the markers supply the slot jet on all  *)
(* those packets. Thanks to the decomposition C = F * B and the depth        *)
(* condition, the tested rows also supply the slot jet on the C-transformed  *)
(* outputs at depths f. This overlap is what is priced as a rebate. The      *)
(* tuple (slot,active,f,F,C,D).                                              *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_rebate",
 `:beal_packet_slot#(idx->bool)#(idx->real)#(idx->idx->K)#(idx->idx->K)#
   (idx->idx->K)`);;

let beal_cal_rebate_slot = new_definition
 `beal_cal_rebate_slot (r:beal_cal_rebate) = FST r`;;

let beal_cal_rebate_active = new_definition
 `beal_cal_rebate_active (r:beal_cal_rebate) = FST(SND r)`;;

let beal_cal_rebate_f = new_definition
 `beal_cal_rebate_f (r:beal_cal_rebate) = FST(SND(SND r))`;;

let beal_cal_rebate_mat_f = new_definition
 `beal_cal_rebate_mat_f (r:beal_cal_rebate) = FST(SND(SND(SND r)))`;;

let beal_cal_rebate_mat_c = new_definition
 `beal_cal_rebate_mat_c (r:beal_cal_rebate) = FST(SND(SND(SND(SND r))))`;;

let beal_cal_rebate_mat_d = new_definition
 `beal_cal_rebate_mat_d (r:beal_cal_rebate) = SND(SND(SND(SND(SND r))))`;;

(* The components of an explicit rebate *)
let BEAL_CAL_REBATE_CLAUSES = prove
 (`!(z:beal_packet_slot) ac f ff cc dd.
        beal_cal_rebate_slot (z,ac,f,ff,cc,dd) = z /\
        beal_cal_rebate_active (z,ac,f,ff,cc,dd) = ac /\
        beal_cal_rebate_f (z,ac,f,ff,cc,dd) = f /\
        beal_cal_rebate_mat_f (z,ac,f,ff,cc,dd) = ff /\
        beal_cal_rebate_mat_c (z,ac,f,ff,cc,dd) = cc /\
        beal_cal_rebate_mat_d (z,ac,f,ff,cc,dd) = dd`,
  REWRITE_TAC[beal_cal_rebate_slot; beal_cal_rebate_active;
              beal_cal_rebate_f; beal_cal_rebate_mat_f;
              beal_cal_rebate_mat_c; beal_cal_rebate_mat_d]);;

(* The validity of a rebate: the types of the components *)
let beal_cal_rebate = new_definition
 `beal_cal_rebate (k:K ring) (A:idx->bool) (r:beal_cal_rebate) <=>
    beal_packet_slot k (beal_cal_rebate_slot r) /\
    FINITE (beal_cal_rebate_active r) /\
    beal_cal_rebate_active r SUBSET A /\
    (!a b. a IN A /\ b IN A
           ==> beal_cal_rebate_mat_f r a b IN ring_carrier (ring_of_integers k)) /\
    (!a b. a IN A /\ b IN A
           ==> beal_cal_rebate_mat_c r a b IN ring_carrier (ring_of_integers k)) /\
    (!a b. a IN A /\ b IN A
           ==> beal_cal_rebate_mat_d r a b IN ring_carrier (ring_of_integers k))`;;

(* The type of the component slot *)
let BEAL_CAL_REBATE_SLOT = prove
 (`!(k:K ring) A r.
        beal_cal_rebate k A r
        ==> beal_packet_slot k (beal_cal_rebate_slot r)`,
  ASM_SMT_TAC[beal_cal_rebate]);;

(* The type of the component F *)
let BEAL_CAL_REBATE_MAT_F_INTEGER = prove
 (`!(k:K ring) A r.
        beal_cal_rebate k A r
        ==> (!a b. a IN A /\ b IN A
                   ==> beal_cal_rebate_mat_f r a b IN ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[beal_cal_rebate]);;

(* The type of the component C *)
let BEAL_CAL_REBATE_MAT_C_INTEGER = prove
 (`!(k:K ring) A r.
        beal_cal_rebate k A r
        ==> (!a b. a IN A /\ b IN A
                   ==> beal_cal_rebate_mat_c r a b IN ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[beal_cal_rebate]);;

(* The type of the component D *)
let BEAL_CAL_REBATE_MAT_D_INTEGER = prove
 (`!(k:K ring) A r.
        beal_cal_rebate k A r
        ==> (!a b. a IN A /\ b IN A
                   ==> beal_cal_rebate_mat_d r a b IN ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[beal_cal_rebate]);;

(* ------------------------------------------------------------------------- *)
(* Certificate requirements for a rebate.                                    *)
(* ------------------------------------------------------------------------- *)

let beal_cal_rebate_valid = new_definition
 `beal_cal_rebate_valid (k:K ring) (A:idx->bool) (r:beal_cal_rebate)
                        (B:idx->idx->K) (h:idx->real) <=>
    (!a b. a IN A /\ b IN A
           ==> ring_sum (ring_of_integers k) A
                 (\c. ring_mul (ring_of_integers k)
                        (beal_cal_rebate_mat_f r a c) (B c b)) =
               beal_cal_rebate_mat_c r a b) /\
    (!a b. a IN A /\ b IN A
           ==> ring_sum (ring_of_integers k) A
                 (\c. ring_mul (ring_of_integers k)
                        (beal_cal_rebate_mat_d r a c)
                        (beal_cal_rebate_mat_c r c b)) =
               if a = b then ring_1 (ring_of_integers k)
               else ring_0 (ring_of_integers k)) /\
    (!a b. a IN beal_cal_rebate_active r /\ b IN A /\
           ~(beal_cal_rebate_mat_c r a b = ring_0 (ring_of_integers k))
           ==> b IN beal_cal_rebate_active r) /\
    (!a b. a IN beal_cal_rebate_active r /\ b IN A /\
           ~(beal_cal_rebate_mat_d r a b = ring_0 (ring_of_integers k))
           ==> b IN beal_cal_rebate_active r) /\
    (!a b. a IN beal_cal_rebate_active r /\ b IN A /\
           ~(beal_cal_rebate_mat_f r a b = ring_0 (ring_of_integers k))
           ==> beal_cal_rebate_f r a <= h b)`;;

let BEAL_CAL_REBATE_VALID_FACTOR = prove
 (`!(k:K ring) A r B h.
        beal_cal_rebate_valid k A r B h
        ==> (!a b. a IN A /\ b IN A
                   ==> ring_sum (ring_of_integers k) A
                         (\c. ring_mul (ring_of_integers k)
                                (beal_cal_rebate_mat_f r a c) (B c b)) =
                       beal_cal_rebate_mat_c r a b)`,
  ASM_SMT_TAC[beal_cal_rebate_valid]);;

let BEAL_CAL_REBATE_VALID_INV = prove
 (`!(k:K ring) A r B h.
        beal_cal_rebate_valid k A r B h
        ==> (!a b. a IN A /\ b IN A
                   ==> ring_sum (ring_of_integers k) A
                         (\c. ring_mul (ring_of_integers k)
                                (beal_cal_rebate_mat_d r a c)
                                (beal_cal_rebate_mat_c r c b)) =
                       if a = b then ring_1 (ring_of_integers k)
                       else ring_0 (ring_of_integers k))`,
  ASM_SMT_TAC[beal_cal_rebate_valid]);;

let BEAL_CAL_REBATE_VALID_ACTIVE_C = prove
 (`!(k:K ring) A r B h.
        beal_cal_rebate_valid k A r B h
        ==> (!a b. a IN beal_cal_rebate_active r /\ b IN A /\
                   ~(beal_cal_rebate_mat_c r a b = ring_0 (ring_of_integers k))
                   ==> b IN beal_cal_rebate_active r)`,
  ASM_SMT_TAC[beal_cal_rebate_valid]);;

let BEAL_CAL_REBATE_VALID_ACTIVE_D = prove
 (`!(k:K ring) A r B h.
        beal_cal_rebate_valid k A r B h
        ==> (!a b. a IN beal_cal_rebate_active r /\ b IN A /\
                   ~(beal_cal_rebate_mat_d r a b = ring_0 (ring_of_integers k))
                   ==> b IN beal_cal_rebate_active r)`,
  ASM_SMT_TAC[beal_cal_rebate_valid]);;

let BEAL_CAL_REBATE_VALID_TRI = prove
 (`!(k:K ring) A r B h.
        beal_cal_rebate_valid k A r B h
        ==> (!a b. a IN beal_cal_rebate_active r /\ b IN A /\
                   ~(beal_cal_rebate_mat_f r a b = ring_0 (ring_of_integers k))
                   ==> beal_cal_rebate_f r a <= h b)`,
  ASM_SMT_TAC[beal_cal_rebate_valid]);;

(* ------------------------------------------------------------------------- *)
(* The data of a sweep: packets and row data, including a residual length    *)
(* certificate (len, lo, rank). The tuple                                    *)
(* (P,B,h,top,slots,reb,len,lo,rank,base).                                   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_sweep_data",
 `:beal_packet#(idx->idx->K)#(idx->real)#real#
   (idx->beal_packet_slot->num)#(idx->beal_cal_rebate)#
   ((K->complex)->idx->real)#((K->complex)->idx->idx->complex)#
   (idx->num)#real`);;

let beal_cal_sweep_data_p = new_definition
 `beal_cal_sweep_data_p (sd:beal_cal_sweep_data) = FST sd`;;

let beal_cal_sweep_data_mat_b = new_definition
 `beal_cal_sweep_data_mat_b (sd:beal_cal_sweep_data) = FST(SND sd)`;;

let beal_cal_sweep_data_h = new_definition
 `beal_cal_sweep_data_h (sd:beal_cal_sweep_data) = FST(SND(SND sd))`;;

let beal_cal_sweep_data_top = new_definition
 `beal_cal_sweep_data_top (sd:beal_cal_sweep_data) = FST(SND(SND(SND sd)))`;;

let beal_cal_sweep_data_slots = new_definition
 `beal_cal_sweep_data_slots (sd:beal_cal_sweep_data) =
    FST(SND(SND(SND(SND sd))))`;;

let beal_cal_sweep_data_reb = new_definition
 `beal_cal_sweep_data_reb (sd:beal_cal_sweep_data) =
    FST(SND(SND(SND(SND(SND sd)))))`;;

let beal_cal_sweep_data_len = new_definition
 `beal_cal_sweep_data_len (sd:beal_cal_sweep_data) =
    FST(SND(SND(SND(SND(SND(SND sd))))))`;;

let beal_cal_sweep_data_lo = new_definition
 `beal_cal_sweep_data_lo (sd:beal_cal_sweep_data) =
    FST(SND(SND(SND(SND(SND(SND(SND sd)))))))`;;

let beal_cal_sweep_data_rank = new_definition
 `beal_cal_sweep_data_rank (sd:beal_cal_sweep_data) =
    FST(SND(SND(SND(SND(SND(SND(SND(SND sd))))))))`;;

(* base: lower clipping point for the depths, just below average *)
let beal_cal_sweep_data_base = new_definition
 `beal_cal_sweep_data_base (sd:beal_cal_sweep_data) =
    SND(SND(SND(SND(SND(SND(SND(SND(SND sd))))))))`;;

(* The components of an explicit sweep datum *)
let BEAL_CAL_SWEEP_DATA_CLAUSES = prove
 (`!(P:beal_packet) B h top ss reb len lo rk base.
        beal_cal_sweep_data_p (P,B,h,top,ss,reb,len,lo,rk,base) = P /\
        beal_cal_sweep_data_mat_b (P,B,h,top,ss,reb,len,lo,rk,base) = B /\
        beal_cal_sweep_data_h (P,B,h,top,ss,reb,len,lo,rk,base) = h /\
        beal_cal_sweep_data_top (P,B,h,top,ss,reb,len,lo,rk,base) = top /\
        beal_cal_sweep_data_slots (P,B,h,top,ss,reb,len,lo,rk,base) = ss /\
        beal_cal_sweep_data_reb (P,B,h,top,ss,reb,len,lo,rk,base) = reb /\
        beal_cal_sweep_data_len (P,B,h,top,ss,reb,len,lo,rk,base) = len /\
        beal_cal_sweep_data_lo (P,B,h,top,ss,reb,len,lo,rk,base) = lo /\
        beal_cal_sweep_data_rank (P,B,h,top,ss,reb,len,lo,rk,base) = rk /\
        beal_cal_sweep_data_base (P,B,h,top,ss,reb,len,lo,rk,base) = base`,
  REWRITE_TAC[beal_cal_sweep_data_p; beal_cal_sweep_data_mat_b;
              beal_cal_sweep_data_h; beal_cal_sweep_data_top;
              beal_cal_sweep_data_slots; beal_cal_sweep_data_reb;
              beal_cal_sweep_data_len; beal_cal_sweep_data_lo;
              beal_cal_sweep_data_rank; beal_cal_sweep_data_base]);;

(* The validity of a sweep datum: the types of P, B, slots, reb *)
let beal_cal_sweep_data = new_definition
 `beal_cal_sweep_data (k:K ring) (q:num) (A:idx->bool) (J:idx->bool)
                      (sd:beal_cal_sweep_data) <=>
    beal_packet k q A (beal_cal_sweep_data_p sd) /\
    (!a b. a IN A /\ b IN A
           ==> beal_cal_sweep_data_mat_b sd a b IN
               ring_carrier (ring_of_integers k)) /\
    (!a. a IN A ==> beal_packet_slots k (beal_cal_sweep_data_slots sd a)) /\
    (!j. j IN J ==> beal_cal_rebate k A (beal_cal_sweep_data_reb sd j))`;;

(* The type of the component P *)
let BEAL_CAL_SWEEP_DATA_PACKET = prove
 (`!(k:K ring) q A J sd.
        beal_cal_sweep_data k q A J sd
        ==> beal_packet k q A (beal_cal_sweep_data_p sd)`,
  ASM_SMT_TAC[beal_cal_sweep_data]);;

(* The type of the component B *)
let BEAL_CAL_SWEEP_DATA_MAT_B_INTEGER = prove
 (`!(k:K ring) q A J sd.
        beal_cal_sweep_data k q A J sd
        ==> (!a b. a IN A /\ b IN A
                   ==> beal_cal_sweep_data_mat_b sd a b IN
                       ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[beal_cal_sweep_data]);;

(* The type of the component slots *)
let BEAL_CAL_SWEEP_DATA_SLOTS = prove
 (`!(k:K ring) q A J sd.
        beal_cal_sweep_data k q A J sd
        ==> (!a. a IN A ==> beal_packet_slots k (beal_cal_sweep_data_slots sd a))`,
  ASM_SMT_TAC[beal_cal_sweep_data]);;

(* The type of the component reb *)
let BEAL_CAL_SWEEP_DATA_REB = prove
 (`!(k:K ring) q A J sd.
        beal_cal_sweep_data k q A J sd
        ==> (!j. j IN J ==> beal_cal_rebate k A (beal_cal_sweep_data_reb sd j))`,
  ASM_SMT_TAC[beal_cal_sweep_data]);;

(* ------------------------------------------------------------------------- *)
(* The costed test, the predicted cost, the requirements.                    *)
(* ------------------------------------------------------------------------- *)

(* The costed test *)
let beal_cal_sweep_data_test = new_definition
 `beal_cal_sweep_data_test (k:K ring) (q:num) (A:idx->bool)
                           (sd:beal_cal_sweep_data) =
    beal_wp_test_add
      (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
         (beal_cal_sweep_data_slots sd) (beal_cal_sweep_data_top sd))
      (beal_packet_taps k q A (beal_cal_sweep_data_p sd)
         (beal_cal_sweep_data_mat_b sd) (beal_cal_sweep_data_h sd) 0)`;;

(* The costed test is a test on the environment of P, for all arguments *)
let BEAL_CAL_SWEEP_DATA_TEST = prove
 (`!(k:K ring) q A sd.
        beal_wp_test k (beal_packet_env A (beal_cal_sweep_data_p sd))
                     (beal_cal_sweep_data_test k q A sd)`,
  ASM_SMT_TAC[beal_cal_sweep_data_test; BEAL_WP_TEST_ADD; BEAL_PACKET_MARKERS; BEAL_PACKET_TAPS]);;

(* The predicted cost, normalized per packet *)
let beal_cal_sweep_data_pred = new_definition
 `beal_cal_sweep_data_pred (k:K ring) (A:idx->bool) (J:idx->bool)
                           (sd:beal_cal_sweep_data) =
    sum A (\a. beal_cal_sweep_data_h sd a *
               sum (complex_embeddings k)
                   (\sg. beal_cal_sweep_data_len sd sg a) +
               sum J (\j. if a IN beal_cal_rebate_active
                                    (beal_cal_sweep_data_reb sd j)
                          then &2 *
                               beal_band_len
                                 (beal_packet_slot_band
                                    (beal_cal_rebate_slot
                                       (beal_cal_sweep_data_reb sd j))) *
                               (beal_cal_sweep_data_top sd -
                                beal_cal_rebate_f
                                  (beal_cal_sweep_data_reb sd j) a)
                          else &0)) /
    &(CARD A)`;;

(* ------------------------------------------------------------------------- *)
(* The requirements to apply the sweep bound. The exponent conventions keep  *)
(* slack for coarse estimates.                                               *)
(* ------------------------------------------------------------------------- *)

let beal_cal_sweep_data_valid = new_definition
 `beal_cal_sweep_data_valid (k:K ring) (q:num) (A:idx->bool)
                            (J:idx->bool) (sd:beal_cal_sweep_data)
                            (g:beal_rate) <=>
    0 < q /\
    beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p sd)) =
    beal_rate_r g (-- &1000000000) /\
    (!a. a IN A
         ==> beal_packet_stage_tame k q (beal_packet_stage (beal_cal_sweep_data_p sd))
               (beal_packet_leaf (beal_cal_sweep_data_p sd) a) (beal_rate_r g (&10))) /\
    (!a. a IN A
         ==> beal_rate_r g (&490000) <=
             beal_packet_leaf_width k q (beal_packet_leaf (beal_cal_sweep_data_p sd) a) /\
             beal_packet_leaf_width k q (beal_packet_leaf (beal_cal_sweep_data_p sd) a) <=
             beal_rate_r g (&510000)) /\
    &0 <= beal_cal_sweep_data_base sd /\
    beal_cal_sweep_data_base sd <= beal_rate_r g (&12000) /\
    (!a. a IN A ==> beal_cal_sweep_data_h sd a <= beal_rate_r g (&12000)) /\
    beal_cal_sweep_data_top sd = beal_rate_r g (&200000) /\
    (!a z. a IN A
           ==> beal_cal_sweep_data_slots sd a z =
               nsum J (\j. if a IN beal_cal_rebate_active (beal_cal_sweep_data_reb sd j) /\
                              z = beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)
                           then 1 else 0)) /\
    (!j. j IN J
         ==> beal_cal_rebate_valid k A (beal_cal_sweep_data_reb sd j)
               (beal_cal_sweep_data_mat_b sd) (beal_cal_sweep_data_h sd)) /\
    (!j. j IN J
         ==> exp (--(beal_rate_r g (&70000))) <=
             beal_band_lo
               (beal_packet_slot_band
                  (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)))) /\
    (!j. j IN J
         ==> beal_band_hi
               (beal_packet_slot_band
                  (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))) <=
             exp (beal_rate_r g (&70000))) /\
    (!j j'. j IN J /\ j' IN J /\ ~(j = j')
            ==> (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)) =
                 beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j')) /\
                 ~(beal_packet_slot_sigma (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)) =
                   beal_packet_slot_sigma (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j')))) \/
                beal_band_hi
                  (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))) <=
                beal_band_lo
                  (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j'))) \/
                beal_band_hi
                  (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j'))) <=
                beal_band_lo
                  (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)))) /\
    CARD J <= beal_rate_n g 12000 /\
    (!sg a. sg IN complex_embeddings k /\ a IN A
            ==> beal_cal_sweep_data_lo sd sg a a = Cx(&1)) /\
    (!sg a b. sg IN complex_embeddings k /\ a IN A /\ b IN A /\
              ~(beal_cal_sweep_data_lo sd sg a b = Cx(&0))
              ==> a = b \/
                  beal_cal_sweep_data_rank sd b <
                  beal_cal_sweep_data_rank sd a /\
                  beal_cal_sweep_data_h sd a <= beal_cal_sweep_data_h sd b) /\
    (!sg a. sg IN complex_embeddings k /\ a IN A
            ==> sum A
                  (\b. norm(vsum A
                              (\c. beal_cal_sweep_data_lo sd sg a c *
                                   sg (beal_cal_sweep_data_mat_b sd c b)))
                       pow 2 *
                       exp(&2 * (&2 * beal_packet_leaf_width k q
                                        (beal_packet_leaf (beal_cal_sweep_data_p sd) b)))) <=
                exp(&2 * beal_cal_sweep_data_len sd sg a)) /\
    (!sg. sg IN complex_embeddings k
          ==> sum A (\a. beal_cal_sweep_data_len sd sg a) =
              sum A (\a. &2 * beal_packet_leaf_width k q
                                 (beal_packet_leaf (beal_cal_sweep_data_p sd) a))) /\
    (!sg a. sg IN complex_embeddings k /\ a IN A
            ==> &0 <= beal_cal_sweep_data_len sd sg a /\
                beal_cal_sweep_data_len sd sg a <= beal_rate_r g (&600000)) /\
    sum A (\a. beal_cal_sweep_data_h sd a) / &(CARD A) <=
    beal_cal_sweep_data_base sd + beal_rate_r g (&6000) /\
    sum A (\a. max (beal_cal_sweep_data_base sd -
                     beal_cal_sweep_data_h sd a) (&0)) / &(CARD A) <=
    beal_rate_r g (-- &9000000)`;;

let BEAL_CAL_SWEEP_DATA_VALID_Q_POS = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> 0 < q`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_ANGLE = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p sd)) =
            beal_rate_r g (-- &1000000000)`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_TAME = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!a. a IN A
                 ==> beal_packet_stage_tame k q (beal_packet_stage (beal_cal_sweep_data_p sd))
                       (beal_packet_leaf (beal_cal_sweep_data_p sd) a) (beal_rate_r g (&10)))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_WIDTH = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!a. a IN A
                 ==> beal_rate_r g (&490000) <=
                     beal_packet_leaf_width k q (beal_packet_leaf (beal_cal_sweep_data_p sd) a) /\
                     beal_packet_leaf_width k q (beal_packet_leaf (beal_cal_sweep_data_p sd) a) <=
                     beal_rate_r g (&510000))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_BASE = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> &0 <= beal_cal_sweep_data_base sd /\
            beal_cal_sweep_data_base sd <= beal_rate_r g (&12000)`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_DEPTH = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!a. a IN A ==> beal_cal_sweep_data_h sd a <= beal_rate_r g (&12000))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_TOP = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> beal_cal_sweep_data_top sd = beal_rate_r g (&200000)`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_SLOTS = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!a z. a IN A
                   ==> beal_cal_sweep_data_slots sd a z =
                       nsum J (\j. if a IN beal_cal_rebate_active (beal_cal_sweep_data_reb sd j) /\
                                      z = beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)
                                   then 1 else 0))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_REBATE = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!j. j IN J
                 ==> beal_cal_rebate_valid k A (beal_cal_sweep_data_reb sd j)
                       (beal_cal_sweep_data_mat_b sd) (beal_cal_sweep_data_h sd))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_FREQ_LO = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!j. j IN J
                 ==> exp (--(beal_rate_r g (&70000))) <=
                     beal_band_lo
                       (beal_packet_slot_band
                          (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_FREQ_HI = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!j. j IN J
                 ==> beal_band_hi
                       (beal_packet_slot_band
                          (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))) <=
                     exp (beal_rate_r g (&70000)))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_APART = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!j j'. j IN J /\ j' IN J /\ ~(j = j')
                    ==> (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)) =
                         beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j')) /\
                         ~(beal_packet_slot_sigma (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)) =
                           beal_packet_slot_sigma (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j')))) \/
                        beal_band_hi
                          (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))) <=
                        beal_band_lo
                          (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j'))) \/
                        beal_band_hi
                          (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j'))) <=
                        beal_band_lo
                          (beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_COUNT = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> CARD J <= beal_rate_n g 12000`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_DIAG = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!sg a. sg IN complex_embeddings k /\ a IN A
                    ==> beal_cal_sweep_data_lo sd sg a a = Cx(&1))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_TRI = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!sg a b. sg IN complex_embeddings k /\ a IN A /\ b IN A /\
                      ~(beal_cal_sweep_data_lo sd sg a b = Cx(&0))
                      ==> a = b \/
                          beal_cal_sweep_data_rank sd b <
                          beal_cal_sweep_data_rank sd a /\
                          beal_cal_sweep_data_h sd a <= beal_cal_sweep_data_h sd b)`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_NORM_SQ = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!sg a. sg IN complex_embeddings k /\ a IN A
                    ==> sum A
                          (\b. norm(vsum A
                                      (\c. beal_cal_sweep_data_lo sd sg a c *
                                           sg (beal_cal_sweep_data_mat_b sd c b)))
                               pow 2 *
                               exp(&2 * (&2 * beal_packet_leaf_width k q
                                                (beal_packet_leaf (beal_cal_sweep_data_p sd) b)))) <=
                        exp(&2 * beal_cal_sweep_data_len sd sg a))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_TOTAL = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!sg. sg IN complex_embeddings k
                  ==> sum A (\a. beal_cal_sweep_data_len sd sg a) =
                      sum A (\a. &2 * beal_packet_leaf_width k q
                                         (beal_packet_leaf (beal_cal_sweep_data_p sd) a)))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_LEN = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> (!sg a. sg IN complex_embeddings k /\ a IN A
                    ==> &0 <= beal_cal_sweep_data_len sd sg a /\
                        beal_cal_sweep_data_len sd sg a <= beal_rate_r g (&600000))`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_MEAN = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> sum A (\a. beal_cal_sweep_data_h sd a) / &(CARD A) <=
            beal_cal_sweep_data_base sd + beal_rate_r g (&6000)`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

let BEAL_CAL_SWEEP_DATA_VALID_TAIL = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> sum A (\a. max (beal_cal_sweep_data_base sd -
                             beal_cal_sweep_data_h sd a) (&0)) / &(CARD A) <=
            beal_rate_r g (-- &9000000)`,
  ASM_SMT_TAC[beal_cal_sweep_data_valid]);;

(* ------------------------------------------------------------------------- *)
(* The interface for the sweep upper bound at a fixed rate.                  *)
(* ------------------------------------------------------------------------- *)

let beal_cal_sweep_upper = new_definition
 `beal_cal_sweep_upper (k:K ring) (g:beal_rate)
                       (C:beal_env->beal_wp_test->real) <=>
    !(q:num) A J sd.
        FINITE A /\ ~(A = {}) /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g
        ==> C (beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_cal_sweep_data_test k q A sd) /
            (&q * beal_angle_omega (beal_packet_angle
                                      (beal_cal_sweep_data_p sd)) *
             &(CARD A)) <=
            beal_cal_sweep_data_pred k A J sd + beal_rate_r g (&7500)`;;

type_invention_error := false;;
