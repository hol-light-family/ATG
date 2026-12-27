(* ========================================================================= *)
(* Frames of the calibration tree: a matrix over the integers of the field,  *)
(* increments in depth and log-scale, residual length certificates and       *)
(* marker rebates; the purely algebraic and archimedean certificate          *)
(* beal_cal_tree_frame_sound; the tensor step with its passive rebates; the  *)
(* marker slots, the predicted cost per row, the slope and the prediction of *)
(* a frame, and their behaviour under the tensor step, under the deletion of *)
(* the marker slots, and at the scalar frame that starts the process.        *)
(*                                                                           *)
(* The constants and the main theorems:                                      *)
(*   a frame                       :beal_cal_tree_frame, the tuple           *)
(*                                 (mat,h,scale,len,lo,rank,reb); validity   *)
(*                                 beal_cal_tree_frame k A J x               *)
(*   its components                beal_cal_tree_frame_mat x, _frame_h x,    *)
(*                                   _frame_scale x, _frame_len x,           *)
(*                                   _frame_lo x, _frame_rank x,             *)
(*                                   _frame_reb x                            *)
(*   the certificate               beal_cal_tree_frame_sound k A J x         *)
(*     its conjuncts               BEAL_CAL_TREE_FRAME_SOUND_UNIT, _DIAG,    *)
(*                                   _TRI, _NORM_SQ, _TOTAL, _REBATE         *)
(*   the passive rebate            beal_cal_tree_frame_passive k A x z       *)
(*   the tensor of two rebates     beal_cal_tree_frame_tensor_reb k l r      *)
(*   the tensor step               beal_cal_tree_frame_tensor k A A' x y     *)
(*                                 BEAL_CAL_TREE_FRAME_VALID_PASSIVE,        *)
(*                                   _VALID_TENSOR_REB, _SOUND_TENSOR        *)
(*   the marker slots              beal_cal_tree_frame_slots J x a           *)
(*                                 BEAL_CAL_TREE_FRAME_SLOTS_TENSOR,         *)
(*                                   _CARD_SLOTS, _CARD_SLOTS_LE,            *)
(*                                   _OF_MEM_SLOTS                           *)
(*   the predicted cost of a row   beal_cal_tree_frame_row k J x top a       *)
(*   the slope                     beal_cal_tree_frame_slope k J x a         *)
(*   the prediction                beal_cal_tree_frame_pred k A J x top      *)
(*                                 BEAL_CAL_TREE_FRAME_ROW_TENSOR,           *)
(*                                   _PRED_TENSOR, _ACTIVE_CONST,            *)
(*                                   _MEAN_SLOPE                             *)
(*   the erased frame              NO CONSTANT: the frame x itself on the    *)
(*                                 index set J = {} (see Encoding)           *)
(*                                 BEAL_CAL_TREE_FRAME_SLOTS_ERASE,          *)
(*                                   _SOUND_ERASE, _PRED_ERASE               *)
(*   the scalar frame              beal_cal_tree_frame_root k H w  (on the   *)
(*                                 index sets A = {ixunit}, J = {})          *)
(*                                 BEAL_CAL_TREE_FRAME_SOUND_ROOT,           *)
(*                                   _PRED_ROOT                              *)
(*                                                                           *)
(* Encoding (as Beal/beal_calibration_sweep_definitions.ml, whose rebates    *)
(* and sweep data the frames feed).                                          *)
(* - THE FIELD. The file is for every number field (no input of the          *)
(*   spectral inequality): k:K ring over the type variable K. The            *)
(*   abbreviation beal_cal_tree_frame contains K.                            *)
(* - A, A', J, J' are index sets of idx codes. The product of A and A' is    *)
(*   ixprod A A' (with the projections ixfst, ixsnd), the sum of J and J'    *)
(*   is ixsum J J' (with the case distinction ixcase), the set with one      *)
(*   element is {ixunit}. FINITE A is a hypothesis of the statements; it is  *)
(*   not part of a predicate.                                                *)
(* - A frame on (A,J) is a TUPLE with the validity predicate                 *)
(*   beal_cal_tree_frame k A J x (mat integral on A; reb j a rebate on A     *)
(*   for j IN J); Beal/beal_calibration_tree_move.ml                         *)
(*   (beal_cal_tree_move_frame) and                                          *)
(*   Beal/beal_calibration_tree_definitions.ml (the nodes,                   *)
(*   beal_cal_tree_run_data) build and unpack frames component by            *)
(*   component. Matrices over the integers are functions idx->idx->K on the  *)
(*   index sets, not normalized, in the ring operations of                   *)
(*   ring_of_integers k; the unit matrix is written out; the Kronecker       *)
(*   product is beal_cal_mat_kron of                                         *)
(*   Beal/beal_calibration_support_matrix.ml, over ring_of_integers k for    *)
(*   mat and the matrices of the rebates, over complex_ring for lo. That a   *)
(*   matrix M is a unit is ring_unit O (ring_det O A M),                     *)
(*   O = ring_of_integers k; the inverse of M (0 when the determinant is     *)
(*   not a unit) is rmatrix_inv O A M of Library/rmatrix.ml, which has       *)
(*   exactly these entries on A (ring_inv of a non-unit is 0) and is ARB     *)
(*   outside A.                                                              *)
(* - beal_cal_tree_frame_sound is the conjunction of six conditions, with    *)
(*   one projection per conjunct; BEAL_CAL_TREE_FRAME_SOUND_DIAG, _TRI,      *)
(*   _NORM_SQ, _TOTAL, _REBATE have the form of the conjuncts of             *)
(*   beal_cal_sweep_data_valid (sg ranges over complex_embeddings k; the     *)
(*   product of the matrix lo sg with the image of mat under sg is written   *)
(*   out with vsum).                                                         *)
(* - Multisets of slots are multiplicity functions:                          *)
(*   beal_cal_tree_frame_slots J x a is                                      *)
(*   \z. nsum J (\j. if a IN active (reb j) /\ z = slot (reb j) then 1       *)
(*   else 0), the right side of BEAL_CAL_SWEEP_DATA_VALID_SLOTS; the number  *)
(*   of the elements is nsum (:beal_packet_slot); that z is one of the       *)
(*   slots is ~(beal_cal_tree_frame_slots J x a z = 0).                      *)
(* - The operations take, after k, ONLY the index sets their definitions     *)
(*   need: beal_cal_tree_frame_passive needs A (its active set, the          *)
(*   inverse); beal_cal_tree_frame_tensor needs A and A' (its passive        *)
(*   rebates); beal_cal_tree_frame_slots, _frame_row, _frame_slope need J    *)
(*   (sums over J); beal_cal_tree_frame_pred needs A and J.                  *)
(* - The erased frame (all marker slots deleted). A frame is not             *)
(*   constrained outside its index sets, so the erased frame of x is x       *)
(*   ITSELF read on the index set J = {}: no constant, and                   *)
(*   BEAL_CAL_TREE_FRAME_SLOTS_ERASE, _SOUND_ERASE, _PRED_ERASE are stated   *)
(*   for x at J = {} (beal_cal_tree_frame_slots {} x a,                      *)
(*   beal_cal_tree_frame_sound k A {} x, beal_cal_tree_frame_pred k A {} x). *)
(*   The frame beal_cal_tree_frame_root k H w has the rebates \j. ARB        *)
(*   (never read: its J is {}).                                              *)
(* - Expectations over A are sum A f / &(CARD A); the degree of the field    *)
(*   over Q is extension_degree (subfield_generated k {},k) I.               *)
(* Further theorems: the tuple (BEAL_CAL_TREE_FRAME_CLAUSES)                 *)
(* and the validity of its components (_FRAME_MAT_INTEGER, _FRAME_REB); the  *)
(* components and the validity of the operations (_FRAME_PASSIVE_CLAUSES,    *)
(* _FRAME_PASSIVE, _FRAME_TENSOR_REB_CLAUSES, _FRAME_TENSOR_REB,             *)
(* _FRAME_TENSOR_CLAUSES, _FRAME_TENSOR, _FRAME_ROOT_CLAUSES, _FRAME_ROOT)   *)
(* and of the erased frame (_FRAME_ERASE); the slots are a multiset of       *)
(* slots (_FRAME_SLOTS: beal_packet_slots, what                              *)
(* BEAL_WIDTH_FAMILY_GOOD_STEP and beal_cal_state need of the slots); the    *)
(* prediction in the form of beal_cal_sweep_data_pred (_FRAME_PRED_SWEEP).   *)
(* Lemmas: BEAL_CAL_TREE_FRAME_SUM_UNIT_ROW, BEAL_CAL_TREE_FRAME_MAT_INV     *)
(* (the entries and the two products of rmatrix_inv for a matrix with unit   *)
(* determinant that is not normalized), BEAL_CAL_TREE_FRAME_KRON_MUL (the    *)
(* product of two Kronecker products at each pair of indices),               *)
(* BEAL_CAL_TREE_FRAME_KRON_EMB, BEAL_CAL_TREE_FRAME_SUM_SHIFT (the shift in *)
(* a sum of conditional terms), BEAL_CAL_TREE_FRAME_SUM_CROSS.               *)
(* Inputs: Beal/beal_calibration_sweep_definitions.ml (rebates; with it      *)
(* Beal/beal_packet.ml: slots, bands), the support file                      *)
(* Beal/beal_calibration_support_matrix.ml (the Kronecker product).          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 60 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_definitions.ml";;
needs "Beal/beal_calibration_support_matrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A frame: a matrix, increments in depth and log-scale, residual length     *)
(* certificates, and marker rebates. The tuple                               *)
(* (mat,h,scale,len,lo,rank,reb).                                            *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_tree_frame",
 `:(idx->idx->K)#(idx->real)#(idx->real)#((K->complex)->idx->real)#
   ((K->complex)->idx->idx->complex)#(idx->num)#(idx->beal_cal_rebate)`);;

let beal_cal_tree_frame_mat = new_definition
 `beal_cal_tree_frame_mat (x:beal_cal_tree_frame) = FST x`;;

let beal_cal_tree_frame_h = new_definition
 `beal_cal_tree_frame_h (x:beal_cal_tree_frame) = FST(SND x)`;;

(* Column log-scales (in the full frame, twice packet widths)                *)
let beal_cal_tree_frame_scale = new_definition
 `beal_cal_tree_frame_scale (x:beal_cal_tree_frame) = FST(SND(SND x))`;;

let beal_cal_tree_frame_len = new_definition
 `beal_cal_tree_frame_len (x:beal_cal_tree_frame) = FST(SND(SND(SND x)))`;;

let beal_cal_tree_frame_lo = new_definition
 `beal_cal_tree_frame_lo (x:beal_cal_tree_frame) =
    FST(SND(SND(SND(SND x))))`;;

let beal_cal_tree_frame_rank = new_definition
 `beal_cal_tree_frame_rank (x:beal_cal_tree_frame) =
    FST(SND(SND(SND(SND(SND x)))))`;;

let beal_cal_tree_frame_reb = new_definition
 `beal_cal_tree_frame_reb (x:beal_cal_tree_frame) =
    SND(SND(SND(SND(SND(SND x)))))`;;

(* The components of an explicit frame *)
let BEAL_CAL_TREE_FRAME_CLAUSES = prove
 (`!(M:idx->idx->K) h sc len lo rk reb.
        beal_cal_tree_frame_mat (M,h,sc,len,lo,rk,reb) = M /\
        beal_cal_tree_frame_h (M,h,sc,len,lo,rk,reb) = h /\
        beal_cal_tree_frame_scale (M,h,sc,len,lo,rk,reb) = sc /\
        beal_cal_tree_frame_len (M,h,sc,len,lo,rk,reb) = len /\
        beal_cal_tree_frame_lo (M,h,sc,len,lo,rk,reb) = lo /\
        beal_cal_tree_frame_rank (M,h,sc,len,lo,rk,reb) = rk /\
        beal_cal_tree_frame_reb (M,h,sc,len,lo,rk,reb) = reb`,
  REWRITE_TAC[beal_cal_tree_frame_mat; beal_cal_tree_frame_h;
              beal_cal_tree_frame_scale; beal_cal_tree_frame_len;
              beal_cal_tree_frame_lo; beal_cal_tree_frame_rank;
              beal_cal_tree_frame_reb]);;

(* x is a frame on (A,J): mat integral on A, reb j a rebate on A *)
let beal_cal_tree_frame = new_definition
 `beal_cal_tree_frame (k:K ring) (A:idx->bool) (J:idx->bool)
                      (x:beal_cal_tree_frame) <=>
    (!a b. a IN A /\ b IN A
           ==> beal_cal_tree_frame_mat x a b IN
               ring_carrier (ring_of_integers k)) /\
    (!j. j IN J ==> beal_cal_rebate k A (beal_cal_tree_frame_reb x j))`;;

(* The matrix of a frame is integral *)
let BEAL_CAL_TREE_FRAME_MAT_INTEGER = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame k A J x
        ==> (!a b. a IN A /\ b IN A
                   ==> beal_cal_tree_frame_mat x a b IN
                       ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[beal_cal_tree_frame]);;

(* The rebates of a frame are rebates on A *)
let BEAL_CAL_TREE_FRAME_REB = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame k A J x
        ==> (!j. j IN J ==> beal_cal_rebate k A (beal_cal_tree_frame_reb x j))`,
  ASM_SMT_TAC[beal_cal_tree_frame]);;

(* ------------------------------------------------------------------------- *)
(* Purely algebraic/archimedean certificate (a conjunction with one          *)
(* projection per conjunct).                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_frame_sound = new_definition
 `beal_cal_tree_frame_sound (k:K ring) (A:idx->bool) (J:idx->bool)
                            (x:beal_cal_tree_frame) <=>
    ring_unit (ring_of_integers k)
      (ring_det (ring_of_integers k) A (beal_cal_tree_frame_mat x)) /\
    (!sg a. sg IN complex_embeddings k /\ a IN A
            ==> beal_cal_tree_frame_lo x sg a a = Cx(&1)) /\
    (!sg a b. sg IN complex_embeddings k /\ a IN A /\ b IN A /\
              ~(beal_cal_tree_frame_lo x sg a b = Cx(&0))
              ==> a = b \/
                  beal_cal_tree_frame_rank x b < beal_cal_tree_frame_rank x a /\
                  beal_cal_tree_frame_h x a <= beal_cal_tree_frame_h x b) /\
    (!sg a. sg IN complex_embeddings k /\ a IN A
            ==> sum A
                  (\b. norm(vsum A
                              (\c. beal_cal_tree_frame_lo x sg a c *
                                   sg (beal_cal_tree_frame_mat x c b)))
                       pow 2 *
                       exp(&2 * beal_cal_tree_frame_scale x b)) <=
                exp(&2 * beal_cal_tree_frame_len x sg a)) /\
    (!sg. sg IN complex_embeddings k
          ==> sum A (\a. beal_cal_tree_frame_len x sg a) =
              sum A (\a. beal_cal_tree_frame_scale x a)) /\
    (!j. j IN J
         ==> beal_cal_rebate_valid k A (beal_cal_tree_frame_reb x j)
               (beal_cal_tree_frame_mat x) (beal_cal_tree_frame_h x))`;;

let BEAL_CAL_TREE_FRAME_SOUND_UNIT = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame_sound k A J x
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k) A (beal_cal_tree_frame_mat x))`,
  ASM_SMT_TAC[beal_cal_tree_frame_sound]);;

let BEAL_CAL_TREE_FRAME_SOUND_DIAG = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame_sound k A J x
        ==> (!sg a. sg IN complex_embeddings k /\ a IN A
                    ==> beal_cal_tree_frame_lo x sg a a = Cx(&1))`,
  ASM_SMT_TAC[beal_cal_tree_frame_sound]);;

let BEAL_CAL_TREE_FRAME_SOUND_TRI = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame_sound k A J x
        ==> (!sg a b. sg IN complex_embeddings k /\ a IN A /\ b IN A /\
                      ~(beal_cal_tree_frame_lo x sg a b = Cx(&0))
                      ==> a = b \/
                          beal_cal_tree_frame_rank x b <
                          beal_cal_tree_frame_rank x a /\
                          beal_cal_tree_frame_h x a <=
                          beal_cal_tree_frame_h x b)`,
  ASM_SMT_TAC[beal_cal_tree_frame_sound]);;

let BEAL_CAL_TREE_FRAME_SOUND_NORM_SQ = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame_sound k A J x
        ==> (!sg a. sg IN complex_embeddings k /\ a IN A
                    ==> sum A
                          (\b. norm(vsum A
                                      (\c. beal_cal_tree_frame_lo x sg a c *
                                           sg (beal_cal_tree_frame_mat x c b)))
                               pow 2 *
                               exp(&2 * beal_cal_tree_frame_scale x b)) <=
                        exp(&2 * beal_cal_tree_frame_len x sg a))`,
  ASM_SMT_TAC[beal_cal_tree_frame_sound]);;

let BEAL_CAL_TREE_FRAME_SOUND_TOTAL = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame_sound k A J x
        ==> (!sg. sg IN complex_embeddings k
                  ==> sum A (\a. beal_cal_tree_frame_len x sg a) =
                      sum A (\a. beal_cal_tree_frame_scale x a))`,
  ASM_SMT_TAC[beal_cal_tree_frame_sound]);;

let BEAL_CAL_TREE_FRAME_SOUND_REBATE = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame_sound k A J x
        ==> (!j. j IN J
                 ==> beal_cal_rebate_valid k A (beal_cal_tree_frame_reb x j)
                       (beal_cal_tree_frame_mat x) (beal_cal_tree_frame_h x))`,
  ASM_SMT_TAC[beal_cal_tree_frame_sound]);;

(* ------------------------------------------------------------------------- *)
(* The tensor step. A slot propagated through the other factor on a tensor   *)
(* step is witnessed by tensoring with the passive rebate, active            *)
(* everywhere.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The passive rebate of a frame for a slot *)
let beal_cal_tree_frame_passive = new_definition
 `beal_cal_tree_frame_passive (k:K ring) (A:idx->bool)
                              (x:beal_cal_tree_frame) (z:beal_packet_slot) =
    (z,
     A,
     beal_cal_tree_frame_h x,
     (\(a:idx) (b:idx). if a = b then ring_1 (ring_of_integers k)
                        else ring_0 (ring_of_integers k)),
     beal_cal_tree_frame_mat x,
     rmatrix_inv (ring_of_integers k) A (beal_cal_tree_frame_mat x))`;;

(* The tensor of two rebates (the slot is always the common slot) *)
let beal_cal_tree_frame_tensor_reb = new_definition
 `beal_cal_tree_frame_tensor_reb (k:K ring) (l:beal_cal_rebate)
                                 (r:beal_cal_rebate) =
    (beal_cal_rebate_slot l,
     ixprod (beal_cal_rebate_active l) (beal_cal_rebate_active r),
     (\a. beal_cal_rebate_f l (ixfst a) + beal_cal_rebate_f r (ixsnd a)),
     beal_cal_mat_kron (ring_of_integers k)
       (beal_cal_rebate_mat_f l) (beal_cal_rebate_mat_f r),
     beal_cal_mat_kron (ring_of_integers k)
       (beal_cal_rebate_mat_c l) (beal_cal_rebate_mat_c r),
     beal_cal_mat_kron (ring_of_integers k)
       (beal_cal_rebate_mat_d l) (beal_cal_rebate_mat_d r))`;;

(* Tensor step, retaining the slot labels from both factors                  *)
let beal_cal_tree_frame_tensor = new_definition
 `beal_cal_tree_frame_tensor (k:K ring) (A:idx->bool) (A':idx->bool)
                             (x:beal_cal_tree_frame) (y:beal_cal_tree_frame) =
    (beal_cal_mat_kron (ring_of_integers k)
       (beal_cal_tree_frame_mat x) (beal_cal_tree_frame_mat y),
     (\a. beal_cal_tree_frame_h x (ixfst a) +
          beal_cal_tree_frame_h y (ixsnd a)),
     (\a. beal_cal_tree_frame_scale x (ixfst a) +
          beal_cal_tree_frame_scale y (ixsnd a)),
     (\sg a. beal_cal_tree_frame_len x sg (ixfst a) +
             beal_cal_tree_frame_len y sg (ixsnd a)),
     (\sg. beal_cal_mat_kron complex_ring
             (beal_cal_tree_frame_lo x sg) (beal_cal_tree_frame_lo y sg)),
     (\a. beal_cal_tree_frame_rank x (ixfst a) +
          beal_cal_tree_frame_rank y (ixsnd a)),
     ixcase
       (\j. beal_cal_tree_frame_tensor_reb k
              (beal_cal_tree_frame_reb x j)
              (beal_cal_tree_frame_passive k A' y
                 (beal_cal_rebate_slot (beal_cal_tree_frame_reb x j))))
       (\j. beal_cal_tree_frame_tensor_reb k
              (beal_cal_tree_frame_passive k A x
                 (beal_cal_rebate_slot (beal_cal_tree_frame_reb y j)))
              (beal_cal_tree_frame_reb y j)))`;;

(* The components of the passive rebate *)
let BEAL_CAL_TREE_FRAME_PASSIVE_CLAUSES = prove
 (`!(k:K ring) A x z.
        beal_cal_rebate_slot (beal_cal_tree_frame_passive k A x z) = z /\
        beal_cal_rebate_active (beal_cal_tree_frame_passive k A x z) = A /\
        beal_cal_rebate_f (beal_cal_tree_frame_passive k A x z) =
        beal_cal_tree_frame_h x /\
        beal_cal_rebate_mat_f (beal_cal_tree_frame_passive k A x z) =
        (\a b. if a = b then ring_1 (ring_of_integers k)
               else ring_0 (ring_of_integers k)) /\
        beal_cal_rebate_mat_c (beal_cal_tree_frame_passive k A x z) =
        beal_cal_tree_frame_mat x /\
        beal_cal_rebate_mat_d (beal_cal_tree_frame_passive k A x z) =
        rmatrix_inv (ring_of_integers k) A (beal_cal_tree_frame_mat x)`,
  REWRITE_TAC[beal_cal_tree_frame_passive; BEAL_CAL_REBATE_CLAUSES]);;

(* The passive rebate is a rebate on A *)
let BEAL_CAL_TREE_FRAME_PASSIVE = prove
 (`!(k:K ring) A J x z.
        FINITE A /\ beal_cal_tree_frame k A J x /\ beal_packet_slot k z
        ==> beal_cal_rebate k A (beal_cal_tree_frame_passive k A x z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cal_tree_frame] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cal_rebate; BEAL_CAL_TREE_FRAME_PASSIVE_CLAUSES; SUBSET_REFL] THEN
  ASM_SMT_TAC[RMATRIX_INV_COMPONENT; RING_MUL; RING_INV; RING_DET; RING_COFACTOR; RING_0; RING_1]);;

(* The components of the tensor of two rebates *)
let BEAL_CAL_TREE_FRAME_TENSOR_REB_CLAUSES = prove
 (`!(k:K ring) l r.
        beal_cal_rebate_slot (beal_cal_tree_frame_tensor_reb k l r) =
        beal_cal_rebate_slot l /\
        beal_cal_rebate_active (beal_cal_tree_frame_tensor_reb k l r) =
        ixprod (beal_cal_rebate_active l) (beal_cal_rebate_active r) /\
        beal_cal_rebate_f (beal_cal_tree_frame_tensor_reb k l r) =
        (\a. beal_cal_rebate_f l (ixfst a) + beal_cal_rebate_f r (ixsnd a)) /\
        beal_cal_rebate_mat_f (beal_cal_tree_frame_tensor_reb k l r) =
        beal_cal_mat_kron (ring_of_integers k)
          (beal_cal_rebate_mat_f l) (beal_cal_rebate_mat_f r) /\
        beal_cal_rebate_mat_c (beal_cal_tree_frame_tensor_reb k l r) =
        beal_cal_mat_kron (ring_of_integers k)
          (beal_cal_rebate_mat_c l) (beal_cal_rebate_mat_c r) /\
        beal_cal_rebate_mat_d (beal_cal_tree_frame_tensor_reb k l r) =
        beal_cal_mat_kron (ring_of_integers k)
          (beal_cal_rebate_mat_d l) (beal_cal_rebate_mat_d r)`,
  REWRITE_TAC[beal_cal_tree_frame_tensor_reb; BEAL_CAL_REBATE_CLAUSES]);;

(* The tensor of rebates on A and A' is a rebate on ixprod A A' *)
let BEAL_CAL_TREE_FRAME_TENSOR_REB = prove
 (`!(k:K ring) A A' l r.
        beal_cal_rebate k A l /\ beal_cal_rebate k A' r
        ==> beal_cal_rebate k (ixprod A A')
                            (beal_cal_tree_frame_tensor_reb k l r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cal_rebate; BEAL_CAL_TREE_FRAME_TENSOR_REB_CLAUSES] THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IN_IXPROD; BEAL_CAL_MAT_KRON; RING_MUL]);;

(* The components of the tensor of two frames *)
let BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES = prove
 (`!(k:K ring) A A' x y.
        beal_cal_tree_frame_mat (beal_cal_tree_frame_tensor k A A' x y) =
        beal_cal_mat_kron (ring_of_integers k)
          (beal_cal_tree_frame_mat x) (beal_cal_tree_frame_mat y) /\
        beal_cal_tree_frame_h (beal_cal_tree_frame_tensor k A A' x y) =
        (\a. beal_cal_tree_frame_h x (ixfst a) +
             beal_cal_tree_frame_h y (ixsnd a)) /\
        beal_cal_tree_frame_scale (beal_cal_tree_frame_tensor k A A' x y) =
        (\a. beal_cal_tree_frame_scale x (ixfst a) +
             beal_cal_tree_frame_scale y (ixsnd a)) /\
        beal_cal_tree_frame_len (beal_cal_tree_frame_tensor k A A' x y) =
        (\sg a. beal_cal_tree_frame_len x sg (ixfst a) +
                beal_cal_tree_frame_len y sg (ixsnd a)) /\
        beal_cal_tree_frame_lo (beal_cal_tree_frame_tensor k A A' x y) =
        (\sg. beal_cal_mat_kron complex_ring
                (beal_cal_tree_frame_lo x sg) (beal_cal_tree_frame_lo y sg)) /\
        beal_cal_tree_frame_rank (beal_cal_tree_frame_tensor k A A' x y) =
        (\a. beal_cal_tree_frame_rank x (ixfst a) +
             beal_cal_tree_frame_rank y (ixsnd a)) /\
        (!j. beal_cal_tree_frame_reb (beal_cal_tree_frame_tensor k A A' x y)
                                     (ixinl j) =
             beal_cal_tree_frame_tensor_reb k
               (beal_cal_tree_frame_reb x j)
               (beal_cal_tree_frame_passive k A' y
                  (beal_cal_rebate_slot (beal_cal_tree_frame_reb x j)))) /\
        (!j. beal_cal_tree_frame_reb (beal_cal_tree_frame_tensor k A A' x y)
                                     (ixinr j) =
             beal_cal_tree_frame_tensor_reb k
               (beal_cal_tree_frame_passive k A x
                  (beal_cal_rebate_slot (beal_cal_tree_frame_reb y j)))
               (beal_cal_tree_frame_reb y j))`,
  REWRITE_TAC[beal_cal_tree_frame_tensor; BEAL_CAL_TREE_FRAME_CLAUSES;
              TR_BASIC_IXCASE]);;

(* The tensor of two frames is a frame on (ixprod A A', ixsum J J') *)
let BEAL_CAL_TREE_FRAME_TENSOR = prove
 (`!(k:K ring) A A' J J' x y.
        FINITE A /\ FINITE A' /\
        beal_cal_tree_frame k A J x /\ beal_cal_tree_frame k A' J' y
        ==> beal_cal_tree_frame k (ixprod A A') (ixsum J J')
                                (beal_cal_tree_frame_tensor k A A' x y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_tree_frame; BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES] THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; BEAL_CAL_MAT_KRON; RING_MUL; BEAL_CAL_TREE_FRAME_MAT_INTEGER;
    TR_BASIC_IN_IXSUM; BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES; BEAL_CAL_TREE_FRAME_TENSOR_REB;
    BEAL_CAL_TREE_FRAME_REB; BEAL_CAL_TREE_FRAME_PASSIVE; BEAL_CAL_REBATE_SLOT]);;

(* A row of the unit matrix against an integral vector *)
let BEAL_CAL_TREE_FRAME_SUM_UNIT_ROW = prove
 (`!(r:R ring) X (v:idx->R) i.
        i IN X /\ (!j. j IN X ==> v j IN ring_carrier r)
        ==> ring_sum r X
              (\j. ring_mul r (if i = j then ring_1 r else ring_0 r) (v j)) =
            v i`,
  MATCH_ACCEPT_TAC BEAL_CAL_RING_SUM_UNIT_ROW);;

(* The inverse rmatrix_inv of a matrix with unit determinant, on the index   *)
(* set (the matrix is a function on the index set, not normalized)           *)
let BEAL_CAL_TREE_FRAME_MAT_INV = prove
 (`!(r:R ring) (X:idx->bool) (M:idx->idx->R).
        FINITE X /\
        (!a b. a IN X /\ b IN X ==> M a b IN ring_carrier r) /\
        ring_unit r (ring_det r X M)
        ==> (!a b. a IN X /\ b IN X
                   ==> rmatrix_inv r X M a b IN ring_carrier r) /\
            (!a b. a IN X /\ b IN X
                   ==> ring_sum r X
                         (\c. ring_mul r (rmatrix_inv r X M a c) (M c b)) =
                       if a = b then ring_1 r else ring_0 r) /\
            (!a b. a IN X /\ b IN X
                   ==> ring_sum r X
                         (\c. ring_mul r (M a c) (rmatrix_inv r X M c b)) =
                       if a = b then ring_1 r else ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `M':idx->idx->R` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_CAL_MAT_NORMALIZE) THEN
  MP_TAC(ISPECL [`r:R ring`; `X:idx->bool`; `M':idx->idx->R`]
    RMATRIX_MUL_LINV) THEN
  MP_TAC(ISPECL [`r:R ring`; `X:idx->bool`; `M':idx->idx->R`]
    RMATRIX_MUL_RINV) THEN
  MP_TAC(ISPECL [`r:R ring`; `X:idx->bool`; `M:idx->idx->R`]
    RMATRIX_INV) THEN
  ASM_REWRITE_TAC[IN_RMATRIX] THEN STRIP_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [UNDISCH_TAC
     `rmatrix_mul r X X X (rmatrix_inv r X M) (M':idx->idx->R) =
      rmatrix_1 r X`;
    UNDISCH_TAC
     `rmatrix_mul r X X X (M':idx->idx->R) (rmatrix_inv r X M) =
      rmatrix_1 r X`] THEN
  DISCH_THEN(MP_TAC o C AP_THM `b:idx` o C AP_THM `a:idx`) THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT; RING_SUM_EQ]);;

let BEAL_CAL_TREE_FRAME_VALID_PASSIVE = prove
 (`!(k:K ring) A J x z.
        number_field k /\ FINITE A /\
        beal_cal_tree_frame k A J x /\ beal_cal_tree_frame_sound k A J x /\
        beal_packet_slot k z
        ==> beal_cal_rebate_valid k A (beal_cal_tree_frame_passive k A x z)
              (beal_cal_tree_frame_mat x) (beal_cal_tree_frame_h x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_rebate_valid; BEAL_CAL_TREE_FRAME_PASSIVE_CLAUSES] THEN
  ABBREV_TAC `M = beal_cal_tree_frame_mat (x:beal_cal_tree_frame)` THEN
  SUBGOAL_THEN
   `!a b. a IN A /\ b IN A
          ==> (M:idx->idx->K) a b IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_MAT_INTEGER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_SUM_UNIT_ROW];
    ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_SOUND_UNIT; BEAL_CAL_TREE_FRAME_MAT_INV]]);;

(* The product of two Kronecker products, at each pair of indices *)
let BEAL_CAL_TREE_FRAME_KRON_MUL = prove
 (`!(r:R ring) X Y (a:idx->idx->R) b a' b' p1 p2 q1 q2.
        FINITE X /\ FINITE Y /\
        (!c. c IN X ==> a p1 c IN ring_carrier r /\
                        a' c q1 IN ring_carrier r) /\
        (!c. c IN Y ==> b p2 c IN ring_carrier r /\
                        b' c q2 IN ring_carrier r)
        ==> ring_sum r (ixprod X Y)
              (\c. ring_mul r (beal_cal_mat_kron r a b (ixpair p1 p2) c)
                              (beal_cal_mat_kron r a' b' c (ixpair q1 q2))) =
            ring_mul r
              (ring_sum r X (\c. ring_mul r (a p1 c) (a' c q1)))
              (ring_sum r Y (\c. ring_mul r (b p2 c) (b' c q2)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    lhand o snd) THEN
  ASM_REWRITE_TAC[BEAL_CAL_MAT_KRON] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:R ring) X
      (\c. ring_mul r (ring_mul r ((a:idx->idx->R) p1 c) ((a':idx->idx->R) c q1))
             (ring_sum r Y
                (\d. ring_mul r ((b:idx->idx->R) p2 d) ((b':idx->idx->R) d q2))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(a:idx->idx->R) p1 c IN ring_carrier r /\
      (a':idx->idx->R) c q1 IN ring_carrier r /\
      (b:idx->idx->R) p2 d IN ring_carrier r /\
      (b':idx->idx->R) d q2 IN ring_carrier r`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`(b':idx->idx->R) d q2`,`w:R`) THEN
    SPEC_TAC(`(b:idx->idx->R) p2 d`,`z:R`) THEN
    SPEC_TAC(`(a':idx->idx->R) c q1`,`y:R`) THEN
    SPEC_TAC(`(a:idx->idx->R) p1 c`,`x:R`) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ASM_SMT_TAC[RING_SUM_RMUL; RING_MUL; RING_SUM]]);;

let BEAL_CAL_TREE_FRAME_VALID_TENSOR_REB = prove
 (`!(k:K ring) A A' J J' x y l r.
        number_field k /\ FINITE A /\ FINITE A' /\
        beal_cal_tree_frame k A J x /\ beal_cal_tree_frame k A' J' y /\
        beal_cal_rebate k A l /\ beal_cal_rebate k A' r /\
        beal_cal_rebate_valid k A l
          (beal_cal_tree_frame_mat x) (beal_cal_tree_frame_h x) /\
        beal_cal_rebate_valid k A' r
          (beal_cal_tree_frame_mat y) (beal_cal_tree_frame_h y)
        ==> beal_cal_rebate_valid k (ixprod A A')
              (beal_cal_tree_frame_tensor_reb k l r)
              (beal_cal_tree_frame_mat (beal_cal_tree_frame_tensor k A A' x y))
              (beal_cal_tree_frame_h (beal_cal_tree_frame_tensor k A A' x y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cal_tree_frame; beal_cal_rebate; beal_cal_rebate_valid] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `Mx = beal_cal_tree_frame_mat (x:beal_cal_tree_frame)` THEN
  ABBREV_TAC `My = beal_cal_tree_frame_mat (y:beal_cal_tree_frame)` THEN
  ASM_REWRITE_TAC[BEAL_CAL_TREE_FRAME_TENSOR_REB_CLAUSES;
    BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    TR_BASIC_FORALL_IN_IXPROD] THEN
  REWRITE_TAC[IMP_IMP; BEAL_CAL_MAT_KRON;
              TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_KRON_MUL];
    X_GEN_TAC `a1:idx` THEN DISCH_TAC THEN X_GEN_TAC `a2:idx` THEN
    DISCH_TAC THEN X_GEN_TAC `b1:idx` THEN DISCH_TAC THEN
    X_GEN_TAC `b2:idx` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:K ring)`; `A:idx->bool`; `A':idx->bool`;
      `beal_cal_rebate_mat_d (l:beal_cal_rebate)`;
      `beal_cal_rebate_mat_d (r:beal_cal_rebate)`;
      `beal_cal_rebate_mat_c (l:beal_cal_rebate)`;
      `beal_cal_rebate_mat_c (r:beal_cal_rebate)`;
      `a1:idx`; `a2:idx`; `b1:idx`; `b2:idx`]
     BEAL_CAL_TREE_FRAME_KRON_MUL) THEN
    ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1];
    ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO]]);;

(* The image under an embedding of a row of a Kronecker product of integral  *)
(* matrices against a row of a Kronecker product of complex matrices         *)
let BEAL_CAL_TREE_FRAME_KRON_EMB = prove
 (`!(k:K ring) sg A A' (lox:idx->idx->complex) loy Mx My a1 a2 b1 b2.
        sg IN complex_embeddings k /\ FINITE A /\ FINITE A' /\
        (!c d. c IN A /\ d IN A
               ==> Mx c d IN ring_carrier (ring_of_integers k)) /\
        (!c d. c IN A' /\ d IN A'
               ==> My c d IN ring_carrier (ring_of_integers k)) /\
        b1 IN A /\ b2 IN A'
        ==> vsum (ixprod A A')
              (\c. beal_cal_mat_kron complex_ring lox loy (ixpair a1 a2) c *
                   sg (beal_cal_mat_kron (ring_of_integers k) Mx My c
                         (ixpair b1 b2))) =
            vsum A (\c. lox a1 c * sg (Mx c b1)) *
            vsum A' (\c. loy a2 c * sg (My c b2))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_VSUM_IXPROD_LEMMA; BEAL_CAL_MAT_KRON; COMPLEX_RING_CLAUSES] THEN
  SUBGOAL_THEN `ring_homomorphism (k,complex_ring) (sg:K->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. c IN A /\ d IN A'
          ==> (sg:K->complex)
                (ring_mul (ring_of_integers k) ((Mx:idx->idx->K) c b1)
                          ((My:idx->idx->K) d b2)) =
              sg (Mx c b1) * sg (My d b2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_HOMOMORPHISM_MUL; COMPLEX_RING_CLAUSES;
     RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (A:idx->bool)
      (\c. ((lox:idx->idx->complex) a1 c *
            (sg:K->complex) ((Mx:idx->idx->K) c b1)) *
           vsum (A':idx->bool)
             (\d. (loy:idx->idx->complex) a2 d * sg ((My:idx->idx->K) d b2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL]]);;

let BEAL_CAL_TREE_FRAME_SOUND_TENSOR = prove
 (`!(k:K ring) A A' J J' x y.
        number_field k /\ FINITE A /\ FINITE A' /\
        beal_cal_tree_frame k A J x /\ beal_cal_tree_frame k A' J' y /\
        beal_cal_tree_frame_sound k A J x /\
        beal_cal_tree_frame_sound k A' J' y
        ==> beal_cal_tree_frame_sound k (ixprod A A') (ixsum J J')
              (beal_cal_tree_frame_tensor k A A' x y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN
   `(!a b. a IN A /\ b IN A
           ==> beal_cal_tree_frame_mat (x:beal_cal_tree_frame) a b IN
               ring_carrier (ring_of_integers (k:K ring))) /\
    (!a b. a IN A' /\ b IN A'
           ==> beal_cal_tree_frame_mat (y:beal_cal_tree_frame) a b IN
               ring_carrier (ring_of_integers (k:K ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_MAT_INTEGER]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [beal_cal_tree_frame_sound] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES; BEAL_CAL_MAT_KRON_DET; RING_UNIT_MUL;
     RING_UNIT_POW; BEAL_CAL_TREE_FRAME_SOUND_UNIT];
    ASM_SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
      BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES; BEAL_CAL_MAT_KRON; COMPLEX_RING_CLAUSES;
      BEAL_CAL_TREE_FRAME_SOUND_DIAG; COMPLEX_MUL_LID];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    REWRITE_TAC[BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES; BEAL_CAL_MAT_KRON;
                COMPLEX_RING_CLAUSES; TR_BASIC_IXPAIR; COMPLEX_ENTIRE;
                DE_MORGAN_THM] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_SOUND_TRI];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
      BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES] THEN
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `a1:idx` THEN DISCH_TAC THEN X_GEN_TAC `a2:idx` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_BASIC_IXPAIR] THEN
    ABBREV_TAC
     `pp = \b1. vsum (A:idx->bool)
                  (\c. beal_cal_tree_frame_lo (x:beal_cal_tree_frame) sg a1 c *
                       (sg:K->complex) (beal_cal_tree_frame_mat x c b1))` THEN
    ABBREV_TAC
     `qq = \b2. vsum (A':idx->bool)
                  (\c. beal_cal_tree_frame_lo (y:beal_cal_tree_frame) sg a2 c *
                       (sg:K->complex) (beal_cal_tree_frame_mat y c b2))` THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (A:idx->bool)
          (\b1. norm((pp:idx->complex) b1) pow 2 *
                exp(&2 * beal_cal_tree_frame_scale (x:beal_cal_tree_frame) b1)) *
      sum (A':idx->bool)
          (\b2. norm((qq:idx->complex) b2) pow 2 *
                exp(&2 * beal_cal_tree_frame_scale (y:beal_cal_tree_frame) b2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `b1:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `b2:idx` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_KRON_EMB] THEN
      ASM_SMT_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL; REAL_ADD_LDISTRIB; REAL_EXP_ADD];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN EXPAND_TAC "pp" THEN EXPAND_TAC "qq" THEN
    ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_SOUND_NORM_SQ; SUM_POS_LE; REAL_LE_MUL;
                 REAL_LE_POW_2; REAL_EXP_POS_LE];
    ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES; RH_PRICE_ARCH_SUM_IXPROD_LEMMA;
      TR_BASIC_IXPAIR; SUM_ADD; SUM_CONST; SUM_LMUL; BEAL_CAL_TREE_FRAME_SOUND_TOTAL];
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES;
      BEAL_CAL_TREE_FRAME_VALID_TENSOR_REB; BEAL_CAL_TREE_FRAME_REB; BEAL_CAL_REBATE_SLOT;
      BEAL_CAL_TREE_FRAME_PASSIVE; BEAL_CAL_TREE_FRAME_SOUND_REBATE;
      BEAL_CAL_TREE_FRAME_VALID_PASSIVE]]);;

(* ------------------------------------------------------------------------- *)
(* The marker slots on a packet (a multiset of slots: a multiplicity         *)
(* function).                                                                *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_frame_slots = new_definition
 `beal_cal_tree_frame_slots (J:idx->bool) (x:beal_cal_tree_frame) (a:idx) =
    \z. nsum J (\j. if a IN beal_cal_rebate_active
                               (beal_cal_tree_frame_reb x j) /\
                       z = beal_cal_rebate_slot (beal_cal_tree_frame_reb x j)
                    then 1 else 0)`;;

(* The slots of a frame are a multiset of slots *)
let BEAL_CAL_TREE_FRAME_SLOTS = prove
 (`!(k:K ring) A J x a.
        FINITE J /\ beal_cal_tree_frame k A J x
        ==> beal_packet_slots k (beal_cal_tree_frame_slots J x a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_packet_slots; beal_wp_multiset;
              beal_cal_tree_frame_slots] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\j. beal_cal_rebate_slot
                   (beal_cal_tree_frame_reb (x:beal_cal_tree_frame) j)) J` THEN
    ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; NSUM_EQ_0];
    ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_REB; BEAL_CAL_REBATE_SLOT; NSUM_EQ_0]]);;

let BEAL_CAL_TREE_FRAME_SLOTS_TENSOR = prove
 (`!(k:K ring) A A' J J' x y a.
        FINITE J /\ FINITE J' /\ a IN ixprod A A'
        ==> beal_cal_tree_frame_slots (ixsum J J')
              (beal_cal_tree_frame_tensor k A A' x y) a =
            (\z. beal_cal_tree_frame_slots J x (ixfst a) z +
                 beal_cal_tree_frame_slots J' y (ixsnd a) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:idx` (X_CHOOSE_THEN `a2:idx`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[beal_cal_tree_frame_slots; TR_BASIC_IXPAIR; FUN_EQ_THM] THEN
  X_GEN_TAC `z:beal_packet_slot` THEN REWRITE_TAC[ixsum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_UNION o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
    MESON_TAC[TR_BASIC_IXSUM_INJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_IMAGE; TR_BASIC_IXSUM_INJ; o_DEF; BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES;
    BEAL_CAL_TREE_FRAME_TENSOR_REB_CLAUSES; BEAL_CAL_TREE_FRAME_PASSIVE_CLAUSES;
    TR_BASIC_IXPAIR_IN_IXPROD]);;

let BEAL_CAL_TREE_FRAME_CARD_SLOTS = prove
 (`!J (x:beal_cal_tree_frame) a.
        FINITE J
        ==> nsum (:beal_packet_slot) (beal_cal_tree_frame_slots J x a) =
            nsum J (\j. if a IN beal_cal_rebate_active
                                  (beal_cal_tree_frame_reb x j)
                        then 1 else 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_tree_frame_slots] THEN
  ABBREV_TAC
   `S = IMAGE (\j. beal_cal_rebate_slot
                     (beal_cal_tree_frame_reb (x:beal_cal_tree_frame) j)) J` THEN
  SUBGOAL_THEN `FINITE (S:beal_packet_slot->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `nsum (S:beal_packet_slot->bool)
      (\z. nsum J (\j. if a IN beal_cal_rebate_active
                                 (beal_cal_tree_frame_reb (x:beal_cal_tree_frame) j) /\
                          z = beal_cal_rebate_slot (beal_cal_tree_frame_reb x j)
                       then 1 else 0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_SUPERSET; NSUM_EQ_0; IN_IMAGE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[NSUM_0; NSUM_DELTA; IN_IMAGE]);;

let BEAL_CAL_TREE_FRAME_CARD_SLOTS_LE = prove
 (`!J (x:beal_cal_tree_frame) a.
        FINITE J
        ==> nsum (:beal_packet_slot) (beal_cal_tree_frame_slots J x a) <=
            CARD J`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_CARD_SLOTS] THEN
  TRANS_TAC LE_TRANS `nsum (J:idx->bool) (\j. 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_TAC THEN COND_CASES_TAC THEN ARITH_TAC;
    ASM_SIMP_TAC[NSUM_CONST; MULT_CLAUSES; LE_REFL]]);;

let BEAL_CAL_TREE_FRAME_OF_MEM_SLOTS = prove
 (`!J (x:beal_cal_tree_frame) a z.
        ~(beal_cal_tree_frame_slots J x a z = 0)
        ==> ?j. j IN J /\
                z = beal_cal_rebate_slot (beal_cal_tree_frame_reb x j)`,
  ASM_SMT_TAC[beal_cal_tree_frame_slots; NSUM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The predicted cost of a row, the per-row effective length after active    *)
(* slot correction, the prediction.                                          *)
(* ------------------------------------------------------------------------- *)

(* The predicted cost of a row *)
let beal_cal_tree_frame_row = new_definition
 `beal_cal_tree_frame_row (k:K ring) (J:idx->bool) (x:beal_cal_tree_frame)
                          (top:real) (a:idx) =
    beal_cal_tree_frame_h x a *
    sum (complex_embeddings k) (\sg. beal_cal_tree_frame_len x sg a) +
    sum J (\j. if a IN beal_cal_rebate_active (beal_cal_tree_frame_reb x j)
               then &2 *
                    beal_band_len
                      (beal_packet_slot_band
                         (beal_cal_rebate_slot (beal_cal_tree_frame_reb x j))) *
                    (top - beal_cal_rebate_f (beal_cal_tree_frame_reb x j) a)
               else &0)`;;

(* Per-row effective length after active slot correction                     *)
let beal_cal_tree_frame_slope = new_definition
 `beal_cal_tree_frame_slope (k:K ring) (J:idx->bool) (x:beal_cal_tree_frame)
                            (a:idx) =
    sum (complex_embeddings k) (\sg. beal_cal_tree_frame_len x sg a) -
    sum J (\j. if a IN beal_cal_rebate_active (beal_cal_tree_frame_reb x j)
               then &2 *
                    beal_band_len
                      (beal_packet_slot_band
                         (beal_cal_rebate_slot (beal_cal_tree_frame_reb x j)))
               else &0)`;;

(* The prediction of a frame *)
let beal_cal_tree_frame_pred = new_definition
 `beal_cal_tree_frame_pred (k:K ring) (A:idx->bool) (J:idx->bool)
                           (x:beal_cal_tree_frame) (top:real) =
    sum A (\a. beal_cal_tree_frame_row k J x top a) / &(CARD A)`;;

(* The prediction of a frame is beal_cal_sweep_data_pred of the sweep data   *)
(* built from the frame (beal_cal_tree_run_data of                           *)
(* Beal/beal_calibration_tree_definitions.ml)                                *)
let BEAL_CAL_TREE_FRAME_PRED_SWEEP = prove
 (`!(k:K ring) A J x top (P:beal_packet) ss base.
        beal_cal_sweep_data_pred k A J
          (P,beal_cal_tree_frame_mat x,beal_cal_tree_frame_h x,top,ss,
           beal_cal_tree_frame_reb x,beal_cal_tree_frame_len x,
           beal_cal_tree_frame_lo x,beal_cal_tree_frame_rank x,base) =
        beal_cal_tree_frame_pred k A J x top`,
  REWRITE_TAC[beal_cal_sweep_data_pred; beal_cal_tree_frame_pred;
              beal_cal_tree_frame_row; BEAL_CAL_SWEEP_DATA_CLAUSES]);;

(* A sum of conditional terms c * l j * (top - (f j + h)): the shift h comes *)
(* out (both orders of the inner sum)                                        *)
let BEAL_CAL_TREE_FRAME_SUM_SHIFT = prove
 (`!(J:idx->bool) P (l:idx->real) (f:idx->real) c top h.
        FINITE J
        ==> sum J (\j. if P j then c * l j * (top - (f j + h)) else &0) =
            sum J (\j. if P j then c * l j * (top - f j) else &0) -
            sum J (\j. if P j then c * l j else &0) * h /\
            sum J (\j. if P j then c * l j * (top - (h + f j)) else &0) =
            sum J (\j. if P j then c * l j * (top - f j) else &0) -
            sum J (\j. if P j then c * l j else &0) * h`,
  ASM_SMT_TAC[SUM_RMUL; SUM_SUB; SUM_EQ]);;

let BEAL_CAL_TREE_FRAME_ROW_TENSOR = prove
 (`!(k:K ring) A A' J J' x y top a.
        number_field k /\ FINITE J /\ FINITE J' /\ a IN ixprod A A'
        ==> beal_cal_tree_frame_row k (ixsum J J')
              (beal_cal_tree_frame_tensor k A A' x y) top a =
            beal_cal_tree_frame_row k J x top (ixfst a) +
            beal_cal_tree_frame_row k J' y top (ixsnd a) +
            (beal_cal_tree_frame_slope k J x (ixfst a) *
             beal_cal_tree_frame_h y (ixsnd a) +
             beal_cal_tree_frame_h x (ixfst a) *
             beal_cal_tree_frame_slope k J' y (ixsnd a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:idx` (X_CHOOSE_THEN `a2:idx`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ASM_SIMP_TAC[beal_cal_tree_frame_row; beal_cal_tree_frame_slope;
    CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA] THEN
  REWRITE_TAC[BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES;
              BEAL_CAL_TREE_FRAME_TENSOR_REB_CLAUSES;
              BEAL_CAL_TREE_FRAME_PASSIVE_CLAUSES; TR_BASIC_IXPAIR;
              TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_SIMP_TAC[SUM_ADD; BEAL_CAL_TREE_FRAME_SUM_SHIFT] THEN
  CONV_TAC(ONCE_DEPTH_CONV(ALPHA_CONV `j:idx`)) THEN CONV_TAC REAL_RING);;

(* A double sum of a row-plus-column expression with two cross products *)
let BEAL_CAL_TREE_FRAME_SUM_CROSS = prove
 (`!A A' (r1:idx->real) (r2:idx->real) s1 h2 h1 s2.
        FINITE A /\ FINITE A'
        ==> sum A (\a1. sum A' (\a2. r1 a1 + r2 a2 +
                                     (s1 a1 * h2 a2 + h1 a1 * s2 a2))) =
            &(CARD A') * sum A r1 + &(CARD A) * sum A' r2 +
            sum A s1 * sum A' h2 + sum A h1 * sum A' s2`,
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_LMUL; SUM_RMUL]);;

let BEAL_CAL_TREE_FRAME_PRED_TENSOR = prove
 (`!(k:K ring) A A' J J' x y top.
        number_field k /\ FINITE A /\ ~(A = {}) /\ FINITE A' /\
        FINITE J /\ FINITE J'
        ==> &(CARD A') *
            (beal_cal_tree_frame_pred k (ixprod A A') (ixsum J J')
               (beal_cal_tree_frame_tensor k A A' x y) top -
             beal_cal_tree_frame_pred k A J x top) =
            sum A' (\i. beal_cal_tree_frame_row k J' y top i) +
            sum A (\a. beal_cal_tree_frame_slope k J x a) / &(CARD A) *
            sum A' (\i. beal_cal_tree_frame_h y i) +
            sum A (\a. beal_cal_tree_frame_h x a) / &(CARD A) *
            sum A' (\i. beal_cal_tree_frame_slope k J' y i)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `A':idx->bool = {}` THENL
   [ASM_REWRITE_TAC[CARD_CLAUSES; SUM_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cal_tree_frame_pred; TR_BASIC_CARD_IXPROD; RH_PRICE_ARCH_SUM_IXPROD_LEMMA] THEN
  SUBGOAL_THEN
   `sum (A:idx->bool)
      (\a1. sum (A':idx->bool)
              (\a2. beal_cal_tree_frame_row (k:K ring) (ixsum J J')
                      (beal_cal_tree_frame_tensor k A A' x y) top
                      (ixpair a1 a2))) =
    sum A
      (\a1. sum A'
              (\a2. (\a. beal_cal_tree_frame_row k J x top a) a1 +
                    (\a. beal_cal_tree_frame_row k J' y top a) a2 +
                    ((\a. beal_cal_tree_frame_slope k J x a) a1 *
                     (\a. beal_cal_tree_frame_h y a) a2 +
                     (\a. beal_cal_tree_frame_h x a) a1 *
                     (\a. beal_cal_tree_frame_slope k J' y a) a2)))`
  MP_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; BEAL_CAL_TREE_FRAME_ROW_TENSOR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_SUM_CROSS] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `~(&(CARD (A:idx->bool)) = &0) /\ ~(&(CARD (A':idx->bool)) = &0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV(ALPHA_CONV `a:idx`)) THEN
  CONV_TAC REAL_FIELD);;

let BEAL_CAL_TREE_FRAME_ACTIVE_CONST = prove
 (`!J (x:beal_cal_tree_frame) a c.
        FINITE J
        ==> sum J (\j. if a IN beal_cal_rebate_active
                                 (beal_cal_tree_frame_reb x j)
                       then c else &0) =
            c * &(nsum (:beal_packet_slot) (beal_cal_tree_frame_slots J x a))`,
  ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_CARD_SLOTS; REAL_OF_NUM_SUM; SUM_LMUL; SUM_EQ]);;

let BEAL_CAL_TREE_FRAME_MEAN_SLOPE = prove
 (`!(k:K ring) A J x B.
        number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_tree_frame k A J x /\ beal_cal_tree_frame_sound k A J x /\
        (!j. j IN J
             ==> beal_band_len
                   (beal_packet_slot_band
                      (beal_cal_rebate_slot (beal_cal_tree_frame_reb x j))) = B)
        ==> sum A (\a. beal_cal_tree_frame_slope k J x a) / &(CARD A) =
            &(extension_degree (subfield_generated k {},k) I) *
            (sum A (\a. beal_cal_tree_frame_scale x a) / &(CARD A)) -
            &2 * B *
            (sum A (\a. &(nsum (:beal_packet_slot)
                               (beal_cal_tree_frame_slots J x a))) /
             &(CARD A))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cal_tree_frame_slope] THEN
  SUBGOAL_THEN
   `!a. sum J
         (\j. if a IN beal_cal_rebate_active
                        (beal_cal_tree_frame_reb (x:beal_cal_tree_frame) j)
              then &2 *
                   beal_band_len
                     (beal_packet_slot_band
                        (beal_cal_rebate_slot (beal_cal_tree_frame_reb x j)))
              else &0) =
        (&2 * B) *
        &(nsum (:beal_packet_slot) (beal_cal_tree_frame_slots J x a))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_ACTIVE_CONST; SUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_SUB; SUM_LMUL] THEN
  SUBGOAL_THEN
   `sum A (\a. sum (complex_embeddings (k:K ring))
                   (\sg. beal_cal_tree_frame_len (x:beal_cal_tree_frame) sg a)) =
    &(extension_degree (subfield_generated k {},k) I) *
    sum A (\a. beal_cal_tree_frame_scale x a)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[SUM_EQ; BEAL_CAL_TREE_FRAME_SOUND_TOTAL; SUM_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_SUB_RDISTRIB] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The erased frame: delete all marker slots. It is the frame x itself on    *)
(* the index set J = {}.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_FRAME_SLOTS_ERASE = prove
 (`!(x:beal_cal_tree_frame) a. beal_cal_tree_frame_slots {} x a = (\z. 0)`,
  REWRITE_TAC[beal_cal_tree_frame_slots; NSUM_CLAUSES]);;

let BEAL_CAL_TREE_FRAME_SOUND_ERASE = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame_sound k A J x
        ==> beal_cal_tree_frame_sound k A {} x`,
  SIMP_TAC[beal_cal_tree_frame_sound; NOT_IN_EMPTY]);;

(* A frame on (A,J) is a frame on (A,{}) *)
let BEAL_CAL_TREE_FRAME_ERASE = prove
 (`!(k:K ring) A J x.
        beal_cal_tree_frame k A J x ==> beal_cal_tree_frame k A {} x`,
  SIMP_TAC[beal_cal_tree_frame; NOT_IN_EMPTY]);;

let BEAL_CAL_TREE_FRAME_PRED_ERASE = prove
 (`!(k:K ring) A J x top B H.
        number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_tree_frame k A J x /\ &0 <= B /\
        (!j. j IN J
             ==> beal_band_len
                   (beal_packet_slot_band
                      (beal_cal_rebate_slot (beal_cal_tree_frame_reb x j))) = B) /\
        (!j a. j IN J /\ a IN A
               ==> beal_cal_rebate_f (beal_cal_tree_frame_reb x j) a <= H)
        ==> beal_cal_tree_frame_pred k A {} x top <=
            beal_cal_tree_frame_pred k A J x top -
            &2 * B * (top - H) *
            (sum A (\a. &(nsum (:beal_packet_slot)
                               (beal_cal_tree_frame_slots J x a))) /
             &(CARD A))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_tree_frame_pred; beal_cal_tree_frame_row;
              SUM_CLAUSES; REAL_ADD_RID] THEN
  ASM_SIMP_TAC[SUM_ADD] THEN
  MATCH_MP_TAC(prove
   (`!n B top H S R X.
        &0 <= n /\ (&2 * B * (top - H)) * S <= R
        ==> X / n <= (X + R) / n - &2 * B * (top - H) * S / n`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R - (&2 * B * (top - H)) * S`; `n:real`] REAL_LE_DIV) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; REAL_SUB_RDISTRIB] THEN
    REAL_ARITH_TAC)) THEN
  ASM_SMT_TAC[SUM_LMUL; SUM_LE; BEAL_CAL_TREE_FRAME_ACTIVE_CONST; REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The scalar frame, to start the process (on the index sets A = {ixunit},   *)
(* J = {}).                                                                  *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_frame_root = new_definition
 `beal_cal_tree_frame_root (k:K ring) (H:real) (w:real) =
    ((\(a:idx) (b:idx). if a = b then ring_1 (ring_of_integers k)
                        else ring_0 (ring_of_integers k)),
     (\a:idx. H),
     (\a:idx. w),
     (\(sg:K->complex) (a:idx). w),
     (\(sg:K->complex) (a:idx) (b:idx). if a = b then Cx(&1) else Cx(&0)),
     (\a:idx. 0),
     (\j:idx. (ARB:beal_cal_rebate)))`;;

(* The components of the scalar frame *)
let BEAL_CAL_TREE_FRAME_ROOT_CLAUSES = prove
 (`!(k:K ring) H w.
        beal_cal_tree_frame_mat (beal_cal_tree_frame_root k H w) =
        (\a b. if a = b then ring_1 (ring_of_integers k)
               else ring_0 (ring_of_integers k)) /\
        beal_cal_tree_frame_h (beal_cal_tree_frame_root k H w) = (\a. H) /\
        beal_cal_tree_frame_scale (beal_cal_tree_frame_root k H w) = (\a. w) /\
        beal_cal_tree_frame_len (beal_cal_tree_frame_root k H w) =
        (\sg a. w) /\
        beal_cal_tree_frame_lo (beal_cal_tree_frame_root k H w) =
        (\sg a b. if a = b then Cx(&1) else Cx(&0)) /\
        beal_cal_tree_frame_rank (beal_cal_tree_frame_root k H w) = (\a. 0)`,
  REWRITE_TAC[beal_cal_tree_frame_root; BEAL_CAL_TREE_FRAME_CLAUSES]);;

(* The scalar frame is a frame on (A,{}) *)
let BEAL_CAL_TREE_FRAME_ROOT = prove
 (`!(k:K ring) A H w.
        beal_cal_tree_frame k A {} (beal_cal_tree_frame_root k H w)`,
  ASM_SMT_TAC[beal_cal_tree_frame; BEAL_CAL_TREE_FRAME_ROOT_CLAUSES; RING_0; RING_1]);;

let BEAL_CAL_TREE_FRAME_SOUND_ROOT = prove
 (`!(k:K ring) H w.
        number_field k
        ==> beal_cal_tree_frame_sound k {ixunit} {}
              (beal_cal_tree_frame_root k H w)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_tree_frame_sound; BEAL_CAL_TREE_FRAME_ROOT_CLAUSES; NOT_IN_EMPTY; IN_SING] THEN
  SIMP_TAC[RING_DET_I; FINITE_SING; RING_UNIT_1] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1; SUM_SING; VSUM_SING; RING_OF_INTEGERS; COMPLEX_RING_CLAUSES;
    COMPLEX_MUL_LID; COMPLEX_NORM_CX]);;

let BEAL_CAL_TREE_FRAME_PRED_ROOT = prove
 (`!(k:K ring) top H w.
        number_field k
        ==> beal_cal_tree_frame_pred k {ixunit} {}
              (beal_cal_tree_frame_root k H w) top =
            H * (&(extension_degree (subfield_generated k {},k) I) * w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_SIMP_TAC[HAS_SIZE; beal_cal_tree_frame_pred; beal_cal_tree_frame_row;
    BEAL_CAL_TREE_FRAME_ROOT_CLAUSES; SUM_SING; SUM_CLAUSES; CARD_SING; REAL_DIV_1; REAL_ADD_RID;
    SUM_CONST]);;

type_invention_error := false;;
