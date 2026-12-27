(* ========================================================================= *)
(* The two sides of an exchange and the transposition identity. A simple     *)
(* mask with one tap and rows indexed by Y turns into one row, taps indexed  *)
(* by Y and an exponential phase in the weight; the coefficients agree up    *)
(* to legwise diagonal maps (the multiplier), and the scores differ by       *)
(* explicit intercept terms.                                                 *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_press.ml,                                   *)
(* RH/rh_pressure_exchange_transpose.ml, RH/rh_pressure_tag_local.ml,        *)
(* RH/rh_pressure_exchange_coeff.ml, RH/rh_pressure_tag_phase.ml).           *)
(*  - The mask side is rh_bose_mask_side r TT a Ys rw z (rows                *)
(*    ixsum (rh_bose_x TT) Ys with the row pairs rw, taps                    *)
(*    ixsum (rh_bose_i TT) {ixunit}); the phase side is                      *)
(*    rh_bose_phase_side r TT b Ys s (rows ixsum (rh_bose_x TT) {ixunit},    *)
(*    taps ixsum (rh_bose_i TT) Ys). The index set Y is a set Ys of idx,     *)
(*    and the sum over Y is ring_sum over Ys.                                *)
(*  - The phase weight is rh_local_data_phase_weight r k Ls Xs D n z w       *)
(*    (labels Ls, rows Xs; a weight on the rows ixsum Xs {ixunit}).          *)
(*  - The marked coefficient, the row factor and the multiplier are          *)
(*    rh_local_data_marked_coeff k D n j, rh_local_data_row_factor k D n j   *)
(*    and rh_local_data_multiplier k D n Ys d (the field k:B ring is         *)
(*    explicit; the inverse is ring_inv k).                                  *)
(*  - The arrays of the two sides are                                        *)
(*    rh_local_data_mask_array r k D TT t a Ys rw z w and                    *)
(*    rh_local_data_phase_array r k D TT t n b Ys s z w (graded arrays of    *)
(*    the systems mapped along the ring map of D).                           *)
(*  - The degrees of the two arrays are rh_graded_split_symm with the row    *)
(*    and tap sets (RH/rh_pressure_exchange_transpose.ml), of                *)
(*    (d,(jy,(\u. j0))) on the mask side and of (d,((\u. j0),jy)) on the     *)
(*    phase side, where jy vanishes off Ys; the swap is                      *)
(*    rh_pressure_exchange_swap (rh_bose_x TT) Ys (rh_bose_i TT) {ixunit}.   *)
(*  - That the map of a pricing is the ring map of D is equality of the maps *)
(*    on the carrier of r. The typing is explicit: ring_char k = 0, prime p  *)
(*    and rh_local_data_valid r k p D.                                       *)
(*  - The lemmas RH_LOCAL_DATA_SIDES_... are internal (among them the        *)
(*    coefficient formulas of the two arrays, RH_LOCAL_DATA_SIDES_MASK_COEFF *)
(*    and _PHASE_COEFF).                                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_press.ml";;
needs "RH/rh_pressure_exchange_transpose.ml";;
needs "RH/rh_pressure_tag_local.ml";;
needs "Tensor/rh_price_view_pure.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_pressure_bose_split.ml";;
needs "RH/rh_pressure_exchange_coeff.ml";;
needs "RH/rh_pressure_tag_phase.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The two sides.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_bose_mask_side = new_definition
 `rh_bose_mask_side (r:A ring) (TT:(A)rh_bose) (a:real^(2,1)finite_sum)
                    (Ys:idx->bool) (rw:idx->real^(2,1)finite_sum)
                    (z:idx->(idx->num)->A) =
    rh_bose_add_tap (rh_bose_add_rows r TT Ys rw) a
      (ring_sub (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
         (rh_signal_rename r (rh_bose_l TT) ixinl z)
         (ring_sum (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
            Ys (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))`;;

let rh_bose_phase_side = new_definition
 `rh_bose_phase_side (r:A ring) (TT:(A)rh_bose) (b:real^(2,1)finite_sum)
                     (Ys:idx->bool) (s:idx->real^(2,1)finite_sum) =
    rh_bose_add_taps (rh_bose_add_rows r TT {ixunit} (\u. b)) Ys s
      (\y. rh_signal_var r (rh_bose_l TT) (ixinr ixunit))`;;

let rh_local_data_phase_weight = new_definition
 `rh_local_data_phase_weight (r:A ring) (k:B ring) (Ls:idx->bool)
     (Xs:idx->bool) (D:(A,B)rh_local_data) (n:num) (z:idx->(idx->num)->A)
     (w:idx->(idx->num)->B) =
    ring_mul (rh_bose_weight_ring k Ls (ixsum Xs {ixunit}))
      (rh_bose_weight_rename k Ls ixinl w)
      (rh_local_data_phase k Ls D n
         (ring_mul (rh_signal_ring r Ls (ixsum Xs {ixunit}))
            (rh_signal_rename r Ls ixinl z)
            (rh_signal_var r Ls (ixinr ixunit))))`;;

(* ------------------------------------------------------------------------- *)
(* Diagonal maps.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_marked_coeff = new_definition
 `rh_local_data_marked_coeff (k:B ring) (D:(A,B)rh_local_data) (n:num)
                             (j:num) =
    ring_mul k (rh_local_data_coeff k D j)
               (ring_pow k (ring_pow k (rh_local_data_s D) n) j)`;;

let rh_local_data_row_factor = new_definition
 `rh_local_data_row_factor (k:B ring) (D:(A,B)rh_local_data) (n:num)
                           (j:num) =
    ring_mul k (ring_pow k (ring_neg k (ring_1 k)) j)
               (rh_local_data_marked_coeff k D n j)`;;

let rh_local_data_multiplier = new_definition
 `rh_local_data_multiplier (k:B ring) (D:(A,B)rh_local_data) (n:num)
                           (Ys:idx->bool) (d:(idx->num)#(idx->num)) =
    ring_mul k
      (ring_product k Ys (\y. rh_local_data_row_factor k D n (SND d (ixinr y))))
      (ring_inv k (rh_local_data_marked_coeff k D n (FST d (ixinr ixunit))))`;;

let RH_LOCAL_DATA_MULTIPLIER_BLOCK = prove
 (`!(k:B ring) (D:(A,B)rh_local_data) n Xs Is Ys d j0 jy.
        FINITE Ys /\ d IN rh_graded_degs Xs Is /\
        (!y. ~(y IN Ys) ==> jy y = 0)
        ==> rh_local_data_multiplier k D n Ys
              (rh_graded_split_symm Xs {ixunit} Is Ys (d,((\u. j0),jy))) =
            ring_mul k
              (ring_product k Ys (\y. rh_local_data_row_factor k D n (jy y)))
              (ring_inv k (rh_local_data_marked_coeff k D n j0))`,
  ASM_SIMP_TAC[rh_local_data_multiplier; rh_graded_split_symm; TR_BASIC_IXINL_IN_IXSUM; IN_SING;
    TR_BASIC_IXCASE]);;

let RH_LOCAL_DATA_SIDES_COEFF_IN = prove
 (`!(r:A ring) (k:B ring) p D j.
        rh_local_data_valid r k p D ==> rh_local_data_coeff k D j IN ring_carrier k`,
  ASM_SMT_TAC[rh_local_data_valid; rh_local_data_coeff; RING_DIV; RING_POW; RING_OF_NUM]);;

let RH_LOCAL_DATA_SIDES_MARKED_IN = prove
 (`!(r:A ring) (k:B ring) p D n j.
        rh_local_data_valid r k p D
        ==> rh_local_data_marked_coeff k D n j IN ring_carrier k /\
            rh_local_data_row_factor k D n j IN ring_carrier k`,
  ASM_SMT_TAC[rh_local_data_valid; rh_local_data_marked_coeff; rh_local_data_row_factor;
    rh_local_data_coeff; RING_MUL; RING_POW; RING_NEG; RING_1; RING_DIV; RING_OF_NUM]);;

let RH_LOCAL_DATA_SIDES_DECODE_REL = prove
 (`!(a:(B)rh_graded) s c1 c2.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        rh_view_rel (rh_graded_degree_view a) s c1 c2
        ==> rh_graded_deg_rel a s (rh_graded_decode a c1) (rh_graded_decode a c2)`,
  ASM_SMT_TAC[RH_VIEW_REL_IN; RH_GRADED_DEGREE_VIEW_REL; IN_IMAGE; RH_GRADED_PRES_DECODE_CODE]);;


let RH_LOCAL_DATA_SIDES_PURE_ROW = prove
 (`!(k:B ring) (a:(B)rh_graded) x0 (ff:num->B).
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        x0 IN rh_graded_x a /\ (!n. ff n IN ring_carrier k)
        ==> rh_view_pure k (rh_graded_degree_view a)
              (\c. ff (FST (rh_graded_decode a c) x0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
  EXISTS_TAC `rh_graded_row (a:(B)rh_graded) x0` THEN ASM_SMT_TAC[rh_view_has;
    RH_LOCAL_DATA_SIDES_DECODE_REL; rh_graded_deg_rel]);;


let RH_LOCAL_DATA_SIDES_PURE_TAP = prove
 (`!(k:B ring) (a:(B)rh_graded) i0 (ff:num->B).
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        i0 IN rh_graded_i a /\ (!n. ff n IN ring_carrier k)
        ==> rh_view_pure k (rh_graded_degree_view a)
              (\c. ff (SND (rh_graded_decode a c) i0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
  EXISTS_TAC `rh_graded_tap (a:(B)rh_graded) i0` THEN ASM_SMT_TAC[rh_view_has;
    RH_LOCAL_DATA_SIDES_DECODE_REL; rh_graded_deg_rel]);;

let RH_LOCAL_DATA_PURE_MULTIPLIER = prove
 (`!(r:A ring) (k:B ring) p D n Xs Is Ys (a:(B)rh_graded).
        field k /\ rh_local_data_valid r k p D /\
        FINITE Xs /\ FINITE Is /\ FINITE Ys /\
        rh_graded_x a = ixsum Xs {ixunit} /\ rh_graded_i a = ixsum Is Ys
        ==> rh_view_pure k (rh_graded_degree_view a)
              (\c. rh_local_data_multiplier k D n Ys (rh_graded_decode a c))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_local_data_multiplier] THEN
  MATCH_MP_TAC RH_VIEW_PURE_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_PURE_PROD; RH_LOCAL_DATA_SIDES_PURE_TAP; TR_BASIC_IXINL_IN_IXSUM;
      RH_LOCAL_DATA_SIDES_MARKED_IN; TR_BASIC_FINITE_IXSUM; FINITE_SING];
    MP_TAC(BETA_RULE(ISPECL
     [`k:B ring`; `a:(B)rh_graded`; `ixinr ixunit`;
      `\j. ring_inv (k:B ring) (rh_local_data_marked_coeff k (D:(A,B)rh_local_data) n j)`]
     RH_LOCAL_DATA_SIDES_PURE_ROW)) THEN
    ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_LOCAL_DATA_SIDES_MARKED_IN; RING_INV;
      TR_BASIC_FINITE_IXSUM; FINITE_SING]]);;

let RH_LOCAL_DATA_MARKED_COEFF_NE_ZERO = prove
 (`!(r:A ring) (k:B ring) p D n j.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D
        ==> ~(rh_local_data_marked_coeff k D n j = ring_0 k)`,
  ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; rh_local_data_valid; rh_local_data_marked_coeff;
    INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RH_LOCAL_DATA_SIDES_COEFF_IN;
    RH_LOCAL_DATA_COEFF_NE_ZERO; RH_LOCAL_DATA_S_NE_ZERO]);;

let RH_LOCAL_DATA_ROW_FACTOR_NE_ZERO = prove
 (`!(r:A ring) (k:B ring) p D n j.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D
        ==> ~(rh_local_data_row_factor k D n j = ring_0 k)`,
  ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; rh_local_data_row_factor; INTEGRAL_DOMAIN_MUL_EQ_0;
    INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_NEG; RING_1; RH_LOCAL_DATA_SIDES_MARKED_IN;
    RING_NEG_EQ_0; FIELD_NONTRIVIAL; RH_LOCAL_DATA_MARKED_COEFF_NE_ZERO]);;

let RH_LOCAL_DATA_MULTIPLIER_NE_ZERO = prove
 (`!(r:A ring) (k:B ring) p D n Ys d.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        FINITE Ys
        ==> ~(rh_local_data_multiplier k D n Ys d = ring_0 k)`,
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; rh_local_data_multiplier; INTEGRAL_DOMAIN_MUL_EQ_0;
    RING_PRODUCT; RING_INV; RH_LOCAL_DATA_SIDES_MARKED_IN; INTEGRAL_DOMAIN_PRODUCT_EQ_0;
    FIELD_INV_EQ_0; RH_LOCAL_DATA_ROW_FACTOR_NE_ZERO;
    RH_LOCAL_DATA_MARKED_COEFF_NE_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Comparing arrays.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_mask_array = new_definition
 `rh_local_data_mask_array (r:A ring) (k:B ring) (D:(A,B)rh_local_data)
     (TT:(A)rh_bose) (t:real) (a:real^(2,1)finite_sum) (Ys:idx->bool)
     (rw:idx->real^(2,1)finite_sum) (z:idx->(idx->num)->A)
     (w:idx->(idx->num)->B) =
    rh_bose_graded k
      (rh_bose_map (rh_bose_mask_side r TT a Ys rw z) (rh_local_data_phi D)) t
      (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)`;;

let rh_local_data_phase_array = new_definition
 `rh_local_data_phase_array (r:A ring) (k:B ring) (D:(A,B)rh_local_data)
     (TT:(A)rh_bose) (t:real) (n:num) (b:real^(2,1)finite_sum) (Ys:idx->bool)
     (s:idx->real^(2,1)finite_sum) (z:idx->(idx->num)->A)
     (w:idx->(idx->num)->B) =
    rh_bose_graded k
      (rh_bose_map (rh_bose_phase_side r TT b Ys s) (rh_local_data_phi D)) t
      (rh_local_data_phase_weight r k (rh_bose_l TT) (rh_bose_x TT) D n z w)`;;


let RH_LOCAL_DATA_SIDES_MASK_VALID = prove
 (`!(r:A ring) TT a Ys rw z.
        rh_bose r TT /\ z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose r (rh_bose_mask_side r TT a Ys rw z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_mask_side] THEN
  MATCH_MP_TAC RH_BOSE_ADD_TAP THEN ASM_SIMP_TAC[RH_BOSE_ADD_ROWS] THEN
  REWRITE_TAC[rh_bose_signals; rh_bose_add_rows; rh_bose_l; rh_bose_label;
              rh_bose_x] THEN REWRITE_TAC[GSYM rh_bose_l] THEN
  MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_SUM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;


let RH_LOCAL_DATA_SIDES_PHASE_VALID = prove
 (`!(r:A ring) TT b Ys s.
        rh_bose r TT /\ FINITE Ys
        ==> rh_bose r (rh_bose_phase_side r TT b Ys s)`,
  ASM_SMT_TAC[rh_bose_phase_side; RH_BOSE_ADD_TAPS; RH_BOSE_ADD_ROWS; rh_bose_signals;
    rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x; RH_SIGNAL_VAR;
      TR_BASIC_IXINL_IN_IXSUM]);;

let RH_LOCAL_DATA_PRESS_MASK_SIDE = prove
 (`!(r:A ring) (k:B ring) D TT pr t a Ys rw z w.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Ys /\ z IN ring_carrier (rh_bose_signals r TT) /\
        (!x. x IN ring_carrier r ==> rh_pricing_map pr x = rh_local_data_phi D x)
        ==> rh_bose_press k (rh_bose_mask_side r TT a Ys rw z) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_graded_pressure k (rh_local_data_mask_array r k D TT t a Ys rw z w)
              (rh_pricing_price pr)`,
  ASM_SMT_TAC[rh_bose_press; rh_local_data_mask_array; RH_LOCAL_DATA_SIDES_MAP_CONGR;
    RH_LOCAL_DATA_SIDES_MASK_VALID]);;

let RH_LOCAL_DATA_PRESS_PHASE_SIDE = prove
 (`!(r:A ring) (k:B ring) D TT pr t n b Ys s z w.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Ys /\
        (!x. x IN ring_carrier r ==> rh_pricing_map pr x = rh_local_data_phi D x)
        ==> rh_bose_press k (rh_bose_phase_side r TT b Ys s) pr t
              (rh_local_data_phase_weight r k (rh_bose_l TT) (rh_bose_x TT) D n
                 z w) =
            rh_graded_pressure k
              (rh_local_data_phase_array r k D TT t n b Ys s z w)
              (rh_pricing_price pr)`,
  ASM_SMT_TAC[rh_bose_press; rh_local_data_phase_array; RH_LOCAL_DATA_SIDES_MAP_CONGR;
    RH_LOCAL_DATA_SIDES_PHASE_VALID]);;

let RH_LOCAL_DATA_SIDES_SCORE_MAP = prove
 (`!(TT:(A)rh_bose) (h:A->B) t.
        rh_bose_score (rh_bose_map TT h) t = rh_bose_score TT t`,
  REWRITE_TAC[FUN_EQ_THM; rh_bose_score; rh_bose_map; rh_bose_x; rh_bose_row;
              rh_bose_i; rh_bose_loc]);;

let RH_LOCAL_DATA_SIDES_SUM_RESTRICT = prove
 (`!(Ys:idx->bool) (jy:idx->num) (g:idx->real).
        sum {y | y IN Ys /\ ~(jy y = 0)} (\y. &(jy y) * g y) =
        sum Ys (\y. &(jy y) * g y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUM_RESTRICT_SET] THEN
  ASM_SMT_TAC[SUM_EQ]);;

let RH_LOCAL_DATA_SIDES_SPLIT_ROWS_IN = prove
 (`!(r:A ring) TT Ys rw d n.
        d IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT) /\
        (!y. ~(y IN Ys) ==> n y = 0)
        ==> rh_graded_split_rows_symm (rh_bose_x TT) Ys (d,n) IN
            rh_graded_degs (rh_bose_x (rh_bose_add_rows r TT Ys rw))
                           (rh_bose_i (rh_bose_add_rows r TT Ys rw))`,
  ASM_SIMP_TAC[rh_bose_add_rows; rh_bose_x; rh_bose_i; RH_GRADED_SPLIT_ROWS]);;

let RH_LOCAL_DATA_ARRAY_SCORE_DIFF = prove
 (`!(r:A ring) (k:B ring) D TT t n a Ys rw b s z w d jy j0.
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\ FINITE Ys /\
        d IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT) /\ (!y. ~(y IN Ys) ==> jy y = 0)
        ==> rh_graded_score (rh_local_data_mask_array r k D TT t a Ys rw z w)
              (rh_graded_split_symm (rh_bose_x TT) Ys (rh_bose_i TT) {ixunit}
                 (d,(jy,(\u. j0)))) -
            rh_graded_score
              (rh_local_data_phase_array r k D TT t n b Ys s z w)
              (rh_graded_split_symm (rh_bose_x TT) {ixunit} (rh_bose_i TT) Ys
                 (d,((\u. j0),jy))) =
            (&j0 * (rh_pair_b a + rh_pair_b b)) / t -
            sum Ys (\y. (&(jy y) * (rh_pair_b (rw y) + rh_pair_b (s y))) / t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[rh_graded_degs; IN_ELIM_THM] th)) THEN
  SUBGOAL_THEN `FINITE {x | ~(FST (d:(idx->num)#(idx->num)) x = 0)}` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[rh_local_data_mask_array; rh_local_data_phase_array; rh_bose_graded;
              rh_graded_score; RH_LOCAL_DATA_SIDES_SCORE_MAP] THEN
  SUBGOAL_THEN
   `rh_graded_split_symm (rh_bose_x (TT:(A)rh_bose)) Ys (rh_bose_i TT) {ixunit}
      (d,(jy,(\u. j0))) =
    rh_graded_split_tap_symm (rh_bose_i (rh_bose_add_rows (r:A ring) TT Ys rw))
      (rh_graded_split_rows_symm (rh_bose_x TT) Ys (d,jy),j0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_graded_split_symm; rh_graded_split_tap_symm;
                rh_graded_split_rows_symm; rh_graded_sum_elim; rh_bose_add_rows;
                rh_bose_i];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_split_symm (rh_bose_x (TT:(A)rh_bose)) {ixunit} (rh_bose_i TT) Ys
      (d,((\u. j0),jy)) =
    rh_graded_split_taps_symm
      (rh_bose_i (rh_bose_add_rows (r:A ring) TT {ixunit} (\u. b))) Ys
      (rh_graded_split_rows_symm (rh_bose_x TT) {ixunit}
         (d,(\u. if u = ixunit then j0 else 0)),jy)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_graded_split_symm; rh_graded_split_taps_symm;
                rh_graded_split_rows_symm; rh_graded_sum_elim; rh_bose_add_rows;
                rh_bose_i; PAIR_EQ; FUN_EQ_THM] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_mask_side; rh_bose_phase_side] THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_add_rows r TT Ys rw) /\
    rh_bose r (rh_bose_add_rows r TT {ixunit} (\u. b))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SCORE_ADD_TAP; RH_BOSE_SCORE_ADD_ROWS; RH_BOSE_SCORE_ADD_TAPS;
    RH_LOCAL_DATA_SIDES_SPLIT_ROWS_IN; FINITE_SING;
    MESON[IN_SING] `!y:idx. ~(y IN {ixunit}) ==> (if y = ixunit then j0 else 0) = 0`;
    RH_LOCAL_DATA_SIDES_SUM_RESTRICT; SUM_SING; real_div; REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB;
    SUM_ADD; SUM_RMUL] THEN
  ASM_SMT_TAC[]);;

let RH_LOCAL_DATA_SIDES_PUSH_APPLY = prove
 (`!(f:X->Y) m x. (!x y. f x = f y ==> x = y) ==> rh_mv_push f m (f x) = m x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_push] THEN
  ASM_CASES_TAC `(m:X->num) x = 0` THENL
   [SUBGOAL_THEN `{x':X | (f:X->Y) x' = f x /\ ~(m x' = 0)} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[NSUM_CLAUSES]];
    SUBGOAL_THEN `{x':X | (f:X->Y) x' = f x /\ ~(m x' = 0)} = {x}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[NSUM_SING]]]);;


let RH_LOCAL_DATA_SIDES_PUSH_OFF = prove
 (`!(f:X->Y) m y. ~(?x. f x = y) ==> rh_mv_push f m y = 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_push] THEN
  SUBGOAL_THEN `{x:X | (f:X->Y) x = y /\ ~(m x = 0)} = {}` SUBST1_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[NSUM_CLAUSES]]);;


let RH_LOCAL_DATA_SIDES_PUSH_INJ = prove
 (`!(f:X->Y) m m'.
        (!x y. f x = f y ==> x = y) /\ rh_mv_push f m = rh_mv_push f m'
        ==> m = m'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_PUSH_APPLY]);;


let RH_LOCAL_DATA_SIDES_FF_INJ = prove
 (`!(r:A ring) (f:X->Y) p.
        (!x y. f x = f y ==> x = y)
        ==> !n. FINITE {m | FINITE (monomial_vars m) /\ rh_mv_push f m = n /\
                            ~(p m = ring_0 r)}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?m0:X->num. rh_mv_push (f:X->Y) m0 = n` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `m0:X->num`) THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{m0:X->num}` THEN
    ASM_SMT_TAC[FINITE_SING; RH_LOCAL_DATA_SIDES_PUSH_INJ];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:(X->num)->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]]);;


let RH_LOCAL_DATA_SIDES_RENAME_COEFF = prove
 (`!(r:A ring) (f:X->Y) p m.
        (!x y. f x = f y ==> x = y) /\ FINITE (monomial_vars m) /\
        p m IN ring_carrier r
        ==> rh_mv_rename r f p (rh_mv_push f m) = p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_rename] THEN
  SUBGOAL_THEN `{m':X->num | FINITE (monomial_vars m') /\
                             rh_mv_push (f:X->Y) m' = rh_mv_push f m} = {m}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_PUSH_INJ];
    ASM_REWRITE_TAC[RING_SUM_SING]]);;


let RH_LOCAL_DATA_SIDES_RENAME_MUL = prove
 (`!(r:A ring) (f:X->Y) p q.
        (!x y. f x = f y ==> x = y) /\ ring_powerseries r p /\ ring_powerseries r q
        ==> rh_mv_rename r f (poly_mul r p q) =
            poly_mul r (rh_mv_rename r f p) (rh_mv_rename r f q)`,
  ASM_SMT_TAC[RH_MV_RENAME_MUL; RH_LOCAL_DATA_SIDES_FF_INJ]);;


let RH_LOCAL_DATA_SIDES_RENAME_SUB = prove
 (`!(r:A ring) (f:X->Y) p q.
        (!x y. f x = f y ==> x = y) /\ ring_powerseries r p /\ ring_powerseries r q
        ==> rh_mv_rename r f (poly_sub r p q) =
            poly_sub r (rh_mv_rename r f p) (rh_mv_rename r f q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_SUB] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_MV_RENAME_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC RH_LOCAL_DATA_SIDES_FF_INJ THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_powerseries]) THEN
    ASM_SIMP_TAC[poly_neg; RING_NEG];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_MV_RENAME_NEG; ring_powerseries; RH_LOCAL_DATA_SIDES_FF_INJ]);;


let RH_LOCAL_DATA_SIDES_RENAME_ONE = prove
 (`!(r:A ring) (f:X->Y). rh_mv_rename r f (poly_1 r) = poly_1 r`,
  REWRITE_TAC[poly_1] THEN SIMP_TAC[RH_MV_RENAME_CONST; RING_1]);;


let RH_LOCAL_DATA_SIDES_RENAME_ZERO = prove
 (`!(r:A ring) (f:X->Y). rh_mv_rename r f (poly_0 r) = poly_0 r`,
  REWRITE_TAC[poly_0] THEN SIMP_TAC[RH_MV_RENAME_CONST; RING_0]);;


let RH_LOCAL_DATA_SIDES_RENAME_POW = prove
 (`!(r:A ring) (f:X->Y) p n.
        (!x y. f x = f y ==> x = y) /\ ring_powerseries r p
        ==> rh_mv_rename r f (poly_pow r p n) = poly_pow r (rh_mv_rename r f p) n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[POLY_POW;
    RH_LOCAL_DATA_SIDES_RENAME_ONE; RING_POWERSERIES_POW; RH_LOCAL_DATA_SIDES_RENAME_MUL]);;


let RH_LOCAL_DATA_SIDES_RENAME_SUM = prove
 (`!(r:A ring) (f:X->Y) (s:I->bool) g.
        (!x y. f x = f y ==> x = y) /\ FINITE s /\
        (!i. i IN s ==> ring_powerseries r (g i))
        ==> rh_mv_rename r f (ring_sum (powser_ring r (:X)) s g) =
            ring_sum (powser_ring r (:Y)) s (\i. rh_mv_rename r f (g i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; POWSER_RING_CLAUSES; RH_LOCAL_DATA_SIDES_RENAME_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `g:I->(X->num)->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:I->(X->num)->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
    RH_MV_RENAME_POWERSERIES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_MV_RENAME_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC RH_LOCAL_DATA_SIDES_FF_INJ THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL
     [ASM_SMT_TAC[ring_powerseries];
      MP_TAC(ISPECL [`powser_ring (r:A ring) (:X)`; `s:I->bool`; `g:I->(X->num)->A`]
        RING_SUM) THEN
      ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;


let RH_LOCAL_DATA_SIDES_RENAME_PRODUCT = prove
 (`!(r:A ring) (f:X->Y) (s:I->bool) g.
        (!x y. f x = f y ==> x = y) /\ FINITE s /\
        (!i. i IN s ==> ring_powerseries r (g i))
        ==> rh_mv_rename r f (ring_product (powser_ring r (:X)) s g) =
            ring_product (powser_ring r (:Y)) s (\i. rh_mv_rename r f (g i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; POWSER_RING_CLAUSES; RH_LOCAL_DATA_SIDES_RENAME_ONE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `g:I->(X->num)->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:I->(X->num)->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
    RH_MV_RENAME_POWERSERIES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_LOCAL_DATA_SIDES_RENAME_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) (:X)`; `s:I->bool`; `g:I->(X->num)->A`]
      RING_PRODUCT) THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

let RH_LOCAL_DATA_SIDES_H1 = prove
 (`?h:idx+idx->idx. (!a. h (INL a) = ixinl a) /\ (!b. h (INR b) = ixinr b)`,
  EXISTS_TAC `\v:idx+idx. if (?a. v = INL a) then ixinl (OUTL v) else ixinr (OUTR v)` THEN
  REWRITE_TAC[OUTL; OUTR; injectivity "sum"; distinctness "sum"] THEN MESON_TAC[]);;

let RH_LOCAL_DATA_SIDES_H2 = prove
 (`?h:idx+1->idx. (!a. h (INL a) = ixinl a) /\ (!u. h (INR u) = ixinr ixunit)`,
  EXISTS_TAC `\v:idx+1. if (?a. v = INL a) then ixinl (OUTL v) else ixinr ixunit` THEN
  REWRITE_TAC[OUTL; injectivity "sum"; distinctness "sum"] THEN MESON_TAC[]);;

let RH_LOCAL_DATA_SIDES_H1_INJ = prove
 (`!h:idx+idx->idx.
        (!a. h (INL a) = ixinl a) /\ (!b. h (INR b) = ixinr b)
        ==> !v w. h v = h w ==> v = w`,
  ASM_SIMP_TAC[FORALL_SUM_THM; TR_BASIC_IXSUM_INJ]);;

let RH_LOCAL_DATA_SIDES_H2_INJ = prove
 (`!h:idx+1->idx.
        (!a. h (INL a) = ixinl a) /\ (!u. h (INR u) = ixinr ixunit)
        ==> !v w. h v = h w ==> v = w`,
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[FORALL_SUM_THM; TR_BASIC_IXSUM_INJ;
    injectivity "sum"] THEN
  MESON_TAC[one]);;

let RH_LOCAL_DATA_SIDES_PUSH_H1 = prove
 (`!(h:idx+idx->idx) Xs Ys s0 r0.
        (!a. h (INL a) = ixinl a) /\ (!b. h (INR b) = ixinr b) /\
        (!x. ~(x IN Xs) ==> s0 x = 0) /\ (!y. ~(y IN Ys) ==> r0 y = 0)
        ==> rh_mv_push h (rh_series_blocks_sum_index (s0,r0)) =
            (\t. if t IN ixsum Xs Ys then ixcase s0 r0 t else 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:idx` THEN
  ASM_CASES_TAC `?a. t = ixinl a` THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_PUSH_APPLY; RH_SERIES_BLOCKS_SUM_INDEX_INL;
     TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; RH_LOCAL_DATA_SIDES_H1_INJ];
    ALL_TAC] THEN
  ASM_CASES_TAC `?b. t = ixinr b` THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_PUSH_APPLY; RH_SERIES_BLOCKS_SUM_INDEX_INR;
     TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; RH_LOCAL_DATA_SIDES_H1_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((t:idx) IN ixsum Xs Ys)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_SIDES_PUSH_OFF THEN
  ASM_SMT_TAC[EXISTS_SUM_THM]);;

let RH_LOCAL_DATA_SIDES_PUSH_H2 = prove
 (`!(h:idx+1->idx) Xs s0 j0.
        (!a. h (INL a) = ixinl a) /\ (!u. h (INR u) = ixinr ixunit) /\
        (!x. ~(x IN Xs) ==> s0 x = 0)
        ==> rh_mv_push h (rh_series_blocks_sum_index (s0,(\u:1. j0))) =
            (\t. if t IN ixsum Xs {ixunit} then ixcase s0 (\u. j0) t else 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:idx` THEN
  ASM_CASES_TAC `?a. t = ixinl a` THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_PUSH_APPLY; RH_SERIES_BLOCKS_SUM_INDEX_INL;
     TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; RH_LOCAL_DATA_SIDES_H2_INJ];
    ALL_TAC] THEN
  ASM_CASES_TAC `t = ixinr ixunit` THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_PUSH_APPLY; RH_SERIES_BLOCKS_SUM_INDEX_INR;
     TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; RH_LOCAL_DATA_SIDES_H2_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((t:idx) IN ixsum Xs {ixunit})` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[TR_BASIC_IN_IXSUM; IN_SING] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_SIDES_PUSH_OFF THEN
  ASM_SMT_TAC[EXISTS_SUM_THM]);;

let RH_LOCAL_DATA_SIDES_SUM_INDEX_FINITE = prove
 (`!(s0:A->num) (r0:B->num).
        FINITE (monomial_vars s0) /\ FINITE (monomial_vars r0)
        ==> FINITE (monomial_vars (rh_series_blocks_sum_index (s0,r0)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (INL:A->A+B) (monomial_vars s0) UNION
              IMAGE (INR:B->A+B) (monomial_vars r0)` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; SUBSET; FORALL_SUM_THM; monomial_vars; IN_ELIM_THM;
    IN_UNION; IN_IMAGE; RH_SERIES_BLOCKS_SUM_INDEX_INL; RH_SERIES_BLOCKS_SUM_INDEX_INR;
    injectivity "sum"; distinctness "sum"] THEN
  MESON_TAC[]);;


let RH_LOCAL_DATA_SIDES_SUM_POLY = prove
 (`!(k:A ring) (Xs:V->bool) (s:I->bool) g.
        FINITE s /\ (!i. i IN s ==> g i IN ring_carrier (poly_ring k Xs))
        ==> ring_sum (poly_ring k Xs) s g = ring_sum (powser_ring k (:V)) s g`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[RING_SUM_CLAUSES; POLY_RING_CLAUSES;
    POWSER_RING_CLAUSES; FORALL_IN_INSERT; IN_ELIM_THM; SUBSET_UNIV;
    RING_POLYNOMIAL_IMP_POWERSERIES]);;



let RH_LOCAL_DATA_SIDES_SPLIT_PARTS = prove
 (`!Xs Ys Is Js (d:(idx->num)#(idx->num)) rr ss.
        FST (rh_graded_split_symm Xs Ys Is Js (d,(rr,ss))) =
        rh_graded_sum_elim Xs Ys (FST d) rr /\
        SND (rh_graded_split_symm Xs Ys Is Js (d,(rr,ss))) =
        rh_graded_sum_elim Is Js (SND d) ss`,
  REWRITE_TAC[rh_graded_split_symm; rh_graded_sum_elim]);;

let RH_LOCAL_DATA_SIDES_ADD_ROWS_FIELDS = prove
 (`!(r:A ring) TT Ys rw.
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys /\
        rh_bose_i (rh_bose_add_rows r TT Ys rw) = rh_bose_i TT /\
        rh_bose_signals r (rh_bose_add_rows r TT Ys rw) =
        rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys)`,
  REWRITE_TAC[rh_bose_signals; rh_bose_add_rows; rh_bose_l; rh_bose_label;
              rh_bose_x; rh_bose_i]);;

let RH_LOCAL_DATA_SIDES_SIDE_FIELDS = prove
 (`(!(r:A ring) TT a Ys rw z.
        rh_bose_l (rh_bose_mask_side r TT a Ys rw z) = rh_bose_l TT) /\
   (!(r:A ring) TT b Ys s.
        rh_bose_l (rh_bose_phase_side r TT b Ys s) = rh_bose_l TT)`,
  REWRITE_TAC[rh_bose_mask_side; rh_bose_phase_side; rh_bose_add_tap;
              rh_bose_add_taps; rh_bose_add_rows; rh_bose_l; rh_bose_label]);;

let RH_LOCAL_DATA_SIDES_MASK_TAP_IN = prove
 (`!(r:A ring) TT Ys z.
        z IN ring_carrier (rh_bose_signals r TT)
        ==> ring_sub (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
              (rh_signal_rename r (rh_bose_l TT) ixinl z)
              (ring_sum (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                 Ys (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))) IN
            ring_carrier (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_SUM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_LOCAL_DATA_SIDES_MASK_POWERS = prove
 (`!(r:A ring) TT a Ys rw z e n.
        rh_bose r TT /\ z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_powers r (rh_bose_mask_side r TT a Ys rw z)
              (rh_graded_sum_elim (rh_bose_i TT) {ixunit} e (\u. n)) =
            ring_mul (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
              (rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_powers r TT e))
              (ring_pow (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                 (ring_sub (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                    (rh_signal_rename r (rh_bose_l TT) ixinl z)
                    (ring_sum (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                       Ys (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
                 n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_mask_side] THEN
  ASM_SMT_TAC[RH_BOSE_POWERS_ADD_TAP; RH_LOCAL_DATA_SIDES_ADD_ROWS_FIELDS; RH_BOSE_ADD_ROWS;
    RH_LOCAL_DATA_SIDES_MASK_TAP_IN; RH_BOSE_POWERS_ADD_ROWS]);;

let RH_LOCAL_DATA_SIDES_PHASE_POWERS = prove
 (`!(r:A ring) TT b Ys s e jy.
        rh_bose r TT /\ FINITE Ys
        ==> rh_bose_powers r (rh_bose_phase_side r TT b Ys s)
              (rh_graded_sum_elim (rh_bose_i TT) Ys e jy) =
            ring_mul (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) {ixunit}))
              (rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_powers r TT e))
              (ring_product (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) {ixunit}))
                 Ys (\y. ring_pow (rh_signal_ring r (rh_bose_l TT)
                                     (ixsum (rh_bose_x TT) {ixunit}))
                           (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)) (jy y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_phase_side] THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_add_rows r TT {ixunit} (\u. b):(A)rh_bose`;
                 `Ys:idx->bool`; `s:idx->real^(2,1)finite_sum`;
                 `\y:idx. rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr ixunit)`;
                 `e:idx->num`; `jy:idx->num`] RH_BOSE_POWERS_ADD_TAPS) THEN
  REWRITE_TAC[RH_LOCAL_DATA_SIDES_ADD_ROWS_FIELDS] THEN ASM_SMT_TAC[RH_BOSE_ADD_ROWS; RH_SIGNAL_VAR;
    TR_BASIC_IXINL_IN_IXSUM; RH_BOSE_POWERS_ADD_ROWS]);;

let RH_LOCAL_DATA_SIDES_MASK_COEFF = prove
 (`!(r:A ring) (k:B ring) p D TT t a Ys rw z w l d jy j0.
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\ FINITE Ys /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        l IN rh_bose_l TT
        ==> rh_graded_coeff (rh_local_data_mask_array r k D TT t a Ys rw z w) l
              (rh_graded_split_symm (rh_bose_x TT) Ys (rh_bose_i TT) {ixunit}
                 (d,(jy,(\u. j0)))) =
            poly_mul k (rh_mv_rename k ixinl (w l))
              (poly_mul k
                (rh_mv_rename k ixinl
                   (rh_local_data_image D l (rh_bose_powers r TT (SND d))))
                (poly_pow k
                   (poly_sub k (rh_mv_rename k ixinl (rh_local_data_image D l z))
                      (ring_sum (poly_ring k (ixsum (rh_bose_x TT) Ys)) Ys
                         (\y. poly_var k (ixinr y))))
                   j0))
              (rh_graded_sum_elim (rh_bose_x TT) Ys (FST d) jy)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_local_data_mask_array; RH_BOSE_GRADED_COEFF; RH_LOCAL_DATA_SIDES_SPLIT_PARTS;
    rh_bose_weight_rename; RESTRICTION] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,k:B ring) (rh_local_data_phi D)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_local_data_valid]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_POWERS_MAP; RH_LOCAL_DATA_SIDES_MASK_VALID] THEN
  REWRITE_TAC[RH_LOCAL_DATA_SIDES_SIDE_FIELDS] THEN
  ASM_SIMP_TAC[GSYM RH_LOCAL_DATA_IMAGE_APPLY] THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_SIDES_MASK_POWERS] THEN
  SUBGOAL_THEN `rh_bose_powers r TT (SND (d:(idx->num)#(idx->num))) IN
                ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT))`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_powers; GSYM rh_bose_signals; RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:idx->(idx->num)->A) IN
                ring_carrier (rh_signal_ring r (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM rh_bose_signals]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT),
                       rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                      (rh_signal_rename r (rh_bose_l TT) ixinl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_SIGNAL_RENAME THEN REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `rh_bose_l (TT:(A)rh_bose)`; `ixsum (rh_bose_x (TT:(A)rh_bose)) Ys`;
                 `l:idx`] RH_LOCAL_DATA_SIDES_IMAGE_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun hom ->
    let mul = MATCH_MP RING_HOMOMORPHISM_MUL hom
    and pw = MATCH_MP RING_HOMOMORPHISM_POW hom
    and sb = MATCH_MP RING_HOMOMORPHISM_SUB hom
    and sm = MATCH_MP RING_HOMOMORPHISM_SUM hom in
    ASM_SIMP_TAC[mul; pw; sb; sm; RH_LOCAL_DATA_SIDES_MASK_TAP_IN; RING_POW;
                 RING_SUM; RING_HOMOMORPHISM_IN_CARRIER; RH_SIGNAL_VAR;
                 TR_BASIC_IXINL_IN_IXSUM; o_DEF; RH_LOCAL_DATA_IMAGE_VAR;
                 RH_LOCAL_DATA_IMAGE_RENAME;
                 POLY_RING_CLAUSES]));;

let RH_LOCAL_DATA_SIDES_PHASE_COEFF = prove
 (`!(r:A ring) (k:B ring) p D TT t n b Ys s z w l d jy j0.
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\ FINITE Ys /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        l IN rh_bose_l TT
        ==> rh_graded_coeff (rh_local_data_phase_array r k D TT t n b Ys s z w) l
              (rh_graded_split_symm (rh_bose_x TT) {ixunit} (rh_bose_i TT) Ys
                 (d,((\u. j0),jy))) =
            poly_mul k
              (poly_mul k (rh_mv_rename k ixinl (w l))
                 (rh_powser_subst k
                    (poly_mul k (rh_mv_rename k ixinl (rh_local_data_image D l z))
                       (poly_var k (ixinr ixunit)))
                    (rh_local_data_exp k D n)))
              (poly_mul k
                 (rh_mv_rename k ixinl
                    (rh_local_data_image D l (rh_bose_powers r TT (SND d))))
                 (ring_product (poly_ring k (ixsum (rh_bose_x TT) {ixunit})) Ys
                    (\y. poly_pow k (poly_var k (ixinr ixunit)) (jy y))))
              (rh_graded_sum_elim (rh_bose_x TT) {ixunit} (FST d) (\u. j0))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_local_data_phase_array; RH_BOSE_GRADED_COEFF;
              RH_LOCAL_DATA_SIDES_SPLIT_PARTS] THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,k:B ring) (rh_local_data_phi D)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_local_data_valid]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose_powers r TT (SND (d:(idx->num)#(idx->num))) IN
                ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                                (rh_bose_x TT))`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_powers; GSYM rh_bose_signals; RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:idx->(idx->num)->A) IN
                ring_carrier (rh_signal_ring r (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM rh_bose_signals]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT),
                       rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) {ixunit}))
                      (rh_signal_rename r (rh_bose_l TT) ixinl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_SIGNAL_RENAME THEN REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `rh_bose_l (TT:(A)rh_bose)`; `ixsum (rh_bose_x (TT:(A)rh_bose)) {ixunit}`;
                 `l:idx`] RH_LOCAL_DATA_SIDES_IMAGE_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun hom ->
    let mul = MATCH_MP RING_HOMOMORPHISM_MUL hom
    and pw = MATCH_MP RING_HOMOMORPHISM_POW hom
    and pr = MATCH_MP RING_HOMOMORPHISM_PRODUCT hom in
    AP_THM_TAC THEN BINOP_TAC THENL
     [ASM_SIMP_TAC[rh_local_data_phase_weight; RH_BOSE_WEIGHT_RING; RESTRICTION;
        rh_bose_weight_rename; RH_LOCAL_DATA_PHASE_APPLY] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[mul; RING_HOMOMORPHISM_IN_CARRIER; RH_SIGNAL_VAR;
                   TR_BASIC_IXINL_IN_IXSUM; IN_SING; RH_LOCAL_DATA_IMAGE_VAR;
                   RH_LOCAL_DATA_IMAGE_RENAME;
                   POLY_RING_CLAUSES];
      ASM_SIMP_TAC[RH_BOSE_POWERS_MAP; RH_LOCAL_DATA_SIDES_PHASE_VALID] THEN
      REWRITE_TAC[RH_LOCAL_DATA_SIDES_SIDE_FIELDS] THEN
      ASM_SIMP_TAC[GSYM RH_LOCAL_DATA_IMAGE_APPLY] THEN
      ASM_SIMP_TAC[RH_LOCAL_DATA_SIDES_PHASE_POWERS] THEN
      ASM_SIMP_TAC[mul; pw; pr; RING_POW; RING_PRODUCT;
                   RING_HOMOMORPHISM_IN_CARRIER; RH_SIGNAL_VAR;
                   TR_BASIC_IXINL_IN_IXSUM; IN_SING; o_DEF;
                   RH_LOCAL_DATA_IMAGE_VAR; RH_LOCAL_DATA_IMAGE_RENAME; POLY_RING_CLAUSES]]));;

let RH_LOCAL_DATA_SIDES_PS_SUM = prove
 (`!(k:B ring) s (f:K->(V->num)->B).
        ring_powerseries k (ring_sum (powser_ring k (:V)) s f) /\
        ring_powerseries k (ring_product (powser_ring k (:V)) s f)`,
  MESON_TAC[POWSER_RING_IMP_POWERSERIES; RING_SUM; RING_PRODUCT]);;

let RH_LOCAL_DATA_SIDES_PS_COEFF = prove
 (`!(k:B ring) (p:(V->num)->B) m. ring_powerseries k p ==> p m IN ring_carrier k`,
  SIMP_TAC[ring_powerseries]);;

let RH_LOCAL_DATA_SIDES_VANISH_FINITE = prove
 (`!Xs (m:idx->num). FINITE Xs /\ (!x. ~(x IN Xs) ==> m x = 0)
                     ==> FINITE (monomial_vars m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `Xs:idx->bool` THEN ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let RH_LOCAL_DATA_SIDES_TRANSPORT_MASK = prove
 (`!(k:B ring) X Ys W0 G0 X0 s0 jy j0.
        FINITE X /\ FINITE Ys /\
        ring_powerseries k W0 /\ ring_powerseries k G0 /\ ring_powerseries k X0 /\
        (!x. ~(x IN X) ==> s0 x = 0) /\ (!y. ~(y IN Ys) ==> jy y = 0)
        ==> poly_mul k (rh_mv_rename k ixinl W0)
              (poly_mul k (rh_mv_rename k ixinl G0)
                 (poly_pow k
                    (poly_sub k (rh_mv_rename k ixinl X0)
                       (ring_sum (poly_ring k (ixsum X Ys)) Ys
                          (\y. poly_var k (ixinr y))))
                    j0))
              (rh_graded_sum_elim X Ys s0 jy) =
            poly_mul k (rh_mv_rename k (INL:idx->idx+idx) (poly_mul k W0 G0))
              (poly_pow k
                 (poly_sub k (rh_mv_rename k (INL:idx->idx+idx) X0)
                    (ring_sum (powser_ring k (:idx+idx)) Ys
                       (\i. poly_var k (INR i))))
                 j0)
              (rh_series_blocks_sum_index (s0,jy))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `h:idx+idx->idx` STRIP_ASSUME_TAC RH_LOCAL_DATA_SIDES_H1 THEN
  SUBGOAL_THEN `!v w. (h:idx+idx->idx) v = h w ==> v = w` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_LOCAL_DATA_SIDES_H1_INJ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_sum_elim X Ys (s0:idx->num) jy =
                rh_mv_push (h:idx+idx->idx) (rh_series_blocks_sum_index (s0,jy))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_graded_sum_elim; RH_LOCAL_DATA_SIDES_PUSH_H1]; ALL_TAC] THEN
  SUBGOAL_THEN `!ff. rh_mv_rename k (h:idx+idx->idx)
                       (rh_mv_rename k (INL:idx->idx+idx) ff) =
                     rh_mv_rename k ixinl (ff:(idx->num)->B)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[RH_MV_RENAME_RENAME; RH_LOCAL_DATA_SIDES_FF_INJ; o_THM; TR_BASIC_IXSUM_INJ] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring) (rh_mv_rename k ixinl W0)
      (poly_mul k (rh_mv_rename k ixinl G0)
         (poly_pow k
            (poly_sub k (rh_mv_rename k ixinl X0)
               (ring_sum (poly_ring k (ixsum X Ys)) Ys
                  (\y. poly_var k (ixinr y))))
            j0)) =
    rh_mv_rename k (h:idx+idx->idx)
      (poly_mul k (rh_mv_rename k (INL:idx->idx+idx) (poly_mul k W0 G0))
         (poly_pow k
            (poly_sub k (rh_mv_rename k (INL:idx->idx+idx) X0)
               (ring_sum (powser_ring k (:idx+idx)) Ys
                  (\i. poly_var k (INR i))))
            j0))`
  SUBST1_TAC THENL
   [(let inj = ASSUME `!v w. (h:idx+idx->idx) v = h w ==> v = w` in
     let f th = REWRITE_RULE[inj] (ISPECL [`k:B ring`; `h:idx+idx->idx`] th) in
     ASM_SIMP_TAC(map f [RH_LOCAL_DATA_SIDES_RENAME_MUL; RH_LOCAL_DATA_SIDES_RENAME_POW;
                         RH_LOCAL_DATA_SIDES_RENAME_SUB; RH_LOCAL_DATA_SIDES_RENAME_SUM] @
                 [RH_MV_RENAME_POWERSERIES; RING_POWERSERIES_POW;
                  RING_POWERSERIES_SUB; RING_POWERSERIES_MUL;
                  RING_POWERSERIES_VAR; RH_LOCAL_DATA_SIDES_PS_SUM;
                  RH_MV_RENAME_VAR])) THEN
    ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_RENAME_MUL; RH_LOCAL_DATA_SIDES_SUM_POLY;
      POLY_VAR; TR_BASIC_IXINL_IN_IXSUM; POLY_MUL_ASSOC; RH_MV_RENAME_POWERSERIES;
      RING_POWERSERIES_POW; RING_POWERSERIES_SUB; RH_LOCAL_DATA_SIDES_PS_SUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_RENAME_COEFF; RH_LOCAL_DATA_SIDES_SUM_INDEX_FINITE;
    RH_LOCAL_DATA_SIDES_VANISH_FINITE; RH_LOCAL_DATA_SIDES_PS_COEFF; RH_MV_RENAME_POWERSERIES;
    RING_POWERSERIES_POW; RING_POWERSERIES_SUB; RING_POWERSERIES_MUL; RH_LOCAL_DATA_SIDES_PS_SUM]);;

let RH_LOCAL_DATA_SIDES_POLY_POW_VAR_IN = prove
 (`!(k:B ring) (s:V->bool) v j.
        v IN s ==> poly_pow k (poly_var k v) j IN ring_carrier (poly_ring k s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `poly_pow (k:B ring) (poly_var k (v:V)) j =
                ring_pow (poly_ring k s) (poly_var k v) j` SUBST1_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; MATCH_MP_TAC RING_POW] THEN
  ASM_REWRITE_TAC[POLY_VAR]);;

let RH_LOCAL_DATA_SIDES_MUL_AC4 = prove
 (`!(k:B ring) (a:(V->num)->B) b c d.
        ring_powerseries k a /\ ring_powerseries k b /\
        ring_powerseries k c /\ ring_powerseries k d
        ==> poly_mul k (poly_mul k a b) (poly_mul k c d) =
            poly_mul k (poly_mul k a c) (poly_mul k b d)`,
  MATCH_ACCEPT_TAC RH_BOSE_PRODUCTS_POLY_MUL_AC4);;

let RH_LOCAL_DATA_SIDES_TRANSPORT_PHASE = prove
 (`!(k:B ring) X (Ys:idx->bool) W0 G0 X0 E s0 jy j0.
        FINITE X /\ FINITE Ys /\
        ring_powerseries k W0 /\ ring_powerseries k G0 /\
        X0 IN ring_carrier (poly_ring k X) /\
        (!a. coeff a E IN ring_carrier k) /\
        (!x. ~(x IN X) ==> s0 x = 0)
        ==> poly_mul k
              (poly_mul k (rh_mv_rename k ixinl W0)
                 (rh_powser_subst k
                    (poly_mul k (rh_mv_rename k ixinl X0) (poly_var k (ixinr ixunit)))
                    E))
              (poly_mul k (rh_mv_rename k ixinl G0)
                 (ring_product (poly_ring k (ixsum X {ixunit})) Ys
                    (\y. poly_pow k (poly_var k (ixinr ixunit)) (jy y))))
              (rh_graded_sum_elim X {ixunit} s0 (\u. j0)) =
            poly_mul k (rh_mv_rename k (INL:idx->idx+1) (poly_mul k W0 G0))
              (poly_mul k
                 (rh_powser_subst k
                    (poly_mul k (rh_mv_rename k (INL:idx->idx+1) X0)
                                (poly_var k (INR one)))
                    E)
                 (ring_product (powser_ring k (:idx+1)) Ys
                    (\i. poly_pow k (poly_var k (INR one)) (jy i))))
              (rh_series_blocks_sum_index (s0,(\u:1. j0)))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `h:idx+1->idx` STRIP_ASSUME_TAC RH_LOCAL_DATA_SIDES_H2 THEN
  SUBGOAL_THEN `!v w. (h:idx+1->idx) v = h w ==> v = w` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_LOCAL_DATA_SIDES_H2_INJ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_sum_elim X {ixunit} (s0:idx->num) (\u. j0) =
                rh_mv_push (h:idx+1->idx)
                  (rh_series_blocks_sum_index (s0,(\u:1. j0)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_graded_sum_elim; RH_LOCAL_DATA_SIDES_PUSH_H2]; ALL_TAC] THEN
  SUBGOAL_THEN `!ff. rh_mv_rename k (h:idx+1->idx)
                       (rh_mv_rename k (INL:idx->idx+1) ff) =
                     rh_mv_rename k ixinl (ff:(idx->num)->B)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[RH_MV_RENAME_RENAME; RH_LOCAL_DATA_SIDES_FF_INJ; o_THM; TR_BASIC_IXSUM_INJ] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial (k:B ring) (X0:(idx->num)->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `(X0:(idx->num)->B) IN ring_carrier (poly_ring k X)` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_mv_rename k (h:idx+1->idx)
      (rh_powser_subst k
         (poly_mul k (rh_mv_rename k (INL:idx->idx+1) X0) (poly_var k (INR one)))
         E) =
    rh_powser_subst (k:B ring)
      (poly_mul k (rh_mv_rename k ixinl X0) (poly_var k (ixinr ixunit))) E`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(INR one) INSERT IMAGE (INL:idx->idx+1) X`;
                   `h:idx+1->idx`;
                   `poly_mul (k:B ring) (rh_mv_rename k (INL:idx->idx+1) X0)
                               (poly_var k (INR one:idx+1))`;
                   `E:(1->num)->B`] RH_LOCAL_DATA_RENAME_SUBST) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN ASM_SMT_TAC[RH_SERIES_BLOCKS_POWSER_MUL;
        RH_MV_RENAME_IN_POWSER; POLY_IN_POWSER_RING; FUN_IN_IMAGE; POWSER_VAR;
        POLY_MUL_MONOMIAL_1; RH_MV_RENAME_POLYNOMIAL; RING_POLYNOMIAL_VAR; POLY_VAR_MONOMIAL_1;
        RING_MUL_RZERO; RH_MV_RENAME_IN];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_RENAME_MUL; RH_MV_RENAME_POWERSERIES; RH_MV_RENAME_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries (k:B ring)
      (rh_powser_subst k
         (poly_mul k (rh_mv_rename k (INL:idx->idx+1) X0) (poly_var k (INR one)))
         E) /\
    ring_powerseries (k:B ring)
      (rh_powser_subst k
         (poly_mul k (rh_mv_rename k ixinl X0) (poly_var k (ixinr ixunit))) E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_POWSER_SUBST_POWERSERIES; RING_POWERSERIES_MUL; RH_MV_RENAME_POWERSERIES;
     RING_POWERSERIES_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring)
      (poly_mul k (rh_mv_rename k ixinl W0)
         (rh_powser_subst k
            (poly_mul k (rh_mv_rename k ixinl X0) (poly_var k (ixinr ixunit)))
            E))
      (poly_mul k (rh_mv_rename k ixinl G0)
         (ring_product (poly_ring k (ixsum X {ixunit})) (Ys:idx->bool)
            (\y. poly_pow k (poly_var k (ixinr ixunit)) (jy y)))) =
    rh_mv_rename k (h:idx+1->idx)
      (poly_mul k (rh_mv_rename k (INL:idx->idx+1) (poly_mul k W0 G0))
         (poly_mul k
            (rh_powser_subst k
               (poly_mul k (rh_mv_rename k (INL:idx->idx+1) X0)
                           (poly_var k (INR one)))
               E)
            (ring_product (powser_ring k (:idx+1)) Ys
               (\i. poly_pow k (poly_var k (INR one)) (jy i)))))`
  SUBST1_TAC THENL
   [(let inj = ASSUME `!v w. (h:idx+1->idx) v = h w ==> v = w` in
     let f th = REWRITE_RULE[inj] (ISPECL [`k:B ring`; `h:idx+1->idx`] th) in
     ASM_SIMP_TAC(map f [RH_LOCAL_DATA_SIDES_RENAME_MUL; RH_LOCAL_DATA_SIDES_RENAME_POW;
                         RH_LOCAL_DATA_SIDES_RENAME_PRODUCT] @
                  [RH_MV_RENAME_POWERSERIES; RING_POWERSERIES_POW;
                   RING_POWERSERIES_MUL; RING_POWERSERIES_VAR;
                   RH_LOCAL_DATA_SIDES_PS_SUM; RH_MV_RENAME_VAR;
                   RH_POWSER_SUBST_POWERSERIES])) THEN
    ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_RENAME_MUL; POLY_RING_PRODUCT_POWSER_UNIV;
      RH_LOCAL_DATA_SIDES_POLY_POW_VAR_IN; TR_BASIC_IXINL_IN_IXSUM; RH_LOCAL_DATA_SIDES_MUL_AC4;
        RH_MV_RENAME_POWERSERIES; RH_LOCAL_DATA_SIDES_PS_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_SIDES_RENAME_COEFF THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_LOCAL_DATA_SIDES_SUM_INDEX_FINITE THEN
    ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_VANISH_FINITE; FINITE_SUBSET; FINITE_1];
    ASM_SMT_TAC[RH_LOCAL_DATA_SIDES_PS_COEFF; RH_MV_RENAME_POWERSERIES; RING_POWERSERIES_MUL;
      RH_LOCAL_DATA_SIDES_PS_SUM]]);;

let RH_LOCAL_DATA_SIDES_SPLIT_EQ = prove
 (`!Xs Ys Is Js d f f' g g'.
        (!y. y IN Ys ==> f y = f' y) /\ (!j. j IN Js ==> g j = g' j)
        ==> rh_graded_split_symm Xs Ys Is Js (d,(f,g)) =
            rh_graded_split_symm Xs Ys Is Js (d,(f',g'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_graded_split_symm; PAIR_EQ; FUN_EQ_THM] THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_LOCAL_DATA_SIDES_SWAP_UNIT = prove
 (`!Xs Ys Is d jj j0.
        d IN rh_graded_degs Xs Is /\ (!y. ~(y IN Ys) ==> jj y = 0)
        ==> rh_pressure_exchange_swap Xs Ys Is {ixunit}
              (rh_graded_split_symm Xs Ys Is {ixunit} (d,(jj,(\u. j0)))) =
            rh_graded_split_symm Xs {ixunit} Is Ys (d,((\u. j0),jj))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_graded_split_symm Xs Ys Is {ixunit} (d,(jj,(\u. j0))) =
    rh_graded_split_symm Xs Ys Is {ixunit}
      (d,(jj,(\u. if u = ixunit then j0 else 0)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_LOCAL_DATA_SIDES_SPLIT_EQ THEN SIMP_TAC[IN_SING]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_PRESSURE_EXCHANGE_SWAP_BLOCK o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_SING]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_SIDES_SPLIT_EQ THEN SIMP_TAC[IN_SING]);;

let RH_LOCAL_DATA_SIDES_MARKED_DIV = prove
 (`!(r:A ring) (k:B ring) p D n j.
        rh_local_data_valid r k p D
        ==> rh_local_data_marked_coeff k D n j =
            ring_div k
              (ring_pow k (ring_mul k (rh_local_data_pi D)
                                      (ring_pow k (rh_local_data_s D) n)) j)
              (ring_of_num k (FACT j))`,
  REWRITE_TAC[rh_local_data_valid] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_local_data_marked_coeff; rh_local_data_coeff; ring_div; RING_MUL_POW;
    RING_POW] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[RING_POW; RING_INV; RING_OF_NUM]);;

let RH_LOCAL_DATA_SIDES_ROW_DIV = prove
 (`!(r:A ring) (k:B ring) p D n j.
        rh_local_data_valid r k p D
        ==> rh_local_data_row_factor k D n j =
            ring_div k
              (ring_pow k (ring_neg k (ring_mul k (rh_local_data_pi D)
                                      (ring_pow k (rh_local_data_s D) n))) j)
              (ring_of_num k (FACT j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_local_data_row_factor; RH_LOCAL_DATA_SIDES_MARKED_DIV] THEN
  SUBGOAL_THEN
   `ring_mul k (rh_local_data_pi (D:(A,B)rh_local_data))
               (ring_pow k (rh_local_data_s D) n) IN ring_carrier (k:B ring)`
  MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_local_data_valid]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_mul k (rh_local_data_pi (D:(A,B)rh_local_data))
               (ring_pow (k:B ring) (rh_local_data_s D) n)`, `q:B`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_neg k q = ring_mul k (ring_neg k (ring_1 k)) (q:B)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_RULE `!r x:B. x IN ring_carrier r
                   ==> ring_neg r x = ring_mul r (ring_neg r (ring_1 r)) x`];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_POW; RING_NEG; RING_1; ring_div; RING_MUL_ASSOC; RING_POW; RING_INV;
    RING_OF_NUM]);;

let RH_LOCAL_DATA_SIDES_SOLVE = prove
 (`!(k:B ring) c M P R.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        M IN ring_carrier k /\ P IN ring_carrier k /\ R IN ring_carrier k /\
        ring_mul k c M = ring_mul k P R
        ==> M = ring_mul k R (ring_mul k P (ring_inv k c))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r c M P R i:B. c IN ring_carrier r /\ M IN ring_carrier r /\
                    P IN ring_carrier r /\ R IN ring_carrier r /\
                    i IN ring_carrier r /\
                    ring_mul r i c = ring_1 r /\ ring_mul r c M = ring_mul r P R
                    ==> M = ring_mul r R (ring_mul r P i)`) THEN
  EXISTS_TAC `c:B` THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]);;

let RH_LOCAL_DATA_SIDES_POLY_MUL_COEFF_IN = prove
 (`!(k:B ring) (p:(V->num)->B) q m. poly_mul k p q m IN ring_carrier k`,
  MATCH_ACCEPT_TAC RH_BOSE_PRODUCTS_POLY_MUL_IN);;

let RH_LOCAL_DATA_SIDES_IMAGE_IN = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs l (x:L->(X->num)->A).
        rh_local_data_valid r k p D /\ l IN Ls /\
        x IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_local_data_image D l x IN ring_carrier (poly_ring k Xs) /\
            ring_powerseries k (rh_local_data_image D l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RH_LOCAL_DATA_SIDES_IMAGE_HOM];
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES]]);;

let RH_LOCAL_DATA_SIDES_WEIGHT_PS = prove
 (`!(k:B ring) (TT:(A)rh_bose) w l.
        w IN ring_carrier (rh_bose_weights k TT) /\ l IN rh_bose_l TT
        ==> ring_powerseries k (w l)`,
  MATCH_ACCEPT_TAC RH_BOSE_GATES_WEIGHT_POWSER);;

let RH_LOCAL_DATA_ARRAY_EXCHANGE = prove
 (`!(r:A ring) (k:B ring) p D TT t n a Ys rw b s z w l e.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\ FINITE Ys /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        l IN rh_bose_l TT /\
        e IN rh_graded_degs (ixsum (rh_bose_x TT) Ys)
                            (ixsum (rh_bose_i TT) {ixunit})
        ==> rh_graded_coeff (rh_local_data_mask_array r k D TT t a Ys rw z w) l e =
            ring_mul k
              (rh_graded_coeff (rh_local_data_phase_array r k D TT t n b Ys s z w)
                 l (rh_pressure_exchange_swap (rh_bose_x TT) Ys (rh_bose_i TT)
                      {ixunit} e))
              (rh_local_data_multiplier k D n Ys
                 (rh_pressure_exchange_swap (rh_bose_x TT) Ys (rh_bose_i TT)
                    {ixunit} e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`e:(idx->num)#(idx->num)`,`e:(idx->num)#(idx->num)`) THEN
  MATCH_MP_TAC RH_PRESSURE_EXCHANGE_FORALL_MASK_DEGREE THEN
  MAP_EVERY X_GEN_TAC [`d:(idx->num)#(idx->num)`; `jy:idx->num`; `j0:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[rh_graded_degs; IN_ELIM_THM] th)) ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_valid]) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_SIDES_SWAP_UNIT; RH_LOCAL_DATA_MULTIPLIER_BLOCK;
               RH_LOCAL_DATA_SIDES_MASK_COEFF; RH_LOCAL_DATA_SIDES_PHASE_COEFF] THEN
  SUBGOAL_THEN
   `ring_powerseries (k:B ring) ((w:idx->(idx->num)->B) l) /\
    rh_bose_powers (r:A ring) TT (SND (d:(idx->num)#(idx->num))) IN
    ring_carrier (rh_bose_signals r TT) /\
    (!x. x IN ring_carrier (rh_bose_signals r TT)
         ==> rh_local_data_image (D:(A,B)rh_local_data) l x IN
             ring_carrier (poly_ring k (rh_bose_x TT)) /\
             ring_powerseries k (rh_local_data_image D l x))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_powers; RING_PRODUCT; rh_bose_signals] THEN
    ASM_MESON_TAC[RH_LOCAL_DATA_SIDES_WEIGHT_PS; RH_LOCAL_DATA_SIDES_IMAGE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!jj. coeff jj (rh_local_data_exp (k:B ring) (D:(A,B)rh_local_data) n) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_COEFF_EXP; GSYM rh_local_data_marked_coeff;
                 RH_LOCAL_DATA_SIDES_MARKED_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `monomial_vars (jy:idx->num) SUBSET Ys /\
    FINITE (monomial_vars (FST (d:(idx->num)#(idx->num))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[RH_LOCAL_DATA_SIDES_VANISH_FINITE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_SIDES_TRANSPORT_MASK; RH_LOCAL_DATA_SIDES_TRANSPORT_PHASE] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_SIDES_SOLVE THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_SIDES_POLY_MUL_COEFF_IN; RING_PRODUCT; RH_LOCAL_DATA_SIDES_MARKED_IN;
    RH_LOCAL_DATA_MARKED_COEFF_NE_ZERO; RH_LOCAL_DATA_SIDES_MARKED_DIV; RH_LOCAL_DATA_SIDES_ROW_DIV;
    rh_local_data_exp; RH_PRESSURE_EXCHANGE_EXCHANGE_COEFF; POWSER_RING_CLAUSES; IN_ELIM_THM;
    SUBSET_UNIV; RING_POWERSERIES_MUL; RING_MUL; RING_POW]);;
