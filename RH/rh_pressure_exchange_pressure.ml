(* ========================================================================= *)
(* The pressure cost of an exchange. Cold exchange: the pressure is          *)
(* unchanged. Thermal exchange: lowering all intercepts of the simple mask   *)
(* by the charge n beta and performing the exchange loses at most o(1).      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_defs.ml,                                *)
(* RH/rh_pressure_exchange_sides.ml, RH/rh_pressure_mask_law.ml,             *)
(* RH/rh_pressure_exchange_tap_lower.ml, RH/rh_pressure_tag_charge.ml).      *)
(*  - The dual of a pair a is rh_pair_dual a (the same site, the intercept   *)
(*    negated); the lowered dual rh_local_data_lowered_dual p D n a is the   *)
(*    dual of a with its intercept lowered by the charge                     *)
(*    &n * rh_local_data_beta p D; the value of a pair a at x is             *)
(*    rh_pair_eval a x.                                                      *)
(*  - Admissible pricings are rh_local_data_admissible r k p D t P H; the    *)
(*    comparison of f and g is rh_local_data_rel r k p D f g; for all large  *)
(*    t is written out: ?t0. !t. t0 <= t ==> ...; the sum of an extended     *)
(*    real with a real e is lib_ereal_add with lib_ereal e.                  *)
(*  - The graded law is not a hypothesis (it is the theorem RH_GRADED_LAW of *)
(*    RH/rh_pressure_sector_proof.ml, which the proofs cite at the field     *)
(*    type B). The typing is explicit: ring_char k = 0, prime p,             *)
(*    rh_local_data_valid r k p D, the index set Ys a FINITE set of idx;     *)
(*    systems, signals and weights are typed.                                *)
(*  - Internal lemmas: RH_EXCHANGE_PRESSURE_SHARE_READ, _LOG_MULTIPLIER      *)
(*    (with _V_MARKED), _PERTURBED (through the diagonal law with slack,     *)
(*    RH_GRADED_PRESSURE_DIAGONAL), with _PAIR_ZERO, _MASK_FIELDS,           *)
(*    _PHASE_FIELDS, _MAP_FIELDS (the fields of rh_bose_map; it stands in    *)
(*    RH/rh_pressure_bose_defs.ml), _MASK_BOSE, _PHASE_BOSE, _SPLIT_EQ,      *)
(*    _ARRAY_FIELDS, _ARRAY_GRADED, _MULTIPLIER_IN, _LOWERED_B, _EREAL,      *)
(*    _SMALL and _SWAP_UNIT (RH_PRESSURE_EXCHANGE_SWAP_BLOCK for the block   *)
(*    {ixunit}); RH_LOCAL_DATA_REL_STEP is one step of a comparison chain.   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_defs.ml";;
needs "RH/rh_pressure_exchange_sides.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_exchange_diagonal.ml";;
needs "RH/rh_pressure_exchange_tap_lower.ml";;
needs "RH/rh_pressure_tag_charge.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Dual pairs.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_pair_dual = new_definition
 `rh_pair_dual (a:real^(2,1)finite_sum) =
    rh_pair_mk (rh_pair_site a) (--(rh_pair_b a))`;;

let RH_PAIR_DUAL_SITE = prove
 (`!a. rh_pair_site (rh_pair_dual a) = rh_pair_site a`,
  REWRITE_TAC[rh_pair_dual; RH_PAIR_MK_PROJ]);;

let RH_PAIR_DUAL_B = prove
 (`!a. rh_pair_b (rh_pair_dual a) = --(rh_pair_b a)`,
  REWRITE_TAC[rh_pair_dual; RH_PAIR_MK_PROJ]);;

let RH_PAIR_DUAL_DUAL = prove
 (`!a. rh_pair_dual (rh_pair_dual a) = a`,
  REWRITE_TAC[rh_pair_dual; RH_PAIR_MK_PROJ; REAL_NEG_NEG]);;

let RH_PAIR_DUAL_NEG = prove
 (`!a x. rh_pair_eval (rh_pair_dual a) (--x) = --(rh_pair_eval a x)`,
  REWRITE_TAC[rh_pair_dual; RH_PAIR_APPLY_DEF; RH_PAIR_MK_PROJ; DOT_RNEG] THEN
  REAL_ARITH_TAC);;

let rh_local_data_lowered_dual = new_definition
 `rh_local_data_lowered_dual (p:num) (D:(A,B)rh_local_data) (n:num)
                             (a:real^(2,1)finite_sum) =
    rh_pair_dual (a + rh_pair_mk (vec 0) (--(&n * rh_local_data_beta p D)))`;;

let RH_LOCAL_DATA_LOWERED_DUAL_SITE = prove
 (`!p (D:(A,B)rh_local_data) n a.
        rh_pair_site (rh_local_data_lowered_dual p D n a) = rh_pair_site a`,
  REWRITE_TAC[rh_local_data_lowered_dual; RH_PAIR_DUAL_SITE; RH_PAIR_ADD_SITE;
              RH_PAIR_MK_PROJ; VECTOR_ADD_RID]);;

let RH_LOCAL_DATA_LOWERED_DUAL_ZERO = prove
 (`!p (D:(A,B)rh_local_data) a.
        rh_local_data_lowered_dual p D 0 a = rh_pair_dual a`,
  REWRITE_TAC[rh_local_data_lowered_dual; REAL_MUL_LZERO; REAL_NEG_0;
              RH_BOSE_PAIR_MK_ZERO; VECTOR_ADD_RID]);;

let RH_LOCAL_DATA_LOWERED_DUAL_NEG = prove
 (`!p (D:(A,B)rh_local_data) n a x.
        rh_pair_eval (rh_local_data_lowered_dual p D n a) (--x) =
        &n * rh_local_data_beta p D - rh_pair_eval a x`,
  ASM_SMT_TAC[rh_local_data_lowered_dual; RH_PAIR_DUAL_NEG; RH_PAIR_ADD_APPLY; RH_PAIR_MK_APPLY;
    DOT_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Cold exchange.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_EXCHANGE_PRESSURE_PHASE_FIELDS = prove
 (`!(r:A ring) TT b Ys s.
        rh_bose_label (rh_bose_phase_side r TT b Ys s) = rh_bose_label TT /\
        rh_bose_l (rh_bose_phase_side r TT b Ys s) = rh_bose_l TT /\
        rh_bose_x (rh_bose_phase_side r TT b Ys s) = ixsum (rh_bose_x TT) {ixunit} /\
        rh_bose_i (rh_bose_phase_side r TT b Ys s) = ixsum (rh_bose_i TT) Ys /\
        (!x. x IN rh_bose_x TT
             ==> rh_bose_row (rh_bose_phase_side r TT b Ys s) (ixinl x) =
                 rh_bose_row TT x) /\
        rh_bose_row (rh_bose_phase_side r TT b Ys s) (ixinr ixunit) = b /\
        (!i. i IN rh_bose_i TT
             ==> rh_bose_loc (rh_bose_phase_side r TT b Ys s) (ixinl i) =
                 rh_bose_loc TT i) /\
        (!y. y IN Ys ==> rh_bose_loc (rh_bose_phase_side r TT b Ys s) (ixinr y) = s y)`,
  SIMP_TAC[rh_bose_phase_side; rh_bose_add_taps; rh_bose_add_rows; rh_bose_label; rh_bose_l;
    rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; IN_SING;
    TR_BASIC_IXCASE]);;

let RH_EXCHANGE_PRESSURE_MASK_FIELDS = prove
 (`!(r:A ring) TT a Ys rw z.
        rh_bose_label (rh_bose_mask_side r TT a Ys rw z) = rh_bose_label TT /\
        rh_bose_l (rh_bose_mask_side r TT a Ys rw z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_mask_side r TT a Ys rw z) = ixsum (rh_bose_x TT) Ys /\
        rh_bose_i (rh_bose_mask_side r TT a Ys rw z) = ixsum (rh_bose_i TT) {ixunit} /\
        (!x. x IN rh_bose_x TT
             ==> rh_bose_row (rh_bose_mask_side r TT a Ys rw z) (ixinl x) =
                 rh_bose_row TT x) /\
        (!y. y IN Ys ==> rh_bose_row (rh_bose_mask_side r TT a Ys rw z) (ixinr y) = rw y) /\
        (!i. i IN rh_bose_i TT
             ==> rh_bose_loc (rh_bose_mask_side r TT a Ys rw z) (ixinl i) =
                 rh_bose_loc TT i) /\
        rh_bose_loc (rh_bose_mask_side r TT a Ys rw z) (ixinr ixunit) = a`,
  SIMP_TAC[rh_bose_mask_side; rh_bose_add_tap; rh_bose_add_taps; rh_bose_add_rows; rh_bose_label;
    rh_bose_l; rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM;
    IN_SING; TR_BASIC_IXCASE]);;

let RH_EXCHANGE_PRESSURE_ARRAY_FIELDS = prove
 (`!(r:A ring) (k:B ring) D TT t a Ys rw z w n b s.
        rh_graded_label (rh_local_data_mask_array r k D TT t a Ys rw z w) =
          rh_bose_label TT /\
        rh_graded_l (rh_local_data_mask_array r k D TT t a Ys rw z w) = rh_bose_l TT /\
        rh_graded_x (rh_local_data_mask_array r k D TT t a Ys rw z w) =
          ixsum (rh_bose_x TT) Ys /\
        rh_graded_i (rh_local_data_mask_array r k D TT t a Ys rw z w) =
          ixsum (rh_bose_i TT) {ixunit} /\
        rh_graded_degrees (rh_local_data_mask_array r k D TT t a Ys rw z w) =
          rh_graded_degs (ixsum (rh_bose_x TT) Ys) (ixsum (rh_bose_i TT) {ixunit}) /\
        rh_graded_row (rh_local_data_mask_array r k D TT t a Ys rw z w) =
          (\x. rh_pair_site (rh_bose_row (rh_bose_mask_side r TT a Ys rw z) x)) /\
        rh_graded_tap (rh_local_data_mask_array r k D TT t a Ys rw z w) =
          (\i. rh_pair_site (rh_bose_loc (rh_bose_mask_side r TT a Ys rw z) i)) /\
        rh_graded_label (rh_local_data_phase_array r k D TT t n b Ys s z w) =
          rh_bose_label TT /\
        rh_graded_l (rh_local_data_phase_array r k D TT t n b Ys s z w) = rh_bose_l TT /\
        rh_graded_x (rh_local_data_phase_array r k D TT t n b Ys s z w) =
          ixsum (rh_bose_x TT) {ixunit} /\
        rh_graded_i (rh_local_data_phase_array r k D TT t n b Ys s z w) =
          ixsum (rh_bose_i TT) Ys /\
        rh_graded_degrees (rh_local_data_phase_array r k D TT t n b Ys s z w) =
          rh_graded_degs (ixsum (rh_bose_x TT) {ixunit}) (ixsum (rh_bose_i TT) Ys) /\
        rh_graded_row (rh_local_data_phase_array r k D TT t n b Ys s z w) =
          (\x. rh_pair_site (rh_bose_row (rh_bose_phase_side r TT b Ys s) x)) /\
        rh_graded_tap (rh_local_data_phase_array r k D TT t n b Ys s z w) =
          (\i. rh_pair_site (rh_bose_loc (rh_bose_phase_side r TT b Ys s) i))`,
  REWRITE_TAC[rh_local_data_mask_array; rh_local_data_phase_array; rh_bose_graded; rh_graded_label;
    rh_graded_l; rh_graded_x; rh_graded_i; rh_graded_degrees; rh_graded_row; rh_graded_tap;
    GSYM rh_bose_l; RH_EXCHANGE_PRESSURE_MAP_FIELDS; RH_EXCHANGE_PRESSURE_MASK_FIELDS;
    RH_EXCHANGE_PRESSURE_PHASE_FIELDS]);;

let RH_EXCHANGE_PRESSURE_MASK_BOSE = prove
 (`!(r:A ring) TT a Ys rw z.
        rh_bose r TT /\ FINITE Ys /\ z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose r (rh_bose_mask_side r TT a Ys rw z)`,
  ASM_SMT_TAC[rh_bose_mask_side; RH_BOSE_ADD_TAP; RH_BOSE_ADD_ROWS; rh_bose_signals;
    rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x; RING_SUB; RING_SUM;
    RH_BOSE_REINDEX_SIGNAL_INL]);;

let RH_EXCHANGE_PRESSURE_ARRAY_GRADED = prove
 (`!(r:A ring) (k:B ring) p D TT t a Ys rw n b s z w.
        rh_local_data_valid r k p D /\ rh_bose r TT /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\ FINITE Ys /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_graded k (rh_local_data_phase_array r k D TT t n b Ys s z w) /\
            rh_graded k (rh_local_data_mask_array r k D TT t a Ys rw z w)`,
  ASM_SMT_TAC[rh_local_data_valid; rh_local_data_phase_array; rh_local_data_mask_array;
    RH_BOSE_GRADED; RH_EXCHANGE_PRESSURE_MAP_FIELDS; RH_EXCHANGE_PRESSURE_PHASE_FIELDS;
    RH_EXCHANGE_PRESSURE_MASK_FIELDS; TR_BASIC_FINITE_IXSUM; FINITE_SING; RH_BOSE_MAP;
    RH_LOCAL_DATA_SIDES_PHASE_VALID; RH_EXCHANGE_PRESSURE_MASK_BOSE]);;

let RH_EXCHANGE_PRESSURE_MULTIPLIER_IN = prove
 (`!(r:A ring) (k:B ring) p D n Ys d.
        rh_local_data_valid r k p D
        ==> rh_local_data_multiplier k D n Ys d IN ring_carrier k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_multiplier] THEN
  ASM_MESON_TAC[RING_MUL; RING_PRODUCT; RING_INV; RH_LOCAL_DATA_SIDES_MARKED_IN]);;

let RH_LOCAL_DATA_EXCHANGE_COLD = prove
 (`!(r:A ring) (k:B ring) p D P H t TT a Ys rw n z w.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_admissible r k p D t P H /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Ys /\ z IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_press k (rh_bose_mask_side r TT a Ys rw z) H t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_bose_press k
              (rh_bose_phase_side r TT (rh_pair_dual a) Ys
                 (\y. rh_pair_dual (rw y))) H t
              (rh_local_data_phase_weight r k (rh_bose_l TT) (rh_bose_x TT) D n
                 z w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_PRESS_MASK_SIDE; RH_LOCAL_DATA_PRESS_PHASE_SIDE] THEN
  MATCH_MP_TAC RH_GRADED_LAWS_DIAGONAL_EQ THEN
  MAP_EVERY EXISTS_TAC [`rh_pricing_v (H:pricing)`;
    `rh_pressure_exchange_swap (rh_bose_x (TT:(A)rh_bose)) Ys (rh_bose_i TT) {ixunit}`;
    `rh_local_data_multiplier (k:B ring) (D:(A,B)rh_local_data) n Ys`] THEN
  SUBGOAL_THEN `rh_plane_price (k:B ring) (rh_pricing_v (H:pricing)) (rh_pricing_price H)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_EXCHANGE_PRESSURE_ARRAY_FIELDS; RH_PRESSURE_EXCHANGE_SWAP; RH_GRADED_LAW;
               RH_EXCHANGE_PRESSURE_ARRAY_GRADED; RH_LOCAL_DATA_MULTIPLIER_NE_ZERO] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_LOCAL_DATA_PURE_MULTIPLIER THEN
    ASM_SMT_TAC[RH_EXCHANGE_PRESSURE_ARRAY_FIELDS; rh_bose];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SIMP_RULE[rh_graded_degrees] RH_PRESSURE_EXCHANGE_DEGREE_VIEW_SWAP) THEN
    SIMP_TAC[RH_EXCHANGE_PRESSURE_ARRAY_FIELDS; RH_EXCHANGE_PRESSURE_MASK_FIELDS;
             RH_EXCHANGE_PRESSURE_PHASE_FIELDS; IN_SING; RH_PAIR_DUAL_SITE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_ARRAY_EXCHANGE];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PRESSURE_EXCHANGE_FORALL_MASK_DEGREE THEN
  MAP_EVERY X_GEN_TAC [`d:(idx->num)#(idx->num)`; `jj:idx->num`; `j0:num`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_SIDES_SWAP_UNIT; RH_EXCHANGE_PRESSURE_MULTIPLIER_IN;
               RH_LOCAL_DATA_MULTIPLIER_NE_ZERO; rh_triv_av; LOG_1; REAL_ADD_RID] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_ARRAY_SCORE_DIFF; RH_PAIR_DUAL_B; REAL_ADD_RINV; REAL_MUL_RZERO;
    real_div; REAL_MUL_LZERO; SUM_0; REAL_SUB_REFL]);;
(* ------------------------------------------------------------------------- *)
(* Thermal exchange.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_EXCHANGE_PRESSURE_EREAL = prove
 (`!x y z c d e.
        lib_ereal_le x (lib_ereal_add y (lib_ereal d)) /\
        lib_ereal_le y (lib_ereal_add z (lib_ereal c)) /\ c + d <= e
        ==> lib_ereal_le x (lib_ereal_add z (lib_ereal e))`,
  LIB_EREAL_ARITH_TAC);;

let RH_LOCAL_DATA_REL_TRANS_LEFT = prove
 (`!(r:A ring) (k:B ring) p D f g f'.
        rh_local_data_rel r k p D f g /\
        (!e. &0 < e
             ==> ?t0. !t. t0 <= t
                          ==> !P H. rh_local_data_admissible r k p D t P H
                                    ==> lib_ereal_le (f' P t)
                                          (lib_ereal_add (f P t) (lib_ereal e)))
        ==> rh_local_data_rel r k p D f' g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_rel] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`)) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `t1:real`) THEN DISCH_THEN(X_CHOOSE_TAC `t2:real`) THEN
  EXISTS_TAC `max t1 t2` THEN REWRITE_TAC[REAL_MAX_LE] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[RH_EXCHANGE_PRESSURE_EREAL; REAL_ARITH `e / &2 + e / &2 <= e`]);;

let RH_LOCAL_DATA_REL_STEP = prove
 (`!(r:A ring) (k:B ring) p D f g f' g'.
        rh_local_data_rel r k p D f g /\
        (!e. &0 < e
             ==> ?t0. !t. t0 <= t
                          ==> !P H. rh_local_data_admissible r k p D t P H
                                    ==> lib_ereal_le (f' P t)
                                          (lib_ereal_add (f P t) (lib_ereal e))) /\
        (!t P H. rh_local_data_admissible r k p D t P H
                 ==> lib_ereal_le (g H t) (g' H t))
        ==> rh_local_data_rel r k p D f' g'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RH_LOCAL_DATA_REL_TRANS_LEFT) ASSUME_TAC) THEN
  ASM_SMT_TAC[RH_LOCAL_DATA_REL_MONO; LIB_EREAL_LE_REFL]);;

let RH_EXCHANGE_PRESSURE_SMALL = prove
 (`!C e t. &0 < e /\ max (&1) ((&2 * C) / e) <= t ==> &0 < t /\ C / t <= e / &2`,
  ASM_SMT_TAC[REAL_MAX_LE; REAL_LE_LDIV_EQ]);;

let RH_EXCHANGE_PRESSURE_LOWERED_B = prove
 (`!p (D:(A,B)rh_local_data) n a.
        rh_pair_b (rh_local_data_lowered_dual p D n a) =
        &n * rh_local_data_beta p D - rh_pair_b a`,
  ASM_SMT_TAC[rh_local_data_lowered_dual; RH_PAIR_DUAL_B; RH_PAIR_ADD_B; RH_PAIR_MK_PROJ]);;

let RH_EXCHANGE_PRESSURE_V_MARKED = prove
 (`!(r:A ring) (k:B ring) p D v n j.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        absolute_value k v
        ==> rh_local_data_marked_coeff k D n j IN ring_carrier k /\
            rh_local_data_row_factor k D n j IN ring_carrier k /\
            v (rh_local_data_row_factor k D n j) =
            v (rh_local_data_marked_coeff k D n j) /\
            &0 < v (rh_local_data_marked_coeff k D n j) /\
            log (v (rh_local_data_marked_coeff k D n j)) =
            log (v (rh_local_data_coeff k D j)) +
            &j * (&n * log (v (rh_local_data_s D)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_local_data_s (D:(A,B)rh_local_data) IN ring_carrier (k:B ring) /\
    ~(rh_local_data_s D = ring_0 k) /\ ~(ring_1 k = ring_0 k) /\
    rh_local_data_coeff k D j IN ring_carrier k /\
    ~(rh_local_data_coeff k D j = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_local_data_valid; RH_LOCAL_DATA_S_NE_ZERO; FIELD_NONTRIVIAL;
                  RH_LOCAL_DATA_SIDES_COEFF_IN; RH_LOCAL_DATA_COEFF_NE_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_SIDES_MARKED_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_local_data_row_factor; ABSOLUTE_VALUE_MUL; RING_POW; RING_NEG; RING_1;
      ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_1; REAL_POW_ONE; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (v:B->real) (rh_local_data_coeff k (D:(A,B)rh_local_data) j) /\
                &0 < v (rh_local_data_s D)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_local_data_marked_coeff; ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW;
    REAL_LT_MUL; REAL_POW_LT; LOG_MUL; LOG_POW] THEN
  REAL_ARITH_TAC);;

let RH_EXCHANGE_PRESSURE_LOG_MULTIPLIER = prove
 (`!(r:A ring) (k:B ring) p D v n Xs Is Ys d j0 jy.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        absolute_value k v /\ FINITE Ys /\ d IN rh_graded_degs Xs Is /\
        (!y. ~(y IN Ys) ==> jy y = 0)
        ==> log (v (rh_local_data_multiplier k D n Ys
                      (rh_graded_split_symm Xs {ixunit} Is Ys (d,((\u. j0),jy))))) =
            sum Ys (\y. log (v (rh_local_data_coeff k D (jy y))) +
                        &(jy y) * (&n * log (v (rh_local_data_s D)))) -
            (log (v (rh_local_data_coeff k D j0)) +
             &j0 * (&n * log (v (rh_local_data_s D))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_MULTIPLIER_BLOCK] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`; `v:B->real`; `n:num`]
    RH_EXCHANGE_PRESSURE_V_MARKED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_PRODUCT; RING_INV; ABSOLUTE_VALUE_INV;
    ABSOLUTE_VALUE_RING_PRODUCT; FIELD_NONTRIVIAL; LOG_MUL; REAL_LT_INV_EQ; LOG_INV; LOG_PRODUCT;
    PRODUCT_POS_LT; GSYM real_sub]);;

let RH_EXCHANGE_PRESSURE_PERTURBED = prove
 (`!(r:A ring) (k:B ring) p D P H t TT a Ys rw n z w h C.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_admissible r k p D t P H /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Ys /\ z IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        (!j. --(log (rh_pricing_v P (rh_local_data_coeff k D j))) <= (h * &j + C) / t)
        ==> lib_ereal_le
              (rh_bose_press k
                 (rh_bose_mask_side r TT (rh_pair_mk (rh_pair_site a) (rh_pair_b a - h))
                    Ys rw z) P t
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
              (lib_ereal_add
                 (rh_bose_press k
                    (rh_bose_phase_side r TT (rh_local_data_lowered_dual p D n a) Ys
                       (\y. rh_local_data_lowered_dual p D n (rw y))) P t
                    (rh_local_data_phase_weight r k (rh_bose_l TT) (rh_bose_x TT) D n
                       z w))
                 (lib_ereal (C / t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "hC")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_PRESS_MASK_SIDE; RH_LOCAL_DATA_PRESS_PHASE_SIDE] THEN
  SUBGOAL_THEN
   `rh_plane_price (k:B ring)
      (rh_pricing_v (P:pricing))
      (rh_pricing_price P) /\
    absolute_value k (rh_pricing_v P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_pricing; RH_LOCAL_DATA_ADMISSIBLE_ABS]; ALL_TAC] THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_DIAGONAL THEN
  MAP_EVERY EXISTS_TAC [`rh_pricing_v (P:pricing)`;
    `rh_pressure_exchange_swap (rh_bose_x (TT:(A)rh_bose)) Ys (rh_bose_i TT) {ixunit}`;
    `rh_local_data_multiplier (k:B ring) (D:(A,B)rh_local_data) n Ys`] THEN
  ASM_SIMP_TAC[RH_EXCHANGE_PRESSURE_ARRAY_FIELDS; RH_PRESSURE_EXCHANGE_SWAP; RH_VIEW_LE_REFL;
               RH_EXCHANGE_PRESSURE_ARRAY_GRADED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_LOCAL_DATA_PURE_MULTIPLIER THEN
    ASM_SMT_TAC[RH_EXCHANGE_PRESSURE_ARRAY_FIELDS; rh_bose];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SIMP_RULE[rh_graded_degrees] RH_PRESSURE_EXCHANGE_DEGREE_VIEW_SWAP) THEN
    SIMP_TAC[RH_EXCHANGE_PRESSURE_ARRAY_FIELDS; RH_EXCHANGE_PRESSURE_MASK_FIELDS;
             RH_EXCHANGE_PRESSURE_PHASE_FIELDS; IN_SING; RH_LOCAL_DATA_LOWERED_DUAL_SITE;
               RH_PAIR_MK_PROJ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_ARRAY_EXCHANGE];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC RH_PRESSURE_EXCHANGE_FORALL_MASK_DEGREE THEN
  MAP_EVERY X_GEN_TAC [`d:(idx->num)#(idx->num)`; `jj:idx->num`; `j0:num`] THEN
  STRIP_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_SIDES_SWAP_UNIT; RH_EXCHANGE_PRESSURE_LOG_MULTIPLIER;
               RH_LOCAL_DATA_ADMISSIBLE_HOT_S; SUM_ADD] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a + x <= b + c <=> (a - b) + x <= c`] THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_ARRAY_SCORE_DIFF; RH_EXCHANGE_PRESSURE_LOWERED_B; RH_PAIR_MK_PROJ;
    real_div; REAL_ARITH `(x * (a + (m * be - a))) * it = x * m * be * it`] THEN
  SUBGOAL_THEN
   `sum Ys (\y. log (rh_pricing_v (P:pricing)
                   (rh_local_data_coeff (k:B ring) (D:(A,B)rh_local_data) ((jj:idx->num) y)))) <= &0`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sum (Ys:idx->bool) (\y. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[SUM_0; REAL_LE_REFL]] THEN
    ASM_SMT_TAC[SUM_LE; LOG_1; LOG_MONO_LE_IMP; ABSOLUTE_VALUE_POS_LT; RH_LOCAL_DATA_SIDES_COEFF_IN;
      RH_LOCAL_DATA_COEFF_NE_ZERO; RH_LOCAL_DATA_ADMISSIBLE_COEFF_LE_ONE];
    ALL_TAC] THEN
  USE_THEN "hC" (MP_TAC o SPEC `j0:num`) THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;
let RH_EXCHANGE_PRESSURE_SHARE_READ = prove
 (`!(r:A ring) TT z g Ys rw c.
        rh_bose r TT /\ FINITE Ys /\ z IN ring_carrier (rh_bose_signals r TT) /\
        rh_bose_read r TT z g /\ c < rh_pl_fun g (vec 0) /\
        (!y. y IN Ys ==> c < rh_pair_b (rw y))
        ==> ?f. c < rh_pl_fun f (vec 0) /\
                rh_bose_read r (rh_bose_add_rows r TT Ys rw)
                  (ring_sub (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                     (rh_signal_rename r (rh_bose_l TT) ixinl z)
                     (ring_sum (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                        Ys (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
                  f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_add_rows r TT Ys rw) /\
                rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
                rh_bose_signals r (rh_bose_add_rows r TT Ys rw) =
                rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sig"))) THENL
   [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; rh_bose_signals; rh_bose_add_rows; rh_bose_l; rh_bose_label;
      rh_bose_x];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (z:idx->(idx->num)->A) IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_REINDEX_SIGNAL_INL; GSYM rh_bose_signals]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. FINITE s
        ==> s SUBSET Ys
            ==> ?f. c < rh_pl_fun f (vec 0) /\
                    rh_bose_read (r:A ring) (rh_bose_add_rows r TT Ys rw)
                      (ring_sub (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                         (rh_signal_rename r (rh_bose_l TT) ixinl z)
                         (ring_sum (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
                            s (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
                      f`
  (MP_TAC o SPEC `Ys:idx->bool`) THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `g:pl` THEN
      ASM_SMT_TAC[RING_SUM_CLAUSES; RING_SUB_RZERO; RH_BOSE_EMBEDS_READ; RH_BOSE_EMBEDS_ADD_ROWS];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:idx`; `s:idx->bool`] THEN REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
    REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:pl` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `rh_pl_inf f (rh_pair_pl ((rw:idx->real^(2,1)finite_sum) y))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_PL_INF_APPLY; RH_PAIR_PL_APPLY; RH_PAIR_APPLY_DEF; DOT_RZERO; REAL_ADD_LID;
        REAL_LT_MIN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; RING_SUM; RING_RULE
     `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
      ==> ring_sub r a (ring_add r b c) = ring_sub (r:A ring) (ring_sub r a c) b`] THEN
    USE_THEN "sig" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_BOSE_READ_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL RH_BOSE_READ_RULES)) THEN
    MP_TAC(ISPECL [`r:A ring`; `rh_bose_add_rows (r:A ring) TT Ys rw`; `ixinr (y:idx)`]
      RH_BOSE_TAPS_ROW_RULE) THEN
    ASM_SIMP_TAC[rh_bose_add_rows; rh_bose_x; rh_bose_row; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM;
      TR_BASIC_IXCASE];
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

let RH_LOCAL_DATA_EXCHANGE_HOT = prove
 (`!(r:A ring) (k:B ring) p D TT z g a Ys rw n w.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Ys /\ z IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_bose_read r TT z g /\ rh_pair_b a < rh_pl_fun g (vec 0) /\
        (!y. y IN Ys ==> rh_pair_b a < rh_pair_b (rw y))
        ==> !e. &0 < e
                ==> ?t0. !t. t0 <= t
                       ==> !P H. rh_local_data_admissible r k p D t P H
                             ==> lib_ereal_le
                                   (rh_bose_press k
                                      (rh_bose_mask_side r TT a Ys rw z) P t
                                      (rh_bose_weight_rename k (rh_bose_l TT)
                                         ixinl w))
                                   (lib_ereal_add
                                      (rh_bose_press k
                                         (rh_bose_phase_side r TT
                                            (rh_local_data_lowered_dual p D n a)
                                            Ys
                                            (\y. rh_local_data_lowered_dual p D
                                                   n (rw y))) P t
                                         (rh_local_data_phase_weight r k
                                            (rh_bose_l TT) (rh_bose_x TT) D n
                                            z w))
                                      (lib_ereal e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `z:idx->(idx->num)->A`; `g:pl`;
                 `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`;
                 `rh_pair_b (a:real^(2,1)finite_sum)`] RH_EXCHANGE_PRESSURE_SHARE_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:pl` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `z' = ring_sub (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                     (ixsum (rh_bose_x TT) Ys))
           (rh_signal_rename r (rh_bose_l TT) ixinl (z:idx->(idx->num)->A))
           (ring_sum (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys))
              Ys (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))` THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_add_rows r TT Ys rw) /\
    FINITE (rh_bose_l (rh_bose_add_rows r TT Ys rw)) /\
    FINITE (rh_bose_x (rh_bose_add_rows r TT Ys rw)) /\
    rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
    rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys /\
    (z':idx->(idx->num)->A) IN ring_carrier (rh_bose_signals r (rh_bose_add_rows r TT Ys rw))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ADD_ROWS; rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x;
     rh_bose_signals; TR_BASIC_FINITE_IXSUM; RING_SUB; RING_SUM; RH_BOSE_REINDEX_SIGNAL_INL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_add_rows (r:A ring) TT Ys rw`; `a:real^(2,1)finite_sum`;
                 `z':idx->(idx->num)->A`; `f:pl`; `e / &2`]
    (INST_TYPE [`:B`,`:B`] RH_BOSE_PRESS_ADD_TAP_LOWER)) THEN
  ASM_SIMP_TAC[REAL_HALF; rh_bose_mask_side] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`; `h:real`]
    RH_LOCAL_DATA_LOG_COEFF_BOUND) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max (&1) ((&2 * C) / e)` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_EXCHANGE_PRESSURE_SMALL) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  MATCH_MP_TAC RH_EXCHANGE_PRESSURE_EREAL THEN
  EXISTS_TAC
   `rh_bose_press (k:B ring)
      (rh_bose_mask_side (r:A ring) TT (rh_pair_mk (rh_pair_site a) (rh_pair_b a - h))
         Ys rw z) P t
      (rh_bose_weight_rename k (rh_bose_l (TT:(A)rh_bose)) ixinl (w:idx->(idx->num)->B))` THEN
  MAP_EVERY EXISTS_TAC [`C / t`; `e / &2`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_bose_mask_side] THEN USE_THEN "low" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[rh_bose_weights] THEN
    ASM_SIMP_TAC[RH_BOSE_REINDEX_WEIGHT_INL; GSYM rh_bose_weights];
    ASM_SIMP_TAC[RH_EXCHANGE_PRESSURE_PERTURBED];
    ASM_REAL_ARITH_TAC]);;
