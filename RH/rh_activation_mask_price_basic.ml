(* ========================================================================= *)
(* Real-valuedness and basic properties of the mask price. With profiles     *)
(* negative at zero the normalized pressure is real: bounded above by the    *)
(* mask law (with the read from the full label at zero) and below by the     *)
(* central price; the price of an empty family is the central price.         *)
(*                                                                           *)
(*   RH_PRICING_MASK_PRICE_EMPTY       the price of an empty family          *)
(*   RH_PRICING_COE_MASK_PRICE         the normalized pressure is real       *)
(*   RH_PRICING_CENTER_LE_MASK_PRICE   the central price is a lower bound    *)
(*   RH_PRICING_PRESS_MASK_BOSE        the pressure of rh_view_mask_bose:    *)
(*                                     the mask price plus the dummy costs   *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_defs.ml,                            *)
(* RH/rh_pressure_mask_law.ml). The coefficient ring is r:A ring, the        *)
(* pricing field is k:B ring, the pricing is a triple pr with                *)
(* rh_pricing r k pr; its central price at V is                              *)
(* rh_price_center k (rh_pricing_price pr) V. Labels: the FINITE nonempty    *)
(* carrier of V:(real^2)view; the masks are indexed by a FINITE set As of    *)
(* idx (the empty family: As = {}); masks M:idx->rh_mask valid on As,        *)
(* signals x:idx->idx->A with values in the carrier of r on As and the       *)
(* labels. That the profiles are negative at zero is                         *)
(* rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0 on As. A real number is    *)
(* made an extended real by lib_ereal; the normalized pressure and the       *)
(* pressure of rh_view_mask_bose r V As M x are taken with the weight        *)
(* ring_1 of the weight rings (rh_bose_weights); the sums over the masks     *)
(* are sums over As.                                                         *)
(* The mask law and the Bose law are not hypotheses: the theorems            *)
(* RH_MASK_LAW (RH/rh_pressure_mask_proof.ml; its second conjunct, the       *)
(* upper bound for one mask) and RH_BOSE_LAW                                 *)
(* (RH/rh_pressure_bose_proof.ml) are cited. The lower bound and the         *)
(* finiteness of the masked pressure are the internal                        *)
(* RH_ACTIVATION_MASK_PRICE_BASIC_LOWER and _FINITE_AUX (the latter by       *)
(* induction on the FINITE set As, splitting off one mask and bounding it by *)
(* the mask law with the read of the constant signal at zero).               *)
(* Auxiliary lemmas (congruences of masked systems in the masks and signals  *)
(* on the index set): RH_ACTIVATION_MASK_PRICE_BASIC_ADD_TAPS_CONG,          *)
(* _ADD_ROWS_CONG, _MASKS_CONG and _NORM_PRESS_CONG;                         *)
(* facts on extended reals _EREAL_COE, _SUB_NE_TOP, _ADD_NE_TOP,             *)
(* _LE_NE_TOP, _SUB_ADD; _PRESS_EMPTY (the empty system has the central      *)
(* price), _READ_CENTER (a constant signal is read with the zero pair),      *)
(* _WEIGHT_ONE (the renamed weight one is the weight one of the masked       *)
(* system).                                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_mask_price_defs.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_mask_compare.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
needs "RH/rh_pressure_mask_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_MASK_PRICE_BASIC_ADD_TAPS_CONG = prove
 (`!(TT:(A)rh_bose) J (a:idx->real^(2,1)finite_sum) a'
    (z:idx->idx->(idx->num)->A) z'.
        (!t. t IN J ==> a t = a' t /\ z t = z' t)
        ==> rh_bose_add_taps TT J a z = rh_bose_add_taps TT J a' z'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_add_taps; injectivity "rh_bose"] THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_ADD_ROWS_CONG = prove
 (`!(r:A ring) (TT:(A)rh_bose) Ys (rw:idx->real^(2,1)finite_sum) rw'.
        (!y. y IN Ys ==> rw y = rw' y)
        ==> rh_bose_add_rows r TT Ys rw = rh_bose_add_rows r TT Ys rw'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_add_rows; injectivity "rh_bose"] THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_MASKS_CONG = prove
 (`!(r:A ring) (TT:(A)rh_bose) (As:idx->bool) (M:idx->rh_mask) M'
    (z:idx->idx->(idx->num)->A) z'.
        (!i. i IN As ==> M i = M' i /\ z i = z' i)
        ==> rh_bose_masks r TT As M z = rh_bose_masks r TT As M' z'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i)) =
                ixsigma As (\i. rh_mask_y (M' i)) /\
                ixsigma As (\i. rh_mask_tap ((M:idx->rh_mask) i)) =
                ixsigma As (\i. rh_mask_tap (M' i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXSIGMA];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_bose_masks] THEN
  SUBGOAL_THEN
   `rh_bose_add_rows (r:A ring) (TT:(A)rh_bose)
      (ixsigma As (\i. rh_mask_y (M' i)))
      (\y. rh_mask_row ((M:idx->rh_mask) (ixfst y)) (ixsnd y)) =
    rh_bose_add_rows r TT (ixsigma As (\i. rh_mask_y (M' i)))
      (\y. rh_mask_row (M' (ixfst y)) (ixsnd y))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_ADD_ROWS_CONG;
                TR_BASIC_IN_IXSIGMA; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_ADD_TAPS_CONG;
              TR_BASIC_IN_IXSIGMA; TR_BASIC_IXPAIR]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_NORM_PRESS_CONG = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose) pr t (As:idx->bool)
    (M:idx->rh_mask) M' (z:idx->idx->(idx->num)->A) z' w.
        (!i. i IN As ==> M i = M' i /\ z i = z' i)
        ==> rh_bose_norm_press r k TT pr t As M z w =
            rh_bose_norm_press r k TT pr t As M' z' w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_norm_press] THEN
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_MASKS_CONG; SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: facts on extended reals, the empty system, the read at  *)
(* zero, the finiteness of the masked pressure, the lower bound and the      *)
(* weight one after adding the mask rows.                                    *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_MASK_PRICE_BASIC_EREAL_COE = prove
 (`!a c. lib_ereal_le (lib_ereal c) a /\ ~(a = lib_ereal_top)
         ==> lib_ereal (lib_ereal_to_real a) = a`,
  ASM_SMT_TAC[LIB_EREAL_CASES; lib_ereal_le; lib_ereal_to_real]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_SUB_NE_TOP = prove
 (`!a c. ~(a = lib_ereal_top)
         ==> ~(lib_ereal_sub a (lib_ereal c) = lib_ereal_top)`,
  GEN_TAC THEN STRIP_ASSUME_TAC(SPEC `a:lib_ereal` LIB_EREAL_CASES) THEN
  ASM_REWRITE_TAC[lib_ereal_sub; lib_ereal_neg; lib_ereal_add;
                  LIB_EREAL_DISTINCT_ALL]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_ADD_NE_TOP = prove
 (`!a b c. ~(a = lib_ereal_top)
           ==> ~(lib_ereal_add (lib_ereal_add a (lib_ereal b)) (lib_ereal c) =
                 lib_ereal_top)`,
  GEN_TAC THEN STRIP_ASSUME_TAC(SPEC `a:lib_ereal` LIB_EREAL_CASES) THEN
  ASM_REWRITE_TAC[lib_ereal_add; LIB_EREAL_DISTINCT_ALL]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_LE_NE_TOP = prove
 (`!a b. lib_ereal_le a b /\ ~(b = lib_ereal_top) ==> ~(a = lib_ereal_top)`,
  ASM_SMT_TAC[lib_ereal_le]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_SUB_ADD = prove
 (`!a c. lib_ereal_add (lib_ereal_sub a (lib_ereal c)) (lib_ereal c) = a`,
  GEN_TAC THEN STRIP_ASSUME_TAC(SPEC `a:lib_ereal` LIB_EREAL_CASES) THEN
  ASM_REWRITE_TAC[lib_ereal_sub; lib_ereal_neg; lib_ereal_add;
    LIB_EREAL_INJ] THEN REAL_ARITH_TAC);;

let RH_ACTIVATION_MASK_PRICE_BASIC_PRESS_EMPTY = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> rh_bose_press k (rh_bose_empty V:(A)rh_bose) pr t
              (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose))) =
            lib_ereal (rh_price_center k (rh_pricing_price pr) V)`,
  ASM_SMT_TAC[RH_BOSE_LAW_AT_EMPTY_FIELD; RH_BOSE_LAW]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_READ_CENTER = prove
 (`!(r:A ring) (TT:(A)rh_bose) (z:idx->A).
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r)
        ==> rh_bose_read r TT (rh_signal_c r (rh_bose_l TT) z)
                         (rh_pair_pl (vec 0))`,
  SMT_TAC[RH_BOSE_READ_RULES; RH_BOSE_TAPS_CENTER]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_FINITE_AUX = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (M:idx->rh_mask) (x:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> !s. FINITE s
                ==> (!i. i IN s
                         ==> rh_mask_valid (M i) /\
                             rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0 /\
                             (!l. l IN rh_view_carrier V
                                  ==> x i l IN ring_carrier r))
                ==> ~(rh_bose_press k
                       (rh_bose_masks r (rh_bose_empty V:(A)rh_bose) s M
                          (\i. rh_signal_c r (rh_view_carrier V) (x i))) pr t
                       (rh_bose_weight_rename k
                          (rh_bose_l (rh_bose_empty V:(A)rh_bose)) ixinl
                          (ring_1 (rh_bose_weights k
                                     (rh_bose_empty V:(A)rh_bose)))) =
                      lib_ereal_top)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY) THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PRESS_MASKS_EMPTY; FINITE_EMPTY; RING_1;
                RH_ACTIVATION_MASK_PRICE_BASIC_PRESS_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `s:idx->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "hs") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; DISCH_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_PRESS_MASKS_SPLIT o lhand o rand
    o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; RING_1; FINITE_EMPTY; RH_BOSE_SIGNAL_C_IN];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `((i:idx) INSERT s) DELETE i = s` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "hs" (STRIP_ASSUME_TAC o REWRITE_RULE[IN_INSERT] o SPEC `i:idx`) THEN
  ASM_SIMP_TAC[RH_SIGNAL_RENAME_C] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
      `rh_bose_masks (r:A ring) (rh_bose_empty V:(A)rh_bose) s M
        ((\i. rh_signal_c r (rh_view_carrier (V:(real^2)view))
                ((x:idx->idx->A) i)):idx->idx->(idx->num)->A)`;
      `rh_bose_weight_rename (k:B ring) (rh_view_carrier (V:(real^2)view)) ixinl
        (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose)))`;
      `(M:idx->rh_mask) i`;
      `rh_signal_c (r:A ring) (rh_view_carrier (V:(real^2)view))
         ((x:idx->idx->A) i):idx->(idx->num)->A`;
      `rh_pair_pl (vec 0)`] (CONJUNCT1(CONJUNCT2 RH_MASK_LAW))) THEN
  ASM_REWRITE_TAC[RH_BOSE_REINDEX_MASKS_PROJ] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_MASKS; IN_INSERT; RH_BOSE_SIGNAL_C_IN];
      ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; FINITE_EMPTY; TR_BASIC_FINITE_IXSIGMA;
                  rh_mask_valid];
      ASM_SMT_TAC[rh_bose_weights; RH_BOSE_REINDEX_MASKS_PROJ;
                  RH_BOSE_REINDEX_WEIGHT_INL; FINITE_EMPTY; RING_1];
      ASM_SMT_TAC[rh_bose_signals; RH_BOSE_REINDEX_MASKS_PROJ;
                  RH_BOSE_SIGNAL_C_IN];
      ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_READ_CENTER;
                  RH_BOSE_REINDEX_MASKS_PROJ];
      ASM_REWRITE_TAC[RH_PAIR_PL_APPLY; RH_PAIR_ZERO_APPLY]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_LE_NE_TOP;
    RH_ACTIVATION_MASK_PRICE_BASIC_ADD_NE_TOP]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_LOWER = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> lib_ereal_le
              (lib_ereal (rh_price_center k (rh_pricing_price pr) V))
              (rh_bose_norm_press r k (rh_bose_empty V:(A)rh_bose) pr t As M
                 (\i. rh_signal_c r (rh_view_carrier V) (x i))
                 (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose))))`,
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_PRESS_EMPTY;
    RH_BOSE_PRESS_LE_NORM_PRESS; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY;
    FINITE_EMPTY; RING_1; RH_BOSE_SIGNAL_C_IN]);;

let RH_ACTIVATION_MASK_PRICE_BASIC_WEIGHT_ONE = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose) As M z.
        FINITE (rh_bose_x TT)
        ==> rh_bose_weight_rename k (rh_bose_l TT) ixinl
              (ring_1 (rh_bose_weights k TT)) =
            ring_1 (rh_bose_weights k (rh_bose_masks r TT As M z))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_weights; RH_BOSE_REINDEX_MASKS_PROJ] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
  ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_PRICING_MASK_PRICE_EMPTY = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (M:idx->rh_mask) (x:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> rh_pricing_mask_price r k pr t V {} M x =
            rh_price_center k (rh_pricing_price pr) V`,
  ASM_SMT_TAC[rh_pricing_mask_price; RH_BOSE_NORM_PRESS_EMPTY;
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; FINITE_EMPTY; RING_1;
    RH_ACTIVATION_MASK_PRICE_BASIC_PRESS_EMPTY; lib_ereal_to_real]);;

let RH_PRICING_COE_MASK_PRICE = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> lib_ereal (rh_pricing_mask_price r k pr t V As M x) =
            rh_bose_norm_press r k (rh_bose_empty V:(A)rh_bose) pr t As M
              (\i. rh_signal_c r (rh_view_carrier V) (x i))
              (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose)))`,
  ASM_SMT_TAC[rh_pricing_mask_price; RH_ACTIVATION_MASK_PRICE_BASIC_EREAL_COE;
    RH_ACTIVATION_MASK_PRICE_BASIC_LOWER; rh_bose_norm_press;
    RH_ACTIVATION_MASK_PRICE_BASIC_SUB_NE_TOP;
    RH_ACTIVATION_MASK_PRICE_BASIC_FINITE_AUX]);;

let RH_PRICING_CENTER_LE_MASK_PRICE = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_price_center k (rh_pricing_price pr) V <=
            rh_pricing_mask_price r k pr t V As M x`,
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_LOWER; RH_PRICING_COE_MASK_PRICE;
    lib_ereal_le]);;

let RH_PRICING_PRESS_MASK_BOSE = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_bose_press k (rh_view_mask_bose r V As M x) pr t
              (ring_1 (rh_bose_weights k (rh_view_mask_bose r V As M x))) =
            lib_ereal (rh_pricing_mask_price r k pr t V As M x +
                       sum As (\i. rh_mask_dummy (M i) t))`,
  ASM_SMT_TAC[lib_ereal_add; RH_PRICING_COE_MASK_PRICE; rh_bose_norm_press;
    RH_ACTIVATION_MASK_PRICE_BASIC_SUB_ADD; rh_view_mask_bose;
    RH_ACTIVATION_MASK_PRICE_BASIC_WEIGHT_ONE;
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; FINITE_EMPTY]);;
