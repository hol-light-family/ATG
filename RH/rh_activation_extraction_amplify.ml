(* ========================================================================= *)
(* The shared-index amplification estimate at a finite scale. For a          *)
(* proposed copy (a lane: sensors S, box b, values w of the copied signal    *)
(* in the box set W, the copy site s and a bound d on the relevant sensor    *)
(* sites) each original system is combined with a catalyst and powers are    *)
(* taken; the source labels carry one interpolation index across the whole   *)
(* power, decoded by interpolation; additivity concludes. One catalyst per   *)
(* copy; the interpolation index is paid only once.                          *)
(*                                                                           *)
(*   rh_activation_extraction_lane_relevant S w d                            *)
(*                               the relevant sensors                        *)
(*   rh_activation_extraction_lane_catalyst S s                              *)
(*                               the catalysts                               *)
(*   rh_activation_extraction_lane_catalyst_price a pr t S b w s d           *)
(*                               the price of the catalyst system            *)
(*   RH_ACTIVATION_EXTRACTION_LANE_AMPLIFY                                   *)
(*                               the amplification inequality                *)
(*                                                                           *)
(* Encoding (RH/rh_activation_extraction_box.ml,                             *)
(* RH/rh_activation_extraction_tent.ml, RH/rh_activation_sensor_defs.ml,     *)
(* RH/rh_activation_mask_price_basic.ml).                                    *)
(*  - The coefficient ring of a lane is the integers                         *)
(*    (RH/rh_activation_extraction_final.ml uses the lanes), so the          *)
(*    elements of the box sets are integers and can serve as labels: a       *)
(*    label z of Z = rh_activation_extraction_box_z b is the code ixint z,   *)
(*    the labels of the catalyst system are IMAGE ixint Z, and the signal    *)
(*    of the catalyst system, the label itself as an integer, is the         *)
(*    decoding \i l. @z. l = ixint z.                                        *)
(*  - A lane is its bare data: sensors S (valid), a box b                    *)
(*    (rh_activation_extraction_box integer_ring b), w:idx->int with values  *)
(*    in rh_activation_extraction_box_w b on the labels, the site s:real^2   *)
(*    and d:real. The relevant sensors are the set                           *)
(*    rh_activation_extraction_lane_relevant S w d of the sensors i of S     *)
(*    whose signal rh_activation_sensors_z S i is w (an equality of          *)
(*    functions on idx) and whose tent is small (rh_activation_tent_small).  *)
(*  - The pricing is pr with rh_pricing integer_ring a pr, its field being   *)
(*    a:B ring; the bound rh_pricing_v pr y <= &1 is assumed on the carrier  *)
(*    of a, and rh_pricing_map pr is injective on the integers. The view of  *)
(*    the catalyst system is rh_view_bot of the coded labels; the price of   *)
(*    the sensors is rh_activation_sensors_price integer_ring a S; the view  *)
(*    with the copy is rh_view_sup V (rh_view_copy (rh_view_carrier V) s     *)
(*    w). The logarithms of the cardinals of the box sets C and Z' are       *)
(*    lib_rlog (the cardinals may be 0).                                     *)
(*  - Auxiliary lemmas: RH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_COPY,           *)
(*    _HAS_PAIR, _SELECT_IXN, _SELECT_IXINT, _AXIS_NORM,                     *)
(*    _RLOG_POW, _FORALL_IN_IXSUM, _MASK_BOSE, _SELECT_IXN2, _IN_ASC,        *)
(*    _IN_ASO and RH_ACTIVATION_EXTRACTION_LANE_SENSORS (the sensors and     *)
(*    the relevant sensors are finite, their masks and catalysts valid       *)
(*    with a negative profile at zero). The labels, views and prices that    *)
(*    the proof of RH_ACTIVATION_EXTRACTION_LANE_AMPLIFY combines are        *)
(*    abbreviations inside it.                                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_extraction_box.ml";;
needs "RH/rh_activation_extraction_tent.ml";;
needs "RH/rh_activation_mask_price_kernels.ml";;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/rh_activation_extraction_interpolate.ml";;
needs "RH/rh_activation_mask_price_api.ml";;
needs "RH/rh_label_centered_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_extraction_lane_relevant = new_definition
 `rh_activation_extraction_lane_relevant (S:rh_int_sensors)
     (w:idx->int) (d:real) =
    {i | i IN rh_activation_sensors_i S /\ rh_activation_sensors_z S i = w /\
         rh_activation_tent_small (rh_activation_sensors_tent S i) d}`;;

let rh_activation_extraction_lane_catalyst = new_definition
 `rh_activation_extraction_lane_catalyst (S:rh_int_sensors)
     (s:real^2) (i:idx) =
    rh_activation_tent_catalyst (rh_activation_sensors_tent S i) s`;;

let rh_activation_extraction_lane_catalyst_price = new_definition
 `rh_activation_extraction_lane_catalyst_price (a:B ring)
     (pr:(B->real)#(plane_price_b#(int->B)))
     (t:real) (S:rh_int_sensors)
     (b:(int)rh_activation_extraction_box) (w:idx->int) (s:real^2) (d:real) =
    rh_pricing_mask_price integer_ring a pr t
      (rh_view_bot (IMAGE ixint (rh_activation_extraction_box_z b)))
      (rh_activation_extraction_lane_relevant S w d)
      (rh_activation_extraction_lane_catalyst S s)
      (\i l. @z. l = ixint z)`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_COPY = prove
 (`!(U:(S)view) D p (g:idx->A).
        rh_view_has (rh_view_sup U (rh_view_copy D p g)) p g`,
  REWRITE_TAC[rh_view_has; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY] THEN MESON_TAC[]);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_PAIR = prove
 (`!(U:(S)view) q (f:idx->A) (g:idx->B) (h:A->B->C).
        rh_view_has U q f /\ rh_view_has U q g
        ==> rh_view_has U q (\x. h (f x) (g x))`,
  REWRITE_TAC[rh_view_has] THEN MESON_TAC[]);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN = prove
 (`!k i. (@j. ixfst (ixpair (Ixn k) i) = Ixn j) = k`,
  ASM_SMT_TAC[TR_BASIC_IXPAIR]);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXINT = prove
 (`!x. (@z. ixint x = ixint z) = x`,
  ASM_SMT_TAC[TR_BASIC_IXNUM_INJ]);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_AXIS_NORM = prove
 (`!c. norm (c % rh_axis) = abs c`,
  GEN_TAC THEN REWRITE_TAC[NORM_MUL] THEN
  SUBGOAL_THEN `rh_axis = basis 1:real^2` SUBST1_TAC THENL
   [SIMP_TAC[rh_axis; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; BASIS_COMPONENT;
             ARITH];
    SIMP_TAC[NORM_BASIS; DIMINDEX_2; ARITH; REAL_MUL_RID]]);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_RLOG_POW = prove
 (`!m n. 0 < n ==> lib_rlog (&(m EXP n)) = &n * lib_rlog (&m)`,
  ASM_SMT_TAC[lib_rlog; EXP_EQ_0; REAL_OF_NUM_POW; LOG_POW]);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_FORALL_IN_IXSUM = prove
 (`!X Y P. (!p. p IN ixsum X Y ==> P p) <=>
           (!a. a IN X ==> P (ixinl a)) /\ (!b. b IN Y ==> P (ixinr b))`,
  MATCH_ACCEPT_TAC RH_BOSE_FORALL_IXSUM);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_MASK_BOSE = prove
 (`!(r:A ring) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_bose r (rh_view_mask_bose r V As M x) /\
            rh_bose_l (rh_view_mask_bose r V As M x) = rh_view_carrier V /\
            rh_bose_label (rh_view_mask_bose r V As M x) = V`,
  MATCH_ACCEPT_TAC RH_ACTIVATION_LOW_EXPENSE_MASK_BOSE);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2 = prove
 (`!k. (@j. Ixn k = Ixn j) = k`,
  MATCH_ACCEPT_TAC RH_ACTIVATION_MASK_PRICE_PRODUCT_IXN_SELECT);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_IN_ASC = prove
 (`!n X Y p. p IN ixprod (ixnums n) (ixsum X Y) <=>
             ?k. k < n /\ ((?i. i IN X /\ p = ixpair (Ixn k) (ixinl i)) \/
                           (?i. i IN Y /\ p = ixpair (Ixn k) (ixinr i)))`,
  REWRITE_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS; TR_BASIC_IN_IXSUM] THEN
  MESON_TAC[]);;

let RH_ACTIVATION_EXTRACTION_AMPLIFY_IN_ASO = prove
 (`!n X p. p IN ixprod (ixnums n) X <=>
           ?k i. k < n /\ i IN X /\ p = ixpair (Ixn k) i`,
  REWRITE_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN MESON_TAC[]);;

let RH_ACTIVATION_EXTRACTION_LANE_SENSORS = prove
 (`!(S:rh_int_sensors) (w:idx->int) (s:real^2) (d:real).
        rh_activation_sensors S
        ==> FINITE (rh_activation_sensors_i S) /\
            (!i. i IN rh_activation_sensors_i S
                 ==> rh_activation_tent (rh_activation_sensors_tent S i) /\
                     rh_mask_valid (rh_activation_sensors_masks S i) /\
                     rh_pl_fun (rh_mask_profile (rh_activation_sensors_masks S i))
                               (vec 0) < &0) /\
            FINITE (rh_activation_extraction_lane_relevant S w d) /\
            (!i. i IN rh_activation_extraction_lane_relevant S w d
                 ==> i IN rh_activation_sensors_i S /\
                     rh_activation_sensors_z S i = w /\
                     rh_activation_tent_small (rh_activation_sensors_tent S i) d /\
                     rh_mask_valid (rh_activation_extraction_lane_catalyst S s i) /\
                     rh_pl_fun (rh_mask_profile
                        (rh_activation_extraction_lane_catalyst S s i)) (vec 0) < &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_activation_sensors]) THEN
  ASM_SIMP_TAC[rh_activation_extraction_lane_relevant; IN_ELIM_THM;
    rh_activation_extraction_lane_catalyst; rh_activation_sensors_masks; FINITE_RESTRICT;
    RH_ACTIVATION_TENT_MASK_VALID; RH_ACTIVATION_TENT_CATALYST; RH_ACTIVATION_TENT_CATALYST_NEG;
    REWRITE_RULE[rh_activation_sensors_masks] RH_ACTIVATION_SENSORS_NEG]);;

let RH_ACTIVATION_EXTRACTION_LANE_AMPLIFY = prove
 (`!(a:B ring)
    (pr:(B->real)#(plane_price_b#(int->B)))
    (t:real) (S:rh_int_sensors)
    (b:(int)rh_activation_extraction_box) (w:idx->int) (s:real^2) (d:real)
    (V:(real^2)view).
        rh_pricing integer_ring a pr /\
        (!y. y IN ring_carrier a ==> rh_pricing_v pr y <= &1) /\
        (!x y. rh_pricing_map pr x = rh_pricing_map pr y ==> x = y) /\
        &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S /\ rh_activation_extraction_box integer_ring b /\
        (!l. l IN rh_view_carrier V ==> w l IN rh_activation_extraction_box_w b)
        ==> &(rh_activation_extraction_box_b b) *
              (rh_activation_sensors_price integer_ring a S
                 (rh_view_sup V (rh_view_copy (rh_view_carrier V) s w)) pr t +
               rh_activation_extraction_lane_catalyst_price a pr t S b w s d) <=
            &(rh_activation_extraction_box_b b) *
              rh_activation_sensors_price integer_ring a S V pr t +
            (&2 * abs d + norm s) *
              lib_rlog (&(CARD (rh_activation_extraction_box_c b))) +
            &(rh_activation_extraction_box_b b) *
              (norm s *
               lib_rlog (&(CARD (rh_activation_extraction_box_z_prime b))))`,
  (REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_activation_extraction_box;
              rh_activation_extraction_lane_catalyst_price;
              rh_activation_sensors_price] THEN
  ABBREV_TAC `BB = rh_activation_extraction_box_b
                     (b:(int)rh_activation_extraction_box)` THEN
  ABBREV_TAC `Wb = rh_activation_extraction_box_w
                     (b:(int)rh_activation_extraction_box)` THEN
  ABBREV_TAC `Cb = rh_activation_extraction_box_c
                     (b:(int)rh_activation_extraction_box)` THEN
  ABBREV_TAC `Zb = rh_activation_extraction_box_z
                     (b:(int)rh_activation_extraction_box)` THEN
  ABBREV_TAC `Zp = rh_activation_extraction_box_z_prime
                     (b:(int)rh_activation_extraction_box)` THEN
  REWRITE_TAC[INTEGER_RING; SUBSET_UNIV] THEN
  STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`w:idx->int`; `s:real^2`; `d:real`] o
    MATCH_MP RH_ACTIVATION_EXTRACTION_LANE_SENSORS)) THEN
  (ABBREV_TAC `Zc = IMAGE ixint Zb` THEN ABBREV_TAC `Cc = IMAGE ixint Cb` THEN
  ABBREV_TAC `T0 = ixpow (ixprod (rh_view_carrier (V:(real^2)view)) Zc) BB` THEN
  ABBREV_TAC `Src = ixprod T0 Cc`) THEN
  (SUBGOAL_THEN `~(Cb:int->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE (Zc:idx->bool) /\ ~(Zc = {}) /\ FINITE (Cc:idx->bool) /\ ~(Cc = {}) /\
    CARD (Cc:idx->bool) = CARD (Cb:int->bool) /\
    FINITE (T0:idx->bool) /\ ~(T0 = {}) /\ FINITE (Src:idx->bool) /\ ~(Src = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXPROD;
     TR_BASIC_IXPROD_EQ_EMPTY; CARD_IMAGE_INJ; TR_BASIC_IXNUM_INJ; ixpow; TR_BASIC_IXPI_EQ_EMPTY];
    ALL_TAC]) THEN
  (ABBREV_TAC `base = rh_view_pow (rh_view_prod (V:(real^2)view) (rh_view_bot Zc)) BB` THEN
  SUBGOAL_THEN `rh_view_carrier (base:(real^2)view) = T0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_POW; RH_VIEW_REL_PROD; RH_VIEW_REL_BOT];
    ALL_TAC]) THEN
  (ABBREV_TAC `out = \l. ixfun {k | (k:num) < BB}
                     (\k. ixint ((w:idx->int) (ixfst (ixapp {k | (k:num) < BB} l k))))`) THEN
  (ABBREV_TAC `lines = \lc. ixfun {k | (k:num) < BB}
     (\k. ixint ((@zz. ixsnd (ixapp {k | (k:num) < BB} (ixfst lc) k) = ixint zz) +
                 (@cc. ixsnd lc = ixint cc) *
                 (w:idx->int) (ixfst (ixapp {k | (k:num) < BB} (ixfst lc) k))))`) THEN
  (ABBREV_TAC `U0 = rh_view_comap Src (base:(real^2)view) ixfst` THEN
  ABBREV_TAC `U1 = rh_view_sup (U0:(real^2)view)
                     (rh_view_copy (rh_view_carrier U0) (--d % rh_axis) ixsnd)` THEN
  ABBREV_TAC `U2 = rh_view_sup (U1:(real^2)view)
                     (rh_view_copy (rh_view_carrier U1) (d % rh_axis) ixsnd)` THEN
  ABBREV_TAC `U3 = rh_view_sup (U2:(real^2)view)
                     (rh_view_copy (rh_view_carrier U2) s ixsnd)` THEN
  ABBREV_TAC `U4 = rh_view_sup (U3:(real^2)view)
                     (rh_view_copy (rh_view_carrier U3) s (lines:idx->idx))`) THEN
  (SUBGOAL_THEN
   `rh_view_carrier (U0:(real^2)view) = Src /\
    rh_view_carrier (U1:(real^2)view) = Src /\
    rh_view_carrier (U2:(real^2)view) = Src /\
    rh_view_carrier (U3:(real^2)view) = Src /\
    rh_view_carrier (U4:(real^2)view) = Src`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U4"; "U3"; "U2"; "U1"] THEN
    REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT] THEN
    EXPAND_TAC "U0" THEN ASM_REWRITE_TAC[RH_VIEW_REL_COMAP] THEN EXPAND_TAC "Src" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC]) THEN
  (ABBREV_TAC `Aso = ixprod (ixnums BB)
                 (rh_activation_sensors_i (S:rh_int_sensors))` THEN
  ABBREV_TAC `Mo = \p. rh_activation_sensors_masks (S:rh_int_sensors) (ixsnd p)` THEN
  ABBREV_TAC `xo = \p l. rh_activation_sensors_z
                 (S:rh_int_sensors) (ixsnd p)
                 (ixfst (ixapp {k | (k:num) < BB} l (@j. ixfst p = Ixn j)))` THEN
  ABBREV_TAC `Asc = ixprod (ixnums BB)
                 (ixsum (rh_activation_sensors_i (S:rh_int_sensors))
                        (rh_activation_extraction_lane_relevant S w d))` THEN
  ABBREV_TAC `Mcb = \p. ixcase (rh_activation_sensors_masks
                                  (S:rh_int_sensors))
                               (rh_activation_extraction_lane_catalyst S s)
                               (ixsnd p)` THEN
  ABBREV_TAC `xc = \p l. ixcase
                 (\i l. rh_activation_sensors_z (S:rh_int_sensors) i
                          (ixfst l))
                 (\j l. @z. ixsnd l = ixint z) (ixsnd p)
                 (ixapp {k | (k:num) < BB} l (@j. ixfst p = Ixn j))`) THEN
  (SUBGOAL_THEN
   `FINITE (Aso:idx->bool) /\
    (!p. p IN Aso ==> rh_mask_valid ((Mo:idx->rh_mask) p) /\
                      rh_pl_fun (rh_mask_profile (Mo p)) (vec 0) < &0) /\
    FINITE (Asc:idx->bool) /\
    (!p. p IN Asc ==> rh_mask_valid ((Mcb:idx->rh_mask) p) /\
                      rh_pl_fun (rh_mask_profile (Mcb p)) (vec 0) < &0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Aso"; "Mo"; "Asc"; "Mcb"] THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; TR_BASIC_FINITE_IXSUM;
      TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; IMP_CONJ; RIGHT_FORALL_IMP_THM;
      RH_ACTIVATION_EXTRACTION_AMPLIFY_FORALL_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_price_center (a:B ring)
      (rh_pricing_price
        (pr:(B->real)#(plane_price_b#(int->B))))
      (rh_view_bot Zc:(real^2)view) = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_CENTER_BOT; rh_pricing; rh_plane_price; rh_price];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_pricing_mask_price integer_ring (a:B ring) pr t U0 Aso Mo
      (\i l. (xo:idx->idx->int) i (ixfst l)) =
    &BB * rh_pricing_mask_price integer_ring a pr t V
            (rh_activation_sensors_i (S:rh_int_sensors))
            (rh_activation_sensors_masks S) (rh_activation_sensors_z S)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `a:B ring`; `pr:(B->real)#(plane_price_b#(int->B))`; `t:real`;
                   `base:(real^2)view`; `Cc:idx->bool`; `Aso:idx->bool`;
                   `Mo:idx->rh_mask`; `xo:idx->idx->int`]
      RH_PRICING_MASK_PRICE_FST) THEN
    ASM_SIMP_TAC[INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(K ALL_TAC) THEN MAP_EVERY EXPAND_TAC ["base"; "Aso"; "Mo"; "xo"] THEN
    ASM_SIMP_TAC[RH_PRICING_MASK_PRICE_POW; INTEGER_RING; IN_UNIV; RH_VIEW_REL_PROD;
      RH_VIEW_REL_BOT; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; ETA_AX;
      RH_PRICING_MASK_PRICE_PROD_LABELS; REAL_ADD_RID];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!l. l IN Src ==> ?l0 c'. l = ixpair l0 (ixint c') /\ l0 IN T0 /\ c' IN Cb`
  ASSUME_TAC THENL
   [REWRITE_TAC[SYM(ASSUME `ixprod T0 Cc = Src`)] THEN EXPAND_TAC "Cc" THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!l0 k. l0 IN T0 /\ (k:num) < BB
           ==> ?e z'. ixapp {k | (k:num) < BB} l0 k = ixpair e (ixint z') /\
                      e IN rh_view_carrier (V:(real^2)view) /\ z' IN Zb`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC `(l0:idx) IN T0` THEN
    REWRITE_TAC[SYM(ASSUME `ixpow (ixprod (rh_view_carrier (V:(real^2)view)) Zc) BB
                            = T0`)] THEN
    EXPAND_TAC "Zc" THEN REWRITE_TAC[ixpow] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{k:num | k < BB}`;
                   `\k:num. ixprod (rh_view_carrier (V:(real^2)view)) (IMAGE ixint Zb)`;
                   `l0:idx`; `k:num`] TR_BASIC_IXAPP_IN_IXPI) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[TR_BASIC_IN_IXPROD; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!l. l IN Src
        ==> ixsnd l IN Cc /\ (lines:idx->idx) l IN ixpow (IMAGE ixint Zp) BB`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?l0 c'. l = ixpair l0 (ixint c') /\ l0 IN T0 /\ c' IN Cb`
    (X_CHOOSE_THEN `l0:idx` (X_CHOOSE_THEN `c':int` STRIP_ASSUME_TAC)) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    EXPAND_TAC "lines" THEN
    SIMP_TAC[TR_BASIC_IXPAIR; RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXINT; ixpow;
      TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; IN_IMAGE;
      TR_BASIC_IXNUM_INJ];
    ALL_TAC]) THEN
  (MAP_EVERY (fun (u,u',p,g,js) ->
   SUBGOAL_THEN
    (subst [u,`UU:(real^2)view`; u',`UU':(real^2)view`; p,`pp:real^2`;
            js,`JJ:idx->bool`]
     `rh_pricing_mask_price integer_ring (a:B ring) pr t
        UU Aso Mo (\i l. (xo:idx->idx->int) i (ixfst l)) <=
      rh_pricing_mask_price integer_ring a pr t UU' Aso Mo
        (\i l. xo i (ixfst l)) + norm (pp:real^2) * lib_rlog (&(CARD (JJ:idx->bool)))`)
   ASSUME_TAC THENL
    [EXPAND_TAC (fst(dest_var u)) THEN MATCH_MP_TAC RH_PRICING_MASK_PRICE_COPY THEN
     ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; TR_BASIC_FINITE_IXPOW; FINITE_IMAGE];
     ALL_TAC])
  [`U1:(real^2)view`,`U0:(real^2)view`,`--d % rh_axis`,`ixsnd`,`Cc:idx->bool`;
   `U2:(real^2)view`,`U1:(real^2)view`,`d % rh_axis`,`ixsnd`,`Cc:idx->bool`;
   `U3:(real^2)view`,`U2:(real^2)view`,`s:real^2`,`ixsnd`,`Cc:idx->bool`;
   `U4:(real^2)view`,`U3:(real^2)view`,`s:real^2`,`lines:idx->idx`,
   `ixpow (IMAGE ixint Zp) BB`]) THEN
  (SUBGOAL_THEN
   `lib_rlog (&(CARD (ixpow (IMAGE ixint Zp) BB))) =
    &BB * lib_rlog (&(CARD (Zp:int->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_CARD_IXPOW; FINITE_IMAGE; CARD_IMAGE_INJ; TR_BASIC_IXNUM_INJ;
     RH_ACTIVATION_EXTRACTION_AMPLIFY_RLOG_POW];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_pricing_mask_price integer_ring (a:B ring) pr t
      U4 Aso Mo (\i l. (xo:idx->idx->int) i (ixfst l)) <=
    &BB * rh_pricing_mask_price integer_ring a pr t V
            (rh_activation_sensors_i (S:rh_int_sensors))
            (rh_activation_sensors_masks S) (rh_activation_sensors_z S) +
    (&2 * abs d + norm (s:real^2)) * lib_rlog (&(CARD (Cb:int->bool))) +
    &BB * norm s * lib_rlog (&(CARD (Zp:int->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_AXIS_NORM; REAL_ABS_NEG];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_view_sup (base:(real^2)view)
      (rh_view_copy (rh_view_carrier base) s (out:idx->idx)) =
    rh_view_pow (rh_view_prod (rh_view_sup V
        (rh_view_copy (rh_view_carrier V) s (w:idx->int))) (rh_view_bot Zc)) BB`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_EXT] THEN
    MAP_EVERY X_GEN_TAC [`q:real^2`; `x:idx`; `y:idx`] THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY] THEN
    EXPAND_TAC "base" THEN EXPAND_TAC "out" THEN
    SIMP_TAC[SYM(ASSUME `ixpow (ixprod (rh_view_carrier (V:(real^2)view)) Zc) BB = T0`);
      RH_VIEW_REL_POW; RH_VIEW_REL_PROD; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; RH_VIEW_REL_BOT;
      INTER_IDEMPOT; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_BASIC_IXNUM_INJ] THEN
    SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_pricing_mask_price integer_ring (a:B ring) pr t
      (rh_view_sup (base:(real^2)view)
         (rh_view_copy (rh_view_carrier base) s (out:idx->idx)))
      Asc Mcb (xc:idx->idx->int) =
    &BB * (rh_pricing_mask_price integer_ring a pr t
             (rh_view_sup V (rh_view_copy (rh_view_carrier V) s (w:idx->int)))
             (rh_activation_sensors_i (S:rh_int_sensors))
             (rh_activation_sensors_masks S) (rh_activation_sensors_z S) +
           rh_pricing_mask_price integer_ring a pr t (rh_view_bot Zc)
             (rh_activation_extraction_lane_relevant S w d)
             (rh_activation_extraction_lane_catalyst S s)
             (\i l. @z. l = ixint z))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["Asc"; "Mcb"; "xc"] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_PRICING_MASK_PRICE_POW o lhand o snd) THEN
    ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; RH_VIEW_REL_PROD; RH_VIEW_REL_BOT; RH_VIEW_REL_SUP;
      RH_VIEW_REL_COPY; INTER_IDEMPOT; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
      TR_BASIC_FINITE_IXSUM; RH_ACTIVATION_EXTRACTION_AMPLIFY_FORALL_IN_IXSUM; TR_BASIC_IXCASE;
      ETA_AX; RH_PRICING_MASK_PRICE_PROD];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_view_has (U4:(real^2)view) (--d % rh_axis) ixsnd /\
    rh_view_has U4 (d % rh_axis) ixsnd /\
    rh_view_has U4 s ixsnd /\ rh_view_has U4 s (lines:idx->idx) /\
    rh_view_le (U0:(real^2)view) U4`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U4"; "U3"; "U2"; "U1"] THEN
    REPEAT CONJ_TAC THENL
     (replicate
       (REPEAT(FIRST [MATCH_ACCEPT_TAC RH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_COPY;
                      MATCH_MP_TAC RH_VIEW_HAS_SUP_LEFT])) 4 @
      [MESON_TAC[RH_VIEW_LE_SUP; RH_VIEW_LE_TRANS]]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_pricing_mask_price integer_ring (a:B ring) pr t
      U4 Asc Mcb (\i l. (xc:idx->idx->int) i (ixfst l)) <=
    rh_pricing_mask_price integer_ring a pr t U4 Aso Mo
      (\i l. (xo:idx->idx->int) i (ixfst l))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_PRICING_MASK_PRICE_LE_OF_READ THEN
  ASM_SIMP_TAC[INTEGER_RING; IN_UNIV] THEN
    MP_TAC(ISPECL [`integer_ring`; `U4:(real^2)view`; `Aso:idx->bool`;
                 `Mo:idx->rh_mask`; `\i l. (xo:idx->idx->int) i (ixfst l)`]
    RH_ACTIVATION_EXTRACTION_AMPLIFY_MASK_BOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `p:idx` THEN EXPAND_TAC "Asc" THEN
  REWRITE_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_IN_ASC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  (SUBGOAL_THEN `ixpair (Ixn k) i IN Aso` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_IN_ASO];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(Mo:idx->rh_mask) (ixpair (Ixn k) i) =
    rh_activation_tent_mask (rh_activation_sensors_tent
      (S:rh_int_sensors) i) /\
    (!l. (xo:idx->idx->int) (ixpair (Ixn k) i) l =
         rh_activation_sensors_z S i (ixfst (ixapp {k | (k:num) < BB} l k)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Mo" THEN EXPAND_TAC "xo" THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; rh_activation_sensors_masks;
                RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2];
    ALL_TAC]) THENL
    [MP_TAC(ISPECL [`integer_ring`; `U4:(real^2)view`; `Aso:idx->bool`;
                 `Mo:idx->rh_mask`; `\i l. (xo:idx->idx->int) i (ixfst l)`;
                 `ixpair (Ixn k) i`] RH_VIEW_READ_MASK_BOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!l. (xc:idx->idx->int) (ixpair (Ixn k) (ixinl i)) l =
         rh_activation_sensors_z (S:rh_int_sensors) i
           (ixfst (ixapp {k | (k:num) < BB} l k))) /\
    (Mcb:idx->rh_mask) (ixpair (Ixn k) (ixinl i)) =
    rh_activation_tent_mask (rh_activation_sensors_tent S i)`
  (fun th -> REWRITE_TAC[th]) THEN
  EXPAND_TAC "xc" THEN EXPAND_TAC "Mcb" THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXCASE;
              RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2;
              rh_activation_sensors_masks];
     SUBGOAL_THEN
   `rh_activation_tent (rh_activation_sensors_tent
       (S:rh_int_sensors) i) /\
    rh_activation_tent_small (rh_activation_sensors_tent S i) d /\
    rh_activation_sensors_z S i = w`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l. (xc:idx->idx->int) (ixpair (Ixn k) (ixinr i)) l =
         (@z. ixsnd (ixapp {k | (k:num) < BB} l k) = ixint z)) /\
    (Mcb:idx->rh_mask) (ixpair (Ixn k) (ixinr i)) =
    rh_activation_tent_catalyst (rh_activation_sensors_tent
      (S:rh_int_sensors) i) s` (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "xc" THEN EXPAND_TAC "Mcb" THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXCASE;
                RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2;
                rh_activation_extraction_lane_catalyst];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `rh_view_mask_bose integer_ring (U4:(real^2)view) Aso Mo
       (\i l. (xo:idx->idx->int) i (ixfst l))`;
    `rh_activation_sensors_tent (S:rh_int_sensors) i`;
    `d:real`; `s:real^2`; `\y. ixinr (ixpair (ixpair (Ixn k) i) y)`;
    `\l. (xo:idx->idx->int) (ixpair (Ixn k) i) (ixfst l)`;
    `\l:idx. @cc:int. ixsnd l = ixint cc`;
    `\l:idx. @z:int. ixsnd (ixapp {k | (k:num) < BB} (ixfst l) k) = ixint z`]
   RH_ACTIVATION_TENT_SMALL_READ_CATALYST) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `U4:(real^2)view`; `Aso:idx->bool`;
                   `Mo:idx->rh_mask`; `\i l. (xo:idx->idx->int) i (ixfst l)`;
                   `ixpair (Ixn k) i`] RH_VIEW_APPLIED_MASK_BOSE) THEN
    ASM_SIMP_TAC[INTEGER_RING; IN_UNIV];
    MP_TAC(ISPECL [`U4:(real^2)view`; `--d % rh_axis`; `ixsnd`;
                   `\c:idx. @cc:int. c = ixint cc`]
      RH_VIEW_HAS_COMP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`U4:(real^2)view`; `d % rh_axis`; `ixsnd`;
                   `\c:idx. @cc:int. c = ixint cc`]
      RH_VIEW_HAS_COMP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`U4:(real^2)view`; `s:real^2`; `lines:idx->idx`;
                   `\x:idx. @v:int. ixapp {k | (k:num) < BB} x k = ixint v`]
      RH_VIEW_HAS_COMP) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `l:idx` THEN EXPAND_TAC "lines" THEN
    SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM;
             ASSUME `(k:num) < BB`; RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXINT]]];
    ALL_TAC]) THEN
  (ABBREV_TAC `ph = rh_pricing_map (pr:(B->real)#(plane_price_b#(int->B)))` THEN
  SUBGOAL_THEN
   `field (a:B ring) /\ (!x. (ph:int->B) x IN ring_carrier a) /\
    (!x y. ph (x + y) = ring_add a (ph x) (ph y)) /\
    (!x y. ph (x * y) = ring_mul a (ph x) (ph y)) /\ ph (&0) = ring_0 a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `rh_pricing integer_ring (a:B ring) pr` THEN
    REWRITE_TAC[rh_pricing; rh_plane_price; rh_price; rh_flex_price] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_HOMOMORPHISM]) THEN
    ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`a:B ring`; `{k:num | k < BB}`; `Wb:int->bool`; `Cb:int->bool`;
                 `ph:int->B`; `ph:int->B`] RH_ACTIVATION_EXTRACTION_EXISTS_DECODER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `dec:int->(num->B)->(num->int)->B`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `?w0:int. w0 IN Wb` (X_CHOOSE_TAC `w0:int`) THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  ABBREV_TAC
   `Df = \c:idx ln:idx j:idx.
        if j IN ixpow (IMAGE ixint Wb) BB
        then dec (@cc:int. c = ixint cc)
               (\kk. if (kk:num) < BB
                     then (ph:int->B) (@v:int. ixapp {k | (k:num) < BB} ln kk = ixint v)
                     else ring_mul (a:B ring) (ph (@cc:int. c = ixint cc)) (ph w0))
               (\kk. if (kk:num) < BB
                     then (@v:int. ixapp {k | (k:num) < BB} j kk = ixint v)
                     else w0)
        else ring_0 a`) THEN
  (SUBGOAL_THEN
   `rh_pricing_mask_price integer_ring (a:B ring) pr t
      (rh_view_sup (base:(real^2)view)
         (rh_view_copy (rh_view_carrier base) s (out:idx->idx)))
      Asc Mcb (xc:idx->idx->int) <=
    rh_pricing_mask_price integer_ring a pr t U4 Asc Mcb
      (\i l. xc i (ixfst l))`
  ASSUME_TAC THENL
   [(MATCH_MP_TAC RH_PRICING_MASK_PRICE_DECODE THEN
  MAP_EVERY EXISTS_TAC
   [`Cc:idx->bool`; `\lc:idx. ring_1 (a:B ring)`;
    `\lc:idx. (Df:idx->idx->idx->B) (ixsnd lc) ((lines:idx->idx) lc)`] THEN
  ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; RING_1]) THEN
  REPEAT CONJ_TAC THENL
  [EXPAND_TAC "Df" THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
   MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_PAIR THEN
  ASM_REWRITE_TAC[];
   REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXPAND_TAC "Df" THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `!kk. (kk:num) < BB
         ==> (w:idx->int) (ixfst (ixapp {k | (k:num) < BB} l kk)) IN Wb`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(out:idx->idx) l IN ixpow (IMAGE ixint Wb) BB` ASSUME_TAC THENL
   [EXPAND_TAC "out" THEN SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT;
      IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  ASM_CASES_TAC `j IN ixpow (IMAGE ixint Wb) BB` THEN ASM_REWRITE_TAC[] THENL
   [(ASM_SIMP_TAC[RING_MUL_LID] THEN
  REWRITE_TAC[SYM(ASSUME `IMAGE ixint Cb = Cc`)] THEN
  SIMP_TAC[RING_SUM_IMAGE; TR_BASIC_IXNUM_INJ; o_DEF;
           RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXINT]) THEN
  (SUBGOAL_THEN
   `!kk. (kk:num) < BB
         ==> ixapp {k | (k:num) < BB} j kk =
             ixint (@v:int. ixapp {k | (k:num) < BB} j kk = ixint v) /\
             (@v:int. ixapp {k | (k:num) < BB} j kk = ixint v) IN Wb`
  ASSUME_TAC THENL
   [X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{k:num | k < BB}`; `\k:num. IMAGE ixint Wb`; `j:idx`; `kk:num`]
      TR_BASIC_IXAPP_IN_IXPI) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ixpow];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:int` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXINT];
    ALL_TAC]) THEN
  (TRANS_TAC EQ_TRANS `ring_sum (a:B ring) Cb (\d. dec d (\i. ring_add a (if (i:num) < BB then
     (ph:int->B) (@zz:int. ixsnd (ixapp {k | (k:num) < BB} l i) = ixint zz) else ring_0 a) (ring_mul
     a (ph d) (ph (if i < BB then (w:idx->int) (ixfst (ixapp {k | (k:num) < BB} l i)) else w0))))
     (\kk. if (kk:num) < BB then (@v:int. ixapp {k | (k:num) < BB} j kk = ixint v) else w0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `kk:num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXPAND_TAC "lines" THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR; RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXINT;
        TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM];
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL]];
    ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o SPECL
    [`\i. if (i:num) < BB then (w:idx->int) (ixfst (ixapp {k | (k:num) < BB} l i))
          else w0`;
     `\i. if (i:num) < BB
          then (ph:int->B) (@zz:int. ixsnd (ixapp {k | (k:num) < BB} l i) = ixint zz)
          else ring_0 (a:B ring)`;
     `\kk. if (kk:num) < BB then (@v:int. ixapp {k | (k:num) < BB} j kk = ixint v)
           else w0`] o
    check (fun th -> is_forall (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sum"))
          (concl th))) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[IN_ELIM_THM] THEN
  EXPAND_TAC "out" THEN
  MP_TAC(ISPECL [`{k:num | k < BB}`; `\k:num. IMAGE ixint Wb`; `j:idx`]
    TR_BASIC_IXFUN_IXAPP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    UNDISCH_TAC `j IN ixpow (IMAGE ixint Wb) BB` THEN REWRITE_TAC[ixpow];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_BASIC_IXNUM_INJ]);
    SIMP_TAC[RING_MUL_LID; RING_0; RING_SUM_0] THEN
    ASM_SMT_TAC[]]];
    ALL_TAC]) THEN
  ASM_REAL_ARITH_TAC);;
