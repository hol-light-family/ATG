(* ========================================================================= *)
(* The shared-index amplification estimate at a finite scale, for a general  *)
(* coefficient ring. General version of                                      *)
(* RH/rh_activation_extraction_amplify.ml (the case K = Q, which fixes the   *)
(* coefficient ring of a lane to the integers). For a proposed copy (a lane: *)
(* sensors S, box b, values w of the copied signal in the box set W, the     *)
(* copy site s and a bound d on the relevant sensor sites) each original     *)
(* system is combined with a catalyst and powers are taken; the source       *)
(* labels carry one interpolation index across the whole power, decoded by   *)
(* interpolation; additivity concludes. One catalyst per copy; the           *)
(* interpolation index is paid only once.                                    *)
(*                                                                           *)
(*   erh_activation_extraction_lane_relevant S w d                           *)
(*                               the relevant sensors                        *)
(*   erh_activation_extraction_lane_catalyst S s                             *)
(*                               the catalysts                               *)
(*   erh_activation_extraction_lane_code Z z                                 *)
(*                               the code of the label z of the set Z        *)
(*   erh_activation_extraction_lane_catalyst_price r a pr t S b w s d        *)
(*                               the price of the catalyst system            *)
(*   ERH_ACTIVATION_EXTRACTION_LANE_AMPLIFY                                  *)
(*                               the amplification inequality                *)
(*                                                                           *)
(* Encoding (RH/erh_activation_extraction_box.ml and                         *)
(* RH/rh_activation_extraction_box.ml,                                       *)
(* RH/rh_activation_extraction_tent.ml, RH/rh_activation_sensor_defs.ml,     *)
(* RH/rh_activation_mask_price_basic.ml).                                    *)
(* - The coefficient ring of a lane is any ring r:R ring                     *)
(*   (RH/erh_activation_extraction_final.ml uses the lanes with r =          *)
(*   ring_of_integers k). The sensors are S:(idx,R)rh_activation_sensors     *)
(*   with rh_activation_sensors_over r (rh_view_carrier V) S; the labels are *)
(*   the FINITE nonempty carrier of the view V.                              *)
(* - A lane is its bare data: sensors S, a box b                             *)
(*   (rh_activation_extraction_box r b, the polymorphic record of            *)
(*   RH/rh_activation_extraction_box.ml), w:idx->R with values in            *)
(*   rh_activation_extraction_box_w b on the labels, the site s:real^2 and   *)
(*   d:real. The relevant sensors are the set                                *)
(*   erh_activation_extraction_lane_relevant S w d of the sensors i of S     *)
(*   whose signal rh_activation_sensors_z S i is w (an equality of functions *)
(*   on idx) and whose tent is small (rh_activation_tent_small).             *)
(* - Labels of the catalyst system (the elements z of                        *)
(*   Z = rh_activation_extraction_box_z b, a finite subset of R): a label z  *)
(*   is the code erh_activation_extraction_lane_code Z z =                   *)
(*   ixfun Z (\x. if x = z then Ixn 1 else Ixn 0) of its indicator function  *)
(*   on Z (injective on the finite set Z;                                    *)
(*   RH/rh_activation_extraction_amplify.ml, with integer labels, uses       *)
(*   ixint z). The catalyst labels are the IMAGE of Z under the code, and    *)
(*   the signal of the catalyst system, the label itself as an element of R, *)
(*   is the decoding \i l. @z. z IN Z /\ code z = l.                         *)
(* - The pricing is pr with rh_pricing r a pr, its field being a:B ring; the *)
(*   bound rh_pricing_v pr y <= &1 is assumed on the carrier of a, and       *)
(*   rh_pricing_map pr is injective on the carrier of r. The view of the     *)
(*   catalyst system is rh_view_bot of the coded labels; the price of the    *)
(*   sensors is rh_activation_sensors_price r a S; the view with the copy is *)
(*   rh_view_sup V (rh_view_copy (rh_view_carrier V) s w). The logarithms of *)
(*   the cardinals of the box sets C and Z' are lib_rlog (the cardinals may  *)
(*   be 0).                                                                  *)
(* - Auxiliary lemmas: ERH_ACTIVATION_EXTRACTION_LANE_CODE_INJ and           *)
(*   _CODE_SELECT (the code is injective on the finite set Z and decoded by  *)
(*   the select), ERH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_ON, _DECODE,         *)
(*   _CODE_CARD and _IXAPP_IN_IXPOW (a coordinate of an element of a         *)
(*   power), and ERH_ACTIVATION_EXTRACTION_LANE_SENSORS (the typing facts of *)
(*   the sensors and of the relevant sensors of a lane).                     *)
(*   The helpers RH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_COPY,                  *)
(*   _HAS_PAIR, _SELECT_IXN, _SELECT_IXN2, _AXIS_NORM,                       *)
(*   _RLOG_POW, _FORALL_IN_IXSUM, _MASK_BOSE, _IN_ASC and _IN_ASO of         *)
(*   RH/rh_activation_extraction_amplify.ml do not depend on K and are       *)
(*   reused.                                                                 *)
(* - The proof of ERH_ACTIVATION_EXTRACTION_LANE_AMPLIFY follows that of     *)
(*   RH_ACTIVATION_EXTRACTION_LANE_AMPLIFY; in it the elements of the box    *)
(*   sets C, W and Z' are coded like those of Z, each by the code of its own *)
(*   set, and the operations of the lines z + c w are ring_add r and         *)
(*   ring_mul r. The decoding @z. z IN Z /\ code Z z = l of a code l of a    *)
(*   set Z is the local function dcd Z l of the proof, with the two laws     *)
(*   that _CODE_SELECT and _DECODE give for it.                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/erh_activation_extraction_box.ml";;
needs "RH/rh_activation_extraction_tent.ml";;
needs "RH/rh_activation_mask_price_kernels.ml";;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/rh_activation_extraction_interpolate.ml";;
needs "RH/rh_activation_mask_price_api.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_activation_extraction_amplify.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lanes: relevant sensors, catalysts, labels of the catalyst system and     *)
(* the price of the catalyst system.                                         *)
(* ------------------------------------------------------------------------- *)

let erh_activation_extraction_lane_relevant = new_definition
 `erh_activation_extraction_lane_relevant (S:(idx,R)rh_activation_sensors)
     (w:idx->R) (d:real) =
    {i | i IN rh_activation_sensors_i S /\ rh_activation_sensors_z S i = w /\
         rh_activation_tent_small (rh_activation_sensors_tent S i) d}`;;

let erh_activation_extraction_lane_catalyst = new_definition
 `erh_activation_extraction_lane_catalyst (S:(idx,R)rh_activation_sensors)
     (s:real^2) (i:idx) =
    rh_activation_tent_catalyst (rh_activation_sensors_tent S i) s`;;

let erh_activation_extraction_lane_code = new_definition
 `erh_activation_extraction_lane_code (Z:R->bool) (z:R) =
    ixfun Z (\x. if x = z then Ixn 1 else Ixn 0)`;;

let ERH_ACTIVATION_EXTRACTION_LANE_CODE_INJ = prove
 (`!(Z:R->bool) x y.
        FINITE Z /\ x IN Z /\ y IN Z
        ==> (erh_activation_extraction_lane_code Z x =
             erh_activation_extraction_lane_code Z y <=> x = y)`,
  ASM_SMT_TAC[erh_activation_extraction_lane_code; TR_BASIC_IXFUN_EQ]);;

let ERH_ACTIVATION_EXTRACTION_LANE_CODE_SELECT = prove
 (`!(Z:R->bool) x.
        FINITE Z /\ x IN Z
        ==> (@z. z IN Z /\
                 erh_activation_extraction_lane_code Z z =
                 erh_activation_extraction_lane_code Z x) = x`,
  ASM_SMT_TAC[ERH_ACTIVATION_EXTRACTION_LANE_CODE_INJ]);;

let erh_activation_extraction_lane_catalyst_price = new_definition
 `erh_activation_extraction_lane_catalyst_price (r:R ring) (a:B ring)
     (pr:(B->real)#(plane_price_b#(R->B)))
     (t:real) (S:(idx,R)rh_activation_sensors)
     (b:(R)rh_activation_extraction_box) (w:idx->R) (s:real^2) (d:real) =
    rh_pricing_mask_price r a pr t
      (rh_view_bot
         (IMAGE (erh_activation_extraction_lane_code
                   (rh_activation_extraction_box_z b))
                (rh_activation_extraction_box_z b)))
      (erh_activation_extraction_lane_relevant S w d)
      (erh_activation_extraction_lane_catalyst S s)
      (\i l. @z. z IN rh_activation_extraction_box_z b /\
                 erh_activation_extraction_lane_code
                   (rh_activation_extraction_box_z b) z = l)`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: views agreeing on the carrier, decoding of the codes,    *)
(* the coordinates of an element of a power.                                 *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_ON = prove
 (`!(U:(S)view) s (f:idx->A) g.
        rh_view_has U s f /\ (!x. x IN rh_view_carrier U ==> f x = g x)
        ==> rh_view_has U s g`,
  REWRITE_TAC[rh_view_has] THEN MESON_TAC[RH_VIEW_REL_IN]);;

let ERH_ACTIVATION_EXTRACTION_AMPLIFY_DECODE = prove
 (`!(Z:R->bool) l.
        FINITE Z /\ l IN IMAGE (erh_activation_extraction_lane_code Z) Z
        ==> (@z. z IN Z /\ erh_activation_extraction_lane_code Z z = l) IN Z /\
            erh_activation_extraction_lane_code Z
              (@z. z IN Z /\ erh_activation_extraction_lane_code Z z = l) = l`,
  ASM_SMT_TAC[IN_IMAGE]);;

let ERH_ACTIVATION_EXTRACTION_AMPLIFY_CODE_CARD = prove
 (`!Z:R->bool.
        FINITE Z
        ==> FINITE (IMAGE (erh_activation_extraction_lane_code Z) Z) /\
            CARD (IMAGE (erh_activation_extraction_lane_code Z) Z) = CARD Z`,
  ASM_SMT_TAC[FINITE_IMAGE; CARD_IMAGE_INJ; ERH_ACTIVATION_EXTRACTION_LANE_CODE_INJ]);;

let ERH_ACTIVATION_EXTRACTION_AMPLIFY_IXAPP_IN_IXPOW = prove
 (`!(X:idx->bool) n x k.
        x IN ixpow X n /\ k < n ==> ixapp {k | k < n} x k IN X`,
  REWRITE_TAC[ixpow] THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* The typing facts of a family of sensors and of its relevant sensors.      *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_EXTRACTION_LANE_SENSORS = prove
 (`!(S:(idx,R)rh_activation_sensors) (w:idx->R) (s:real^2) (d:real).
        rh_activation_sensors S
        ==> FINITE (rh_activation_sensors_i S) /\
            (!i. i IN rh_activation_sensors_i S
                 ==> rh_activation_tent (rh_activation_sensors_tent S i) /\
                     rh_mask_valid (rh_activation_sensors_masks S i) /\
                     rh_pl_fun (rh_mask_profile (rh_activation_sensors_masks S i))
                               (vec 0) < &0) /\
            FINITE (erh_activation_extraction_lane_relevant S w d) /\
            (!i. i IN erh_activation_extraction_lane_relevant S w d
                 ==> i IN rh_activation_sensors_i S /\
                     rh_activation_sensors_z S i = w /\
                     rh_activation_tent_small (rh_activation_sensors_tent S i) d /\
                     rh_mask_valid (erh_activation_extraction_lane_catalyst S s i) /\
                     rh_pl_fun (rh_mask_profile
                        (erh_activation_extraction_lane_catalyst S s i)) (vec 0) < &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_activation_sensors]) THEN
  ASM_SIMP_TAC[erh_activation_extraction_lane_relevant; IN_ELIM_THM;
    erh_activation_extraction_lane_catalyst; rh_activation_sensors_masks; FINITE_RESTRICT;
    RH_ACTIVATION_TENT_MASK_VALID; RH_ACTIVATION_TENT_CATALYST;
    RH_ACTIVATION_TENT_CATALYST_NEG; REWRITE_RULE[rh_activation_sensors_masks]
    RH_ACTIVATION_SENSORS_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The amplification inequality.                                             *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_EXTRACTION_LANE_AMPLIFY = prove
 (`!(r:R ring) (a:B ring)
    (pr:(B->real)#(plane_price_b#(R->B)))
    (t:real) (S:(idx,R)rh_activation_sensors)
    (b:(R)rh_activation_extraction_box) (w:idx->R) (s:real^2) (d:real)
    (V:(real^2)view).
        rh_pricing r a pr /\
        (!y. y IN ring_carrier a ==> rh_pricing_v pr y <= &1) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               rh_pricing_map pr x = rh_pricing_map pr y
               ==> x = y) /\
        &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_extraction_box r b /\
        (!l. l IN rh_view_carrier V ==> w l IN rh_activation_extraction_box_w b)
        ==> &(rh_activation_extraction_box_b b) *
              (rh_activation_sensors_price r a S
                 (rh_view_sup V (rh_view_copy (rh_view_carrier V) s w)) pr t +
               erh_activation_extraction_lane_catalyst_price r a pr t S b w
                 s d) <=
            &(rh_activation_extraction_box_b b) *
              rh_activation_sensors_price r a S V pr t +
            (&2 * abs d + norm s) *
              lib_rlog (&(CARD (rh_activation_extraction_box_c b))) +
            &(rh_activation_extraction_box_b b) *
              (norm s *
               lib_rlog (&(CARD (rh_activation_extraction_box_z_prime b))))`,
  (REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_activation_extraction_box;
              erh_activation_extraction_lane_catalyst_price;
              rh_activation_sensors_price; rh_activation_sensors_over] THEN
  ABBREV_TAC `BB = rh_activation_extraction_box_b
                     (b:(R)rh_activation_extraction_box)` THEN
  ABBREV_TAC `Wb = rh_activation_extraction_box_w
                     (b:(R)rh_activation_extraction_box)` THEN
  ABBREV_TAC `Cb = rh_activation_extraction_box_c
                     (b:(R)rh_activation_extraction_box)` THEN
  ABBREV_TAC `Zb = rh_activation_extraction_box_z
                     (b:(R)rh_activation_extraction_box)` THEN
  ABBREV_TAC `Zp = rh_activation_extraction_box_z_prime
                     (b:(R)rh_activation_extraction_box)` THEN
  STRIP_TAC) THEN
  UNDISCH_THEN
   `!x y. x IN ring_carrier (r:R ring) /\ y IN ring_carrier r /\
          rh_pricing_map
            (pr:(B->real)#(plane_price_b#(R->B)))
            x = rh_pricing_map pr y
          ==> x = y`
   (fun pinj ->
  ABBREV_TAC `dcd (Z:R->bool) (l:idx) =
                @z. z IN Z /\ erh_activation_extraction_lane_code Z z = l` THEN
  POP_ASSUM(fun th ->
    ASSUME_TAC(REWRITE_RULE[th] ERH_ACTIVATION_EXTRACTION_LANE_CODE_SELECT) THEN
    LABEL_TAC "dec" (REWRITE_RULE[th] ERH_ACTIVATION_EXTRACTION_AMPLIFY_DECODE)) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`w:idx->R`; `s:real^2`; `d:real`] o
    MATCH_MP ERH_ACTIVATION_EXTRACTION_LANE_SENSORS)) THEN
  (ABBREV_TAC `Zc = IMAGE (erh_activation_extraction_lane_code (Zb:R->bool)) Zb` THEN
  ABBREV_TAC `Cc = IMAGE (erh_activation_extraction_lane_code (Cb:R->bool)) Cb` THEN
  ABBREV_TAC `T0 = ixpow (ixprod (rh_view_carrier (V:(real^2)view)) Zc) BB` THEN
  ABBREV_TAC `Src = ixprod T0 Cc`) THEN
  (SUBGOAL_THEN `~(Cb:R->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE (Zc:idx->bool) /\ ~(Zc = {}) /\ FINITE (Cc:idx->bool) /\ ~(Cc = {}) /\
    CARD (Cc:idx->bool) = CARD (Cb:R->bool) /\
    FINITE (T0:idx->bool) /\ ~(T0 = {}) /\ FINITE (Src:idx->bool) /\ ~(Src = {})`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Src"; "T0"; "Zc"; "Cc"] THEN
    MAP_EVERY (fun t -> MP_TAC(ASSUME t))
     [`FINITE (Zb:R->bool)`; `~(Zb:R->bool = {})`; `FINITE (Cb:R->bool)`;
      `~(Cb:R->bool = {})`; `FINITE (rh_view_carrier (V:(real^2)view))`;
      `~(rh_view_carrier (V:(real^2)view) = {})`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN
    ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_IXPROD_EQ_EMPTY; ERH_ACTIVATION_EXTRACTION_AMPLIFY_CODE_CARD; ixpow;
      TR_BASIC_IXPI_EQ_EMPTY; TR_BASIC_FINITE_IXPI; FINITE_NUMSEG_LT];
    ALL_TAC]) THEN
  (ABBREV_TAC `base = rh_view_pow (rh_view_prod (V:(real^2)view) (rh_view_bot Zc)) BB` THEN
  SUBGOAL_THEN `rh_view_carrier (base:(real^2)view) = T0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_POW; RH_VIEW_REL_PROD; RH_VIEW_REL_BOT]; ALL_TAC]) THEN
  (ABBREV_TAC `out = \l. ixfun {k | (k:num) < BB}
     (\k. erh_activation_extraction_lane_code (Wb:R->bool)
            ((w:idx->R) (ixfst (ixapp {k | (k:num) < BB} l k))))`) THEN
  (ABBREV_TAC `lines = \lc. ixfun {k | (k:num) < BB}
     (\k. erh_activation_extraction_lane_code (Zp:R->bool)
       (ring_add (r:R ring)
          (dcd (Zb:R->bool) (ixsnd (ixapp {k | (k:num) < BB} (ixfst lc) k)))
          (ring_mul r (dcd Cb (ixsnd lc))
             ((w:idx->R) (ixfst (ixapp {k | (k:num) < BB} (ixfst lc) k))))))`) THEN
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
                 (rh_activation_sensors_i (S:(idx,R)rh_activation_sensors))` THEN
  ABBREV_TAC `Mo = \p. rh_activation_sensors_masks
                         (S:(idx,R)rh_activation_sensors) (ixsnd p)` THEN
  ABBREV_TAC `xo = \p l. rh_activation_sensors_z
                 (S:(idx,R)rh_activation_sensors) (ixsnd p)
                 (ixfst (ixapp {k | (k:num) < BB} l (@j. ixfst p = Ixn j)))` THEN
  ABBREV_TAC `Asc = ixprod (ixnums BB)
                 (ixsum (rh_activation_sensors_i (S:(idx,R)rh_activation_sensors))
                        (erh_activation_extraction_lane_relevant S w d))` THEN
  ABBREV_TAC `Mcb = \p. ixcase (rh_activation_sensors_masks
                                  (S:(idx,R)rh_activation_sensors))
                               (erh_activation_extraction_lane_catalyst S s)
                               (ixsnd p)` THEN
  ABBREV_TAC `xc = \p l. ixcase
                 (\i l. rh_activation_sensors_z (S:(idx,R)rh_activation_sensors) i
                          (ixfst l))
                 (\j l. dcd (Zb:R->bool) (ixsnd l))
                 (ixsnd p)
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
      TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      RH_ACTIVATION_EXTRACTION_AMPLIFY_FORALL_IN_IXSUM; TR_BASIC_IXCASE; IMP_CONJ;
      RIGHT_FORALL_IMP_THM];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_price_center (a:B ring)
      (rh_pricing_price
        (pr:(B->real)#(plane_price_b#(R->B))))
      (rh_view_bot Zc:(real^2)view) = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_CENTER_BOT; rh_pricing; rh_plane_price; rh_price];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!l. l IN Src
        ==> ?l0 c'. l = ixpair l0 (erh_activation_extraction_lane_code Cb c') /\
                    l0 IN T0 /\ c' IN (Cb:R->bool)`
  (LABEL_TAC "src") THENL
   [REWRITE_TAC[SYM(ASSUME `ixprod T0 Cc = Src`)] THEN EXPAND_TAC "Cc" THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!l0 k. l0 IN T0 /\ (k:num) < BB
           ==> ?e z'. ixapp {k | (k:num) < BB} l0 k =
                      ixpair e (erh_activation_extraction_lane_code Zb z') /\
                      e IN rh_view_carrier (V:(real^2)view) /\ z' IN (Zb:R->bool)`
  (LABEL_TAC "t0") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ixprod (rh_view_carrier (V:(real^2)view)) Zc`; `BB:num`; `l0:idx`;
                   `k:num`] ERH_ACTIVATION_EXTRACTION_AMPLIFY_IXAPP_IN_IXPOW) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Zc" THEN
    REWRITE_TAC[TR_BASIC_IN_IXPROD; IN_IMAGE] THEN SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!l k. l IN T0 /\ k < BB
          ==> (w:idx->R) (ixfst (ixapp {k | (k:num) < BB} l k)) IN Wb /\
              ixfst (ixapp {k | (k:num) < BB} l k) IN rh_view_carrier (V:(real^2)view) /\
              dcd Zb (ixsnd (ixapp {k | (k:num) < BB} l k)) IN (Zb:R->bool)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "t0" (MP_TAC o SPECL [`l:idx`; `k:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:idx` (X_CHOOSE_THEN `z':R` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!p l. p IN Aso /\ l IN T0 ==> (xo:idx->idx->R) p l IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    EXPAND_TAC "Aso" THEN REWRITE_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_IN_ASO] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC))
      ASSUME_TAC) THEN
    EXPAND_TAC "xo" THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!p l. p IN Asc /\ l IN T0 ==> (xc:idx->idx->R) p l IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    EXPAND_TAC "Asc" THEN REWRITE_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_IN_ASC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))
      ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXPAND_TAC "xc" THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXCASE;
      RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2] THEN ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!i l. i IN rh_activation_sensors_i (S:(idx,R)rh_activation_sensors) /\
          l IN ixprod (rh_view_carrier (V:(real^2)view)) Zc
          ==> rh_activation_sensors_z S i (ixfst l) IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_pricing_mask_price (r:R ring) (a:B ring) pr t
      U0 Aso Mo (\i l. (xo:idx->idx->R) i (ixfst l)) =
    &BB * rh_pricing_mask_price r a pr t V
            (rh_activation_sensors_i (S:(idx,R)rh_activation_sensors))
            (rh_activation_sensors_masks S) (rh_activation_sensors_z S)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `a:B ring`; `pr:(B->real)#(plane_price_b#(R->B))`;
                   `t:real`; `base:(real^2)view`; `Cc:idx->bool`; `Aso:idx->bool`;
                   `Mo:idx->rh_mask`; `xo:idx->idx->R`]
      RH_PRICING_MASK_PRICE_FST) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXPAND_TAC ["base"; "Aso"; "Mo"; "xo"] THEN
    ASM_SIMP_TAC[RH_PRICING_MASK_PRICE_POW; RH_VIEW_REL_PROD; RH_VIEW_REL_BOT;
      TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; ETA_AX;
      RH_PRICING_MASK_PRICE_PROD_LABELS; REAL_ADD_RID];
    ALL_TAC]) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN `!l. l IN Src ==> ixfst l IN T0 /\ ixsnd l IN Cc`
  ASSUME_TAC THENL
   [REWRITE_TAC[SYM(ASSUME `ixprod T0 Cc = Src`)] THEN
    MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p l. p IN Aso /\ l IN Src ==> (xo:idx->idx->R) p (ixfst l) IN ring_carrier r) /\
    (!p l. p IN Asc /\ l IN Src ==> (xc:idx->idx->R) p (ixfst l) IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l. l IN Zc ==> dcd Zb (l:idx) IN (Zb:R->bool)) /\
    (!l. l IN Src ==> dcd Cb (ixsnd l) IN (Cb:R->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!l. l IN Src
        ==> (lines:idx->idx) l IN
            ixpow (IMAGE (erh_activation_extraction_lane_code (Zp:R->bool)) Zp) BB`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    REMOVE_THEN "src" (MP_TAC o SPEC `l:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l0:idx` (X_CHOOSE_THEN `c':R` STRIP_ASSUME_TAC)) THEN
    EXPAND_TAC "lines" THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT;
      IN_ELIM_THM; FUN_IN_IMAGE];
    ALL_TAC]) THEN
  (MAP_EVERY (fun (u,u',p,js) ->
   SUBGOAL_THEN
    (subst [u,`UU:(real^2)view`; u',`UU':(real^2)view`; p,`pp:real^2`;
            js,`JJ:idx->bool`]
     `rh_pricing_mask_price (r:R ring) (a:B ring) pr t
        UU Aso Mo (\i l. (xo:idx->idx->R) i (ixfst l)) <=
      rh_pricing_mask_price r a pr t UU' Aso Mo
        (\i l. xo i (ixfst l)) + norm (pp:real^2) * lib_rlog (&(CARD (JJ:idx->bool)))`)
   ASSUME_TAC THENL
    [EXPAND_TAC (fst(dest_var u)) THEN MATCH_MP_TAC RH_PRICING_MASK_PRICE_COPY THEN
     ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; FINITE_IMAGE];
     ALL_TAC])
  [`U1:(real^2)view`,`U0:(real^2)view`,`--d % rh_axis`,`Cc:idx->bool`;
   `U2:(real^2)view`,`U1:(real^2)view`,`d % rh_axis`,`Cc:idx->bool`;
   `U3:(real^2)view`,`U2:(real^2)view`,`s:real^2`,`Cc:idx->bool`;
   `U4:(real^2)view`,`U3:(real^2)view`,`s:real^2`,
   `ixpow (IMAGE (erh_activation_extraction_lane_code (Zp:R->bool)) Zp) BB`]) THEN
  (SUBGOAL_THEN
   `!x y. x IN T0 /\ y IN T0
          ==> ((out:idx->idx) x = out y <=>
               !k. k < BB
                   ==> (w:idx->R) (ixfst (ixapp {k | (k:num) < BB} x k)) =
                       w (ixfst (ixapp {k | (k:num) < BB} y k)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "out" THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM;
      ERH_ACTIVATION_EXTRACTION_LANE_CODE_INJ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_view_sup (base:(real^2)view)
      (rh_view_copy (rh_view_carrier base) s (out:idx->idx)) =
    rh_view_pow (rh_view_prod (rh_view_sup V
        (rh_view_copy (rh_view_carrier V) s (w:idx->R))) (rh_view_bot Zc)) BB`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_EXT] THEN
    MAP_EVERY X_GEN_TAC [`q:real^2`; `x:idx`; `y:idx`] THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY] THEN
    EXPAND_TAC "base" THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_POW; RH_VIEW_REL_PROD; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
      RH_VIEW_REL_BOT; INTER_IDEMPOT] THEN
    ASM_CASES_TAC `(x:idx) IN T0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(y:idx) IN T0` THEN ASM_SIMP_TAC[] THEN SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!l. l IN Zc ==> dcd (Zb:R->bool) (l:idx) IN ring_carrier (r:R ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i l. i IN ixsum (rh_activation_sensors_i (S:(idx,R)rh_activation_sensors))
                     (erh_activation_extraction_lane_relevant S w d) /\
          l IN ixprod (rh_view_carrier (V:(real^2)view)) Zc
          ==> ixcase (\i l. rh_activation_sensors_z S i (ixfst l))
                     (\j l. dcd (Zb:R->bool) (ixsnd l)) i l IN ring_carrier r`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN
      (X_CHOOSE_THEN `x:idx` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))
      ASSUME_TAC) THEN
    ASM_SIMP_TAC[TR_BASIC_IXCASE; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_pricing_mask_price (r:R ring) (a:B ring) pr t
      (rh_view_sup (base:(real^2)view)
         (rh_view_copy (rh_view_carrier base) s (out:idx->idx)))
      Asc Mcb (xc:idx->idx->R) =
    &BB * (rh_pricing_mask_price r a pr t
             (rh_view_sup V (rh_view_copy (rh_view_carrier V) s (w:idx->R)))
             (rh_activation_sensors_i (S:(idx,R)rh_activation_sensors))
             (rh_activation_sensors_masks S) (rh_activation_sensors_z S) +
           rh_pricing_mask_price r a pr t (rh_view_bot Zc)
             (erh_activation_extraction_lane_relevant S w d)
             (erh_activation_extraction_lane_catalyst S s)
             (\i l. dcd (Zb:R->bool) l))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["Asc"; "Mcb"; "xc"] THEN
    ASM_SIMP_TAC[RH_PRICING_MASK_PRICE_POW; RH_VIEW_REL_PROD; RH_VIEW_REL_BOT;
      RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FINITE_IXSUM;
      RH_ACTIVATION_EXTRACTION_AMPLIFY_FORALL_IN_IXSUM; TR_BASIC_IXCASE; ETA_AX;
      RH_PRICING_MASK_PRICE_PROD];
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
  ((SUBGOAL_THEN
   `rh_pricing_mask_price (r:R ring) (a:B ring) pr t
      U4 Asc Mcb (\i l. (xc:idx->idx->R) i (ixfst l)) <=
    rh_pricing_mask_price r a pr t U4 Aso Mo
      (\i l. (xo:idx->idx->R) i (ixfst l))`
  ASSUME_TAC) THENL
  [(MATCH_MP_TAC RH_PRICING_MASK_PRICE_LE_OF_READ THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:R ring`; `U4:(real^2)view`; `Aso:idx->bool`;
                 `Mo:idx->rh_mask`; `\i l. (xo:idx->idx->R) i (ixfst l)`]
    RH_ACTIVATION_EXTRACTION_AMPLIFY_MASK_BOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `p:idx` THEN EXPAND_TAC "Asc" THEN
  REWRITE_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_IN_ASC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  (SUBGOAL_THEN `ixpair (Ixn k) i IN Aso` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_IN_ASO]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(Mo:idx->rh_mask) (ixpair (Ixn k) i) =
    rh_activation_tent_mask (rh_activation_sensors_tent
      (S:(idx,R)rh_activation_sensors) i) /\
    (!l. (xo:idx->idx->R) (ixpair (Ixn k) i) l =
         rh_activation_sensors_z S i (ixfst (ixapp {k | (k:num) < BB} l k)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Mo" THEN EXPAND_TAC "xo" THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; rh_activation_sensors_masks;
                RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN;
                RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2];
    ALL_TAC])) THENL
   [(MP_TAC(ISPECL [`r:R ring`; `U4:(real^2)view`; `Aso:idx->bool`;
                 `Mo:idx->rh_mask`; `\i l. (xo:idx->idx->R) i (ixfst l)`;
                 `ixpair (Ixn k) i`] RH_VIEW_READ_MASK_BOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!l. (xc:idx->idx->R) (ixpair (Ixn k) (ixinl i)) l =
         rh_activation_sensors_z (S:(idx,R)rh_activation_sensors) i
           (ixfst (ixapp {k | (k:num) < BB} l k))) /\
    (Mcb:idx->rh_mask) (ixpair (Ixn k) (ixinl i)) =
    rh_activation_tent_mask (rh_activation_sensors_tent S i)`
  (fun th -> REWRITE_TAC[th]) THEN
  EXPAND_TAC "xc" THEN EXPAND_TAC "Mcb" THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXCASE;
              RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN;
              RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2;
              rh_activation_sensors_masks]);
    (SUBGOAL_THEN
   `rh_activation_tent (rh_activation_sensors_tent
       (S:(idx,R)rh_activation_sensors) i) /\
    rh_activation_tent_small (rh_activation_sensors_tent S i) d /\
    rh_activation_sensors_z S i = w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l. (xc:idx->idx->R) (ixpair (Ixn k) (ixinr i)) l =
         dcd (Zb:R->bool) (ixsnd (ixapp {k | (k:num) < BB} l k))) /\
    (Mcb:idx->rh_mask) (ixpair (Ixn k) (ixinr i)) =
    rh_activation_tent_catalyst (rh_activation_sensors_tent
      (S:(idx,R)rh_activation_sensors) i) s`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "xc" THEN EXPAND_TAC "Mcb" THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXCASE;
                RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN;
                RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXN2;
                erh_activation_extraction_lane_catalyst];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `rh_view_mask_bose (r:R ring) (U4:(real^2)view) Aso Mo
       (\i l. (xo:idx->idx->R) i (ixfst l))`;
    `rh_activation_sensors_tent (S:(idx,R)rh_activation_sensors) i`;
    `d:real`; `s:real^2`; `\y. ixinr (ixpair (ixpair (Ixn k) i) y)`;
    `\l. (xo:idx->idx->R) (ixpair (Ixn k) i) (ixfst l)`;
    `\l:idx. (dcd:(R->bool)->idx->R) Cb (ixsnd l)`;
    `\l:idx. (dcd:(R->bool)->idx->R) Zb (ixsnd (ixapp {k | (k:num) < BB} (ixfst l) k))`]
   RH_ACTIVATION_TENT_SMALL_READ_CATALYST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC) THENL
   [(X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);
    (MP_TAC(ISPECL [`r:R ring`; `U4:(real^2)view`; `Aso:idx->bool`;
                 `Mo:idx->rh_mask`; `\i l. (xo:idx->idx->R) i (ixfst l)`;
                 `ixpair (Ixn k) i`] RH_VIEW_APPLIED_MASK_BOSE) THEN
  ASM_SIMP_TAC[]);
    (MATCH_MP_TAC RH_VIEW_HAS_COMP THEN
  ASM_REWRITE_TAC[]);
    (MATCH_MP_TAC RH_VIEW_HAS_COMP THEN
  ASM_REWRITE_TAC[]);
    (MATCH_MP_TAC ERH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_ON THEN
  EXISTS_TAC `\x:idx. (dcd:(R->bool)->idx->R) Zp
                        (ixapp {k | (k:num) < BB} ((lines:idx->idx) x) k)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`U4:(real^2)view`; `s:real^2`; `lines:idx->idx`;
                   `\x:idx. (dcd:(R->bool)->idx->R) Zp (ixapp {k | (k:num) < BB} x k)`]
      RH_VIEW_HAS_COMP) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REMOVE_THEN "src" (MP_TAC o SPEC `x:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l0:idx` (X_CHOOSE_THEN `c':R` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "t0" (MP_TAC o SPECL [`l0:idx`; `k:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:idx` (X_CHOOSE_THEN `z':R` STRIP_ASSUME_TAC)) THEN
    EXPAND_TAC "lines" THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
                 IN_ELIM_THM]])]];
   ALL_TAC]) THEN
  (ABBREV_TAC `ph = rh_pricing_map (pr:(B->real)#(plane_price_b#(R->B)))` THEN
  SUBGOAL_THEN `field (a:B ring) /\ ring_homomorphism (r:R ring,a) (ph:R->B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `rh_pricing (r:R ring) (a:B ring) pr` THEN EXPAND_TAC "ph" THEN
    SIMP_TAC[rh_pricing; rh_plane_price; rh_price; rh_flex_price];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (ph:R->B) x IN ring_carrier a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`a:B ring`; `{k:num | k < BB}`; `Wb:R->bool`; `Cb:R->bool`;
                 `ph:R->B`; `ph:R->B`] RH_ACTIVATION_EXTRACTION_EXISTS_DECODER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC pinj THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:R` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `c = ring_0 (r:R ring)` (fun th ->
        UNDISCH_TAC `~(ring_0 (r:R ring) IN Cb)` THEN
        ASM_REWRITE_TAC[SYM th]) THEN
      MATCH_MP_TAC pinj THEN ASM_SIMP_TAC[RING_0];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC pinj THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `dec:R->(num->B)->(num->R)->B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sum")))] THEN
  SUBGOAL_THEN `?w0:R. w0 IN Wb` (X_CHOOSE_TAC `w0:R`) THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  ABBREV_TAC
   `Wq = ixpow (IMAGE (erh_activation_extraction_lane_code (Wb:R->bool)) Wb) BB` THEN
  ABBREV_TAC
   `Df = \c:idx ln:idx j:idx.
        if j IN Wq
        then (dec:R->(num->B)->(num->R)->B) (dcd (Cb:R->bool) c)
               (\kk. if (kk:num) < BB
                     then (ph:R->B) (dcd Zp (ixapp {k | (k:num) < BB} ln kk))
                     else ring_mul (a:B ring) (ph (dcd Cb c)) (ph w0))
               (\kk. if (kk:num) < BB then dcd Wb (ixapp {k | (k:num) < BB} j kk)
                     else w0)
        else ring_0 a`)) THEN
  ((SUBGOAL_THEN
   `rh_pricing_mask_price (r:R ring) (a:B ring) pr t
      (rh_view_sup (base:(real^2)view)
         (rh_view_copy (rh_view_carrier base) s (out:idx->idx)))
      Asc Mcb (xc:idx->idx->R) <=
    rh_pricing_mask_price r a pr t U4 Asc Mcb
      (\i l. xc i (ixfst l))`
  ASSUME_TAC) THENL
  [(MATCH_MP_TAC RH_PRICING_MASK_PRICE_DECODE THEN
  MAP_EVERY EXISTS_TAC
   [`Cc:idx->bool`; `\lc:idx. ring_1 (a:B ring)`;
    `\lc:idx. (Df:idx->idx->idx->B) (ixsnd lc) ((lines:idx->idx) lc)`] THEN
  ASM_SIMP_TAC[RING_1; RING_0] THEN REPEAT CONJ_TAC) THENL
   [(EXPAND_TAC "Df" THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[RING_0]);
    (MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_AMPLIFY_HAS_PAIR THEN
  ASM_REWRITE_TAC[]);
    (REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXPAND_TAC "Df" THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN `(out:idx->idx) l IN Wq` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["out"; "Wq"] THEN REWRITE_TAC[ixpow] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; FUN_IN_IMAGE];
    ALL_TAC] THEN
  ASM_CASES_TAC `(j:idx) IN Wq` THEN ASM_REWRITE_TAC[]) THENL
     [(ASM_SIMP_TAC[RING_MUL_LID] THEN
  EXPAND_TAC "Cc" THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IMP_CONJ; ERH_ACTIVATION_EXTRACTION_LANE_CODE_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `!kk. kk < BB
         ==> dcd Wb (ixapp {k | (k:num) < BB} j kk) IN (Wb:R->bool) /\
             erh_activation_extraction_lane_code Wb
               (dcd Wb (ixapp {k | (k:num) < BB} j kk)) =
             ixapp {k | (k:num) < BB} j kk`
  ASSUME_TAC THENL
   [X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    USE_THEN "dec" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ERH_ACTIVATION_EXTRACTION_AMPLIFY_IXAPP_IN_IXPOW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
    (ABBREV_TAC
   `wj = \kk. if (kk:num) < BB
              then (dcd:(R->bool)->idx->R) Wb (ixapp {k | (k:num) < BB} j kk)
              else w0` THEN
  ABBREV_TAC
   `wl = \i. if (i:num) < BB then (w:idx->R) (ixfst (ixapp {k | (k:num) < BB} l i))
             else w0` THEN
  ABBREV_TAC
   `zl = \i. if (i:num) < BB
             then (ph:R->B) (dcd (Zb:R->bool) (ixsnd (ixapp {k | (k:num) < BB} l i)))
             else ring_0 (a:B ring)` THEN
  TRANS_TAC EQ_TRANS `ring_sum (a:B ring) Cb (\d. (dec:R->(num->B)->(num->R)->B) d (\i.
    ring_add a ((zl:num->B) i) (ring_mul a (ph d) (ph ((wl:num->R) i)))) wj)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:R` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `kk:num` THEN
    MAP_EVERY EXPAND_TAC ["zl"; "wl"] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `?e z'. ixapp {k | (k:num) < BB} l kk =
               ixpair e (erh_activation_extraction_lane_code Zb z') /\
               e IN rh_view_carrier (V:(real^2)view) /\ z' IN (Zb:R->bool)`
      (X_CHOOSE_THEN `e:idx` (X_CHOOSE_THEN `z':R` STRIP_ASSUME_TAC)) THENL
       [USE_THEN "t0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "lines" THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
                   IN_ELIM_THM; RING_MUL] THEN
      (SUBGOAL_THEN
   `(z':R) IN ring_carrier r /\ (x:R) IN ring_carrier r /\
    (w:idx->R) e IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL]);
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL] THEN
      (SUBGOAL_THEN `(x:R) IN ring_carrier r /\ (w0:R) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL])];
    ALL_TAC]) THEN
    (USE_THEN "sum" (MP_TAC o SPECL [`wl:num->R`; `zl:num->B`; `wj:num->R`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["zl"; "wl"; "wj"] THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC]) THEN
    (AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MAP_EVERY EXPAND_TAC ["wl"; "wj"] THEN
  SIMP_TAC[IN_ELIM_THM] THEN
  EXPAND_TAC "out" THEN
  MP_TAC(ISPECL [`{k:num | k < BB}`;
                 `\k:num. IMAGE (erh_activation_extraction_lane_code (Wb:R->bool)) Wb`;
                 `j:idx`] TR_BASIC_IXFUN_IXAPP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN UNDISCH_TAC `(j:idx) IN Wq` THEN
    EXPAND_TAC "Wq" THEN REWRITE_TAC[ixpow];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]);
      (SIMP_TAC[RING_MUL_LID; RING_0; RING_SUM_0] THEN
  SUBGOAL_THEN `~((out:idx->idx) l = j)` (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((j:idx) IN Wq)` THEN
  ASM_REWRITE_TAC[])]];
   ALL_TAC]) THEN
  ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_AMPLIFY_AXIS_NORM; REAL_ABS_NEG;
    TR_BASIC_CARD_IXPOW; ERH_ACTIVATION_EXTRACTION_AMPLIFY_CODE_CARD;
    RH_ACTIVATION_EXTRACTION_AMPLIFY_RLOG_POW]);;
