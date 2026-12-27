(* ========================================================================= *)
(* Change of units of a plane price: the real power of an ultrametric        *)
(* absolute value, the plane price for it obtained by dilating the sites     *)
(* and rescaling the values, and the rescaled price model (bigger units for  *)
(* both valuation and price).                                                *)
(*                                                                           *)
(*   beal_gauss_pow_abs v a      the real power \x. v x rpow a of v          *)
(*                               (BEAL_GAUSS_ULTRA_POW,                      *)
(*                               BEAL_GAUSS_POW_ABS_APPLY, _POW_ABS_ULTRA,   *)
(*                               _POW_ABS_LE_ONE)                            *)
(*   BEAL_GAUSS_SOFT_SCALE, BEAL_GAUSS_LOG_BOT_POW                           *)
(*                               scaling of soft maxima and logarithms       *)
(*   beal_gauss_price_scale P g  the scaled plane price                      *)
(*                               (BEAL_GAUSS_PRICE_SCALE)                    *)
(*   beal_cone_pm_scale p g      the scaled price model (BEAL_CONE_PM_SCALE; *)
(*                               its components: BEAL_CONE_PM_SCALE_RING,    *)
(*                               _SCALE_AV, _SCALE_REAL)                     *)
(*                                                                           *)
(* Encoding (Tensor/rh_price_defs.ml, Beal/beal_cone_price_model.ml).        *)
(* - The field is k:A ring, an absolute value is v:A->real, and that it is   *)
(*   ultrametric is nonarchimedean_absolute_value k v (it contains           *)
(*   absolute_value k v). A real power is x rpow a.                          *)
(* - The three constants are defined for all a and g;                        *)
(*   nonarchimedean_absolute_value k v, &0 < a, &0 < g are hypotheses of the *)
(*   statements.                                                             *)
(* - beal_gauss_pow_abs v a is the function; that it is a nonarchimedean     *)
(*   absolute value is BEAL_GAUSS_POW_ABS_ULTRA.                             *)
(* - beal_gauss_price_scale P g is the value function; that it is a plane    *)
(*   price (rh_plane_price) is BEAL_GAUSS_PRICE_SCALE.                       *)
(* - Values with a bottom element are real option (rh_scale_bot,             *)
(*   rh_log_bot, rh_soft); the dilation of the sites of a layout is          *)
(*   tr_tensor_layout_map L (\a. g % a); a finite set s of the plane has the *)
(*   image IMAGE (\x. g % x) s.                                              *)
(* - A price model is the triple p:beal_pm; the scaled model has the same    *)
(*   ring (BEAL_CONE_PM_SCALE_RING).                                         *)
(* - BEAL_GAUSS_SOFT_SCALE is the theorem RH_SCALE_BOT_SOFT of               *)
(*   Tensor/rh_price_scale.ml, restated under the name of this file.         *)
(* The proof of BEAL_GAUSS_PRICE_SCALE checks each condition of a plane      *)
(* price for the scaled value function; the direct sum law (RH_PRICE_DIRECT) *)
(* uses BEAL_GAUSS_SOFT_SCALE, TR_TENSOR_FLAT_WIDTH_IMAGE_SMUL of            *)
(* Tensor/rh_price_scale.ml and TR_TENSOR_LAYOUT_SUPP_MAP of                 *)
(* Tensor/tr_tensor_layout_basic.ml, the condition RH_FLEX_PRICE_MONO_KERNEL *)
(* uses the map of a pure tensor (TR_TENSOR_LAYOUT_PURE_MAP).                *)
(* Inputs: Beal/beal_cone_price_model.ml; Tensor/rh_price_soft.ml and        *)
(* Tensor/tr_tensor_layout_restrictions.ml through Beal/beal_prelude.ml;     *)
(* Tensor/rh_price_scale.ml, which is NOT in the prelude.                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Tensor/rh_price_scale.ml";;
needs "Beal/beal_cone_price_model.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Real powers of an ultrametric absolute value.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_ULTRA_POW = prove
 (`!(k:A ring) v a.
        field k /\ nonarchimedean_absolute_value k v /\ &0 < a
        ==> !x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> v (ring_add k x y) rpow a <=
                      max (v x rpow a) (v y rpow a)`,
  ASM_SMT_TAC[ABSOLUTE_VALUE_POS; RING_ADD;
    nonarchimedean_absolute_value; REAL_LE_MAX; RPOW_LE2]);;

(* The real power of an absolute value: the function *)
let beal_gauss_pow_abs = new_definition
 `beal_gauss_pow_abs (v:A->real) (a:real) = \x. v x rpow a`;;

let BEAL_GAUSS_POW_ABS_APPLY = prove
 (`!(v:A->real) a x. beal_gauss_pow_abs v a x = v x rpow a`,
  REWRITE_TAC[beal_gauss_pow_abs]);;

(* It is a nonarchimedean absolute value *)
let BEAL_GAUSS_POW_ABS_ULTRA = prove
 (`!(k:A ring) v a.
        field k /\ nonarchimedean_absolute_value k v /\ &0 < a
        ==> nonarchimedean_absolute_value k (beal_gauss_pow_abs v a)`,
  ASM_SMT_TAC[BEAL_GAUSS_ULTRA_POW;
    nonarchimedean_absolute_value; absolute_value; BEAL_GAUSS_POW_ABS_APPLY;
    RPOW_EQ_0; RPOW_POS_LE; RPOW_MUL]);;

let BEAL_GAUSS_POW_ABS_LE_ONE = prove
 (`!(k:A ring) v a x.
        field k /\ nonarchimedean_absolute_value k v /\ &0 < a /\
        x IN ring_carrier k
        ==> (beal_gauss_pow_abs v a x <= &1 <=> v x <= &1)`,
  ASM_SMT_TAC[BEAL_GAUSS_POW_ABS_APPLY; ABSOLUTE_VALUE_POS;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; CONTRAPOS_THM; REAL_NOT_LE; RPOW_LT2;
    RPOW_ONE; REAL_POS; RPOW_1_LE; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Scaling of soft maxima and logarithms.                                    *)
(* ------------------------------------------------------------------------- *)

(* RH_SCALE_BOT_SOFT of Tensor/rh_price_scale.ml *)
let BEAL_GAUSS_SOFT_SCALE = prove
 (`!(J:B->bool) w f a.
        FINITE J /\ &0 < a
        ==> rh_scale_bot a (rh_soft J w f) =
            rh_soft J (a * w) (\i. rh_scale_bot a (f i))`,
  SIMP_TAC[RH_SCALE_BOT_SOFT]);;

let BEAL_GAUSS_LOG_BOT_POW = prove
 (`!x a. &0 <= x /\ &0 < a
         ==> rh_log_bot (x rpow a) = rh_scale_bot a (rh_log_bot x)`,
  ASM_SMT_TAC[RPOW_ZERO; RH_LOG_BOT; rh_scale_bot;
    RPOW_POS_LT; LOG_RPOW]);;

(* ------------------------------------------------------------------------- *)
(* The scaled plane price and the scaled price model.                        *)
(* ------------------------------------------------------------------------- *)

(* The scaled plane price: the value function *)
let beal_gauss_price_scale = new_definition
 `beal_gauss_price_scale (P:plane_price) (g:real) =
    \L TT. rh_scale_bot (inv g) (P (tr_tensor_layout_map L (\a. g % a)) TT)`;;

(* It is a plane price for the power of the absolute value *)
let BEAL_GAUSS_PRICE_SCALE = prove
 (`!(k:A ring) v P g.
        rh_plane_price k v P /\ &0 < g
        ==> rh_plane_price k (beal_gauss_pow_abs v (inv g))
                             (beal_gauss_price_scale P g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_plane_price] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FLEX_PRICE_SETTING) THEN
  SUBGOAL_THEN `&0 < inv g` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[rh_price] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_flex_price; BEAL_GAUSS_POW_ABS_ULTRA;
      beal_gauss_price_scale] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_SCALE_BOT_EQ_BOT; RH_FLEX_PRICE_VAL_EQ_BOT;
       TR_TENSOR_LAYOUT_REL_MAP];
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_MAP_PROD; RH_SCALE_BOT_ADD;
        RH_FLEX_PRICE_VAL_TMUL; TR_TENSOR_LAYOUT_REL_MAP];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
        `tr_tensor_layout_map (L:(real^2)layout) (\a:real^2. g % a)`;
        `c:A`; `TT:idx->A`] RH_FLEX_PRICE_VAL_SMUL) THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_MAP; RH_SCALE_BOT_ADD;
        BEAL_GAUSS_POW_ABS_APPLY; BEAL_GAUSS_LOG_BOT_POW; ABSOLUTE_VALUE_POS];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN MATCH_MP_TAC RH_SCALE_BOT_MONO THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC RH_FLEX_PRICE_MONO_KERNEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`; `f:idx->A`] THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_MAP_PROD;
        TR_TENSOR_LAYOUT_PURE_MAP; BEAL_GAUSS_POW_ABS_LE_ONE;
        TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
        TR_BASIC_IXPAIR_IN_IXPROD]];
    ASM_MESON_TAC[RH_PRICE_WIDTH_NONNEG];
    ASM_MESON_TAC[RH_PRICE_WIDTH_SINGLETON];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REWRITE_TAC[beal_gauss_price_scale] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`;
    `P:plane_price`; `J:idx->bool`; `IMAGE (\x:real^2. g % x) s`;
    `tr_tensor_layout_map (L:(real^2)layout) (\a:real^2. g % a)`;
    `TT:idx->idx->A`] RH_PRICE_DIRECT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; TR_TENSOR_LAYOUT_SUPP_MAP;
     TR_TENSOR_LAYOUT_REL_MAP; rh_is_block; IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SOFT_SCALE; TR_TENSOR_FLAT_WIDTH_IMAGE_SMUL;
               REAL_LT_IMP_LE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD);;

let beal_cone_pm_scale = new_definition
 `beal_cone_pm_scale (p:beal_pm) (g:real) =
    (beal_cone_pm_ring p,
     beal_gauss_pow_abs (beal_cone_pm_av p) (inv g),
     beal_gauss_price_scale (beal_cone_pm_price p) g)`;;

(* The scaled model has the same field *)
let BEAL_CONE_PM_SCALE_RING = prove
 (`!(p:beal_pm) g.
        beal_cone_pm_ring (beal_cone_pm_scale p g) = beal_cone_pm_ring p`,
  REWRITE_TAC[beal_cone_pm_scale; beal_cone_pm_ring]);;

(* The scaled model is a price model *)
let BEAL_CONE_PM_SCALE = prove
 (`!(p:beal_pm) g.
        beal_cone_price_model p /\ &0 < g
        ==> beal_cone_price_model (beal_cone_pm_scale p g)`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[beal_cone_price_model; beal_cone_pm_scale; beal_cone_pm_ring;
    beal_cone_pm_av; beal_cone_pm_price] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_GAUSS_PRICE_SCALE] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x rpow g`) THEN ASM_SMT_TAC[RPOW_POS_LT;
    BEAL_GAUSS_POW_ABS_APPLY; RPOW_RPOW; REAL_MUL_RINV; RPOW_POW]);;

let BEAL_CONE_PM_SCALE_AV = prove
 (`!(p:beal_pm) g x.
        beal_cone_pm_av (beal_cone_pm_scale p g) x =
        beal_cone_pm_av p x rpow (inv g)`,
  REWRITE_TAC[beal_cone_pm_scale; beal_cone_pm_av; beal_gauss_pow_abs]);;

let BEAL_CONE_PM_SCALE_REAL = prove
 (`!(p:beal_pm) g L TT.
        rh_flex_price_real (beal_cone_pm_price (beal_cone_pm_scale p g)) L TT =
        inv g * rh_flex_price_real (beal_cone_pm_price p)
                  (tr_tensor_layout_map L (\a. g % a)) TT`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_pm_scale; beal_cone_pm_price; beal_gauss_price_scale;
              rh_flex_price_real] THEN
  SPEC_TAC(`SND(SND (p:beal_pm))
              (tr_tensor_layout_map L (\a:real^2. g % a)) TT`,
           `y:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; rh_scale_bot; rh_bot_unbot;
              REAL_MUL_RZERO]);;

type_invention_error := false;;
