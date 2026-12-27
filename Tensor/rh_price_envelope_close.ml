(* ========================================================================= *)
(* Thermalization of the height bound. A wire-tight admissible price has     *)
(* the full direct sum law (RH_ENVELOPE_LE_SHARED gives the lower bound), so *)
(* it is a plane price (RH_ENVELOPE_CLOSE_UPGRADE), and with the samples of  *)
(* RH_ENVELOPE_SETTING_EXISTS_WIRE_TIGHT a cold price with the height        *)
(* property and the TP upper bound has the product formula property over     *)
(* its own field (RH_ENVELOPE_THERMALIZE); hence the height input gives the  *)
(* local product formula (RH_PRICE_LOCAL_PRODUCT_FORMULA).                   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_envelope_relay.ml,               *)
(* Tensor/rh_price_height_spec.ml and Tensor/rh_price_product_formula.ml).   *)
(* - The number field inside C is the ring                                   *)
(*   subfield_generated complex_ring Kc with number_field; its identity map  *)
(*   is \x. x; the height property, the TP upper bound and the product       *)
(*   formula property are rh_cold_price_height, rh_cold_price_tp_upper and   *)
(*   rh_cold_price_product_formula_at. No proposition names the local        *)
(*   product formula: the theorem RH_PRICE_LOCAL_PRODUCT_FORMULA states it   *)
(*   (encoding: the head of Tensor/rh_price_product_formula.ml).             *)
(* - The height input is no hypothesis of RH_PRICE_LOCAL_PRODUCT_FORMULA:    *)
(*   its proof cites RH_PRICE_HEIGHT_EXISTS_PRICE of                         *)
(*   Tensor/rh_price_height_close.ml, which this file needs for it.          *)
(* - RH_ENVELOPE_CLOSE_UPGRADE (a plane price from a wire-tight admissible   *)
(*   point) is a lemma for RH_ENVELOPE_THERMALIZE; the samples are chosen    *)
(*   inside the proof of RH_ENVELOPE_THERMALIZE.                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_height_spec.ml";;
needs "Tensor/rh_price_envelope_relay.ml";;
needs "Tensor/rh_price_height_close.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ENVELOPE_CLOSE_UPGRADE = prove
 (`!(Kc:complex->bool) (H:(real^2)layout->(idx->complex)->real option) v P.
        rh_cold_price (subfield_generated complex_ring Kc) H /\
        rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H /\
        P IN rh_envelope_points (subfield_generated complex_ring Kc) v H /\
        rh_envelope_wire_tight (subfield_generated complex_ring Kc) H P
        ==> rh_plane_price (subfield_generated complex_ring Kc) v P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_envelope_points; IN_ELIM_THM; rh_envelope_admissible] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ASM_REWRITE_TAC[rh_plane_price; rh_price] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_WIDTH_NONNEG];
    ASM_SMT_TAC[RH_PRICE_WIDTH_SINGLETON];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_flex_price_fold];
    MATCH_MP_TAC RH_FLEX_PRICE_LE_BLOCK_OF_SHARED THEN
    ASM_SMT_TAC[RH_PRICE_WIDTH_NONNEG; RH_ENVELOPE_LE_SHARED]]);;

let RH_ENVELOPE_THERMALIZE = prove
 (`!(Kc:complex->bool) (H:(real^2)layout->(idx->complex)->real option).
        number_field (subfield_generated complex_ring Kc) /\
        rh_cold_price (subfield_generated complex_ring Kc) H /\
        rh_cold_price_height (subfield_generated complex_ring Kc) H /\
        rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H
        ==> rh_cold_price_product_formula_at
              (subfield_generated complex_ring Kc) H
              (subfield_generated complex_ring Kc) (\x. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_cold_price_product_formula_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated complex_ring Kc`;
                 `H:(real^2)layout->(idx->complex)->real option`;
                 `s:(complex->bool)->bool`; `t:real`; `L:(real^2)layout`;
                 `TT:idx->complex`] RH_ENVELOPE_SETTING_EXISTS_WIRE_TIGHT) THEN
  ASM_REWRITE_TAC[rh_envelope_setting] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `p:(complex->bool)->(real^2)layout->(idx->complex)->real option`
    STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`\P. rh_envelope_setting_av (subfield_generated complex_ring Kc) t P`;
    `p:(complex->bool)->(real^2)layout->(idx->complex)->real option`] THEN
  REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `&0 <= rh_envelope_setting_score
                    (subfield_generated complex_ring Kc) H s t L TT p` THEN
    REWRITE_TAC[rh_envelope_setting_score; rh_envelope_setting_balance;
                rh_envelope_setting_gap]] THEN
  X_GEN_TAC `P:complex->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [RH_ENVELOPE_SETTING_IN_TOPSPACE]) THEN
  DISCH_TAC THEN
  REWRITE_TAC[rh_cold_price_sample; RH_ENVELOPE_SETTING_AV_APPLY] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_CLOSE_UPGRADE]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_ENVELOPE_UPPER THEN
  MAP_EVERY EXISTS_TAC [`subfield_generated complex_ring Kc`;
    `rh_envelope_setting_av (subfield_generated complex_ring Kc) t P`] THEN
  REWRITE_TAC[ETA_AX; RH_ENVELOPE_SETTING_AV_APPLY] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "rh_envelope_points")) (concl th))) THEN
  ASM_SIMP_TAC[rh_envelope_points; IN_ELIM_THM; rh_envelope_admissible]);;

let RH_PRICE_LOCAL_PRODUCT_FORMULA = prove
 (`!Kc:complex->bool.
        number_field (subfield_generated complex_ring Kc) /\
        ii IN ring_carrier (subfield_generated complex_ring Kc)
        ==> ?H:(real^2)layout->(idx->complex)->real option.
              rh_cold_price (subfield_generated complex_ring Kc) H /\
              rh_cold_price_product_formula_at
                (subfield_generated complex_ring Kc) H
                (subfield_generated complex_ring Kc) (\x. x)`,
  ASM_SMT_TAC[RH_PRICE_HEIGHT_EXISTS_PRICE; RH_ENVELOPE_THERMALIZE]);;
