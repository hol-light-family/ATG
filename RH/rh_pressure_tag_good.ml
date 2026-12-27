(* ========================================================================= *)
(* Elementary properties of good weights. Integral weights satisfy the       *)
(* hot-cold comparison sectorwise (RH_LOCAL_DATA_INTEGRAL_BALANCED) and are  *)
(* therefore good (RH_LOCAL_DATA_INTEGRAL_GOOD); good weights stay good      *)
(* along embeddings (RH_LOCAL_DATA_GOOD_RENAME) and under multiplication by  *)
(* integral factors (RH_LOCAL_DATA_GOOD_MUL).                                *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_law.ml, RH/rh_pressure_sector_rate.ml,       *)
(* Tensor/rh_price_view_push.ml).                                            *)
(*  - That a weight w is integral is rh_local_data_integral r k p D Ls w     *)
(*    (labels Ls), that it is good is rh_local_data_good r k p D TT w, that  *)
(*    it is balanced is rh_local_data_balanced r k p D TT w; the integral    *)
(*    series at a pricing P are rh_integral_series (rh_pricing_v P); the     *)
(*    weight 1 and the products of weights are those of the weight ring      *)
(*    (rh_bose_weight_ring k Ls Xs or rh_bose_weights k TT); the product     *)
(*    of a finite family of weights is ring_product over a FINITE set        *)
(*    s:J->bool.                                                             *)
(*  - The typing is explicit: valid systems with FINITE labels and rows,     *)
(*    weights in their rings, graded arrays with rh_graded k a; that e       *)
(*    embeds TT in UU is rh_bose_embeds r TT UU e.                           *)
(*  - In RH_LOCAL_DATA_GOOD_MUL_PROD the hypothesis on the factors (the      *)
(*    product of a good weight v with a factor is good) is stated for the    *)
(*    weights v in the weight ring.                                          *)
(*  - Internal lemmas: RH_TAG_GOOD_ADMISSIBLE_ABS (a copy of                 *)
(*    RH_LOCAL_DATA_ADMISSIBLE_ABS of RH/rh_pressure_tag_charge.ml, which    *)
(*    is not loaded here), RH_TAG_GOOD_POWSER_UNIV, _PRODUCT_LE_ONE (a       *)
(*    finite product of elements of absolute value at most 1), _MAP_POLY,    *)
(*    _BOSE_MAP_EQ (maps that agree on the coefficient carrier give the      *)
(*    same mapped system), _RENAME_HOM (the renaming of weights along an     *)
(*    embedding is a homomorphism; it stands in                              *)
(*    RH/rh_pressure_bose_defs.ml), _RENAME_IN, _MUL_PROD_LEMMA (finite      *)
(*    insertion product).                                                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_law.ml";;
needs "RH/rh_pressure_sector_rate.ml";;
needs "Tensor/rh_price_view_push.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integral weights.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_TAG_GOOD_ADMISSIBLE_ABS = prove
 (`!(r:A ring) (k:B ring) p D t P H.
        rh_local_data_admissible r k p D t P H
        ==> nonarchimedean_absolute_value k (rh_pricing_v P) /\
            absolute_value k (rh_pricing_v P)`,
  ASM_SMT_TAC[rh_local_data_admissible; rh_pricing; rh_plane_price; rh_price; RH_FLEX_PRICE_ULTRA;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let RH_LOCAL_DATA_INTEGRAL_ONE = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs.
        rh_local_data_integral r k p D Ls
          (ring_1 (rh_bose_weight_ring k Ls Xs))`,
  REWRITE_TAC[rh_local_data_integral; RH_BOSE_WEIGHT_RING] THEN
  ASM_SMT_TAC[RESTRICTION; RH_INTEGRAL_SERIES_ONE; RH_TAG_GOOD_ADMISSIBLE_ABS]);;

let RH_TAG_GOOD_POWSER_UNIV = prove
 (`!(k:B ring) (Xs:X->bool) f.
        f IN ring_carrier (powser_ring k Xs)
        ==> f IN ring_carrier (powser_ring k (:X))`,
  ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let RH_LOCAL_DATA_INTEGRAL_MUL = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs w v.
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs) /\
        v IN ring_carrier (rh_bose_weight_ring k Ls Xs) /\
        rh_local_data_integral r k p D Ls w /\
        rh_local_data_integral r k p D Ls v
        ==> rh_local_data_integral r k p D Ls
              (ring_mul (rh_bose_weight_ring k Ls Xs) w v)`,
  REWRITE_TAC[rh_local_data_integral; RH_BOSE_WEIGHT_RING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RESTRICTION; RH_INTEGRAL_SERIES_MUL; RH_TAG_GOOD_ADMISSIBLE_ABS;
    RH_TAG_GOOD_POWSER_UNIV]);;

let RH_LOCAL_DATA_INTEGRAL_RENAME = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs w e.
        FINITE Xs /\ w IN ring_carrier (rh_bose_weight_ring k Ls Xs) /\
        rh_local_data_integral r k p D Ls w
        ==> rh_local_data_integral r k p D Ls (rh_bose_weight_rename k Ls e w)`,
  REWRITE_TAC[rh_local_data_integral; RH_BOSE_WEIGHT_RING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME_APPLY; RH_INTEGRAL_SERIES_RENAME; RH_TAG_GOOD_ADMISSIBLE_ABS]);;

(* ------------------------------------------------------------------------- *)
(* Admissible pricings and integral weights are balanced.                    *)
(* ------------------------------------------------------------------------- *)

let RH_TAG_GOOD_PRODUCT_LE_ONE = prove
 (`!(k:B ring) v (s:K->bool) a.
        absolute_value k v /\ FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier k /\ v (a i) <= &1)
        ==> v (ring_product k s a) <= &1`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_CLAUSES; ABSOLUTE_VALUE_1; ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_MUL_BOUND; RING_PRODUCT]);;

let RH_LOCAL_DATA_ADMISSIBLE_PRESSURE_LE = prove
 (`!(r:A ring) (k:B ring) p D t P H a.
        rh_local_data_admissible r k p D t P H /\ rh_graded k a /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
               ==> rh_pricing_v P (rh_graded_coeff a l d) <= &1)
        ==> lib_ereal_le (rh_graded_pressure k a (rh_pricing_price P))
                         (rh_graded_pressure k a (rh_pricing_price H))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_LE_OF_COST_LE THEN
  MAP_EVERY EXISTS_TAC [`rh_pricing_v (P:pricing)`; `rh_pricing_v (H:pricing)`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_pricing]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_graded_cost; rh_price_cost] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_view_expand; RH_VIEW_PUSH_APPLY_FILTER; RING_SUM] THEN
  MATCH_MP_TAC RH_INTEGRAL_NONARCH_SUM_LE THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_TAG_GOOD_ADMISSIBLE_ABS) THEN
  ASM_REWRITE_TAC[REAL_POS; IN_ELIM_THM] THEN
  X_GEN_TAC `z:idx` THEN STRIP_TAC THEN
  REWRITE_TAC[RH_GRADED_SECTOR_APPLY] THEN
  MATCH_MP_TAC RH_TAG_GOOD_PRODUCT_LE_ONE THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[rh_graded; RH_GRADED_DECODE_IN; RH_GRADED_SECTOR_INDEX; rh_graded_degrees]);;

let RH_TAG_GOOD_MAP_POLY = prove
 (`!(r:A ring) (k:B ring) (Xs:X->bool) h p.
        ring_homomorphism(r,k) h /\ p IN ring_carrier(poly_ring r Xs)
        ==> h o p IN ring_carrier(poly_ring k Xs)`,
  MATCH_ACCEPT_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE);;

let RH_TAG_GOOD_BOSE_MAP_EQ = prove
 (`!(r:A ring) TT (f:A->B) g.
        rh_bose r TT /\ (!x. x IN ring_carrier r ==> f x = g x)
        ==> rh_bose_map TT f = rh_bose_map TT g`,
  MATCH_ACCEPT_TAC RH_LOCAL_DATA_SIDES_MAP_CONGR);;

let RH_LOCAL_DATA_ADMISSIBLE_PRESS_LE = prove
 (`!(r:A ring) (k:B ring) p D t P H TT w.
        rh_local_data_admissible r k p D t P H /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        (!l. l IN rh_bose_l TT ==> rh_integral_series (rh_pricing_v P) (w l))
        ==> lib_ereal_le (rh_bose_press k TT P t w) (rh_bose_press k TT H t w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_press] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  SUBGOAL_THEN
   `rh_bose_map TT (rh_pricing_map (H:pricing)) = rh_bose_map TT (rh_pricing_map (P:pricing))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_TAG_GOOD_BOSE_MAP_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_ADMISSIBLE_PRESSURE_LE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `p:num`; `D:(A,B)rh_local_data`; `t:real`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,k:B ring) (rh_pricing_map (P:pricing))`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_GRADED; RH_BOSE_MAP; rh_bose_l; rh_bose_map; rh_bose_label; rh_bose_x];
    ALL_TAC] THEN
  REWRITE_TAC[RH_BOSE_GRADED_COEFF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `l IN rh_bose_l (TT:(A)rh_bose)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_l; rh_bose_graded; rh_graded_label; rh_bose_map; rh_bose_label;
     rh_bose_l];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_POWERS_MAP; RH_SIGNAL_MAP_APPLY] THEN
  SUBGOAL_THEN
   `rh_integral_series (rh_pricing_v (P:pricing))
      (poly_mul (k:B ring) ((w:idx->(idx->num)->B) (l:idx)) (rh_pricing_map P o rh_bose_powers (r:A ring) (TT:(A)rh_bose) (SND (d:(idx->num)#(idx->num))) l))`
  MP_TAC THENL
   [ALL_TAC; SIMP_TAC[rh_integral_series]] THEN
  MATCH_MP_TAC RH_INTEGRAL_SERIES_MUL THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_TAG_GOOD_ADMISSIBLE_ABS) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `rh_bose_powers (r:A ring) (TT:(A)rh_bose) (SND (d:(idx->num)#(idx->num))) (l:idx) IN
                ring_carrier (poly_ring (r:A ring) (rh_bose_x TT))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `SND (d:(idx->num)#(idx->num))`]
      RH_BOSE_POWERS_IN) THEN
    ASM_SIMP_TAC[rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(w:idx->(idx->num)->B) IN ring_carrier (rh_bose_weights (k:B ring) (TT:(A)rh_bose))` THEN
    REWRITE_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_TAG_GOOD_POWSER_UNIV];
    ASM_SMT_TAC[RH_TAG_GOOD_POWSER_UNIV; POLY_IN_POWSER_RING; RH_TAG_GOOD_MAP_POLY];
    ASM_SMT_TAC[rh_integral_series; o_THM; rh_pricing; POLY_MONOMIAL_IN_CARRIER]]);;

let RH_LOCAL_DATA_INTEGRAL_BALANCED = prove
 (`!(r:A ring) (k:B ring) p D TT w.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_integral r k p D (rh_bose_l TT) w
        ==> rh_local_data_balanced r k p D TT w`,
  ASM_SIMP_TAC[rh_local_data_balanced; RH_LOCAL_DATA_REL_OF_LE; RH_LOCAL_DATA_ADMISSIBLE_PRESS_LE;
    rh_local_data_integral]);;

let RH_TAG_GOOD_RENAME_IN = prove
 (`!(k:B ring) (TT:(A)rh_bose) UU (r:A ring) e w.
        FINITE (rh_bose_x TT) /\ rh_bose_embeds r TT UU e /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_weight_rename k (rh_bose_l TT) e w IN
            ring_carrier (rh_bose_weights k UU)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RH_TAG_GOOD_RENAME_HOM]);;

let RH_LOCAL_DATA_INTEGRAL_GOOD = prove
 (`!(r:A ring) (k:B ring) p D TT w.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_integral r k p D (rh_bose_l TT) w
        ==> rh_local_data_good r k p D TT w`,
  ASM_SMT_TAC[rh_local_data_good; rh_bose_embeds; RH_TAG_GOOD_RENAME_IN;
    RH_LOCAL_DATA_INTEGRAL_BALANCED; RING_MUL; rh_bose_weights; RH_LOCAL_DATA_INTEGRAL_MUL;
    RH_LOCAL_DATA_INTEGRAL_RENAME]);;

(* ------------------------------------------------------------------------- *)
(* Good weights.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_GOOD_ONE = prove
 (`!(r:A ring) (k:B ring) p D TT.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT)
        ==> rh_local_data_good r k p D TT (ring_1 (rh_bose_weights k TT))`,
  ASM_SMT_TAC[RH_LOCAL_DATA_INTEGRAL_GOOD; RING_1; rh_bose_weights; RH_LOCAL_DATA_INTEGRAL_ONE]);;

let RH_LOCAL_DATA_GOOD_BALANCED = prove
 (`!(r:A ring) (k:B ring) p D TT w.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_good r k p D TT w
        ==> rh_local_data_balanced r k p D TT w`,
  ASM_SMT_TAC[rh_local_data_good; RH_BOSE_EMBEDS_REFL; RING_1; rh_bose_weights;
    RH_LOCAL_DATA_INTEGRAL_ONE; RH_BOSE_WEIGHT_RENAME_ID; RING_MUL_RID]);;

let RH_LOCAL_DATA_GOOD_RENAME = prove
 (`!(r:A ring) (k:B ring) p D TT UU e w.
        rh_bose r TT /\ rh_bose r UU /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_good r k p D TT w /\ rh_bose_embeds r TT UU e
        ==> rh_local_data_good r k p D UU
              (rh_bose_weight_rename k (rh_bose_l TT) e w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)` ASSUME_TAC
  THENL [ASM_SMT_TAC[rh_bose_embeds]; ALL_TAC] THEN
  REWRITE_TAC[rh_local_data_good] THEN
  MAP_EVERY X_GEN_TAC [`VV:(A)rh_bose`; `d:idx->idx`; `u:idx->(idx->num)->B`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) d
      (rh_bose_weight_rename k (rh_bose_l TT) e (w:idx->(idx->num)->B)) =
    rh_bose_weight_rename k (rh_bose_l TT) ((d:idx->idx) o (e:idx->idx)) w`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME_RENAME; rh_bose_weights];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_local_data_good; RH_BOSE_EMBEDS_TRANS]);;

let RH_LOCAL_DATA_GOOD_MUL = prove
 (`!(r:A ring) (k:B ring) p D TT w v.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_good r k p D TT w /\
        rh_local_data_integral r k p D (rh_bose_l TT) v
        ==> rh_local_data_good r k p D TT (ring_mul (rh_bose_weights k TT) w v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_good] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TAG_GOOD_RENAME_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_HOMOMORPHISM_IN_CARRIER] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`UU:(A)rh_bose`; `e:idx->idx`;
    `ring_mul (rh_bose_weights (k:B ring) (UU:(A)rh_bose))
       (rh_bose_weight_rename k (rh_bose_l (TT:(A)rh_bose)) (e:idx->idx) v) u`]) THEN
  ASM_SMT_TAC[rh_bose_embeds; RING_MUL; RH_LOCAL_DATA_INTEGRAL_MUL;
    RH_LOCAL_DATA_INTEGRAL_RENAME; RING_HOMOMORPHISM_IN_CARRIER; rh_bose_weights]);;

let RH_TAG_GOOD_MUL_PROD_LEMMA = prove
 (`!(R:B ring) (G:B->bool) (z:J->B) s.
        FINITE s
        ==> !w. w IN ring_carrier R /\ G w /\
                (!i. i IN s
                     ==> z i IN ring_carrier R /\
                         !v. v IN ring_carrier R /\ G v
                             ==> G (ring_mul R v (z i)))
                ==> G (ring_mul R w (ring_product R s z))`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`s:J->bool`,`s:J->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[RING_PRODUCT_CLAUSES; RING_MUL_RID;
    RING_MUL_ASSOC; RING_PRODUCT; RING_MUL]);;

let RH_LOCAL_DATA_GOOD_MUL_PROD = prove
 (`!(r:A ring) (k:B ring) p D TT w (s:J->bool) z.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE s /\ w IN ring_carrier (rh_bose_weights k TT) /\
        (!i. i IN s ==> z i IN ring_carrier (rh_bose_weights k TT)) /\
        rh_local_data_good r k p D TT w /\
        (!i v. i IN s /\ v IN ring_carrier (rh_bose_weights k TT) /\
               rh_local_data_good r k p D TT v
               ==> rh_local_data_good r k p D TT
                     (ring_mul (rh_bose_weights k TT) v (z i)))
        ==> rh_local_data_good r k p D TT
              (ring_mul (rh_bose_weights k TT) w
                 (ring_product (rh_bose_weights k TT) s z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_bose_weights (k:B ring) (TT:(A)rh_bose)`;
                 `rh_local_data_good (r:A ring) (k:B ring) p D (TT:(A)rh_bose)`;
                 `z:J->idx->(idx->num)->B`; `s:J->bool`]
    RH_TAG_GOOD_MUL_PROD_LEMMA) THEN
  ASM_SMT_TAC[]);;
