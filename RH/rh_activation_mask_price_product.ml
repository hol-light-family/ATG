(* ========================================================================= *)
(* Additivity of the mask price on products of independent labels and        *)
(* independent masks (from Bose product additivity, the systems being        *)
(* identified by their universal property): products                         *)
(* (RH_PRICING_MASK_PRICE_PROD), added independent labels                    *)
(* (RH_PRICING_MASK_PRICE_PROD_LABELS), added center-only labels             *)
(* (RH_PRICING_MASK_PRICE_FST) and powers (RH_PRICING_MASK_PRICE_POW).       *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_basic.ml; views of                  *)
(* Tensor/rh_price_view_defs.ml; idx codes of Tensor/tr_basic.ml). Pricings, *)
(* labels, masks and signals as in RH/rh_activation_mask_price_basic.ml.     *)
(* The product of V and W is rh_view_prod V W on the labels ixprod of the    *)
(* carriers, with the projections ixfst and ixsnd; its masks are indexed by  *)
(* ixsum As Bs, and masks and signals are put together by ixcase. V with     *)
(* added center-only labels is                                               *)
(* rh_view_comap (ixprod (rh_view_carrier V) Ls) V ixfst with Ls FINITE and  *)
(* nonempty. The power of V is rh_view_pow V n (labels                       *)
(* ixpow (rh_view_carrier V) n, with the components of a label by ixapp on   *)
(* the numbers j < n); its masks are indexed by ixprod (ixnums n) As, whose  *)
(* elements are ixpair (Ixn j) a, so the number of an index i is             *)
(* @j. ixfst i = Ixn j and its mask index is ixsnd i. The central price of   *)
(* W is rh_price_center k (rh_pricing_price pr) W.                           *)
(* Internal lemmas: RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_EMBEDS             *)
(* (embeddings out of masked views), _PRESS_PROD (the additivity of the      *)
(* pressures, by the Bose product law and the Yoneda trick, with the row     *)
(* bijection _ROW_BIJ) and _EQUIV (reindexing the masks along a              *)
(* BIJ e As Bs of mask indices). The power case is an induction on n:        *)
(* _CONS_BIJ is the bijection of ixprod X (ixpow X n) with ixpow X (SUC n)   *)
(* that conses a label onto a tuple, _POW_COMAP says that                    *)
(* rh_view_pow V (SUC n) pulled back along it is                             *)
(* rh_view_prod V (rh_view_pow V n), _MASK_BIJ splits off the masks of       *)
(* index 0. Other lemmas: _EMPTY_EMBEDS, _CENTER_LE, _COMAP_FST,             *)
(* _COMAP_SND, _VIEW_FACTS, _INL_BIJ, _FLEX, _IXN_SELECT, _FORALL_LT_SUC,    *)
(* _FORALL_IN_IXNUMS, _IXNUMS_0, _CONS_APP, _IXN_IN_IXNUMS, _SELECT_EQ,      *)
(* _IXPROD_EMPTY, _POW_NONEMPTY, _FORALL_IXNUMS_PROD.                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_activation_mask_price_change.ml";;
needs "RH/rh_pressure_mask_reindex.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: embeddings out of masked views, the row bijection and   *)
(* the additivity of the pressures, reindexing of the masks, and the codes   *)
(* of powers (consing a label onto a tuple, splitting off the first mask).   *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_MASK_PRICE_PRODUCT_EMPTY_EMBEDS = prove
 (`!(r:A ring) (V:(real^2)view) (VV:(A)rh_bose) (g:idx->idx).
        rh_bose_embeds r (rh_bose_empty V) VV g <=>
        rh_bose_l VV = rh_view_carrier V /\
        rh_view_le (rh_view_center V) (rh_view_center (rh_bose_label VV))`,
  REWRITE_TAC[rh_bose_embeds; rh_bose_empty; rh_bose_l; rh_bose_label;
              rh_bose_x; rh_bose_i; NOT_IN_EMPTY]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_EMBEDS = prove
 (`!(r:A ring) (V:(real^2)view) As (M:idx->rh_mask) (x:idx->idx->A)
    (VV:(A)rh_bose) (f:idx->idx).
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        (!u v. u IN ixsum {} (ixsigma As (\i. rh_mask_y (M i))) /\
               v IN ixsum {} (ixsigma As (\i. rh_mask_y (M i))) /\
               f u = f v ==> u = v)
        ==> (rh_bose_embeds r (rh_view_mask_bose r V As M x) VV f <=>
             rh_bose_l VV = rh_view_carrier V /\
             rh_view_le (rh_view_center V) (rh_view_center (rh_bose_label VV)) /\
             (!i. i IN As
                  ==> rh_mask_applied r (M i) VV (\y. f (ixinr (ixpair i y)))
                        (rh_signal_c r (rh_view_carrier V) (x i))))`,
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; rh_view_mask_bose;
    RH_BOSE_MASKS_EMBEDS_IFF; RH_BOSE_SIGNAL_C_IN;
    RH_ACTIVATION_MASK_PRICE_PRODUCT_EMPTY_EMBEDS; RH_SIGNAL_RENAME_C]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_CENTER_LE = prove
 (`!(V:(real^2)view) (W:(real^2)view) (C:(real^2)view).
        rh_view_le (rh_view_center (rh_view_prod V W)) C <=>
        rh_view_le (rh_view_center
          (rh_view_comap (ixprod (rh_view_carrier V) (rh_view_carrier W))
                         V ixfst)) C /\
        rh_view_le (rh_view_center
          (rh_view_comap (ixprod (rh_view_carrier V) (rh_view_carrier W))
                         W ixsnd)) C`,
  ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD; RH_VIEW_REL_COMAP]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_COMAP_FST = prove
 (`!(V:(real^2)view) (Ls:idx->bool).
        rh_view_carrier (rh_view_comap (ixprod (rh_view_carrier V) Ls) V ixfst) =
        ixprod (rh_view_carrier V) Ls /\
        (!l. l IN ixprod (rh_view_carrier V) Ls ==> ixfst l IN rh_view_carrier V)`,
  REWRITE_TAC[RH_VIEW_REL_COMAP; EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_COMAP_SND = prove
 (`!(Ls:idx->bool) (W:(real^2)view).
        rh_view_carrier (rh_view_comap (ixprod Ls (rh_view_carrier W)) W ixsnd) =
        ixprod Ls (rh_view_carrier W) /\
        (!l. l IN ixprod Ls (rh_view_carrier W) ==> ixsnd l IN rh_view_carrier W)`,
  REWRITE_TAC[RH_VIEW_REL_COMAP; EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_ROW_BIJ = prove
 (`!As Bs (M:idx->rh_mask) (N:idx->rh_mask).
        BIJ (ixcase (\x. x)
               (\q. ixcase (\i. ixinl (ixinr (ixpair i (ixsnd q))))
                           (\j. ixinr (ixinr (ixpair j (ixsnd q)))) (ixfst q)))
            (ixsum {} (ixsigma (ixsum As Bs) (\c. rh_mask_y (ixcase M N c))))
            (ixsum (ixsum {} (ixsigma As (\i. rh_mask_y (M i))))
                   (ixsum {} (ixsigma Bs (\j. rh_mask_y (N j)))))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_BOSE_REINDEX_BIJ_INVERSE THEN
  EXISTS_TAC
   `ixcase (ixcase (\x. x) (\q. ixinr (ixpair (ixinl (ixfst q)) (ixsnd q))))
           (ixcase (\x. x) (\q. ixinr (ixpair (ixinr (ixfst q)) (ixsnd q))))` THEN
  ASM_SIMP_TAC[RH_BOSE_FORALL_IXSUM; NOT_IN_EMPTY; RH_MASK_FORALL_IXSIGMA;
    RH_BOSE_REINDEX_FORALL_SIGMA_SUM; TR_BASIC_IXCASE; TR_BASIC_IXPAIR;
    TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_FACTS = prove
 (`!(r:A ring) (V:(real^2)view) As (M:idx->rh_mask) (x:idx->idx->A).
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_bose r (rh_view_mask_bose r V As M x) /\
            rh_bose_l (rh_view_mask_bose r V As M x) = rh_view_carrier V /\
            rh_bose_label (rh_view_mask_bose r V As M x) = V /\
            rh_bose_x (rh_view_mask_bose r V As M x) =
            ixsum {} (ixsigma As (\i. rh_mask_y (M i))) /\
            FINITE (ixsum {} (ixsigma As (\i. rh_mask_y (M i))))`,
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; rh_view_mask_bose;
    RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_MASKS; RH_BOSE_SIGNAL_C_IN; rh_bose_empty;
    rh_bose_label; TR_BASIC_FINITE_IXSUM; FINITE_EMPTY; TR_BASIC_FINITE_IXSIGMA;
    rh_mask_valid]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_PRESS_PROD = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (W:(real^2)view) (As:idx->bool)
    (M:idx->rh_mask) (x:idx->idx->A) (Bs:idx->bool) (N:idx->rh_mask)
    (y:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier W) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        FINITE Bs /\ (!i. i IN Bs ==> rh_mask_valid (N i)) /\
        (!i l. i IN Bs /\ l IN rh_view_carrier W ==> y i l IN ring_carrier r)
        ==> rh_bose_press k
              (rh_view_mask_bose r (rh_view_prod V W) (ixsum As Bs) (ixcase M N)
                 (ixcase (\i l. x i (ixfst l)) (\j l. y j (ixsnd l)))) pr t
              (ring_1 (rh_bose_weights k
                (rh_view_mask_bose r (rh_view_prod V W) (ixsum As Bs)
                   (ixcase M N)
                   (ixcase (\i l. x i (ixfst l)) (\j l. y j (ixsnd l)))))) =
            lib_ereal_add
              (rh_bose_press k (rh_view_mask_bose r V As M x) pr t
                 (ring_1 (rh_bose_weights k (rh_view_mask_bose r V As M x))))
              (rh_bose_press k (rh_view_mask_bose r W Bs N y) pr t
                 (ring_1 (rh_bose_weights k (rh_view_mask_bose r W Bs N y))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_law_at (r:A ring) (k:B ring) pr t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_LAW];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `W:(real^2)view`; `Bs:idx->bool`;
                 `N:idx->rh_mask`; `y:idx->idx->A`]
    RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_view_prod (V:(real^2)view) W`;
                 `ixsum As Bs`; `ixcase (M:idx->rh_mask) N`;
                 `ixcase (\i l. (x:idx->idx->A) i (ixfst l))
                         (\j l. (y:idx->idx->A) j (ixsnd l))`]
    RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_FACTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_BOSE_FORALL_IXSUM; TR_BASIC_IXCASE;
                 RH_VIEW_REL_PROD; TR_BASIC_IN_IXSUM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXCASE; TR_BASIC_IXPROD_FST_SND];
    STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_BOSE_LAW_AT_PROD_FIELD) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`rh_view_mask_bose (r:A ring) V As M x`;
    `rh_view_mask_bose (r:A ring) W Bs N y`;
    `ring_1 (rh_bose_weights (k:B ring) (rh_view_mask_bose (r:A ring) V As M x))`;
    `ring_1 (rh_bose_weights (k:B ring) (rh_view_mask_bose (r:A ring) W Bs N y))`]) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_view_mask_bose (r:A ring) V As M x`;
                 `rh_view_mask_bose (r:A ring) W Bs N y`] RH_BOSE_PROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `ixcase (\x. x)
       (\q. ixcase (\i. ixinl (ixinr (ixpair i (ixsnd q))))
                   (\j. ixinr (ixinr (ixpair j (ixsnd q)))) (ixfst q))`] THEN
  ASM_REWRITE_TAC[RING_1] THEN
  SUBGOAL_THEN
   `rh_bose_x (rh_bose_prod (r:A ring) (rh_view_mask_bose r V As M x)
                (rh_view_mask_bose r W Bs N y)) =
    ixsum (ixsum {} (ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i))))
          (ixsum {} (ixsigma Bs (\i. rh_mask_y ((N:idx->rh_mask) i))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_bose_prod; rh_bose_x];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_prod (V:(real^2)view) W) =
                ixprod (rh_view_carrier V) (rh_view_carrier W)`
  ASSUME_TAC THENL [REWRITE_TAC[RH_VIEW_REL_PROD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_ROW_BIJ] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD];
    MATCH_MP_TAC TR_BASIC_FINITE_IXSUM THEN ASM_REWRITE_TAC[];
    (TRANS_TAC EQ_TRANS
   `ring_1 (rh_bose_weight_ring (k:B ring)
      (ixprod (rh_view_carrier (V:(real^2)view)) (rh_view_carrier (W:(real^2)view)))
      (ixsum (ixsum {} (ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i))))
             (ixsum {} (ixsigma Bs (\i. rh_mask_y ((N:idx->rh_mask) i))))))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_weights] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    MATCH_MP_TAC RH_BOSE_WEIGHT_RENAME THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL RH_ACTIVATION_MASK_PRICE_PRODUCT_ROW_BIJ) THEN
    SIMP_TAC[BIJ; INJ];
    ASM_SMT_TAC[rh_bose_weights; RH_BOSE_WEIGHT_PROD_ONE_ONE; TR_BASIC_IXPROD_FST_SND]]);
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_EMBEDS o
    lhand o snd) THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXSUM THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RH_BOSE_FORALL_IXSUM; TR_BASIC_IXCASE];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; RH_BOSE_FORALL_IXSUM;
                TR_BASIC_IXCASE] THEN
    ASM_REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC RH_BOSE_REINDEX_INJ_COMPOSE THEN
    EXISTS_TAC
     `ixsum (ixsum {} (ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i))))
            (ixsum {} (ixsigma Bs (\i. rh_mask_y ((N:idx->rh_mask) i))))` THEN
    ASM_REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_ROW_BIJ]];
   DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_PROD_EMBEDS_IFF o rand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RH_VIEW_COMAP_MASK_BOSE; RH_ACTIVATION_MASK_PRICE_PRODUCT_COMAP_FST;
           RH_ACTIVATION_MASK_PRICE_PRODUCT_COMAP_SND] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_EMBEDS o
    lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_COMAP_FST] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
      MATCH_MP_TAC RH_BOSE_REINDEX_INJ_INL THEN
      EXISTS_TAC `ixsum {} (ixsigma Bs (\i. rh_mask_y ((N:idx->rh_mask) i)))` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_EMBEDS o
    rand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_COMAP_SND] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
      MATCH_MP_TAC RH_BOSE_REINDEX_INJ_INR THEN
      EXISTS_TAC `ixsum {} (ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i)))` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_COMAP_FST;
    RH_ACTIVATION_MASK_PRICE_PRODUCT_COMAP_SND;
    RH_ACTIVATION_MASK_PRICE_PRODUCT_CENTER_LE; RH_BOSE_FORALL_IXSUM; TR_BASIC_IXCASE;
    o_THM; TR_BASIC_IXPAIR] THEN
  CONV_TAC TAUT)]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_EQUIV = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (Bs:idx->bool) (e:idx->idx)
    (M:idx->rh_mask) (x:idx->idx->A) (N:idx->rh_mask) (y:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\
        FINITE As /\ BIJ e As Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j)) /\
        (!j l. j IN Bs /\ l IN rh_view_carrier V ==> y j l IN ring_carrier r) /\
        (!i. i IN As ==> M i = N (e i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l = y (e i) l)
        ==> rh_pricing_mask_price r k pr t V As M x =
            rh_pricing_mask_price r k pr t V Bs N y`,
  ASM_SMT_TAC[rh_pricing_mask_price; RH_BOSE_NORM_PRESS_EQUIV;
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; FINITE_EMPTY; RING_1; RH_BOSE_SIGNAL_C_IN;
    rh_signal_c; RESTRICTION_EXTENSION]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_INL_BIJ = prove
 (`!As:idx->bool. BIJ ixinl As (ixsum As {})`,
  ASM_SMT_TAC[BIJ; INJ; SURJ; TR_BASIC_IN_IXSUM; TR_BASIC_IXSUM_INJ]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_FLEX = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing).
        rh_pricing r k pr
        ==> rh_flex_price k (rh_pricing_v pr) (rh_pricing_price pr)`,
  SIMP_TAC[rh_pricing; rh_plane_price; rh_price]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_IXN_SELECT = prove
 (`!j. (@j'. Ixn j = Ixn j') = j`,
  REWRITE_TAC[TR_BASIC_IDX_INJ] THEN MESON_TAC[]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_LT_SUC = prove
 (`!P n. (!i. i < SUC n ==> P i) <=> P 0 /\ (!j. j < n ==> P (SUC j))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[LT_0; LT_SUC];
    STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[LT_SUC]]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_IN_IXNUMS = prove
 (`!P n. (!a. a IN ixnums n ==> P a) <=> (!i. i < n ==> P (Ixn i))`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN MESON_TAC[]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_IXNUMS_0 = prove
 (`ixnums 0 = {}`,
  REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXNUMS; NOT_IN_EMPTY; LT]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_CONS_BIJ = prove
 (`!(X:idx->bool) n.
        BIJ (\l. ixfun {i | i < SUC n}
                   (\i. if i = 0 then ixfst l
                        else ixapp {i | i < n} (ixsnd l) (i - 1)))
            (ixprod X (ixpow X n)) (ixpow X (SUC n))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_BOSE_REINDEX_BIJ_INVERSE THEN
  EXISTS_TAC `\a. ixpair (ixapp {i | i < SUC n} a 0)
                         (ixfun {i | i < n}
                            (\i. ixapp {i | i < SUC n} a (SUC i)))` THEN
  SIMP_TAC[ixpow; TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    TR_BASIC_FORALL_IN_IXPI; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_BASIC_IXAPP_IXFUN;
    TR_BASIC_IXFUN_EQ; LT_0; LT_SUC; RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_LT_SUC;
    NOT_SUC; SUC_SUB1]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_CONS_APP = prove
 (`!(l:idx) n.
        ixapp {i | i < SUC n}
          (ixfun {i | i < SUC n}
             (\i. if i = 0 then ixfst l
                  else ixapp {i | i < n} (ixsnd l) (i - 1))) 0 = ixfst l /\
        (!j. j < n
             ==> ixapp {i | i < SUC n}
                   (ixfun {i | i < SUC n}
                      (\i. if i = 0 then ixfst l
                           else ixapp {i | i < n} (ixsnd l) (i - 1))) (SUC j) =
                 ixapp {i | i < n} (ixsnd l) j)`,
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_0; LT_SUC;
           NOT_SUC; SUC_SUB1]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_POW_COMAP = prove
 (`!(V:(real^2)view) n.
        rh_view_comap (ixprod (rh_view_carrier V) (ixpow (rh_view_carrier V) n))
          (rh_view_pow V (SUC n))
          (\l. ixfun {i | i < SUC n}
                 (\i. if i = 0 then ixfst l
                      else ixapp {i | i < n} (ixsnd l) (i - 1))) =
        rh_view_prod V (rh_view_pow V n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_VIEW_EXT] THEN
  MAP_EVERY X_GEN_TAC [`s:real^2`; `a:idx`; `b:idx`] THEN
  REWRITE_TAC[RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; RH_VIEW_REL_POW] THEN
  ASM_CASES_TAC `a IN ixprod (rh_view_carrier (V:(real^2)view))
                             (ixpow (rh_view_carrier V) n)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `b IN ixprod (rh_view_carrier (V:(real^2)view))
                             (ixpow (rh_view_carrier V) n)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rh_view_carrier (V:(real^2)view)`; `n:num`]
    RH_ACTIVATION_MASK_PRICE_PRODUCT_CONS_BIJ) THEN
  REWRITE_TAC[BIJ; INJ] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_LT_SUC; TR_BASIC_IXPROD_FST_SND;
    RH_ACTIVATION_MASK_PRICE_PRODUCT_CONS_APP]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_IXN_IN_IXNUMS = prove
 (`!j n. Ixn j IN ixnums n <=> j < n`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN MESON_TAC[]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_SELECT_EQ = prove
 (`!a:num. (@j. a = j) = a`,
  MESON_TAC[]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_MASK_BIJ = prove
 (`!(As:idx->bool) n.
        BIJ (\i. if ixfst i = Ixn 0 then ixinl (ixsnd i)
                 else ixinr (ixpair (Ixn ((@j. ixfst i = Ixn j) - 1))
                                    (ixsnd i)))
            (ixprod (ixnums (SUC n)) As) (ixsum As (ixprod (ixnums n) As))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_BOSE_REINDEX_BIJ_INVERSE THEN
  EXISTS_TAC `ixcase (\a. ixpair (Ixn 0) a)
                     (\q. ixpair (Ixn (SUC (@j. ixfst q = Ixn j))) (ixsnd q))` THEN
  SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_IN_IXNUMS; RH_BOSE_FORALL_IXSUM;
    RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_LT_SUC; TR_BASIC_IXPAIR; TR_BASIC_IXCASE;
    TR_BASIC_IDX_INJ; NOT_SUC; SUC_SUB1; TR_BASIC_IXINL_IN_IXSUM;
    TR_BASIC_IXPAIR_IN_IXPROD; RH_ACTIVATION_MASK_PRICE_PRODUCT_IXN_IN_IXNUMS; LT_0;
    LT_SUC; RH_ACTIVATION_MASK_PRICE_PRODUCT_SELECT_EQ]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_IXPROD_EMPTY = prove
 (`!Y. ixprod {} Y = {}`,
  REWRITE_TAC[TR_BASIC_IXPROD_EQ_EMPTY]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_POW_NONEMPTY = prove
 (`!(X:idx->bool) n. ~(X = {}) ==> ~(ixpow X n = {})`,
  REWRITE_TAC[ixpow; TR_BASIC_IXPI_EQ_EMPTY] THEN MESON_TAC[]);;

let RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_IXNUMS_PROD = prove
 (`!P m (As:idx->bool).
        (!i. i IN ixprod (ixnums m) As ==> P i) <=>
        (!j a. j < m /\ a IN As ==> P (ixpair (Ixn j) a))`,
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
  MESON_TAC[]);;

let RH_PRICING_MASK_PRICE_PROD = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (W:(real^2)view) (As:idx->bool)
    (M:idx->rh_mask) (x:idx->idx->A) (Bs:idx->bool) (N:idx->rh_mask)
    (y:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        FINITE Bs /\ (!i. i IN Bs ==> rh_mask_valid (N i)) /\
        (!i. i IN Bs ==> rh_pl_fun (rh_mask_profile (N i)) (vec 0) < &0) /\
        (!i l. i IN Bs /\ l IN rh_view_carrier W ==> y i l IN ring_carrier r)
        ==> rh_pricing_mask_price r k pr t (rh_view_prod V W) (ixsum As Bs)
              (ixcase M N)
              (ixcase (\i l. x i (ixfst l)) (\j l. y j (ixsnd l))) =
            rh_pricing_mask_price r k pr t V As M x +
            rh_pricing_mask_price r k pr t W Bs N y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_MASK_PRICE_PRODUCT_PRESS_PROD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
      `t:real`] RH_PRICING_PRESS_MASK_BOSE) THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL [`V:(real^2)view`; `As:idx->bool`; `M:idx->rh_mask`;
                   `x:idx->idx->A`] th) THEN
    MP_TAC(ISPECL [`W:(real^2)view`; `Bs:idx->bool`; `N:idx->rh_mask`;
                   `y:idx->idx->A`] th) THEN
    MP_TAC(ISPECL [`rh_view_prod (V:(real^2)view) W`; `ixsum As Bs`;
                   `ixcase (M:idx->rh_mask) N`;
                   `ixcase (\i l. (x:idx->idx->A) i (ixfst l))
                           (\j l. (y:idx->idx->A) j (ixsnd l))`] th)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
      TR_BASIC_FINITE_IXSUM; RH_BOSE_FORALL_IXSUM; TR_BASIC_IXCASE; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[lib_ereal_add; LIB_EREAL_INJ; RH_BOSE_PRODUCTS_SUM_IXSUM;
    TR_BASIC_IXCASE] THEN
  MATCH_ACCEPT_TAC(REAL_ARITH
   `!p p1 p2 s1 s2:real. p + s1 + s2 = (p1 + s1) + p2 + s2 ==> p = p1 + p2`));;

let RH_PRICING_MASK_PRICE_PROD_LABELS = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (W:(real^2)view) (As:idx->bool)
    (M:idx->rh_mask) (x:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_pricing_mask_price r k pr t (rh_view_prod V W) As M
              (\i l. x i (ixfst l)) =
            rh_pricing_mask_price r k pr t V As M x +
            rh_price_center k (rh_pricing_price pr) W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
      `t:real`; `W:(real^2)view`; `M:idx->rh_mask`; `x:idx->idx->A`]
    RH_PRICING_MASK_PRICE_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM RH_PRICING_MASK_PRICE_PROD; FINITE_EMPTY; NOT_IN_EMPTY] THEN
  MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_PRODUCT_EQUIV THEN
  EXISTS_TAC `ixinl` THEN
  ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_INL_BIJ; TR_BASIC_IXCASE;
    RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD; RH_BOSE_FORALL_IXSUM; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; NOT_IN_EMPTY; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR]);;

let RH_PRICING_MASK_PRICE_FST = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (Ls:idx->bool) (As:idx->bool)
    (M:idx->rh_mask) (x:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE Ls /\ ~(Ls = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_pricing_mask_price r k pr t
              (rh_view_comap (ixprod (rh_view_carrier V) Ls) V ixfst) As M
              (\i l. x i (ixfst l)) =
            rh_pricing_mask_price r k pr t V As M x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_comap (ixprod (rh_view_carrier V) Ls) V ixfst =
                rh_view_prod (V:(real^2)view) (rh_view_bot Ls)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; RH_VIEW_REL_BOT;
     TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICING_MASK_PRICE_PROD_LABELS; RH_VIEW_REL_BOT] THEN
  ASM_SMT_TAC[RH_PRICE_CENTER_BOT; RH_ACTIVATION_MASK_PRICE_PRODUCT_FLEX]);;

let RH_PRICING_MASK_PRICE_POW = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (n:num).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_pricing_mask_price r k pr t (rh_view_pow V n)
              (ixprod (ixnums n) As) (\i. M (ixsnd i))
              (\i l. x (ixsnd i) (ixapp {j | j < n} l (@j. ixfst i = Ixn j))) =
            &n * rh_pricing_mask_price r k pr t V As M x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. FINITE (rh_view_carrier (rh_view_pow (V:(real^2)view) n)) /\
                    ~(rh_view_carrier (rh_view_pow V n) = {})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_POW; TR_BASIC_FINITE_IXPOW;
                 RH_ACTIVATION_MASK_PRICE_PRODUCT_POW_NONEMPTY];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_IXNUMS_0;
     RH_ACTIVATION_MASK_PRICE_PRODUCT_IXPROD_EMPTY; RH_PRICING_MASK_PRICE_EMPTY;
     RH_PRICE_CENTER_POW; RH_ACTIVATION_MASK_PRICE_PRODUCT_FLEX];
    (MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
     `rh_view_pow (V:(real^2)view) (SUC n)`;
     `ixprod (ixnums (SUC n)) (As:idx->bool)`;
     `\i. (M:idx->rh_mask) (ixsnd i)`;
     `\i l. (x:idx->idx->A) (ixsnd i)
              (ixapp {j | j < SUC n} l (@j. ixfst i = Ixn j))`;
     `ixprod (rh_view_carrier (V:(real^2)view)) (ixpow (rh_view_carrier V) n)`;
     `\l. ixfun {i | i < SUC n}
            (\i. if i = 0 then ixfst l
                 else ixapp {i | i < n} (ixsnd l) (i - 1))`]
    RH_PRICING_MASK_PRICE_COMAP) THEN
  REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_POW_COMAP] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_POW; RH_ACTIVATION_MASK_PRICE_PRODUCT_CONS_BIJ;
      TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXNUMS;
      TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
      RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_IN_IXNUMS; TR_BASIC_IXPAIR;
      RH_ACTIVATION_MASK_PRICE_PRODUCT_IXN_SELECT] THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; ixpow; FINITE_NUMSEG_LT;
      IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `rh_pricing_mask_price (r:A ring) (k:B ring) pr t
      (rh_view_prod (V:(real^2)view) (rh_view_pow V n))
      (ixsum As (ixprod (ixnums n) As)) (ixcase (M:idx->rh_mask) (\i. M (ixsnd i)))
      (ixcase (\i l. (x:idx->idx->A) i (ixfst l))
              (\q l. x (ixsnd q)
                       (ixapp {j | j < n} (ixsnd l) (@j. ixfst q = Ixn j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_PRODUCT_EQUIV THEN
    EXISTS_TAC `\i. if ixfst i = Ixn 0 then ixinl (ixsnd i)
                    else ixinr (ixpair (Ixn ((@j. ixfst i = Ixn j) - 1))
                                       (ixsnd i))` THEN
    ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_MASK_BIJ; RH_VIEW_REL_PROD;
      TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS] THEN
    (REWRITE_TAC[RH_VIEW_REL_POW; IMP_CONJ; RIGHT_FORALL_IMP_THM; RH_BOSE_FORALL_IXSUM;
       RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_IXNUMS_PROD;
       RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_LT_SUC; TR_BASIC_IXCASE; TR_BASIC_IXPAIR;
       TR_BASIC_IDX_INJ; NOT_SUC; RH_ACTIVATION_MASK_PRICE_PRODUCT_SELECT_EQ;
       SUC_SUB1] THEN
  SIMP_TAC[RH_ACTIVATION_MASK_PRICE_PRODUCT_CONS_APP] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  MATCH_MP_TAC TR_BASIC_IXAPP_IN_IXPI THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ixpow]) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);
    (W(MP_TAC o PART_MATCH (lhand o rand) RH_PRICING_MASK_PRICE_PROD o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; RH_ACTIVATION_MASK_PRICE_PRODUCT_FORALL_IXNUMS_PROD;
      TR_BASIC_IXPAIR; RH_ACTIVATION_MASK_PRICE_PRODUCT_IXN_SELECT; RH_VIEW_REL_POW;
      TR_BASIC_IXAPP_IN_IXPI; ixpow; FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  REAL_ARITH_TAC)])]);;
