(* ========================================================================= *)
(* Copying and decoding in the presence of masks. The pressure kernel        *)
(* calculation handles a label contraction that removes a hub label and      *)
(* produces a new copy, without changing other Bose data                     *)
(* (RH_PRICING_MASK_PRICE_DECODE); the central price of an atom              *)
(* (RH_PRICE_CENTER_ATOM); adding a copy adds at most one wire,              *)
(* independently of the masks (RH_PRICING_MASK_PRICE_COPY).                  *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_basic.ml; views of                  *)
(* Tensor/rh_price_view_defs.ml; RH/rh_label_centered_price.ml). Pricings,   *)
(* labels, masks and signals as in RH/rh_activation_mask_price_basic.ml;     *)
(* the hypothesis rh_pricing_v pr y <= &1 is stated on the carrier of k.     *)
(* In RH_PRICING_MASK_PRICE_DECODE, Cs is a FINITE nonempty set of idx and   *)
(* W is a view with carrier ixprod (rh_view_carrier V) Cs; Af:idx->B and     *)
(* Df:idx->J->B have values in the carrier of k on that carrier, and the     *)
(* sum over Cs is ring_sum k Cs; V pulled back along ixfst is                *)
(* rh_view_comap (ixprod (rh_view_carrier V) Cs) V ixfst; V with the copy    *)
(* of g at s is rh_view_sup V (rh_view_copy (rh_view_carrier V) s g); the    *)
(* signals on W are \l. x i (ixfst l). The atom is rh_view_atom s D with D   *)
(* a FINITE set of idx. In RH_PRICING_MASK_PRICE_COPY the signal g takes     *)
(* values in a FINITE set Js:J->bool, and the logarithm of its cardinality   *)
(* is lib_rlog (&(CARD Js)) (0 at 0). The plane price is                     *)
(* rh_plane_price k v P, and the width at {0, s} is norm s. The internal     *)
(* RH_ACTIVATION_MASK_PRICE_KERNELS_PRESS_DECODE, the decoding inequality    *)
(* for the pressures, is proved from RH_GRADED_PRESSURE_DECODE of            *)
(* RH/rh_activation_extraction_decode.ml and stated like it, with the        *)
(* target of g coded in idx (a set Qs); RH_PRICING_MASK_PRICE_DECODE and     *)
(* RH_PRICING_MASK_PRICE_COPY code the finite image of g (the second: the    *)
(* finite set Js) in idx by an injection                                     *)
(* (RH_ACTIVATION_MASK_PRICE_KERNELS_ENCODE), which changes neither the      *)
(* copy view nor the cardinality.                                            *)
(* Other internal lemmas: RH_ACTIVATION_MASK_PRICE_KERNELS_SET_LABEL         *)
(* (relabelling a masked system), _POWERS_SET_LABEL, _COEFF (coefficients    *)
(* of the pulled back system), and the list of projection rewrites           *)
(* rh_activation_mask_price_kernels_proj.                                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_mask_price_product.ml";;
needs "RH/rh_activation_extraction_decode.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the masked system after pulling back the labels and      *)
(* setting the label view, its coefficients, the decoding inequality for     *)
(* the pressures (from the graded decoding law), and coding a finite set of  *)
(* any type in idx.                                                          *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_MASK_PRICE_KERNELS_SET_LABEL = prove
 (`!(r:A ring) (V1:(real^2)view) V2 As (M:idx->rh_mask) (x:idx->idx->A).
        rh_view_carrier V2 = rh_view_carrier V1
        ==> rh_bose_set_label (rh_view_mask_bose r V1 As M x) V2 =
            rh_view_mask_bose r V2 As M x`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_view_mask_bose; rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows;
    rh_bose_set_label; rh_bose_empty; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i;
    rh_bose_loc; rh_bose_tap; rh_bose_l]);;

let RH_ACTIVATION_MASK_PRICE_KERNELS_POWERS_SET_LABEL = prove
 (`!(r:A ring) (TT:(A)rh_bose) (V:(real^2)view) d.
        rh_view_carrier V = rh_bose_l TT
        ==> rh_bose_powers r (rh_bose_set_label TT V) d =
            rh_bose_powers r TT d`,
  ASM_SIMP_TAC[rh_bose_powers; rh_bose_signals; rh_bose_set_label; rh_bose_l; rh_bose_label;
    rh_bose_x; rh_bose_i; rh_bose_tap]);;

let RH_ACTIVATION_MASK_PRICE_KERNELS_COEFF = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (TT:(A)rh_bose) Ms (W:(real^2)view) t l c d.
        rh_bose r TT /\ ring_homomorphism (r,k) h /\
        (!y. y IN Ms ==> ixfst y IN rh_bose_l TT) /\
        rh_view_carrier W = Ms /\ ixpair l c IN Ms /\ l IN rh_bose_l TT
        ==> rh_graded_coeff
              (rh_bose_graded k
                 (rh_bose_map (rh_bose_set_label (rh_bose_comap TT Ms ixfst) W) h)
                 t (ring_1 (rh_bose_weights k
                      (rh_bose_set_label (rh_bose_comap TT Ms ixfst) W))))
              (ixpair l c) d =
            rh_graded_coeff
              (rh_bose_graded k (rh_bose_map TT h) t
                 (ring_1 (rh_bose_weights k TT))) l d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_BOSE_GRADED_COEFF] THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `Ms:idx->bool`; `ixfst`]
    RH_BOSE_COMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_POWERS_MAP; RH_BOSE_SET_LABEL] THEN
  SUBGOAL_THEN
   `rh_bose_powers (r:A ring)
      (rh_bose_set_label (rh_bose_comap TT Ms ixfst) (W:(real^2)view))
      (SND (d:(idx->num)#(idx->num))) =
    rh_signal_comap Ms ixfst (rh_bose_powers r TT (SND d))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_KERNELS_POWERS_SET_LABEL; RH_BOSE_POWERS_COMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_l (rh_bose_set_label (rh_bose_comap (TT:(A)rh_bose) Ms ixfst)
                 (W:(real^2)view)) = Ms /\
    rh_bose_x (rh_bose_set_label (rh_bose_comap TT Ms ixfst) W) =
    rh_bose_x TT`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_l; rh_bose_set_label; rh_bose_label; rh_bose_x;
                    rh_bose_comap];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_weights; rh_bose_weight_ring; PRODUCT_RING; rh_signal_map;
    rh_signal_comap; RESTRICTION; TR_BASIC_IXPAIR]);;

let rh_activation_mask_price_kernels_proj =
  [rh_bose_graded; rh_graded_label; rh_graded_x; rh_graded_row;
   rh_graded_i; rh_graded_tap; rh_graded_score; rh_graded_l;
   rh_bose_map; rh_bose_set_label; rh_bose_comap; rh_bose_label;
   rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc];;

let RH_ACTIVATION_MASK_PRICE_KERNELS_PRESS_DECODE = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (Cs:idx->bool) (W:(real^2)view) (s:real^2)
    (Qs:idx->bool) (g:idx->idx) (Af:idx->B) (Df:idx->idx->B).
        rh_pricing r k pr /\
        (!y. y IN ring_carrier k ==> rh_pricing_v pr y <= &1) /\
        FINITE (rh_view_carrier V) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        FINITE Cs /\
        rh_view_carrier W = ixprod (rh_view_carrier V) Cs /\
        rh_view_le (rh_view_comap (ixprod (rh_view_carrier V) Cs) V ixfst) W /\
        (!l. l IN rh_view_carrier V ==> g l IN Qs) /\
        (!lc. lc IN ixprod (rh_view_carrier V) Cs ==> Af lc IN ring_carrier k) /\
        (!lc j. lc IN ixprod (rh_view_carrier V) Cs /\ j IN Qs
                ==> Df lc j IN ring_carrier k) /\
        rh_view_has W s Df /\
        (!l j. l IN rh_view_carrier V /\ j IN Qs
               ==> ring_sum k Cs
                     (\c. ring_mul k (Af (ixpair l c)) (Df (ixpair l c) j)) =
                   (if g l = j then ring_1 k else ring_0 k))
        ==> lib_ereal_le
              (rh_bose_press k
                 (rh_view_mask_bose r
                    (rh_view_sup V (rh_view_copy (rh_view_carrier V) s g))
                    As M x) pr t
                 (ring_1 (rh_bose_weights k
                    (rh_view_mask_bose r
                      (rh_view_sup V (rh_view_copy (rh_view_carrier V) s g))
                      As M x))))
              (rh_bose_press k (rh_view_mask_bose r W As M (\i l. x i (ixfst l)))
                 pr t
                 (ring_1 (rh_bose_weights k
                    (rh_view_mask_bose r W As M (\i l. x i (ixfst l))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `U = rh_view_sup (V:(real^2)view)
                    (rh_view_copy (rh_view_carrier V) s (g:idx->idx))` THEN
  SUBGOAL_THEN `rh_view_carrier (U:(real^2)view) = rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_mask_bose (r:A ring) W As M (\i l. (x:idx->idx->A) i (ixfst l)) =
    rh_bose_set_label
      (rh_bose_comap (rh_view_mask_bose r U As M x)
         (ixprod (rh_view_carrier (V:(real^2)view)) Cs) ixfst) W`
  SUBST1_TAC THENL
   [(MP_TAC(ISPECL [`r:A ring`; `U:(real^2)view`; `As:idx->bool`; `M:idx->rh_mask`;
                 `x:idx->idx->A`; `ixprod (rh_view_carrier (V:(real^2)view)) Cs`;
                 `ixfst`] RH_VIEW_COMAP_MASK_BOSE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MESON_TAC[TR_BASIC_IXPROD_FST_SND]; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_KERNELS_SET_LABEL THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_COMAP; EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);
   (SUBGOAL_THEN `ring_homomorphism ((r:A ring),(k:B ring)) (rh_pricing_map pr)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `U:(real^2)view`; `As:idx->bool`; `M:idx->rh_mask`;
                 `x:idx->idx->A`] RH_ACTIVATION_MASK_PRICE_PRODUCT_VIEW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_view_mask_bose (r:A ring) U As M x`;
                 `ixprod (rh_view_carrier (V:(real^2)view)) Cs`; `ixfst`]
    RH_BOSE_COMAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MESON_TAC[TR_BASIC_IXPROD_FST_SND]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
     `rh_bose_comap (rh_view_mask_bose (r:A ring) U As M x)
        (ixprod (rh_view_carrier (V:(real^2)view)) Cs) ixfst`; `W:(real^2)view`]
    RH_BOSE_SET_LABEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_bose_press] THEN MATCH_MP_TAC RH_GRADED_PRESSURE_DECODE THEN
  MAP_EVERY EXISTS_TAC [`rh_pricing_v (pr:pricing)`;
    `Cs:idx->bool`; `V:(real^2)view`; `s:real^2`; `Qs:idx->bool`;
    `g:idx->idx`; `Af:idx->B`; `Df:idx->idx->B`] THEN
  REPEAT CONJ_TAC THENL
   ([ASM_SMT_TAC[rh_pricing];
     ASM_REWRITE_TAC[];
     MATCH_MP_TAC RH_BOSE_GRADED THEN CONJ_TAC THENL
      [ASM_SIMP_TAC[RH_BOSE_MAP];
       REWRITE_TAC[rh_bose_l] THEN REWRITE_TAC rh_activation_mask_price_kernels_proj THEN
       ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD]];
     MATCH_MP_TAC RH_BOSE_GRADED THEN CONJ_TAC THENL
      [ASM_SIMP_TAC[RH_BOSE_MAP];
       REWRITE_TAC[rh_bose_l] THEN REWRITE_TAC rh_activation_mask_price_kernels_proj THEN
       ASM_REWRITE_TAC[]];
     ASM_REWRITE_TAC[]] @
    replicate (REWRITE_TAC rh_activation_mask_price_kernels_proj THEN
               ASM_REWRITE_TAC[]) 5 @
    [REWRITE_TAC rh_activation_mask_price_kernels_proj THEN REWRITE_TAC[rh_bose_score] THEN
     REWRITE_TAC rh_activation_mask_price_kernels_proj;
     REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o REWRITE_RULE rh_activation_mask_price_kernels_proj) STRIP_ASSUME_TAC) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_KERNELS_COEFF THEN
     EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR_IN_IXPROD] THEN
     MESON_TAC[TR_BASIC_IXPROD_FST_SND]] @
    replicate (REWRITE_TAC rh_activation_mask_price_kernels_proj THEN
               ASM_REWRITE_TAC[RH_VIEW_LE_REFL]) 8))]);;

let RH_ACTIVATION_MASK_PRICE_KERNELS_ENCODE = prove
 (`!(Js:J->bool).
        FINITE Js
        ==> ?c:J->idx. !j1 j2. j1 IN Js /\ j2 IN Js /\ c j1 = c j2 ==> j1 = j2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Js:J->bool`; `ixnums (CARD (Js:J->bool))`] CARD_LE_INJ) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; LE_REFL] THEN
  MESON_TAC[]);;

let RH_PRICING_MASK_PRICE_DECODE = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (Cs:idx->bool) (W:(real^2)view) (s:real^2) (g:idx->J)
    (Af:idx->B) (Df:idx->J->B).
        rh_pricing r k pr /\
        (!y. y IN ring_carrier k ==> rh_pricing_v pr y <= &1) /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        FINITE Cs /\ ~(Cs = {}) /\
        rh_view_carrier W = ixprod (rh_view_carrier V) Cs /\
        rh_view_le (rh_view_comap (ixprod (rh_view_carrier V) Cs) V ixfst) W /\
        (!lc. lc IN ixprod (rh_view_carrier V) Cs ==> Af lc IN ring_carrier k) /\
        (!lc j. lc IN ixprod (rh_view_carrier V) Cs
                ==> Df lc j IN ring_carrier k) /\
        rh_view_has W s Df /\
        (!l j. l IN rh_view_carrier V
               ==> ring_sum k Cs
                     (\c. ring_mul k (Af (ixpair l c)) (Df (ixpair l c) j)) =
                   (if g l = j then ring_1 k else ring_0 k))
        ==> rh_pricing_mask_price r k pr t
              (rh_view_sup V (rh_view_copy (rh_view_carrier V) s g)) As M x <=
            rh_pricing_mask_price r k pr t W As M (\i l. x i (ixfst l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (g:idx->J) (rh_view_carrier (V:(real^2)view))`
    RH_ACTIVATION_MASK_PRICE_KERNELS_ENCODE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN(X_CHOOSE_TAC `c:J->idx`) THEN
  SUBGOAL_THEN
   `rh_view_copy (rh_view_carrier (V:(real^2)view)) (s:real^2) (g:idx->J) =
    rh_view_copy (rh_view_carrier V) s (\l. (c:J->idx) (g l))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPY; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_sup (V:(real^2)view)
      (rh_view_copy (rh_view_carrier V) (s:real^2) (\l. (c:J->idx) ((g:idx->J) l)))) =
    rh_view_carrier V`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
     `t:real`; `V:(real^2)view`; `As:idx->bool`; `M:idx->rh_mask`;
     `x:idx->idx->A`; `Cs:idx->bool`; `W:(real^2)view`; `s:real^2`;
     `IMAGE (c:J->idx) (IMAGE (g:idx->J) (rh_view_carrier (V:(real^2)view)))`;
     `\l. (c:J->idx) ((g:idx->J) l)`; `Af:idx->B`;
     `\lc j'. (Df:idx->J->B) lc
                (@j. j IN IMAGE (g:idx->J) (rh_view_carrier (V:(real^2)view)) /\
                     (c:J->idx) j = j')`]
    RH_ACTIVATION_MASK_PRICE_KERNELS_PRESS_DECODE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
   [MESON_TAC[FUN_IN_IMAGE];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[rh_view_has];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN X_GEN_TAC `l':idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[FUN_IN_IMAGE]];
    ASM_SIMP_TAC[RH_PRICING_PRESS_MASK_BOSE; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
      TR_BASIC_IXPROD_FST_SND; lib_ereal_le; REAL_LE_RADD]]);;

let RH_PRICE_CENTER_ATOM = prove
 (`!(k:A ring) (v:A->real) (P:plane_price)
    (s:real^2) (D:idx->bool).
        rh_plane_price k v P /\ FINITE D
        ==> rh_price_center k P (rh_view_atom s D) =
            norm s * lib_rlog (&(CARD D))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_atom (s:real^2) D = rh_view_copies D {s} (\x:idx. x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_ATOM; RH_VIEW_REL_COPIES; FINITE_SING; IN_SING];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PRICE_CENTER_COPIES; FINITE_SING; rh_plane_price; TR_TENSOR_FLAT_CAP_WIDTH_PAIR;
    DIST_0]);;

let RH_PRICING_MASK_PRICE_COPY = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (s:real^2) (g:idx->J) (Js:J->bool).
        rh_pricing r k pr /\
        (!y. y IN ring_carrier k ==> rh_pricing_v pr y <= &1) /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        FINITE Js /\ (!l. l IN rh_view_carrier V ==> g l IN Js)
        ==> rh_pricing_mask_price r k pr t
              (rh_view_sup V (rh_view_copy (rh_view_carrier V) s g)) As M x <=
            rh_pricing_mask_price r k pr t V As M x +
            norm s * lib_rlog (&(CARD Js))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_MASK_PRICE_KERNELS_ENCODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:J->idx`) THEN
  SUBGOAL_THEN `CARD (IMAGE (c:J->idx) Js) = CARD (Js:J->bool)` (SUBST1_TAC o SYM) THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (IMAGE (c:J->idx) Js) /\ ~(IMAGE (c:J->idx) Js = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_pricing_v (pr:pricing)`;
     `rh_pricing_price (pr:pricing)`;
     `s:real^2`; `IMAGE (c:J->idx) Js`] RH_PRICE_CENTER_ATOM) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[rh_pricing]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[GSYM RH_PRICING_MASK_PRICE_PROD_LABELS; RH_VIEW_REL_ATOM] THEN
  MATCH_MP_TAC RH_PRICING_MASK_PRICE_DECODE THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (c:J->idx) Js`;
    `\lc. if (c:J->idx) ((g:idx->J) (ixfst lc)) = ixsnd lc then ring_1 (k:B ring)
          else ring_0 k`;
    `\lc (j:J). if j IN Js /\ ixsnd lc = (c:J->idx) j then ring_1 (k:B ring)
                else ring_0 k`] THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_ATOM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; RH_VIEW_REL_ATOM];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_1; RING_0];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_1; RING_0];
    ASM_SIMP_TAC[rh_view_has; RH_VIEW_REL_PROD; RH_VIEW_REL_ATOM];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:B ring) (IMAGE (c:J->idx) Js)
        (\c'. if c' = c ((g:idx->J) l)
              then (if (g:idx->J) l = j then ring_1 k else ring_0 k)
              else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_1; RING_0; RING_MUL_LZERO];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      ASM_SMT_TAC[FUN_IN_IMAGE; RING_1]]]);;
