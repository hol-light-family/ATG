(* ========================================================================= *)
(* The interface between the planar geometry of amplification and the        *)
(* two-error bookkeeping: zero-one scalars, the confusability relation,      *)
(* routing kernels with controlled price (tr_tensor_robust_is_route,         *)
(* tr_tensor_robust_can_route), geometric amplifiers of a target (many       *)
(* copies at scale 1/R routed to output wires). The statement that every     *)
(* target has amplifiers is no proposition of its own: it is the statement   *)
(* of TR_TENSOR_HAS_AMPLIFIERS in Tensor/tr_tensor_robust_final.ml.          *)
(*                                                                           *)
(*   tr_tensor_robust_ind P                the zero-one scalar of P          *)
(*   tr_tensor_robust_confusable P x x'    x = x', or P holds at x and x'    *)
(*   tr_tensor_robust_is_route L P r M Q c ok, _can_route L P r M Q c        *)
(*   tr_tensor_robust_amplifier L Y r w W e R   the data of an amplifier     *)
(*                                         exist                             *)
(*   tr_tensor_robust_amplifies L Y r w                                      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_price.ml and                    *)
(* Tensor/tr_tensor_robust_spec.ml): the plane is real^2 with the distance   *)
(* dist; layouts are (real^2)layout, tensors idx -> complex, wires           *)
(* (real^2)wires.                                                            *)
(* - The predicates P, Q, r on the formats are predicates on idx, used on    *)
(*   the formats; the kernel ok is ok:idx->bool on the codes ixpair x z of   *)
(*   the product format. The second and third conjuncts of                   *)
(*   tr_tensor_robust_is_route range over the formats.                       *)
(* - The index sets of TR_TENSOR_ROBUST_IND_FORALL and                       *)
(*   TR_TENSOR_ROBUST_IND_EXISTS are finite sets of any type.                *)
(* - tr_tensor_robust_amplifier is the predicate stating that the data of    *)
(*   an amplifier exist: U and H are finite sets of idx, H nonempty, and     *)
(*   place u is a map of the plane; TR_TENSOR_ROBUST_AMPLIFIER_INTRO         *)
(*   accepts U and H of any types. The products over U of                    *)
(*   tr_tensor_layout_map L (place u) and over H of the wire layout are      *)
(*   tr_tensor_layout_pi over U and H, with coordinates ixapp U x u. The     *)
(*   scale condition is stated for u IN U.                                   *)
(* - For all sufficiently large R (tr_tensor_robust_amplifies) is            *)
(*   ?N. !R. N <= R ==> ... .                                                *)
(* - The statement of TR_TENSOR_HAS_AMPLIFIERS quantifies over all formats.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_robust_spec.ml";;
needs "Tensor/tr_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Zero-one scalars.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_ind = new_definition
 `tr_tensor_robust_ind P = if P then Cx(&1) else Cx(&0)`;;

let TR_TENSOR_ROBUST_IND_TRUE = prove
 (`tr_tensor_robust_ind T = Cx(&1)`,
  REWRITE_TAC[tr_tensor_robust_ind]);;

let TR_TENSOR_ROBUST_IND_AND = prove
 (`!P Q. tr_tensor_robust_ind (P /\ Q) =
         tr_tensor_robust_ind P * tr_tensor_robust_ind Q`,
  SMT_TAC[tr_tensor_robust_ind; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]);;

let TR_TENSOR_ROBUST_IND_FORALL = prove
 (`!(J:B->bool) P.
        FINITE J
        ==> tr_tensor_robust_ind (!i. i IN J ==> P i) =
            cproduct J (\i. tr_tensor_robust_ind (P i))`,
  ASM_SMT_TAC[tr_tensor_robust_ind; CPRODUCT_EQ_1; CPRODUCT_EQ_0]);;

let TR_TENSOR_ROBUST_IND_EXISTS = prove
 (`!(X:B->bool) P.
        FINITE X /\ (!x y. x IN X /\ y IN X /\ P x /\ P y ==> x = y)
        ==> tr_tensor_robust_ind (?x. x IN X /\ P x) =
            vsum X (\x. tr_tensor_robust_ind (P x))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?x:B. x IN X /\ P x` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `vsum (X:B->bool) (\x. if x = a then Cx(&1) else vec 0)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[VSUM_DELTA; TR_TENSOR_ROBUST_IND_TRUE]; ALL_TAC] THEN
    ASM_SMT_TAC[VSUM_EQ; tr_tensor_robust_ind; COMPLEX_VEC_0];
    ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; tr_tensor_robust_ind]]);;

(* ------------------------------------------------------------------------- *)
(* Confusability and routing kernels.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_confusable = new_definition
 `tr_tensor_robust_confusable (P:A->bool) x x' <=> x = x' \/ (P x /\ P x')`;;

let tr_tensor_robust_is_route = new_definition
 `tr_tensor_robust_is_route (L:(real^2)layout) (P:idx->bool)
     (r:idx->idx->bool) (M:(real^2)layout) (Q:idx->bool) c (ok:idx->bool) <=>
    tr_tensor_tp dist (tr_tensor_layout_prod L M)
      (\p. tr_tensor_robust_ind (ok p)) c /\
    (!z. z IN tr_tensor_layout_fmt M
         ==> (Q z <=> ?x. x IN tr_tensor_layout_fmt L /\ P x /\
                          ok (ixpair x z))) /\
    (!z x x'. z IN tr_tensor_layout_fmt M /\
              x IN tr_tensor_layout_fmt L /\ x' IN tr_tensor_layout_fmt L /\
              ok (ixpair x z) /\ ok (ixpair x' z) /\ r x x'
              ==> x = x')`;;

let tr_tensor_robust_can_route = new_definition
 `tr_tensor_robust_can_route (L:(real^2)layout) (P:idx->bool)
     (r:idx->idx->bool) (M:(real^2)layout) (Q:idx->bool) c <=>
    ?ok. tr_tensor_robust_is_route L P r M Q c ok`;;

(* ------------------------------------------------------------------------- *)
(* Geometric amplifiers.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_amplifier = new_definition
 `tr_tensor_robust_amplifier (L:(real^2)layout) (Y:idx->complex)
     (r:idx->idx->bool) w (W:(real^2)wires) e (R:num) <=>
    ?(U:idx->bool) (H:idx->bool) (place:idx->real^2->real^2).
      FINITE U /\ FINITE H /\ ~(H = {}) /\ CARD U = R * CARD H /\
      (!u p q. u IN U ==> dist(place u p,place u q) = inv(&R) * dist(p,q)) /\
      tr_tensor_robust_can_route
        (tr_tensor_layout_pi U (\u. tr_tensor_layout_map L (place u)))
        (\x. !u. u IN U ==> ~(Y (ixapp U x u) = Cx(&0)))
        (\x y. !u. u IN U ==> r (ixapp U x u) (ixapp U y u))
        (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
        (\x. !h. h IN H
                 ==> ~(tr_tensor_wires_tensor complex_ring W (ixapp H x h) =
                       Cx(&0)))
        ((tr_tensor_wires_cost dist W - w + e) * &(CARD H))`;;

let TR_TENSOR_ROBUST_PI_TRANSPORT_LEMMA = prove
 (`!(J:B->bool) (J':C->bool) g gi (D:B->(S)layout).
        FINITE J /\
        (!i. i IN J ==> g i IN J' /\ gi (g i) = i) /\
        (!j. j IN J' ==> gi j IN J /\ g (gi j) = j)
        ==> BIJ (\x. ixfun J (\i. ixapp J' x (g i)))
                (tr_tensor_layout_fmt (tr_tensor_layout_pi J' (\j. D (gi j))))
                (tr_tensor_layout_fmt (tr_tensor_layout_pi J D)) /\
            tr_tensor_layout_local (tr_tensor_layout_pi J' (\j. D (gi j)))
              (tr_tensor_layout_pi J D) (\x. ixfun J (\i. ixapp J' x (g i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (J':C->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `J':C->bool = IMAGE g (J:B->bool)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI] THEN
    TR_IX_BIJ_TAC
     `\y. ixfun (J':C->bool) (\j. ixapp (J:B->bool) y ((gi:C->B) j))`;
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_EVAL]]);;

let TR_TENSOR_ROBUST_IS_ROUTE_TRANSPORT = prove
 (`!(L:(real^2)layout) P r M Q c ok (L':(real^2)layout) (M':(real^2)layout)
    a b.
     tr_tensor_robust_is_route L P r M Q c ok /\
     BIJ a (tr_tensor_layout_fmt L') (tr_tensor_layout_fmt L) /\
     tr_tensor_layout_local L' L a /\
     BIJ b (tr_tensor_layout_fmt M') (tr_tensor_layout_fmt M) /\
     tr_tensor_layout_local M' M b
     ==> tr_tensor_robust_is_route L' (\x. P (a x)) (\x y. r (a x) (a y))
           M' (\z. Q (b z)) c (\p. ok (ixpair (a (ixfst p)) (b (ixsnd p))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_is_route] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_TP_PULL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THENL
     [EXISTS_TAC `L':(real^2)layout`; EXISTS_TAC `M':(real^2)layout`] THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND];
    ASM_SMT_TAC[TR_BASIC_IXPAIR; BIJ; SURJ];
    ASM_SMT_TAC[TR_BASIC_IXPAIR; BIJ; INJ]]);;

let TR_TENSOR_ROBUST_IS_ROUTE_CONGR = prove
 (`!(L:(real^2)layout) P r M Q c ok P' r' Q'.
     tr_tensor_robust_is_route L P r M Q c ok /\
     (!x. x IN tr_tensor_layout_fmt L ==> (P x <=> P' x)) /\
     (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
            ==> (r x y <=> r' x y)) /\
     (!z. z IN tr_tensor_layout_fmt M ==> (Q z <=> Q' z))
     ==> tr_tensor_robust_is_route L P' r' M Q' c ok`,
  SMT_TAC[tr_tensor_robust_is_route]);;

let TR_TENSOR_ROBUST_IDX_CODE_LEMMA = prove
 (`!s:B->bool. FINITE s ==> ?g:B->idx gi. !i. i IN s ==> gi (g i) = i`,
  MATCH_ACCEPT_TAC TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA);;

let TR_TENSOR_ROBUST_AMPLIFIER_INTRO = prove
 (`!(L:(real^2)layout) Y r w W e R (U:B->bool) (H:C->bool)
    (place:B->real^2->real^2).
      FINITE U /\ FINITE H /\ ~(H = {}) /\ CARD U = R * CARD H /\
      (!u p q. u IN U ==> dist(place u p,place u q) = inv(&R) * dist(p,q)) /\
      tr_tensor_robust_can_route
        (tr_tensor_layout_pi U (\u. tr_tensor_layout_map L (place u)))
        (\x. !u. u IN U ==> ~(Y (ixapp U x u) = Cx(&0)))
        (\x y. !u. u IN U ==> r (ixapp U x u) (ixapp U y u))
        (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
        (\x. !h. h IN H
                 ==> ~(tr_tensor_wires_tensor complex_ring W (ixapp H x h) =
                       Cx(&0)))
        ((tr_tensor_wires_cost dist W - w + e) * &(CARD H))
      ==> tr_tensor_robust_amplifier L Y r w W e R`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_robust_amplifier] THEN
  MP_TAC(ISPEC `U:B->bool` TR_TENSOR_ROBUST_IDX_CODE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gu:B->idx` (X_CHOOSE_TAC `giu:idx->B`)) THEN
  MP_TAC(ISPEC `H:C->bool` TR_TENSOR_ROBUST_IDX_CODE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gh:C->idx` (X_CHOOSE_TAC `gih:idx->C`)) THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (gu:B->idx) U`; `IMAGE (gh:C->idx) H`;
    `\u. (place:B->real^2->real^2) ((giu:idx->B) u)`] THEN
  SUBGOAL_THEN `CARD(IMAGE (gu:B->idx) U) = CARD U /\
                CARD(IMAGE (gh:C->idx) H) = CARD H`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]) THEN
  (CONJ_TAC THENL
   [ASM_SIMP_TAC[RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]; ALL_TAC]) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_robust_can_route]) THEN
  REWRITE_TAC[tr_tensor_robust_can_route] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `ok:idx->bool`)) THEN
  (MP_TAC(ISPECL [`U:B->bool`; `IMAGE (gu:B->idx) U`; `gu:B->idx`; `giu:idx->B`;
                 `\u:B. tr_tensor_layout_map (L:(real^2)layout) ((place:B->real^2->real^2) u)`]
    TR_TENSOR_ROBUST_PI_TRANSPORT_LEMMA) THEN
  MP_TAC(ISPECL [`H:C->bool`; `IMAGE (gh:C->idx) H`; `gh:C->idx`; `gih:idx->C`;
                 `\h:C. tr_tensor_wires_layout (W:(real^2)wires)`]
    TR_TENSOR_ROBUST_PI_TRANSPORT_LEMMA) THEN
  ASM_SIMP_TAC[FORALL_IN_IMAGE; FUN_IN_IMAGE] THEN
  REPEAT STRIP_TAC) THEN
  (FIRST_X_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] TR_TENSOR_ROBUST_IS_ROUTE_TRANSPORT))) THEN
  (DISCH_THEN(MP_TAC o SPECL
   [`tr_tensor_layout_pi (IMAGE (gu:B->idx) U)
       (\j. tr_tensor_layout_map (L:(real^2)layout)
              ((place:B->real^2->real^2) ((giu:idx->B) j)))`;
    `tr_tensor_layout_pi (IMAGE (gh:C->idx) H)
       (\j. tr_tensor_wires_layout (W:(real^2)wires))`;
    `\x. ixfun (U:B->bool) (\i. ixapp (IMAGE (gu:B->idx) U) x (gu i))`;
    `\x. ixfun (H:C->bool) (\i. ixapp (IMAGE (gh:C->idx) H) x (gh i))`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (EXISTS_TAC
   `\p. (ok:idx->bool)
          (ixpair ((\x. ixfun (U:B->bool) (\i. ixapp (IMAGE (gu:B->idx) U) x (gu i)))
                     (ixfst p))
                  ((\x. ixfun (H:C->bool) (\i. ixapp (IMAGE (gh:C->idx) H) x (gh i)))
                     (ixsnd p)))`) THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_IS_ROUTE_CONGR; TR_BASIC_IXAPP_IXFUN]);;

let tr_tensor_robust_amplifies = new_definition
 `tr_tensor_robust_amplifies (L:(real^2)layout) (Y:idx->complex)
     (r:idx->idx->bool) w <=>
    !e. &0 < e
        ==> ?W. ?N. !R. N <= R ==> tr_tensor_robust_amplifier L Y r w W e R`;;
