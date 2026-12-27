(* ========================================================================= *)
(* From the archimedean to the finite-place obstruction. A purely            *)
(* archimedean obstruction to exponential savings                            *)
(* (rh_price_height_arch_only) implies the height property of the cold       *)
(* price (finite places with cheap perturbations enter the height            *)
(* inequality), for the same field and price                                 *)
(* (RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT): if the height inequality failed at a  *)
(* high power, glue the perturbations of the places by scalar combinations   *)
(* (RH_PRICE_HEIGHT_OBSTRUCTION_GLUE), amplify first at the finite places    *)
(* (RH_PRICE_HEIGHT_OBSTRUCTION_AMPLIFY) and then at infinity                *)
(* (RH_PRICE_HEIGHT_OBSTRUCTION_ENDGAME) to contradict the archimedean       *)
(* obstruction (RH_PRICE_HEIGHT_OBSTRUCTION_OBSTRUCTION).                    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_height_spec.ml and               *)
(* Tensor/rh_price_height_arch_only.ml).                                     *)
(* - The number field K is a ring k:B ring with number_field k; the cold     *)
(*   price is H with rh_cold_price k H; the archimedean obstruction and the  *)
(*   height property are rh_price_height_arch_only k H and                   *)
(*   rh_cold_price_height k H.                                               *)
(* - The steps are the lemmas RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL,          *)
(*   _VAL_TPOW, _GAP, _STABILITY, _AMPLIFY, _ENDGAME, _SMALL, _LARGE,        *)
(*   _ARCH_BOUND, _OBSTRUCTION; the conditions on a tensor TT and a cheap    *)
(*   perturbation Z of it (their prices, the bounds at the places) are the   *)
(*   predicate rh_price_height_obstruction_pair.                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_height_arch_only.ml";;
needs "Tensor/rh_price_height_spec.ml";;
needs "Tensor/rh_price_arch.ml";;
needs "Tensor/rh_price_height_amp.ml";;
needs "Tensor/rh_price_height_arithmetic.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_arith_place_value.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_HEIGHT_OBSTRUCTION_TOLL_NONNEG = prove
 (`!(k:B ring) (H:plane_price_b) s.
        rh_cold_price k H /\ FINITE s /\ ~(s = {})
        ==> &0 <= rh_price_height_toll s`,
  ASM_SMT_TAC[rh_price_height_toll; REAL_LE_MUL; RH_COLD_PRICE_PRICE; RH_PRICE_WIDTH_NONNEG;
    LOG_POS]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_FLEX = prove
 (`!(k:B ring) (H:plane_price_b).
        rh_cold_price k H ==> rh_flex_price k (rh_triv_av k) H`,
  MESON_TAC[RH_COLD_PRICE_PRICE; RH_PRICE_FLEX_PRICE]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL = prove
 (`!(k:B ring) (H:plane_price_b) L c TT.
        rh_cold_price k H /\ c IN ring_carrier k /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_bot_le (H L (\x. ring_mul k c (TT x))) (H L TT) /\
            (~(c = ring_0 k) ==> H L (\x. ring_mul k c (TT x)) = H L TT)`,
  ASM_SMT_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_FLEX; RH_FLEX_PRICE_VAL_SMUL; RH_TRIV_AV_APPLY;
    RH_LOG_BOT; RH_BOT_ADD; RH_BOT_LE; LOG_1; RH_BOT_ADD_LID;
    RH_BOT_LE_REFL]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_VAL_TPOW = prove
 (`!(k:B ring) (H:plane_price_b) L TT n h.
        rh_cold_price k H /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        H L TT = SOME h
        ==> H (tr_tensor_layout_pow L n) (tr_tensor_tpow k TT n) =
            SOME(&n * h)`,
  ASM_SMT_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_FLEX; RH_FLEX_PRICE_VAL_TPOW; RH_BOT_SUM_SOME; SUM_CONST;
    FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CONGR = prove
 (`!(k:B ring) X TT TT' n x.
        (!y. y IN X ==> TT y = TT' y) /\ x IN ixpow X n
        ==> tr_tensor_tpow k TT n x = tr_tensor_tpow k TT' n x`,
  REWRITE_TAC[TR_TENSOR_TPOW_APPLY; ixpow] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CARRIER = prove
 (`!(k:B ring) TT n x. tr_tensor_tpow k TT n x IN ring_carrier k`,
  REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_BOT_LOWER = prove
 (`!x y h g t.
        rh_bot_le (SOME h) (rh_bot_add (rh_bot_max x y) (SOME t)) /\
        rh_bot_le y (SOME(h - g)) /\ t < g
        ==> rh_bot_le (SOME(h - t)) x`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:real option` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `y:real option` (cases "option")) THEN
  REWRITE_TAC[RH_BOT_MAX; RH_BOT_ADD; RH_BOT_LE] THEN REAL_ARITH_TAC);;

let RH_PRICE_HEIGHT_OBSTRUCTION_BOT_UPPER = prove
 (`!x y h g t.
        rh_bot_le x (rh_bot_add (rh_bot_max (SOME h) y) (SOME t)) /\
        rh_bot_le y (SOME(h - g)) /\ &0 <= g
        ==> rh_bot_le x (SOME(h + t))`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:real option` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `y:real option` (cases "option")) THEN
  REWRITE_TAC[RH_BOT_MAX; RH_BOT_ADD; RH_BOT_LE] THEN REAL_ARITH_TAC);;

let RH_PRICE_HEIGHT_OBSTRUCTION_STABILITY = prove
 (`!(k:B ring) (H:plane_price_b) S L TT Z h g.
        rh_cold_price k H /\ FINITE S /\ ~(S = {}) /\
        tr_tensor_layout_supp L SUBSET S /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier k /\ Z x IN ring_carrier k) /\
        H L TT = SOME h /\ rh_bot_le (H L Z) (SOME(h - g)) /\
        rh_price_height_toll S < g
        ==> rh_bot_le (SOME(h - rh_price_height_toll S))
                      (H L (\x. ring_sub k (TT x) (Z x))) /\
            rh_bot_le (H L (\x. ring_sub k (TT x) (Z x)))
                      (SOME(h + rh_price_height_toll S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_HEIGHT_OBSTRUCTION_FLEX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  SUBGOAL_THEN `&0 <= rh_price_height_toll S` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_TOLL_NONNEG]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `tr_tensor_flat_width`; `rh_triv_av (k:B ring)`;
                   `H:plane_price_b`; `S:real^2->bool`; `L:(real^2)layout`;
                   `\x. ring_sub k ((TT:idx->B) x) ((Z:idx->B) x)`;
                   `Z:idx->B`] RH_PRICE_VAL_ADD_LE) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN
     `(H:plane_price_b) (L:(real^2)layout)
        (\x. ring_add k (ring_sub k ((TT:idx->B) x) (Z x)) (Z x)) = H L TT`
    SUBST1_TAC THENL
     [TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
      ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r x y) y = x:B`];
      ALL_TAC] THEN
    ASM_SMT_TAC[rh_price_height_toll; RH_PRICE_HEIGHT_OBSTRUCTION_BOT_LOWER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `tr_tensor_flat_width`; `rh_triv_av (k:B ring)`;
                 `H:plane_price_b`; `S:real^2->bool`; `L:(real^2)layout`; `TT:idx->B`;
                 `\x. ring_mul k (ring_neg k (ring_1 k)) ((Z:idx->B) x)`]
         RH_PRICE_VAL_ADD_LE) THEN
  ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_1] THEN
  SUBGOAL_THEN
   `(H:plane_price_b) (L:(real^2)layout)
      (\x. ring_add k ((TT:idx->B) x) (ring_mul k (ring_neg k (ring_1 k)) (Z x))) =
    H L (\x. ring_sub k (TT x) (Z x))`
  SUBST1_TAC THENL
   [TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub r x y = ring_add r x (ring_mul r (ring_neg r (ring_1 r)) y):B`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM rh_price_height_toll] THEN DISCH_TAC THEN
  TR_ASM_MATCH_MP_TAC RH_PRICE_HEIGHT_OBSTRUCTION_BOT_UPPER THEN
  EXISTS_TAC `g:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOT_LE_TRANS THEN
    EXISTS_TAC `(H:plane_price_b) (L:(real^2)layout) (Z:idx->B):real option` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `H:plane_price_b`;
                   `L:(real^2)layout`; `ring_neg k (ring_1 k):B`; `Z:idx->B`]
           RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1];
    ASM_REAL_ARITH_TAC]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_GAP = prove
 (`!theta b g.
        &0 < theta /\ theta < &1 /\ &0 <= b /\ &2 * b + &1 <= theta * g
        ==> b < g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `theta * g <= theta * b /\ theta * b <= b` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `theta * b <= &1 * b ==> theta * b <= b`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_LOW_HIGH_CARRIER = prove
 (`!(k:B ring) E Z n theta x.
        rh_price_height_low k E Z n theta x IN ring_carrier k /\
        rh_price_height_high k E Z n theta x IN ring_carrier k`,
  REWRITE_TAC[rh_price_height_low; rh_price_height_high; RING_SUM]);;

let rh_price_height_obstruction_pair = new_definition
 `rh_price_height_obstruction_pair (k:B ring)
      (H:plane_price_b) L TT Z
      (r:(B->real)+(B->bool)->real) h g <=>
    (!x. x IN tr_tensor_layout_fmt L
         ==> TT x IN ring_carrier k /\ Z x IN ring_carrier k) /\
    H L TT = SOME h /\
    rh_bot_le (H L Z) (SOME(h - g)) /\
    (!P x. P IN tr_arith_fin_place k /\ x IN tr_tensor_layout_fmt L
           ==> tr_arith_fin_place_abv k P (ring_sub k (TT x) (Z x))
               <= exp(r(INR P))) /\
    (!w. w IN infinite_places k
         ==> rh_price_arch_eu w (tr_tensor_layout_fmt L) TT <= exp(r(INL w)))`;;

let RH_PRICE_HEIGHT_OBSTRUCTION_AMPLIFY = prove
 (`!(k:B ring) (H:plane_price_b) L TT Z r h g S
    theta n.
        number_field k /\ rh_cold_price k H /\
        rh_price_height_obstruction_pair k H L TT Z r h g /\
        FINITE S /\ ~(S = {}) /\ tr_tensor_layout_supp L SUBSET S /\
        &0 < theta /\ theta < &1 /\
        &2 * rh_price_height_toll S + &1 <= theta * g /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k))
        ==> rh_price_height_obstruction_pair k H (tr_tensor_layout_pow L n)
              (tr_tensor_tpow k TT n)
              (rh_price_height_high k (\x. ring_sub k (TT x) (Z x)) Z n theta)
              (\v. &n * (r v + theta * abs(r v))) (&n * h) (&n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_price_height_obstruction_pair; TR_TENSOR_LAYOUT_REL_POW] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= rh_price_height_toll S` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_TOLL_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_price_height_toll S < g` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_GAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> ring_sub k ((TT:idx->B) x) (Z x) IN ring_carrier k /\
            Z x IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_price_height_high; RING_SUM;
                RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CARRIER];
    MATCH_MP_TAC RH_PRICE_HEIGHT_OBSTRUCTION_VAL_TPOW THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:B ring`; `H:plane_price_b`;
                   `L:(real^2)layout`; `\x. ring_sub k ((TT:idx->B) x) (Z x)`;
                   `Z:idx->B`; `n:num`; `theta:real`; `S:real^2->bool`;
                   `h + rh_price_height_toll S`; `g:real`]
           RH_PRICE_HEIGHT_VAL_HIGH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_STABILITY];
        ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_BOT_LE]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] RH_BOT_LE_TRANS) THEN
    REWRITE_TAC[RH_BOT_LE] THEN
    SUBGOAL_THEN
     `&0 <= &n * (theta * g - (&2 * rh_price_height_toll S + &1))`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `tr_tensor_tpow k (TT:idx->B) n x =
      tr_tensor_tpow k (\y. ring_add k (ring_sub k (TT y) (Z y)) (Z y)) n x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CONGR THEN
      EXISTS_TAC `tr_tensor_layout_fmt (L:(real^2)layout)` THEN
      ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r x y) y = x:B`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `\x. ring_sub k ((TT:idx->B) x) (Z x)`;
                   `Z:idx->B`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
                   `n:num`; `theta:real`; `x:idx`] RH_PRICE_HEIGHT_TPOW_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_LOW_HIGH_CARRIER;
             RING_RULE `ring_sub r (ring_add r x y) y = x:B`] THEN
    MATCH_MP_TAC RH_PRICE_HEIGHT_FIN_LOW THEN
    EXISTS_TAC `tr_tensor_layout_fmt (L:(real^2)layout)` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `nonarchimedean_absolute_value k
                    (tr_arith_fin_place_abv (k:B ring) P)` MP_TAC THENL
     [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN]; ALL_TAC] THEN
    REWRITE_TAC[nonarchimedean_absolute_value] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(Z:idx->B) y = ring_add k (TT y) (ring_neg k (ring_sub k (TT y) (Z y)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE
       `ring_add r x (ring_neg r (ring_sub r x y)) = y:B`];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `max (tr_arith_fin_place_abv k P ((TT:idx->B) y))
      (tr_arith_fin_place_abv k P (ring_neg k (ring_sub k (TT y) (Z y))))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; REAL_MAX_LE] THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LE_ONE; REAL_EXP_LE_X; REAL_LE_TRANS; REAL_EXP_MONO_LE];
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_PRICE_ARCH_EU_TPOW; TR_TENSOR_LAYOUT_FINITE] THEN
    TRANS_TAC REAL_LE_TRANS `exp((r:(B->real)+(B->bool)->real)(INL w)) pow n` THEN
    ASM_SMT_TAC[REAL_POW_LE2; RH_PRICE_ARCH_EU_NONNEG; REAL_EXP_N; REAL_EXP_MONO_LE;
      REAL_LE_MUL]]);;

let rh_price_height_obstruction_cost = new_definition
 `rh_price_height_obstruction_cost (k:A ring) =
    abs(log(abs(real_of_int(number_field_discriminant k)))) /
    &(extension_degree (subfield_generated k {},k) I) + &1`;;

let RH_PRICE_HEIGHT_OBSTRUCTION_RESCALE = prove
 (`!(k:A ring) (xs:X->bool) (U:X->A) r mu.
        number_field k /\
        FINITE xs /\ (!x. x IN xs ==> U x IN ring_carrier k) /\
        (?x. x IN xs /\ ~(U x = ring_0 k)) /\
        tr_arith_gauge_has_mean k r mu /\
        mu < --(rh_price_height_obstruction_cost k) /\
        (!P x. P IN tr_arith_fin_place k /\ x IN xs
               ==> tr_arith_fin_place_abv k P (U x) <= exp(r(INR P)))
        ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                (!x. x IN xs
                     ==> ring_mul k c (U x) IN
                         ring_carrier(ring_of_integers k)) /\
                (!w. w IN infinite_places k ==> w c <= exp(--(r(INL w))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_arith_gauge_has_mean; IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `tr_arith_gauge_light k
      (\v. if tr_arith_place_is_inf v then (r:(A->real)+(A->bool)->real) v
           else log(tr_arith_place_abv_max k v xs (U:X->A)))`
  ASSUME_TAC THENL
   [TR_ASM_MATCH_MP_TAC TR_ARITH_GAUGE_LIGHT_SUPPORT THEN
   EXISTS_TAC `\v. log(tr_arith_place_abv_max k v xs (U:X->A))` THEN
    ASM_SMT_TAC[tr_arith_gauge_light; TR_ARITH_PLACE_HAS_FINITE_SUPPORT_LOG_ABV_MAX; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_arith_gauge_mean k
      (\v. if tr_arith_place_is_inf v then (r:(A->real)+(A->bool)->real) v
           else log(tr_arith_place_abv_max k v xs (U:X->A))) <= mu`
  ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN MATCH_MP_TAC TR_ARITH_GAUGE_MEAN_MONO THEN
    ASM_SIMP_TAC[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_is_inf; REAL_LE_REFL] THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_ABV_MAX_LE; REAL_EXP_POS_LE; tr_arith_place_abv; LOG_MONO_LE_IMP;
      TR_ARITH_FIN_PLACE_PLACE_EQ; LOG_EXP; TR_ARITH_PLACE_ABV_MAX_POS; FINITE_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\v. --(if tr_arith_place_is_inf v then (r:(A->real)+(A->bool)->real) v
            else log(tr_arith_place_abv_max k v xs (U:X->A)))`]
    TR_ARITH_GAUGE_EXISTS_SMALL_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_GAUGE_LIGHT_NEG; TR_ARITH_PLACE_EXISTS_EQ_ABV_MAX; RING_INV;
      ABSOLUTE_VALUE_INV; TR_ARITH_PLACE_ABSOLUTE_VALUE; REAL_EXP_NEG; EXP_LOG;
      TR_ARITH_GAUGE_MEAN_NEG; rh_price_height_obstruction_cost; TR_ARITH_PLACE_ABV_MAX_POS;
        FINITE_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (STRIP_ASSUME_TAC o
    REWRITE_RULE[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_abv;
                 tr_arith_place_is_inf])) THEN
  EXISTS_TAC `c:A` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `y:X` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_IS_INTEGRAL_IFF; RING_MUL] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; TR_ARITH_FIN_PLACE_ABV] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_PLACE_EQ; REAL_EXP_NEG; EXP_LOG; TR_ARITH_PLACE_LE_ABV_MAX;
    tr_arith_place_abv; REAL_LE_MUL2; ABSOLUTE_VALUE_POS; TR_ARITH_FIN_PLACE_ABV;
    REAL_MUL_LINV; TR_ARITH_PLACE_ABV_MAX_POS; FINITE_IMAGE]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_ENDGAME = prove
 (`!(k:B ring) (H:plane_price_b) L TT Z r h g S
    theta D mu.
        number_field k /\ rh_cold_price k H /\
        rh_price_height_arch_only k H /\
        rh_price_height_obstruction_pair k H L TT Z r h g /\
        FINITE S /\ ~(S = {}) /\ tr_tensor_layout_supp L SUBSET S /\
        &0 < theta /\ theta < &1 /\
        &2 * rh_price_height_toll S + &1 <= theta * g /\
        &0 <= D /\
        (!w. w IN infinite_places k
             ==> rh_price_arch_eu w (tr_tensor_layout_fmt L) Z
                 <= exp(r(INL w) + D)) /\
        tr_arith_gauge_has_mean k r mu /\
        mu + (theta * D + log(&2) + &1) <
        --(rh_price_height_obstruction_cost k)
        ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_price_height_obstruction_pair] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= rh_price_height_toll S` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_TOLL_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_price_height_toll S < g` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_GAP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_HEIGHT_OBSTRUCTION_FLEX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL RH_PRICE_HEIGHT_OBSTRUCTION_STABILITY) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> ring_sub k ((TT:idx->B) x) (Z x) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\
        ~(ring_sub k ((TT:idx->B) x) (Z x) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RH_BOT_LE]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[tr_arith_gauge_arch; tr_arith_place_is_inf; REAL_ADD_RID]
   (ISPECL [`k:B ring`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
            `\x. ring_sub k ((TT:idx->B) x) (Z x)`;
            `\v. (r:(B->real)+(B->bool)->real) v +
                 tr_arith_gauge_arch v (theta * D + log(&2) + &1)`;
            `mu + (theta * D + log(&2) + &1)`]
         RH_PRICE_HEIGHT_OBSTRUCTION_RESCALE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[GSYM tr_arith_gauge_arch] THEN
      MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_ADD THEN
      ASM_SIMP_TAC[TR_ARITH_GAUGE_HAS_MEAN_ARCH]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> ring_mul k c (TT x) IN ring_carrier k /\
            ring_mul k (ring_neg k c) ((Z:idx->B) x) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(H:plane_price_b) L
      (\x. ring_mul k c (ring_sub k ((TT:idx->B) x) (Z x))) =
    H L (\x. ring_sub k (TT x) (Z x))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `h - rh_price_height_toll S <=
    rh_flex_price_real (H:plane_price_b) L
      (\x. ring_mul k c (ring_sub k ((TT:idx->B) x) (Z x)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bot_le; rh_flex_price_real; rh_bot_unbot]; ALL_TAC] THEN
  UNDISCH_TAC `rh_price_height_arch_only (k:B ring) H` THEN
  REWRITE_TAC[rh_price_height_arch_only] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o SPECL
   [`L:(real^2)layout`;
    `\x. ring_mul k c (ring_sub k ((TT:idx->B) x) (Z x))`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN EXISTS_TAC `x:idx` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN X_GEN_TAC `n:num` THEN
  MAP_EVERY EXISTS_TAC
   [`rh_price_height_low k (\x. ring_mul k c ((TT:idx->B) x))
       (\x. ring_mul k (ring_neg k c) ((Z:idx->B) x)) n theta`;
    `rh_price_height_high k (\x. ring_mul k c ((TT:idx->B) x))
       (\x. ring_mul k (ring_neg k c) ((Z:idx->B) x)) n theta`] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW;
              RH_PRICE_HEIGHT_OBSTRUCTION_LOW_HIGH_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `tr_tensor_tpow k
        (\y. ring_add k (ring_mul k c ((TT:idx->B) y))
                        (ring_mul k (ring_neg k c) (Z y))) n y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CONGR THEN
      EXISTS_TAC `tr_tensor_layout_fmt (L:(real^2)layout)` THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_mul r c (ring_sub r x y) =
        ring_add r (ring_mul r c x) (ring_mul r (ring_neg r c) y):B`];
      TR_ASM_MATCH_MP_TAC RH_PRICE_HEIGHT_TPOW_SPLIT THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_ARCH_PLACE_FACTS) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `exp(&n * (--(theta * D + log(&2) + &1) + theta * D + log(&2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_PRICE_HEIGHT_ARCH_LOW THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RH_PRICE_ARCH_EU_SMUL; RING_NEG] THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
       [EXISTS_TAC `exp(--((r:(B->real)+(B->bool)->real)(INL w) +
                          (theta * D + log(&2) + &1))) *
                    exp(r(INL w))`;
        EXISTS_TAC `exp(--((r:(B->real)+(B->bool)->real)(INL w) +
                          (theta * D + log(&2) + &1))) *
                    exp(r(INL w) + D)`] THEN
      (CONJ_TAC THENL
        [MATCH_MP_TAC REAL_LE_MUL2 THEN
         ASM_SIMP_TAC[RH_PRICE_ARCH_EU_NONNEG];
         REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
         REAL_ARITH_TAC]);
      ASM_SMT_TAC[]];
    MP_TAC(ISPECL [`k:B ring`; `H:plane_price_b`;
                   `L:(real^2)layout`; `\x. ring_mul k c ((TT:idx->B) x)`;
                   `\x. ring_mul k (ring_neg k c) ((Z:idx->B) x)`;
                   `n:num`; `theta:real`; `S:real^2->bool`; `h:real`;
                   `g:real`] RH_PRICE_HEIGHT_VAL_HIGH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RH_BOT_LE_TRANS THEN
        EXISTS_TAC `(H:plane_price_b) L TT` THEN
        CONJ_TAC THENL
         [MP_TAC(SPEC_ALL RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL) THEN
          ASM_SIMP_TAC[RH_BOT_LE_REFL];
          ASM_REWRITE_TAC[RH_BOT_LE_REFL]];
        MATCH_MP_TAC RH_BOT_LE_TRANS THEN
        EXISTS_TAC `(H:plane_price_b) L Z` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:B ring`; `H:plane_price_b`;
                       `L:(real^2)layout`; `ring_neg k c:B`; `Z:idx->B`]
               RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL) THEN
        ASM_SIMP_TAC[RING_NEG]];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_BOT_LE; REAL_LE_LMUL]]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_SMALL = prove
 (`!mu x. mu < &0 ==> ?t. &0 < t /\ t < &1 /\ mu + t * x < &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * (abs x + &1)` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < --mu / (&2 * (abs x + &1))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `min (&1 / &2) (--mu / (&2 * (abs x + &1)))` THEN
  ABBREV_TAC `t = min (&1 / &2) (--mu / (&2 * (abs x + &1)))` THEN
  SUBGOAL_THEN `t <= --mu / (&2 * (abs x + &1)) /\ t <= &1 / &2 /\ &0 < t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t * (&2 * (abs x + &1)) <= --mu` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `t * x <= t * abs x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let RH_PRICE_HEIGHT_OBSTRUCTION_LARGE = prove
 (`!a b. &0 < a ==> ?N. !n. N <= n ==> b < &n * a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `b:real` o MATCH_MP REAL_ARCH) THEN
  ASM_SMT_TAC[REAL_LTE_TRANS; REAL_LE_RMUL]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_ARCH_BOUND = prove
 (`!(k:B ring) (r:(B->real)+(B->bool)->real) (X:idx->bool) E Z.
        number_field k
        ==> ?D. &0 <= D /\
                !w. w IN infinite_places k
                    ==> max (rh_price_arch_eu w X E) (rh_price_arch_eu w X Z)
                        <= exp(r(INL w) + D)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `sum (infinite_places (k:B ring))
        (\w. abs(max (rh_price_arch_eu w (X:idx->bool) E)
                     (rh_price_arch_eu w X Z) -
                 (r:(B->real)+(B->bool)->real)(INL w)))` THEN
  ASM_SMT_TAC[SUM_POS_LE; SUM_POS_BOUND; FINITE_INFINITE_PLACES; REAL_EXP_LE_X]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_OBSTRUCTION = prove
 (`!(k:B ring) (H:plane_price_b) L TT Z r h g S
    theta mu.
        number_field k /\ rh_cold_price k H /\
        rh_price_height_arch_only k H /\
        rh_price_height_obstruction_pair k H L TT Z r h g /\
        FINITE S /\ ~(S = {}) /\ tr_tensor_layout_supp L SUBSET S /\
        &0 < theta /\ theta < &1 /\
        &2 * rh_price_height_toll S + &1 <= theta * g /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        tr_arith_gauge_has_mean k (\v. r v + theta * abs(r v)) mu /\
        mu < &0
        ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `r:(B->real)+(B->bool)->real`;
                 `tr_tensor_layout_fmt (L:(real^2)layout)`;
                 `\x. ring_sub k ((TT:idx->B) x) (Z x)`; `Z:idx->B`]
         RH_PRICE_HEIGHT_OBSTRUCTION_ARCH_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`mu:real`; `D + log(&2)`] RH_PRICE_HEIGHT_OBSTRUCTION_SMALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`t:real`; `&2 * rh_price_height_toll S + &1`]
         RH_PRICE_HEIGHT_OBSTRUCTION_LARGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPECL [`--(mu + t * (D + log(&2)))`;
                `rh_price_height_obstruction_cost (k:B ring) + log(&2) + &1`]
         RH_PRICE_HEIGHT_OBSTRUCTION_LARGE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N1 + N2:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N1 + N2:num`) THEN
  REWRITE_TAC[ARITH_RULE `(N1:num) <= N1 + N2 /\ (N2:num) <= N1 + N2`] THEN
  SPEC_TAC(`N1 + N2:num`,`n:num`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `H:plane_price_b`;
                 `tr_tensor_layout_pow (L:(real^2)layout) n`;
                 `tr_tensor_tpow k (TT:idx->B) n`;
                 `rh_price_height_high k (\x. ring_sub k ((TT:idx->B) x) (Z x))
                    Z n theta`;
                 `\v. &n * ((r:(B->real)+(B->bool)->real) v +
                            theta * abs(r v))`;
                 `&n * h`; `&n`; `S:real^2->bool`; `t:real`;
                 `&n * (D + log(&2))`; `&n * mu`]
         RH_PRICE_HEIGHT_OBSTRUCTION_ENDGAME) THEN
  ASM_SIMP_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_AMPLIFY] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_SMT_TAC[REAL_LE_MUL; LOG_POS];
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->real`) THEN
    ASM_REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `exp(&n * (((r:(B->real)+(B->bool)->real)(INL w) + D) + log(&2)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_PRICE_HEIGHT_ARCH_HIGH; rh_price_height_obstruction_pair;
       TR_TENSOR_LAYOUT_FINITE; RING_SUB];
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      ASM_SMT_TAC[REAL_LE_MUL]];
    MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_CONST_MUL THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_CUTOFF = prove
 (`!(k:B ring) (rr:(B->bool)->real) (X:idx->bool) Q (z:idx->B).
        number_field k /\ Q IN tr_arith_fin_place k /\ FINITE X /\
        (!x. x IN X ==> z x IN ring_carrier k) /\
        FINITE {P | P IN tr_arith_fin_place k /\ ~(rr P = &0)}
        ==> ?d. d IN ring_carrier k /\
                !P x. P IN tr_arith_fin_place k /\ x IN X
                      ==> tr_arith_fin_place_abv k P
                            (ring_mul k
                               (ring_sub k
                                  (if P = Q then ring_1 k else ring_0 k) d)
                               (z x))
                          <= exp(rr P)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `M = \P. max (&1) (tr_arith_place_abv_max (k:B ring) (INR P)
                        (X:idx->bool) (z:idx->B))` THEN
  SUBGOAL_THEN
   `!P x. x IN X
          ==> tr_arith_fin_place_abv k P ((z:idx->B) x) <=
              (M:(B->bool)->real) P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_PLACE_LE_ABV_MAX; FINITE_IMAGE; tr_arith_place_abv]; ALL_TAC] THEN
  SUBGOAL_THEN `!P. &0 < exp((rr:(B->bool)->real) P) / (M:(B->bool)->real) P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `{Q:B->bool}`;
                 `\P:B->bool. exp((rr:(B->bool)->real) P) / (M:(B->bool)->real) P`;
                 `\P:B->bool. exp((rr:(B->bool)->real) P) / (M:(B->bool)->real) P`]
         TR_ARITH_FIN_PLACE_INTEGRAL_CUTOFF) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | P IN tr_arith_fin_place k /\ ~((rr:(B->bool)->real) P = &0)} UNION
      IMAGE OUTR {v | v IN tr_arith_place k /\
                      ~(tr_arith_place_abv_max (k:B ring) v (X:idx->bool)
                          (z:idx->B) <= &1)}` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE; TR_ARITH_PLACE_EVENTUALLY_ABV_MAX_LE_ONE];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(rr:(B->bool)->real) P = &0` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `INR P:(B->real)+(B->bool)` THEN
    ASM_SIMP_TAC[OUTR; TR_ARITH_FIN_PLACE_PLACE_EQ] THEN
    UNDISCH_TAC
     `~(&1 <= exp((rr:(B->bool)->real) P) / (M:(B->bool)->real) P)` THEN
    ASM_REWRITE_TAC[REAL_EXP_0; CONTRAPOS_THM] THEN DISCH_TAC THEN
    EXPAND_TAC "M" THEN
    ASM_SIMP_TAC[REAL_ARITH `x <= &1 ==> max (&1) x = &1`; REAL_DIV_1;
                 REAL_LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp((rr:(B->bool)->real) P) / (M:(B->bool)->real) P * M P` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[REAL_DIV_RMUL]] THEN
  ASM_CASES_TAC `P:B->bool = Q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_1; TR_ARITH_FIN_PLACE_ABV] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_POS; RING_SUB; RING_1] THEN
    SUBGOAL_THEN `ring_sub k (ring_1 k) b = ring_neg k (ring_sub k b (ring_1 k)):B`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_1 r) b =
                              ring_neg r (ring_sub r b (ring_1 r)):B`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_SUB; RING_1; REAL_LT_IMP_LE; TR_ARITH_FIN_PLACE_ABV];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_0; TR_ARITH_FIN_PLACE_ABV] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_POS; RING_SUB; RING_0] THEN
    ASM_SMT_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG; TR_ARITH_FIN_PLACE_ABV]]);;

let RH_PRICE_HEIGHT_OBSTRUCTION_GLUE = prove
 (`!(k:B ring) s (rr:(B->bool)->real) (X:idx->bool) TT
    (Z:(B->bool)->idx->B).
        number_field k /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        FINITE X /\
        (!P. P IN tr_arith_fin_place k /\ ~(P IN s) ==> rr P = &0) /\
        (!x. x IN X ==> TT x IN ring_carrier (ring_of_integers k)) /\
        (!Q x. Q IN s /\ x IN X ==> Z Q x IN ring_carrier k) /\
        (!Q x. Q IN s /\ x IN X
               ==> tr_arith_fin_place_abv k Q (ring_sub k (TT x) (Z Q x))
                   <= exp(rr Q))
        ==> ?d. (!Q. Q IN s ==> d Q IN ring_carrier k) /\
                !P x. P IN tr_arith_fin_place k /\ x IN X
                      ==> tr_arith_fin_place_abv k P
                            (ring_sub k (TT x)
                               (ring_sum k s (\Q. ring_mul k (d Q) (Z Q x))))
                          <= exp(rr P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {P | P IN tr_arith_fin_place k /\
                ~((rr:(B->bool)->real) P = &0)}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  MP_TAC(GEN `Q:B->bool` (DISCH `(Q:B->bool) IN s` (ISPECL
   [`k:B ring`; `rr:(B->bool)->real`; `X:idx->bool`; `Q:B->bool`;
    `(Z:(B->bool)->idx->B) Q`] RH_PRICE_HEIGHT_OBSTRUCTION_CUTOFF))) THEN
  ASM_SIMP_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:(B->bool)->B`) THEN
  EXISTS_TAC `d:(B->bool)->B` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(TT:idx->B) x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k s
      (\Q. ring_mul k (if P = Q then ring_1 k else ring_0 k)
                      ((Z:(B->bool)->idx->B) Q x)) =
    if P IN s then Z P x else ring_0 k`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_sum k s (\Q. if Q = P then (Z:(B->bool)->idx->B) P x else ring_0 k)`
      THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO];
      REWRITE_TAC[RING_SUM_DELTA] THEN ASM_CASES_TAC `(P:B->bool) IN s` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((TT:idx->B) x)
      (ring_sum k s (\Q. ring_mul k (d Q) ((Z:(B->bool)->idx->B) Q x))) =
    ring_add k
      (ring_sub k (TT x)
        (ring_sum k s
          (\Q. ring_mul k (if P = Q then ring_1 k else ring_0 k) (Z Q x))))
      (ring_sum k s
        (\Q. ring_mul k
               (ring_sub k (if P = Q then ring_1 k else ring_0 k) (d Q))
               (Z Q x)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_sum k s
        (\Q. ring_mul k
               (ring_sub k (if P = Q then ring_1 k else ring_0 k) (d Q))
               ((Z:(B->bool)->idx->B) Q x)) =
      ring_sub k
        (ring_sum k s
          (\Q. ring_mul k (if P = Q then ring_1 k else ring_0 k) (Z Q x)))
        (ring_sum k s (\Q. ring_mul k (d Q) (Z Q x)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_SUB_RDISTRIB; RING_0; RING_1; RING_SUM_SUB; RING_MUL];
      ALL_TAC] THEN
    W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN; nonarchimedean_absolute_value; RING_SUM;
    RING_SUB; RING_SUB_RZERO; REAL_EXP_0; TR_ARITH_FIN_PLACE_ABV_LE_ONE; RH_PRICE_HEIGHT_ABV_SUM_LE;
    RING_MUL; RING_0; RING_1]);;

let RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT = prove
 (`!(k:B ring) (H:plane_price_b).
        number_field k /\ rh_cold_price k H /\ rh_price_height_arch_only k H
        ==> rh_cold_price_height k H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_cold_price_height] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_HEIGHT_OBSTRUCTION_FLEX) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout) ==> (TT:idx->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN infinite_places k
        ==> &0 < rh_price_arch_eu w (tr_tensor_layout_fmt (L:(real^2)layout)) (TT:idx->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_ARCH_EU_POS; TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?r:(B->real)+(B->bool)->real.
      (!w. r(INL w) = log(rh_price_arch_eu w (tr_tensor_layout_fmt (L:(real^2)layout)) TT)) /\
      (!P. r(INR P) = if P IN s then a P else &0)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\v:(B->real)+(B->bool).
        if tr_arith_place_is_inf v
        then log(rh_price_arch_eu (OUTL v) (tr_tensor_layout_fmt (L:(real^2)layout)) TT)
        else if OUTR v IN s then a (OUTR v) else &0` THEN
    REWRITE_TAC[tr_arith_place_is_inf; OUTL; OUTR];
    ALL_TAC] THEN
  ABBREV_TAC
   `m = sum s (\P. tr_arith_place_weight k (INR P) * a P) +
        rh_price_arch k (tr_tensor_layout_fmt (L:(real^2)layout)) (TT:idx->B)` THEN
  SUBGOAL_THEN `tr_arith_gauge_has_mean (k:B ring) r m` ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RH_PRICE_HEIGHT_HAS_MEAN_OF_SUPPORT o lhand o snd) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    EXPAND_TAC "m" THEN BINOP_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[rh_price_arch; SUM_EQ]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:real`;
                `tr_arith_gauge_mean (k:B ring)
                   (\v. abs((r:(B->real)+(B->bool)->real) v))`]
         RH_PRICE_HEIGHT_OBSTRUCTION_SMALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `S = (vec 0:real^2) INSERT tr_tensor_layout_supp L` THEN
  SUBGOAL_THEN
   `FINITE (S:real^2->bool) /\ ~(S = {}) /\ tr_tensor_layout_supp L SUBSET S`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP]; ALL_TAC] THEN
  ABBREV_TAC `C = tr_tensor_flat_width S * lib_rlog(&(CARD(s:(B->bool)->bool)))` THEN
  MP_TAC(SPECL [`t * d:real`; `&2 * rh_price_height_toll S + &1 + t * C`]
         RH_PRICE_HEIGHT_OBSTRUCTION_LARGE) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N0 + 1` o check (fun th ->
    is_forall (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "tr_tensor_layout_pow")) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `Zf:(B->bool)->idx->B`) THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `N0 + 1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * rh_price_height_toll S + &1 <= t * (&n * d - C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n)
        ==> tr_tensor_tpow k (TT:idx->B) n x IN
            ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_INTEGRAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `s:(B->bool)->bool`;
                 `\P. &n * (r:(B->real)+(B->bool)->real)(INR P)`;
                 `tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n)`;
                 `tr_tensor_tpow k (TT:idx->B) n`; `Zf:(B->bool)->idx->B`]
         RH_PRICE_HEIGHT_OBSTRUCTION_GLUE) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; REAL_MUL_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:(B->bool)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(H:plane_price_b) L TT = SOME(rh_flex_price_real H L TT)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `H:plane_price_b`;
                 `tr_tensor_layout_pow (L:(real^2)layout) n`;
                 `tr_tensor_tpow k (TT:idx->B) n`;
                 `\x. ring_sum k s
                        (\Q. ring_mul k ((dd:(B->bool)->B) Q)
                                        ((Zf:(B->bool)->idx->B) Q x))`;
                 `\v. &n * (r:(B->real)+(B->bool)->real) v`;
                 `&n * rh_flex_price_real (H:plane_price_b) L TT`;
                 `&n * d - C`; `S:real^2->bool`; `t:real`;
                 `&n * (m + t * tr_arith_gauge_mean (k:B ring)
                                  (\v. abs((r:(B->real)+(B->bool)->real) v)))`]
         RH_PRICE_HEIGHT_OBSTRUCTION_OBSTRUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_price_height_obstruction_pair] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM; RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CARRIER];
      MATCH_MP_TAC RH_PRICE_HEIGHT_OBSTRUCTION_VAL_TPOW THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:B ring`; `tr_tensor_flat_width`; `rh_triv_av (k:B ring)`;
                     `H:plane_price_b`; `s:(B->bool)->bool`; `S:real^2->bool`;
                     `tr_tensor_layout_pow (L:(real^2)layout) n`;
                     `\Q x. ring_mul k ((dd:(B->bool)->B) Q)
                                       ((Zf:(B->bool)->idx->B) Q x)`;
                     `SOME(&n * (rh_flex_price_real (H:plane_price_b) L TT - d))`]
             RH_PRICE_VAL_SUM_LE) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[RH_COLD_PRICE_PRICE; RING_MUL] THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW;
         RH_BOT_LE_TRANS; RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL];
        ALL_TAC] THEN
      ASM_SMT_TAC[RH_BOT_ADD];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; RH_PRICE_ARCH_EU_TPOW; TR_TENSOR_LAYOUT_FINITE;
        REAL_EXP_N; EXP_LOG; REAL_LE_REFL]];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    SUBGOAL_THEN
     `(\v. &n * (r:(B->real)+(B->bool)->real) v + t * abs(&n * r v)) =
      (\v. &n * (r v + t * abs(r v)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_ABS_MUL; REAL_ABS_NUM]; ALL_TAC] THEN
    MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_CONST_MUL THEN
    MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_ADD THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_CONST_MUL THEN
    ASM_SMT_TAC[TR_ARITH_GAUGE_LIGHT_ABS; tr_arith_gauge_has_mean];
    MATCH_MP_TAC(REAL_ARITH `&0 < x * --y ==> x * y < &0`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC]);;
