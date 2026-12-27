(* ========================================================================= *)
(* Offers at one place and their prices. The entry bound                     *)
(* abc_height_price_bound k v X TT a at a place v (the Euclidean magnitude   *)
(* at an infinite place, every entry at a finite place, at most exp a) and   *)
(* its rules (ABC_HEIGHT_PRICE_BOUND_MONO, _BOUND_NEG, _BOUND_ADD,           *)
(* _BOUND_POW, and _BOUND_INF, a uniform bound at infinity);                 *)
(* the price rules of a cold price for scalars (ABC_HEIGHT_PRICE_FEE_SMUL),  *)
(* differences (_FEE_SUB) and powers (_FEE_POW); the cut (the words of a     *)
(* power with at least theta n factors U in T = (T - U) + U), which saves n  *)
(* in price (ABC_HEIGHT_PRICE_CUT_FEE) while the remainder keeps the         *)
(* blended rate (_CUT_BOUND); and the lower bound for T - U when U is much   *)
(* cheaper than T (ABC_HEIGHT_PRICE_FEE_LOWER).                              *)
(*                                                                           *)
(*   abc_height_price_bound k v X TT a     the entry bound at the place v    *)
(*   abc_height_price_cut k TT U n theta   the cut                           *)
(*   abc_height_price_blend v theta a b    the blended rate                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_height_amp.ml and                *)
(* Tensor/tr_arith_place_defs.ml).                                           *)
(* - The number field is a ring k:A ring (with number_field k; the price     *)
(*   rules omit it). A place is v:(A->real)+(A->bool) with                   *)
(*   v IN tr_arith_place k (an infinite place is INL w with                  *)
(*   w IN infinite_places k, a finite place is INR P with                    *)
(*   P IN tr_arith_fin_place k). Its absolute value is                       *)
(*   tr_arith_place_abv k v (for INR P: tr_arith_fin_place_abv k P);         *)
(*   tr_arith_gauge_arch v c is c at an infinite place v and 0 at a finite   *)
(*   one (Tensor/tr_arith_gauge_defs.ml).                                    *)
(* - abc_height_price_bound takes the format X of the tensor as an           *)
(*   argument: X:C->bool and TT:C->A for any type C (formats of idx in the   *)
(*   users, ixpow X n for powers). It is defined by cases on the place: at   *)
(*   INL w, rh_price_arch_eu w X TT <= exp a; at INR P, every entry on X has *)
(*   tr_arith_fin_place_abv k P at most exp a. The rules assume the values   *)
(*   in ring_carrier k on the format; negatives, sums, differences and       *)
(*   scalar multiples are pointwise ring_neg, ring_add, ring_sub,            *)
(*   ring_mul k c. A finite format is FINITE X.                              *)
(* - ABC_HEIGHT_PRICE_BOUND_INF: r is r:(A->real)->real (only its values on  *)
(*   infinite_places k matter).                                              *)
(* - Prices: a cold price is rh_cold_price k H for the value function        *)
(*   H:(real^2)layout->(idx->A)->real option; the price of TT on L is        *)
(*   H L TT; the order and the embedding of the reals in real option are     *)
(*   rh_bot_le and SOME; a finite nonempty set of sites is                   *)
(*   FINITE s /\ ~(s = {}); the toll is rh_price_height_toll s; the powers   *)
(*   of a layout and of a tensor are tr_tensor_layout_pow L n and            *)
(*   tr_tensor_tpow k TT n.                                                  *)
(* - abc_height_price_cut k TT U n theta is                                  *)
(*   rh_price_height_high k (TT - U) U n theta                               *)
(*   (Tensor/rh_price_height_amp.ml, the difference taken pointwise), a      *)
(*   tensor on the format of the power layout; ABC_HEIGHT_PRICE_CUT_BOUND is *)
(*   stated on the format ixpow X n of the power.                            *)
(* - Proofs: the price rules use the helper theorems of                      *)
(*   Tensor/rh_price_height_obstruction.ml                                   *)
(*   (RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL, _VAL_TPOW, _STABILITY,           *)
(*   _TPOW_CONGR, _LOW_HIGH_CARRIER), hence its needs line.                  *)
(*   Auxiliary lemmas: ABC_HEIGHT_PRICE_PLACE_LEMMA, _SUM_01_LEMMA,          *)
(*   _EU_ADD_LEMMA, _BOUND_CONGR, _LOG2_LEMMA.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_price_height_amp.ml";;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
needs "Tensor/rh_price_arch.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_arith_gauge_basic.ml";;
needs "Tensor/rh_price_height_obstruction.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Entry bounds at a place.                                                  *)
(* ------------------------------------------------------------------------- *)

let abc_height_price_bound = define
 `(!(k:A ring) (w:A->real) (X:C->bool) (TT:C->A) (a:real).
     abc_height_price_bound k (INL w) X TT a <=>
     rh_price_arch_eu w X TT <= exp a) /\
  (!(k:A ring) (P:A->bool) (X:C->bool) (TT:C->A) (a:real).
     abc_height_price_bound k (INR P) X TT a <=>
     !x. x IN X ==> tr_arith_fin_place_abv k P (TT x) <= exp a)`;;

let ABC_HEIGHT_PRICE_BOUND_MONO = prove
 (`!(k:A ring) (v:(A->real)+(A->bool)) (X:C->bool) (TT:C->A) a b.
        abc_height_price_bound k v X TT a /\ a <= b
        ==> abc_height_price_bound k v X TT b`,
  GEN_TAC THEN REWRITE_TAC[FORALL_SUM_THM; abc_height_price_bound] THEN
  MESON_TAC[REAL_EXP_MONO_LE; REAL_LE_TRANS]);;

let ABC_HEIGHT_PRICE_GA_INF = prove
 (`!(w:A->real) c. tr_arith_gauge_arch (INL w:(A->real)+(A->bool)) c = c`,
  REWRITE_TAC[tr_arith_gauge_arch; tr_arith_place_is_inf]);;

let ABC_HEIGHT_PRICE_GA_FIN = prove
 (`!(P:A->bool) c. tr_arith_gauge_arch (INR P:(A->real)+(A->bool)) c = &0`,
  REWRITE_TAC[tr_arith_gauge_arch; tr_arith_place_is_inf]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: places, Euclidean magnitudes, congruence.               *)
(* ------------------------------------------------------------------------- *)

let ABC_HEIGHT_PRICE_PLACE_LEMMA = prove
 (`(!(k:A ring) w. INL w IN tr_arith_place k <=> w IN infinite_places k) /\
   (!(k:A ring) P. INR P IN tr_arith_place k <=> P IN tr_arith_fin_place k)`,
  REWRITE_TAC[TR_ARITH_IN_PLACE; injectivity "sum"; distinctness "sum"] THEN
  MESON_TAC[]);;

let ABC_HEIGHT_PRICE_SUM_01_LEMMA = prove
 (`!f:num->real. sum {0,1} f = f 0 + f 1`,
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
           ARITH_EQ; REAL_ADD_RID]);;

let ABC_HEIGHT_PRICE_EU_ADD_LEMMA = prove
 (`!(k:A ring) w (X:C->bool) TT U.
        w IN infinite_places k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!x. x IN X ==> U x IN ring_carrier k)
        ==> rh_price_arch_eu w X (\x. ring_add k (TT x) (U x)) <=
            rh_price_arch_eu w X TT + rh_price_arch_eu w X U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `X:C->bool`; `{0,1}`;
                 `\i:num x:C. if i = 0 then (TT:C->A) x else U x`]
         RH_PRICE_ARCH_EU_SUM_LE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[ABC_HEIGHT_PRICE_SUM_01_LEMMA; ARITH_EQ; ETA_AX] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
  REWRITE_TAC[rh_price_arch_eu] THEN ASM_SMT_TAC[SUM_EQ;
    RH_PRICE_SUM_RING_SUM_2_LEMMA]);;

let ABC_HEIGHT_PRICE_BOUND_CONGR = prove
 (`!(k:A ring) v (X:C->bool) (f:C->A) g a.
        (!x. x IN X ==> f x = g x)
        ==> (abc_height_price_bound k v X f a <=>
             abc_height_price_bound k v X g a)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_SUM_THM; abc_height_price_bound] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:A->real`; `X:C->bool`; `f:C->A`; `g:C->A`;
                         `a:real`] THEN DISCH_TAC THEN
    REWRITE_TAC[rh_price_arch_eu] THEN
    ASM_SMT_TAC[SUM_EQ];
    MESON_TAC[]]);;

let ABC_HEIGHT_PRICE_LOG2_LEMMA = prove
 (`log(&2) <= &1`,
  ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_EXP_LE_X; LOG_EXP]);;

let ABC_HEIGHT_PRICE_BOUND_NEG = prove
 (`!(k:A ring) v (X:C->bool) (TT:C->A) a.
        number_field k /\ v IN tr_arith_place k /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        abc_height_price_bound k v X TT a
        ==> abc_height_price_bound k v X (\x. ring_neg k (TT x)) a`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_SUM_THM; ABC_HEIGHT_PRICE_PLACE_LEMMA;
              abc_height_price_bound] THEN
  ASM_SMT_TAC[RH_PRICE_ARCH_EU_NEG; ABSOLUTE_VALUE_NEG; TR_ARITH_FIN_PLACE_ABV]);;

let ABC_HEIGHT_PRICE_BOUND_ADD = prove
 (`!(k:A ring) v (X:C->bool) (TT:C->A) U a.
        number_field k /\ v IN tr_arith_place k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!x. x IN X ==> U x IN ring_carrier k) /\
        abc_height_price_bound k v X TT a /\
        abc_height_price_bound k v X U a
        ==> abc_height_price_bound k v X (\x. ring_add k (TT x) (U x))
              (a + tr_arith_gauge_arch v (&1))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_SUM_THM; ABC_HEIGHT_PRICE_PLACE_LEMMA;
              abc_height_price_bound; ABC_HEIGHT_PRICE_GA_INF;
              ABC_HEIGHT_PRICE_GA_FIN; REAL_ADD_RID] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:A->real`; `X:C->bool`; `TT:C->A`; `U:C->A`;
                         `a:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `rh_price_arch_eu w X (TT:C->A) + rh_price_arch_eu w X U` THEN
    ASM_SIMP_TAC[ABC_HEIGHT_PRICE_EU_ADD_LEMMA] THEN
    TRANS_TAC REAL_LE_TRANS `exp a * &2` THEN
    ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X];
    ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE;
      TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN]]);;

let ABC_HEIGHT_PRICE_BOUND_POW = prove
 (`!(k:A ring) v (X:idx->bool) (TT:idx->A) a n.
        number_field k /\ v IN tr_arith_place k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        abc_height_price_bound k v X TT a
        ==> abc_height_price_bound k v (ixpow X n) (tr_tensor_tpow k TT n)
              (&n * a)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_SUM_THM; ABC_HEIGHT_PRICE_PLACE_LEMMA;
              abc_height_price_bound; REAL_EXP_N] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_ARCH_EU_TPOW; REAL_POW_LE2; RH_PRICE_ARCH_EU_NONNEG];
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `X:idx->bool`; `TT:idx->A`;
                         `a:real`; `n:num`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_RING_PRODUCT; PRODUCT_LE; FINITE_NUMSEG_LT;
      ABSOLUTE_VALUE_POS; PRODUCT_CONST; CARD_NUMSEG_LT;
      RH_PRICE_HEIGHT_IXAPP_LEMMA; NUMBER_FIELD_IMP_FIELD; field;
        TR_ARITH_FIN_PLACE_ABV]]);;

let ABC_HEIGHT_PRICE_BOUND_INF = prove
 (`!(k:A ring) (X:C->bool) (TT:C->A) (r:(A->real)->real).
        number_field k
        ==> ?c. &0 <= c /\
                !w. w IN infinite_places k
                    ==> abc_height_price_bound k (INL w) X TT (r w + c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  EXISTS_TAC `sum (infinite_places k)
                  (\w:A->real. abs(rh_price_arch_eu w (X:C->bool) TT - r w))` THEN
  ASM_SMT_TAC[abc_height_price_bound; REAL_EXP_LE_X; SUM_DELETE; SUM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Price rules of a cold price.                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_HEIGHT_PRICE_FEE_SMUL = prove
 (`!(k:A ring) (H:plane_price) L c TT.
        rh_cold_price k H /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> H L (\x. ring_mul k c (TT x)) = H L TT`,
  ASM_SMT_TAC[RH_COLD_PRICE_PRICE; RH_FLEX_PRICE_VAL_SMUL; RH_TRIV_AV_EQ_ONE;
    RH_LOG_BOT; LOG_1; RH_BOT_ADD_LID]);;

let ABC_HEIGHT_PRICE_FEE_SMUL_LE = prove
 (`!(k:A ring) (H:plane_price) L c TT.
        rh_cold_price k H /\ c IN ring_carrier k /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_bot_le (H L (\x. ring_mul k c (TT x))) (H L TT)`,
  ASM_SMT_TAC[ABC_HEIGHT_PRICE_FEE_SMUL; RH_BOT_LE_REFL; RH_COLD_PRICE_PRICE;
    RH_BOT_LE; RH_FLEX_PRICE_VAL_SMUL; RH_TRIV_AV_APPLY; RH_LOG_BOT; RH_BOT_ADD]);;

let ABC_HEIGHT_PRICE_FEE_SUB = prove
 (`!(k:A ring) (H:plane_price) s L TT U h.
        rh_cold_price k H /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> U x IN ring_carrier k) /\
        rh_bot_le (H L TT) (SOME h) /\ rh_bot_le (H L U) (SOME h)
        ==> rh_bot_le (H L (\x. ring_sub k (TT x) (U x)))
                      (SOME(h + rh_price_height_toll s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_HEIGHT_OBSTRUCTION_FLEX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `rh_triv_av (k:A ring)`;
                 `H:plane_price`; `s:real^2->bool`;
                 `L:(real^2)layout`; `TT:idx->A`;
                 `\x. ring_mul k (ring_neg k (ring_1 k)) ((U:idx->A) x)`]
         RH_PRICE_VAL_ADD_LE) THEN
  ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_1] THEN
  SUBGOAL_THEN
   `(H:plane_price) (L:(real^2)layout)
      (\x. ring_add k ((TT:idx->A) x)
                      (ring_mul k (ring_neg k (ring_1 k)) (U x))) =
    H L (\x. ring_sub k (TT x) (U x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `rh_triv_av (k:A ring)`] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub r x y = ring_add r x (ring_mul r (ring_neg r (ring_1 r)) y):A`];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_price_height_toll] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] RH_BOT_LE_TRANS) THEN
  ASM_SMT_TAC[RH_BOT_ADD; RH_BOT_LE_ADD2; RH_BOT_LE_REFL; RH_BOT_MAX_LE;
    RH_BOT_LE_TRANS; RH_PRICE_HEIGHT_OBSTRUCTION_VAL_SMUL; RING_NEG; RING_1]);;

let ABC_HEIGHT_PRICE_FEE_POW = prove
 (`!(k:A ring) (H:plane_price) L TT h n.
        rh_cold_price k H /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        H L TT = SOME h
        ==> H (tr_tensor_layout_pow L n) (tr_tensor_tpow k TT n) =
            SOME(&n * h)`,
  MATCH_ACCEPT_TAC RH_PRICE_HEIGHT_OBSTRUCTION_VAL_TPOW);;

(* ------------------------------------------------------------------------- *)
(* The cut and the blended rate.                                             *)
(* ------------------------------------------------------------------------- *)

let abc_height_price_cut = new_definition
 `abc_height_price_cut (k:A ring) (TT:idx->A) (U:idx->A) (n:num)
                       (theta:real) =
    rh_price_height_high k (\x. ring_sub k (TT x) (U x)) U n theta`;;

let ABC_HEIGHT_PRICE_CUT_FEE = prove
 (`!(k:A ring) (H:plane_price) s L TT U h g
    theta n.
        rh_cold_price k H /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> U x IN ring_carrier k) /\
        rh_bot_le (H L TT) (SOME h) /\ rh_bot_le (H L U) (SOME(h - g)) /\
        &0 < theta /\ &2 * rh_price_height_toll s + &1 <= theta * g
        ==> rh_bot_le
              (H (tr_tensor_layout_pow L n) (abc_height_price_cut k TT U n theta))
              (SOME(&n * h - &n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= rh_price_height_toll s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_TOLL_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= g` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `~(g < &0) ==> &0 <= g`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `theta * g < &0` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 < theta * --g ==> theta * g < &0`) THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_bot_le ((H:plane_price) L U) (SOME h)` ASSUME_TAC THENL
   [TRANS_TAC RH_BOT_LE_TRANS `SOME(h - g:real)` THEN
    ASM_REWRITE_TAC[RH_BOT_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:plane_price`;
                 `L:(real^2)layout`; `\x. ring_sub k ((TT:idx->A) x) (U x)`;
                 `U:idx->A`; `n:num`; `theta:real`; `s:real^2->bool`;
                 `h + rh_price_height_toll s`; `g:real`]
         RH_PRICE_HEIGHT_VAL_HIGH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; ABC_HEIGHT_PRICE_FEE_SUB] THEN
    TRANS_TAC RH_BOT_LE_TRANS `SOME(h - g:real)` THEN
    ASM_REWRITE_TAC[RH_BOT_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[abc_height_price_cut] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] RH_BOT_LE_TRANS) THEN
  REWRITE_TAC[RH_BOT_LE] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POS]);;

let abc_height_price_blend = new_definition
 `abc_height_price_blend (v:(A->real)+(A->bool)) (theta:real) (a:real)
                         (b:real) =
    (&1 - theta) * a + theta * b + tr_arith_gauge_arch v (&2)`;;

let ABC_HEIGHT_PRICE_CUT_BOUND = prove
 (`!(k:A ring) v (X:idx->bool) (TT:idx->A) U a b theta n.
        number_field k /\ v IN tr_arith_place k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!x. x IN X ==> U x IN ring_carrier k) /\
        abc_height_price_bound k v X (\x. ring_sub k (TT x) (U x)) a /\
        abc_height_price_bound k v X TT b /\ a <= b /\ theta <= &1
        ==> abc_height_price_bound k v (ixpow X n)
              (\x. ring_sub k (tr_tensor_tpow k TT n x)
                              (abc_height_price_cut k TT U n theta x))
              (&n * abc_height_price_blend v theta a b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ixpow X n
        ==> ring_sub k (tr_tensor_tpow k (TT:idx->A) n x)
                       (abc_height_price_cut k TT U n theta x) =
            rh_price_height_low k (\y. ring_sub k (TT y) (U y)) U n theta x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tr_tensor_tpow k (TT:idx->A) n x =
      tr_tensor_tpow k (\y. ring_add k (ring_sub k (TT y) (U y)) (U y)) n x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CONGR THEN
      EXISTS_TAC `X:idx->bool` THEN
      ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r x y) y = x:A`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `\y. ring_sub k ((TT:idx->A) y) (U y)`;
                   `U:idx->A`; `X:idx->bool`; `n:num`; `theta:real`;
                   `x:idx`] RH_PRICE_HEIGHT_TPOW_SPLIT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[abc_height_price_cut] THEN
    MP_TAC(ISPECL [`k:A ring`; `\y. ring_sub k ((TT:idx->A) y) (U y)`;
                   `U:idx->A`; `n:num`; `theta:real`; `x:idx`]
           RH_PRICE_HEIGHT_OBSTRUCTION_LOW_HIGH_CARRIER) THEN
    SIMP_TAC[RING_RULE `ring_sub r (ring_add r x y) y = x:A`];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP ABC_HEIGHT_PRICE_BOUND_CONGR th]) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[TR_ARITH_IN_PLACE]) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[abc_height_price_bound]) THEN
    REWRITE_TAC[abc_height_price_bound; abc_height_price_blend;
                ABC_HEIGHT_PRICE_GA_INF] THEN
    SUBGOAL_THEN `rh_price_arch_eu w X (U:idx->A) <= exp(a + (b - a + &1))`
    ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `rh_price_arch_eu w X (TT:idx->A) + rh_price_arch_eu
        w X (\x. ring_neg k (ring_sub k (TT x) (U x)))` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `rh_price_arch_eu w X (U:idx->A) =
          rh_price_arch_eu w X
            (\x. ring_add k (TT x) (ring_neg k (ring_sub k (TT x) (U x))))`
        SUBST1_TAC THENL
         [REWRITE_TAC[rh_price_arch_eu] THEN AP_TERM_TAC THEN
          MATCH_MP_TAC SUM_EQ THEN
          ASM_SIMP_TAC[RING_RULE
           `ring_add r x (ring_neg r (ring_sub r x y)) = y:A`];
          MATCH_MP_TAC ABC_HEIGHT_PRICE_EU_ADD_LEMMA THEN
          ASM_SIMP_TAC[RING_NEG; RING_SUB]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RH_PRICE_ARCH_EU_NEG; RING_SUB;
        REAL_ARITH `a + (b - a + &1) = b + &1`] THEN
      REWRITE_TAC[REAL_EXP_ADD] THEN
      SUBGOAL_THEN `exp a <= exp b` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_EXP_MONO_LE]; ALL_TAC] THEN
      SUBGOAL_THEN `exp b * &2 <= exp b * exp(&1)` MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X];
        ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `exp(&n * (a + theta * (b - a + &1) + log(&2)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[RH_PRICE_HEIGHT_ARCH_LOW; RING_SUB];
      ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_LMUL; ABC_HEIGHT_PRICE_LOG2_LEMMA]];
    FIRST_X_ASSUM(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[abc_height_price_bound]) THEN
    REWRITE_TAC[abc_height_price_bound; abc_height_price_blend;
                ABC_HEIGHT_PRICE_GA_FIN; REAL_ADD_RID] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH
     `(&1 - theta) * a + theta * b = a + theta * (b - a)`] THEN
    MATCH_MP_TAC RH_PRICE_HEIGHT_FIN_LOW THEN EXISTS_TAC `X:idx->bool` THEN
    ASM_SIMP_TAC[RING_SUB; REAL_SUB_LE; REAL_ARITH `a + b - a = b:real`] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(U:idx->A) y = ring_sub k (TT y) (ring_sub k (TT y) (U y))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE `ring_sub r x (ring_sub r x y) = y:A`];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `max (tr_arith_fin_place_abv k P ((TT:idx->A) y))
      (tr_arith_fin_place_abv k P (ring_sub k (TT y) (U y)))` THEN
    ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE;
      TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN; RING_SUB; REAL_LE_TRANS;
      REAL_EXP_MONO_LE]]);;

let ABC_HEIGHT_PRICE_FEE_LOWER = prove
 (`!(k:A ring) (H:plane_price) s L TT U h g.
        rh_cold_price k H /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> U x IN ring_carrier k) /\
        H L TT = SOME h /\ rh_bot_le (H L U) (SOME(h - g)) /\
        rh_price_height_toll s < g
        ==> rh_bot_le (SOME(h - rh_price_height_toll s))
                      (H L (\x. ring_sub k (TT x) (U x)))`,
  ASM_SIMP_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_STABILITY]);;
