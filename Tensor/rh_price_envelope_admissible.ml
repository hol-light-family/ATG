(* ========================================================================= *)
(* Admissible flexible prices. For a cold price H and a nonarchimedean       *)
(* absolute value v, a flexible price on the plane is below cost if it is    *)
(* at most H plus rh_envelope_log_sup v on every tensor, and admissible if   *)
(* it also satisfies the sharp sum inequality (rh_flex_price_fold) at the    *)
(* flat width of every nonempty finite site set. Admissible prices form a    *)
(* compact set (RH_ENVELOPE_POINTS_COMPACT_SPACE); below cost and a crude    *)
(* sum bound suffice for admissibility (RH_ENVELOPE_ADMISSIBLE_OF_CRUDE);    *)
(* and some admissible price witnesses a cheap plus small decomposition      *)
(* along the powers of any nonzero tensor (RH_ENVELOPE_EXISTS_APPROX).       *)
(*                                                                           *)
(*   rh_envelope_below_cost k v H P   P is below cost                        *)
(*   rh_envelope_admissible k v H P   P is admissible                        *)
(*   rh_envelope_points k v H         the set of the admissible flexible     *)
(*                                    prices                                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_envelope_cost.ml,                *)
(* Tensor/rh_price_direct.ml, Tensor/rh_price_envelope_minorant.ml and       *)
(* Tensor/rh_price_flex_topology.ml).                                        *)
(* - The field is a ring k:A ring; the cold price is its value function H    *)
(*   with rh_cold_price k H (a hypothesis where it is used); the flexible    *)
(*   price is P with rh_flex_price k v P, a hypothesis of the theorems and   *)
(*   not part of rh_envelope_below_cost and rh_envelope_admissible (as for   *)
(*   rh_flex_price_fold and rh_flex_price_crude). Tensors take values in     *)
(*   ring_carrier k on the format.                                           *)
(* - rh_envelope_below_cost quantifies over the layouts L:(real^2)layout     *)
(*   and the tensors TT with values in the ring on the format; the log sup   *)
(*   term is rh_envelope_log_sup v (tr_tensor_layout_fmt L) TT; a nonempty   *)
(*   finite site set is FINITE s /\ ~(s = {}); the flat width of s is        *)
(*   tr_tensor_flat_width s.                                                 *)
(* - rh_envelope_points k v H is the set of the flexible prices that are     *)
(*   admissible; RH_ENVELOPE_POINTS_COMPACT_SPACE: the set is compact in     *)
(*   rh_flex_price_topology k v. A point is P IN rh_envelope_points k v H,   *)
(*   the value function itself.                                              *)
(* - RH_ENVELOPE_COLD_SHARED: the alphabet is a FINITE nonempty set J of     *)
(*   idx; the shared label and its tensor are                                *)
(*   tr_tensor_layout_shared s (\a. a) J and tr_tensor_shared k s (as in     *)
(*   Tensor/rh_price_direct.ml).                                             *)
(* - RH_ENVELOPE_SPLIT: the summands U i are indexed by a FINITE set J of    *)
(*   any type; the hypothesis on v is nonarchimedean_absolute_value k v      *)
(*   (an absolute value of k that is nonarchimedean); the difference of the  *)
(*   sum of the U i and Z is the pointwise ring_sub k of the ring sum and Z. *)
(* - RH_ENVELOPE_EXISTS_APPROX: for all large n is ?N. !n. N <= n ==> ...;   *)
(*   the difference of the n-th tensor power of TT and Z is                  *)
(*   \x. ring_sub k (tr_tensor_tpow k TT n x) (Z x) on the format of         *)
(*   tr_tensor_layout_pow L n; the real values are rh_flex_price_real P and  *)
(*   rh_flex_price_real H.                                                   *)
(* - RH_ENVELOPE_COLD_FOLD is a lemma for RH_ENVELOPE_SPLIT.                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_direct.ml";;
needs "Tensor/rh_price_flex_topology.ml";;
needs "Tensor/rh_price_envelope_cost.ml";;
needs "Tensor/rh_price_envelope_minorant.ml";;
needs "Tensor/rh_price_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Below cost, admissible, the space of admissible prices.                   *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_below_cost = new_definition
 `rh_envelope_below_cost (k:A ring) (v:A->real)
      (H:plane_price)
      (P:plane_price) <=>
    !L TT. (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
           ==> rh_bot_le (P L TT)
                 (rh_bot_add (H L TT)
                    (rh_envelope_log_sup v (tr_tensor_layout_fmt L) TT))`;;

let rh_envelope_admissible = new_definition
 `rh_envelope_admissible (k:A ring) (v:A->real)
      (H:plane_price)
      (P:plane_price) <=>
    rh_envelope_below_cost k v H P /\
    !s. FINITE s /\ ~(s = {})
        ==> rh_flex_price_fold k P s (tr_tensor_flat_width s)`;;

let rh_envelope_points = new_definition
 `rh_envelope_points (k:A ring) (v:A->real)
      (H:plane_price) =
    {P | rh_flex_price k v P /\ rh_envelope_admissible k v H P}`;;

let RH_ENVELOPE_ADMISSIBLE_SOFT_RESTRICT = prove
 (`!(J:B->bool) w c. rh_soft J w (RESTRICTION J c) = rh_soft J w c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_soft; rh_bot_sup] THEN
  SUBGOAL_THEN
   `((!i:B. i IN J ==> RESTRICTION J c i:real option = NONE) <=>
     (!i. i IN J ==> c i = NONE)) /\
    {a | ?i:B. i IN J /\ RESTRICTION J c i = SOME a} =
    {a | ?i. i IN J /\ c i = SOME a} /\
    sum J (\i. rh_exp_bot (rh_scale_bot (inv w) (RESTRICTION J c i))) =
    sum J (\i. rh_exp_bot (rh_scale_bot (inv w) (c i)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RESTRICTION];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[RESTRICTION];
      MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION]];
    ASM_SIMP_TAC[]]);;

let RH_ENVELOPE_ADMISSIBLE_CLOSED_LE = prove
 (`!(top:A topology) f g.
        continuous_map (top,rh_bot_topology) f /\
        continuous_map (top,rh_bot_topology) g
        ==> closed_in top {x | x IN topspace top /\ rh_bot_le (f x) (g x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:A. ((f:A->real option) x,(g:A->real option) x)`;
                 `top:A topology`;
                 `prod_topology rh_bot_topology rh_bot_topology`;
                 `{(x,y) | rh_bot_le x y}`] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[RH_BOT_TOPOLOGY_CLOSED_LE; CONTINUOUS_MAP_PAIRWISE; o_DEF; ETA_AX;
    IN_ELIM_PAIR_THM]);;

let RH_ENVELOPE_ADMISSIBLE_CONTINUOUS_SOFT = prove
 (`!(k:A ring) v (J:idx->bool) w (L:(S)layout) (TT:idx->idx->A).
        FINITE J /\ &0 <= w /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L ==> TT i x IN ring_carrier k)
        ==> continuous_map (rh_flex_price_topology k v,rh_bot_topology)
              (\P:flex_price.
                 rh_soft J w (\i. P L (TT i)))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM RH_ENVELOPE_ADMISSIBLE_SOFT_RESTRICT] THEN
  SUBGOAL_THEN
   `(\P:flex_price.
       rh_soft J w (RESTRICTION J (\i. P L ((TT:idx->idx->A) i)))) =
    rh_soft J w o (\P. RESTRICTION J (\i. P L (TT i)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `product_topology (J:idx->bool) (\i. rh_bot_topology)` THEN
  ASM_SIMP_TAC[RH_CONTINUOUS_SOFT; CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
    RESTRICTION_IN_EXTENSIONAL; RESTRICTION; RH_FLEX_PRICE_CONTINUOUS_VAL]);;

let RH_ENVELOPE_POINTS_COMPACT_SPACE = prove
 (`!(k:A ring) v (H:plane_price).
        rh_cold_price k H
        ==> compact_in (rh_flex_price_topology k v) (rh_envelope_points k v H)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_FLEX_PRICE_IS_COMPACT_OF_BDD_ABOVE THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `rh_bot_add ((H:plane_price) L TT)
                  (rh_envelope_log_sup v (tr_tensor_layout_fmt L) TT)` THEN
    ASM_SIMP_TAC[rh_envelope_points; IN_ELIM_THM; rh_envelope_admissible;
      rh_envelope_below_cost]] THEN
  SUBGOAL_THEN
   `rh_envelope_points (k:A ring) v H =
    INTERS ({topspace (rh_flex_price_topology k v)} UNION
            {{P | P IN topspace (rh_flex_price_topology k v) /\
                  rh_bot_le (P L TT)
                    (rh_bot_add ((H:plane_price) L TT)
                       (rh_envelope_log_sup v (tr_tensor_layout_fmt L) TT))} |
             L,TT | !x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k}
            UNION
            {{P | P IN topspace (rh_flex_price_topology k v) /\
                  rh_bot_le (P L (\x. ring_sum k (J:idx->bool)
                                        (\i. (TT:idx->idx->A) i x)))
                    (rh_soft J (tr_tensor_flat_width (s:real^2->bool))
                       (\i. P L (TT i)))} |
             s,J,L,TT | FINITE (s:real^2->bool) /\ ~(s = {}) /\
                        FINITE (J:idx->bool) /\
                        tr_tensor_layout_supp (L:(real^2)layout) SUBSET s /\
                        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
                               ==> (TT:idx->idx->A) i x IN ring_carrier k)})`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `P:plane_price` THEN
    REWRITE_TAC[IN_INTERS; FORALL_IN_UNION; FORALL_IN_INSERT; NOT_IN_EMPTY; FORALL_IN_GSPEC;
      rh_envelope_points; IN_ELIM_THM; rh_envelope_admissible; rh_envelope_below_cost;
      rh_flex_price_fold; RH_FLEX_PRICE_TOPOLOGY_TOPSPACE] THEN
    ASM_CASES_TAC `rh_flex_price (k:A ring) v (P:plane_price)` THEN
    ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTERS THEN
  REWRITE_TAC[EMPTY_UNION; NOT_INSERT_EMPTY; FORALL_IN_UNION; FORALL_IN_INSERT; NOT_IN_EMPTY;
    FORALL_IN_GSPEC; CLOSED_IN_TOPSPACE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_ENVELOPE_ADMISSIBLE_CLOSED_LE; RH_FLEX_PRICE_CONTINUOUS_VAL;
      CONTINUOUS_MAP_CONST; RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV];
    ASM_SMT_TAC[RH_COLD_PRICE_PRICE; RH_PRICE_WIDTH_NONNEG; RH_ENVELOPE_ADMISSIBLE_CLOSED_LE;
      RH_FLEX_PRICE_CONTINUOUS_VAL; RING_SUM;
      RH_ENVELOPE_ADMISSIBLE_CONTINUOUS_SOFT]]);;

(* ------------------------------------------------------------------------- *)
(* Domination, shared labels, admissibility from a crude bound.              *)
(* ------------------------------------------------------------------------- *)

let RH_ENVELOPE_UPPER = prove
 (`!(k:A ring) v (H:plane_price) P L TT.
        rh_flex_price k v P /\ rh_envelope_below_cost k v H P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> v (TT x) <= &1)
        ==> rh_bot_le (P L TT) (H L TT)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`L:(real^2)layout`; `TT:idx->A`] o
    REWRITE_RULE[rh_envelope_below_cost]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
                 `TT:idx->A`] RH_ENVELOPE_LOG_SUP_NONPOS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RH_FLEX_PRICE_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
                  TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  SPEC_TAC(`rh_envelope_log_sup (v:A->real)
              (tr_tensor_layout_fmt (L:(real^2)layout)) (TT:idx->A)`,
           `y:real option`) THEN
  SPEC_TAC(`(H:plane_price) L TT`,`h:real option`) THEN
  SPEC_TAC(`(P:plane_price) L TT`,`p:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; RH_BOT_ADD] THEN REAL_ARITH_TAC);;

let RH_ENVELOPE_COLD_SHARED = prove
 (`!(k:A ring) (H:plane_price) s (J:idx->bool).
        rh_cold_price k H /\ FINITE s /\ ~(s = {}) /\ FINITE J /\ ~(J = {})
        ==> H (tr_tensor_layout_shared s (\a. a) J) (tr_tensor_shared k s) =
            SOME(tr_tensor_flat_width s * log(&(CARD J)))`,
  ASM_SMT_TAC[RH_PRICE_VAL_SHARED; RH_COLD_PRICE_PRICE; IMAGE_ID]);;

let RH_ENVELOPE_ADMISSIBLE_OF_CRUDE = prove
 (`!(k:A ring) v (H:plane_price) P.
        rh_cold_price k H /\ rh_flex_price k v P /\
        rh_envelope_below_cost k v H P /\
        (!s. FINITE s /\ ~(s = {}) ==> rh_flex_price_crude k P s)
        ==> rh_envelope_admissible k v H P`,
  ASM_SMT_TAC[rh_envelope_admissible; RH_FLEX_PRICE_CRUDE_FOLD_OF_SHARED; RH_COLD_PRICE_PRICE;
    RH_PRICE_WIDTH_NONNEG; RH_ENVELOPE_COLD_SHARED; RH_ENVELOPE_UPPER; TR_TENSOR_SHARED_APPLY;
    TR_TENSOR_LAYOUT_COND_01; RH_FLEX_PRICE_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
    ABSOLUTE_VALUE_1; ABSOLUTE_VALUE_0]);;

(* ------------------------------------------------------------------------- *)
(* Cheap plus small decompositions.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_ENVELOPE_COLD_FOLD = prove
 (`!(k:A ring) (H:plane_price) s w.
        rh_cold_price k H /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_flat_width s <= w
        ==> rh_flex_price_fold k H s w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  SUBGOAL_THEN `&0 <= tr_tensor_flat_width s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PRICE_WIDTH_NONNEG]; ALL_TAC] THEN
  TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CRUDE_FOLD_OF_SHARED THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_FOLD_CRUDE THEN
    EXISTS_TAC `tr_tensor_flat_width s` THEN ASM_SMT_TAC[rh_flex_price_fold;
      RH_PRICE_VAL_SUM_LE_SOFT];
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `Ja:idx->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_ENVELOPE_COLD_SHARED; RH_BOT_LE] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; LOG_POS; CARD_EQ_0]]);;

let RH_ENVELOPE_LOG_SUP_CONGR = prove
 (`!(v:A->real) (X:C->bool) f g.
        (!x. x IN X ==> f x = g x)
        ==> rh_envelope_log_sup v X f = rh_envelope_log_sup v X g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_envelope_log_sup; rh_bot_sup] THEN
  SUBGOAL_THEN
   `((!x. x IN X ==> rh_log_bot ((v:A->real) ((f:C->A) x)) = NONE) <=>
     (!x. x IN X ==> rh_log_bot (v ((g:C->A) x)) = NONE)) /\
    {a | ?x. x IN X /\ rh_log_bot (v (f x)) = SOME a} =
    {a | ?x. x IN X /\ rh_log_bot (v (g x)) = SOME a}`
  (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[]);;

let RH_ENVELOPE_SPLIT = prove
 (`!(k:A ring) v (H:plane_price) s L w
    (J:B->bool) U a b.
        rh_cold_price k H /\ nonarchimedean_absolute_value k v /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        tr_tensor_flat_width s <= w /\ FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> U i x IN ring_carrier k) /\
        rh_bot_le
          (rh_soft J w
             (\i. rh_bot_add (H L (U i))
                    (rh_envelope_log_sup v (tr_tensor_layout_fmt L) (U i))))
          (SOME(a + b))
        ==> ?Z. (!x. x IN tr_tensor_layout_fmt L ==> Z x IN ring_carrier k) /\
                rh_bot_le (H L Z) (SOME a) /\
                rh_bot_le
                  (rh_envelope_log_sup v (tr_tensor_layout_fmt L)
                     (\x. ring_sub k (ring_sum k J (\i. U i x)) (Z x)))
                  (SOME b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  SUBGOAL_THEN `&0 <= w` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_WIDTH_NONNEG]; ALL_TAC] THEN
  ABBREV_TAC
   `C = \i x. if rh_bot_le (SOME b)
                   (rh_envelope_log_sup v (tr_tensor_layout_fmt (L:(real^2)layout))
                      ((U:B->idx->A) i))
              then U i x else ring_0 k` THEN
  SUBGOAL_THEN `!i x. i IN J /\ x IN tr_tensor_layout_fmt (L:(real^2)layout)
                      ==> (C:B->idx->A) i x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
  EXISTS_TAC `\x. ring_sum k (J:B->bool) (\i. (C:B->idx->A) i x)` THEN
  REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RH_FLEX_PRICE_FOLD o lhand o snd) THEN
    ASM_SIMP_TAC[RH_ENVELOPE_COLD_FOLD] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `rh_bot_le
        (rh_bot_add ((H:plane_price) L
                       (\x. ring_sum k (J:B->bool) (\i. (C:B->idx->A) i x)))
                    (SOME b))
        (SOME(a + b))`
    MP_TAC THENL
     [TRANS_TAC RH_BOT_LE_TRANS `rh_bot_add (rh_soft (J:B->bool) w (\i.
        (H:plane_price) L ((C:B->idx->A) i))) (SOME b)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RH_BOT_LE_ADD2 THEN ASM_SIMP_TAC[RH_BOT_LE_REFL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RH_SOFT_ADD_CONST] THEN
      TRANS_TAC RH_BOT_LE_TRANS `rh_soft (J:B->bool) w (\i. rh_bot_add
        ((H:plane_price) L ((U:B->idx->A) i)) (rh_envelope_log_sup v
        (tr_tensor_layout_fmt L) (U i)))` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RH_SOFT_MONO THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      EXPAND_TAC "C" THEN REWRITE_TAC[COND_ABS] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[ETA_AX] THENL
       [MATCH_MP_TAC RH_BOT_LE_ADD2 THEN ASM_SIMP_TAC[RH_BOT_LE_REFL];
        ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_ZERO; RH_BOT_ADD; RH_BOT_LE]];
      SPEC_TAC(`(H:plane_price) L
                  (\x. ring_sum k (J:B->bool) (\i. (C:B->idx->A) i x))`,
               `y:real option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; RH_BOT_LE] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC RH_BOT_LE_TRANS `rh_envelope_log_sup v (tr_tensor_layout_fmt (L:(real^2)layout)) (\x.
    ring_sum k (J:B->bool) (\i. ring_sub k ((U:B->idx->A) i x) ((C:B->idx->A) i x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[RH_BOT_LE_REFL] `!x y:real option. x = y ==> rh_bot_le x y`) THEN
    ASM_SMT_TAC[RH_ENVELOPE_LOG_SUP_CONGR; RING_SUM_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_ENVELOPE_LOG_SUP_SUM_LE THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_SUB] THEN
  X_GEN_TAC `i:B` THEN DISCH_TAC THEN EXPAND_TAC "C" THEN
  ASM_CASES_TAC `rh_bot_le (SOME b)
                   (rh_envelope_log_sup v (tr_tensor_layout_fmt (L:(real^2)layout))
                      ((U:B->idx->A) i))` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `rh_envelope_log_sup v (tr_tensor_layout_fmt (L:(real^2)layout))
        (\x. ring_sub k ((U:B->idx->A) i x) (U i x)) = NONE`
    (fun th -> REWRITE_TAC[th; RH_BOT_LE]) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                   `tr_tensor_layout_fmt (L:(real^2)layout)`;
                   `\x. ring_sub k ((U:B->idx->A) i x) (U i x)`]
           RH_ENVELOPE_LOG_SUP_EQ_BOT) THEN
    ASM_SMT_TAC[RING_SUB_REFL; RING_0; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    SUBGOAL_THEN
     `rh_envelope_log_sup v (tr_tensor_layout_fmt (L:(real^2)layout))
        (\x. ring_sub k ((U:B->idx->A) i x) (ring_0 k)) =
      rh_envelope_log_sup v (tr_tensor_layout_fmt L) (U i)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_ENVELOPE_LOG_SUP_CONGR; RING_SUB_RZERO]; ALL_TAC] THEN
    UNDISCH_TAC `~rh_bot_le (SOME b)
                  (rh_envelope_log_sup v (tr_tensor_layout_fmt (L:(real^2)layout))
                     ((U:B->idx->A) i))` THEN
    SPEC_TAC(`rh_envelope_log_sup v (tr_tensor_layout_fmt (L:(real^2)layout))
                ((U:B->idx->A) i)`,`y:real option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE] THEN REAL_ARITH_TAC]);;

let RH_ENVELOPE_EXISTS_APPROX = prove
 (`!(k:A ring) v (H:plane_price) L TT.
        rh_cold_price k H /\ nonarchimedean_absolute_value k v /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
        ==> ?P. P IN rh_envelope_points k v H /\
                !d. &0 < d
                    ==> ?N. !n. N <= n
                        ==> ?Z. (!x. x IN tr_tensor_layout_fmt
                                            (tr_tensor_layout_pow L n)
                                     ==> Z x IN ring_carrier k) /\
                                rh_bot_le (H (tr_tensor_layout_pow L n) Z)
                                  (SOME(&n * (rh_flex_price_real H L TT - d))) /\
                                rh_bot_le
                                  (rh_envelope_log_sup v
                                     (tr_tensor_layout_fmt
                                        (tr_tensor_layout_pow L n))
                                     (\x. ring_sub k (tr_tensor_tpow k TT n x)
                                                     (Z x)))
                                  (SOME(&n * (rh_flex_price_real P L TT -
                                              rh_flex_price_real H L TT +
                                              &2 * d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ABBREV_TAC `s = (vec 0:real^2) INSERT tr_tensor_layout_supp (L:(real^2)layout)` THEN
  SUBGOAL_THEN `FINITE (s:real^2->bool) /\ ~(s = {}) /\
                tr_tensor_layout_supp (L:(real^2)layout) SUBSET s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= tr_tensor_flat_width s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_WIDTH_NONNEG]; ALL_TAC] THEN
  ABBREV_TAC `w = tr_tensor_flat_width s + &1` THEN
  SUBGOAL_THEN `&0 < w /\ tr_tensor_flat_width s <= w` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `rh_envelope_cost (v:A->real) (H:plane_price)`;
                 `w:real`; `L:(real^2)layout`; `TT:idx->A`]
         RH_ENVELOPE_EXISTS_MINORANT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_COST]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:plane_price` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:plane_price` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_envelope_points; IN_ELIM_THM] THEN
    SUBGOAL_THEN `rh_envelope_below_cost (k:A ring) v H (m:plane_price)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[rh_envelope_below_cost; GSYM RH_ENVELOPE_COST_VAL]; ALL_TAC] THEN
    MATCH_MP_TAC RH_ENVELOPE_ADMISSIBLE_OF_CRUDE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s':real^2->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_FLEX_PRICE_FOLD_CRUDE THEN EXISTS_TAC `w:real` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; rh_flex_price_fold];
    ALL_TAC] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `m:plane_price`;
                 `L:(real^2)layout`; `TT:idx->A`] RH_FLEX_PRICE_VAL_EQ_REAL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rh_flex_price_real (m:plane_price) L TT + d`) THEN
  ASM_REWRITE_TAC[RH_BOT_LT] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `U:idx->idx->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `H:plane_price`; `s:real^2->bool`;
                 `tr_tensor_layout_pow (L:(real^2)layout) n`; `w:real`;
                 `J:idx->bool`; `U:idx->idx->A`;
                 `&n * (rh_flex_price_real (H:plane_price) L TT - d)`;
                 `&n * (rh_flex_price_real (m:plane_price)
                          L TT -
                        rh_flex_price_real (H:plane_price)
                          L TT + &2 * d)`] RH_ENVELOPE_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW]; ALL_TAC] THEN
    MATCH_MP_TAC RH_BOT_LT_IMP_LE THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "rh_soft"))
          (concl th))) THEN
    REWRITE_TAC[RH_ENVELOPE_COST_VAL] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Z:idx->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "rh_envelope_log_sup")) (concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sub"))
        (concl th))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RH_ENVELOPE_LOG_SUP_CONGR THEN BETA_TAC THEN ASM_SIMP_TAC[]);;
