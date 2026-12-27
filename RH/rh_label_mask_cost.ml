(* ========================================================================= *)
(* Price identities for finite additive reads:                               *)
(* the mask cost is invariant under centering and under surjective label     *)
(* changes, two reads can be swapped, an independent context does not        *)
(* change it; the baseline as a cost; and the raw-price lemma: if the        *)
(* signal is a sum of parts available at their sites (and at the origin),    *)
(* reading costs exactly the baseline (also for a single part), so the mask  *)
(* cost is zero.                                                             *)
(*                                                                           *)
(*   RH_PRICE_MASK_COST_CENTER,                                              *)
(*   RH_PRICE_MASK_COST_COMAP, RH_PRICE_MASK_COST_SWAP,                      *)
(*   RH_PRICE_MASK_COST_PROD_FST, RH_PRICE_MASK_COST_PROD_SND,               *)
(*   RH_PRICE_COE_BASELINE, RH_PRICE_COST_READ_OF_HAS,                       *)
(*   RH_PRICE_COST_READ_OF_HAS_SINGLE, RH_PRICE_MASK_COST_EQ_ZERO_OF_HAS     *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_read.ml, RH/rh_label_read_equiv.ml   *)
(* and RH/rh_label_centered_price.ml).                                       *)
(* - The price hypothesis is rh_flex_price k v P (no theorem here needs a    *)
(*   plane price); RH_PRICE_MASK_COST_CENTER needs no price hypothesis.      *)
(* - The other hypotheses: FINITE and nonempty carriers,                     *)
(*   FINITE (group_carrier g), FINITE J, ~(J = {}), abelian_group g, and     *)
(*   that the signals map the carrier into the group.                        *)
(* - The change of labels along a surjective f is rh_view_comap Y V f with   *)
(*   FINITE Y and IMAGE f Y = rh_view_carrier V; the signal on the new       *)
(*   labels is \y. x (f y).                                                  *)
(* - RH_PRICE_MASK_COST_SWAP: the second read is of y, with values in an     *)
(*   idx group h, with index set K:C->bool; on the shares of the first read  *)
(*   it is \a. y (rh_shares_base a).                                         *)
(* - The tensor on the shares is \z. TT (rh_shares_base z); the sum of a     *)
(*   cost and the baseline is rh_bot_add with SOME of the baseline. The      *)
(*   decomposition is u:B->idx->idx with values in the group on J and the    *)
(*   carrier, summing to x on the carrier.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_label_read_equiv.ml";;
needs "RH/rh_label_centered_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Invariances of the mask cost.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_MASK_COST_CENTER = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_price_mask_cost k P J g (rh_view_center V) x s =
            rh_price_mask_cost k P J g V x s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_price_mask_cost; GSYM RH_VIEW_CENTER_READ;
    RH_PRICE_CENTER_CENTER]);;

let RH_PRICE_MASK_COST_COMAP = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool)
    Y (f:idx->idx).
        rh_flex_price k v P /\ FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE Y /\ IMAGE f Y = rh_view_carrier V
        ==> rh_price_mask_cost k P J g (rh_view_comap Y V f) (\y. x (f y)) s =
            rh_price_mask_cost k P J g V x s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_mask_cost] THEN
  SUBGOAL_THEN `!y. y IN Y ==> (f:idx->idx) y IN rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_READ_COMAP; RH_PRICE_CENTER_COMAP; RH_SHARES_FINITE;
    RH_VIEW_REL_READ; RH_SHARES_MAP_BASE_SURJECTIVE]);;

let RH_PRICE_MASK_COST_SWAP = prove
 (`!(k:A ring) v (P:plane_price)
    (J:B->bool) (K:C->bool) (g:idx group) (h:idx group) (V:(real^2)view)
    (x:idx->idx) (y:idx->idx) (s:B->real^2->bool) (t:C->real^2->bool).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        FINITE (group_carrier g) /\ FINITE (group_carrier h) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_price_mask_cost k P J g V x s +
            rh_price_mask_cost k P K h (rh_view_read J g V x s)
              (\a. y (rh_shares_base a)) t =
            rh_price_mask_cost k P K h V y t +
            rh_price_mask_cost k P J g (rh_view_read K h V y t)
              (\a. x (rh_shares_base a)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_mask_cost] THEN
  MP_TAC(SPEC_ALL RH_VIEW_READ_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_PRICE_CENTER_COMAP_EQUIV; RH_VIEW_REL_READ; RH_SHARES_FINITE;
    RH_SHARES_SWAP] THEN
  ASM_SMT_TAC[]);;

let RH_PRICE_MASK_COST_PROD_FST = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (W:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        rh_flex_price k v P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_price_mask_cost k P J g (rh_view_prod V W) (\a. x (ixfst a)) s =
            rh_price_mask_cost k P J g V x s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_price_mask_cost; RH_VIEW_READ_PROD;
    RH_PRICE_CENTER_COMAP_EQUIV; RH_VIEW_REL_PROD; RH_VIEW_REL_READ;
    RH_SHARES_FINITE; TR_BASIC_FINITE_IXPROD; RH_SHARES_PROD] THEN
  ASM_SMT_TAC[RH_PRICE_CENTER_PROD; RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY]);;

let RH_PRICE_MASK_COST_PROD_SND = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (W:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        rh_flex_price k v P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        (!e. e IN rh_view_carrier W ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_price_mask_cost k P J g (rh_view_prod V W) (\a. x (ixsnd a)) s =
            rh_price_mask_cost k P J g W x s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_prod (V:(real^2)view) W =
    rh_view_comap (ixprod (rh_view_carrier V) (rh_view_carrier W))
      (rh_view_prod W V) (\p. ixpair (ixsnd p) (ixfst p))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; TR_BASIC_IXPAIR;
     TR_BASIC_IN_IXPROD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\a. (x:idx->idx) (ixsnd a)) =
                (\a. (\b. x (ixfst b)) ((\p. ixpair (ixsnd p) (ixfst p)) a))`
  SUBST1_TAC THENL [REWRITE_TAC[TR_BASIC_IXPAIR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `J:B->bool`;
                 `g:idx group`; `rh_view_prod (W:(real^2)view) (V:(real^2)view)`;
                 `\b. (x:idx->idx) (ixfst b)`; `s:B->real^2->bool`;
                 `ixprod (rh_view_carrier (V:(real^2)view))
                         (rh_view_carrier (W:(real^2)view))`;
                 `\p. ixpair (ixsnd p) (ixfst p)`] RH_PRICE_MASK_COST_COMAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; RH_VIEW_REL_PROD; EXTENSION; IN_IMAGE;
      TR_BASIC_IN_IXPROD] THEN
    SMT_TAC[TR_BASIC_IXPAIR];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_MASK_COST_PROD_FST]);;

(* ------------------------------------------------------------------------- *)
(* The baseline as a cost, and reads of available decompositions.            *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_MASK_COST_CENTER_BOT_UNIT = prove
 (`rh_view_center (rh_view_bot {ixunit}:(real^2)view) = rh_view_bot {ixunit}`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_VIEW_REL_BOT; IN_SING] THEN
  MESON_TAC[]);;

let RH_PRICE_COE_BASELINE = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool).
        rh_flex_price k v P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> SOME(rh_price_baseline k P J g s) =
            rh_price_cost k P
              (rh_view_read J g (rh_view_bot {ixunit}) (\e. group_id g) s)
              (\x. ring_1 k)`,
  ASM_SMT_TAC[rh_price_baseline; RH_PRICE_COE_CENTER; RH_VIEW_READ_FINITE;
    RH_VIEW_READ_NONEMPTY; RH_VIEW_REL_BOT; FINITE_SING; GROUP_ID;
      RH_VIEW_CENTER_READ; RH_LABEL_MASK_COST_CENTER_BOT_UNIT]);;

let RH_PRICE_COST_READ_OF_HAS = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool) (u:B->idx->idx).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        (!i e. i IN J /\ e IN rh_view_carrier V ==> u i e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> group_sum g J (\i. u i e) = x e) /\
        (!i. i IN J ==> rh_view_has V (vec 0) (u i)) /\
        (!i t. i IN J /\ t IN s i ==> rh_view_has V t (u i))
        ==> rh_price_cost k P (rh_view_read J g V x s)
              (\z. TT (rh_shares_base z)) =
            rh_bot_add (rh_price_cost k P V TT)
              (SOME(rh_price_baseline k P J g s))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PRICE_COE_BASELINE] THEN
  ABBREV_TAC `R0 = rh_view_read (J:B->bool) (g:idx group)
                     (rh_view_bot {ixunit}:(real^2)view)
                     (\e:idx. group_id g) (s:B->real^2->bool)` THEN
  SUBGOAL_THEN `rh_view_carrier (R0:(real^2)view) =
                rh_shares (J:B->bool) (g:idx group) {ixunit} (\e. group_id g)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R0" THEN ASM_SIMP_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_BOT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_PRICE_COST_TMUL; RING_1; RH_SHARES_FINITE; FINITE_SING] THEN
  MATCH_MP_TAC RH_PRICE_COST_EQUIV THEN
  EXISTS_TAC `v:A->real` THEN
  EXISTS_TAC `rh_shares_subtract (J:B->bool) (g:idx group) (u:B->idx->idx)` THEN
  MP_TAC(SPEC_ALL RH_VIEW_READ_SUBTRACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_PROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_SHARES_FINITE];
    MATCH_MP_TAC RH_SHARES_SUBTRACT THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RH_LABEL_READ_SHARES_BASE_IN];
    ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; rh_shares_subtract; RING_MUL_RID;
      RH_LABEL_READ_SHARES_BASE_IN]]);;

let RH_PRICE_COST_READ_OF_HAS_SINGLE = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool) i.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ (!j. j IN J ==> FINITE (s j)) /\ i IN J /\
        rh_view_has V (vec 0) x /\ (!t. t IN s i ==> rh_view_has V t x)
        ==> rh_price_cost k P (rh_view_read J g V x s)
              (\z. TT (rh_shares_base z)) =
            rh_bot_add (rh_price_cost k P V TT)
              (SOME(rh_price_baseline k P J g s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_COST_READ_OF_HAS THEN
  MAP_EVERY EXISTS_TAC
   [`v:A->real`;
    `\(j:B) (e:idx). if j = i then (x:idx->idx) e else group_id (g:idx group)`] THEN
  ASM_SMT_TAC[GROUP_ID; RH_LABEL_READ_GROUP_SUM_DELTA; ETA_AX; RH_VIEW_HAS_CONST]);;

let RH_PRICE_MASK_COST_EQ_ZERO_OF_HAS = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool)
    (u:B->idx->idx).
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        (!i e. i IN J /\ e IN rh_view_carrier V ==> u i e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> group_sum g J (\i. u i e) = x e) /\
        (!i t. i IN J /\ t IN s i ==> rh_view_has (rh_view_center V) t (u i))
        ==> rh_price_mask_cost k P J g V x s = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (V:(real^2)view)
                    ==> (x:idx->idx) e IN group_carrier g`
  ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_SUM]; ALL_TAC] THEN
  REWRITE_TAC[rh_price_mask_cost; REAL_ARITH `(a - b) - c = &0 <=> a = b + c`] THEN
  ONCE_REWRITE_TAC[GSYM option_INJ] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 RH_BOT_ADD))] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`]
    RH_PRICE_COE_CENTER) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `V:(real^2)view` th) THEN
    MP_TAC(SPEC `rh_view_read (J:B->bool) (g:idx group) (V:(real^2)view)
                   (x:idx->idx) (s:B->real^2->bool)` th)) THEN
  ASM_SIMP_TAC[RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[RH_VIEW_CENTER_READ] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `J:B->bool`;
                 `g:idx group`; `rh_view_center (V:(real^2)view)`;
                 `\y:idx. ring_1 (k:A ring)`; `x:idx->idx`; `s:B->real^2->bool`;
                 `u:B->idx->idx`] RH_PRICE_COST_READ_OF_HAS) THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_CENTER; RING_1; RH_VIEW_HAS_CENTER_ZERO]);;
