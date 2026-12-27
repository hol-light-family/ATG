(* ========================================================================= *)
(* The cost of finite reads (convexity, zeros, nonnegativity). Adding views  *)
(* to the base commutes with reading; an available decomposition makes the   *)
(* mask cost zero; scaling the site sets of a read (rh_scale_sites) is a     *)
(* dilation of the read of the bottom view, so raw and central prices of     *)
(* reads are convex in the scale, baselines are homogeneous and the mask     *)
(* cost is convex on the nonnegative scales; by interpolation and            *)
(* shrinking, reading costs at least the baseline in any context             *)
(* (RH_COLD_PRICE_LE_COST_READ_AUX), so mask costs are nonnegative.          *)
(*                                                                           *)
(*   rh_scale_sites s r                the site sets of s scaled by r        *)
(*   RH_VIEW_SUP_READ, RH_PRICE_MASK_COST_EQ_ZERO, RH_SCALE_SITES_ONE,       *)
(*   RH_EQ_ZERO_OF_MEM_SCALE, RH_VIEW_READ_SCALE_SITES_BOT,                  *)
(*   RH_VIEW_READ_SCALE_SITES, RH_PRICE_CONVEX_ON_COST_READ,                 *)
(*   RH_PRICE_CONVEX_ON_CENTER_READ, RH_COLD_PRICE_BASELINE_IMAGE_SMUL,      *)
(*   RH_COLD_PRICE_CONVEX_ON_MASK_COST, RH_COLD_PRICE_LE_COST_READ_AUX,      *)
(*   RH_COLD_PRICE_MASK_COST_NONNEG                                          *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_mask_cost.ml and                     *)
(* RH/rh_label_convexity.ml).                                                *)
(* - A plane price is rh_plane_price k v P, a cold price rh_cold_price k P.  *)
(*   Typing hypotheses as in RH/rh_label_mask_cost.ml.                       *)
(* - rh_scale_sites s r i is IMAGE (\z. r % z) (s i); the dilation of a      *)
(*   view V is rh_view_map V (\z. r % z). The bottom view is rh_view_bot D   *)
(*   for any carrier D (RH_VIEW_READ_SCALE_SITES_BOT), D the carrier of V    *)
(*   in RH_VIEW_READ_SCALE_SITES.                                            *)
(* - RH_VIEW_SUP_READ: W has any carrier (both sides live on the shares of   *)
(*   the intersection); the pullback of W to the shares is                   *)
(*   rh_view_comap (rh_shares J g (rh_view_carrier V) x) W rh_shares_base.   *)
(* - Convexity of functions of r, on all reals and on the nonnegative        *)
(*   reals, is real_convex_on (:real) and real_convex_on {r | &0 <= r}.      *)
(* - Lemmas for RH_COLD_PRICE_LE_COST_READ_AUX:                              *)
(*   RH_LABEL_MASK_CONVEXITY_AT_ZERO, _READ_NE_BOT, _SECANT and _SHRINK.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_label_mask_cost.ml";;
needs "RH/rh_label_convexity.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Adding copies to the base before reading.                                 *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_MASK_CONVEXITY_SHARES_INTER = prove
 (`!(J:B->bool) (g:idx group) E F (x:idx->idx) z.
        z IN rh_shares J g (E INTER F) x <=>
        z IN rh_shares J g E x /\ rh_shares_base z IN F`,
  MAP_EVERY X_GEN_TAC [`J:B->bool`; `g:idx group`; `E:idx->bool`;
                       `Fs:idx->bool`; `x:idx->idx`; `z:idx`] THEN
  REWRITE_TAC[rh_shares; IN_ELIM_THM; IN_INTER; rh_shares_base] THEN
  SMT_TAC[TR_BASIC_IXPAIR]);;

let RH_VIEW_SUP_READ = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (W:(real^2)view)
    (x:idx->idx) (s:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_view_read J g (rh_view_sup V W) x s =
            rh_view_sup (rh_view_read J g V x s)
              (rh_view_comap (rh_shares J g (rh_view_carrier V) x) W
                 rh_shares_base)`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_READ; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP;
    RH_LABEL_MASK_CONVEXITY_SHARES_INTER; RH_VIEW_REL_IN]);;

let RH_PRICE_MASK_COST_EQ_ZERO = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool).
        rh_plane_price k v P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        rh_view_shared J g V x s
        ==> rh_price_mask_cost k P J g V x s = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_view_shared]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B->idx->idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_plane_price; RH_PRICE_FLEX_PRICE]; ALL_TAC] THEN
  ABBREV_TAC
   `U = rh_view_join (rh_view_carrier (V:(real^2)view)) (J:B->bool)
          (\i. rh_view_copies (rh_view_carrier V) ((s:B->real^2->bool) i)
                              ((u:B->idx->idx) i))` THEN
  SUBGOAL_THEN `rh_view_carrier (U:(real^2)view) = rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_SIMP_TAC[RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i t. i IN J /\ t IN (s:B->real^2->bool) i
                      ==> rh_view_has (U:(real^2)view) t ((u:B->idx->idx) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_center (k:A ring) P (rh_view_sup V (U:(real^2)view)) =
    rh_price_center k P V`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_SIMP_TAC[RH_PRICE_CENTER_SUP_JOIN_COPIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_center (k:A ring) P
      (rh_view_read (J:B->bool) (g:idx group) (rh_view_sup V (U:(real^2)view))
         (x:idx->idx) (s:B->real^2->bool)) =
    rh_price_center k P (rh_view_read J g V x s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_SUP_READ] THEN
    SUBGOAL_THEN
     `rh_view_comap (rh_shares (J:B->bool) (g:idx group)
         (rh_view_carrier (V:(real^2)view)) (x:idx->idx)) U rh_shares_base =
      rh_view_join (rh_shares J g (rh_view_carrier V) x) J
        (\i. rh_view_copies (rh_shares J g (rh_view_carrier V) x)
               ((s:B->real^2->bool) i)
               (\z. (u:B->idx->idx) i (rh_shares_base z)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "U" THEN ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_JOIN; RH_VIEW_REL_COMAP;
        RH_VIEW_REL_COPIES] THEN
      SMT_TAC[RH_LABEL_READ_SHARES_BASE_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                   `rh_view_read (J:B->bool) (g:idx group) (V:(real^2)view)
                      (x:idx->idx) (s:B->real^2->bool)`;
                   `J:B->bool`; `s:B->real^2->bool`;
                   `\i z. (u:B->idx->idx) i (rh_shares_base z)`]
      RH_PRICE_CENTER_SUP_JOIN_COPIES) THEN
    ASM_SIMP_TAC[RH_VIEW_REL_READ; RH_VIEW_READ_FINITE] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL_CENTER THEN ASM_SMT_TAC[RH_VIEW_REL_READ;
      RH_VIEW_LE_TRANS; RH_VIEW_COMAP_LE_READ; RH_VIEW_LE_CENTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_mask_cost (k:A ring) P (J:B->bool) (g:idx group)
      (rh_view_sup V (U:(real^2)view)) (x:idx->idx) (s:B->real^2->bool) = &0`
  MP_TAC THENL
   [MATCH_MP_TAC RH_PRICE_MASK_COST_EQ_ZERO_OF_HAS THEN
    MAP_EVERY EXISTS_TAC [`v:A->real`; `u:B->idx->idx`] THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_SUP; INTER_IDEMPOT] THEN
    ASM_SMT_TAC[RH_VIEW_HAS_CENTER; RH_VIEW_HAS_MONO; RH_VIEW_LE_SUP];
    ASM_REWRITE_TAC[rh_price_mask_cost]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling.                                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_scale_sites = new_definition
 `rh_scale_sites (s:B->real^2->bool) (r:real) =
    \i. IMAGE (\z. r % z) (s i)`;;

let RH_SCALE_SITES_ONE = prove
 (`!s:B->real^2->bool. rh_scale_sites s (&1) = s`,
  REWRITE_TAC[rh_scale_sites; FUN_EQ_THM; VECTOR_MUL_LID; IMAGE_ID]);;

let RH_EQ_ZERO_OF_MEM_SCALE = prove
 (`!(s:B->real^2->bool) i t.
        t IN rh_scale_sites s (&0) i ==> t = vec 0`,
  REWRITE_TAC[rh_scale_sites; IN_IMAGE; VECTOR_MUL_LZERO] THEN MESON_TAC[]);;

let RH_VIEW_READ_SCALE_SITES_BOT = prove
 (`!(J:B->bool) (g:idx group) D (x:idx->idx) (s:B->real^2->bool) r.
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_view_read J g (rh_view_bot D) x (rh_scale_sites s r) =
            rh_view_map (rh_view_read J g (rh_view_bot D) x s) (\z. r % z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_VIEW_EXT] THEN
  ASM_SMT_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_MAP; RH_VIEW_REL_BOT;
    RH_LABEL_READ_SHARES_BASE_IN; rh_scale_sites; IN_IMAGE; VECTOR_MUL_RZERO;
      FINITE_IMAGE]);;

let RH_VIEW_READ_SCALE_SITES = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) r.
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_view_read J g V x (rh_scale_sites s r) =
            rh_view_sup
              (rh_view_comap (rh_shares J g (rh_view_carrier V) x) V
                 rh_shares_base)
              (rh_view_map
                 (rh_view_read J g (rh_view_bot (rh_view_carrier V)) x s)
                 (\z. r % z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RH_VIEW_READ_SCALE_SITES_BOT] THEN
  ASM_SMT_TAC[rh_scale_sites; FINITE_IMAGE; RH_VIEW_EXT; RH_VIEW_REL_READ;
    RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_VIEW_REL_BOT; RH_VIEW_REL_IN]);;

let RH_PRICE_CONVEX_ON_COST_READ = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> (\r. rh_bot_unbot (&0)
                   (rh_price_cost k P (rh_view_read J g V x (rh_scale_sites s r))
                      (\z. TT (rh_shares_base z))))
            real_convex_on (:real)`,
  ASM_SIMP_TAC[RH_VIEW_READ_SCALE_SITES; RH_PRICE_CONVEX_ON_COST_SUP_SCALE;
    RH_VIEW_REL_COMAP; RH_SHARES_FINITE; FINITE_RESTRICT; IN_ELIM_THM]);;

let RH_PRICE_CONVEX_ON_CENTER_READ = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> (\r. rh_price_center k P
                   (rh_view_read J g V x (rh_scale_sites s r)))
            real_convex_on (:real)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!r i. i IN J ==> FINITE (rh_scale_sites (s:B->real^2->bool) r i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[rh_scale_sites; FINITE_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_price_center; RH_VIEW_CENTER_READ] THEN
  ASM_SMT_TAC[RH_PRICE_CONVEX_ON_COST_READ; RH_VIEW_REL_CENTER; RING_1]);;

let RH_COLD_PRICE_BASELINE_IMAGE_SMUL = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool) r.
        rh_cold_price k P /\ FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\ &0 <= r
        ==> rh_price_baseline k P J g (rh_scale_sites s r) =
            r * rh_price_baseline k P J g s`,
  ASM_SIMP_TAC[rh_price_baseline; RH_VIEW_READ_SCALE_SITES_BOT;
    RH_COLD_PRICE_CENTER_HOM; RH_VIEW_READ_FINITE; RH_VIEW_REL_BOT; FINITE_SING]);;

let RH_COLD_PRICE_CONVEX_ON_MASK_COST = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool).
        rh_cold_price k P /\ FINITE (rh_view_carrier V) /\
        FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> (\r. rh_price_mask_cost k P J g V x (rh_scale_sites s r))
            real_convex_on {r | &0 <= r}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
                 `P:plane_price`; `J:B->bool`;
                 `g:idx group`; `V:(real^2)view`; `x:idx->idx`;
                 `s:B->real^2->bool`] RH_PRICE_CONVEX_ON_CENTER_READ) THEN
  ASM_REWRITE_TAC[real_convex_on; IN_UNIV; IN_ELIM_THM] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`r:real`; `t:real`; `a:real`; `b:real`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
   [`r:real`; `t:real`; `a:real`; `b:real`]) THEN
  ASM_REWRITE_TAC[rh_price_mask_cost] THEN
  SUBGOAL_THEN `&0 <= a * r + b * t` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_BASELINE_IMAGE_SMUL] THEN
  UNDISCH_TAC `a + b = &1` THEN
  SPEC_TAC(`rh_price_center (k:A ring) P (V:(real^2)view)`, `c:real`) THEN
  SPEC_TAC(`rh_price_baseline (k:A ring) P (J:B->bool) (g:idx group)
              (s:B->real^2->bool)`, `d:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH `a + b = &1 ==> b = &1 - a`)) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Nonnegativity.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_MASK_CONVEXITY_LIMIT = prove
 (`!a b c. (!t. &0 < t /\ t <= &1 ==> a <= b + t * c) ==> a <= b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `t = min (&1) ((a - b) / (abs c + &1))` THEN
  SUBGOAL_THEN `&0 < t /\ t <= &1 /\ t * (abs c + &1) <= a - b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[REAL_NOT_LE] THEN
  SUBGOAL_THEN `t * c <= t * abs c` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_LABEL_MASK_CONVEXITY_AT_ZERO = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool).
        rh_cold_price k P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        rh_view_has V (vec 0) x
        ==> rh_price_cost k P (rh_view_read J g V x (rh_scale_sites s (&0)))
              (\z. TT (rh_shares_base z)) =
            rh_price_cost k P V TT`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `i:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
                 `P:plane_price`; `J:B->bool`;
                 `g:idx group`; `V:(real^2)view`; `TT:idx->A`; `x:idx->idx`;
                 `rh_scale_sites (s:B->real^2->bool) (&0)`; `i:B`]
    RH_PRICE_COST_READ_OF_HAS_SINGLE) THEN
  ASM_SMT_TAC[rh_scale_sites; FINITE_IMAGE; RH_EQ_ZERO_OF_MEM_SCALE;
    RH_COLD_PRICE_BASELINE_IMAGE_SMUL; REAL_LE_REFL; REAL_MUL_LZERO; RH_BOT_ADD_LID]);;

let RH_LABEL_MASK_CONVEXITY_SCALE_EQ_BOT = prove
 (`!(k:A ring) v (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool) r1 r2.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> (rh_price_cost k P (rh_view_read J g V x (rh_scale_sites s r1))
               (\z. TT (rh_shares_base z)) = NONE <=>
             rh_price_cost k P (rh_view_read J g V x (rh_scale_sites s r2))
               (\z. TT (rh_shares_base z)) = NONE)`,
  ASM_SIMP_TAC[RH_VIEW_READ_SCALE_SITES; RH_PRICE_COST_SUP_MAP_EQ_BOT;
    RH_VIEW_REL_COMAP; RH_SHARES_FINITE; FINITE_RESTRICT; IN_ELIM_THM]);;

let RH_LABEL_MASK_CONVEXITY_READ_NE_BOT = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool).
        rh_cold_price k P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        rh_view_has V (vec 0) x /\ ~(rh_price_cost k P V TT = NONE)
        ==> ~(rh_price_cost k P (rh_view_read J g V x s)
                (\z. TT (rh_shares_base z)) = NONE)`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`; `P:plane_price`;
                 `J:B->bool`; `g:idx group`; `V:(real^2)view`; `TT:idx->A`;
                 `x:idx->idx`; `s:B->real^2->bool`; `&1`; `&0`]
    RH_LABEL_MASK_CONVEXITY_SCALE_EQ_BOT) THEN
  ASM_SMT_TAC[RH_SCALE_SITES_ONE; RH_LABEL_MASK_CONVEXITY_AT_ZERO]);;

let RH_LABEL_MASK_CONVEXITY_SECANT = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool) i t.
        rh_cold_price k P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\ i IN J /\
        rh_view_has V (vec 0) x /\ ~(rh_price_cost k P V TT = NONE) /\
        &0 < t /\ t <= &1 /\
        (!z. z IN rh_scale_sites s t i ==> rh_view_has V z x)
        ==> rh_bot_unbot (&0) (rh_price_cost k P V TT) +
            rh_price_baseline k P J g s <=
            rh_bot_unbot (&0)
              (rh_price_cost k P (rh_view_read J g V x s)
                 (\z. TT (rh_shares_base z)))`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  SUBGOAL_THEN `~(J:B->bool = {})` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c:real` o MATCH_MP RH_LABEL_CONVEXITY_SOME) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
                 `P:plane_price`; `J:B->bool`;
                 `g:idx group`; `V:(real^2)view`; `TT:idx->A`; `x:idx->idx`;
                 `s:B->real^2->bool`] RH_PRICE_CONVEX_ON_COST_READ) THEN
  ASM_REWRITE_TAC[real_convex_on; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL [`&0`; `&1`; `&1 - t`; `t:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_LID; REAL_MUL_RID; RH_SCALE_SITES_ONE;
    RH_LABEL_MASK_CONVEXITY_AT_ZERO] THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
                 `P:plane_price`; `J:B->bool`;
                 `g:idx group`; `V:(real^2)view`; `TT:idx->A`; `x:idx->idx`;
                 `rh_scale_sites (s:B->real^2->bool) t`; `i:B`]
    RH_PRICE_COST_READ_OF_HAS_SINGLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[rh_scale_sites; FINITE_IMAGE]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_BASELINE_IMAGE_SMUL; REAL_LT_IMP_LE; RH_BOT_ADD;
    rh_bot_unbot] THEN
  SPEC_TAC(`rh_price_baseline (k:A ring) P (J:B->bool) (g:idx group)
              (s:B->real^2->bool)`, `b:real`) THEN
  SPEC_TAC(`rh_bot_unbot (&0)
              (rh_price_cost (k:A ring) P
                 (rh_view_read (J:B->bool) (g:idx group) (V:(real^2)view)
                    (x:idx->idx) (s:B->real^2->bool))
                 (\z. (TT:idx->A) (rh_shares_base z)))`, `e:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `t * (c + b) <= t * e` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

let RH_LABEL_MASK_CONVEXITY_SHRINK = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (W:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool).
        rh_cold_price k P /\ FINITE (rh_view_carrier W) /\
        (!y. y IN rh_view_carrier W ==> TT y IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier W ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        rh_view_has W (vec 0) x /\ ~(rh_price_cost k P W TT = NONE)
        ==> rh_bot_unbot (&0) (rh_price_cost k P W TT) +
            rh_price_baseline k P J g s <=
            rh_bot_unbot (&0)
              (rh_price_cost k P (rh_view_read J g W x s)
                 (\z. TT (rh_shares_base z)))`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `i:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC
   `C = rh_view_copies (rh_view_carrier (W:(real^2)view))
          ((s:B->real^2->bool) i) (x:idx->idx)` THEN
  ABBREV_TAC
   `D = rh_shares (J:B->bool) (g:idx group)
          (rh_view_carrier (W:(real^2)view)) (x:idx->idx)` THEN
  SUBGOAL_THEN
   `!t. rh_view_read (J:B->bool) (g:idx group)
          (rh_view_sup (W:(real^2)view)
             (rh_view_copies (rh_view_carrier W)
                (rh_scale_sites (s:B->real^2->bool) t i) (x:idx->idx))) x s =
        rh_view_sup (rh_view_read J g W x s)
          (rh_view_map (rh_view_comap D C rh_shares_base) (\z. t % z))`
  (LABEL_TAC "rid") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RH_VIEW_SUP_READ] THEN AP_TERM_TAC THEN
    EXPAND_TAC "C" THEN ASM_SIMP_TAC[GSYM RH_VIEW_COMAP_MAP; RH_VIEW_MAP_COPIES;
      rh_scale_sites];
    ALL_TAC] THEN
  ABBREV_TAC
   `Fn = \t. rh_bot_unbot (&0)
               (rh_price_cost (k:A ring) P
                  (rh_view_sup (rh_view_read (J:B->bool) (g:idx group)
                                  (W:(real^2)view) (x:idx->idx)
                                  (s:B->real^2->bool))
                     (rh_view_map (rh_view_comap D C rh_shares_base)
                        (\z. t % z)))
                  (\z. (TT:idx->A) (rh_shares_base z)))` THEN
  SUBGOAL_THEN `(Fn:real->real) real_convex_on (:real)` ASSUME_TAC THENL
   [EXPAND_TAC "Fn" THEN MATCH_MP_TAC RH_PRICE_CONVEX_ON_COST_SUP_SCALE THEN
    EXISTS_TAC `rh_triv_av (k:A ring)` THEN
    ASM_SMT_TAC[RH_VIEW_READ_FINITE; RH_VIEW_REL_READ; RH_LABEL_READ_SHARES_BASE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bot_unbot (&0)
      (rh_price_cost (k:A ring) P
         (rh_view_read (J:B->bool) (g:idx group) (W:(real^2)view)
            (x:idx->idx) (s:B->real^2->bool))
         (\z. (TT:idx->A) (rh_shares_base z))) = Fn (&0)`
  SUBST1_TAC THENL
   [EXPAND_TAC "Fn" THEN
    USE_THEN "rid" (fun th -> REWRITE_TAC[GSYM(SPEC `&0` th)]) THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RH_LABEL_CONVEXITY_SUP_ABSORB THEN
    ASM_SIMP_TAC[RH_VIEW_COPIES_LE_IFF; SUBSET_REFL; rh_scale_sites; FINITE_IMAGE;
      FORALL_IN_IMAGE; VECTOR_MUL_LZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_LABEL_MASK_CONVEXITY_LIMIT THEN
  EXISTS_TAC `(Fn:real->real) (&1) - Fn (&0)` THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(Fn:real->real) t` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `&1`; `&1 - t`; `t:real`] o
      REWRITE_RULE[real_convex_on; IN_UNIV]) THEN
    ASM_SMT_TAC[]] THEN
  ABBREV_TAC
   `Vt = rh_view_sup (W:(real^2)view)
           (rh_view_copies (rh_view_carrier W)
              (rh_scale_sites (s:B->real^2->bool) t i) (x:idx->idx))` THEN
  SUBGOAL_THEN `rh_view_carrier (Vt:(real^2)view) = rh_view_carrier W /\
                rh_view_le W Vt`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Vt" THEN
    ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES; rh_scale_sites;
                 FINITE_IMAGE; INTER_IDEMPOT; RH_VIEW_LE_SUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bot_le (rh_price_cost (k:A ring) P (W:(real^2)view) TT)
              (rh_price_cost k P (Vt:(real^2)view) TT)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_COST_MONO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `cw:real` o MATCH_MP RH_LABEL_CONVEXITY_SOME) THEN
  SUBGOAL_THEN `~(rh_price_cost (k:A ring) P (Vt:(real^2)view) TT = NONE)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOT_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `cv:real` o MATCH_MP RH_LABEL_CONVEXITY_SOME) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `J:B->bool`; `g:idx group`; `Vt:(real^2)view`; `TT:idx->A`;
                 `x:idx->idx`; `s:B->real^2->bool`; `i:B`; `t:real`]
    RH_LABEL_MASK_CONVEXITY_SECANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_VIEW_HAS_MONO];
      X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN EXPAND_TAC "Vt" THEN
      MATCH_MP_TAC RH_VIEW_HAS_MONO THEN
      EXISTS_TAC `rh_view_copies (rh_view_carrier (W:(real^2)view))
                    (rh_scale_sites (s:B->real^2->bool) t i) (x:idx->idx)` THEN
      ASM_SIMP_TAC[RH_VIEW_HAS_COPIES; RH_VIEW_LE_SUP; rh_scale_sites; FINITE_IMAGE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_bot_unbot; RH_BOT_LE]);;

let RH_COLD_PRICE_LE_COST_READ_AUX = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (s:B->real^2->bool).
        rh_cold_price k P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_bot_le
              (rh_bot_add (rh_price_cost k P V TT)
                 (SOME(rh_price_baseline k P J g s)))
              (rh_price_cost k P (rh_view_read J g V x s)
                 (\z. TT (rh_shares_base z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ABBREV_TAC `W = rh_view_sup (V:(real^2)view)
                    (rh_view_copy (rh_view_carrier V) (vec 0:real^2) (x:idx->idx))` THEN
  SUBGOAL_THEN `rh_view_carrier (W:(real^2)view) = rh_view_carrier V /\
                rh_view_le V W /\ rh_view_has W (vec 0) (x:idx->idx)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; RH_VIEW_LE_SUP;
      RH_VIEW_HAS_MONO; RH_VIEW_HAS_COPY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_read (J:B->bool) (g:idx group) (W:(real^2)view) (x:idx->idx)
      (s:B->real^2->bool) = rh_view_read J g V x s`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[RH_VIEW_SUP_READ] THEN
    ASM_SMT_TAC[RH_LABEL_CONVEXITY_SUP_ABSORB; RH_VIEW_COMAP_COPY;
      RH_LABEL_READ_SHARES_BASE_IN; RH_VIEW_COPY_LE_IFF; RH_VIEW_REL_READ; rh_view_has;
        RH_SHARES_SUM_PART; GROUP_SUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bot_le (rh_price_cost (k:A ring) P (V:(real^2)view) TT)
              (rh_price_cost k P (W:(real^2)view) TT)`
  (LABEL_TAC "le") THENL
   [ASM_SIMP_TAC[RH_PRICE_COST_MONO];
    ALL_TAC] THEN
  ASM_CASES_TAC `rh_price_cost (k:A ring) P (W:(real^2)view) TT = NONE` THENL
   [SUBGOAL_THEN `rh_price_cost (k:A ring) P (V:(real^2)view) TT = NONE`
      (fun th -> REWRITE_TAC[th; RH_BOT_ADD; RH_BOT_LE]) THEN
    REMOVE_THEN "le" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`rh_price_cost (k:A ring) P (V:(real^2)view) TT`, `z:real option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[RH_BOT_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `J:B->bool`; `g:idx group`; `W:(real^2)view`; `TT:idx->A`;
                 `x:idx->idx`; `s:B->real^2->bool`]
    RH_LABEL_MASK_CONVEXITY_READ_NE_BOT) THEN
  MP_TAC(SPEC_ALL RH_LABEL_MASK_CONVEXITY_SHRINK) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `cw:real` o MATCH_MP RH_LABEL_CONVEXITY_SOME) THEN
  ASM_REWRITE_TAC[rh_bot_unbot] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `e:real` o MATCH_MP RH_LABEL_CONVEXITY_SOME) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) = false &&
     can (find_term ((=) `rh_bot_unbot`)) (concl th))) THEN
  ASM_REWRITE_TAC[rh_bot_unbot] THEN DISCH_TAC THEN
  REMOVE_THEN "le" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`rh_price_cost (k:A ring) P (V:(real^2)view) TT`, `z:real option`) THEN
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[RH_BOT_LE; RH_BOT_ADD] THEN
  ASM_REAL_ARITH_TAC);;

let RH_COLD_PRICE_MASK_COST_NONNEG = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> &0 <= rh_price_mask_cost k P J g V x s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  REWRITE_TAC[rh_price_mask_cost; REAL_ARITH `&0 <= (a - b) - c <=> b + c <= a`] THEN
  ONCE_REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 RH_BOT_LE))] THEN
  ASM_SIMP_TAC[GSYM(CONJUNCT2(CONJUNCT2 RH_BOT_ADD)); RH_PRICE_COE_CENTER;
    RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY; RH_VIEW_CENTER_READ;
    RH_COLD_PRICE_LE_COST_READ_AUX; RH_VIEW_REL_CENTER; RING_1]);;
