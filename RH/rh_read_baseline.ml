(* ========================================================================= *)
(* Fresh cost equals profile value (the baseline formula). Grouping the      *)
(* shares of an available decomposition onto smaller cells keeps it          *)
(* available; hence grouping shares and decreasing cells cannot increase the *)
(* mask cost, which is invariant under surjective reindexing of the family;  *)
(* by a length induction (adjoining a cell, the common-addition argument     *)
(* and subadditivity in placement) the fresh cost of a mask is the value of  *)
(* its profile.                                                              *)
(*                                                                           *)
(*   RH_VIEW_SHARED_GROUP              grouping keeps a decomposition        *)
(*                                     available                             *)
(*   RH_COLD_PRICE_MASK_COST_GROUP     it cannot increase the mask cost      *)
(*   RH_COLD_PRICE_MASK_COST_COMP      the mask cost under reindexing        *)
(*   RH_COLD_PRICE_FRESH_COST_EQ_VALUE the baseline formula                  *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_read_fresh_cost.ml and                     *)
(* RH/rh_label_mask_convexity.ml).                                           *)
(* - The index sets of the families are finite sets J:B->bool, K:C->bool of  *)
(*   any types (not empty where a theorem needs it) with finite site sets;   *)
(*   that the cells of s are smaller is stated on the index sets: for every  *)
(*   j IN K some i IN J with                                                 *)
(*   rh_profile_le (rh_profile_span (s i)) (rh_profile_span (t j)); the      *)
(*   family s reindexed along a surjective f is \j. s (f j) with             *)
(*   IMAGE f K = J.                                                          *)
(* - The cold price is rh_cold_price k P; the alphabet is an abelian idx     *)
(*   group g with finite carrier; the value is                               *)
(*   rh_read_value (group_carrier g). Typing hypotheses as in                *)
(*   RH/rh_read_finite_read.ml.                                              *)
(* - The lemmas of the length induction have the prefix RH_READ_BASELINE_    *)
(*   (_EQ_OF_MIN, _SPAN_SHIFT, _MASK_SHIFT, _SHIFT_LE, _FRESH_SHIFT_GE,      *)
(*   _MASK_CONS, _LE_FRESH_CONS, _FRESH_CONS_LE_CONVEX, _FRESH_CONS); the    *)
(*   induction is on CARD J, with reindexing                                 *)
(*   (RH_COLD_PRICE_MASK_COST_COMP).                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_label_cell.ml";;
needs "RH/rh_label_mask_convexity.ml";;
needs "RH/rh_read_fresh_cost.ml";;
needs "RH/rh_read_representation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_READ_BASELINE_GROUP_SUM_FIBERS = prove
 (`!(g:A group) (J:B->bool) (K:C->bool) (kk:C->B) (f:C->A).
        abelian_group g /\ FINITE J /\ FINITE K /\
        (!j. j IN K ==> kk j IN J /\ f j IN group_carrier g)
        ==> group_sum g J (\i. group_sum g {j | j IN K /\ kk j = i} f) =
            group_sum g K f`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SUM_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{i,j | i IN J /\ j IN {j | j IN K /\ (kk:C->B) j = i}} =
    IMAGE (\j. kk j,j) K`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_IMAGE; PAIR_EQ; o_DEF; ETA_AX]);;

let RH_VIEW_SHARED_GROUP = prove
 (`!(J:B->bool) (K:C->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (t:C->real^2->bool).
        abelian_group g /\ FINITE J /\ FINITE K /\
        (!i. i IN J ==> FINITE (s i)) /\ (!j. j IN K ==> FINITE (t j)) /\
        rh_view_shared K g V x t /\
        (!j. j IN K
             ==> ?i. i IN J /\
                     rh_profile_le (rh_profile_span (s i))
                                   (rh_profile_span (t j)))
        ==> rh_view_shared J g V x s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
    [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:C->B` (LABEL_TAC "kk")) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_view_shared]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C->idx->idx` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[rh_view_shared] THEN
  EXISTS_TAC `\i e. group_sum (g:idx group)
                     {j | j IN K /\ (kk:C->B) j = i}
                     (\j. (u:C->idx->idx) j e)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_SUM];
    ASM_SMT_TAC[RH_READ_BASELINE_GROUP_SUM_FIBERS];
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[rh_view_holds_on] THEN
    X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`rh_view_center (V:(real^2)view)`; `a:real^2`;
      `{j | j IN K /\ (kk:C->B) j = i}`; `u:C->idx->idx`;
      `\e. group_sum (g:idx group) {j | j IN K /\ (kk:C->B) j = i}
             (\j. (u:C->idx->idx) j e)`] RH_VIEW_HOLDS_PI) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; RH_VIEW_REL_CENTER] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `rh_view_holds_on (rh_view_center (V:(real^2)view))
          (rh_cell_hull ((t:C->real^2->bool) j)) ((u:C->idx->idx) j)`
      MP_TAC THENL [ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_HULL_IFF]; ALL_TAC] THEN
      REWRITE_TAC[rh_view_holds_on] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "kk" (MP_TAC o SPEC `j:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `rh_cell_hull ((s:B->real^2->bool) ((kk:C->B) j)) SUBSET
        rh_cell_hull ((t:C->real^2->bool) j)`
      MP_TAC THENL
       [ASM_SMT_TAC[RH_PROFILE_SPAN_LE_SPAN]; ALL_TAC] THEN
      ASM_SMT_TAC[RH_CELL_MEM_HULL];
      ASM_SMT_TAC[GROUP_SUM_EQ]]]);;

let RH_COLD_PRICE_MASK_COST_GROUP = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (K:C->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j)) /\
        (!j. j IN K
             ==> ?i. i IN J /\
                     rh_profile_le (rh_profile_span (s i))
                                   (rh_profile_span (t j)))
        ==> rh_price_mask_cost k P J g V x s <=
            rh_price_mask_cost k P K g V x t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
                 `P:plane_price`; `J:B->bool`;
                 `K:C->bool`; `g:idx group`; `g:idx group`; `V:(real^2)view`;
                 `x:idx->idx`; `x:idx->idx`; `s:B->real^2->bool`;
                 `t:C->real^2->bool`] RH_PRICE_MASK_COST_SWAP) THEN
  ASM_SMT_TAC[RH_PRICE_MASK_COST_EQ_ZERO; RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY;
    RH_VIEW_REL_READ; RH_LABEL_READ_SHARES_BASE_IN; RH_VIEW_SHARED_GROUP; RH_VIEW_SHARED_READ;
    RH_COLD_PRICE_MASK_COST_NONNEG]);;

let RH_COLD_PRICE_MASK_COST_COMP = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (K:C->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (f:C->B).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE K /\ ~(K = {}) /\ IMAGE f K = J /\
        (!i. i IN J ==> FINITE (s i))
        ==> rh_price_mask_cost k P K g V x (\j. s (f j)) =
            rh_price_mask_cost k P J g V x s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THEN
  MATCH_MP_TAC RH_COLD_PRICE_MASK_COST_GROUP THEN
  ASM_SIMP_TAC[rh_profile_le] THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[FINITE_IMAGE; FUN_IN_IMAGE];
    ASM_SMT_TAC[FINITE_IMAGE; FUN_IN_IMAGE]]);;

let RH_READ_BASELINE_EQ_OF_MIN = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool) i.
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ (!j. j IN J ==> FINITE (s j)) /\ i IN J /\
        (!j. j IN J
             ==> rh_profile_le (rh_profile_span (s i)) (rh_profile_span (s j)))
        ==> rh_cold_price_fresh_cost k P J g s =
            rh_read_value (group_carrier g) (rh_profile_span (s i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `i:B`; `g:idx group`; `(s:B->real^2->bool) i`]
    RH_COLD_PRICE_FRESH_COST_SINGLE) THEN
  ASM_SMT_TAC[GROUP_ID; rh_cold_price_fresh_cost; REAL_LE_ANTISYM;
    RH_COLD_PRICE_MASK_COST_GROUP; RH_VIEW_REL_BOT; FINITE_SING]);;

let RH_READ_BASELINE_MASK_SING = prove
 (`!(a:B) (s:B->real^2->bool).
        rh_profile_mask {a} s = rh_profile_span (s a)`,
  ASM_SMT_TAC[RH_PROFILE_EXT; rh_profile_mask; RH_PROFILE_FINSET_INF_APPLY; FINITE_SING;
    IMAGE_CLAUSES; INF_SING]);;

let RH_READ_BASELINE_MASK_CONS = prove
 (`!(a:B) (K:C->bool) (x:real^2->bool) (t:C->real^2->bool).
        FINITE K /\ ~(K = {})
        ==> rh_profile_mask (IMAGE INL {a} UNION IMAGE INR K)
              (rh_read_sum_elim (\i. x) t) =
            rh_profile_inf (rh_profile_span x) (rh_profile_mask K t)`,
  SIMP_TAC[RH_PROFILE_MASK_SUM_ELIM; FINITE_SING; NOT_INSERT_EMPTY;
           RH_READ_BASELINE_MASK_SING]);;

let RH_READ_BASELINE_SHIFT_FINITE = prove
 (`!x z:real^2->bool.
        FINITE x /\ FINITE z
        ==> FINITE {u + v | u IN vec 0 INSERT x /\ v IN vec 0 INSERT z}`,
  ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FINITE_INSERT]);;

let RH_READ_BASELINE_SPAN_SHIFT = prove
 (`!x z:real^2->bool.
        FINITE x /\ FINITE z
        ==> rh_profile_span {u + v | u IN vec 0 INSERT x /\ v IN vec 0 INSERT z} =
            rh_profile_add (rh_profile_span x) (rh_profile_span z)`,
  ASM_SIMP_TAC[RH_PROFILE_SPAN_ADD; FINITE_INSERT; IN_INSERT; RH_PROFILE_SPAN_INSERT_ZERO]);;

let RH_READ_BASELINE_MASK_SHIFT = prove
 (`!(J:B->bool) (s:B->real^2->bool) (z:real^2->bool).
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\ FINITE z
        ==> rh_profile_mask J
              (\i. {u + v | u IN vec 0 INSERT s i /\ v IN vec 0 INSERT z}) =
            rh_profile_add (rh_profile_mask J s) (rh_profile_span z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PROFILE_EXT THEN
  X_GEN_TAC `a:real^2` THEN REWRITE_TAC[RH_PROFILE_ADD_APPLY] THEN
  MP_TAC(ISPECL
   [`J:B->bool`; `s:B->real^2->bool`;
    `\i. {u + v | u IN vec 0 INSERT (s:B->real^2->bool) i /\
                  v IN vec 0 INSERT (z:real^2->bool)}`;
    `a:real^2`;
    `\r. r + rh_profile_fun (rh_profile_span (z:real^2->bool)) a`]
   RH_PROFILE_MASK_TRANSFORM_APPLY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RH_READ_BASELINE_SPAN_SHIFT; RH_PROFILE_ADD_APPLY] THEN
  REAL_ARITH_TAC);;

let RH_READ_BASELINE_MOVE = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (pairs:B->(real^2#real^2)->bool) (f:real^2#real^2->real^2)
    (t:B->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (pairs i)) /\
        (!i. i IN J ==> FINITE (t i)) /\
        (!r i. ~(r = vec 0) /\ i IN J
               ==> (r IN IMAGE f (pairs i) <=> r IN t i))
        ==> rh_price_baseline k P J g t =
            rh_price_center k P
              (rh_view_map
                 (rh_view_join (rh_shares J g {ixunit} (\e. group_id g)) J
                    (\i. rh_view_copies
                           (rh_shares J g {ixunit} (\e. group_id g))
                           (pairs i) (\w. rh_shares_part J w i)))
                 f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ABBREV_TAC `S0 = rh_shares (J:B->bool) (g:idx group) {ixunit} (\e:idx. group_id g)` THEN
  SUBGOAL_THEN
   `FINITE (S0:idx->bool) /\ (!w. w IN S0 ==> rh_shares_base w IN {ixunit})`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_SHARES_FINITE; FINITE_SING; RH_LABEL_READ_SHARES_BASE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_carrier
      (rh_view_join S0 J
         (\i. rh_view_copies S0 ((pairs:B->(real^2#real^2)->bool) i)
                (\w. rh_shares_part J w i))) = S0 /\
    (!q a b. rh_view_rel
               (rh_view_join S0 J
                  (\i. rh_view_copies S0 (pairs i) (\w. rh_shares_part J w i)))
               q a b <=>
             a IN S0 /\ b IN S0 /\
             (!i. i IN J /\ q IN pairs i
                  ==> rh_shares_part J a i = rh_shares_part J b i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_price_baseline] THEN MATCH_MP_TAC RH_PRICE_CENTER_CONGR THEN
  MAP_EVERY EXISTS_TAC [`rh_triv_av (k:A ring)`; `\x:idx. x`] THEN
  ASM_SIMP_TAC[RH_VIEW_REL_MAP; IMAGE_ID; RH_VIEW_REL_READ; RH_VIEW_REL_BOT] THEN
  MATCH_MP_TAC RH_VIEW_CENTER_EXT THEN
  MAP_EVERY X_GEN_TAC [`r:real^2`; `a:idx`; `b:idx`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_REL_COMAP; RH_VIEW_REL_MAP; RH_VIEW_REL_READ; RH_VIEW_REL_BOT] THEN
  ASM_SMT_TAC[IN_IMAGE]);;

let RH_READ_BASELINE_SHIFT_LE = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool) (z:real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\ FINITE z
        ==> rh_price_baseline k P J g
              (\i. {u + v | u IN vec 0 INSERT s i /\ v IN vec 0 INSERT z}) <=
            rh_price_baseline k P J g s + rh_price_baseline k P J g (\i. z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`; `J:B->bool`; `g:idx group`;
    `\i. (vec 0 INSERT (s:B->real^2->bool) i) CROSS
         (vec 0 INSERT (z:real^2->bool))`] RH_READ_BASELINE_MOVE) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_INSERT] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`FST:real^2#real^2->real^2`; `s:B->real^2->bool`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IMAGE_FST_CROSS; NOT_INSERT_EMPTY; IN_INSERT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`SND:real^2#real^2->real^2`; `\i:B. (z:real^2->bool)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IMAGE_SND_CROSS; NOT_INSERT_EMPTY; IN_INSERT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\q:real^2#real^2. FST q + SND q`;
    `\i. {u + v | u IN vec 0 INSERT (s:B->real^2->bool) i /\
                  v IN vec 0 INSERT (z:real^2->bool)}`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_READ_BASELINE_SHIFT_FINITE; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
      IN_ELIM_THM] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_CENTER_MAP_ADD_LE; RH_VIEW_REL_JOIN; FINITE_RESTRICT;
    RH_SHARES_FINITE; FINITE_SING]);;

let RH_READ_BASELINE_FRESH_SHIFT_GE = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool) (z:real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\ FINITE z
        ==> rh_cold_price_fresh_cost k P J g s +
            rh_read_value (group_carrier g) (rh_profile_span z) <=
            rh_cold_price_fresh_cost k P J g
              (\i. {u + v | u IN vec 0 INSERT s i /\ v IN vec 0 INSERT z})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `i0:B` o GEN_REWRITE_RULE I
    [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `J:B->bool`; `g:idx group`; `\i:B. (z:real^2->bool)`;
                 `i0:B`] RH_READ_BASELINE_EQ_OF_MIN) THEN
  ASM_SIMP_TAC[rh_profile_le; REAL_LE_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_FRESH_COST_EQ; RH_READ_BASELINE_SHIFT_FINITE] THEN
  SUBGOAL_THEN
   `rh_read_total (group_carrier (g:idx group)) (J:B->bool)
      (\i. {u + v | u IN vec 0 INSERT (s:B->real^2->bool) i /\
                    v IN vec 0 INSERT (z:real^2->bool)}) =
    rh_read_total (group_carrier g) J s +
    rh_read_total (group_carrier g) J (\i. z)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_read_total; SUM_ADD; SUM_EQ; RH_READ_BASELINE_SPAN_SHIFT; RH_READ_VALUE_ADD];
    ASM_SMT_TAC[RH_READ_BASELINE_SHIFT_LE]]);;

let RH_READ_BASELINE_SUP_COMM = prove
 (`!f g:rh_profile. rh_profile_sup f g = rh_profile_sup g f`,
  ASM_SMT_TAC[RH_PROFILE_EXT; RH_PROFILE_SUP_APPLY]);;

let RH_READ_BASELINE_COPIES_UNION = prove
 (`!D (x:real^2->bool) y (f:idx->A).
        FINITE x /\ FINITE y
        ==> rh_view_sup (rh_view_copies D x f) (rh_view_copies D y f) =
            rh_view_copies D (x UNION y) f`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES; FINITE_UNION]);;

let RH_READ_BASELINE_LE_FRESH_CONS = prove
 (`!(k:A ring) (P:plane_price) (a:B) (K:C->bool)
    (g:idx group) (x:real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE x /\ FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j)) /\
        (!t'. (!j. j IN K ==> FINITE (t' j))
              ==> rh_cold_price_fresh_cost k P K g t' =
                  rh_read_value (group_carrier g) (rh_profile_mask K t'))
        ==> rh_read_value (group_carrier g)
              (rh_profile_mask (IMAGE INL {a} UNION IMAGE INR K)
                 (rh_read_sum_elim (\i. x) t)) <=
            rh_cold_price_fresh_cost k P (IMAGE INL {a} UNION IMAGE INR K) g
              (rh_read_sum_elim (\i. x) t)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPEC `g:idx group` GROUP_CARRIER_NONEMPTY) THEN
  SUBGOAL_THEN
   `rh_cold_price_fresh_cost (k:A ring) P (IMAGE INL {a:B} UNION IMAGE INR K)
      (g:idx group)
      (rh_read_sum_elim (\i. x) (\j. (t:C->real^2->bool) j UNION x)) =
    rh_read_value (group_carrier g) (rh_profile_span x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                   `IMAGE INL {a:B} UNION IMAGE INR (K:C->bool)`;
                   `g:idx group`;
                   `rh_read_sum_elim (\i:B. (x:real^2->bool))
                      (\j. (t:C->real^2->bool) j UNION x)`;
                   `INL (a:B):B+C`] RH_READ_BASELINE_EQ_OF_MIN) THEN
    REWRITE_TAC[rh_read_sum_elim] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_SING; FORALL_IN_UNION;
                 FORALL_IN_IMAGE; FORALL_IN_INSERT; NOT_IN_EMPTY;
                 rh_read_sum_elim; IN_UNION; IN_IMAGE; IN_SING] THEN
    ASM_SMT_TAC[RH_PROFILE_SPAN_MONO; FINITE_UNION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `a:B`; `K:C->bool`; `g:idx group`; `x:real^2->bool`;
                 `t:C->real^2->bool`] RH_COLD_PRICE_MASK_COST_COPIES) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `a:B`; `K:C->bool`; `g:idx group`; `x:real^2->bool`;
                 `\j. (t:C->real^2->bool) j UNION x`]
    RH_COLD_PRICE_MASK_COST_COPIES) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `K:C->bool`; `K:C->bool`; `g:idx group`;
                 `rh_view_copies (group_carrier (g:idx group)) x (\e:idx. e)
                    :(real^2)view`;
                 `\e:idx. e`; `t:C->real^2->bool`;
                 `\j. (t:C->real^2->bool) j UNION x`]
    RH_COLD_PRICE_MASK_COST_GROUP) THEN
  ASM_SIMP_TAC[FINITE_UNION; RH_VIEW_REL_COPIES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PROFILE_SPAN_MONO; FINITE_UNION];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPEC `t:C->real^2->bool` th) THEN
    MP_TAC(SPEC `\j. (t:C->real^2->bool) j UNION x` th)) THEN
  ASM_SIMP_TAC[RH_PROFILE_MASK_UNION_SPAN; RH_READ_BASELINE_MASK_CONS] THEN
  ASM_SMT_TAC[RH_READ_VALUE_MODULAR; RH_READ_BASELINE_SUP_COMM]);;

let RH_READ_BASELINE_FRESH_CONS_LE_CONVEX = prove
 (`!(k:A ring) (P:plane_price) (a:B) (K:C->bool)
    (g:idx group) (x:real^2->bool) (t:C->real^2->bool) (y:real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE x /\ FINITE y /\ FINITE K /\ ~(K = {}) /\
        (!j. j IN K ==> FINITE (t j)) /\
        (!t'. (!j. j IN K ==> FINITE (t' j))
              ==> rh_cold_price_fresh_cost k P K g t' =
                  rh_read_value (group_carrier g) (rh_profile_mask K t')) /\
        rh_profile_mask K t = rh_profile_span y
        ==> rh_cold_price_fresh_cost k P (IMAGE INL {a} UNION IMAGE INR K) g
              (rh_read_sum_elim (\i. x) t) <=
            rh_read_value (group_carrier g)
              (rh_profile_mask (IMAGE INL {a} UNION IMAGE INR K)
                 (rh_read_sum_elim (\i. x) t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ASSUME_TAC(ISPEC `g:idx group` GROUP_CARRIER_NONEMPTY) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `a:B`; `K:C->bool`; `g:idx group`; `x:real^2->bool`;
                 `t:C->real^2->bool`] RH_COLD_PRICE_MASK_COST_COPIES) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`; `P:plane_price`; `a:B`;
                 `g:idx group`;
                 `rh_view_copies (group_carrier (g:idx group)) x (\e:idx. e)
                    :(real^2)view`;
                 `\e:idx. e`; `y:real^2->bool`] RH_PRICE_MASK_COST_SINGLE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `{a:B}`; `K:C->bool`; `g:idx group`;
                 `rh_view_copies (group_carrier (g:idx group)) x (\e:idx. e)
                    :(real^2)view`;
                 `\e:idx. e`; `\i:B. (y:real^2->bool)`; `t:C->real^2->bool`]
    RH_COLD_PRICE_MASK_COST_GROUP) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_COPIES; FINITE_SING; NOT_INSERT_EMPTY; IN_SING;
               RH_READ_BASELINE_COPIES_UNION; RH_COLD_PRICE_CENTER_COPIES_VALUE;
               FINITE_UNION; RH_PROFILE_SPAN_UNION] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PROFILE_MASK_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_READ_BASELINE_MASK_CONS] THEN
  ASM_SMT_TAC[RH_READ_VALUE_MODULAR]);;

let RH_READ_BASELINE_FRESH_CONS = prove
 (`!(k:A ring) (P:plane_price) (a:B) (K:C->bool)
    (g:idx group) (x:real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE x /\ FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j)) /\
        (!t'. (!j. j IN K ==> FINITE (t' j))
              ==> rh_cold_price_fresh_cost k P K g t' =
                  rh_read_value (group_carrier g) (rh_profile_mask K t'))
        ==> rh_cold_price_fresh_cost k P (IMAGE INL {a} UNION IMAGE INR K) g
              (rh_read_sum_elim (\i. x) t) =
            rh_read_value (group_carrier g)
              (rh_profile_mask (IMAGE INL {a} UNION IMAGE INR K)
                 (rh_read_sum_elim (\i. x) t))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RH_READ_BASELINE_LE_FRESH_CONS THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPEC `rh_profile_mask (K:C->bool) (t:C->real^2->bool)`
    RH_PROFILE_EXISTS_ADD_SPAN) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real^2->bool` (X_CHOOSE_THEN `y:real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `FINITE (IMAGE INL {a:B} UNION IMAGE INR (K:C->bool)) /\
    ~(IMAGE INL {a:B} UNION IMAGE INR (K:C->bool) = {}) /\
    (!c. c IN IMAGE INL {a} UNION IMAGE INR K
         ==> FINITE (rh_read_sum_elim (\i:B. (x:real^2->bool))
                       (t:C->real^2->bool) c))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_SING; FORALL_IN_UNION; FORALL_IN_IMAGE;
      rh_read_sum_elim; EMPTY_UNION; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\c. {u + v | u IN vec 0 INSERT rh_read_sum_elim (\i:B. x) t c /\
                  v IN vec 0 INSERT z}) =
    rh_read_sum_elim
      (\i:B. {u + v | u IN vec 0 INSERT (x:real^2->bool) /\
                      v IN vec 0 INSERT (z:real^2->bool)})
      (\j. {u + v | u IN vec 0 INSERT (t:C->real^2->bool) j /\
                    v IN vec 0 INSERT z})`
  (LABEL_TAC "feq") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC sum_INDUCT THEN
    REWRITE_TAC[rh_read_sum_elim];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `IMAGE INL {a:B} UNION IMAGE INR (K:C->bool)`; `g:idx group`;
                 `rh_read_sum_elim (\i:B. (x:real^2->bool))
                    (t:C->real^2->bool)`;
                 `z:real^2->bool`] RH_READ_BASELINE_FRESH_SHIFT_GE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`IMAGE INL {a:B} UNION IMAGE INR (K:C->bool)`;
                 `rh_read_sum_elim (\i:B. (x:real^2->bool))
                    (t:C->real^2->bool)`;
                 `z:real^2->bool`] RH_READ_BASELINE_MASK_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`; `a:B`; `K:C->bool`; `g:idx group`;
                 `{u + v | u IN vec 0 INSERT (x:real^2->bool) /\
                           v IN vec 0 INSERT (z:real^2->bool)}`;
                 `\j. {u + v | u IN vec 0 INSERT (t:C->real^2->bool) j /\
                               v IN vec 0 INSERT (z:real^2->bool)}`;
                 `y:real^2->bool`] RH_READ_BASELINE_FRESH_CONS_LE_CONVEX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_READ_BASELINE_SHIFT_FINITE; RH_READ_BASELINE_MASK_SHIFT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_READ_VALUE_ADD]);;

let RH_READ_BASELINE_FRESH_NUM = prove
 (`!(k:A ring) (P:plane_price) (g:idx group).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g)
        ==> !n (J:num->bool) (s:num->real^2->bool).
              FINITE J /\ ~(J = {}) /\ CARD J = n /\
              (!i. i IN J ==> FINITE (s i))
              ==> rh_cold_price_fresh_cost k P J g s =
                  rh_read_value (group_carrier g) (rh_profile_mask J s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `i:num` o GEN_REWRITE_RULE I
    [GSYM MEMBER_NOT_EMPTY]) THEN
  ASM_CASES_TAC `(J:num->bool) DELETE i = {}` THENL
   [SUBGOAL_THEN `J = {i:num}` SUBST_ALL_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RH_READ_BASELINE_MASK_SING; RH_READ_BASELINE_EQ_OF_MIN; rh_profile_le];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t'. (!j. j IN (J:num->bool) DELETE i ==> FINITE (t' j))
         ==> rh_cold_price_fresh_cost (k:A ring) P (J DELETE i) g t' =
             rh_read_value (group_carrier g) (rh_profile_mask (J DELETE i) t')`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_DELETE; CARD_DELETE; CARD_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (rh_read_sum_elim (\a:num. i) (\j:num. j))
      (IMAGE INL {i} UNION IMAGE INR ((J:num->bool) DELETE i)) = J`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_UNION; GSYM IMAGE_o; o_DEF; rh_read_sum_elim; IMAGE_CLAUSES;
      IMAGE_ID] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`; `J:num->bool`;
                 `IMAGE INL {i:num} UNION IMAGE INR ((J:num->bool) DELETE i)`;
                 `g:idx group`;
                 `rh_view_bot (group_carrier (g:idx group)):(real^2)view`;
                 `\e:idx. e`; `s:num->real^2->bool`;
                 `rh_read_sum_elim (\a:num. i) (\j:num. j)`]
    RH_COLD_PRICE_MASK_COST_COMP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_BOT; FINITE_UNION; FINITE_IMAGE; FINITE_SING; FINITE_DELETE;
     IMAGE_EQ_EMPTY; GROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_cold_price_fresh_cost] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`J:num->bool`;
                 `IMAGE INL {i:num} UNION IMAGE INR ((J:num->bool) DELETE i)`;
                 `s:num->real^2->bool`;
                 `rh_read_sum_elim (\a:num. i) (\j:num. j)`]
    RH_PROFILE_MASK_COMP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_SING; FINITE_DELETE; EMPTY_UNION;
      IMAGE_EQ_EMPTY];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `(\c. (s:num->real^2->bool) (rh_read_sum_elim (\a:num. i) (\j:num. j) c)) =
    rh_read_sum_elim (\a:num. s i) s`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC sum_INDUCT THEN
    REWRITE_TAC[rh_read_sum_elim];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_READ_BASELINE_FRESH_CONS; FINITE_DELETE; IN_DELETE]);;

let RH_COLD_PRICE_FRESH_COST_EQ_VALUE = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_fresh_cost k P J g s =
            rh_read_value (group_carrier g) (rh_profile_mask J s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `J:B->bool` FINITE_INDEX_NUMBERS) THEN ASM_SMT_TAC[IMAGE_CLAUSES;
    RH_COLD_PRICE_MASK_COST_COMP; RH_VIEW_REL_BOT; GROUP_ID; rh_cold_price_fresh_cost;
    RH_PROFILE_MASK_COMP; RH_READ_BASELINE_FRESH_NUM; FUN_IN_IMAGE]);;
