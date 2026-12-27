(* ========================================================================= *)
(* The finite read law. The baseline formula (total diagonal value minus     *)
(* the value of the mask); enlarging the cells of a mask raises its mask     *)
(* cost by at most the value increment (reveal bounds, the width bill        *)
(* cancelled by the baseline); comparison of any two masks; the mask cost    *)
(* depends monotonically only on the mask profile, so the read cost of a     *)
(* mask profile is its mask cost; and the eleven price rules for finite      *)
(* reads hold (one theorem, the finite read law; no predicate names it).     *)
(* Its conjuncts stand as theorems too, for index sets of any type.          *)
(*                                                                           *)
(*   RH_COLD_PRICE_BASELINE_FORMULA, RH_COLD_PRICE_ENLARGE,                  *)
(*   RH_COLD_PRICE_COMPARE_MASKS, RH_COLD_PRICE_MASK_COST_LE,                *)
(*   RH_COLD_PRICE_EVAL_MASK      (lemmas, stated for the proof of           *)
(*                                 RH_FINITE_READ)                           *)
(*   RH_FINITE_READ               (the finite read law)                      *)
(*   RH_COLD_PRICE_BASELINE_EQ, _READ_COST_MASK, _READ_COST_NONNEG,          *)
(*   _READ_COST_ZERO, _READ_COST_SUB_LE, _CONVEX_ON_READ_COST,               *)
(*   _READ_COST_DIAG, _READ_COST_PROD_FST,                                   *)
(*   _READ_COST_SWAP, _LE_COST_READ                                          *)
(*                  (conjuncts of it as theorems, index sets of any type)    *)
(*   RH_COLD_PRICE_READ_COST_MONO, RH_COLD_PRICE_READ_COST_LE,               *)
(*   RH_COLD_PRICE_VALID_MONO       (monotonicity and the linear bound)      *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_read_finite_read.ml and                    *)
(* RH/rh_read_baseline.ml).                                                  *)
(* - The finite read law is RH_FINITE_READ: the conjunction of eleven laws   *)
(*   for cold prices over fields k:A ring, for every type A (the theorem is  *)
(*   polymorphic in A; the index sets of the laws are finite nonempty sets   *)
(*   J, K:num->bool). A proof takes a law as a conjunct of RH_FINITE_READ    *)
(*   or cites the theorem for it (index sets of any type; encoding notes in  *)
(*   RH/rh_read_finite_read.ml); no theorem has the law as a hypothesis.     *)
(* - In the lemmas the index sets are finite nonempty sets of any types;     *)
(*   the product of two index sets is J CROSS K (proof of                    *)
(*   RH_COLD_PRICE_COMPARE_MASKS); in RH_COLD_PRICE_ENLARGE s i SUBSET t i   *)
(*   is stated for i IN J. The value and the total are rh_read_value and     *)
(*   rh_read_total on group_carrier g. Typing hypotheses as in               *)
(*   RH/rh_read_finite_read.ml.                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_read_baseline.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_label_mask_convexity.ml";;
needs "RH/rh_label_reveal.ml";;
needs "RH/rh_read_certificates.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_COLD_PRICE_BASELINE_FORMULA = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_price_baseline k P J g s =
            rh_read_total (group_carrier g) J s -
            rh_read_value (group_carrier g) (rh_profile_mask J s)`,
  ASM_SMT_TAC[RH_COLD_PRICE_FRESH_COST_EQ_VALUE; RH_COLD_PRICE_FRESH_COST_EQ]);;

let RH_READ_COST_BOUNDS_READ_ENLARGE = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (t:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (t i) /\ s i SUBSET t i)
        ==> rh_view_read J g V x t =
            rh_view_sup (rh_view_read J g V x s)
              (rh_view_join (rh_shares J g (rh_view_carrier V) x) J
                 (\i. rh_view_copies (rh_shares J g (rh_view_carrier V) x)
                        (t i) (\a. rh_shares_part J a i)))`,
  ASM_SMT_TAC[FINITE_SUBSET; RH_VIEW_EXT; RH_VIEW_REL_READ; RH_VIEW_REL_SUP;
    RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES]);;

let RH_COLD_PRICE_ENLARGE = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (t:B->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\
        (!i. i IN J ==> FINITE (t i) /\ s i SUBSET t i)
        ==> rh_price_mask_cost k P J g V x t -
            rh_price_mask_cost k P J g V x s <=
            rh_read_value (group_carrier g) (rh_profile_mask J t) -
            rh_read_value (group_carrier g) (rh_profile_mask J s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  SUBGOAL_THEN `(!i. i IN J ==> FINITE ((s:B->real^2->bool) i)) /\
                (!i. i IN J ==> FINITE ((t:B->real^2->bool) i))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_price_mask_cost; RH_COLD_PRICE_BASELINE_FORMULA] THEN
  SUBGOAL_THEN
   `rh_price_center (k:A ring) P
      (rh_view_read (J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
         (t:B->real^2->bool)) <=
    rh_price_center k P (rh_view_read J g V x s) +
    (rh_read_total (group_carrier g) J t -
     rh_read_total (group_carrier g) J s)`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MP_TAC(SPEC_ALL RH_READ_COST_BOUNDS_READ_ENLARGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL RH_VIEW_REL_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
    `rh_view_read (J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
       (s:B->real^2->bool)`;
    `J:B->bool`; `\i a. rh_shares_part (J:B->bool) a i`;
    `\i:B. group_carrier (g:idx group)`;
    `\i. rh_cell_hull ((s:B->real^2->bool) i)`; `t:B->real^2->bool`]
   RH_PRICE_CENTER_REVEAL_MANY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_SHARES_FINITE; RH_SHARES_NONEMPTY; RH_CELL_HULL;
                 RH_VIEW_HOLDS_ON_HULL_IFF] THEN
    ASM_SMT_TAC[RH_SHARES_IN; rh_view_holds_on; RH_VIEW_HAS_HOLDS;
      RH_VIEW_HAS_CENTER; RH_VIEW_HAS_READ_PART];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
    (REAL_ARITH `a <= b ==> b <= c ==> a <= c`) th)) THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> a + x <= a + y`) THEN
  ASM_SMT_TAC[rh_read_total; SUM_SUB; SUM_EQ; RH_READ_VALUE_SPAN;
    RH_LABEL_REVEAL_HULL_UNION; SUBSET_UNION_ABSORPTION]);;

let RH_COLD_PRICE_COMPARE_MASKS = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (K:C->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_price_mask_cost k P J g V x s -
            rh_price_mask_cost k P K g V x t <=
            rh_read_value (group_carrier g)
              (rh_profile_sup (rh_profile_mask J s) (rh_profile_mask K t)) -
            rh_read_value (group_carrier g) (rh_profile_mask K t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `J:B->bool`; `(J:B->bool) CROSS (K:C->bool)`; `g:idx group`;
                 `V:(real^2)view`; `x:idx->idx`; `s:B->real^2->bool`;
                 `\p. (s:B->real^2->bool) (FST p) UNION (t:C->real^2->bool) (SND p)`]
    RH_COLD_PRICE_MASK_COST_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; CROSS_EQ_EMPTY; FORALL_PAIR_THM; IN_CROSS;
      FINITE_UNION] THEN
    ASM_SMT_TAC[RH_PROFILE_SPAN_MONO; FINITE_UNION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `(J:B->bool) CROSS (K:C->bool)`; `g:idx group`;
                 `V:(real^2)view`; `x:idx->idx`;
                 `\p:B#C. (t:C->real^2->bool) (SND p)`;
                 `\p. (s:B->real^2->bool) (FST p) UNION (t:C->real^2->bool) (SND p)`]
    RH_COLD_PRICE_ENLARGE) THEN
  ASM_SMT_TAC[RH_COLD_PRICE_MASK_COST_COMP; IMAGE_SND_CROSS; RH_PROFILE_MASK_COMP;
    RH_PROFILE_MASK_UNION; FINITE_CROSS; CROSS_EQ_EMPTY; IN_CROSS;
    FINITE_UNION]);;

let RH_COLD_PRICE_MASK_COST_LE = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (K:C->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j)) /\
        rh_profile_le (rh_profile_mask J s) (rh_profile_mask K t)
        ==> rh_price_mask_cost k P J g V x s <=
            rh_price_mask_cost k P K g V x t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_COLD_PRICE_COMPARE_MASKS) THEN
  ASM_SMT_TAC[RH_PROFILE_EXT; RH_PROFILE_SUP_APPLY; rh_profile_le]);;

let RH_COLD_PRICE_EVAL_MASK = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_read_cost k P g V x (rh_profile_mask J s) =
            rh_price_mask_cost k P J g V x s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{r | ?(J':num->bool) (s':num->real^2->bool).
            FINITE J' /\ ~(J' = {}) /\ (!i. i IN J' ==> FINITE (s' i)) /\
            rh_profile_mask J' s' = rh_profile_mask (J:B->bool) s /\
            rh_price_mask_cost (k:A ring) P J' (g:idx group) (V:(real^2)view)
              (x:idx->idx) s' = r} =
    {rh_price_mask_cost k P J g V x s}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `r:real` THEN
    EQ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_ANTISYM; RH_COLD_PRICE_MASK_COST_LE; rh_profile_le;
       REAL_LE_REFL];
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPEC `J:B->bool` FINITE_INDEX_NUMBERS) THEN
      ASM_SMT_TAC[IMAGE_CLAUSES; RH_PROFILE_MASK_COMP; RH_COLD_PRICE_MASK_COST_COMP;
        FUN_IN_IMAGE]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_cold_price_read_cost] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[NOT_INSERT_EMPTY; IN_SING; INF_SING; FORALL_UNWIND_THM2;
    REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The baseline law and the swap of two reads, for index sets of any type    *)
(* (the proof of the finite read law cites them).                            *)
(* ------------------------------------------------------------------------- *)

let RH_COLD_PRICE_BASELINE_EQ = prove
 (`!(k:A ring) P (g:idx group) (J:B->bool) (s:B->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_price_baseline k P J g s =
            lib_rlog (&(CARD (group_carrier g))) *
            (sum J (\i. rh_profile_mass (rh_profile_span (s i))) -
             rh_profile_mass (rh_profile_mask J s))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_COLD_PRICE_BASELINE_FORMULA] THEN
  REWRITE_TAC[rh_read_total; rh_read_value; SUM_LMUL] THEN REAL_ARITH_TAC);;

let RH_COLD_PRICE_READ_COST_SWAP = prove
 (`!(k:A ring) P (g:idx group) (h:idx group) (V:(real^2)view)
    (x:idx->idx) (y:idx->idx) (J:B->bool) (s:B->real^2->bool)
    (K:C->bool) (t:C->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        abelian_group h /\ FINITE (group_carrier h) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier h) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_cold_price_read_cost k P g V x (rh_profile_mask J s) +
            rh_cold_price_read_cost k P h (rh_view_read J g V x s)
              (\a. y (rh_shares_base a)) (rh_profile_mask K t) =
            rh_cold_price_read_cost k P h V y (rh_profile_mask K t) +
            rh_cold_price_read_cost k P g (rh_view_read K h V y t)
              (\a. x (rh_shares_base a)) (rh_profile_mask J s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o
    MATCH_MP RH_COLD_PRICE_PRICE) THEN
  SUBGOAL_THEN
   `(!e. e IN rh_view_carrier (rh_view_read (J:B->bool) (g:idx group)
                 (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool))
         ==> (y:idx->idx) (rh_shares_base e) IN group_carrier h) /\
    (!e. e IN rh_view_carrier (rh_view_read (K:C->bool) (h:idx group) V y
                 (t:C->real^2->bool))
         ==> x (rh_shares_base e) IN group_carrier g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_READ; RH_LABEL_READ_SHARES_BASE_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_EVAL_MASK; RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY;
    RH_PRICE_MASK_COST_SWAP]);;

(* ------------------------------------------------------------------------- *)
(* The finite read law.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_FINITE_READ = prove
 (`(!(k:A ring) P (g:idx group) (J:num->bool) (s:num->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_price_baseline k P J g s =
            lib_rlog (&(CARD (group_carrier g))) *
            (sum J (\i. rh_profile_mass (rh_profile_span (s i))) -
             rh_profile_mass (rh_profile_mask J s))) /\
    (!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx)
      (J:num->bool) (s:num->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_read_cost k P g V x (rh_profile_mask J s) =
            rh_price_mask_cost k P J g V x s) /\
    (!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> &0 <= rh_cold_price_read_cost k P g V x f) /\
    (!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> rh_cold_price_read_cost k P g V x rh_profile_zero = &0) /\
    (!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f f'.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> rh_cold_price_read_cost k P g V x f -
            rh_cold_price_read_cost k P g V x f' <=
            lib_rlog (&(CARD (group_carrier g))) *
            (rh_profile_mass (rh_profile_sup f f') - rh_profile_mass f')) /\
    (!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> (\a. rh_cold_price_read_cost k P g V x (rh_profile_scale a f))
            real_convex_on {a | &0 <= a}) /\
    (!(k:A ring) P (g:idx group) (s:real^2->bool) f.
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE s
        ==> rh_cold_price_read_cost k P g
              (rh_view_copies (group_carrier g) s (\e. e)) (\e. e) f =
            lib_rlog (&(CARD (group_carrier g))) *
            (rh_profile_mass (rh_profile_sup f (rh_profile_span s)) -
             rh_profile_mass (rh_profile_span s))) /\
    (!(k:A ring) P (g:idx group) (V:(real^2)view) (W:(real^2)view)
      (x:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> rh_cold_price_read_cost k P g (rh_view_prod V W)
              (\a. x (ixfst a)) f =
            rh_cold_price_read_cost k P g V x f) /\
    (!(k:A ring) P (g:idx group) (V:(real^2)view) (W:(real^2)view)
      (x:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier W ==> x e IN group_carrier g)
        ==> rh_cold_price_read_cost k P g (rh_view_prod V W)
              (\a. x (ixsnd a)) f =
            rh_cold_price_read_cost k P g W x f) /\
    (!(k:A ring) P (g:idx group) (h:idx group) (V:(real^2)view)
      (x:idx->idx) (y:idx->idx) (J:num->bool) (s:num->real^2->bool)
      (K:num->bool) (t:num->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        abelian_group h /\ FINITE (group_carrier h) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier h) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_cold_price_read_cost k P g V x (rh_profile_mask J s) +
            rh_cold_price_read_cost k P h (rh_view_read J g V x s)
              (\a. y (rh_shares_base a)) (rh_profile_mask K t) =
            rh_cold_price_read_cost k P h V y (rh_profile_mask K t) +
            rh_cold_price_read_cost k P g (rh_view_read K h V y t)
              (\a. x (rh_shares_base a)) (rh_profile_mask J s)) /\
    (!(k:A ring) P (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
      (J:num->bool) (s:num->real^2->bool).
        rh_cold_price k P /\ FINITE (rh_view_carrier V) /\
        (!e. e IN rh_view_carrier V ==> TT e IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_bot_le
              (rh_bot_add (rh_price_cost k P V TT)
                 (SOME(rh_price_baseline k P J g s)))
              (rh_price_cost k P (rh_view_read J g V x s)
                 (\z. TT (rh_shares_base z))))`,
  REPEAT CONJ_TAC THENL
   [MATCH_ACCEPT_TAC RH_COLD_PRICE_BASELINE_EQ;
    ASM_SMT_TAC[RH_COLD_PRICE_EVAL_MASK];
    ASM_SMT_TAC[RH_PROFILE_EXISTS_MASK; RH_COLD_PRICE_EVAL_MASK;
      RH_COLD_PRICE_MASK_COST_NONNEG];
    REPEAT STRIP_TAC THEN
     FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
     MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                    `{0:num}`; `g:idx group`; `V:(real^2)view`; `x:idx->idx`;
                    `\i:num. {}:real^2->bool`] RH_COLD_PRICE_EVAL_MASK) THEN
     ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; FINITE_EMPTY;
                     RH_READ_BASELINE_MASK_SING; RH_PROFILE_SPAN_EMPTY] THEN
     DISCH_THEN SUBST1_TAC THEN
     ASM_SIMP_TAC[RH_PRICE_MASK_COST_SINGLE; FINITE_EMPTY] THEN
     SUBGOAL_THEN
      `rh_view_sup V (rh_view_copies (rh_view_carrier V) {} (x:idx->idx)) =
       (V:(real^2)view)`
     SUBST1_TAC THENL
      [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES; FINITE_EMPTY;
        RH_VIEW_REL_IN];
       REAL_ARITH_TAC];
    ASM_SMT_TAC[RH_PROFILE_EXISTS_MASK; RH_COLD_PRICE_EVAL_MASK;
      RH_COLD_PRICE_COMPARE_MASKS; rh_read_value];
    REPEAT STRIP_TAC THEN
     MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
     DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `s:num->real^2->bool`
       STRIP_ASSUME_TAC)) THEN
     FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
     MATCH_MP_TAC REAL_CONVEX_ON_EQ THEN
     EXISTS_TAC `\r. rh_price_mask_cost (k:A ring) P (J:num->bool) (g:idx group)
                       (V:(real^2)view) (x:idx->idx) (rh_scale_sites s r)` THEN
     REPEAT CONJ_TAC THENL
      [REWRITE_TAC[is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC;
       ASM_SMT_TAC[RH_PROFILE_MASK_IMAGE_SMUL; RH_COLD_PRICE_EVAL_MASK;
         FINITE_IMAGE; rh_scale_sites];
       MATCH_MP_TAC RH_COLD_PRICE_CONVEX_ON_MASK_COST THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
     ASSUME_TAC(ISPEC `g:idx group` GROUP_CARRIER_NONEMPTY) THEN
     MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
     DISCH_THEN(X_CHOOSE_THEN `K:num->bool` (X_CHOOSE_THEN `t:num->real^2->bool`
       STRIP_ASSUME_TAC)) THEN
     FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
     ASM_SIMP_TAC[RH_COLD_PRICE_EVAL_MASK; RH_VIEW_REL_COPIES] THEN
     MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                    `0`; `K:num->bool`; `g:idx group`; `s:real^2->bool`;
                    `t:num->real^2->bool`] RH_COLD_PRICE_MASK_COST_COPIES) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
     ASM_SIMP_TAC[RH_COLD_PRICE_FRESH_COST_EQ_VALUE; FINITE_UNION; FINITE_IMAGE;
       FINITE_SING; EMPTY_UNION; IMAGE_EQ_EMPTY; FORALL_IN_UNION;
       FORALL_IN_IMAGE; rh_read_sum_elim;
       RH_READ_BASELINE_MASK_CONS] THEN
     ASM_SMT_TAC[RH_READ_VALUE_MODULAR; RH_READ_BASELINE_SUP_COMM; rh_read_value];
    ALL_TAC;
    ALL_TAC;
    MATCH_ACCEPT_TAC RH_COLD_PRICE_READ_COST_SWAP;
    ASM_SMT_TAC[RH_COLD_PRICE_LE_COST_READ_AUX]] THEN
 (REPEAT STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
   MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
   DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `s:num->real^2->bool`
     STRIP_ASSUME_TAC)) THEN
   FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
   ASM_SIMP_TAC[RH_COLD_PRICE_EVAL_MASK; RH_PRICE_MASK_COST_PROD_FST;
     RH_PRICE_MASK_COST_PROD_SND; RH_VIEW_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY;
     TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_FST_SND]));;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of RH_FINITE_READ as theorems (index sets of any type).     *)
(* ------------------------------------------------------------------------- *)

let RH_COLD_PRICE_READ_COST_MASK = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx)
    (J:B->bool) (s:B->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_read_cost k P g V x (rh_profile_mask J s) =
            rh_price_mask_cost k P J g V x s`,
  MATCH_ACCEPT_TAC RH_COLD_PRICE_EVAL_MASK);;

let RH_COLD_PRICE_READ_COST_NONNEG = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> &0 <= rh_cold_price_read_cost k P g V x f`,
  MATCH_ACCEPT_TAC(el 2 (CONJUNCTS RH_FINITE_READ)));;

let RH_COLD_PRICE_READ_COST_ZERO = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> rh_cold_price_read_cost k P g V x rh_profile_zero = &0`,
  MATCH_ACCEPT_TAC(el 3 (CONJUNCTS RH_FINITE_READ)));;

let RH_COLD_PRICE_READ_COST_SUB_LE = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f f'.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> rh_cold_price_read_cost k P g V x f -
            rh_cold_price_read_cost k P g V x f' <=
            lib_rlog (&(CARD (group_carrier g))) *
            (rh_profile_mass (rh_profile_sup f f') - rh_profile_mass f')`,
  MATCH_ACCEPT_TAC(el 4 (CONJUNCTS RH_FINITE_READ)));;

let RH_COLD_PRICE_CONVEX_ON_READ_COST = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> (\a. rh_cold_price_read_cost k P g V x (rh_profile_scale a f))
            real_convex_on {a | &0 <= a}`,
  MATCH_ACCEPT_TAC(el 5 (CONJUNCTS RH_FINITE_READ)));;

let RH_COLD_PRICE_READ_COST_DIAG = prove
 (`!(k:A ring) P (g:idx group) (s:real^2->bool) f.
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE s
        ==> rh_cold_price_read_cost k P g
              (rh_view_copies (group_carrier g) s (\e. e)) (\e. e) f =
            lib_rlog (&(CARD (group_carrier g))) *
            (rh_profile_mass (rh_profile_sup f (rh_profile_span s)) -
             rh_profile_mass (rh_profile_span s))`,
  MATCH_ACCEPT_TAC(el 6 (CONJUNCTS RH_FINITE_READ)));;

let RH_COLD_PRICE_READ_COST_PROD_FST = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (W:(real^2)view)
    (x:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> rh_cold_price_read_cost k P g (rh_view_prod V W)
              (\a. x (ixfst a)) f =
            rh_cold_price_read_cost k P g V x f`,
  MATCH_ACCEPT_TAC(el 7 (CONJUNCTS RH_FINITE_READ)));;

let RH_COLD_PRICE_LE_COST_READ = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (TT:idx->A) (x:idx->idx)
    (J:B->bool) (s:B->real^2->bool).
        rh_cold_price k P /\ FINITE (rh_view_carrier V) /\
        (!e. e IN rh_view_carrier V ==> TT e IN ring_carrier k) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_bot_le
              (rh_bot_add (rh_price_cost k P V TT)
                 (SOME(rh_price_baseline k P J g s)))
              (rh_price_cost k P (rh_view_read J g V x s)
                 (\z. TT (rh_shares_base z)))`,
  MATCH_ACCEPT_TAC RH_COLD_PRICE_LE_COST_READ_AUX);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity and the linear bound.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_COLD_PRICE_READ_COST_MONO = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f f'.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        rh_profile_le f f'
        ==> rh_cold_price_read_cost k P g V x f <=
            rh_cold_price_read_cost k P g V x f'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_COLD_PRICE_READ_COST_SUB_LE) THEN
  ASM_SMT_TAC[RH_PROFILE_EXT; RH_PROFILE_SUP_APPLY; rh_profile_le]);;

let RH_COLD_PRICE_READ_COST_LE = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> rh_cold_price_read_cost k P g V x f <=
            lib_rlog (&(CARD (group_carrier g))) * rh_profile_mass f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `V:(real^2)view`; `x:idx->idx`;
                 `f:rh_profile`; `rh_profile_zero`]
    RH_COLD_PRICE_READ_COST_SUB_LE) THEN
  ASM_SIMP_TAC[RH_PROFILE_MASS_ZERO; RH_COLD_PRICE_READ_COST_ZERO] THEN
  SUBGOAL_THEN `rh_profile_sup f rh_profile_zero = f` SUBST1_TAC THENL
   [MATCH_MP_TAC RH_PROFILE_EXT THEN X_GEN_TAC `z:real^2` THEN
    REWRITE_TAC[RH_PROFILE_SUP_APPLY] THEN
    ASM_SMT_TAC[RH_PROFILE_ZERO_LE; rh_profile_le];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity of rh_cold_price_valid in the profile.                       *)
(* ------------------------------------------------------------------------- *)

let RH_COLD_PRICE_VALID_MONO = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f f'.
        rh_cold_price k P /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        rh_cold_price_valid k P g V x f' /\ rh_profile_le f f'
        ==> rh_cold_price_valid k P g V x f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cold_price_valid] THEN
  ASM_SMT_TAC[RH_COLD_PRICE_READ_COST_MONO; RH_COLD_PRICE_READ_COST_NONNEG;
    RH_VIEW_KNOWS_COMAP_LE_CARRIER]);;
