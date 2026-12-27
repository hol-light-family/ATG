(* ========================================================================= *)
(* Joint convexity and translation invariance on the plane, consequences of  *)
(* RH_PRICE_REAL_BETWEEN (Tensor/rh_price_joint_split.ml). For a plane price *)
(* the real value of a tensor is a convex function of the placement of the   *)
(* sites (RH_PRICE_CONVEX_ON_REAL, as in the paper), and it is invariant     *)
(* under translations of the plane (RH_PRICE_TRANSLATION, by interpolation   *)
(* with the total collapse to one point; the value form                      *)
(* RH_PRICE_VAL_TRANSLATION).                                                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml and                      *)
(* Tensor/rh_price_movement.ml).                                             *)
(* - A plane price is rh_plane_price k v P (sites real^2, W the flat         *)
(*   width); its real value and its value are rh_flex_price_real P and P.    *)
(*   Tensors take values in ring_carrier k on the format.                    *)
(* - RH_PRICE_CONVEX_ON_REAL: convexity of a function F of the placement     *)
(*   f:M->real^2 is stated explicitly: for a, b >= 0 with a + b = 1,         *)
(*   F (\i. a % f i + b % g i) is at most a times F f plus b times F g (the  *)
(*   form of RH/rh_label_convexity.ml). The layout is L:(M)layout and the    *)
(*   placed layout is tr_tensor_layout_map L f.                              *)
(* - RH_PRICE_TRANSLATION: the translate of L by z is                        *)
(*   tr_tensor_layout_map L (\x. x + z).                                     *)
(* - RH_PRICE_TRANSLATION_LE is an internal step.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_joint_split.ml";;
needs "Tensor/rh_price_movement.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_JOINT_CONVEX_DIST_LEMMA = prove
 (`!(x:real^N) y a b.
        &0 <= a /\ &0 <= b /\ a + b = &1
        ==> dist(x,a % x + b % y) = b * dist(x,y) /\
            dist(a % x + b % y,y) = a * dist(x,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a = &1 - b` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `x - ((&1 - b) % x + b % y):real^N = b % (x - y)`
    SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN `((&1 - b) % x + b % y) - y:real^N = (&1 - b) % (x - y)`
    SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC]] THEN
  REWRITE_TAC[NORM_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REAL_ARITH_TAC);;

let RH_PRICE_CONVEX_ON_REAL = prove
 (`!(k:A ring) v (P:plane_price) (L:(M)layout) TT.
        rh_plane_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> !(f:M->real^2) (g:M->real^2) a b.
              &0 <= a /\ &0 <= b /\ a + b = &1
              ==> rh_flex_price_real P
                    (tr_tensor_layout_map L (\i. a % f i + b % g i)) TT <=
                  a * rh_flex_price_real P (tr_tensor_layout_map L f) TT +
                  b * rh_flex_price_real P (tr_tensor_layout_map L g) TT`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`;
                 `P:plane_price`; `L:(M)layout`;
                 `TT:idx->A`; `f:M->real^2`; `g:M->real^2`;
                 `\i. a % (f:M->real^2) i + b % (g:M->real^2) i`; `b:real`]
         RH_PRICE_REAL_BETWEEN) THEN
  ASM_SMT_TAC[rh_plane_price; TR_TENSOR_FLAT_CAP_WIDTH_PAIR;
    RH_PRICE_JOINT_CONVEX_DIST_LEMMA]);;

let RH_PRICE_JOINT_CONVEX_REAL_LE = prove
 (`!(k:A ring) v (P:flex_price) L TT M U.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)) /\
        (?y. y IN tr_tensor_layout_fmt M /\ ~(U y = ring_0 k)) /\
        rh_bot_le (P L TT) (P M U)
        ==> rh_flex_price_real P L TT <= rh_flex_price_real P M U`,
  ASM_SMT_TAC[RH_BOT_LE; RH_FLEX_PRICE_VAL_EQ_REAL]);;

let RH_PRICE_JOINT_CONVEX_ATOM_LE = prove
 (`!(k:A ring) v (P:flex_price) L TT (c:S).
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_flex_price_real P
              (tr_tensor_layout_atom c (tr_tensor_layout_fmt L)) TT <=
            rh_flex_price_real P L TT`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL TR_TENSOR_LAYOUT_FINITE) THEN
  ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(S)layout)
                     ==> (TT:idx->A) x = ring_0 k` THENL
   [ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_VAL_EQ_BOT;
     TR_TENSOR_LAYOUT_REL_ATOM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\x. (v:A->real) ((TT:idx->A) x))
                      (tr_tensor_layout_fmt (L:(S)layout))` SUP_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[RH_PRICE_JOINT_CONVEX_REAL_LE; TR_TENSOR_LAYOUT_REL_ATOM;
    RH_FLEX_PRICE_VAL_ATOM; RH_FLEX_PRICE_ENTRY_LE_VAL]);;

let RH_PRICE_TRANSLATION_LE = prove
 (`!(k:A ring) v (P:plane_price)
    (L:(real^2)layout) TT (z:real^2).
        rh_plane_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_flex_price_real P (tr_tensor_layout_map L (\x. x + z)) TT <=
            rh_flex_price_real P L TT`,
  REPEAT STRIP_TAC THEN
  RH_PRICE_SETTING_TAC THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ t <= &1
        ==> rh_flex_price_real (P:plane_price)
              (tr_tensor_layout_map L (\x:real^2. (&1 - t) % x + z)) (TT:idx->A) <=
            rh_flex_price_real P L TT`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                   `L:(real^2)layout`; `TT:idx->A`] RH_PRICE_CONVEX_ON_REAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`\x:real^2. x`; `\x:real^2. inv t % (z:real^2)`;
                               `&1 - t`; `t:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\i:real^2. (&1 - t) % i + t % inv t % z) =
                  (\x. (&1 - t) % x + z)` SUBST1_TAC THENL
     [ASM_SMT_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; VECTOR_MUL_LID]; ALL_TAC] THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_MAP_ID; TR_TENSOR_LAYOUT_MAP_CONST] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                   `L:(real^2)layout`; `TT:idx->A`; `inv t % (z:real^2)`]
           RH_PRICE_JOINT_CONVEX_ATOM_LE) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`rh_flex_price_real (P:plane_price)
                (tr_tensor_layout_atom (inv t % z) (tr_tensor_layout_fmt (L:(real^2)layout)))
                (TT:idx->A)`,
             `a:real`) THEN
    SPEC_TAC(`rh_flex_price_real (P:plane_price) (L:(real^2)layout) (TT:idx->A)`,
             `r:real`) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`t:real`; `a:real`; `r:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = sum (tr_tensor_layout_supp (L:(real^2)layout)) (\j. norm j)` THEN
  ABBREV_TAC `C = lib_rlog(&(CARD (tr_tensor_layout_fmt (L:(real^2)layout))))` THEN
  SUBGOAL_THEN `&0 <= B * C` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; RH_PRICE_MOVEMENT_RLOG_NUM_POS; SUM_POS_LE;
     NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ t <= &1
        ==> rh_flex_price_real (P:plane_price)
              (tr_tensor_layout_map L (\x:real^2. x + z)) (TT:idx->A) <=
            rh_flex_price_real P
              (tr_tensor_layout_map L (\x:real^2. (&1 - t) % x + z)) TT +
            t * (B * C)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`;
                   `P:plane_price`; `L:(real^2)layout`; `TT:idx->A`;
                   `\x:real^2. (&1 - t) % x + z`; `\x:real^2. x + z`;
                   `t * B`] RH_PRICE_MOVE_LE) THEN
    ASM_REWRITE_TAC[TR_TENSOR_FLAT_CAP_WIDTH_PAIR] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:real^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `dist((&1 - t) % i + z,i + z) = t * norm(i:real^2)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[dist; VECTOR_ARITH `((&1 - t) % i + z) - (i + z):real^N = --(t % i)`;
          NORM_NEG; NORM_MUL; REAL_ARITH `&0 < t ==> abs t = t`];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[SUM_SUBSET_SIMPLE;
        TR_TENSOR_LAYOUT_FINITE_SUPP; SUM_SING; NORM_POS_LE];
      REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PRICE_JOINT_EPS THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `t = min (&1) (e / (B * C + &1))` THEN
  SUBGOAL_THEN `&0 < t /\ t <= &1 /\ t * (B * C) <= e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_MUL2; REAL_DIV_RMUL];
    ASM_SMT_TAC[]]);;

let RH_PRICE_TRANSLATION = prove
 (`!(k:A ring) v (P:plane_price)
    (L:(real^2)layout) TT (z:real^2).
        rh_plane_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_flex_price_real P (tr_tensor_layout_map L (\x. x + z)) TT =
            rh_flex_price_real P L TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_TRANSLATION_LE];
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                   `tr_tensor_layout_map (L:(real^2)layout) (\x. x + z)`;
                   `TT:idx->A`; `--z:real^2`] RH_PRICE_TRANSLATION_LE) THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP; GSYM TR_TENSOR_LAYOUT_MAP_COMP; o_DEF;
      VECTOR_ARITH `(x + z) + --z:real^N = x`; TR_TENSOR_LAYOUT_MAP_ID]]);;

let RH_PRICE_VAL_TRANSLATION = prove
 (`!(k:A ring) v (P:plane_price)
    (L:(real^2)layout) TT (z:real^2).
        rh_plane_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> P (tr_tensor_layout_map L (\x. x + z)) TT = P L TT`,
  REPEAT STRIP_TAC THEN RH_PRICE_SETTING_TAC THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; TR_TENSOR_LAYOUT_REL_MAP;
    RH_FLEX_PRICE_VAL_EQ_REAL; RH_PRICE_TRANSLATION]);;
