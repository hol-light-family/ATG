(* ========================================================================= *)
(* The cold price on residue tensors (a construction of the paper).          *)
(* Integral tensors over an auxiliary ring R map to a valued field K (by i)  *)
(* and onto a residue field F (by j); the positional tangent price at total  *)
(* collapse (the limit at a -> 0+ of the price of the tensor placed at a     *)
(* times the sites, divided by a) exists, is bot exactly on tensors          *)
(* reducing to zero, depends only on the residue tensor (the folding rule),  *)
(* and satisfies the cold price rules on residue tensors (by lifts). Hence   *)
(* there is a cold price on F dominated, on integral tensors, by the given   *)
(* plane price (RH_PRICE_EXISTS_RESIDUE).                                    *)
(*                                                                           *)
(*   rh_price_residue r k f v P i j   the setting: a plane price P for v on  *)
(*                                    K, i from R to K, j from R onto F      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml).                        *)
(* - The rings are r:R ring (HOL rings are commutative), k:A ring (field k   *)
(*   is part of rh_plane_price) and f:C ring (field f). The maps are i:R->A  *)
(*   and j:R->C with ring_homomorphism (r,k) i and (r,f) j; that j is onto   *)
(*   is IMAGE j (ring_carrier r) = ring_carrier f; the quantifiers over the  *)
(*   elements of R range over ring_carrier r.                                *)
(* - The plane price is rh_plane_price k v P; a cold price on F is           *)
(*   rh_cold_price f J. Tensors over R are TT:idx->R with values in          *)
(*   ring_carrier r on the format; their images are \x. j (TT x) and         *)
(*   \x. i (TT x).                                                           *)
(* - rh_price_residue is a predicate on the data v, P, i, j;                 *)
(*   RH_PRICE_EXISTS_RESIDUE has its conjuncts as hypotheses.                *)
(* - The rest is internal: RH_PRICE_RESIDUE_UNIT, the rate                   *)
(*   rh_price_residue_rate, RH_PRICE_RESIDUE_COLLAPSE, _RATE_MONO, the       *)
(*   tangent rh_price_residue_tangent (the infimum rh_price_residue_binf of  *)
(*   the rates, in real option), its limit and its rules                     *)
(*   (RH_PRICE_RESIDUE_TANGENT_...), the lift rh_price_residue_lift, the     *)
(*   value on residue tensors (the tangent of the lifted tensor) and its     *)
(*   rules (RH_PRICE_RESIDUE_VAL_OF_LIFT, _J_TMUL, _J_SMUL, _J_MONO,         *)
(*   _J_DIRECT), and the cold price RH_PRICE_RESIDUE_COLD.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 48 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/rh_price_joint_convex.ml";;
needs "Tensor/rh_price_movement.ml";;
needs "Tensor/rh_price_scale.ml";;
needs "Tensor/rh_price_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_residue = new_definition
 `rh_price_residue (r:R ring) (k:A ring) (f:C ring) (v:A->real)
                   (P:plane_price)
                   (i:R->A) (j:R->C) <=>
    rh_plane_price k v P /\ field f /\
    ring_homomorphism (r,k) i /\ ring_homomorphism (r,f) j /\
    IMAGE j (ring_carrier r) = ring_carrier f /\
    (!x. x IN ring_carrier r ==> v (i x) <= &1) /\
    (!x. x IN ring_carrier r ==> (v (i x) < &1 <=> j x = ring_0 f))`;;

let rh_price_residue_binf = new_definition
 `rh_price_residue_binf (ff:real->real option) =
    rh_log_bot (inf {rh_exp_bot (ff a) | &0 < a})`;;

let RH_PRICE_RESIDUE_BINF_SET = prove
 (`!ff:real->real option.
        ~({rh_exp_bot (ff a) | &0 < a} = {}) /\
        (!x. x IN {rh_exp_bot (ff a) | &0 < a} ==> &0 <= x) /\
        &0 <= inf {rh_exp_bot (ff a) | &0 < a}`,
  ASM_SMT_TAC[REAL_LT_01; RH_EXP_BOT_NONNEG; REAL_LE_INF]);;

let RH_PRICE_RESIDUE_BINF_EXP = prove
 (`!ff:real->real option.
        rh_exp_bot (rh_price_residue_binf ff) = inf {rh_exp_bot (ff a) | &0 < a}`,
  ASM_SMT_TAC[rh_price_residue_binf; RH_EXP_BOT_LOG_BOT; RH_PRICE_RESIDUE_BINF_SET]);;

let RH_PRICE_RESIDUE_BINF_GLB = prove
 (`!(ff:real->real option) y.
        rh_bot_le y (rh_price_residue_binf ff) <=>
        !a. &0 < a ==> rh_bot_le y (ff a)`,
  ASM_SMT_TAC[RH_EXP_BOT_LE_EXP_BOT; RH_PRICE_RESIDUE_BINF_EXP;
    RH_PRICE_RESIDUE_BINF_SET; REAL_LE_INF_EQ]);;

let RH_PRICE_RESIDUE_BINF_LE = prove
 (`!(ff:real->real option) a.
        &0 < a ==> rh_bot_le (rh_price_residue_binf ff) (ff a)`,
  MESON_TAC[RH_PRICE_RESIDUE_BINF_GLB; RH_BOT_LE_REFL]);;

let RH_PRICE_RESIDUE_BINF_EQ = prove
 (`!x y. (!z. rh_bot_le z x <=> rh_bot_le z y) ==> x = y`,
  MESON_TAC[RH_BOT_LE_ANTISYM; RH_BOT_LE_REFL]);;

let RH_PRICE_RESIDUE_BINF_CONGR = prove
 (`!(ff:real->real option) gg.
        (!a. &0 < a ==> ff a = gg a)
        ==> rh_price_residue_binf ff = rh_price_residue_binf gg`,
  ASM_SMT_TAC[RH_PRICE_RESIDUE_BINF_EQ; RH_PRICE_RESIDUE_BINF_GLB]);;

let RH_PRICE_RESIDUE_BINF_MONO = prove
 (`!(ff:real->real option) gg.
        (!a. &0 < a ==> rh_bot_le (ff a) (gg a))
        ==> rh_bot_le (rh_price_residue_binf ff) (rh_price_residue_binf gg)`,
  ASM_SMT_TAC[RH_PRICE_RESIDUE_BINF_GLB; RH_PRICE_RESIDUE_BINF_LE; RH_BOT_LE_TRANS]);;

let RH_PRICE_RESIDUE_BINF_LIMIT = prove
 (`!ff:real->real option.
        (!a b. &0 < a /\ a <= b ==> rh_bot_le (ff a) (ff b))
        ==> limit rh_bot_topology ff (rh_price_residue_binf ff)
              (atreal (&0) within {a | &0 < a})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_BOT_LIMIT; RH_PRICE_RESIDUE_BINF_EXP;
    GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC; LIMIT_METRIC; REAL_EUCLIDEAN_METRIC; IN_UNIV;
    EVENTUALLY_WITHINREAL] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_BINF_SET) THEN
  ABBREV_TAC `m = inf {rh_exp_bot ((ff:real->real option) a) | &0 < a}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?a. &0 < a /\ rh_exp_bot ((ff:real->real option) a) < m + e`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INF_EQ];
    ALL_TAC] THEN
  EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_RZERO] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `m <= rh_exp_bot ((ff:real->real option) x) /\
                rh_exp_bot (ff x) <= rh_exp_bot (ff a)`
  MP_TAC THENL
   [ASM_SMT_TAC[INF_LE_ELEMENT; RH_EXP_BOT_LE_EXP_BOT];
    ASM_REAL_ARITH_TAC]);;

let RH_PRICE_RESIDUE_BINF_UNIQUE = prove
 (`!(ff:real->real option) l.
        (!a b. &0 < a /\ a <= b ==> rh_bot_le (ff a) (ff b)) /\
        limit rh_bot_topology ff l (atreal (&0) within {a | &0 < a})
        ==> l = rh_price_residue_binf ff`,
  ASM_SMT_TAC[LIMIT_HAUSDORFF_UNIQUE; RH_PRICE_RESIDUE_BINF_LIMIT;
    RH_BOT_TOPOLOGY_HAUSDORFF; TRIVIAL_LIMIT_ATREAL_RIGHT]);;

let rh_price_residue_rate = new_definition
 `rh_price_residue_rate (P:plane_price) (i:R->A)
      (L:(real^2)layout) (TT:idx->R) (a:real) =
    rh_scale_bot (inv a)
      (P (tr_tensor_layout_map L (\x. a % x)) (\x. i (TT x)))`;;

let rh_price_residue_tangent = new_definition
 `rh_price_residue_tangent (P:plane_price) (i:R->A)
      (L:(real^2)layout) (TT:idx->R) =
    rh_price_residue_binf (rh_price_residue_rate P i L TT)`;;

let RH_PRICE_RESIDUE_FACTS = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j.
        rh_price_residue r k f v P i j
        ==> rh_flex_price k v P /\ field k /\ absolute_value k v /\
            rh_price k tr_tensor_flat_width v P`,
  ASM_SMT_TAC[rh_price_residue; rh_plane_price; RH_PRICE_FLEX_PRICE; rh_flex_price;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let RH_PRICE_RESIDUE_UNIT = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j x.
        rh_price_residue r k f v P i j /\ x IN ring_carrier r /\
        ~(j x = ring_0 f)
        ==> v (i x) = &1`,
  ASM_SMT_TAC[rh_price_residue]);;

let RH_PRICE_RESIDUE_CARRIER = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r)
        ==> !x. x IN tr_tensor_layout_fmt L ==> i (TT x) IN ring_carrier k`,
  ASM_SMT_TAC[rh_price_residue; RING_HOMOMORPHISM_IN_CARRIER]);;

let RH_PRICE_RESIDUE_COLLAPSE = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r)
        ==> rh_bot_le (P (tr_tensor_layout_map L (\x. vec 0)) (\x. i (TT x)))
                      (SOME(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_MAP_CONST] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_PURE_LE_ZERO THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_FINITE] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_PURE; TR_TENSOR_LAYOUT_AT_ATOM;
    TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_LAYOUT_REL_ATOM; rh_price_residue]);;

let RH_PRICE_RESIDUE_VAL_MAP = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r)
        ==> ((!x. x IN tr_tensor_layout_fmt L ==> i (TT x) = ring_0 k)
             ==> !(g:real^2->real^2).
                   P (tr_tensor_layout_map L g) (\x. i (TT x)) = NONE) /\
            (~(!x. x IN tr_tensor_layout_fmt L ==> i (TT x) = ring_0 k)
             ==> !(g:real^2->real^2).
                   P (tr_tensor_layout_map L g) (\x. i (TT x)) =
                   SOME(rh_flex_price_real P (tr_tensor_layout_map L g)
                          (\x. i (TT x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_CARRIER) THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; TR_TENSOR_LAYOUT_REL_MAP;
    RH_FLEX_PRICE_VAL_EQ_REAL]);;

let RH_PRICE_RESIDUE_RATE_MONO = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r)
        ==> !a b. &0 < a /\ a <= b
                  ==> rh_bot_le (rh_price_residue_rate P i L TT a)
                                (rh_price_residue_rate P i L TT b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_VAL_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                     ==> (i:R->A) (TT x) = ring_0 k` THENL
   [ASM_SMT_TAC[rh_price_residue_rate; RH_SCALE_BOT_BOT; RH_BOT_LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_price_residue_rate; RH_SCALE_BOT_COE; RH_BOT_LE] THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_COLLAPSE) THEN
  ASM_REWRITE_TAC[RH_BOT_LE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `L:(real^2)layout`;
                 `\x. (i:R->A) ((TT:idx->R) x)`] RH_PRICE_CONVEX_ON_REAL) THEN
  ASM_REWRITE_TAC[rh_plane_price] THEN
  DISCH_THEN(MP_TAC o SPECL [`\x:real^2. vec 0:real^2`; `\x:real^2. b % x`;
                             `&1 - a / b`; `a / b`]) THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `a / b <= &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_SUB_LE; REAL_SUB_ADD] THEN
  SUBGOAL_THEN `(\x:real^2. (&1 - a / b) % vec 0 + a / b % b % x) = (\x. a % x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_MUL_ASSOC;
      REAL_DIV_RMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `Z = rh_flex_price_real (P:plane_price)
                    (tr_tensor_layout_map (L:(real^2)layout) (\x:real^2. vec 0))
                    (\x. (i:R->A) (TT x))` THEN
  ABBREV_TAC `AA = rh_flex_price_real (P:plane_price)
                    (tr_tensor_layout_map L (\x. a % x)) (\x. (i:R->A) (TT x))` THEN
  ABBREV_TAC `BB = rh_flex_price_real (P:plane_price)
                    (tr_tensor_layout_map L (\x. b % x)) (\x. (i:R->A) (TT x))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&1 - a / b) * Z <= &0` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `x * z <= &0 <=> &0 <= x * --z`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv b * BB = inv a * (a / b * BB)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_INV_EQ]);;

let RH_PRICE_RESIDUE_TANGENT_LE = prove
 (`!(P:plane_price) (i:R->A) L TT.
        rh_bot_le (rh_price_residue_tangent P i L TT) (P L (\x. i (TT x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_price_residue_tangent] THEN
  MP_TAC(ISPECL [`rh_price_residue_rate (P:plane_price)
                    (i:R->A) L TT`; `&1`] RH_PRICE_RESIDUE_BINF_LE) THEN
  ASM_SIMP_TAC[REAL_LT_01; rh_price_residue_rate; VECTOR_MUL_LID; REAL_INV_1;
    RH_SCALE_BOT_ONE; TR_TENSOR_LAYOUT_MAP_ID]);;

let RH_PRICE_RESIDUE_TANGENT_NONNEG = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(j (TT x) = ring_0 f))
        ==> rh_bot_le (SOME(&0)) (rh_price_residue_tangent P i L TT)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:idx` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_price_residue_tangent; RH_PRICE_RESIDUE_BINF_GLB] THEN
  X_GEN_TAC `a:real` THEN DISCH_TAC THEN REWRITE_TAC[rh_price_residue_rate] THEN
  SUBGOAL_THEN `SOME(&0) = rh_scale_bot (inv a) (SOME(&0))` SUBST1_TAC THENL
   [REWRITE_TAC[RH_SCALE_BOT_COE; REAL_MUL_RZERO]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_SCALE_BOT_MONO; REAL_LE_INV_EQ; RH_FLEX_PRICE_ENTRY_LE_VAL;
    TR_TENSOR_LAYOUT_REL_MAP; RH_PRICE_RESIDUE_UNIT;
    RH_LOG_BOT_ONE]);;

let RH_PRICE_RESIDUE_TANGENT_EQ_BOT = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r)
        ==> (rh_price_residue_tangent P i L TT = NONE <=>
             !x. x IN tr_tensor_layout_fmt L ==> j (TT x) = ring_0 f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_RESIDUE_TANGENT_NONNEG;
     RH_BOT_LE];
    DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_VAL_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                     ==> (i:R->A) (TT x) = ring_0 k` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `\x:real^2. x`) THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_MAP_ID] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_TANGENT_LE) THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[cases "option"; RH_BOT_LE];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPEC `rh_price_residue_tangent (P:plane_price) (i:R->A) L TT`
         (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ABBREV_TAC
   `g = \b. rh_flex_price_real (P:plane_price)
              (tr_tensor_layout_map L (\x. b % x)) (\x. (i:R->A) (TT x))` THEN
  SUBGOAL_THEN `!b. &0 < b ==> b * a <= (g:real->real) b` ASSUME_TAC THENL
   [X_GEN_TAC `b:real` THEN DISCH_TAC THEN
    UNDISCH_TAC `rh_price_residue_tangent
                   (P:plane_price) (i:R->A) L TT =
                 SOME a` THEN
    REWRITE_TAC[rh_price_residue_tangent] THEN
    DISCH_THEN(MP_TAC o SPEC `b:real` o MATCH_MP (MESON[RH_PRICE_RESIDUE_BINF_LE]
     `rh_price_residue_binf ff = SOME a
      ==> !b. &0 < b ==> rh_bot_le (SOME a) (ff b)`)) THEN
    ASM_REWRITE_TAC[rh_price_residue_rate; RH_SCALE_BOT_COE; RH_BOT_LE] THEN
    EXPAND_TAC "g" THEN DISCH_TAC THEN
    MATCH_MP_TAC(prove
     (`!a b x. &0 < b /\ a <= inv b * x ==> b * a <= x`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP REAL_LE_LMUL o
        CONJ (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < b`))) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ;
                   REAL_MUL_LID])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (euclideanreal,euclideanreal) (g:real->real)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    SUBGOAL_THEN
     `(\b. rh_flex_price_real (P:plane_price)
             (tr_tensor_layout_map L (\x. b % x)) (\x. (i:R->A) (TT x))) =
      (\h. rh_flex_price_real P (tr_tensor_layout_map L h)
             (\x. i (TT x))) o (\b x:real^2. b % x)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology (:real^2) (\i. (euclidean:(real^2)topology))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_COMPONENTWISE_UNIV; CONTINUOUS_MAP_COMPONENTWISE_REAL;
        VECTOR_MUL_COMPONENT; CONTINUOUS_MAP_REAL_RMUL; CONTINUOUS_MAP_ID];
      ASM_SMT_TAC[RH_PRICE_CONTINUOUS_REAL_MAP; rh_plane_price]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (g:real->real) (&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `atreal (&0) within {a | &0 < a}` REALLIM_LE) THEN
    MAP_EVERY EXISTS_TAC [`\b:real. b * a`; `g:real->real`] THEN
    REWRITE_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[REALLIM_RMUL; REALLIM_WITHINREAL_ID];
      ASM_SMT_TAC[tendsto_real_def; CONTINUOUS_MAP_LIMIT; o_DEF; ETA_AX;
        REALLIM_WITHINREAL_ID];
      ASM_SMT_TAC[EVENTUALLY_WITHINREAL; REAL_LT_01]];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 <= (g:real->real) (&0)` THEN EXPAND_TAC "g" THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; TR_TENSOR_LAYOUT_MAP_CONST; GSYM REAL_NOT_LT] THEN
  MP_TAC(ISPEC `IMAGE (\x. (v:A->real) ((i:R->A) (TT x)))
                      (tr_tensor_layout_fmt (L:(real^2)layout))` SUP_FINITE) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; TR_TENSOR_LAYOUT_FINITE; IMAGE_EQ_EMPTY] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_ATOM; TR_TENSOR_LAYOUT_FINITE; rh_flex_price_real;
    ABSOLUTE_VALUE_POS_LT; rh_price_residue; RH_LOG_BOT_POS; rh_bot_unbot; LOG_MONO_LT;
    LOG_1]);;

let RH_PRICE_RESIDUE_BINF_SOFT = prove
 (`!(J:B->bool) w (ff:B->real->real option).
        FINITE J /\ &0 <= w /\
        (!q. q IN J ==> !a b. &0 < a /\ a <= b ==> rh_bot_le (ff q a) (ff q b))
        ==> rh_price_residue_binf (\a. rh_soft J w (\q. ff q a)) =
            rh_soft J w (\q. rh_price_residue_binf (ff q))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_UNIQUE THEN ASM_SIMP_TAC[RH_SOFT_MONO;
    RH_LIMIT_SOFT; ETA_AX; RH_PRICE_RESIDUE_BINF_LIMIT]);;

let RH_PRICE_RESIDUE_BINF_ADD = prove
 (`!(ff:real->real option) gg.
        (!a b. &0 < a /\ a <= b ==> rh_bot_le (ff a) (ff b)) /\
        (!a b. &0 < a /\ a <= b ==> rh_bot_le (gg a) (gg b))
        ==> rh_price_residue_binf (\a. rh_bot_add (ff a) (gg a)) =
            rh_bot_add (rh_price_residue_binf ff) (rh_price_residue_binf gg)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_UNIQUE THEN ASM_SIMP_TAC[RH_BOT_LE_ADD2;
    RH_LIMIT_BOT_ADD; RH_PRICE_RESIDUE_BINF_LIMIT]);;

let RH_PRICE_RESIDUE_SCALE_LE = prove
 (`!b z x. &0 < b
           ==> (rh_bot_le z (rh_scale_bot b x) <=>
                rh_bot_le (rh_scale_bot (inv b) z) x)`,
  ASM_SMT_TAC[RH_SCALE_BOT_LE_SCALE_BOT; RH_SCALE_BOT_SCALE_BOT;
    REAL_MUL_LINV]);;

let RH_PRICE_RESIDUE_BINF_SCALE = prove
 (`!(ff:real->real option) b.
        &0 < b
        ==> rh_price_residue_binf (\a. rh_scale_bot b (ff (a * b))) =
            rh_scale_bot b (rh_price_residue_binf ff)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_EQ THEN
  X_GEN_TAC `z:real option` THEN
  ASM_SIMP_TAC[RH_PRICE_RESIDUE_BINF_GLB; RH_PRICE_RESIDUE_SCALE_LE] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `c:real` THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `c / b`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_RMUL; REAL_LT_IMP_NZ];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL]]);;

let RH_PRICE_RESIDUE_SOFT_PAIR = prove
 (`!w (c:num->real option).
        c 1 = NONE ==> rh_soft {0,1} w c = c 0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = &0` THENL
   [ASM_SIMP_TAC[RH_SOFT_ZERO; RH_BOT_SUP_INSERT; FINITE_INSERT; FINITE_EMPTY;
                 RH_BOT_SUP_EMPTY; RH_BOT_MAX];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_SCALE_BOT_INJECTIVE THEN ASM_SMT_TAC[REAL_INV_EQ_0;
    RH_EXP_BOT_INJECTIVE; RH_EXP_BOT_SOFT; FINITE_INSERT; FINITE_EMPTY; SUM_CLAUSES;
    RH_SCALE_BOT_BOT; RH_EXP_BOT_BOT]);;

let RH_PRICE_RESIDUE_TANGENT_FMT = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT TT'.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x)
        ==> rh_price_residue_tangent P i L TT' = rh_price_residue_tangent P i L TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_residue_tangent] THEN
  MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_CONGR THEN X_GEN_TAC `a:real` THEN
  DISCH_TAC THEN REWRITE_TAC[rh_price_residue_rate] THEN AP_TERM_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_CARRIER) THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; TR_TENSOR_LAYOUT_REL_MAP]);;

let RH_PRICE_RESIDUE_BLOCK_MAP = prove
 (`!(k:A ring) s (L:(real^2)layout) (J:B->bool) TT (g:real^2->real^2).
        rh_is_block k s L J TT
        ==> rh_is_block k (IMAGE g s) (tr_tensor_layout_map L g) J TT`,
  REWRITE_TAC[rh_is_block; IN_IMAGE; TR_TENSOR_LAYOUT_REL_MAP] THEN
  MESON_TAC[]);;

let RH_PRICE_RESIDUE_RATE_SUM = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) (J:B->bool)
    (TT:B->idx->R) s a.
        rh_price_residue r k f v P i j /\ FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!q x. q IN J /\ x IN tr_tensor_layout_fmt L ==> TT q x IN ring_carrier r) /\
        &0 < a
        ==> rh_bot_le
              (rh_price_residue_rate P i L (\x. ring_sum r J (\q. TT q x)) a)
              (rh_soft J (tr_tensor_flat_width s)
                 (\q. rh_price_residue_rate P i L (TT q) a)) /\
            (rh_is_block k s L J (\q x. i (TT q x))
             ==> rh_price_residue_rate P i L (\x. ring_sum r J (\q. TT q x)) a =
                 rh_soft J (tr_tensor_flat_width s)
                   (\q. rh_price_residue_rate P i L (TT q) a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  SUBGOAL_THEN
   `!q x. q IN J /\ x IN tr_tensor_layout_fmt (L:(real^2)layout)
          ==> (i:R->A) ((TT:B->idx->R) q x) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[rh_price_residue_rate] THEN
  SUBGOAL_THEN
   `(P:plane_price)
      (tr_tensor_layout_map L (\x. a % x))
      (\x. (i:R->A) (ring_sum r (J:B->bool) (\q. (TT:B->idx->R) q x))) =
    P (tr_tensor_layout_map L (\x. a % x))
      (\x. ring_sum k J (\q. i (TT q x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP; RING_SUM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_SUM; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_soft J (tr_tensor_flat_width s)
      (\q. rh_scale_bot (inv a)
             ((P:plane_price)
                (tr_tensor_layout_map L (\x. a % x))
                (\x. (i:R->A) ((TT:B->idx->R) q x)))) =
    rh_scale_bot (inv a)
      (rh_soft J (tr_tensor_flat_width (IMAGE (\x. a % x) s))
         (\q. P (tr_tensor_layout_map L (\x. a % x)) (\x. i (TT q x))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_SCALE_BOT_SOFT; REAL_LT_INV_EQ] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_FLAT_WIDTH_IMAGE_SMUL; REAL_LT_IMP_LE; REAL_MUL_ASSOC;
      REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_SCALE_BOT_MONO THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`;
                   `P:plane_price`; `J:B->bool`; `IMAGE (\x:real^2. a % x) s`;
                   `tr_tensor_layout_map (L:(real^2)layout) (\x. a % x)`;
                   `\q x. (i:R->A) ((TT:B->idx->R) q x)`]
           RH_PRICE_VAL_SUM_LE_SOFT) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP; FINITE_IMAGE; IMAGE_EQ_EMPTY;
      TR_TENSOR_LAYOUT_SUPP_MAP; IMAGE_SUBSET];
    DISCH_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`;
                   `P:plane_price`; `J:B->bool`; `IMAGE (\x:real^2. a % x) s`;
                   `tr_tensor_layout_map (L:(real^2)layout) (\x. a % x)`;
                   `\q x. (i:R->A) ((TT:B->idx->R) q x)`]
           RH_PRICE_DIRECT) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP; RH_PRICE_RESIDUE_BLOCK_MAP; FINITE_IMAGE;
      IMAGE_EQ_EMPTY; TR_TENSOR_LAYOUT_SUPP_MAP; IMAGE_SUBSET]]);;

let RH_PRICE_RESIDUE_TANGENT_SUM = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) (J:B->bool)
    (TT:B->idx->R) s.
        rh_price_residue r k f v P i j /\ FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!q x. q IN J /\ x IN tr_tensor_layout_fmt L ==> TT q x IN ring_carrier r)
        ==> rh_bot_le
              (rh_price_residue_tangent P i L (\x. ring_sum r J (\q. TT q x)))
              (rh_soft J (tr_tensor_flat_width s)
                 (\q. rh_price_residue_tangent P i L (TT q))) /\
            (rh_is_block k s L J (\q x. i (TT q x))
             ==> rh_price_residue_tangent P i L
                   (\x. ring_sum r J (\q. TT q x)) =
                 rh_soft J (tr_tensor_flat_width s)
                   (\q. rh_price_residue_tangent P i L (TT q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`J:B->bool`; `tr_tensor_flat_width s`;
                 `\q. rh_price_residue_rate
                        (P:plane_price) (i:R->A) L
                        ((TT:B->idx->R) q)`] RH_PRICE_RESIDUE_BINF_SOFT) THEN
  ASM_SIMP_TAC[RH_PRICE_WIDTH_NONNEG] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_RESIDUE_RATE_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_price_residue_tangent] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rh_price_residue_tangent] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_MONO;
    DISCH_TAC THEN MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_CONGR] THEN
  ASM_SIMP_TAC[RH_PRICE_RESIDUE_RATE_SUM]);;

let RH_PRICE_RESIDUE_TANGENT_CONGR = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT TT'.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT' x IN ring_carrier r) /\
        (!x. x IN tr_tensor_layout_fmt L ==> j (TT x) = j (TT' x))
        ==> rh_price_residue_tangent P i L TT = rh_price_residue_tangent P i L TT'`,
  SUBGOAL_THEN
   `!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT TT'.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT' x IN ring_carrier r) /\
        (!x. x IN tr_tensor_layout_fmt L ==> j (TT x) = j (TT' x))
        ==> rh_bot_le (rh_price_residue_tangent P i L TT)
                      (rh_price_residue_tangent P i L TT')`
  ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_BOT_LE_ANTISYM]] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  ABBREV_TAC
   `UU = \q:num x. if q = 0 then (TT':idx->R) x
                    else ring_sub (r:R ring) ((TT:idx->R) x) (TT' x)` THEN
  MP_TAC(ISPECL [`r:R ring`; `k:A ring`; `f:C ring`; `v:A->real`;
                 `P:plane_price`; `i:R->A`; `j:R->C`;
                 `L:(real^2)layout`; `{0,1}`; `UU:num->idx->R`;
                 `(vec 0:real^2) INSERT tr_tensor_layout_supp (L:(real^2)layout)`]
         RH_PRICE_RESIDUE_TANGENT_SUM) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
                  TR_TENSOR_LAYOUT_FINITE_SUPP;
                  SET_RULE `(s:real^2->bool) SUBSET a INSERT s`] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_SUB];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(MESON[]
   `a = a' /\ b = b' ==> rh_bot_le a b ==> rh_bot_le a' b'`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_RESIDUE_TANGENT_FMT THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `k:A ring`; `f:C ring`; `v:A->real`;
                          `j:R->C`] THEN
    EXPAND_TAC "UU" THEN
    SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; ARITH_EQ] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD_RZERO;
                 RING_RULE `ring_add (r:R ring) y (ring_sub r x y) = x`];
    MP_TAC(ISPECL
     [`tr_tensor_flat_width ((vec 0:real^2) INSERT tr_tensor_layout_supp L)`;
      `\q. rh_price_residue_tangent (P:plane_price)
             (i:R->A) L ((UU:num->idx->R) q)`] RH_PRICE_RESIDUE_SOFT_PAIR) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RH_PRICE_RESIDUE_TANGENT_EQ_BOT; RING_SUB;
       RING_HOMOMORPHISM_SUB; RING_SUB_REFL; RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "UU" THEN REWRITE_TAC[ETA_AX]]]);;

let RH_PRICE_RESIDUE_TANGENT_SCALE = prove
 (`!(P:plane_price) (i:R->A) L TT b.
        &0 < b
        ==> rh_price_residue_tangent P i (tr_tensor_layout_map L (\x. b % x)) TT =
            rh_scale_bot b (rh_price_residue_tangent P i L TT)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_residue_tangent] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RH_PRICE_RESIDUE_BINF_SCALE th)]) THEN
  MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_CONGR THEN X_GEN_TAC `a:real` THEN
  DISCH_TAC THEN REWRITE_TAC[rh_price_residue_rate;
    GSYM(CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_MAP_COMP)); VECTOR_MUL_ASSOC;
    RH_SCALE_BOT_SCALE_BOT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD);;

let RH_PRICE_RESIDUE_TANGENT_TMUL = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) M TT UU.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        (!y. y IN tr_tensor_layout_fmt M ==> UU y IN ring_carrier r)
        ==> rh_price_residue_tangent P i (tr_tensor_layout_prod L M)
              (tr_tensor_tmul r TT UU) =
            rh_bot_add (rh_price_residue_tangent P i L TT)
                       (rh_price_residue_tangent P i M UU)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  REWRITE_TAC[rh_price_residue_tangent] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_PRICE_RESIDUE_BINF_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_RESIDUE_RATE_MONO];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_CONGR THEN X_GEN_TAC `a:real` THEN
  DISCH_TAC THEN REWRITE_TAC[rh_price_residue_rate; GSYM RH_SCALE_BOT_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[TR_TENSOR_LAYOUT_MAP_PROD] THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESIDUE_CARRIER) THEN
  MP_TAC(SPECL [`r:R ring`; `k:A ring`; `f:C ring`; `v:A->real`;
                `P:plane_price`; `i:R->A`; `j:R->C`;
                `M:(real^2)layout`; `UU:idx->R`] RH_PRICE_RESIDUE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `tr_tensor_layout_map L (\x:real^2. a % x)`;
                 `tr_tensor_layout_map M (\x:real^2. a % x)`;
                 `\x. (i:R->A) ((TT:idx->R) x)`; `\y. (i:R->A) ((UU:idx->R) y)`]
         RH_FLEX_PRICE_VAL_TMUL) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
  ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD);
                  TR_TENSOR_LAYOUT_REL_MAP; TR_BASIC_FORALL_IN_IXPROD;
                  CONJUNCT2 TR_TENSOR_TMUL_APPLY] THEN
  ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_MUL]);;

let RH_PRICE_RESIDUE_TANGENT_SMUL = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT c.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        c IN ring_carrier r /\ ~(j c = ring_0 f)
        ==> rh_price_residue_tangent P i L (\x. ring_mul r c (TT x)) =
            rh_price_residue_tangent P i L TT`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  REWRITE_TAC[rh_price_residue_tangent] THEN
  MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_CONGR THEN X_GEN_TAC `a:real` THEN
  DISCH_TAC THEN REWRITE_TAC[rh_price_residue_rate] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(P:plane_price)
      (tr_tensor_layout_map L (\x. a % x))
      (\x. (i:R->A) (ring_mul r c ((TT:idx->R) x))) =
    P (tr_tensor_layout_map L (\x. a % x)) (\x. ring_mul k (i c) (i (TT x)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; TR_TENSOR_LAYOUT_REL_MAP; RING_MUL;
      RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_SMUL; TR_TENSOR_LAYOUT_REL_MAP;
    RING_HOMOMORPHISM_IN_CARRIER; RH_LOG_BOT_ONE; RH_BOT_ADD_LID]);;

let RH_PRICE_RESIDUE_TANGENT_MONO = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) M TT UU g.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        tr_tensor_layout_pure r (tr_tensor_layout_prod L M) g /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> UU y = ring_sum r (tr_tensor_layout_fmt L)
                          (\x. ring_mul r (TT x) (g (ixpair x y))))
        ==> rh_bot_le (rh_price_residue_tangent P i M UU)
                      (rh_price_residue_tangent P i L TT)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  SUBGOAL_THEN
   `!x y. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\
          y IN tr_tensor_layout_fmt (M:(real^2)layout)
          ==> (g:idx->R) (ixpair x y) IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  REWRITE_TAC[rh_price_residue_tangent] THEN
  MATCH_MP_TAC RH_PRICE_RESIDUE_BINF_MONO THEN
  X_GEN_TAC `a:real` THEN DISCH_TAC THEN REWRITE_TAC[rh_price_residue_rate] THEN
  MATCH_MP_TAC RH_SCALE_BOT_MONO THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_MONO_KERNEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`;
                        `\p. (i:R->A) ((g:idx->R) p)`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_PURE_MAP;
      TR_TENSOR_LAYOUT_PURE_HOM];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`\x. ring_mul (r:R ring) ((TT:idx->R) x)
                                 ((g:idx->R) (ixpair x y))`;
                   `tr_tensor_layout_fmt (L:(real^2)layout)`]
      (MATCH_MP RING_HOMOMORPHISM_SUM
        (ASSUME `ring_homomorphism ((r:R ring),(k:A ring)) (i:R->A)`))) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; o_DEF; RING_SUM_EQ;
      RING_HOMOMORPHISM_MUL]]);;

let rh_price_residue_lift = new_definition
 `rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) (y:C) =
    if y = ring_0 f then ring_0 r else @x. x IN ring_carrier r /\ j x = y`;;

let RH_PRICE_RESIDUE_LIFT = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j y.
        rh_price_residue r k f v P i j /\ y IN ring_carrier f
        ==> rh_price_residue_lift r f j y IN ring_carrier r /\
            j (rh_price_residue_lift r f j y) = y`,
  ASM_SMT_TAC[rh_price_residue; rh_price_residue_lift; RING_0; RING_HOMOMORPHISM_0;
    IN_IMAGE]);;

let RH_PRICE_RESIDUE_LIFT_ZERO = prove
 (`!(r:R ring) (f:C ring) (j:R->C).
        rh_price_residue_lift r f j (ring_0 f) = ring_0 r`,
  REWRITE_TAC[rh_price_residue_lift]);;

let RH_PRICE_RESIDUE_VAL_OF_LIFT = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) TT.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r)
        ==> rh_price_residue_tangent P i L
              (\x. rh_price_residue_lift r f j (j (TT x))) =
            rh_price_residue_tangent P i L TT`,
  ASM_SMT_TAC[RH_PRICE_RESIDUE_TANGENT_CONGR; rh_price_residue;
    RING_HOMOMORPHISM_IN_CARRIER; RH_PRICE_RESIDUE_LIFT]);;

let RH_PRICE_RESIDUE_LIFT_PURE = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) g.
        rh_price_residue r k f v P i j /\ tr_tensor_layout_pure f L g
        ==> ?g'. tr_tensor_layout_pure r L g' /\
                 !x. x IN tr_tensor_layout_fmt L ==> j (g' x) = g x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  REWRITE_TAC[tr_tensor_layout_pure] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real^2->bool` (X_CHOOSE_THEN `c:C`
    (X_CHOOSE_THEN `h:real^2->idx->C` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC
   `\x. ring_mul (r:R ring) (rh_price_residue_lift r (f:C ring) (j:R->C) c)
          (ring_product r (s:real^2->bool)
             (\q. rh_price_residue_lift r f j ((h:real^2->idx->C) q x)))` THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`s:real^2->bool`; `rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) c`;
      `\q x. rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C)
               ((h:real^2->idx->C) q x)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_PRICE_RESIDUE_LIFT];
      ASM_SMT_TAC[RH_PRICE_RESIDUE_LIFT];
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_AT_THEN_APPLY; ETA_AX]];
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) c IN ring_carrier r /\
    j (rh_price_residue_lift r f j c) = c`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RH_PRICE_RESIDUE_LIFT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) c`;
    `ring_product (r:R ring) (s:real^2->bool)
       (\q. rh_price_residue_lift r (f:C ring) (j:R->C) ((h:real^2->idx->C) q x))`]
   (MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism ((r:R ring),(f:C ring)) (j:R->C)`))) THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\q. rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C)
           ((h:real^2->idx->C) q x)`; `s:real^2->bool`]
   (MATCH_MP RING_HOMOMORPHISM_PRODUCT
     (ASSUME `ring_homomorphism ((r:R ring),(f:C ring)) (j:R->C)`))) THEN
  ASM_SMT_TAC[o_DEF; RING_PRODUCT_EQ; RH_PRICE_RESIDUE_LIFT]);;

let RH_PRICE_RESIDUE_J_TMUL = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) M TT U.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier f) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier f)
        ==> rh_price_residue_tangent P i (tr_tensor_layout_prod L M)
              (\x. rh_price_residue_lift r f j (tr_tensor_tmul f TT U x)) =
            rh_bot_add
              (rh_price_residue_tangent P i L
                 (\x. rh_price_residue_lift r f j (TT x)))
              (rh_price_residue_tangent P i M
                 (\y. rh_price_residue_lift r f j (U y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f
        ==> rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) y IN
              ring_carrier r /\
            j (rh_price_residue_lift r f j y) = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[RH_PRICE_RESIDUE_LIFT]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `rh_price_residue_tangent (P:plane_price) (i:R->A)
      (tr_tensor_layout_prod L M)
      (tr_tensor_tmul (r:R ring)
         (\x. rh_price_residue_lift r (f:C ring) (j:R->C) ((TT:idx->C) x))
         (\y. rh_price_residue_lift r f j ((U:idx->C) y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_RESIDUE_TANGENT_CONGR THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `k:A ring`; `f:C ring`; `v:A->real`;
                          `j:R->C`] THEN
    ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD);
                    TR_BASIC_FORALL_IN_IXPROD; CONJUNCT2 TR_TENSOR_TMUL_APPLY] THEN
    ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_MUL];
    ASM_SIMP_TAC[RH_PRICE_RESIDUE_TANGENT_TMUL]]);;

let RH_PRICE_RESIDUE_J_SMUL = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) c TT.
        rh_price_residue r k f v P i j /\ c IN ring_carrier f /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier f)
        ==> rh_price_residue_tangent P i L
              (\x. rh_price_residue_lift r f j (ring_mul f c (TT x))) =
            rh_bot_add (rh_log_bot (rh_triv_av f c))
              (rh_price_residue_tangent P i L
                 (\x. rh_price_residue_lift r f j (TT x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f
        ==> rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) y IN
              ring_carrier r /\
            j (rh_price_residue_lift r f j y) = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[RH_PRICE_RESIDUE_LIFT]; ALL_TAC] THEN
  REWRITE_TAC[RH_TRIV_AV_APPLY] THEN ASM_CASES_TAC `c = ring_0 (f:C ring)` THENL
   [ASM_SMT_TAC[RH_LOG_BOT; RH_BOT_ADD; RH_PRICE_RESIDUE_TANGENT_EQ_BOT;
     RING_MUL_LZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RH_LOG_BOT_ONE; RH_BOT_ADD_LID] THEN
  TRANS_TAC EQ_TRANS
   `rh_price_residue_tangent (P:plane_price) (i:R->A) L
      (\x. ring_mul (r:R ring) (rh_price_residue_lift r (f:C ring) (j:R->C) c)
                    (rh_price_residue_lift r f j ((TT:idx->C) x)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_RESIDUE_TANGENT_CONGR; RING_MUL; RING_HOMOMORPHISM_MUL];
    MATCH_MP_TAC RH_PRICE_RESIDUE_TANGENT_SMUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `f:C ring`; `v:A->real`; `j:R->C`] THEN
    ASM_SIMP_TAC[]]);;

let RH_PRICE_RESIDUE_J_MONO = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) M TT U g.
        rh_price_residue r k f v P i j /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier f) /\
        tr_tensor_layout_pure f (tr_tensor_layout_prod L M) g /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum f (tr_tensor_layout_fmt L)
                         (\x. ring_mul f (TT x) (g (ixpair x y))))
        ==> rh_bot_le
              (rh_price_residue_tangent P i M
                 (\y. rh_price_residue_lift r f j (U y)))
              (rh_price_residue_tangent P i L
                 (\x. rh_price_residue_lift r f j (TT x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f
        ==> rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) y IN
              ring_carrier r /\
            j (rh_price_residue_lift r f j y) = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[RH_PRICE_RESIDUE_LIFT]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:R ring`; `k:A ring`; `f:C ring`; `v:A->real`;
                `P:plane_price`; `i:R->A`; `j:R->C`;
                `tr_tensor_layout_prod L M:(real^2)layout`; `g:idx->C`]
         RH_PRICE_RESIDUE_LIFT_PURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:idx->R` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(MESON[]
   `!b. a = b /\ rh_bot_le b c ==> rh_bot_le a c`) THEN
  EXISTS_TAC
   `rh_price_residue_tangent (P:plane_price) (i:R->A) M
      (\y. ring_sum (r:R ring) (tr_tensor_layout_fmt (L:(real^2)layout))
             (\x. ring_mul r (rh_price_residue_lift r (f:C ring) (j:R->C)
                                ((TT:idx->C) x))
                             ((h:idx->R) (ixpair x y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_RESIDUE_TANGENT_CONGR THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `k:A ring`; `f:C ring`; `v:A->real`;
                          `j:R->C`] THEN
    ASM_SIMP_TAC[RING_SUM] THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\x. ring_mul (r:R ring)
             (rh_price_residue_lift r (f:C ring) (j:R->C) ((TT:idx->C) x))
             ((h:idx->R) (ixpair x y))`;
      `tr_tensor_layout_fmt (L:(real^2)layout)`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism ((r:R ring),(f:C ring)) (j:R->C)`))) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; o_DEF; RING_SUM_EQ;
      RING_HOMOMORPHISM_MUL; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
        TR_TENSOR_LAYOUT_PURE_IN_CARRIER];
    ASM_SMT_TAC[RH_PRICE_RESIDUE_TANGENT_MONO]]);;

let RH_PRICE_RESIDUE_J_DIRECT = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j (L:(real^2)layout) (J:idx->bool)
    TT s.
        rh_price_residue r k f v P i j /\ FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!q x. q IN J /\ x IN tr_tensor_layout_fmt L ==> TT q x IN ring_carrier f) /\
        rh_is_block f s L J TT
        ==> rh_price_residue_tangent P i L
              (\x. rh_price_residue_lift r f j (ring_sum f J (\q. TT q x))) =
            rh_soft J (tr_tensor_flat_width s)
              (\q. rh_price_residue_tangent P i L
                     (\x. rh_price_residue_lift r f j (TT q x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f
        ==> rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) y IN
              ring_carrier r /\
            j (rh_price_residue_lift r f j y) = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[RH_PRICE_RESIDUE_LIFT]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `rh_price_residue_tangent (P:plane_price) (i:R->A) L
      (\x. ring_sum (r:R ring) (J:idx->bool)
             (\q. rh_price_residue_lift r (f:C ring) (j:R->C)
                    ((TT:idx->idx->C) q x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_RESIDUE_TANGENT_CONGR THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `k:A ring`; `f:C ring`; `v:A->real`;
                          `j:R->C`] THEN
    ASM_SIMP_TAC[RING_SUM] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\q. rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C)
             ((TT:idx->idx->C) q x)`; `J:idx->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism ((r:R ring),(f:C ring)) (j:R->C)`))) THEN
    ASM_SMT_TAC[o_DEF; RING_SUM_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:R ring`; `k:A ring`; `f:C ring`; `v:A->real`;
                `P:plane_price`; `i:R->A`; `j:R->C`;
                `L:(real^2)layout`; `J:idx->bool`;
                `\q x. rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C)
                         ((TT:idx->idx->C) q x)`; `s:real^2->bool`]
         (INST_TYPE [`:idx`,`:B`] RH_PRICE_RESIDUE_TANGENT_SUM)) THEN
  ASM_SMT_TAC[rh_is_block; RH_PRICE_RESIDUE_LIFT_ZERO; RING_HOMOMORPHISM_0]);;

let RH_PRICE_RESIDUE_COLD = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v P i j.
        rh_price_residue r k f v P i j
        ==> rh_cold_price f
              (\L U. rh_price_residue_tangent P i L
                       (\x. rh_price_residue_lift r f j (U x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_RESIDUE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_residue]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f
        ==> rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C) y IN
              ring_carrier r /\
            j (rh_price_residue_lift r f j y) = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[RH_PRICE_RESIDUE_LIFT]; ALL_TAC] THEN
  REWRITE_TAC[rh_cold_price; rh_price; rh_flex_price] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC RH_TRIV_AV THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    (* the law of RH_FLEX_PRICE_VAL_EQ_BOT *)
    ASM_SMT_TAC[RH_PRICE_RESIDUE_TANGENT_EQ_BOT];
    ASM_SIMP_TAC[RH_PRICE_RESIDUE_J_TMUL];
    ASM_SIMP_TAC[RH_PRICE_RESIDUE_J_SMUL];
    MAP_EVERY X_GEN_TAC [`L:(real^2)layout`; `M:(real^2)layout`; `TT:idx->C`;
                         `U:idx->C`; `g:idx->C`] THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_PRICE_RESIDUE_J_MONO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`; `g:idx->C`] THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RH_PRICE_WIDTH_NONNEG];
    ASM_SMT_TAC[RH_PRICE_WIDTH_SINGLETON];
    ASM_SIMP_TAC[RH_PRICE_RESIDUE_J_DIRECT];
    (* the law of RH_COLD_PRICE_HOM *)
    ASM_SMT_TAC[RH_PRICE_RESIDUE_TANGENT_SCALE]]);;

let RH_PRICE_EXISTS_RESIDUE = prove
 (`!(r:R ring) (k:A ring) (f:C ring) v
    (P:plane_price) (i:R->A) (j:R->C).
        rh_plane_price k v P /\ field f /\
        ring_homomorphism (r,k) i /\ ring_homomorphism (r,f) j /\
        IMAGE j (ring_carrier r) = ring_carrier f /\
        (!x. x IN ring_carrier r ==> v (i x) <= &1) /\
        (!x. x IN ring_carrier r ==> (v (i x) < &1 <=> j x = ring_0 f))
        ==> ?J. rh_cold_price f J /\
                !L TT. (!x. x IN tr_tensor_layout_fmt L
                            ==> TT x IN ring_carrier r)
                       ==> rh_bot_le (J L (\x. j (TT x)))
                                     (P L (\x. i (TT x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_price_residue (r:R ring) (k:A ring) (f:C ring) v
                  (P:plane_price) i j`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[rh_price_residue]; ALL_TAC] THEN
  EXISTS_TAC
   `\L U. rh_price_residue_tangent (P:plane_price)
            (i:R->A) L (\x. rh_price_residue_lift (r:R ring) (f:C ring) (j:R->C)
                              (U x))` THEN
  ASM_SMT_TAC[RH_PRICE_RESIDUE_COLD; RH_PRICE_RESIDUE_VAL_OF_LIFT;
    RH_PRICE_RESIDUE_TANGENT_LE]);;
