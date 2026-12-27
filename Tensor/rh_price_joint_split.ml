(* ========================================================================= *)
(* Splitting priced landscapes, and joint placement convexity. Billable      *)
(* landscapes (normalized real values of tensors with fixed sites S and      *)
(* moving sites M, up to shift and positive scale) have the splitting        *)
(* property of Tensor/rh_price_joint_coupling.ml (RH_PRICE_JOINT_SPLITS):    *)
(* amplify by tensor powers, split off the leg of the moving site, and       *)
(* either pull it directly (boundary slopes, by the movement bound) or apply *)
(* the exterior decomposition (RH_PRICE_JOINT_CUT), one summand of which     *)
(* keeps a high price at the target placement. Hence the real value of a     *)
(* price is jointly convex along simultaneous motions that cover the same    *)
(* fraction of each width (RH_PRICE_REAL_BETWEEN).                           *)
(*                                                                           *)
(*   rh_price_joint_site z          the map of the sites S+M to S: the       *)
(*                                  identity on S, z on M                    *)
(*   rh_price_joint_placed L z      the layout L with its sites mapped by    *)
(*                                  rh_price_joint_site z                    *)
(*   rh_price_joint_billable k P f  f is a billable landscape for P          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml,                         *)
(* Tensor/rh_price_joint_coupling.ml, Tensor/rh_price_joint_cut.ml and       *)
(* Tensor/rh_price_movement.ml).                                             *)
(* - A price is rh_price k W v P (P the value function); the lemmas that     *)
(*   use only the laws of a flexible price (RH_PRICE_JOINT_DIAGRAM,          *)
(*   _VAL_FLIP_WIRE, _REAL_FLIP_WIRE, _SPLIT_ASSOC, _SPLIT_POW_VAL) assume   *)
(*   rh_flex_price k v P. The real value is rh_flex_price_real P. Tensors    *)
(*   take values in ring_carrier k on their formats; that a tensor is not    *)
(*   zero is the existence of a point of the format where it is not          *)
(*   ring_0 k. Inequalities between values of P (real option) are            *)
(*   rh_bot_le, and a real value is SOME.                                    *)
(* - The index sets A, B, R, Y are formats (sets of idx; FINITE and          *)
(*   nonempty where needed); a layout with sites in S is L:(S)layout with    *)
(*   the format tr_tensor_layout_fmt L; pairs are ixpair codes. The          *)
(*   logarithm of a cardinality is lib_rlog(&(CARD X)) where X may be empty  *)
(*   (RH_PRICE_JOINT_MOVE_WIRE, RH_PRICE_JOINT_PULL_SELF); it is             *)
(*   log(&(CARD X)) where X is nonempty, as in rh_price_joint_has_cut and    *)
(*   RH_PRICE_VAL_WIRE (RH_PRICE_JOINT_HAS_CUT_PULL, _HAS_CUT_EXPENSIVE:     *)
(*   there the hypotheses force R nonempty).                                 *)
(* - The sites of a landscape are the sum type S+M: the fixed sites are      *)
(*   INL a, the moving sites INR i. The update of z at i by b is written     *)
(*   out, (\j. if j = i then b else z j) (as in                              *)
(*   Tensor/rh_price_joint_coupling.ml).                                     *)
(* - rh_price_joint_billable k P f quantifies over L:(S+M)layout and         *)
(*   TT:idx->A with values in the ring on the format of L. It uses only the  *)
(*   value function, so W and v are not arguments. The scale is kappa.       *)
(* - rh_price_joint_between and rh_price_joint_pull are taken at the         *)
(*   distance \u w. W {u,w}, and rh_price_joint_splits at \a b. W {a,b}.     *)
(*   The cut of TT on ixprod A Y, Y the format of the layout L, is           *)
(*   rh_price_joint_has_cut k v A (tr_tensor_layout_fmt L) R TT U d c.       *)
(* - W {a,a} = &0 is RH_PRICE_WIDTH_SINGLETON of Tensor/rh_price_defs.ml     *)
(*   (W {a} = &0).                                                           *)
(* - RH_PRICE_REAL_BETWEEN: the layout is L:(M)layout, the placements are    *)
(*   a, b, z:M->S and the placed layout is tr_tensor_layout_map L z; t in    *)
(*   the unit interval is &0 <= t /\ t <= &1.                                *)
(* - RH_PRICE_JOINT_DIAGRAM, _HAS_CUT_PULL, _HAS_CUT_EXPENSIVE, _PULL_SELF   *)
(*   and _SPLIT_STEP are internal proof steps (not used outside this file).  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/rh_price_joint_coupling.ml";;
needs "Tensor/rh_price_movement.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/rh_price_joint_cut.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Diagrams and the extra wire.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_JOINT_SPLIT_BIJ = prove
 (`!(f:A->B) g s t.
        (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f (g y) = y)
        ==> BIJ f s t`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3 = prove
 (`!X Y Z (Q:idx->bool).
        (!x. x IN ixprod X (ixprod Y Z) ==> Q x) <=>
        (!a b c. a IN X /\ b IN Y /\ c IN Z ==> Q (ixpair a (ixpair b c)))`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD]);;

let RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3L = prove
 (`!X Y Z (Q:idx->bool).
        (!x. x IN ixprod (ixprod X Y) Z ==> Q x) <=>
        (!a b c. a IN X /\ b IN Y /\ c IN Z ==> Q (ixpair (ixpair a b) c))`,
  REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN MESON_TAC[]);;

let RH_PRICE_JOINT_SPLIT_FORALL_IXPROD4 = prove
 (`!X Y Z U (Q:idx->bool).
        (!x. x IN ixprod (ixprod X Y) (ixprod Z U) ==> Q x) <=>
        (!a b c d. a IN X /\ b IN Y /\ c IN Z /\ d IN U
                   ==> Q (ixpair (ixpair a b) (ixpair c d)))`,
  REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN MESON_TAC[]);;

let RH_PRICE_JOINT_SPLIT_IN_IXPROD = prove
 (`!X Y a. a IN ixprod X Y <=>
           ixfst a IN X /\ ixsnd a IN Y /\ ixpair (ixfst a) (ixsnd a) = a`,
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXPAIR_IN_IXPROD]);;

let RH_PRICE_JOINT_SPLIT_V_MUL_LE = prove
 (`!(k:A ring) v a b.
        nonarchimedean_absolute_value k v /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        v a <= &1 /\ v b <= &1
        ==> v (ring_mul k a b) <= &1`,
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE; REAL_LE_MUL2]);;

let RH_PRICE_JOINT_SPLIT_DIAGRAM_SUM = prove
 (`!(k:A ring) A B (TT:idx->A) (f:idx->idx->idx->A) (g:idx->idx->idx->A)
    yy i s t.
        FINITE A /\ FINITE B /\
        (!j. j IN A ==> TT (ixpair j yy) IN ring_carrier k) /\
        (!kk. kk IN B ==> f i s kk IN ring_carrier k) /\
        (!j kk. j IN A /\ kk IN B ==> g j t kk IN ring_carrier k)
        ==> ring_sum k (ixprod A (ixprod B B))
              (\w. ring_mul k
                     (ring_mul k (TT (ixpair (ixfst w) yy))
                        (if ixfst (ixsnd w) = ixsnd (ixsnd w)
                         then ring_1 k else ring_0 k))
                     (ring_mul k (f i s (ixfst (ixsnd w)))
                        (g (ixfst w) t (ixsnd (ixsnd w))))) =
            ring_sum k A
              (\j. ring_mul k (TT (ixpair j yy))
                     (ring_sum k B (\kk. ring_mul k (f i s kk) (g j t kk))))`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`k:A ring`; `A:idx->bool`; `ixprod B B`;
                                  rand(lhs w)] TR_TENSOR_LAYOUT_RING_SUM_IXPROD)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; RING_MUL; TR_TENSOR_LAYOUT_COND_01];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`k:A ring`; `B:idx->bool`; `B:idx->bool`;
                                  rand(lhs w)] TR_TENSOR_LAYOUT_RING_SUM_IXPROD)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXPAIR; RING_MUL; TR_TENSOR_LAYOUT_COND_01];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (B:idx->bool)
      (\kk. ring_mul k ((TT:idx->A) (ixpair j yy))
              (ring_mul k ((f:idx->idx->idx->A) i s kk)
                          ((g:idx->idx->idx->A) j t kk)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k1:idx` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) (B:idx->bool)
        (\k2. if k2 = (k1:idx)
              then ring_mul k ((TT:idx->A) (ixpair j yy))
                     (ring_mul k ((f:idx->idx->idx->A) i s k1)
                                 ((g:idx->idx->idx->A) j t k1))
              else ring_0 k)` THEN
    BETA_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL];
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]];
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]]);;

let RH_PRICE_JOINT_DIAGRAM = prove
 (`!(k:A ring) v (P:flex_price) (L:(S)layout)
    (A:idx->bool) (B:idx->bool) (R:idx->bool) (x:S) (z:S)
    (f:idx->idx->idx->A) (g:idx->idx->idx->A) (TT:idx->A) (U:idx->A).
        rh_flex_price k v P /\ FINITE A /\ FINITE B /\ FINITE R /\
        (!p. p IN ixprod A (tr_tensor_layout_fmt L) ==> TT p IN ring_carrier k) /\
        (!i s kk. i IN A /\ s IN R /\ kk IN B
                  ==> f i s kk IN ring_carrier k /\ v (f i s kk) <= &1) /\
        (!j t kk. j IN A /\ t IN R /\ kk IN B
                  ==> g j t kk IN ring_carrier k /\ v (g j t kk) <= &1) /\
        (!i y s t.
            i IN A /\ y IN tr_tensor_layout_fmt L /\ s IN R /\ t IN R
            ==> U (ixpair (ixpair i y) (ixpair s t)) =
                ring_sum k A
                  (\j. ring_mul k (TT (ixpair j y))
                         (ring_sum k B
                            (\kk. ring_mul k (f i s kk) (g j t kk)))))
        ==> rh_bot_le
              (P (tr_tensor_layout_prod
                    (tr_tensor_layout_prod (tr_tensor_layout_atom x A) L)
                    (tr_tensor_layout_wire x z R)) U)
              (rh_bot_add
                 (P (tr_tensor_layout_prod (tr_tensor_layout_atom z A) L) TT)
                 (P (tr_tensor_layout_wire x z B) (tr_tensor_wire k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_FLEX_PRICE_ULTRA) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_prod (tr_tensor_layout_atom (z:S) A) (L:(S)layout)`;
                 `tr_tensor_layout_wire (x:S) (z:S) B`; `TT:idx->A`;
                 `tr_tensor_wire (k:A ring)`] RH_FLEX_PRICE_VAL_TMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD;
                 TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_WIRE_APPLY;
                 TR_TENSOR_LAYOUT_COND_01];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN MAP_EVERY EXISTS_TAC [`k:A ring`;
    `v:A->real`; `tr_tensor_layout_prod (tr_tensor_layout_atom (z:S) A)
    (tr_tensor_layout_wire (x:S) (z:S) B)`; `\q. ixpair (ixpair (ixfst (ixsnd q)) (ixsnd
    (ixfst (ixfst q)))) (ixsnd (ixsnd q))`; `\q. ring_mul (k:A ring) ((f:idx->idx->idx->A)
    (ixfst (ixfst (ixfst q))) (ixfst (ixsnd (ixfst q))) (ixfst (ixsnd (ixsnd q))))
    ((g:idx->idx->idx->A) (ixfst (ixsnd q)) (ixsnd (ixsnd (ixfst q))) (ixsnd (ixsnd (ixsnd
    q))))`] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_ATOM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD4; TR_TENSOR_TMUL_APPLY;
      TR_TENSOR_WIRE_APPLY; RING_MUL; TR_TENSOR_LAYOUT_COND_01; TR_BASIC_IXPAIR_IN_IXPROD];
    TR_TENSOR_LAYOUT_LOCAL_TAC;
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THENL
     [EXISTS_TAC `x:S`; EXISTS_TAC `z:S`] THEN
    (CONJ_TAC THENL
      [ASM_SIMP_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD;
         TR_TENSOR_LAYOUT_REL_ATOM];
       ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
         RH_PRICE_JOINT_SPLIT_IN_IXPROD]]);
    ASM_SMT_TAC[RH_PRICE_JOINT_SPLIT_IN_IXPROD; RH_PRICE_JOINT_SPLIT_V_MUL_LE];
    ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD4; TR_BASIC_IXPAIR;
      TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY; RH_PRICE_JOINT_SPLIT_DIAGRAM_SUM;
      TR_BASIC_IXPAIR_IN_IXPROD]]);;

let RH_PRICE_JOINT_VAL_FLIP_WIRE = prove
 (`!(k:A ring) v (P:flex_price) (L:(S)layout)
    (a:S) (b:S) (R:idx->bool) (V:idx->A).
        rh_flex_price k v P /\ FINITE R /\
        (!p. p IN ixprod (tr_tensor_layout_fmt L) (ixprod R R)
             ==> V p IN ring_carrier k)
        ==> P (tr_tensor_layout_prod L (tr_tensor_layout_wire a b R))
              (rh_price_joint_flip_wire V) =
            P (tr_tensor_layout_prod L (tr_tensor_layout_wire b a R)) V`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_FLEX_PRICE_VAL_EQUIV THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->real`;
    `\p. ixpair (ixfst p) (ixpair (ixsnd (ixsnd p)) (ixfst (ixsnd p)))`] THEN
  ASM_SIMP_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_ATOM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3; TR_BASIC_IXPAIR;
      rh_price_joint_flip_wire; TR_BASIC_IXPAIR_IN_IXPROD];
    MATCH_MP_TAC RH_PRICE_JOINT_SPLIT_BIJ THEN
    EXISTS_TAC `\p. ixpair (ixfst p) (ixpair (ixsnd (ixsnd p)) (ixfst (ixsnd p)))` THEN
    ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3; TR_BASIC_IXPAIR;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR;
      TR_BASIC_IN_IXPROD];
    REWRITE_TAC[rh_price_joint_flip_wire]]);;

let RH_PRICE_JOINT_REAL_FLIP_WIRE = prove
 (`!(k:A ring) v (P:flex_price) (L:(S)layout)
    (a:S) (b:S) (R:idx->bool) (V:idx->A).
        rh_flex_price k v P /\ FINITE R /\
        (!p. p IN ixprod (tr_tensor_layout_fmt L) (ixprod R R)
             ==> V p IN ring_carrier k)
        ==> rh_flex_price_real P
              (tr_tensor_layout_prod L (tr_tensor_layout_wire a b R))
              (rh_price_joint_flip_wire V) =
            rh_flex_price_real P
              (tr_tensor_layout_prod L (tr_tensor_layout_wire b a R)) V`,
  ASM_SMT_TAC[rh_flex_price_real; RH_PRICE_JOINT_VAL_FLIP_WIRE]);;

let RH_PRICE_JOINT_SPLIT_ASSOC = prove
 (`!(k:A ring) v (P:flex_price) L M N (V:idx->A).
        rh_flex_price k v P /\
        (!p. p IN ixprod (tr_tensor_layout_fmt L)
                    (ixprod (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt N))
             ==> V p IN ring_carrier k)
        ==> P (tr_tensor_layout_prod L (tr_tensor_layout_prod M N)) V =
            P (tr_tensor_layout_prod (tr_tensor_layout_prod L M) N)
              (\q. V (ixpair (ixfst (ixfst q))
                             (ixpair (ixsnd (ixfst q)) (ixsnd q))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_FLEX_PRICE_VAL_EQUIV THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->real`;
    `\p. ixpair (ixpair (ixfst p) (ixfst (ixsnd p))) (ixsnd (ixsnd p))`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_JOINT_SPLIT_BIJ THEN
    EXISTS_TAC `\q. ixpair (ixfst (ixfst q))
                           (ixpair (ixsnd (ixfst q)) (ixsnd q))` THEN
    ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3; RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3L;
      TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    TR_TENSOR_LAYOUT_LOCAL_TAC;
    REWRITE_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3; TR_BASIC_IXPAIR]]);;

let RH_PRICE_JOINT_SPLIT_FLIP_CARRIER = prove
 (`!(k:A ring) X R (V:idx->A).
        (!p. p IN ixprod X (ixprod R R) ==> V p IN ring_carrier k)
        ==> (!p. p IN ixprod X (ixprod R R)
                 ==> rh_price_joint_flip_wire V p IN ring_carrier k)`,
  REWRITE_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3; rh_price_joint_flip_wire;
              TR_BASIC_IXPAIR] THEN MESON_TAC[]);;

let RH_PRICE_JOINT_SPLIT_MOVE_SECOND = prove
 (`!(k:A ring) W v (P:flex_price) (L:(S)layout)
    (R:idx->bool) (V:idx->A) (x:S) c c'.
        rh_price k W v P /\ FINITE R /\
        (!p. p IN ixprod (tr_tensor_layout_fmt L) (ixprod R R)
             ==> V p IN ring_carrier k)
        ==> rh_flex_price_real P
              (tr_tensor_layout_prod L (tr_tensor_layout_wire x c R)) V -
            rh_flex_price_real P
              (tr_tensor_layout_prod L (tr_tensor_layout_wire x c' R)) V
            <= W {c,c'} * lib_rlog(&(CARD R))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN
   `!d. rh_flex_price_real (P:flex_price)
          (tr_tensor_layout_prod L (tr_tensor_layout_wire x d R)) V =
        rh_flex_price_real P
          (tr_tensor_layout_prod
             (tr_tensor_layout_prod L (tr_tensor_layout_atom x R))
             (tr_tensor_layout_atom d R))
          (\q. V (ixpair (ixfst (ixfst q)) (ixpair (ixsnd (ixfst q)) (ixsnd q))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[rh_flex_price_real; tr_tensor_layout_wire] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RH_PRICE_JOINT_SPLIT_ASSOC THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `abs(a - b) <= c ==> a - b <= c`) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_PRICE_MOVE_LEG)) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM] THEN
  UNDISCH_TAC `!p. p IN ixprod (tr_tensor_layout_fmt (L:(S)layout)) (ixprod R R)
                   ==> (V:idx->A) p IN ring_carrier k` THEN
  REWRITE_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3;
              RH_PRICE_JOINT_SPLIT_FORALL_IXPROD3L; TR_BASIC_IXPAIR]);;

let RH_PRICE_JOINT_MOVE_WIRE = prove
 (`!(k:A ring) W v (P:flex_price) (L:(S)layout)
    (R:idx->bool) (V:idx->A) (a:S) b x z.
        rh_price k W v P /\ FINITE R /\
        (!p. p IN ixprod (tr_tensor_layout_fmt L) (ixprod R R)
             ==> V p IN ring_carrier k)
        ==> rh_flex_price_real P
              (tr_tensor_layout_prod L (tr_tensor_layout_wire a b R)) V <=
            rh_flex_price_real P
              (tr_tensor_layout_prod L (tr_tensor_layout_wire x z R)) V +
            (W {a,x} + W {z,b}) * lib_rlog(&(CARD R))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `L:(S)layout`;
                 `R:idx->bool`; `V:idx->A`; `x:S`; `b:S`; `z:S`]
         RH_PRICE_JOINT_SPLIT_MOVE_SECOND) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `L:(S)layout`;
                 `R:idx->bool`; `rh_price_joint_flip_wire (V:idx->A)`;
                 `b:S`; `a:S`; `x:S`] RH_PRICE_JOINT_SPLIT_MOVE_SECOND) THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (L:(S)layout)`;
                 `R:idx->bool`; `V:idx->A`]
         RH_PRICE_JOINT_SPLIT_FLIP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RH_PRICE_JOINT_REAL_FLIP_WIRE; SET_RULE `{z:S,b} = {b,z}`]);;

let RH_PRICE_JOINT_SPLIT_KEY = prove
 (`!(k:A ring) W v (P:flex_price) (L:(S)layout)
    (A:idx->bool) (R:idx->bool) (B:idx->bool) (TT:idx->A) (U:idx->A)
    (f:idx->idx->idx->A) (g:idx->idx->idx->A) (a:S) b x z.
        rh_price k W v P /\ FINITE A /\ FINITE R /\ FINITE B /\ ~(B = {}) /\
        (!p. p IN ixprod A (tr_tensor_layout_fmt L) ==> TT p IN ring_carrier k) /\
        (?p. p IN ixprod A (tr_tensor_layout_fmt L) /\ ~(TT p = ring_0 k)) /\
        (?p. p IN ixprod (ixprod A (tr_tensor_layout_fmt L)) (ixprod R R) /\
             ~(U p = ring_0 k)) /\
        (!i s kk. i IN A /\ s IN R /\ kk IN B
                  ==> f i s kk IN ring_carrier k /\ v (f i s kk) <= &1) /\
        (!j t kk. j IN A /\ t IN R /\ kk IN B
                  ==> g j t kk IN ring_carrier k /\ v (g j t kk) <= &1) /\
        (!i y s t.
            i IN A /\ y IN tr_tensor_layout_fmt L /\ s IN R /\ t IN R
            ==> U (ixpair (ixpair i y) (ixpair s t)) =
                ring_sum k A
                  (\j. ring_mul k (TT (ixpair j y))
                         (ring_sum k B
                            (\kk. ring_mul k (f i s kk) (g j t kk)))))
        ==> rh_flex_price_real P
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod (tr_tensor_layout_atom x A) L)
                 (tr_tensor_layout_wire a b R)) U <=
            rh_flex_price_real P
              (tr_tensor_layout_prod (tr_tensor_layout_atom z A) L) TT +
            W {x,z} * log(&(CARD B)) +
            (W {a,x} + W {z,b}) * lib_rlog(&(CARD R))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN `!p. p IN ixprod (ixprod A (tr_tensor_layout_fmt (L:(S)layout)))
                              (ixprod R R)
                    ==> (U:idx->A) p IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD4; RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_prod (tr_tensor_layout_atom (x:S) A)
                    (L:(S)layout)`;
                 `R:idx->bool`; `U:idx->A`; `a:S`; `b:S`; `x:S`; `z:S`]
         RH_PRICE_JOINT_MOVE_WIRE) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= t + c ==> x <= y + d ==> x <= t + c + d`) THEN
  MP_TAC(SPEC_ALL RH_PRICE_JOINT_DIAGRAM) THEN
  ASM_SMT_TAC[RH_PRICE_VAL_WIRE; RH_FLEX_PRICE_VAL_EQ_REAL;
    tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    RH_BOT_ADD; RH_BOT_LE]);;

let RH_PRICE_JOINT_HAS_CUT_PULL = prove
 (`!(k:A ring) W v (P:flex_price) (L:(S)layout)
    (A:idx->bool) (R:idx->bool) (TT:idx->A) (U:idx->A) (a:S) b c x t.
        rh_price k W v P /\ FINITE A /\ FINITE R /\
        (!p. p IN ixprod A (tr_tensor_layout_fmt L) ==> TT p IN ring_carrier k) /\
        (?p. p IN ixprod A (tr_tensor_layout_fmt L) /\ ~(TT p = ring_0 k)) /\
        (?p. p IN ixprod (ixprod A (tr_tensor_layout_fmt L)) (ixprod R R) /\
             ~(U p = ring_0 k)) /\
        rh_price_joint_has_cut k v A (tr_tensor_layout_fmt L) R TT U
          (W {a,b}) c /\
        t <= &1 /\ rh_price_joint_between (\u w. W {u,w}) a b x t
        ==> rh_flex_price_real P
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod (tr_tensor_layout_atom x A) L)
                 (tr_tensor_layout_wire a b R)) U -
            W {a,b} * log(&(CARD R)) <=
            rh_flex_price_real P
              (tr_tensor_layout_prod (tr_tensor_layout_atom x A) L) TT /\
            rh_flex_price_real P
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod (tr_tensor_layout_atom x A) L)
                 (tr_tensor_layout_wire a b R)) U -
            W {a,b} * log(&(CARD R)) <=
            rh_flex_price_real P
              (tr_tensor_layout_prod (tr_tensor_layout_atom b A) L) TT +
            (&1 - t) * c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_exists o concl) o
    REWRITE_RULE[rh_price_joint_has_cut]) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:idx->bool` (X_CHOOSE_THEN `f:idx->idx->idx->A`
    (X_CHOOSE_THEN `g:idx->idx->idx->A` STRIP_ASSUME_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_joint_between]) THEN
  SUBGOAL_THEN `!u:S. W {u,u} = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SET_RULE `{u:S,u} = {u}`; RH_PRICE_WIDTH_SINGLETON];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `L:(S)layout`;
                 `A:idx->bool`; `R:idx->bool`; `B:idx->bool`; `TT:idx->A`;
                 `U:idx->A`; `f:idx->idx->idx->A`; `g:idx->idx->idx->A`;
                 `a:S`; `b:S`; `x:S`] RH_PRICE_JOINT_SPLIT_KEY) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:S`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:S`) THEN
  MP_TAC(ISPECL [`&1 - t`; `W {a:S,b} * (log(&(CARD(B:idx->bool))) -
                                         log(&(CARD(R:idx->bool))))`; `c:real`]
         REAL_LE_LMUL) THEN
  ASM_SMT_TAC[LIB_RLOG_POS; CARD_EQ_0; RH_PRICE_JOINT_SPLIT_IN_IXPROD]);;

(* ------------------------------------------------------------------------- *)
(* Placements and billable landscapes.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_price_joint_site = new_recursive_definition sum_RECURSION
 `(!(z:M->S) a. rh_price_joint_site z (INL a) = a) /\
  (!(z:M->S) i. rh_price_joint_site z (INR i) = z i)`;;

let rh_price_joint_placed = new_definition
 `rh_price_joint_placed (L:(S+M)layout) (z:M->S) =
    tr_tensor_layout_map L (rh_price_joint_site z)`;;

let rh_price_joint_billable = new_definition
 `rh_price_joint_billable (k:A ring) (P:flex_price)
                          (f:(M->S)->real) <=>
    ?(L:(S+M)layout) (TT:idx->A) kappa r.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        &0 < kappa /\
        !z. P (rh_price_joint_placed L z) TT = SOME(kappa * f z + r)`;;

let RH_PRICE_JOINT_PLACED_UPDATE = prove
 (`!(L:(S+M)layout) (z:M->S) i b.
        ~(INR i IN tr_tensor_layout_supp L)
        ==> rh_price_joint_placed L (\j. if j = i then b else z j) =
            rh_price_joint_placed L z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_joint_placed] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_MAP_CONGR THEN
  ASM_SMT_TAC[FORALL_SUM_THM; rh_price_joint_site]);;

let RH_PRICE_JOINT_SPLIT_FMT_PLACED = prove
 (`!(L:(S+M)layout) z.
        tr_tensor_layout_fmt (rh_price_joint_placed L z) =
        tr_tensor_layout_fmt L`,
  REWRITE_TAC[rh_price_joint_placed; TR_TENSOR_LAYOUT_REL_MAP]);;

let RH_PRICE_JOINT_SPLIT_PLACED_PROD = prove
 (`!(L:(S+M)layout) (A:idx->bool) (R:idx->bool) i a b (z:M->S).
        FINITE A /\ FINITE R
        ==> rh_price_joint_placed
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod (tr_tensor_layout_atom (INR i) A) L)
                 (tr_tensor_layout_wire (INL a) (INL b) R)) z =
            tr_tensor_layout_prod
              (tr_tensor_layout_prod (tr_tensor_layout_atom (z i) A)
                 (rh_price_joint_placed L z))
              (tr_tensor_layout_wire a b R)`,
  SIMP_TAC[rh_price_joint_placed; tr_tensor_layout_wire;
           TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_MAP_ATOM;
           rh_price_joint_site]);;

let RH_PRICE_JOINT_HAS_CUT_EXPENSIVE = prove
 (`!(k:A ring) W v (P:flex_price) (L:(S+M)layout)
    (A:idx->bool) (R:idx->bool) (TT:idx->A) (U:idx->A) (f:(M->S)->real)
    i a b c e kappa r z0.
        rh_price k W v P /\ FINITE A /\ FINITE R /\
        (!p. p IN ixprod A (tr_tensor_layout_fmt L) ==> TT p IN ring_carrier k) /\
        &0 < kappa /\
        (?p. p IN ixprod A (tr_tensor_layout_fmt L) /\ ~(TT p = ring_0 k)) /\
        ~(INR i IN tr_tensor_layout_supp L) /\
        (!z. rh_flex_price_real P
               (tr_tensor_layout_prod (tr_tensor_layout_atom (z i) A)
                  (rh_price_joint_placed L z)) TT = kappa * f z + r) /\
        rh_price_joint_has_cut k v A (tr_tensor_layout_fmt L) R TT U
          (W {a,b}) (kappa * c) /\
        rh_bot_le
          (SOME(kappa * (f z0 - e) + r + W {a,b} * log(&(CARD R))))
          (P (tr_tensor_layout_prod
                (tr_tensor_layout_prod (tr_tensor_layout_atom (z0 i) A)
                   (rh_price_joint_placed L z0))
                (tr_tensor_layout_wire a b R)) U)
        ==> ?g. rh_price_joint_billable k P g /\ f z0 <= g z0 + e /\
                rh_price_joint_pull (\u w. W {u,w}) i a b c f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN
   `!z. tr_tensor_layout_fmt
          (tr_tensor_layout_prod
             (tr_tensor_layout_prod (tr_tensor_layout_atom ((z:M->S) i) A)
                (rh_price_joint_placed L z))
             (tr_tensor_layout_wire a b R)) =
        ixprod (ixprod A (tr_tensor_layout_fmt (L:(S+M)layout))) (ixprod R R)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
                 tr_tensor_layout_wire; RH_PRICE_JOINT_SPLIT_FMT_PLACED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ixprod (ixprod A (tr_tensor_layout_fmt (L:(S+M)layout))) (ixprod R R)
        ==> (U:idx->A) p IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> let h,_ = strip_comb (concl th) in
      is_const h && fst(dest_const h) = "rh_price_joint_has_cut")) THEN
    REWRITE_TAC[rh_price_joint_has_cut; RH_PRICE_JOINT_SPLIT_FORALL_IXPROD4] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. (P:flex_price)
          (tr_tensor_layout_prod
             (tr_tensor_layout_prod (tr_tensor_layout_atom ((z:M->S) i) A)
                (rh_price_joint_placed (L:(S+M)layout) z))
             (tr_tensor_layout_wire (a:S) b R)) U =
        SOME(rh_flex_price_real P
               (tr_tensor_layout_prod
                  (tr_tensor_layout_prod (tr_tensor_layout_atom (z i) A)
                     (rh_price_joint_placed L z))
                  (tr_tensor_layout_wire a b R)) U)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; RH_FLEX_PRICE_VAL_EQ_BOT; RH_BOT_LE];
    ALL_TAC] THEN
  ABBREV_TAC `r1 = r + W {a:S,b} * log(&(CARD(R:idx->bool)))` THEN
  EXISTS_TAC
   `\z. (rh_flex_price_real (P:flex_price)
           (tr_tensor_layout_prod
              (tr_tensor_layout_prod (tr_tensor_layout_atom ((z:M->S) i) A)
                 (rh_price_joint_placed (L:(S+M)layout) z))
              (tr_tensor_layout_wire (a:S) b R)) U - r1) / kappa` THEN
  SUBGOAL_THEN `!x. kappa * (x - r1) / kappa + r1 = x` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = (a * c) * b`] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_price_joint_billable] THEN
    MAP_EVERY EXISTS_TAC
     [`tr_tensor_layout_prod
         (tr_tensor_layout_prod (tr_tensor_layout_atom (INR i) A) L)
         (tr_tensor_layout_wire (INL a) (INL b) R):(S+M)layout`;
      `U:idx->A`; `kappa:real`; `r1:real`] THEN
    ASM_SMT_TAC[RH_PRICE_JOINT_SPLIT_PLACED_PROD; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_ATOM; tr_tensor_layout_wire];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> let h,_ = strip_comb (concl th) in
      is_const h && fst(dest_const h) = "rh_bot_le")) THEN
    ASM_SIMP_TAC[RH_BOT_LE] THEN
    SPEC_TAC(`rh_flex_price_real (P:flex_price)
                (tr_tensor_layout_prod
                   (tr_tensor_layout_prod (tr_tensor_layout_atom ((z0:M->S) i) A)
                      (rh_price_joint_placed (L:(S+M)layout) z0))
                   (tr_tensor_layout_wire (a:S) b R)) U`,`y:real`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `f - e <= g ==> f <= g + e`) THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[rh_price_joint_pull] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`; `P:flex_price`;
                 `rh_price_joint_placed (L:(S+M)layout) (z:M->S)`;
                 `A:idx->bool`; `R:idx->bool`; `TT:idx->A`; `U:idx->A`;
                 `a:S`; `b:S`; `kappa * c`; `(z:M->S) i`; `t:real`]
         RH_PRICE_JOINT_HAS_CUT_PULL) THEN
  ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_FMT_PLACED] THEN
  FIRST_ASSUM(MP_TAC o SPEC `\j. if j = i then b else (z:M->S) j` o
    check (fun th -> let bd = snd(strip_forall(concl th)) in
                     is_eq bd && can (find_term ((=) `kappa:real`)) (rand bd))) THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[RH_PRICE_JOINT_PLACED_UPDATE] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; RH_FLEX_PRICE_VAL_EQ_BOT]);;

let RH_PRICE_JOINT_PULL_SELF = prove
 (`!(k:A ring) W v (P:flex_price) (L:(S+M)layout)
    (A:idx->bool) (TT:idx->A) (f:(M->S)->real) i a b c kappa r.
        rh_price k W v P /\ FINITE A /\
        (!p. p IN ixprod A (tr_tensor_layout_fmt L) ==> TT p IN ring_carrier k) /\
        &0 < kappa /\ ~(INR i IN tr_tensor_layout_supp L) /\
        (!z. rh_flex_price_real P
               (tr_tensor_layout_prod (tr_tensor_layout_atom (z i) A)
                  (rh_price_joint_placed L z)) TT = kappa * f z + r) /\
        W {a,b} * lib_rlog(&(CARD A)) <= kappa * c
        ==> rh_price_joint_pull (\u w. W {u,w}) i a b c f f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_price_joint_pull; rh_price_joint_between; REAL_LE_REFL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `A:idx->bool`;
                 `rh_price_joint_placed (L:(S+M)layout) (z:M->S)`; `TT:idx->A`;
                 `(z:M->S) i`; `b:S`] RH_PRICE_MOVE_LEG_LEFT) THEN
  ASM_REWRITE_TAC[RH_PRICE_JOINT_SPLIT_FMT_PLACED] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `\j. if j = i then b else (z:M->S) j` th) THEN
    MP_TAC(SPEC `z:M->S` th)) THEN
  ASM_SIMP_TAC[RH_PRICE_JOINT_PLACED_UPDATE] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ
    (ASSUME `&0 < kappa`))] THEN
  MP_TAC(ISPECL [`&1 - t`; `W {a:S,b} * lib_rlog(&(CARD(A:idx->bool)))`;
                 `kappa * c`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[]);;

let RH_PRICE_JOINT_SPLIT_MAX_LEMMA = prove
 (`!a c X Y.
        rh_bot_le (SOME a) (rh_bot_add (rh_bot_max X Y) (SOME c))
        ==> rh_bot_le (SOME(a - c)) X \/ rh_bot_le (SOME(a - c)) Y`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`X:real option`,`X:real option`) THEN
  SPEC_TAC(`Y:real option`,`Y:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_MAX; RH_BOT_ADD; RH_BOT_LE] THEN
  REAL_ARITH_TAC);;

let RH_PRICE_JOINT_SPLIT_LE_SOME_MONO = prove
 (`!a Z. rh_bot_le (SOME a) Z ==> !b. b <= a ==> rh_bot_le (SOME b) Z`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE] THEN REAL_ARITH_TAC);;

let RH_PRICE_JOINT_SPLIT_STEP = prove
 (`!(k:A ring) W v (P:flex_price) (L:(S+M)layout)
    (A:idx->bool) (TT:idx->A) (f:(M->S)->real) i a b c e kappa r z0 s.
        rh_price k W v P /\ FINITE A /\ ~(A = {}) /\
        (!p. p IN ixprod A (tr_tensor_layout_fmt L) ==> TT p IN ring_carrier k) /\
        rh_price_joint_billable k P f /\ &0 < e /\ &0 < kappa /\
        ~(INR i IN tr_tensor_layout_supp L) /\
        (!z. P (tr_tensor_layout_prod (tr_tensor_layout_atom (z i) A)
                  (rh_price_joint_placed L z)) TT =
             SOME(kappa * f z + r)) /\
        FINITE s /\ a IN s /\ b IN s /\
        tr_tensor_layout_supp
          (tr_tensor_layout_prod (tr_tensor_layout_atom (z0 i) A)
             (rh_price_joint_placed L z0)) SUBSET s /\
        W s * log(&2) <= kappa * e
        ==> ?g. rh_price_joint_billable k P g /\ f z0 <= g z0 + e /\
                (rh_price_joint_pull (\u w. W {u,w}) i a b c f g \/
                 rh_price_joint_pull (\u w. W {u,w}) i b a (--c) f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RH_PRICE_SETTING_TAC THEN
  SUBGOAL_THEN
   `!z. rh_flex_price_real (P:flex_price)
          (tr_tensor_layout_prod (tr_tensor_layout_atom ((z:M->S) i) A)
             (rh_price_joint_placed (L:(S+M)layout) z)) TT =
        kappa * f z + r`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_flex_price_real; rh_bot_unbot]; ALL_TAC] THEN
  SUBGOAL_THEN `?p. p IN ixprod A (tr_tensor_layout_fmt (L:(S+M)layout)) /\
                    ~((TT:idx->A) p = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; TR_TENSOR_LAYOUT_REL_PROD;
     TR_TENSOR_LAYOUT_REL_ATOM; RH_PRICE_JOINT_SPLIT_FMT_PLACED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W:(S->bool)->real) {b,a} = W {a,b}` ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_AC]; ALL_TAC] THEN
  SUBGOAL_THEN `lib_rlog(&(CARD(A:idx->bool))) = log(&(CARD A))` ASSUME_TAC THENL
   [ASM_SMT_TAC[LIB_RLOG_POS; CARD_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c. W {a:S,b} * lib_rlog(&(CARD(A:idx->bool))) <= kappa * c
            ==> rh_price_joint_pull (\u w. W {u,w}) (i:M) a b c (f:(M->S)->real) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_JOINT_PULL_SELF THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `W {a:S,b} * lib_rlog(&(CARD(A:idx->bool))) <= kappa * c` THENL
   [EXISTS_TAC `f:(M->S)->real` THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `W {b:S,a} * lib_rlog(&(CARD(A:idx->bool))) <= kappa * --c` THENL
   [EXISTS_TAC `f:(M->S)->real` THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `A:idx->bool`;
                 `tr_tensor_layout_fmt (L:(S+M)layout)`; `TT:idx->A`;
                 `(W:(S->bool)->real) {a,b}`; `kappa * c`] RH_PRICE_JOINT_CUT) THEN
  ANTS_TAC THENL
   [
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:idx->bool` (X_CHOOSE_THEN `U:idx->A`
    (X_CHOOSE_THEN `V:idx->A` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `L0 = tr_tensor_layout_prod
                     (tr_tensor_layout_atom ((z0:M->S) i) A)
                     (rh_price_joint_placed (L:(S+M)layout) z0)` THEN
  SUBGOAL_THEN `tr_tensor_layout_fmt (L0:(S)layout) =
                ixprod A (tr_tensor_layout_fmt (L:(S+M)layout))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
     RH_PRICE_JOINT_SPLIT_FMT_PLACED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `s:S->bool`;
                 `tr_tensor_layout_prod (L0:(S)layout)
                    (tr_tensor_layout_wire (a:S) b R)`;
                 `U:idx->A`; `rh_price_joint_flip_wire (V:idx->A)`]
         RH_PRICE_VAL_ADD_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
                 TR_TENSOR_LAYOUT_REL_ATOM] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(a:S) IN s` THEN SET_TAC[];
      MP_TAC(ISPECL [`L0:(S)layout`; `tr_tensor_layout_wire (a:S) b R`]
             TR_TENSOR_LAYOUT_SUPP_PROD) THEN
      MP_TAC(ISPECL [`tr_tensor_layout_atom (a:S) (R:idx->bool)`;
                     `tr_tensor_layout_atom (b:S) (R:idx->bool)`]
             TR_TENSOR_LAYOUT_SUPP_PROD) THEN
      MP_TAC(ISPECL [`a:S`; `R:idx->bool`] TR_TENSOR_LAYOUT_SUPP_ATOM) THEN
      MP_TAC(ISPECL [`b:S`; `R:idx->bool`] TR_TENSOR_LAYOUT_SUPP_ATOM) THEN
      UNDISCH_TAC `(a:S) IN s` THEN UNDISCH_TAC `(b:S) IN s` THEN
      UNDISCH_TAC `tr_tensor_layout_supp (L0:(S)layout) SUBSET s` THEN
      ASM_REWRITE_TAC[tr_tensor_layout_wire] THEN SET_TAC[];
      MATCH_MP_TAC RH_PRICE_JOINT_SPLIT_FLIP_CARRIER THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:flex_price)
      (tr_tensor_layout_prod L0 (tr_tensor_layout_wire a b R))
      (\x. ring_add k ((U:idx->A) x) (rh_price_joint_flip_wire V x)) =
    SOME(kappa * f (z0:M->S) + r + W {a,b} * log(&(CARD(R:idx->bool))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(P:flex_price)
        (tr_tensor_layout_prod L0 (tr_tensor_layout_wire a b R))
        (tr_tensor_tmul k (TT:idx->A) (tr_tensor_wire k))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] RH_FLEX_PRICE_CONGR)) THEN
      ASM_SIMP_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
                   TR_TENSOR_LAYOUT_REL_ATOM] THEN
      REWRITE_TAC[RH_PRICE_JOINT_SPLIT_FORALL_IXPROD4; TR_TENSOR_TMUL_APPLY;
                  TR_TENSOR_WIRE_APPLY] THEN
      ASM_SIMP_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01; TR_BASIC_IXPAIR_IN_IXPROD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                   `L0:(S)layout`; `tr_tensor_layout_wire (a:S) b R`; `TT:idx->A`;
                   `tr_tensor_wire (k:A ring)`] RH_FLEX_PRICE_VAL_TMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_WIRE_APPLY;
                   TR_TENSOR_LAYOUT_COND_01];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RH_PRICE_VAL_WIRE; RH_BOT_ADD];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_PRICE_JOINT_VAL_FLIP_WIRE) th]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_PRICE_JOINT_SPLIT_LE_SOME_MONO) THEN
  DISCH_THEN(MP_TAC o SPEC
    `(kappa * (f (z0:M->S) - e) + r + W {a:S,b} * log(&(CARD(R:idx->bool)))) +
     W s * log(&2)`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_PRICE_JOINT_SPLIT_MAX_LEMMA) THEN
  REWRITE_TAC[REAL_ARITH `(x + y) - y:real = x`] THEN
  ASM_SMT_TAC[RH_PRICE_JOINT_HAS_CUT_EXPENSIVE; REAL_MUL_RNEG]);;

(* ------------------------------------------------------------------------- *)
(* Billable landscapes split; joint convexity.                               *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_JOINT_SPLIT_PLACED_POW = prove
 (`!(L:(S+M)layout) n z.
        rh_price_joint_placed (tr_tensor_layout_pow L n) z =
        tr_tensor_layout_pow (rh_price_joint_placed L z) n`,
  SIMP_TAC[rh_price_joint_placed; tr_tensor_layout_pow;
           TR_TENSOR_LAYOUT_MAP_PI; FINITE_NUMSEG_LT]);;

let RH_PRICE_JOINT_SPLIT_PLACED_COMAP = prove
 (`!(R:(S+M)layout) (A:idx->bool) Y e i (z:M->S).
        FINITE A /\
        BIJ e Y (ixprod A (tr_tensor_layout_fmt R))
        ==> rh_price_joint_placed
              (tr_tensor_layout_comap Y
                 (tr_tensor_layout_prod (tr_tensor_layout_atom (INR i) A) R) e) z =
            tr_tensor_layout_comap Y
              (tr_tensor_layout_prod (tr_tensor_layout_atom (z i) A)
                 (rh_price_joint_placed R z)) e`,
  ASM_SMT_TAC[rh_price_joint_placed; TR_TENSOR_LAYOUT_MAP_COMAP; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_MAP_ATOM;
    rh_price_joint_site]);;

let RH_PRICE_JOINT_SPLIT_INVERSE = prove
 (`!(e:A->B) Y X.
        BIJ e Y X
        ==> ?e'. (!p. p IN X ==> e' p IN Y /\ e (e' p) = p) /\
                 (!x. x IN Y ==> e' (e x) = x)`,
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let RH_PRICE_JOINT_SPLIT_POW_VAL = prove
 (`!(k:A ring) v (P:flex_price) (L:(S+M)layout)
    (R:(S+M)layout) (A:idx->bool) (TT:idx->A) e1 e1' n i kappa r
    (f:(M->S)->real).
        rh_flex_price k v P /\ FINITE A /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        BIJ e1 (tr_tensor_layout_fmt (tr_tensor_layout_pow L n))
               (ixprod A (tr_tensor_layout_fmt R)) /\
        (!p. p IN ixprod A (tr_tensor_layout_fmt R)
             ==> e1' p IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n) /\
                 e1 (e1' p) = p) /\
        (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
             ==> e1' (e1 x) = x) /\
        (!z. tr_tensor_layout_pow (rh_price_joint_placed L z) n =
             tr_tensor_layout_comap
               (tr_tensor_layout_fmt (tr_tensor_layout_pow L n))
               (tr_tensor_layout_prod (tr_tensor_layout_atom (z i) A)
                  (rh_price_joint_placed R z)) e1) /\
        (!z. P (rh_price_joint_placed L z) TT = SOME(kappa * f z + r))
        ==> !z. P (tr_tensor_layout_prod (tr_tensor_layout_atom (z i) A)
                     (rh_price_joint_placed R z))
                  (\p. tr_tensor_tpow k TT n (e1' p)) =
                SOME((&n * kappa) * f z + &n * r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:M->S` THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_prod (tr_tensor_layout_atom ((z:M->S) i) A)
                    (rh_price_joint_placed (R:(S+M)layout) z)`;
                 `\p. tr_tensor_tpow k (TT:idx->A) n ((e1':idx->idx) p)`;
                 `tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(S+M)layout) n)`;
                 `e1:idx->idx`] RH_FLEX_PRICE_VAL_COMAP) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
               RH_PRICE_JOINT_SPLIT_FMT_PLACED; TR_TENSOR_TPOW_APPLY;
               RING_PRODUCT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:M->S` o check (fun th ->
    is_forall(concl th) && is_eq(snd(strip_forall(concl th))) &&
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "tr_tensor_layout_comap"))
        (concl th))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `(P:flex_price)
      (tr_tensor_layout_pow (rh_price_joint_placed (L:(S+M)layout) (z:M->S)) n)
      (tr_tensor_tpow k (TT:idx->A) n)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] RH_FLEX_PRICE_CONGR)) THEN
    ASM_SIMP_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT; TR_TENSOR_LAYOUT_REL_POW;
      RH_PRICE_JOINT_SPLIT_FMT_PLACED];
    ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TPOW; RH_PRICE_JOINT_SPLIT_FMT_PLACED]THEN
    ASM_SMT_TAC[RH_SOFT_BOT_NSMUL_SOME]]);;

let RH_PRICE_JOINT_SPLITS = prove
 (`!(k:A ring) W v (P:flex_price).
        rh_price k W v P
        ==> rh_price_joint_splits (\a b. W {a,b})
              (rh_price_joint_billable k P:((M->S)->real)->bool)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  REWRITE_TAC[rh_price_joint_splits] THEN
  X_GEN_TAC `f:(M->S)->real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:M`; `a:S`; `b:S`; `z0:M->S`; `c:real`; `e:real`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[rh_price_joint_billable] o
    check (fun th -> let h,_ = strip_comb (concl th) in
                     is_const h && fst(dest_const h) = "rh_price_joint_billable")) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(S+M)layout` (X_CHOOSE_THEN `TT:idx->A`
    (X_CHOOSE_THEN `kappa:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `?x. x IN tr_tensor_layout_fmt (L:(S+M)layout) /\
                    ~((TT:idx->A) x = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RH_PRICE_JOINT_SPLIT_FMT_PLACED]; ALL_TAC] THEN
  ABBREV_TAC `s = (a:S) INSERT b INSERT
                  tr_tensor_layout_supp (rh_price_joint_placed (L:(S+M)layout) z0)` THEN
  SUBGOAL_THEN `FINITE (s:S->bool) /\ (a:S) IN s /\ (b:S) IN s /\
                tr_tensor_layout_supp (rh_price_joint_placed (L:(S+M)layout) z0)
                SUBSET s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP]; ALL_TAC] THEN
  MP_TAC(SPEC `((W:(S->bool)->real) s * log(&2)) / (kappa * e)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
  ABBREV_TAC `n = n0 + 1` THEN
  SUBGOAL_THEN `&0 < &n /\
                (W:(S->bool)->real) s * log(&2) <= (&n * kappa) * e`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_layout_pow (L:(S+M)layout) n`; `INR i:S+M`]
         TR_TENSOR_LAYOUT_EXISTS_SPLIT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW; ixpow; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `ixfun {j | j < n} (\j:num. x:idx)` THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ABBREV_TAC `Y = tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(S+M)layout) n)` THEN
  DISCH_THEN(X_CHOOSE_THEN `A:idx->bool` (X_CHOOSE_THEN `R:(S+M)layout`
    (X_CHOOSE_THEN `e1:idx->idx` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!z. tr_tensor_layout_pow (rh_price_joint_placed (L:(S+M)layout) z) n =
        tr_tensor_layout_comap Y
          (tr_tensor_layout_prod (tr_tensor_layout_atom ((z:M->S) i) A)
             (rh_price_joint_placed R z)) e1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_JOINT_SPLIT_PLACED_POW; RH_PRICE_JOINT_SPLIT_PLACED_COMAP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    (let l = lhs(concl th) in
     let h,_ = strip_comb l in
     is_const h && fst(dest_const h) = "tr_tensor_layout_pow"))) THEN
  MP_TAC(ISPECL [`e1:idx->idx`; `Y:idx->bool`;
                 `ixprod A (tr_tensor_layout_fmt (R:(S+M)layout))`]
         RH_PRICE_JOINT_SPLIT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1':idx->idx` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
    `P:flex_price`; `R:(S+M)layout`; `A:idx->bool`;
    `\p. tr_tensor_tpow k (TT:idx->A) n ((e1':idx->idx) p)`;
    `f:(M->S)->real`; `i:M`; `a:S`; `b:S`; `c:real`; `e:real`;
    `&n * kappa`; `&n * r`; `z0:M->S`; `s:S->bool`]
   RH_PRICE_JOINT_SPLIT_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [ASM_SIMP_TAC[REAL_LT_MUL] THEN NO_TAC;
      MP_TAC(SPEC_ALL RH_PRICE_JOINT_SPLIT_POW_VAL) THEN
      ASM_REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN NO_TAC;
      MP_TAC(ISPECL [`Y:idx->bool`;
                     `tr_tensor_layout_prod (tr_tensor_layout_atom ((z0:M->S) i) A)
                        (rh_price_joint_placed (R:(S+M)layout) z0)`;
                     `e1:idx->idx`] TR_TENSOR_LAYOUT_SUPP_COMAP) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
                     RH_PRICE_JOINT_SPLIT_FMT_PLACED];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(SPEC `z0:M->S` th)]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "tr_tensor_layout_comap"))
              (concl th))) THEN
      TRANS_TAC SUBSET_TRANS `tr_tensor_layout_supp (rh_price_joint_placed (L:(S+M)layout)
        (z0:M->S))` THEN
      ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_SUPP_POW] THEN NO_TAC];
    DISCH_THEN MATCH_ACCEPT_TAC]);;

let RH_PRICE_REAL_BETWEEN = prove
 (`!(k:A ring) W v (P:flex_price) (L:(M)layout) TT
    (a:M->S) b z t.
        rh_price k W v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        &0 <= t /\ t <= &1 /\
        (!i. i IN tr_tensor_layout_supp L
             ==> W {a i, z i} = t * W {a i, b i} /\
                 W {z i, b i} = (&1 - t) * W {a i, b i})
        ==> rh_flex_price_real P (tr_tensor_layout_map L z) TT <=
            (&1 - t) * rh_flex_price_real P (tr_tensor_layout_map L a) TT +
            t * rh_flex_price_real P (tr_tensor_layout_map L b) TT`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(M)layout)
                     ==> (TT:idx->A) x = ring_0 k` THENL
   [ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_VAL_EQ_BOT; TR_TENSOR_LAYOUT_REL_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_joint_billable k P
      (\x:M->S. rh_flex_price_real (P:flex_price)
                  (tr_tensor_layout_map (L:(M)layout) x) TT)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_price_joint_billable] THEN
    MAP_EVERY EXISTS_TAC [`tr_tensor_layout_map (L:(M)layout) (INR:M->S+M)`;
                          `TT:idx->A`; `&1`; `&0`] THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP; REAL_LT_01; REAL_MUL_LID;
                    REAL_ADD_RID] THEN
    X_GEN_TAC `x:M->S` THEN
    REWRITE_TAC[rh_price_joint_placed; GSYM(CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_MAP_COMP));
                rh_price_joint_site; ETA_AX] THEN
    ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; TR_TENSOR_LAYOUT_REL_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:M->S. tr_tensor_layout_map (L:(M)layout)
               (\i. if i IN tr_tensor_layout_supp L then q i else z i) =
             tr_tensor_layout_map L q`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_MAP_CONGR THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u w:S. (W:(S->bool)->real) {u,w}`;
    `rh_price_joint_billable k (P:flex_price) :((M->S)->real)->bool`;
    `\x:M->S. rh_flex_price_real (P:flex_price)
                (tr_tensor_layout_map (L:(M)layout) x) TT`;
    `tr_tensor_layout_supp (L:(M)layout)`; `t:real`;
    `\i. if i IN tr_tensor_layout_supp (L:(M)layout) then (a:M->S) i else z i`;
    `\i. if i IN tr_tensor_layout_supp (L:(M)layout) then (b:M->S) i else z i`;
    `z:M->S`] RH_PRICE_JOINT_SPLITS_JOINT) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_PRICE_JOINT_SPLITS];
      ASM_SMT_TAC[INSERT_AC; RH_PRICE_WIDTH_SINGLETON];
      REWRITE_TAC[INSERT_AC];
      X_GEN_TAC `i:M` THEN REWRITE_TAC[rh_price_joint_between] THEN
      ASM_SMT_TAC[INSERT_AC; RH_PRICE_WIDTH_SINGLETON];
      SIMP_TAC[]];
    REWRITE_TAC[]]);;
