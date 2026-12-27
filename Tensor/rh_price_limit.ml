(* ========================================================================= *)
(* Pointwise limits of prices along a model. A model is a family of maps     *)
(* ph i : A -> F i (fields F i) that satisfy the ring laws eventually along  *)
(* a net, on each pair of elements; it transfers finite sums, products,      *)
(* pure tensors and kernel identities eventually (RH_PRICE_MODEL_SUM,        *)
(* _PROD, _PURE, _TRANSFER). Absolute values w i track v when                *)
(* w i (ph i x) = v x eventually; stable values give a tracked absolute      *)
(* value (RH_PRICE_MODEL_TRACK_OF_STABLE). Flexible prices are closed under  *)
(* pointwise limits along a model (RH_PRICE_MODEL_FLEX_PRICE), real values   *)
(* converge with the prices (RH_PRICE_CONVERGES_REAL), and along an          *)
(* ultrafilter every family of prices (cold prices) has a limit price (cold  *)
(* price) on A (pointwise compactness: RH_PRICE_MODEL_PRICE_LIMIT,           *)
(* RH_PRICE_MODEL_COLD_LIMIT).                                               *)
(*                                                                           *)
(*   rh_price_model a kk l ph            ph is a model along l               *)
(*   rh_price_tracks a l ph w v          the w i track v along l             *)
(*   rh_price_converges a l ph P Q       Q is the pointwise limit of the P i *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml, Tensor/rh_price_soft.ml *)
(* and Tensor/lib_nets.ml).                                                  *)
(* - The field A is a ring a:A ring (field a where it is used); the family   *)
(*   of fields F i is a family of rings kk:I->B ring on one type B (the      *)
(*   users take subfields of C or residue rings), with !i. field (kk i)      *)
(*   where it is used (implied by price hypotheses); the maps are            *)
(*   ph:I->A->B.                                                             *)
(* - The limits are taken along nets l:(I)net, with eventually and, where    *)
(*   the net must be proper, ~trivial_limit l; an ultrafilter is a net u     *)
(*   with lib_ultrafilter u; convergence is limit for rh_bot_topology        *)
(*   (values in real option) or euclideanreal (real values).                 *)
(* - rh_price_model: the four ring laws (on the carrier of a), and a first   *)
(*   conjunct for the typing of ph, in a weak form: each ph i x is in the    *)
(*   carrier of kk i eventually.                                             *)
(* - rh_price_tracks: the absolute values are functions w:I->B->real and     *)
(*   v:A->real (absolute_value hypotheses where they are used); the          *)
(*   property is stated on the carrier of a.                                 *)
(* - Prices are value functions; a family of flexible prices is              *)
(*   P:I->(S)layout->(idx->B)->real option with rh_flex_price (kk i) (w i)   *)
(*   (P i) for all i; the image of a tensor TT under ph i is                 *)
(*   \x. ph i (TT x); rh_price_converges is stated for tensors with values   *)
(*   in the carrier of a.                                                    *)
(* - RH_PRICE_MODEL_FLEX_PRICE: a limit p of the P i (rh_price_converges) is *)
(*   a flexible price for v. RH_PRICE_MODEL_PRICE_LIMIT and                  *)
(*   RH_PRICE_MODEL_COLD_LIMIT: the limit Q exists with rh_price a W v Q     *)
(*   (rh_cold_price a Q), sites of any type resp. real^2.                    *)
(* - RH_PRICE_MODEL_TRANSFER: the index sets and the kernel are formats      *)
(*   X, Y (FINITE sets of idx) and f on the codes ixpair x y.                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_nets.ml";;
needs "Tensor/rh_price_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Models.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_price_model = new_definition
 `rh_price_model (a:A ring) (kk:I->B ring) (l:(I)net) (ph:I->A->B) <=>
    (!x. x IN ring_carrier a
         ==> eventually (\i. ph i x IN ring_carrier (kk i)) l) /\
    eventually (\i. ph i (ring_0 a) = ring_0 (kk i)) l /\
    eventually (\i. ph i (ring_1 a) = ring_1 (kk i)) l /\
    (!x y. x IN ring_carrier a /\ y IN ring_carrier a
           ==> eventually (\i. ph i (ring_add a x y) =
                               ring_add (kk i) (ph i x) (ph i y)) l) /\
    (!x y. x IN ring_carrier a /\ y IN ring_carrier a
           ==> eventually (\i. ph i (ring_mul a x y) =
                               ring_mul (kk i) (ph i x) (ph i y)) l)`;;

let RH_PRICE_LIMIT_CARRIER = prove
 (`!(a:A ring) (kk:I->B ring) l ph x.
        rh_price_model a kk l ph /\ x IN ring_carrier a
        ==> eventually (\i. ph i x IN ring_carrier (kk i)) l`,
  SIMP_TAC[rh_price_model]);;

let RH_PRICE_LIMIT_ZERO = prove
 (`!(a:A ring) (kk:I->B ring) l ph.
        rh_price_model a kk l ph
        ==> eventually (\i. ph i (ring_0 a) = ring_0 (kk i)) l`,
  SIMP_TAC[rh_price_model]);;

let RH_PRICE_LIMIT_ONE = prove
 (`!(a:A ring) (kk:I->B ring) l ph.
        rh_price_model a kk l ph
        ==> eventually (\i. ph i (ring_1 a) = ring_1 (kk i)) l`,
  SIMP_TAC[rh_price_model]);;

let RH_PRICE_LIMIT_ADD = prove
 (`!(a:A ring) (kk:I->B ring) l ph x y.
        rh_price_model a kk l ph /\
        x IN ring_carrier a /\ y IN ring_carrier a
        ==> eventually (\i. ph i (ring_add a x y) =
                            ring_add (kk i) (ph i x) (ph i y)) l`,
  SIMP_TAC[rh_price_model]);;

let RH_PRICE_LIMIT_MUL = prove
 (`!(a:A ring) (kk:I->B ring) l ph x y.
        rh_price_model a kk l ph /\
        x IN ring_carrier a /\ y IN ring_carrier a
        ==> eventually (\i. ph i (ring_mul a x y) =
                            ring_mul (kk i) (ph i x) (ph i y)) l`,
  SIMP_TAC[rh_price_model]);;

let RH_PRICE_LIMIT_FORALL = prove
 (`!(net:A net) (p:B->A->bool) s.
        FINITE s /\ (!a. a IN s ==> eventually (p a) net)
        ==> eventually (\x. !a. a IN s ==> p a x) net`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:B->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE];
    ASM_SIMP_TAC[EVENTUALLY_FORALL]]);;

let RH_PRICE_MODEL_SUM = prove
 (`!(a:A ring) (kk:I->B ring) l ph (J:C->bool) f.
        rh_price_model a kk l ph /\ FINITE J /\
        (!j. j IN J ==> f j IN ring_carrier a)
        ==> eventually (\i. ph i (ring_sum a J f) =
                            ring_sum (kk i) J (\j. ph i (f j))) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`J:C->bool`,`J:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; RH_PRICE_LIMIT_ZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `K:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `(f:C->A) c`] RH_PRICE_LIMIT_CARRIER) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `(f:C->A) c`; `ring_sum a K (f:C->A)`] RH_PRICE_LIMIT_ADD) THEN
  ASM_SIMP_TAC[RING_SUM; RING_SUM_CLAUSES; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let RH_PRICE_MODEL_PROD = prove
 (`!(a:A ring) (kk:I->B ring) l ph (J:C->bool) f.
        rh_price_model a kk l ph /\ FINITE J /\
        (!j. j IN J ==> f j IN ring_carrier a)
        ==> eventually (\i. ph i (ring_product a J f) =
                            ring_product (kk i) J (\j. ph i (f j))) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`J:C->bool`,`J:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RH_PRICE_LIMIT_ONE]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `K:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `(f:C->A) c`] RH_PRICE_LIMIT_CARRIER) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `(f:C->A) c`; `ring_product a K (f:C->A)`]
         RH_PRICE_LIMIT_MUL) THEN
  ASM_SIMP_TAC[RING_PRODUCT; RING_PRODUCT_CLAUSES; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let RH_PRICE_MODEL_EQ_ZERO = prove
 (`!(a:A ring) (kk:I->B ring) l ph x.
        field a /\ (!i. field (kk i)) /\ rh_price_model a kk l ph /\
        x IN ring_carrier a
        ==> eventually (\i. ph i x = ring_0 (kk i) <=> x = ring_0 a) l`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x = ring_0 (a:A ring)` THENL
   [ASM_SIMP_TAC[RH_PRICE_LIMIT_ZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RH_PRICE_LIMIT_ONE) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `ring_inv a (x:A)`] RH_PRICE_LIMIT_CARRIER) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `x:A`; `ring_inv a (x:A)`] RH_PRICE_LIMIT_MUL) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; RING_MUL_LZERO; FIELD_NONTRIVIAL]);;

let RH_PRICE_MODEL_PURE = prove
 (`!(a:A ring) (kk:I->B ring) l ph (L:(S)layout) TT.
        rh_price_model a kk l ph /\ tr_tensor_layout_pure a L TT
        ==> eventually
              (\i. tr_tensor_layout_pure (kk i) L (\x. ph i (TT x))) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
    (X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `eventually (\i. (ph:I->A->B) i c IN ring_carrier (kk i) /\
      (!j. j IN s ==> !x. x IN tr_tensor_layout_fmt (L:(S)layout)
             ==> ph i ((f:S->idx->A) j x) IN ring_carrier (kk i)) /\
      (!x. x IN tr_tensor_layout_fmt L
           ==> ph i ((TT:idx->A) x) =
               ring_mul (kk i) (ph i c)
                 (ring_product (kk i) s (\j. ph i (f j x))))) l`
  MP_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AND] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_PRICE_LIMIT_CARRIER];
      MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:S` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RH_PRICE_LIMIT_CARRIER];
      MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(TT:idx->A) x =
                    ring_mul a c (ring_product a s (\j. (f:S->idx->A) j x))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                     `c:A`; `ring_product a s (\j. (f:S->idx->A) j x)`]
             RH_PRICE_LIMIT_MUL) THEN
      MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                     `s:S->bool`; `\j. (f:S->idx->A) j x`]
             RH_PRICE_MODEL_PROD) THEN
      ASM_SMT_TAC[RING_PRODUCT; EVENTUALLY_AND; EVENTUALLY_MONO]];
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`s:S->bool`; `(ph:I->A->B) i c`;
      `\j x. (ph:I->A->B) i ((f:S->idx->A) j x)`] THEN
    ASM_SMT_TAC[tr_tensor_layout_at]]);;

let RH_PRICE_MODEL_TRANSFER = prove
 (`!(a:A ring) (kk:I->B ring) l ph (X:idx->bool) (Y:idx->bool) TT U f.
        rh_price_model a kk l ph /\ FINITE X /\ FINITE Y /\
        (!x. x IN X ==> TT x IN ring_carrier a) /\
        (!x y. x IN X /\ y IN Y ==> f (ixpair x y) IN ring_carrier a) /\
        (!y. y IN Y
             ==> U y = ring_sum a X (\x. ring_mul a (TT x) (f (ixpair x y))))
        ==> eventually
              (\i. !y. y IN Y
                       ==> ph i (U y) =
                           ring_sum (kk i) X
                             (\x. ring_mul (kk i) (ph i (TT x))
                                             (ph i (f (ixpair x y))))) l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `X:idx->bool`;
                 `\x. ring_mul a ((TT:idx->A) x) ((f:idx->A) (ixpair x y))`]
         RH_PRICE_MODEL_SUM) THEN
  MP_TAC(ISPECL [`l:(I)net`;
                 `\(x:idx) (i:I). (ph:I->A->B) i
                      (ring_mul a ((TT:idx->A) x) ((f:idx->A) (ixpair x y))) =
                    ring_mul (kk i) (ph i (TT x)) (ph i (f (ixpair x y)))`;
                 `X:idx->bool`] RH_PRICE_LIMIT_FORALL) THEN
  ASM_SIMP_TAC[RING_MUL; RH_PRICE_LIMIT_MUL; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; RING_SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Tracking absolute values.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_price_tracks = new_definition
 `rh_price_tracks (a:A ring) (l:(I)net) (ph:I->A->B) (w:I->B->real)
                  (v:A->real) <=>
    !x. x IN ring_carrier a ==> eventually (\i. w i (ph i x) = v x) l`;;

let RH_PRICE_TRACKS_ALL = prove
 (`!(a:A ring) (l:(I)net) (ph:I->A->B) w v (X:C->bool) TT.
        rh_price_tracks a l ph w v /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier a)
        ==> eventually (\i. !x. x IN X ==> w i (ph i (TT x)) = v (TT x)) l`,
  ASM_SIMP_TAC[rh_price_tracks; RH_PRICE_LIMIT_FORALL]);;

let RH_PRICE_MODEL_TRACKS_TRIV = prove
 (`!(a:A ring) (kk:I->B ring) l ph.
        field a /\ (!i. field (kk i)) /\ rh_price_model a kk l ph
        ==> rh_price_tracks a l ph (\i. rh_triv_av (kk i)) (rh_triv_av a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_tracks] THEN
  ASM_SMT_TAC[RH_PRICE_MODEL_EQ_ZERO; EVENTUALLY_MONO; RH_TRIV_AV_APPLY]);;

let RH_PRICE_LIMIT_TRACKS_HAPPENS = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v x y.
        ~trivial_limit l /\ rh_price_model a kk l ph /\
        rh_price_tracks a l ph w v /\
        x IN ring_carrier a /\ y IN ring_carrier a
        ==> ?i. ph i x IN ring_carrier (kk i) /\
                ph i y IN ring_carrier (kk i) /\
                ph i (ring_add a x y) = ring_add (kk i) (ph i x) (ph i y) /\
                ph i (ring_mul a x y) = ring_mul (kk i) (ph i x) (ph i y) /\
                w i (ph i x) = v x /\ w i (ph i y) = v y /\
                w i (ph i (ring_add a x y)) = v (ring_add a x y) /\
                w i (ph i (ring_mul a x y)) = v (ring_mul a x y)`,
  REWRITE_TAC[rh_price_tracks] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (MESON[EVENTUALLY_HAPPENS]
   `~trivial_limit l ==> eventually p l ==> ?i:I. p i`)) THEN
  ASM_SIMP_TAC[EVENTUALLY_AND; RH_PRICE_LIMIT_CARRIER; RH_PRICE_LIMIT_ADD;
    RH_PRICE_LIMIT_MUL; RING_ADD; RING_MUL]);;

let RH_PRICE_MODEL_TRACK_OF_STABLE = prove
 (`!(a:A ring) (kk:I->B ring) l ph w.
        field a /\ (!i. field (kk i)) /\ ~trivial_limit l /\
        rh_price_model a kk l ph /\
        (!i. absolute_value (kk i) (w i)) /\
        (!x. x IN ring_carrier a ==> ?b. eventually (\i. w i (ph i x) = b) l)
        ==> ?v. absolute_value a v /\ rh_price_tracks a l ph w v`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; GSYM rh_price_tracks] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[absolute_value] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_PRICE_MODEL_EQ_ZERO) THEN
    MP_TAC(SPEC_ALL RH_PRICE_LIMIT_CARRIER) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o GEN_REWRITE_RULE I [rh_price_tracks]) THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_HAPPENS; ABSOLUTE_VALUE_POS; ABSOLUTE_VALUE_EQ_0];
    ASM_SMT_TAC[RH_PRICE_LIMIT_TRACKS_HAPPENS; ABSOLUTE_VALUE_MUL];
    ASM_SMT_TAC[RH_PRICE_LIMIT_TRACKS_HAPPENS; ABSOLUTE_VALUE_TRIANGLE]]);;

(* ------------------------------------------------------------------------- *)
(* Convergence of prices; limits of flexible prices.                         *)
(* ------------------------------------------------------------------------- *)

let rh_price_converges = new_definition
 `rh_price_converges (a:A ring) (l:(I)net) (ph:I->A->B)
                     (P:I->(S)layout->(idx->B)->real option)
                     (Q:flex_price) <=>
    !L TT. (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a)
           ==> limit rh_bot_topology (\i. P i L (\x. ph i (TT x))) (Q L TT) l`;;

let RH_PRICE_LIMIT_CARRIER_ALL = prove
 (`!(a:A ring) (kk:I->B ring) l ph (X:C->bool) TT.
        rh_price_model a kk l ph /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier a)
        ==> eventually
              (\i. !x. x IN X ==> ph i (TT x) IN ring_carrier (kk i)) l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
  ASM_SMT_TAC[RH_PRICE_LIMIT_CARRIER]);;

let RH_PRICE_LIMIT_LE = prove
 (`!(l:(I)net) f g x y.
        ~trivial_limit l /\
        limit rh_bot_topology f x l /\ limit rh_bot_topology g y l /\
        eventually (\i. rh_bot_le (f i) (g i)) l
        ==> rh_bot_le x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(I)net`; `prod_topology rh_bot_topology rh_bot_topology`;
                 `{(x,y) | rh_bot_le x y}`;
                 `\i:I. ((f:I->real option) i,(g:I->real option) i)`;
                 `(x:real option,y:real option)`] LIMIT_IN_CLOSED_IN) THEN
  ASM_REWRITE_TAC[RH_BOT_TOPOLOGY_CLOSED_LE; LIMIT_PAIRWISE; o_DEF; ETA_AX;
                  IN_ELIM_PAIR_THM]);;

let RH_PRICE_LIMIT_UNIQUE = prove
 (`!(l:(I)net) f g x y.
        ~trivial_limit l /\
        limit rh_bot_topology f x l /\ limit rh_bot_topology g y l /\
        eventually (\i. f i = g i) l
        ==> x = y`,
  ASM_SMT_TAC[LIMIT_HAUSDORFF_UNIQUE; RH_BOT_TOPOLOGY_HAUSDORFF;
    LIMIT_TRANSFORM_EVENTUALLY]);;

let RH_PRICE_LIMIT_COMPACT = prove
 (`!(u:(I)net) top (f:I->A) K.
        lib_ultrafilter u /\ compact_in top K /\ eventually (\i. f i IN K) u
        ==> ?x. x IN K /\ limit top f x u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lib_ultrafilter]) THEN
  REWRITE_TAC[limit] THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!x. x IN K
        ==> ?v. open_in top v /\ x IN v /\
                eventually (\i. ~((f:I->A) i IN v)) u`
  MP_TAC THENL
   [ASM_SMT_TAC[compact_in]; ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `V:A->A->bool`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `IMAGE (V:A->A->bool) K` o CONJUNCT2 o
              REWRITE_RULE[compact_in]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`u:(I)net`; `\(v:A->bool) (i:I). ~((f:I->A) i IN v)`;
                 `C:(A->bool)->bool`] RH_PRICE_LIMIT_FORALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x:A. x IN K /\ (v:A->bool) = (V:A->A->bool) x`
      STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_HAPPENS; IN_UNIONS]);;

let RH_PRICE_LIMIT_FLEX_ULTRA = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option).
        absolute_value a v /\ ~trivial_limit l /\
        rh_price_model a kk l ph /\ rh_price_tracks a l ph w v /\
        (!i. rh_flex_price (kk i) (w i) (P i))
        ==> nonarchimedean_absolute_value a v`,
  ASM_SMT_TAC[nonarchimedean_absolute_value; RH_PRICE_LIMIT_TRACKS_HAPPENS;
    RH_FLEX_PRICE_ULTRA]);;

let RH_PRICE_LIMIT_FLEX_BOT = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) p L TT.
        absolute_value a v /\ ~trivial_limit l /\
        rh_price_model a kk l ph /\ rh_price_tracks a l ph w v /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a)
        ==> (p L TT = NONE <=>
             !x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 a)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_converges; rh_price_tracks]) THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
   `!x. x IN tr_tensor_layout_fmt (L:(S)layout) ==>
        (TT:idx->A) x IN ring_carrier a`) o
    SPECL [`L:(S)layout`; `TT:idx->A`]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN DISCH_THEN(LABEL_TAC "car") THEN
  EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(TT:idx->A) x0 IN ring_carrier a` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `rh_bot_le (rh_log_bot ((v:A->real) (TT (x0:idx)))) ((p:flex_price) L TT)`
    MP_TAC THENL
     [TR_ASM_MATCH_MP_TAC RH_PRICE_LIMIT_LE THEN MAP_EVERY EXISTS_TAC
      [`\i:I. rh_log_bot ((v:A->real) (TT (x0:idx)))`;
       `\i. (P:I->(S)layout->(idx->B)->real option) i L
               (\x. (ph:I->A->B) i (TT x))`] THEN
      ASM_REWRITE_TAC[LIMIT_CONST; RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(TT:idx->A) x0 IN ring_carrier a`) o
                  SPEC `(TT:idx->A) x0`) THEN
      REMOVE_THEN "car" MP_TAC THEN
      REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SMT_TAC[RH_FLEX_PRICE_ENTRY_LE_VAL];
      ALL_TAC] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_EQ_0; RH_LOG_BOT_OF_NE_ZERO; RH_BOT_LE];
    DISCH_TAC THEN TR_ASM_MATCH_MP_TAC RH_PRICE_LIMIT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\i. (P:I->(S)layout->(idx->B)->real option) i L
             (\x. (ph:I->A->B) i ((TT:idx->A) x))`;
      `\i:I. (NONE:real option)`] THEN
    ASM_REWRITE_TAC[LIMIT_CONST; RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV] THEN
    ASM_SMT_TAC[RH_PRICE_LIMIT_ZERO; EVENTUALLY_MONO;
      RH_FLEX_PRICE_VAL_EQ_BOT; RING_0]]);;

let RH_PRICE_LIMIT_FLEX_TMUL = prove
 (`!(a:A ring) (kk:I->B ring) l ph w
    (P:I->(S)layout->(idx->B)->real option) p L M TT U.
        ~trivial_limit l /\ rh_price_model a kk l ph /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier a)
        ==> p (tr_tensor_layout_prod L M) (tr_tensor_tmul a TT U) =
            rh_bot_add (p L TT) (p M U)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_converges]) THEN
  TR_ASM_MATCH_MP_TAC RH_PRICE_LIMIT_UNIQUE THEN MAP_EVERY EXISTS_TAC
   [`\i. (P:I->(S)layout->(idx->B)->real option) i
           (tr_tensor_layout_prod L M)
           (\z. (ph:I->A->B) i (tr_tensor_tmul a (TT:idx->A) U z))`;
    `\i. rh_bot_add ((P:I->(S)layout->(idx->B)->real option) i L
                       (\x. (ph:I->A->B) i ((TT:idx->A) x)))
                    (P i M (\y. ph i ((U:idx->A) y)))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
      TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR; RING_MUL];
    MATCH_MP_TAC RH_LIMIT_BOT_ADD THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (M:(S)layout)`; `U:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  MP_TAC(ISPECL [`l:(I)net`;
     `\(z:idx) (i:I). (ph:I->A->B) i (tr_tensor_tmul a (TT:idx->A) U z) =
                      tr_tensor_tmul ((kk:I->B ring) i) (\x. ph i (TT x))
                        (\y. ph i ((U:idx->A) y)) z`;
     `ixprod (tr_tensor_layout_fmt (L:(S)layout))
             (tr_tensor_layout_fmt (M:(S)layout))`] RH_PRICE_LIMIT_FORALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE;
      TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY; RH_PRICE_LIMIT_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(kk:I->B ring) i`; `(w:I->B->real) i`;
                 `(P:I->(S)layout->(idx->B)->real option) i`;
                 `L:(S)layout`; `M:(S)layout`;
                 `\x. (ph:I->A->B) i ((TT:idx->A) x)`;
                 `\y. (ph:I->A->B) i ((U:idx->A) y)`]
         RH_FLEX_PRICE_VAL_TMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC [`(kk:I->B ring) i`; `(w:I->B->real) i`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY] THEN
  ASM_SIMP_TAC[RING_MUL]);;

let RH_PRICE_LIMIT_FLEX_SMUL = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) p L c TT.
        ~trivial_limit l /\ rh_price_model a kk l ph /\
        rh_price_tracks a l ph w v /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p /\
        c IN ring_carrier a /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a)
        ==> p L (\x. ring_mul a c (TT x)) =
            rh_bot_add (rh_log_bot (v c)) (p L TT)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_converges; rh_price_tracks]) THEN
  TR_ASM_MATCH_MP_TAC RH_PRICE_LIMIT_UNIQUE THEN MAP_EVERY EXISTS_TAC
   [`\i. (P:I->(S)layout->(idx->B)->real option) i L
           (\x. (ph:I->A->B) i (ring_mul a c ((TT:idx->A) x)))`;
    `\i. rh_bot_add (rh_log_bot ((v:A->real) c))
           ((P:I->(S)layout->(idx->B)->real option) i L
              (\x. (ph:I->A->B) i ((TT:idx->A) x)))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL];
    MATCH_MP_TAC RH_LIMIT_BOT_ADD THEN
    ASM_SMT_TAC[LIMIT_CONST; RH_BOT_TOPOLOGY_TOPSPACE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `c:A`] RH_PRICE_LIMIT_CARRIER) THEN
  MP_TAC(ISPECL [`l:(I)net`;
     `\(x:idx) (i:I). (ph:I->A->B) i (ring_mul a c ((TT:idx->A) x)) =
                      ring_mul ((kk:I->B ring) i) (ph i c) (ph i (TT x))`;
     `tr_tensor_layout_fmt (L:(S)layout)`] RH_PRICE_LIMIT_FORALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_LIMIT_MUL]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(c:A) IN ring_carrier a`) o
              SPEC `c:A`) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_MUL; RH_FLEX_PRICE_VAL_SMUL]);;

let RH_PRICE_LIMIT_FLEX_KERNEL = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) p L M TT U f.
        ~trivial_limit l /\ rh_price_model a kk l ph /\
        rh_price_tracks a l ph w v /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a) /\
        tr_tensor_layout_pure a (tr_tensor_layout_prod L M) f /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt M
               ==> v (f (ixpair x y)) <= &1) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum a (tr_tensor_layout_fmt L)
                         (\x. ring_mul a (TT x) (f (ixpair x y))))
        ==> rh_bot_le (p M U) (p L TT)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] RH_PRICE_DEFS_KERNEL_CARRIER)) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_prod (L:(S)layout) M`; `f:idx->A`]
         RH_PRICE_MODEL_PURE) THEN
  MP_TAC(ISPECL [`a:A ring`; `l:(I)net`; `ph:I->A->B`; `w:I->B->real`;
                 `v:A->real`;
                 `ixprod (tr_tensor_layout_fmt (L:(S)layout))
                         (tr_tensor_layout_fmt (M:(S)layout))`;
                 `f:idx->A`] RH_PRICE_TRACKS_ALL) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`;
                 `tr_tensor_layout_fmt (M:(S)layout)`;
                 `TT:idx->A`; `U:idx->A`; `f:idx->A`]
         RH_PRICE_MODEL_TRANSFER) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FORALL_IN_IXPROD; IMP_IMP; GSYM EVENTUALLY_AND] THEN
    DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_converges]) THEN
  TR_ASM_MATCH_MP_TAC RH_PRICE_LIMIT_LE THEN MAP_EVERY EXISTS_TAC
   [`\i. (P:I->(S)layout->(idx->B)->real option) i M
           (\y. (ph:I->A->B) i ((U:idx->A) y))`;
    `\i. (P:I->(S)layout->(idx->B)->real option) i L
           (\x. (ph:I->A->B) i ((TT:idx->A) x))`] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; RH_FLEX_PRICE_MONO_KERNEL; RING_SUM]);;

let RH_PRICE_MODEL_FLEX_PRICE = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) p.
        field a /\ absolute_value a v /\ ~trivial_limit l /\
        rh_price_model a kk l ph /\ rh_price_tracks a l ph w v /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p
        ==> rh_flex_price a v p`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_flex_price] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPEC_ALL RH_PRICE_LIMIT_FLEX_ULTRA) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL RH_PRICE_LIMIT_FLEX_BOT) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL RH_PRICE_LIMIT_FLEX_TMUL) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL RH_PRICE_LIMIT_FLEX_SMUL) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL RH_PRICE_LIMIT_FLEX_KERNEL) THEN ASM_REWRITE_TAC[]]);;

let RH_PRICE_CONVERGES_REAL = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) Q L TT.
        field a /\ rh_price_model a kk l ph /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\ rh_flex_price a v Q /\
        rh_price_converges a l ph P Q /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a)
        ==> limit euclideanreal
              (\i. rh_flex_price_real (P i) L (\x. ph i (TT x)))
              (rh_flex_price_real Q L TT) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. field ((kk:I->B ring) i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_FLEX_PRICE_FIELD]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_converges]) THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
   `!x. x IN tr_tensor_layout_fmt (L:(S)layout) ==>
        (TT:idx->A) x IN ring_carrier a`) o
    SPECL [`L:(S)layout`; `TT:idx->A`]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN DISCH_THEN(LABEL_TAC "car") THEN
  ASM_CASES_TAC
   `!x. x IN tr_tensor_layout_fmt (L:(S)layout) ==> (TT:idx->A) x = ring_0 a`
  THENL
   [ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_VAL_EQ_BOT; LIMIT_EVENTUALLY;
     TOPSPACE_EUCLIDEANREAL; RH_PRICE_LIMIT_ZERO; EVENTUALLY_MONO; RING_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN `(TT:idx->A) x0 IN ring_carrier a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM RH_BOT_LIMIT_SOME] THEN
  SUBGOAL_THEN `SOME(rh_flex_price_real (Q:flex_price) L TT) = Q L TT`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL];
    ALL_TAC] THEN
  MATCH_MP_TAC LIMIT_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\i. (P:I->(S)layout->(idx->B)->real option) i L
                    (\x. (ph:I->A->B) i ((TT:idx->A) x))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `(TT:idx->A) x0`] RH_PRICE_MODEL_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "car" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; RH_FLEX_PRICE_VAL_EQ_REAL]);;

(* ------------------------------------------------------------------------- *)
(* Pointwise compactness along ultrafilters.                                 *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_LIMIT_LOG_BOUND = prove
 (`!(s:C->bool) (g:C->real) x.
        FINITE s /\ x IN s
        ==> rh_bot_le (rh_log_bot (g x))
              (SOME(sum s (\y. abs(rh_bot_unbot (&0) (rh_log_bot (g y))))))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(g:C->real) x = &0` THEN
  ASM_REWRITE_TAC[RH_LOG_BOT_ZERO; RH_BOT_LE] THEN
  SUBGOAL_THEN
   `&0 <= sum ((s:C->bool) DELETE x)
               (\y. abs(rh_bot_unbot (&0) (rh_log_bot ((g:C->real) y))))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_DELETE; RH_LOG_BOT_OF_NE_ZERO; rh_bot_unbot; RH_BOT_LE] THEN
  REAL_ARITH_TAC);;

let RH_PRICE_MODEL_PRICE_LIMIT = prove
 (`!(a:A ring) (kk:I->B ring) u ph w v (W:(S->bool)->real)
    (P:I->(S)layout->(idx->B)->real option).
        field a /\ absolute_value a v /\ lib_ultrafilter u /\
        rh_price_model a kk u ph /\ rh_price_tracks a u ph w v /\
        (!i. rh_price (kk i) W (w i) (P i))
        ==> ?Q. rh_price a W v Q /\ rh_price_converges a u ph P Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~trivial_limit (u:(I)net)` ASSUME_TAC THENL
   [ASM_MESON_TAC[lib_ultrafilter]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. rh_flex_price ((kk:I->B ring) i) ((w:I->B->real) i)
                      ((P:I->(S)layout->(idx->B)->real option) i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_PRICE_FLEX_PRICE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(L:(S)layout) (TT:idx->A).
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a)
        ==> ?y. limit rh_bot_topology
                  (\i. (P:I->(S)layout->(idx->B)->real option) i L
                         (\x. (ph:I->A->B) i (TT x))) y u`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `rh_bot_topology`;
      `\i. (P:I->(S)layout->(idx->B)->real option) i L
             (\x. (ph:I->A->B) i ((TT:idx->A) x))`;
      `{y | rh_bot_le y
              (SOME(sum (tr_tensor_layout_fmt (L:(S)layout))
                     (\y. abs(rh_bot_unbot (&0)
                            (rh_log_bot ((v:A->real) ((TT:idx->A) y))))) +
                    (W:(S->bool)->real)
                      ((ARB:S) INSERT tr_tensor_layout_supp L) *
                    lib_rlog(&(CARD (tr_tensor_layout_fmt L)))))}`]
     RH_PRICE_LIMIT_COMPACT) THEN
    ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
    ASM_REWRITE_TAC[RH_BOT_TOPOLOGY_COMPACT_LE; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`a:A ring`; `u:(I)net`; `ph:I->A->B`; `w:I->B->real`;
                   `v:A->real`; `tr_tensor_layout_fmt (L:(S)layout)`;
                   `TT:idx->A`] RH_PRICE_TRACKS_ALL) THEN
    MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `u:(I)net`; `ph:I->A->B`;
                   `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
           RH_PRICE_LIMIT_CARRIER_ALL) THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE; IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM RH_BOT_ADD] THEN
    MATCH_MP_TAC RH_PRICE_VAL_LE_OF_ENTRY_LE THEN
    MAP_EVERY EXISTS_TAC [`(kk:I->B ring) i`; `(w:I->B->real) i`] THEN
    ASM_SIMP_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP; ETA_AX;
                 NOT_INSERT_EMPTY; SET_RULE `!(a:S) s. s SUBSET (a INSERT s)`] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RH_PRICE_LIMIT_LOG_BOUND o rand o snd) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV o BINDER_CONV)
   [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:flex_price` (LABEL_TAC "lim")) THEN
  EXISTS_TAC `Q:flex_price` THEN
  SUBGOAL_THEN
   `rh_price_converges a u (ph:I->A->B)
      (P:I->(S)layout->(idx->B)->real option)
      (Q:flex_price)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[rh_price_converges]; ALL_TAC] THEN
  MP_TAC(SPEC `i0:I` (ASSUME
   `!i. rh_price ((kk:I->B ring) i) (W:(S->bool)->real) ((w:I->B->real) i)
                 ((P:I->(S)layout->(idx->B)->real option) i)`)) THEN
  REWRITE_TAC[rh_price] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_MODEL_FLEX_PRICE]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  TR_ASM_MATCH_MP_TAC RH_PRICE_LIMIT_UNIQUE THEN MAP_EVERY EXISTS_TAC
   [`\i. (P:I->(S)layout->(idx->B)->real option) i L
           (\x. (ph:I->A->B) i (ring_sum a J (\j. (TT:idx->idx->A) j x)))`;
    `\i. rh_soft J ((W:(S->bool)->real) s)
           (\j. (P:I->(S)layout->(idx->B)->real option) i L
                  (\x. (ph:I->A->B) i ((TT:idx->idx->A) j x)))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM];
    MATCH_MP_TAC RH_LIMIT_SOFT THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_PRICE_LIMIT_ZERO o rand o snd) THEN
  MP_TAC(ISPECL [`u:(I)net`;
     `\(x:idx) (i:I). (ph:I->A->B) i (ring_sum a J (\j. (TT:idx->idx->A) j x)) =
                      ring_sum ((kk:I->B ring) i) J (\j. ph i (TT j x))`;
     `tr_tensor_layout_fmt (L:(S)layout)`] RH_PRICE_LIMIT_FORALL) THEN
  MP_TAC(ISPECL [`u:(I)net`;
     `\(j:idx) (i:I). !x. x IN tr_tensor_layout_fmt (L:(S)layout)
                          ==> (ph:I->A->B) i ((TT:idx->idx->A) j x) IN
                              ring_carrier ((kk:I->B ring) i)`;
     `J:idx->bool`] RH_PRICE_LIMIT_FORALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH rand RH_PRICE_LIMIT_CARRIER_ALL o snd) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "car") THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_MODEL_SUM]; ALL_TAC] THEN
  REMOVE_THEN "car" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `(P:I->(S)layout->(idx->B)->real option) i L
      (\x. ring_sum ((kk:I->B ring) i) J
             (\j. (ph:I->A->B) i ((TT:idx->idx->A) j x)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(kk:I->B ring) i`; `W:(S->bool)->real`; `(w:I->B->real) i`;
                 `(P:I->(S)layout->(idx->B)->real option) i`;
                 `J:idx->bool`; `s:S->bool`; `L:(S)layout`;
                 `\(j:idx) (x:idx). (ph:I->A->B) i ((TT:idx->idx->A) j x)`]
         RH_PRICE_DIRECT) THEN
  ASM_SMT_TAC[rh_is_block]);;

let RH_PRICE_MODEL_COLD_LIMIT = prove
 (`!(a:A ring) (kk:I->B ring) u ph
    (P:I->plane_price_b).
        field a /\ lib_ultrafilter u /\ rh_price_model a kk u ph /\
        (!i. rh_cold_price (kk i) (P i))
        ==> ?Q. rh_cold_price a Q /\ rh_price_converges a u ph P Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~trivial_limit (u:(I)net)` ASSUME_TAC THENL
   [ASM_MESON_TAC[lib_ultrafilter]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `u:(I)net`; `ph:I->A->B`;
                 `\i. rh_triv_av ((kk:I->B ring) i)`; `rh_triv_av (a:A ring)`;
                 `tr_tensor_flat_width`; `P:I->plane_price_b`]
         RH_PRICE_MODEL_PRICE_LIMIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_FLEX_PRICE; RH_FLEX_PRICE_FIELD; RH_PRICE_MODEL_TRACKS_TRIV;
     NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; RH_TRIV_AV;
     FIELD_IMP_INTEGRAL_DOMAIN; rh_cold_price];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `Q:plane_price` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_cold_price] THEN
  MAP_EVERY X_GEN_TAC [`L:(real^2)layout`; `TT:idx->A`; `c:real`] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_converges]) THEN
  TR_ASM_MATCH_MP_TAC RH_PRICE_LIMIT_UNIQUE THEN MAP_EVERY EXISTS_TAC
   [`\i. (P:I->plane_price_b) i
           (tr_tensor_layout_map L (\x. c % x))
           (\x. (ph:I->A->B) i ((TT:idx->A) x))`;
    `\i. rh_scale_bot c ((P:I->plane_price_b) i L
           (\x. (ph:I->A->B) i ((TT:idx->A) x)))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_MAP];
    ASM_SMT_TAC[RH_LIMIT_SCALE_BOT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `u:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(real^2)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; EVENTUALLY_MONO; rh_cold_price]);;
