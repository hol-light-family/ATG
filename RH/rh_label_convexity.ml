(* ========================================================================= *)
(* Placement convexity and free insertions. The cost of a context extended   *)
(* by a view placed by a site map is convex in the placement (and whether    *)
(* it is bottom does not depend on it); hence the placements of a free       *)
(* addition form a convex set, and a held value can be copied at no cost,    *)
(* also after extending the context (RH_PRICE_COST_SUP_COPIES,               *)
(* _SUP_JOIN_COPIES), for any coefficients; the centered form; convexity     *)
(* of the central price in the placement, the zero placement, and for cold   *)
(* prices homogeneity and subadditivity in the placement.                    *)
(*                                                                           *)
(*   RH_PRICE_COST_SUP_MAP_EQ_BOT, RH_PRICE_CONVEX_ON_COST_SUP_MAP,          *)
(*   RH_PRICE_CONVEX_ON_COST_SUP_SCALE, RH_PRICE_CONVEX_FREE(_COPY),         *)
(*   RH_PRICE_COST_SUP_COPIES, RH_PRICE_COST_SUP_JOIN_COPIES,                *)
(*   RH_PRICE_CENTER_SUP_JOIN_COPIES,                                        *)
(*   RH_PRICE_CONVEX_ON_CENTER, RH_PRICE_CENTER_MAP_ZERO,                    *)
(*   RH_COLD_PRICE_CENTER_HOM, RH_COLD_PRICE_CENTER_MAP_ADD_LE               *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_centered_price.ml and                *)
(* RH/rh_label_holds.ml).                                                    *)
(* - A plane price is rh_plane_price k v P (sites real^2); the lemmas that   *)
(*   need only a flexible price (RH_PRICE_COST_SUP_MAP_EQ_BOT,               *)
(*   RH_PRICE_CENTER_MAP_ZERO) assume rh_flex_price k v P. A cold price is   *)
(*   rh_cold_price k P.                                                      *)
(* - The carrier of the context V is FINITE. In RH_PRICE_CONVEX_FREE, which  *)
(*   compares V with rh_view_sup V (rh_view_map W f), the carriers of V and  *)
(*   W are equal; the other lemmas hold for any carrier of W. The tensor TT  *)
(*   has values in the ring on the carrier of V.                             *)
(* - The copy of a signal x at a site s and its copies at the sites of a     *)
(*   set s are rh_view_copy (rh_view_carrier V) s x and                      *)
(*   rh_view_copies (rh_view_carrier V) s x, for signals x:idx->B of any     *)
(*   type B; families of signals are x:B->idx->C with one target type C.     *)
(* - Convexity of a function F of the placement f:S->real^2 is stated        *)
(*   explicitly: for a, b >= 0 with a + b = 1, F (\s. a % f s + b % g s) is  *)
(*   at most the combination of F f and F g with the weights a and b. For F  *)
(*   on the reals it is real_convex_on (:real). Convexity of a set of        *)
(*   placements is the explicit closure under such combinations. Scaling     *)
(*   the plane by r is \x. r % x; the sum of two placements is               *)
(*   \s. f s + g s.                                                          *)
(* The proofs use RH_PRICE_CONVEX_ON_COST of RH/rh_price_view_convex.ml;     *)
(* the statements need only the other files below.                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_price_view_convex.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Varying the placement of an addition to the context.                      *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_CONVEXITY_ELIM = prove
 (`!(f:S->real^2). ?q:(real^2,S)sum->real^2.
        (!a. q (INL a) = a) /\ (!b. q (INR b) = f b)`,
  ASM_SIMP_TAC[sum_RECURSION]);;

let RH_LABEL_CONVEXITY_SUP_MAP = prove
 (`!(V:(real^2)view) (W:(S)view) (f:S->real^2) (q:(real^2,S)sum->real^2).
        (!a. q (INL a) = a) /\ (!b. q (INR b) = f b)
        ==> rh_view_sup V (rh_view_map W f) =
            rh_view_map (rh_view_sup (rh_view_map V INL) (rh_view_map W INR)) q`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP;
    RH_VIEW_REL_MAP; IN_INTER; FORALL_SUM_THM; sum_INJECTIVE; sum_DISTINCT] THEN
  SMT_TAC[RH_VIEW_REL_IN]);;

let RH_LABEL_CONVEXITY_UNIT_CARRIER = prove
 (`!(V:(real^2)view) (W:(S)view).
        rh_view_carrier
          (rh_view_sup (rh_view_map V INL) (rh_view_map W (INR:S->(real^2,S)sum))) =
        rh_view_carrier V INTER rh_view_carrier W`,
  REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_MAP]);;

let RH_PRICE_COST_SUP_MAP_EQ_BOT = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (W:(S)view) (TT:idx->A) (f:S->real^2) (g:S->real^2).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> (rh_price_cost k P (rh_view_sup V (rh_view_map W f)) TT = NONE <=>
             rh_price_cost k P (rh_view_sup V (rh_view_map W g)) TT = NONE)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_LABEL_CONVEXITY_ELIM) THEN
  DISCH_THEN(X_CHOOSE_THEN `qf:(real^2,S)sum->real^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `g:S->real^2` RH_LABEL_CONVEXITY_ELIM) THEN
  ASM_SMT_TAC[RH_LABEL_CONVEXITY_SUP_MAP; RH_PRICE_COST_MAP_EQ_BOT;
    RH_LABEL_CONVEXITY_UNIT_CARRIER; FINITE_INTER]);;

let RH_PRICE_CONVEX_ON_COST_SUP_MAP = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (W:(S)view) (TT:idx->A).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> !(f:S->real^2) (g:S->real^2) a b.
              &0 <= a /\ &0 <= b /\ a + b = &1
              ==> rh_bot_unbot (&0)
                    (rh_price_cost k P
                       (rh_view_sup V (rh_view_map W (\s. a % f s + b % g s)))
                       TT) <=
                  a * rh_bot_unbot (&0)
                        (rh_price_cost k P (rh_view_sup V (rh_view_map W f))
                           TT) +
                  b * rh_bot_unbot (&0)
                        (rh_price_cost k P (rh_view_sup V (rh_view_map W g))
                           TT)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_LABEL_CONVEXITY_ELIM) THEN
  DISCH_THEN(X_CHOOSE_THEN `qf:(real^2,S)sum->real^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `g:S->real^2` RH_LABEL_CONVEXITY_ELIM) THEN
  DISCH_THEN(X_CHOOSE_THEN `qg:(real^2,S)sum->real^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `W:(S)view`; `f:S->real^2`;
                 `qf:(real^2,S)sum->real^2`] RH_LABEL_CONVEXITY_SUP_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `W:(S)view`; `g:S->real^2`;
                 `qg:(real^2,S)sum->real^2`] RH_LABEL_CONVEXITY_SUP_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `W:(S)view`;
                 `\s. a % (f:S->real^2) s + b % (g:S->real^2) s`;
                 `\u. a % (qf:(real^2,S)sum->real^2) u +
                      b % (qg:(real^2,S)sum->real^2) u`]
    RH_LABEL_CONVEXITY_SUP_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM VECTOR_ADD_RDISTRIB; VECTOR_MUL_LID]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_PRICE_CONVEX_ON_COST; RH_LABEL_CONVEXITY_UNIT_CARRIER;
    FINITE_INTER; IN_INTER]);;

let RH_PRICE_CONVEX_ON_COST_SUP_SCALE = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (W:(real^2)view) (TT:idx->A).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> (\r. rh_bot_unbot (&0)
                   (rh_price_cost k P
                      (rh_view_sup V (rh_view_map W (\x. r % x))) TT))
            real_convex_on (:real)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_convex_on; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`r:real`; `t:real`; `a:real`; `b:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `V:(real^2)view`; `W:(real^2)view`; `TT:idx->A`]
    RH_PRICE_CONVEX_ON_COST_SUP_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`\x:real^2. r % x`; `\x:real^2. t % x`;
                             `a:real`; `b:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\s:real^2. a % r % s + b % t % s) =
                (\x. (a * r + b * t) % x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; REWRITE_TAC[]]);;

let RH_LABEL_CONVEXITY_SOME = prove
 (`!x:real option. ~(x = NONE) ==> ?c. x = SOME c`,
  ASM_SMT_TAC[option_INDUCT]);;

let RH_PRICE_CONVEX_FREE = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (W:(S)view) (TT:idx->A).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        rh_view_carrier W = rh_view_carrier V /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> !(f:S->real^2) (g:S->real^2) a b.
              &0 <= a /\ &0 <= b /\ a + b = &1 /\
              rh_price_cost k P (rh_view_sup V (rh_view_map W f)) TT =
              rh_price_cost k P V TT /\
              rh_price_cost k P (rh_view_sup V (rh_view_map W g)) TT =
              rh_price_cost k P V TT
              ==> rh_price_cost k P
                    (rh_view_sup V (rh_view_map W (\s. a % f s + b % g s))) TT =
                  rh_price_cost k P V TT`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_plane_price; RH_PRICE_FLEX_PRICE]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RH_PRICE_COST_MONO; RH_VIEW_REL_SUP; RH_VIEW_REL_MAP;
      INTER_IDEMPOT; RH_VIEW_LE_SUP]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `V:(real^2)view`; `W:(S)view`; `TT:idx->A`;
                 `\s. a % (f:S->real^2) s + b % (g:S->real^2) s`; `f:S->real^2`]
    RH_PRICE_COST_SUP_MAP_EQ_BOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `rh_price_cost (k:A ring) P (V:(real^2)view) TT = NONE` THENL
   [ASM_SMT_TAC[RH_BOT_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `c:real` o MATCH_MP RH_LABEL_CONVEXITY_SOME) THEN
  SUBGOAL_THEN
   `~(rh_price_cost (k:A ring) P
       (rh_view_sup (V:(real^2)view)
          (rh_view_map (W:(S)view) (\s. a % (f:S->real^2) s + b % g s))) TT =
      NONE)`
  MP_TAC THENL [ASM_REWRITE_TAC[option_DISTINCT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:real` o MATCH_MP RH_LABEL_CONVEXITY_SOME) THEN
  ASM_REWRITE_TAC[RH_BOT_LE] THEN
  MP_TAC(SPEC_ALL RH_PRICE_CONVEX_ON_COST_SUP_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:S->real^2`; `g:S->real^2`; `a:real`; `b:real`]) THEN
  ASM_SMT_TAC[rh_bot_unbot; REAL_ADD_RDISTRIB; REAL_MUL_LID]);;

let RH_PRICE_CONVEX_FREE_COPY = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (x:idx->B) (TT:idx->A).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k)
        ==> !(s:real^2) t a b.
              &0 <= a /\ &0 <= b /\ a + b = &1 /\
              rh_price_cost k P
                (rh_view_sup V (rh_view_copy (rh_view_carrier V) s x)) TT =
              rh_price_cost k P V TT /\
              rh_price_cost k P
                (rh_view_sup V (rh_view_copy (rh_view_carrier V) t x)) TT =
              rh_price_cost k P V TT
              ==> rh_price_cost k P
                    (rh_view_sup V
                       (rh_view_copy (rh_view_carrier V) (a % s + b % t) x)) TT =
                  rh_price_cost k P V TT`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `V:(real^2)view`;
                 `rh_view_copy (rh_view_carrier (V:(real^2)view)) (one:1)
                    (x:idx->B)`; `TT:idx->A`] RH_PRICE_CONVEX_FREE) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_COPY; RH_VIEW_MAP_COPY]);;

(* ------------------------------------------------------------------------- *)
(* Free insertions of held values.                                           *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_CONVEXITY_SUP_ABSORB = prove
 (`!U W:(S)view. rh_view_le U W ==> rh_view_sup W U = W`,
  ASM_SMT_TAC[RH_VIEW_LE_ANTISYM; RH_VIEW_LE_SUP]);;

let RH_LABEL_CONVEXITY_COPY_MONO = prove
 (`!(k:A ring) v (P:plane_price) (W:(real^2)view)
    (TT:idx->A) (s:real^2) (x:idx->B) (c:idx->C).
        rh_flex_price k v P /\ FINITE (rh_view_carrier W) /\
        (!y. y IN rh_view_carrier W ==> TT y IN ring_carrier k) /\
        (!e e'. e IN rh_view_carrier W /\ e' IN rh_view_carrier W /\
                c e = c e' ==> x e = x e')
        ==> rh_bot_le
              (rh_price_cost k P
                 (rh_view_sup W (rh_view_copy (rh_view_carrier W) s x)) TT)
              (rh_price_cost k P
                 (rh_view_sup W (rh_view_copy (rh_view_carrier W) s c)) TT)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_COST_MONO THEN
  EXISTS_TAC `v:A->real` THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT] THEN
  ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY]);;

let RH_LABEL_CONVEXITY_SUP_COPY_BASE = prove
 (`!(k:A ring) v (P:plane_price) (TT:idx->A).
        rh_plane_price k v P
        ==> !(V:(real^2)view) s (c:idx->idx->bool).
              rh_view_holds_base V s c
              ==> !W. rh_view_le V W /\ FINITE (rh_view_carrier W) /\
                      (!y. y IN rh_view_carrier W ==> TT y IN ring_carrier k)
                      ==> rh_price_cost k P
                            (rh_view_sup W (rh_view_copy (rh_view_carrier W) s c))
                            TT =
                          rh_price_cost k P W TT`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_plane_price; RH_PRICE_FLEX_PRICE]; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_BASE_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_LABEL_CONVEXITY_SUP_ABSORB; RH_VIEW_HAS_COPY_LE;
     RH_VIEW_HAS_MONO];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN X_GEN_TAC `W:(real^2)view` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `rh_view_carrier (rh_view_sup (W:(real^2)view)
        (rh_view_copy (rh_view_carrier W) s (c1:idx->idx->bool))) =
      rh_view_carrier W /\
      rh_view_le (V:(real^2)view)
        (rh_view_sup W (rh_view_copy (rh_view_carrier W) s c1))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; RH_VIEW_LE_TRANS;
       RH_VIEW_LE_SUP];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[RH_PRICE_COST_MONO; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
        INTER_IDEMPOT; RH_VIEW_LE_SUP]] THEN
    SUBGOAL_THEN
     `rh_price_cost (k:A ring) P (W:(real^2)view) TT =
      rh_price_cost k P
        (rh_view_sup (rh_view_sup W (rh_view_copy (rh_view_carrier W) s
                                        (c1:idx->idx->bool)))
           (rh_view_copy (rh_view_carrier W) s (c2:idx->idx->bool))) TT`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_PRICE_COST_MONO THEN EXISTS_TAC `v:A->real` THEN
    ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT] THEN
    REWRITE_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY] THEN
    ASM_SMT_TAC[RH_VIEW_LE_CARRIER_LEMMA];
    ASM_SIMP_TAC[RH_PRICE_CONVEX_FREE_COPY]]);;

let RH_LABEL_CONVEXITY_SUP_ASSOC = prove
 (`!U V W:(S)view.
        rh_view_sup U (rh_view_sup V W) = rh_view_sup (rh_view_sup U V) W`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; CONJ_ACI]);;

let RH_LABEL_CONVEXITY_SUP_COPY_AUX = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (TT:idx->A) (s:real^2) (x:idx->B).
        rh_plane_price k v P /\ rh_view_holds V s x
        ==> !W. rh_view_le V W /\ FINITE (rh_view_carrier W) /\
                (!y. y IN rh_view_carrier W ==> TT y IN ring_carrier k)
                ==> rh_price_cost k P
                      (rh_view_sup W (rh_view_copy (rh_view_carrier W) s x)) TT =
                    rh_price_cost k P W TT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_holds] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:idx->idx->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_plane_price; RH_PRICE_FLEX_PRICE]; ALL_TAC] THEN
  X_GEN_TAC `W:(real^2)view` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL RH_LABEL_CONVEXITY_SUP_COPY_BASE) THEN
    ASM_SMT_TAC[RH_LABEL_CONVEXITY_COPY_MONO; RH_VIEW_LE_CARRIER_LEMMA];
    ASM_SIMP_TAC[RH_PRICE_COST_MONO; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
      INTER_IDEMPOT; RH_VIEW_LE_SUP]]);;

let RH_LABEL_CONVEXITY_SUP_COPIES_AUX = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (TT:idx->A) (x:idx->B) (s:real^2->bool).
        rh_plane_price k v P /\ FINITE s /\ rh_view_holds_on V s x
        ==> !W. rh_view_le V W /\ FINITE (rh_view_carrier W) /\
                (!y. y IN rh_view_carrier W ==> TT y IN ring_carrier k)
                ==> rh_price_cost k P
                      (rh_view_sup W (rh_view_copies (rh_view_carrier W) s x)) TT =
                    rh_price_cost k P W TT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:real^2->bool`,`s:real^2->bool`) THEN
  MATCH_MP_TAC(INST_TYPE [`:real^2`,`:A`] FINITE_INDUCT_STRONG) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_COPIES_EMPTY; RH_LABEL_CONVEXITY_SUP_ABSORB;
     RH_VIEW_BOT_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:real^2`; `s:real^2->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_view_holds_on; FORALL_IN_INSERT] THEN STRIP_TAC THEN
  X_GEN_TAC `W:(real^2)view` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(t:real^2) INSERT s = {t} UNION s` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_COPIES_UNION; FINITE_SING; RH_VIEW_COPIES_SINGLETON;
    RH_LABEL_CONVEXITY_SUP_ASSOC] THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_sup (W:(real^2)view)
      (rh_view_copy (rh_view_carrier W) t (x:idx->B))) = rh_view_carrier W`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `rh_price_cost (k:A ring) (P:plane_price)
      (rh_view_sup (W:(real^2)view)
         (rh_view_copy (rh_view_carrier W) t (x:idx->B))) TT` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_view_holds_on; RH_VIEW_LE_TRANS; RH_VIEW_LE_SUP];
    ASM_SMT_TAC[RH_LABEL_CONVEXITY_SUP_COPY_AUX]]);;

let RH_PRICE_COST_SUP_COPIES = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (TT:idx->A) (s:real^2->bool) (x:idx->B).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        FINITE s /\ rh_view_holds_on V s x
        ==> rh_price_cost k P
              (rh_view_sup V (rh_view_copies (rh_view_carrier V) s x)) TT =
            rh_price_cost k P V TT`,
  ASM_SMT_TAC[RH_LABEL_CONVEXITY_SUP_COPIES_AUX; RH_VIEW_LE_REFL]);;

let RH_LABEL_CONVEXITY_SUP_JOIN_AUX = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (TT:idx->A) (s:B->real^2->bool) (x:B->idx->C) J.
        rh_plane_price k v P /\ FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        (!i. i IN J ==> rh_view_holds_on V (s i) (x i))
        ==> !W. rh_view_le V W /\ FINITE (rh_view_carrier W) /\
                (!y. y IN rh_view_carrier W ==> TT y IN ring_carrier k)
                ==> rh_price_cost k P
                      (rh_view_sup W
                         (rh_view_join (rh_view_carrier W) J
                            (\i. rh_view_copies (rh_view_carrier W) (s i)
                                                (x i)))) TT =
                    rh_price_cost k P W TT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] FINITE_INDUCT_STRONG) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_JOIN_EQ_SUP; RH_LABEL_CONVEXITY_SUP_ABSORB; RH_VIEW_BOT_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `W:(real^2)view` THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[CONJUNCT2 RH_VIEW_JOIN_EQ_SUP; RH_LABEL_CONVEXITY_SUP_ASSOC] THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_sup (W:(real^2)view)
      (rh_view_copies (rh_view_carrier W) ((s:B->real^2->bool) i)
                      ((x:B->idx->C) i))) = rh_view_carrier W`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES; INTER_IDEMPOT];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `rh_price_cost (k:A ring) (P:plane_price)
      (rh_view_sup (W:(real^2)view)
         (rh_view_copies (rh_view_carrier W) ((s:B->real^2->bool) i)
                         ((x:B->idx->C) i))) TT` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `rh_view_sup (W:(real^2)view)
         (rh_view_copies (rh_view_carrier W) ((s:B->real^2->bool) i)
                         ((x:B->idx->C) i))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[RH_VIEW_LE_TRANS; RH_VIEW_LE_SUP];
    ASM_SMT_TAC[RH_LABEL_CONVEXITY_SUP_COPIES_AUX]]);;

let RH_PRICE_COST_SUP_JOIN_COPIES = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (TT:idx->A) (J:B->bool) (s:B->real^2->bool)
    (x:B->idx->C).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        (!i. i IN J ==> rh_view_holds_on V (s i) (x i))
        ==> rh_price_cost k P
              (rh_view_sup V
                 (rh_view_join (rh_view_carrier V) J
                    (\i. rh_view_copies (rh_view_carrier V) (s i) (x i)))) TT =
            rh_price_cost k P V TT`,
  ASM_SMT_TAC[RH_LABEL_CONVEXITY_SUP_JOIN_AUX; RH_VIEW_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Centered prices.                                                          *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_CENTER_SUP_JOIN_COPIES = prove
 (`!(k:A ring) v (P:plane_price)
    (V:(real^2)view) (J:B->bool) (s:B->real^2->bool) (x:B->idx->C).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        (!i. i IN J ==> rh_view_holds_on (rh_view_center V) (s i) (x i))
        ==> rh_price_center k P
              (rh_view_sup V
                 (rh_view_join (rh_view_carrier V) J
                    (\i. rh_view_copies (rh_view_carrier V) (s i) (x i)))) =
            rh_price_center k P V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_center; RH_VIEW_CENTER_SUP_LEFT] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `rh_view_center (V:(real^2)view)`; `\x:idx. ring_1 (k:A ring)`;
                 `J:B->bool`; `s:B->real^2->bool`; `x:B->idx->C`]
    RH_PRICE_COST_SUP_JOIN_COPIES) THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_CENTER; RING_1]);;

let RH_LABEL_CONVEXITY_SUP_COMM = prove
 (`!V W:(S)view. rh_view_sup V W = rh_view_sup W V`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; CONJ_ACI]);;

let RH_PRICE_CONVEX_ON_CENTER = prove
 (`!(k:A ring) v (P:plane_price) (U:(S)view).
        rh_plane_price k v P /\ FINITE (rh_view_carrier U)
        ==> !(f:S->real^2) (g:S->real^2) a b.
              &0 <= a /\ &0 <= b /\ a + b = &1
              ==> rh_price_center k P (rh_view_map U (\s. a % f s + b % g s)) <=
                  a * rh_price_center k P (rh_view_map U f) +
                  b * rh_price_center k P (rh_view_map U g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!h:S->real^2.
       rh_view_center (rh_view_map (U:(S)view) h) =
       rh_view_sup (rh_view_atom (vec 0) (rh_view_carrier U)) (rh_view_map U h)`
  (fun th -> REWRITE_TAC[rh_price_center; th]) THENL
   [ASM_SMT_TAC[rh_view_center; RH_VIEW_REL_MAP; RH_LABEL_CONVEXITY_SUP_COMM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_CONVEX_ON_COST_SUP_MAP; RH_VIEW_REL_ATOM; RING_1]);;

let RH_PRICE_CENTER_MAP_ZERO = prove
 (`!(k:A ring) v (P:plane_price) (V:(S)view).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V)
        ==> rh_price_center k P (rh_view_map V (\s. vec 0)) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_center (rh_view_map (V:(S)view) (\s. vec 0:real^2)) =
    rh_view_center (rh_view_bot (rh_view_carrier V))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_CENTER_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_BOT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PRICE_CENTER_CENTER; RH_PRICE_CENTER_BOT]);;

(* ------------------------------------------------------------------------- *)
(* Cold prices: homogeneity and subadditivity in the placement.              *)
(* ------------------------------------------------------------------------- *)

let RH_COLD_PRICE_CENTER_HOM = prove
 (`!(k:A ring) (P:plane_price) (V:(real^2)view) a.
        rh_cold_price k P /\ FINITE (rh_view_carrier V) /\ &0 <= a
        ==> rh_price_center k P (rh_view_map V (\x. a % x)) =
            a * rh_price_center k P V`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ASM_CASES_TAC `a = &0` THENL
   [ASM_SIMP_TAC[VECTOR_MUL_LZERO; REAL_MUL_LZERO; RH_PRICE_CENTER_MAP_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[rh_price_center] THEN
  SUBGOAL_THEN
   `rh_view_center (rh_view_map (V:(real^2)view) (\x. a % x)) =
    rh_view_map (rh_view_center V) (\x. a % x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_MAP_CENTER; VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_COST_MAP; RH_VIEW_REL_CENTER; RING_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `rh_view_layout (rh_view_center (V:(real^2)view))`;
                 `rh_view_expand (k:A ring) (rh_view_center (V:(real^2)view))
                    (\x:idx. ring_1 k)`; `a:real`] RH_COLD_PRICE_HOM) THEN
  ASM_REWRITE_TAC[RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM rh_price_cost] THEN
  SPEC_TAC(`rh_price_cost (k:A ring) P (rh_view_center (V:(real^2)view))
              (\x:idx. ring_1 k)`, `c:real option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[rh_scale_bot; rh_bot_unbot; REAL_MUL_RZERO]);;

let RH_COLD_PRICE_CENTER_MAP_ADD_LE = prove
 (`!(k:A ring) (P:plane_price) (V:(S)view)
    (f:S->real^2) (g:S->real^2).
        rh_cold_price k P /\ FINITE (rh_view_carrier V)
        ==> rh_price_center k P (rh_view_map V (\s. f s + g s)) <=
            rh_price_center k P (rh_view_map V f) +
            rh_price_center k P (rh_view_map V g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
                 `P:plane_price`; `V:(S)view`] RH_PRICE_CONVEX_ON_CENTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:S->real^2`; `g:S->real^2`;
                             `inv(&2)`; `inv(&2)`]) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_map (V:(S)view) (\s. inv(&2) % (f:S->real^2) s + inv(&2) % g s) =
    rh_view_map (rh_view_map V (\s. f s + g s)) (\x. inv(&2) % x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RH_VIEW_MAP_MAP] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_COLD_PRICE_CENTER_HOM; RH_VIEW_REL_MAP]);;
