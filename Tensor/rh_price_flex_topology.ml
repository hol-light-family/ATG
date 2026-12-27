(* ========================================================================= *)
(* The pointwise topology on flexible prices for a fixed field and absolute  *)
(* value: the topology induced by the map from a price to its values on all  *)
(* placed tensors (raw tensors). Values are continuous, real values are      *)
(* continuous, the set of values of flexible prices is closed (limits of     *)
(* flexible prices are flexible), so a closed set of flexible prices         *)
(* bounded above at each tensor is compact.                                  *)
(*                                                                           *)
(*   rh_flex_price_pointwise k P     the values of P on the raw tensors      *)
(*   rh_flex_price_topology k v      the pointwise topology on the flexible  *)
(*                                   prices                                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml,                         *)
(* Tensor/rh_price_soft.ml, Tensor/rh_price_limit.ml and                     *)
(* Tensor/tr_schanuel_tensor_price_tensor.ml).                               *)
(* - Flexible prices are value functions P:(S)layout->(idx->A)->real option  *)
(*   with rh_flex_price k v P (the field is a ring k:A ring). The raw        *)
(*   tensors are the pairs r = (L,TT) with tr_schanuel_tensor_price_raw k r  *)
(*   (TT with values in ring_carrier k on the format of L); the layout and   *)
(*   the tensor of r are FST r and SND r.                                    *)
(* - rh_flex_price_pointwise k P is the function r -> P (FST r) (SND r)      *)
(*   restricted (RESTRICTION) to the raw pairs, so that it is a point of     *)
(*   the product space product_topology (raw pairs) (\r. rh_bot_topology)    *)
(*   (rh_bot_topology is the order topology of the reals with a bottom       *)
(*   element, real option, of Tensor/rh_price_soft.ml).                      *)
(* - rh_flex_price_topology k v is a topology on the type of value           *)
(*   functions whose topspace is the set of flexible prices: the topology    *)
(*   induced by rh_flex_price_pointwise k (open sets are the sets of         *)
(*   flexible prices whose pointwise values lie in an open set of the        *)
(*   product). Value functions are unspecified at tensors with values off    *)
(*   the carrier, so rh_flex_price_pointwise k is injective only up to such  *)
(*   values: two flexible prices with the same pointwise values agree on     *)
(*   all raw tensors. The topology is therefore not Hausdorff (what is       *)
(*   needed of it is compactness and continuity, for the selection lemma of  *)
(*   Tensor/tr_schanuel_thermal_price_compact_selection.ml).                 *)
(* - Continuity is continuous_map; closed and compact sets are closed_in     *)
(*   and compact_in. RH_FLEX_PRICE_IS_CLOSED_EMBEDDING_POINTWISE states the  *)
(*   closedness of the image of rh_flex_price_pointwise k.                   *)
(* - The placed tensors are L:(S)layout and TT:idx->A with values in the     *)
(*   ring on the format.                                                     *)
(* - RH_FLEX_PRICE_IS_COMPACT_OF_BDD_ABOVE: the bound is z:real option.      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_tensor.ml";;
needs "Tensor/rh_price_soft.ml";;
needs "Tensor/rh_price_limit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_flex_price_pointwise = new_definition
 `rh_flex_price_pointwise (k:A ring) (P:flex_price) =
    RESTRICTION {r | tr_schanuel_tensor_price_raw k r}
                (\r. P (FST r) (SND r))`;;

let rh_flex_price_topology = new_definition
 `rh_flex_price_topology (k:A ring) (v:A->real) =
    topology
     {u:flex_price->bool |
        ?w. open_in (product_topology {r | tr_schanuel_tensor_price_raw k r}
                       (\r. rh_bot_topology)) w /\
            u = {P | rh_flex_price k v P /\ rh_flex_price_pointwise k P IN w}}`;;

let RH_FLEX_TOPOLOGY_PULLBACK = prove
 (`!(top:B topology) (f:A->B) (D:A->bool).
        istopology {u | ?w. open_in top w /\ u = {x | D x /\ f x IN w}}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[istopology; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `{}:B->bool` THEN
    REWRITE_TAC[OPEN_IN_EMPTY; NOT_IN_EMPTY; EMPTY_GSPEC];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `w1:B->bool` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `w2:B->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `w1 INTER w2:B->bool` THEN ASM_SIMP_TAC[OPEN_IN_INTER] THEN
    SET_TAC[];
    X_GEN_TAC `k:(A->bool)->bool` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:(A->bool)->B->bool`) THEN
    EXISTS_TAC `UNIONS (IMAGE (w:(A->bool)->B->bool) k)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_UNIONS THEN ASM_SIMP_TAC[FORALL_IN_IMAGE];
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSION; IN_ELIM_THM]) THEN
      REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM; EXISTS_IN_IMAGE] THEN
      ASM_MESON_TAC[]]]);;

let RH_FLEX_TOPOLOGY_PULLBACK_OPEN = prove
 (`!(top:B topology) (f:A->B) (D:A->bool) u.
        open_in (topology {u | ?w. open_in top w /\ u = {x | D x /\ f x IN w}})
                u <=>
        ?w. open_in top w /\ u = {x | D x /\ f x IN w}`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL RH_FLEX_TOPOLOGY_PULLBACK) THEN
  REWRITE_TAC[topology_tybij] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM]);;

let RH_FLEX_TOPOLOGY_PULLBACK_TOPSPACE = prove
 (`!(top:B topology) (f:A->B) (D:A->bool).
        topspace (topology {u | ?w. open_in top w /\
                                    u = {x | D x /\ f x IN w}}) =
        {x | D x /\ f x IN topspace top}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[topspace; RH_FLEX_TOPOLOGY_PULLBACK_OPEN; EXTENSION;
    IN_UNIONS; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC THEN EXISTS_TAC `{y:A | D y /\ (f:A->B) y IN t}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let RH_FLEX_PRICE_TOPOLOGY_POINTWISE_IN = prove
 (`!(k:A ring) (P:flex_price).
        rh_flex_price_pointwise k P IN
        topspace (product_topology
                    {r:(S)layout#(idx->A) | tr_schanuel_tensor_price_raw k r}
                    (\r. rh_bot_topology))`,
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
              o_DEF; RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV; rh_flex_price_pointwise;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let RH_FLEX_PRICE_TOPOLOGY_OPEN = prove
 (`!(k:A ring) v u.
        open_in (rh_flex_price_topology k v) u <=>
        ?w. open_in (product_topology
                       {r:(S)layout#(idx->A) | tr_schanuel_tensor_price_raw k r}
                       (\r. rh_bot_topology)) w /\
            u = {P | rh_flex_price k v P /\ rh_flex_price_pointwise k P IN w}`,
  REWRITE_TAC[rh_flex_price_topology; RH_FLEX_TOPOLOGY_PULLBACK_OPEN]);;

let RH_FLEX_PRICE_TOPOLOGY_TOPSPACE = prove
 (`!(k:A ring) v.
        topspace (rh_flex_price_topology k v) =
        {P:flex_price | rh_flex_price k v P}`,
  REWRITE_TAC[rh_flex_price_topology; RH_FLEX_TOPOLOGY_PULLBACK_TOPSPACE;
              RH_FLEX_PRICE_TOPOLOGY_POINTWISE_IN]);;

let RH_FLEX_PRICE_CONTINUOUS_POINTWISE = prove
 (`!(k:A ring) v.
        continuous_map
          (rh_flex_price_topology k v,
           product_topology
             {r:(S)layout#(idx->A) | tr_schanuel_tensor_price_raw k r}
             (\r. rh_bot_topology))
          (rh_flex_price_pointwise k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[continuous_map; RH_FLEX_PRICE_TOPOLOGY_POINTWISE_IN] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_FLEX_PRICE_TOPOLOGY_OPEN] THEN
  EXISTS_TAC `u:((S)layout#(idx->A)->real option)->bool` THEN
  ASM_REWRITE_TAC[RH_FLEX_PRICE_TOPOLOGY_TOPSPACE; IN_ELIM_THM]);;

let RH_FLEX_PRICE_CONTINUOUS_VAL = prove
 (`!(k:A ring) v (L:(S)layout) TT.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> continuous_map (rh_flex_price_topology k v,rh_bot_topology)
              (\P:flex_price. P L TT)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `(\q:(S)layout#(idx->A)->real option. q (L,TT)) o
              rh_flex_price_pointwise (k:A ring)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[o_THM; rh_flex_price_pointwise; RESTRICTION; IN_ELIM_THM;
                    tr_schanuel_tensor_price_raw];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology
                  {r:(S)layout#(idx->A) | tr_schanuel_tensor_price_raw k r}
                  (\r. rh_bot_topology)` THEN
    ASM_SMT_TAC[RH_FLEX_PRICE_CONTINUOUS_POINTWISE; CONTINUOUS_MAP_PRODUCT_PROJECTION;
      tr_schanuel_tensor_price_raw]]);;

let RH_FLEX_PRICE_CONTINUOUS_REAL = prove
 (`!(k:A ring) v (L:(S)layout) TT.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> continuous_map (rh_flex_price_topology k v,euclideanreal)
              (\P:flex_price.
                 rh_flex_price_real P L TT)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(S)layout)
                     ==> (TT:idx->A) x = ring_0 k` THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\P:flex_price. &0` THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
      RH_FLEX_PRICE_TOPOLOGY_TOPSPACE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_VAL_EQ_BOT; rh_bot_unbot];
    ALL_TAC] THEN
  REWRITE_TAC[rh_flex_price_real] THEN
  SUBGOAL_THEN
   `(\P:flex_price. rh_bot_unbot (&0) (P L TT)) =
    rh_bot_unbot (&0) o (\P. P L TT)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology rh_bot_topology {x:real option | ~(x = NONE)}` THEN
  ASM_SIMP_TAC[RH_BOT_CONTINUOUS_ON_UNBOT; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
    RH_FLEX_PRICE_CONTINUOUS_VAL; SUBSET; FORALL_IN_IMAGE; RH_FLEX_PRICE_TOPOLOGY_TOPSPACE;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT]);;

let RH_FLEX_PRICE_IS_CLOSED_EMBEDDING_POINTWISE = prove
 (`!(k:A ring) v.
        closed_in
          (product_topology
             {r:(S)layout#(idx->A) | tr_schanuel_tensor_price_raw k r}
             (\r. rh_bot_topology))
          (IMAGE (rh_flex_price_pointwise k)
                 {P:flex_price | rh_flex_price k v P})`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `PT = product_topology
                     {r:(S)layout#(idx->A) | tr_schanuel_tensor_price_raw k r}
                     (\r. rh_bot_topology)` THEN
  ABBREV_TAC `II = IMAGE (rh_flex_price_pointwise (k:A ring))
                      {P:flex_price |
                         rh_flex_price k v P}` THEN
  REWRITE_TAC[CLOSED_IN_CONTAINS_DERIVED_SET] THEN CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "II" THEN EXPAND_TAC "PT" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RH_FLEX_PRICE_TOPOLOGY_POINTWISE_IN]] THEN
  REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `q:(S)layout#(idx->A)->real option` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:(S)layout#(idx->A)->real option) IN topspace PT`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_DERIVED_SET_OF]; ALL_TAC] THEN
  SUBGOAL_THEN `?P0:flex_price. rh_flex_price k v P0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_DERIVED_SET_OF; OPEN_IN_TOPSPACE; IN_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC `l = atpointof PT (q:(S)layout#(idx->A)->real option) within II` THEN
  SUBGOAL_THEN `~trivial_limit (l:((S)layout#(idx->A)->real option)net)`
  ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN ASM_REWRITE_TAC[TRIVIAL_LIMIT_ATPOINTOF_WITHIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `limit PT (\x:(S)layout#(idx->A)->real option. x) q l`
  ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN MATCH_MP_TAC LIMIT_WITHIN_SUBSET THEN
    EXISTS_TAC `(:(S)layout#(idx->A)->real option)` THEN
    ASM_REWRITE_TAC[NET_WITHIN_UNIV; SUBSET_UNIV; LIMIT_ATPOINTOF] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `v':((S)layout#(idx->A)->real option)->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Pn:((S)layout#(idx->A)->real option)->flex_price.
        (!x. rh_flex_price (k:A ring) v (Pn x)) /\
        (!x. x IN II ==> rh_flex_price_pointwise k (Pn x) = x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM FORALL_AND_THM; GSYM SKOLEM_THM] THEN EXPAND_TAC "II" THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\x:(S)layout#(idx->A)->real option. (k:A ring)`;
    `l:((S)layout#(idx->A)->real option)net`;
    `\x:(S)layout#(idx->A)->real option. \y:A. y`;
    `\x:(S)layout#(idx->A)->real option. (v:A->real)`; `v:A->real`;
    `Pn:((S)layout#(idx->A)->real option)->flex_price`;
    `\(L:(S)layout) (TT:idx->A). (q:(S)layout#(idx->A)->real option) (L,TT)`]
   RH_PRICE_MODEL_FLEX_PRICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_FLEX_PRICE_FIELD];
      ASM_SMT_TAC[RH_FLEX_PRICE_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
      ASM_REWRITE_TAC[];
      SIMP_TAC[rh_price_model; EVENTUALLY_TRUE];
      SIMP_TAC[rh_price_tracks; EVENTUALLY_TRUE];
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[rh_price_converges; ETA_AX] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC LIMIT_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\x:(S)layout#(idx->A)->real option. x (L,TT)` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "l" THEN REWRITE_TAC[EVENTUALLY_WITHIN_IMP] THEN
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
      X_GEN_TAC `x:(S)layout#(idx->A)->real option` THEN BETA_TAC THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `rh_flex_price_pointwise (k:A ring)
          ((Pn:((S)layout#(idx->A)->real option)->
               flex_price) x) = x` MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o C AP_THM `(L:(S)layout,TT:idx->A)`) THEN
      ASM_REWRITE_TAC[rh_flex_price_pointwise; RESTRICTION; IN_ELIM_THM;
                      tr_schanuel_tensor_price_raw] THEN MESON_TAC[];
      UNDISCH_TAC `limit PT (\x:(S)layout#(idx->A)->real option. x) q l` THEN
      EXPAND_TAC "PT" THEN ASM_SIMP_TAC[LIMIT_COMPONENTWISE; IN_ELIM_THM;
        tr_schanuel_tensor_price_raw]];
    ALL_TAC] THEN
  DISCH_TAC THEN EXPAND_TAC "II" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `\(L:(S)layout) (TT:idx->A). (q:(S)layout#(idx->A)->real option) (L,TT)` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(q:(S)layout#(idx->A)->real option) IN topspace PT` THEN
  EXPAND_TAC "PT" THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM; EXTENSIONAL;
    FUN_EQ_THM; rh_flex_price_pointwise; RESTRICTION; FORALL_PAIR_THM] THEN
  MESON_TAC[]);;

let RH_FLEX_TOPOLOGY_PULLBACK_COMPACT = prove
 (`!(top:B topology) (f:A->B) (D:A->bool) C.
        (!x. x IN C ==> D x) /\ compact_in top (IMAGE f C)
        ==> compact_in
              (topology {u | ?w. open_in top w /\ u = {x | D x /\ f x IN w}}) C`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[compact_in; RH_FLEX_TOPOLOGY_PULLBACK_TOPSPACE;
              RH_FLEX_TOPOLOGY_PULLBACK_OPEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cover"))) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `U:(A->bool)->bool` THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `w:(A->bool)->B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w") ASSUME_TAC) THEN
  REMOVE_THEN "cover" (MP_TAC o SPEC `IMAGE (w:(A->bool)->B->bool) U`) THEN
  ASM_SIMP_TAC[FORALL_IN_IMAGE; EXISTS_FINITE_SUBSET_IMAGE] THEN
  SUBGOAL_THEN
   `!u x. u IN U /\ x IN C ==> (x IN u <=> (f:A->B) x IN w u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "w" (fun th -> GEN_REWRITE_TAC
     (LAND_CONV o RAND_CONV) [CONJUNCT2(MATCH_MP th (ASSUME `(u:A->bool) IN U`))]) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  ASM_SMT_TAC[IN_UNIONS]);;

let RH_FLEX_PRICE_IS_COMPACT_OF_BDD_ABOVE = prove
 (`!(k:A ring) v (C:flex_price->bool).
        closed_in (rh_flex_price_topology k v) C /\
        (!L TT. (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
                ==> ?z. !P. P IN C ==> rh_bot_le (P L TT) z)
        ==> compact_in (rh_flex_price_topology k v) C`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "bd")) THEN
  ABBREV_TAC `PT = product_topology
                     {r:(S)layout#(idx->A) | tr_schanuel_tensor_price_raw k r}
                     (\r. rh_bot_topology)` THEN
  ASM_REWRITE_TAC[closed_in; RH_FLEX_PRICE_TOPOLOGY_OPEN;
                  RH_FLEX_PRICE_TOPOLOGY_TOPSPACE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:((S)layout#(idx->A)->real option)->bool`
      STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!P. P IN C <=>
        rh_flex_price (k:A ring) v (P:flex_price) /\
        ~(rh_flex_price_pointwise k P IN w)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rh_flex_price_topology] THEN
  MATCH_MP_TAC RH_FLEX_TOPOLOGY_PULLBACK_COMPACT THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[ETA_AX]] THEN
  SUBGOAL_THEN
   `?b. !r:(S)layout#(idx->A).
        tr_schanuel_tensor_price_raw k r
        ==> !P. P IN C ==> rh_bot_le (P (FST r) (SND r)) (SOME(b r))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM; FORALL_PAIR_THM;
                tr_schanuel_tensor_price_raw] THEN
    MAP_EVERY X_GEN_TAC [`L:(S)layout`; `TT:idx->A`] THEN
    USE_THEN "bd" (fun th -> DISCH_THEN
     (X_CHOOSE_THEN `z:real option` (LABEL_TAC "z") o MATCH_MP th)) THEN
    EXISTS_TAC `rh_bot_unbot (&0) z` THEN
    X_GEN_TAC `P:flex_price` THEN
    REMOVE_THEN "z" (MP_TAC o SPEC `P:flex_price`) THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> (a ==> b) ==> (a ==> c)`) THEN
    SPEC_TAC(`z:real option`,`z:real option`) THEN
    SPEC_TAC(`(P:flex_price) L TT`,`y:real option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_bot_unbot];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `cartesian_product
      {r:(S)layout#(idx->A) | tr_schanuel_tensor_price_raw k r}
      (\r. {x | rh_bot_le x (SOME(b r))})` THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "PT" THEN
    REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT; RH_BOT_TOPOLOGY_COMPACT_LE];
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; cartesian_product; IN_ELIM_THM;
      rh_flex_price_pointwise; RESTRICTION; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    SUBGOAL_THEN
     `IMAGE (rh_flex_price_pointwise (k:A ring)) C =
      IMAGE (rh_flex_price_pointwise k)
        {P:flex_price | rh_flex_price k v P} DIFF w` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_DIFF; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      ASM_SMT_TAC[CLOSED_IN_DIFF; RH_FLEX_PRICE_IS_CLOSED_EMBEDDING_POINTWISE]]]);;
