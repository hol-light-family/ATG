(* ========================================================================= *)
(* The geometry of wire metrics of prices. The geometry laws (wire laws,     *)
(* compactness, stretch), the distance map of prices is proper, stretch with *)
(* incidence (inserted sites lie between the retracted ones), the family of  *)
(* finite wire metrics of prices (a family in the sense of                   *)
(* Tensor/tr_tensor_wire_geometry_defs.ml), the planar price from a non-tree *)
(* price, CAT(0) spaces from segments, the compactness construction of       *)
(* geodesic hulls on formal terms (requests, terms) and its metric           *)
(* realization, and the joint convexity of prices along betweenness and      *)
(* along chords of a CAT(0) space.                                           *)
(*                                                                           *)
(*   tr_schanuel_cube_geodesic_geometry k (:S) (:T)   the geometry laws      *)
(*   tr_schanuel_cube_geodesic_family k               the family of the wire *)
(*                                                    metrics of prices      *)
(*   (S)tr_schanuel_cube_geodesic_term, _term_leaf, _term_join               *)
(*                                                    formal terms           *)
(*   tr_schanuel_cube_geodesic_term_height            the height of a term   *)
(*   tr_schanuel_cube_geodesic_request k v            the request of v       *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml;                       *)
(* Tensor/tr_tensor_wire_geometry_defs.ml and                                *)
(* Tensor/tr_tensor_wire_geometry_comparison.ml;                             *)
(* Tensor/tr_schanuel_cat_basic.ml).                                         *)
(* - The geometry laws are the predicate                                     *)
(*   tr_schanuel_cube_geodesic_geometry k (:S) (:T) with phantom type        *)
(*   arguments: field k, the wire laws of all prices on S and on T,          *)
(*   compactness of the prices on S and on T with bounded distances, and     *)
(*   stretch from finite site sets of S to finite site sets of T. Each       *)
(*   theorem assumes them at the site types that it uses. None of the price  *)
(*   laws is a hypothesis: the proof of TR_SCHANUEL_CUBE_PLANE_GEOMETRY      *)
(*   (the geometry laws at (:S) (:T) for a field k with a homomorphism into  *)
(*   C) cites the theorems TR_SCHANUEL_TENSOR_PRICE_WIRELAWS of              *)
(*   Tensor/tr_schanuel_tensor_price_mask.ml,                                *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT of                               *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml and                           *)
(*   TR_SCHANUEL_TENSOR_PRICE_STRETCH of                                     *)
(*   Tensor/tr_schanuel_tensor_price_extension.ml, so this file also needs   *)
(*   those files; and the proof of TR_SCHANUEL_CUBE_GEODESIC_PULL_LE (used   *)
(*   for _PULL_EQ_ON, _PULL_EQ, _REALIZE, _JOINT, _CHORD) cites the theorem  *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE of                                  *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml.                              *)
(* - A price whose wire distance is the distance of a metric space is given  *)
(*   with a metric m:S metric (Multivariate/metric.ml):                      *)
(*   tr_schanuel_tensor_price_price_d k p a b = mdist m (a,b) for a, b in    *)
(*   mspace m; maps into the space take values in mspace m.                  *)
(* - Finite sets of sites are finite nonempty site sets of a type.           *)
(*   TR_SCHANUEL_CUBE_GEODESIC_TERMS and _REALIZE do not ask for finitely    *)
(*   many sites: they assume a bound M for all distances of p.               *)
(* - TR_SCHANUEL_CUBE_GEODESIC_PROPER: that the distance map is proper is    *)
(*   continuity and proper_map (closed, compact fibres) from the price       *)
(*   topology to the product topology on S -> S -> real (product of          *)
(*   products of euclideanreal).                                             *)
(* - The members of the family are, as in                                    *)
(*   Tensor/tr_tensor_wire_geometry_defs.ml, distances on finite nonempty    *)
(*   site sets s of one type I: tr_schanuel_cube_geodesic_family k s d iff   *)
(*   some price on I has wire distance d on s.                               *)
(*   TR_SCHANUEL_CUBE_GEODESIC_FAMILY proves tr_tensor_wire_geometry_family  *)
(*   of it from tr_schanuel_cube_geodesic_geometry k (:I) (:I).              *)
(* - Terms: the last argument of tr_schanuel_cube_geodesic_term_join is any  *)
(*   real t; requests of joins with t outside [0,1] are trivial (all         *)
(*   prices). tr_schanuel_cube_geodesic_request k v is a set of prices on    *)
(*   the site type of terms.                                                 *)
(* - TR_SCHANUEL_CUBE_GEODESIC_REALIZE: the metric space is on the type of   *)
(*   sets of terms, with a metric m whose points are the classes of terms    *)
(*   at wire distance 0; that q pulls back to p along f is equality of       *)
(*   prices.                                                                 *)
(* - TR_SCHANUEL_CUBE_GEODESIC_SPACE_OF_SEGMENTS uses the family on num (an  *)
(*   infinite site type).                                                    *)
(* - TR_SCHANUEL_CUBE_GEODESIC_PLANE: that p is a non-tree price is          *)
(*   tr_tensor_wire_geometry_non_tree s (tr_schanuel_tensor_price_price_d k  *)
(*   p) on a finite nonempty site set s.                                     *)
(* - Parameters in the unit interval are reals r with 0 <= r <= 1;           *)
(*   betweenness is tr_tensor_wire_geometry_between; a sum of site types is  *)
(*   S + T (inclusions INL, INR).                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 46 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/metric.ml";;
needs "Tensor/tr_schanuel_cat_basic.ml";;
needs "Tensor/tr_tensor_wire_geometry_comparison.ml";;
needs "Tensor/tr_schanuel_tensor_price_basic.ml";;
needs "Tensor/lib_nets.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
needs "Tensor/tr_schanuel_tensor_price_extension.ml";;
needs "Tensor/tr_schanuel_tensor_price_mask.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The geometry laws.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_geodesic_geometry = new_definition
 `tr_schanuel_cube_geodesic_geometry (k:A ring) (sty:S->bool) (tty:T->bool) <=>
    field k /\
    (!p:(S)layout#(idx->A)->real.
        tr_schanuel_tensor_price_is_price k p
        ==> tr_tensor_wire_geometry_wire_laws (:S)
              (tr_schanuel_tensor_price_price_d k p)) /\
    (!p:(T)layout#(idx->A)->real.
        tr_schanuel_tensor_price_is_price k p
        ==> tr_tensor_wire_geometry_wire_laws (:T)
              (tr_schanuel_tensor_price_price_d k p)) /\
    (!D:S->S->real.
        compact_in (tr_schanuel_tensor_price_price_topology k)
          {p:(S)layout#(idx->A)->real |
             p IN tr_schanuel_tensor_price_price k /\
             !a b. tr_schanuel_tensor_price_price_d k p a b <= D a b}) /\
    (!D:T->T->real.
        compact_in (tr_schanuel_tensor_price_price_topology k)
          {p:(T)layout#(idx->A)->real |
             p IN tr_schanuel_tensor_price_price k /\
             !a b. tr_schanuel_tensor_price_price_d k p a b <= D a b}) /\
    (!(p:(S)layout#(idx->A)->real) (s:S->bool) (t:T->bool) (i:S->T)
      (f:T->S) (g:T->S) (r:real).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
        (!a. a IN s ==> i a IN t) /\
        (!b. b IN t ==> f b IN s /\ g b IN s) /\
        (!a. a IN s ==> f (i a) = a /\ g (i a) = a) /\
        &0 <= r /\ r <= &1
        ==> ?q. tr_schanuel_tensor_price_is_price k q /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET s
                     ==> q (tr_schanuel_tensor_price_obj_map k i x) = p x) /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET t
                     ==> q x <= (&1 - r) * p (tr_schanuel_tensor_price_obj_map k f x) +
                                r * p (tr_schanuel_tensor_price_obj_map k g x)))`;;

let TR_SCHANUEL_CUBE_PLANE_GEOMETRY = prove
 (`!(k:A ring) (e:A->complex).
        field k /\ ring_homomorphism (k,complex_ring) e
        ==> tr_schanuel_cube_geodesic_geometry k (:S) (:T)`,
  ASM_SIMP_TAC[tr_schanuel_cube_geodesic_geometry; TR_SCHANUEL_TENSOR_PRICE_WIRELAWS;
    TR_SCHANUEL_TENSOR_PRICE_STRETCH; TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT]);;

let TR_SCHANUEL_CUBE_GEODESIC_PULL_ID = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> tr_schanuel_tensor_price_price_pull k p (\s. s) = p`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_EXT; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID]);;

let TR_SCHANUEL_CUBE_GEODESIC_EDGE_MAP = prove
 (`!(k:A ring) (f:S->S') a b.
        tr_schanuel_tensor_price_obj_map k f
          (tr_schanuel_tensor_price_raw_obj k
             (tr_schanuel_tensor_price_raw_edge k a b (ixnums 2))) =
        tr_schanuel_tensor_price_raw_obj k
          (tr_schanuel_tensor_price_raw_edge k (f a) (f b) (ixnums 2))`,
  REPEAT GEN_TAC THEN SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_EDGE; TR_BASIC_FINITE_IXNUMS]);;

let TR_SCHANUEL_CUBE_GEODESIC_EDGE_SUPP = prove
 (`!(k:A ring) (a:S) b.
        tr_schanuel_tensor_price_raw_obj k
          (tr_schanuel_tensor_price_raw_edge k a b (ixnums 2)) IN
        tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k
          (tr_schanuel_tensor_price_raw_obj k
             (tr_schanuel_tensor_price_raw_edge k a b (ixnums 2))) SUBSET {a,b}`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN; TR_BASIC_FINITE_IXNUMS;
           TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_SUPP]);;

let TR_SCHANUEL_CUBE_GEODESIC_D_LE = prove
 (`!(k:A ring) (q:(T)layout#(idx->A)->real) (p:(S)layout#(idx->A)->real)
    (f:T->S) g r t x y.
        (!x. x IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k x SUBSET t
             ==> q x <= (&1 - r) * p (tr_schanuel_tensor_price_obj_map k f x) +
                        r * p (tr_schanuel_tensor_price_obj_map k g x)) /\
        x IN t /\ y IN t
        ==> tr_schanuel_tensor_price_price_d k q x y <=
            (&1 - r) * tr_schanuel_tensor_price_price_d k p (f x) (f y) +
            r * tr_schanuel_tensor_price_price_d k p (g x) (g y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_d;
    GSYM TR_SCHANUEL_CUBE_GEODESIC_EDGE_MAP] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_GEODESIC_EDGE_SUPP]);;

let TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON = prove
 (`!(k:A ring) (q:(T)layout#(idx->A)->real) (p:(S)layout#(idx->A)->real)
    (i:S->T) s a b.
        (!x. x IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k x SUBSET s
             ==> q (tr_schanuel_tensor_price_obj_map k i x) = p x) /\
        a IN s /\ b IN s
        ==> tr_schanuel_tensor_price_price_d k q (i a) (i b) =
            tr_schanuel_tensor_price_price_d k p a b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_d;
    GSYM TR_SCHANUEL_CUBE_GEODESIC_EDGE_MAP] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_GEODESIC_EDGE_SUPP]);;

let TR_SCHANUEL_CUBE_GEODESIC_RETRACT = prove
 (`!s:S->bool. ~(s = {}) ==> ?r. (!a. r a IN s) /\ (!a. a IN s ==> r a = a)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\a:S. if a IN s then a else @b. b IN s` THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_CUBE_GEODESIC_LIMIT_D = prove
 (`!(k:A ring) (f:B->(S)layout#(idx->A)->real) q (u:B net) a b.
        limit (tr_schanuel_tensor_price_price_topology k) f q u
        ==> limit euclideanreal
              (\i. tr_schanuel_tensor_price_price_d k (f i) a b)
              (tr_schanuel_tensor_price_price_d k q a b) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:B net`;
                 `tr_schanuel_tensor_price_price_topology (k:A ring):((S)layout#(idx->A)->real)topology`;
                 `euclideanreal`; `f:B->(S)layout#(idx->A)->real`;
                 `\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k p a b`;
                 `q:(S)layout#(idx->A)->real`] CONTINUOUS_MAP_LIMIT) THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_D; o_DEF]);;

let TR_SCHANUEL_CUBE_GEODESIC_LIMIT_FINER = prove
 (`!(top:B topology) (f:A->B) l n u.
        limit top f l n /\ lib_tendsto (\x. x) u n ==> limit top f l u`,
  REWRITE_TAC[limit; lib_tendsto; ETA_AX] THEN MESON_TAC[]);;

let TR_SCHANUEL_CUBE_GEODESIC_ULTRALIMIT = prove
 (`!(k:A ring) (D:S->S->real) (f:B->(S)layout#(idx->A)->real) (u:B net).
        (!D:S->S->real.
            compact_in (tr_schanuel_tensor_price_price_topology k)
              {p:(S)layout#(idx->A)->real |
                 p IN tr_schanuel_tensor_price_price k /\
                 !a b. tr_schanuel_tensor_price_price_d k p a b <= D a b}) /\
        lib_ultrafilter u /\
        (!i. f i IN tr_schanuel_tensor_price_price k) /\
        (!a b. eventually (\i. tr_schanuel_tensor_price_price_d k (f i) a b <= D a b) u)
        ==> ?q. limit (tr_schanuel_tensor_price_price_topology k) f q u`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_ULTRALIMIT;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC]);;

let TR_SCHANUEL_CUBE_GEODESIC_CLOSURE_NET = prove
 (`!(top:C topology) (f:B->C) (s:B->bool) y.
        y IN topspace top /\
        (!v. open_in top v /\ y IN v ==> ?x. x IN s /\ f x IN v)
        ==> ?u. lib_ultrafilter u /\ eventually (\x. x IN s) u /\ limit top f y u`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `fb = {{x:B | x IN s /\ (f:B->C) x IN v} | v | open_in top v /\ y IN v}` THEN
  SUBGOAL_THEN `!a b:B->bool. a IN fb /\ b IN fb ==> a INTER b IN fb` ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `v INTER v':C->bool` THEN ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `lib_net_of (fb:(B->bool)->bool)` LIB_ULTRAFILTER_EXISTS) THEN
  ASM_SIMP_TAC[trivial_limit; LIB_EVENTUALLY_NET_OF] THEN ANTS_TAC THENL
   [REWRITE_TAC[DE_MORGAN_THM; NOT_EXISTS_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "fb" THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      ASM_SMT_TAC[OPEN_IN_TOPSPACE];
      X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[TAUT `~a \/ ~b <=> a ==> ~b`] THEN
      EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:C->bool` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[NOT_FORALL_THM; IN_ELIM_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:B net` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!P. (?w. w IN fb /\ !x:B. x IN w ==> P x) ==> eventually P u` ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_tendsto; ETA_AX; LIB_EVENTUALLY_NET_OF];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `{x:B | x IN s /\ (f:B->C) x IN topspace top}` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "fb" THEN ASM_SMT_TAC[OPEN_IN_TOPSPACE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[limit] THEN X_GEN_TAC `v:C->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `{x:B | x IN s /\ (f:B->C) x IN v}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  EXPAND_TAC "fb" THEN ASM_SMT_TAC[]);;

let TR_SCHANUEL_CUBE_GEODESIC_PROPER = prove
 (`!k:A ring.
        tr_schanuel_cube_geodesic_geometry k (:S) (:S)
        ==> continuous_map
              (tr_schanuel_tensor_price_price_topology k,
               product_topology (:S) (\a. product_topology (:S) (\b. euclideanreal)))
              (\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k p) /\
            proper_map
              (tr_schanuel_tensor_price_price_topology k,
               product_topology (:S) (\a. product_topology (:S) (\b. euclideanreal)))
              (\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k p)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_geodesic_geometry]) THEN
  ABBREV_TAC `Y = product_topology (:S) (\a:S. product_topology (:S) (\b:S. euclideanreal))` THEN
  SUBGOAL_THEN `hausdorff_space (Y:(S->S->real)topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[HAUSDORFF_SPACE_PRODUCT_TOPOLOGY; HAUSDORFF_SPACE_EUCLIDEANREAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (tr_schanuel_tensor_price_price_topology (k:A ring),Y)
      (\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k p)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_UNIV] THEN
   ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_D];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[proper_map; closed_map] THEN CONJ_TAC THENL
   [X_GEN_TAC `C:((S)layout#(idx->A)->real)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM CLOSURE_OF_SUBSET_EQ] THEN CONJ_TAC THENL
     [TRANS_TAC SUBSET_TRANS `IMAGE (\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k
        p) (topspace (tr_schanuel_tensor_price_price_topology (k:A ring)))` THEN
      ASM_SMT_TAC[IMAGE_SUBSET; CLOSED_IN_SUBSET; CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `D:S->S->real` THEN
    REWRITE_TAC[IN_CLOSURE_OF; EXISTS_IN_IMAGE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Y:(S->S->real)topology`;
                   `\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k p`;
                   `C:((S)layout#(idx->A)->real)->bool`; `D:S->S->real`]
      TR_SCHANUEL_CUBE_GEODESIC_CLOSURE_NET) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:((S)layout#(idx->A)->real)net` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `ff = \p:(S)layout#(idx->A)->real.
                       if p IN tr_schanuel_tensor_price_price k then p
                       else tr_schanuel_tensor_price_zero_price (k:A ring)` THEN
    SUBGOAL_THEN `eventually (\p. (ff:((S)layout#(idx->A)->real)->(S)layout#(idx->A)->real) p = p)
                    (u:((S)layout#(idx->A)->real)net)` ASSUME_TAC THENL
     [ASM_SMT_TAC[EVENTUALLY_MONO; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
        CLOSED_IN_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `\a b:S. (D:S->S->real) a b + &1`;
                   `ff:((S)layout#(idx->A)->real)->(S)layout#(idx->A)->real`;
                   `u:((S)layout#(idx->A)->real)net`] TR_SCHANUEL_CUBE_GEODESIC_ULTRALIMIT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(fun th -> MATCH_ACCEPT_TAC th);
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; TR_SCHANUEL_TENSOR_PRICE_ZERO_PRICE];
        REPEAT GEN_TAC THEN
        SUBGOAL_THEN `limit euclideanreal
                        (\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k p a b)
                        ((D:S->S->real) a b) u` MP_TAC THENL
         [ASM_SMT_TAC[LIMIT_COMPONENTWISE];
          ALL_TAC] THEN
        REWRITE_TAC[GSYM tendsto_real_def; TENDSTO_REAL_EPS_DELTA] THEN
        DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
        UNDISCH_TAC `eventually (\p. (ff:((S)layout#(idx->A)->real)->(S)layout#(idx->A)->real) p = p)
                       (u:((S)layout#(idx->A)->real)net)` THEN
        REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
        ASM_SMT_TAC[EVENTUALLY_MONO]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `q:(S)layout#(idx->A)->real`) THEN
    SUBGOAL_THEN `limit (tr_schanuel_tensor_price_price_topology (k:A ring))
                    (\p:(S)layout#(idx->A)->real. p) q u` ASSUME_TAC THENL
     [ASM_SMT_TAC[LIMIT_TRANSFORM_EVENTUALLY];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[LIMIT_HAUSDORFF_UNIQUE; lib_ultrafilter;
      CONTINUOUS_MAP_LIMIT; o_DEF; LIMIT_IN_CLOSED_IN];
    X_GEN_TAC `D:S->S->real` THEN DISCH_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `{p:(S)layout#(idx->A)->real | p IN tr_schanuel_tensor_price_price k /\
                   !a b. tr_schanuel_tensor_price_price_d k p a b <= (D:S->S->real) a b}` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE];
      MP_TAC(ISPECL [`\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k p`;
                     `tr_schanuel_tensor_price_price_topology (k:A ring):((S)layout#(idx->A)->real)topology`;
                     `Y:(S->S->real)topology`; `{D:S->S->real}`]
        CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[IN_SING] THEN ASM_SMT_TAC[T1_SPACE_CLOSED_IN_SING;
        HAUSDORFF_IMP_T1_SPACE]]]);;

(* ------------------------------------------------------------------------- *)
(* Stretch with incidence.                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_CUBE_GEODESIC_STRETCH = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:S->bool) (t:T->bool) (i:S->T)
    (f:T->S) (g:T->S) (r:real).
        tr_schanuel_cube_geodesic_geometry k (:S) (:T) /\
        tr_schanuel_tensor_price_is_price k p /\
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
        (!a. a IN s ==> i a IN t) /\
        (!b. b IN t ==> f b IN s /\ g b IN s) /\
        (!a. a IN s ==> f (i a) = a /\ g (i a) = a) /\
        &0 <= r /\ r <= &1
        ==> ?q. tr_schanuel_tensor_price_is_price k q /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET s
                     ==> q (tr_schanuel_tensor_price_obj_map k i x) = p x) /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET t
                     ==> q x <= (&1 - r) * p (tr_schanuel_tensor_price_obj_map k f x) +
                                r * p (tr_schanuel_tensor_price_obj_map k g x)) /\
                (!z. z IN t
                     ==> tr_tensor_wire_geometry_between
                           (tr_schanuel_tensor_price_price_d k q)
                           (i (f z)) (i (g z)) z r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_cube_geodesic_geometry] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:(S)layout#(idx->A)->real`; `s:S->bool`; `t:T->bool`;
    `i:S->T`; `f:T->S`; `g:T->S`; `r:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(T)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:(T)layout#(idx->A)->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:T` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_between] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(T)layout#(idx->A)->real`; `p:(S)layout#(idx->A)->real`;
                 `f:T->S`; `g:T->S`; `r:real`; `t:T->bool`; `(i:S->T) ((f:T->S) z)`; `z:T`]
    TR_SCHANUEL_CUBE_GEODESIC_D_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(T)layout#(idx->A)->real`; `p:(S)layout#(idx->A)->real`;
                 `f:T->S`; `g:T->S`; `r:real`; `t:T->bool`; `z:T`; `(i:S->T) ((g:T->S) z)`]
    TR_SCHANUEL_CUBE_GEODESIC_D_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(T)layout#(idx->A)->real`; `p:(S)layout#(idx->A)->real`;
                 `i:S->T`; `s:S->bool`; `(f:T->S) z`; `(g:T->S) z`]
    TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(S)layout#(idx->A)->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:(T)layout#(idx->A)->real`) THEN
  ASM_REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo;
                  IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL [`(i:S->T) ((f:T->S) z)`; `z:T`; `(i:S->T) ((g:T->S) z)`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT1) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The family of finite wire metrics and the plane.                          *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_geodesic_family = new_definition
 `tr_schanuel_cube_geodesic_family (k:A ring) (s:I->bool) (d:I->I->real) <=>
    ?p:(I)layout#(idx->A)->real.
        tr_schanuel_tensor_price_is_price k p /\
        !x y. x IN s /\ y IN s ==> tr_schanuel_tensor_price_price_d k p x y = d x y`;;

let TR_SCHANUEL_CUBE_GEODESIC_WIRE_LAWS_ON = prove
 (`!(s:I->bool) d0 d.
        tr_tensor_wire_geometry_wire_laws (:I) d0 /\
        (!x y. x IN s /\ y IN s ==> d x y = d0 x y)
        ==> tr_tensor_wire_geometry_wire_laws s d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo;
              tr_tensor_wire_geometry_between; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "eq")) THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o check (is_binary "IN" o concl))) THEN
  USE_THEN "eq" (fun th -> ASSUM_LIST(fun l ->
    REWRITE_TAC(mapfilter (MATCH_MP th) (allpairs CONJ l l)))) THEN
  ASM_SIMP_TAC[]);;

let TR_SCHANUEL_CUBE_GEODESIC_FAMILY = prove
 (`!k:A ring.
        tr_schanuel_cube_geodesic_geometry k (:I) (:I)
        ==> tr_tensor_wire_geometry_family (tr_schanuel_cube_geodesic_family k:
                                            (I->bool)->(I->I->real)->bool)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_geodesic_geometry]) THEN
  REWRITE_TAC[tr_tensor_wire_geometry_family; tr_schanuel_cube_geodesic_family] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `P:num->(I)layout#(idx->A)->real`
           (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) o REWRITE_RULE[SKOLEM_THM])
        (LABEL_TAC "conv")))) THEN
    MP_TAC(ISPEC `s:I->bool` TR_SCHANUEL_CUBE_GEODESIC_RETRACT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `rr:I->I` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `sequentially` LIB_ULTRAFILTER_EXISTS) THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:num net` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!x y. x IN s /\ y IN s
                        ==> limit euclideanreal (\n. (dn:num->I->I->real) n x y) (d x y) U`
    (LABEL_TAC "convU") THENL
     [ASM_SMT_TAC[TR_SCHANUEL_CUBE_GEODESIC_LIMIT_FINER; tendsto_real_def];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `\a b. (d:I->I->real) ((rr:I->I) a) (rr b) + &1`;
                   `\n. tr_schanuel_tensor_price_price_pull k
                          ((P:num->(I)layout#(idx->A)->real) n) (rr:I->I)`;
                   `U:num net`] TR_SCHANUEL_CUBE_GEODESIC_ULTRALIMIT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
       TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL; tendsto_real_def; TENDSTO_REAL_EPS_DELTA; REAL_LT_01;
       EVENTUALLY_MONO];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `Q:(I)layout#(idx->A)->real`) THEN
    EXISTS_TAC `Q:(I)layout#(idx->A)->real` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
                  TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; LIMIT_IN_TOPSPACE];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:num`,`:A`] LIMIT_HAUSDORFF_UNIQUE) THEN
    MAP_EVERY EXISTS_TAC [`U:num net`; `euclideanreal`; `\n. (dn:num->I->I->real) n x y`] THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[lib_ultrafilter]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:I`; `y:I`] o MATCH_MP TR_SCHANUEL_CUBE_GEODESIC_LIMIT_D) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `tr_schanuel_tensor_price_price_pull k (p:(I)layout#(idx->A)->real) (f:I->I)` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
                 tr_tensor_wire_geometry_distance_pull];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SCALE];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `p:(I)layout#(idx->A)->real` STRIP_ASSUME_TAC)
         STRIP_ASSUME_TAC))) THEN
    X_GEN_TAC `z:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(I)layout#(idx->A)->real`; `s:I->bool`;
                   `(z:I) INSERT s`; `\x:I. x`; `\y:I. if y = z then (a:I) else y`;
                   `\y:I. if y = z then (b:I) else y`; `t:real`]
      TR_SCHANUEL_CUBE_GEODESIC_STRETCH) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_INSERT];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(I)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `tr_schanuel_tensor_price_price_d k (q:(I)layout#(idx->A)->real)` THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `q:(I)layout#(idx->A)->real` THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `q:(I)layout#(idx->A)->real`;
                     `p:(I)layout#(idx->A)->real`; `\x:I. x`; `s:I->bool`; `x:I`; `y:I`]
        TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `z:I`) THEN
      REWRITE_TAC[IN_INSERT]];
    ASM_SMT_TAC[TR_SCHANUEL_CUBE_GEODESIC_WIRE_LAWS_ON]]);;

let TR_SCHANUEL_CUBE_GEODESIC_PLANE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) s.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2) /\
        tr_schanuel_tensor_price_is_price k p /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_wire_geometry_non_tree s (tr_schanuel_tensor_price_price_d k p)
        ==> ?q:(real^2)layout#(idx->A)->real.
                tr_schanuel_tensor_price_is_price k q /\
                !x y. tr_schanuel_tensor_price_price_d k q x y = dist(x,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_geodesic_geometry]) THEN
  MP_TAC(ISPEC `k:A ring` (INST_TYPE [`:real^2`,`:I`] TR_SCHANUEL_CUBE_GEODESIC_FAMILY)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`CARD(s:S->bool)`; `(:real^2)`] CHOOSE_SUBSET_STRONG) THEN
  REWRITE_TAC[REWRITE_RULE[INFINITE] EUCLIDEAN_SPACE_INFINITE; SUBSET_UNIV; HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:S->bool`; `w:real^2->bool`] CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:S->real^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `h = \u:real^2. @x:S. x IN s /\ (j:S->real^2) x = u` THEN
  SUBGOAL_THEN `!x:S. x IN s ==> (h:real^2->S) ((j:S->real^2) x) = x` ASSUME_TAC THENL
   [ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^2->bool. FINITE t /\ ~(t = {})
        ==> ?q:(real^2)layout#(idx->A)->real.
               tr_schanuel_tensor_price_is_price k q /\
               !x y. x IN t /\ y IN t ==> tr_schanuel_tensor_price_price_d k q x y = dist(x,y)`
  (LABEL_TAC "fin") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`tr_schanuel_cube_geodesic_family (k:A ring):
         (real^2->bool)->(real^2->real^2->real)->bool`;
      `IMAGE (j:S->real^2) s`;
      `tr_schanuel_tensor_price_price_d k
         (tr_schanuel_tensor_price_price_pull k (p:(S)layout#(idx->A)->real)
            (h:real^2->S))`;
      `t:real^2->bool`; `\x:real^2. x`] TR_TENSOR_WIRE_GEOMETRY_FAMILY_PLANE) THEN
    ASM_SMT_TAC[EUCLIDEAN_SPACE_INFINITE; FINITE_IMAGE; tr_schanuel_cube_geodesic_family;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
      tr_tensor_wire_geometry_non_tree; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:real^2`,`:S`]
         TR_SCHANUEL_TENSOR_PRICE_MASK_FINSET_NET) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(real^2->bool) net` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t:real^2->bool. ?Q:(real^2)layout#(idx->A)->real.
        tr_schanuel_tensor_price_is_price k Q /\
        (!x y. tr_schanuel_tensor_price_price_d k Q x y <= norm x + norm y) /\
        (FINITE t ==> !x y. x IN t /\ y IN t
                            ==> tr_schanuel_tensor_price_price_d k Q x y = dist(x,y))`
  MP_TAC THENL
   [X_GEN_TAC `t:real^2->bool` THEN ASM_CASES_TAC `FINITE(t:real^2->bool)` THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "fin" (MP_TAC o SPEC `(vec 0:real^2) INSERT t`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:(real^2)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `tr_schanuel_tensor_price_price_pull k (q:(real^2)layout#(idx->A)->real)
                    (\x:real^2. if x IN t then x else vec 0)` THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL] THEN
      CONJ_TAC THENL
       [REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[IN_INSERT] THEN
        NORM_ARITH_TAC;
        ASM_SIMP_TAC[IN_INSERT]];
      EXISTS_TAC `tr_schanuel_tensor_price_zero_price (k:A ring):
                    (real^2)layout#(idx->A)->real` THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_ZERO_PRICE; tr_schanuel_tensor_price_price_d;
        TR_SCHANUEL_TENSOR_PRICE_BASIC_ZERO_APPLY; TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN;
        NORM_POS_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(real^2->bool)->(real^2)layout#(idx->A)->real`
    (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])) THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:real^2 y:real^2. norm x + norm y`;
                 `Q:(real^2->bool)->(real^2)layout#(idx->A)->real`;
                 `u:(real^2->bool) net`] TR_SCHANUEL_CUBE_GEODESIC_ULTRALIMIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:(real^2)layout#(idx->A)->real`) THEN
  EXISTS_TAC `q:(real^2)layout#(idx->A)->real` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[LIMIT_IN_TOPSPACE; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
     TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:real^2->bool`,`:A`] LIMIT_HAUSDORFF_UNIQUE) THEN
  MAP_EVERY EXISTS_TAC [`u:(real^2->bool) net`; `euclideanreal`;
    `\t. tr_schanuel_tensor_price_price_d k
           ((Q:(real^2->bool)->(real^2)layout#(idx->A)->real) t) x y`] THEN
  REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[lib_ultrafilter];
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_GEODESIC_LIMIT_D];
    MATCH_MP_TAC LIMIT_EVENTUALLY THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\t. FINITE t /\ {x:real^2,y} SUBSET t` THEN
    ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY]]);;

let TR_SCHANUEL_CUBE_GEODESIC_SPACE_OF_SEGMENTS = prove
 (`!(k:A ring) (m:S metric) (p:(S)layout#(idx->A)->real).
        tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. a IN mspace m /\ b IN mspace m
               ==> tr_schanuel_tensor_price_price_d k p a b = mdist m (a,b)) /\
        (!a b t. a IN mspace m /\ b IN mspace m /\ &0 <= t /\ t <= &1
                 ==> ?c. c IN mspace m /\
                         tr_tensor_wire_geometry_between (\x y. mdist m (x,y))
                           a b c t)
        ==> tr_schanuel_cat_space m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` (INST_TYPE [`:num`,`:I`] TR_SCHANUEL_CUBE_GEODESIC_FAMILY)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_schanuel_cat_space] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:S`; `b:S`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:S` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:S` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:S` THEN DISCH_TAC THEN
  ABBREV_TAC `ff = \n:num. if n = 0 then a else if n = 1 then b
                           else if n = 2 then c else (z:S)` THEN
  MP_TAC(ISPECL [`tr_schanuel_cube_geodesic_family (k:A ring):
                    (num->bool)->(num->num->real)->bool`;
                 `{0,1,2,3}`; `\i j. mdist m ((ff:num->S) i,ff j)`;
                 `0`; `1`; `2`; `t:real`; `3`] TR_TENSOR_WIRE_GEOMETRY_FAMILY_CAT) THEN
  ASM_REWRITE_TAC[num_INFINITE; FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY; IN_INSERT] THEN
  ASM_SMT_TAC[tr_schanuel_cube_geodesic_family; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL; tr_tensor_wire_geometry_between; MDIST_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Formal terms and requests (compactness construction of geodesic hulls).   *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_CUBE_GEODESIC_TERM_INDUCT,
    TR_SCHANUEL_CUBE_GEODESIC_TERM_RECURSION = define_type
 "tr_schanuel_cube_geodesic_term =
     tr_schanuel_cube_geodesic_term_leaf S
   | tr_schanuel_cube_geodesic_term_join tr_schanuel_cube_geodesic_term
                                          tr_schanuel_cube_geodesic_term real";;

let TR_SCHANUEL_CUBE_GEODESIC_TERM_DISTINCT =
  prove_constructors_distinct TR_SCHANUEL_CUBE_GEODESIC_TERM_RECURSION;;

(* The type of a geodesic term over sites of type S.                         *)
new_type_abbrev("geodesic_term",`:S tr_schanuel_cube_geodesic_term`);;

let tr_schanuel_cube_geodesic_term_height = define
 `(!s:S. tr_schanuel_cube_geodesic_term_height
           (tr_schanuel_cube_geodesic_term_leaf s) = 0) /\
  (!(a:geodesic_term) b t.
        tr_schanuel_cube_geodesic_term_height
          (tr_schanuel_cube_geodesic_term_join a b t) =
        MAX (tr_schanuel_cube_geodesic_term_height a)
            (tr_schanuel_cube_geodesic_term_height b) + 1)`;;

let tr_schanuel_cube_geodesic_request = new_definition
 `tr_schanuel_cube_geodesic_request (k:A ring)
    (v:geodesic_term) =
    {q:geodesic_term layout#(idx->A)->real |
       q IN tr_schanuel_tensor_price_price k /\
       !a b t. v = tr_schanuel_cube_geodesic_term_join a b t /\
               &0 <= t /\ t <= &1
               ==> tr_tensor_wire_geometry_between
                     (tr_schanuel_tensor_price_price_d k q) a b v t}`;;

let TR_SCHANUEL_CUBE_GEODESIC_CLOSED_D_EQ = prove
 (`!(k:A ring) (a:S) b c e r.
        closed_in (tr_schanuel_tensor_price_price_topology k)
          {q | q IN topspace (tr_schanuel_tensor_price_price_topology k) /\
               tr_schanuel_tensor_price_price_d k q a b =
               r * tr_schanuel_tensor_price_price_d k q c e}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`tr_schanuel_tensor_price_price_topology (k:A ring):((S)layout#(idx->A)->real)topology`;
    `\q. tr_schanuel_tensor_price_price_d (k:A ring) q (a:S) b -
         r * tr_schanuel_tensor_price_price_d k q c e`;
    `{&0}`] TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE) THEN
  ASM_SIMP_TAC[REAL_CLOSED_SING; IN_SING; REAL_SUB_0; CONTINUOUS_MAP_REAL_SUB;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_D; CONTINUOUS_MAP_REAL_LMUL]);;

let TR_SCHANUEL_CUBE_GEODESIC_CLOSED_REQUEST = prove
 (`!(k:A ring) (v:geodesic_term).
        closed_in (tr_schanuel_tensor_price_price_topology k)
          (tr_schanuel_cube_geodesic_request k v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_cube_geodesic_request;
    GSYM TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE] THEN
  REPEAT(MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_FORALL THEN GEN_TAC) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_IMP; tr_tensor_wire_geometry_between;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_CONJ; TR_SCHANUEL_CUBE_GEODESIC_CLOSED_D_EQ]);;

let TR_SCHANUEL_CUBE_GEODESIC_TERM_INFINITE = prove
 (`INFINITE(:geodesic_term)`,
  MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC `IMAGE (\t. tr_schanuel_cube_geodesic_term_join
                          (tr_schanuel_cube_geodesic_term_leaf (@s:S. T))
                          (tr_schanuel_cube_geodesic_term_leaf (@s:S. T)) t) (:real)` THEN
  ASM_SMT_TAC[INFINITE_IMAGE_INJ; real_INFINITE]);;

let TR_SCHANUEL_CUBE_GEODESIC_CONVEX_LE = prove
 (`!t x y M. &0 <= t /\ t <= &1 /\ x <= M /\ y <= M ==> (&1 - t) * x + t * y <= M`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 - t) * M + t * M` THEN ASM_SMT_TAC[REAL_LE_ADD2; REAL_LE_LMUL]);;

let TR_SCHANUEL_CUBE_GEODESIC_REQ_STEP = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) M (s1:S->bool)
    (q:geodesic_term layout#(idx->A)->real)
    (f:geodesic_term->geodesic_term) A W v.
     tr_schanuel_cube_geodesic_geometry k (:geodesic_term)
       (:geodesic_term) /\
     FINITE A /\ ~(A = {}) /\ tr_schanuel_tensor_price_is_price k q /\
     (!a b. tr_schanuel_tensor_price_price_d k q a b <= M) /\ (!u. f u IN A) /\
     (!x. x IN tr_schanuel_tensor_price_obj k /\
          tr_schanuel_tensor_price_obj_supp k x SUBSET s1
          ==> q (tr_schanuel_tensor_price_obj_map k
                   (\s. f (tr_schanuel_cube_geodesic_term_leaf s)) x) = p x) /\
     (!w. w IN W ==> tr_schanuel_tensor_price_price_pull k q f IN
                     tr_schanuel_cube_geodesic_request k w) /\
     (!w. w IN W ==> tr_schanuel_cube_geodesic_term_height w <=
                     tr_schanuel_cube_geodesic_term_height v)
     ==> ?(q':geodesic_term layout#(idx->A)->real)
          (f':geodesic_term->geodesic_term)
          (A':geodesic_term->bool).
                    FINITE A' /\ ~(A' = {}) /\ tr_schanuel_tensor_price_is_price k q' /\
                    (!a b. tr_schanuel_tensor_price_price_d k q' a b <= M) /\
                    (!u. f' u IN A') /\
                    (!x. x IN tr_schanuel_tensor_price_obj k /\
                         tr_schanuel_tensor_price_obj_supp k x SUBSET s1
                         ==> q' (tr_schanuel_tensor_price_obj_map k
                                  (\s. f' (tr_schanuel_cube_geodesic_term_leaf s)) x) = p x) /\
                    (!w. w IN v INSERT W
                         ==> tr_schanuel_tensor_price_price_pull k q' f' IN
                             tr_schanuel_cube_geodesic_request k w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
      [g1;fa;ne;pq;bd;fin;lf;rq;ht] ->
        ASSUME_TAC g1 THEN ASSUME_TAC fa THEN ASSUME_TAC ne THEN ASSUME_TAC pq THEN
        LABEL_TAC "bd" bd THEN ASSUME_TAC fin THEN LABEL_TAC "leaf" lf THEN
        LABEL_TAC "req" rq THEN LABEL_TAC "ht" ht
    | _ -> failwith "REQ_STEP") THEN
  ASM_CASES_TAC `?a b t. (v:geodesic_term) =
                         tr_schanuel_cube_geodesic_term_join a b t /\ &0 <= t /\ t <= &1` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`q:geodesic_term layout#(idx->A)->real`; `f:geodesic_term->geodesic_term`;
      `A:geodesic_term->bool`] THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; tr_schanuel_cube_geodesic_request; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:geodesic_term` (X_CHOOSE_THEN `b:geodesic_term`
      (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `?z:geodesic_term. ~(z IN A)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INFINITE; FINITE_SUBSET; SUBSET; IN_UNIV;
                  TR_SCHANUEL_CUBE_GEODESIC_TERM_INFINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:geodesic_term layout#(idx->A)->real`; `A:geodesic_term->bool`;
                 `(z:geodesic_term) INSERT A`; `\u:geodesic_term. u`;
                 `\u:geodesic_term. if u = z then f (a:geodesic_term) else u`;
                 `\u:geodesic_term. if u = z then f (b:geodesic_term) else u`; `t:real`]
    TR_SCHANUEL_CUBE_GEODESIC_STRETCH) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:geodesic_term layout#(idx->A)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "A1")
      (CONJUNCTS_THEN2 (LABEL_TAC "B1") (LABEL_TAC "C1"))))) THEN
  ABBREV_TAC `rho = \u:geodesic_term. if u IN (z:geodesic_term) INSERT A then u else z` THEN
  SUBGOAL_THEN `(!u:geodesic_term. rho u IN (z:geodesic_term) INSERT A) /\
                (!u. u IN z INSERT A ==> rho u = u)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u u'. u IN A /\ u' IN A
           ==> tr_schanuel_tensor_price_price_d k
                 (q1:geodesic_term layout#(idx->A)->real) u u' =
               tr_schanuel_tensor_price_price_d k q u u'`
  (LABEL_TAC "F1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q1:geodesic_term layout#(idx->A)->real`;
                   `q:geodesic_term layout#(idx->A)->real`; `\u:geodesic_term. u`;
                   `A:geodesic_term->bool`; `u:geodesic_term`; `u':geodesic_term`]
      TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON) THEN
    USE_THEN "A1" (fun th -> ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_price_pull k
       (q1:geodesic_term layout#(idx->A)->real)
       (rho:geodesic_term->geodesic_term)`;
    `\u:geodesic_term. if u = (tr_schanuel_cube_geodesic_term_join a b t:geodesic_term) then (z:geodesic_term) else f u`;
    `(z:geodesic_term) INSERT A`] THEN
  ASM_SIMP_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:geodesic_term`; `y:geodesic_term`] THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL] THEN
    TRANS_TAC REAL_LE_TRANS `(&1 - t) * tr_schanuel_tensor_price_price_d k
      (q:geodesic_term layout#(idx->A)->real) ((\u. if u = z then f
      (a:geodesic_term) else u)
      ((rho:geodesic_term->geodesic_term) x)) ((\u. if u = z
      then f a else u) (rho y)) + t * tr_schanuel_tensor_price_price_d k q ((\u. if u = z then f
      (b:geodesic_term) else u) (rho x)) ((\u. if u = z then f b else u) (rho
      y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_CUBE_GEODESIC_D_LE THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC TR_SCHANUEL_CUBE_GEODESIC_CONVEX_LE THEN ASM_REWRITE_TAC[]];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    X_GEN_TAC `x:(S)layout#(idx->A)` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_GEODESIC_TERM_DISTINCT; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN] THEN
    SUBGOAL_THEN
     `tr_schanuel_tensor_price_obj_map (k:A ring)
        (rho:geodesic_term->geodesic_term)
        (tr_schanuel_tensor_price_obj_map k (\s:S. (f:geodesic_term->geodesic_term)
                                             (tr_schanuel_cube_geodesic_term_leaf s)) (x:(S)layout#(idx->A))) =
      tr_schanuel_tensor_price_obj_map k (\u. u)
        (tr_schanuel_tensor_price_obj_map k (\s. f (tr_schanuel_cube_geodesic_term_leaf s)) x)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP;
                   FORALL_IN_IMAGE; IN_INSERT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP; SUBSET;
      FORALL_IN_IMAGE];
    X_GEN_TAC `w:geodesic_term` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_schanuel_cube_geodesic_request; IN_ELIM_THM;
                TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_wire_geometry_between; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL] THEN
    SUBGOAL_THEN `!u. u IN A ==> (rho:geodesic_term->geodesic_term) u = u`
    ASSUME_TAC THENL [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
    ASM_CASES_TAC `w:geodesic_term = (tr_schanuel_cube_geodesic_term_join a b t:geodesic_term)` THENL
     [ASM_SMT_TAC[tr_tensor_wire_geometry_between; tr_schanuel_cube_geodesic_term_height];
      SUBGOAL_THEN `(w:geodesic_term) IN W` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      USE_THEN "req" (fun th -> MP_TAC(MP (SPEC `w:geodesic_term` th)
                                         (ASSUME `(w:geodesic_term) IN W`))) THEN
      REWRITE_TAC[tr_schanuel_cube_geodesic_request; IN_ELIM_THM] THEN
      ASM_SMT_TAC[tr_tensor_wire_geometry_between; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
        tr_schanuel_cube_geodesic_term_height]]]);;

let TR_SCHANUEL_CUBE_GEODESIC_FINITE_MAX = prove
 (`!(h:B->num) s. FINITE s /\ ~(s = {}) ==> ?v. v IN s /\ !w. w IN s ==> h w <= h v`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG]);;

let TR_SCHANUEL_CUBE_GEODESIC_FINITE_REQ = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) M (s1:S->bool)
    (W:geodesic_term->bool).
     tr_schanuel_cube_geodesic_geometry k (:geodesic_term)
       (:geodesic_term) /\
     tr_schanuel_tensor_price_is_price k p /\
     (!a b. tr_schanuel_tensor_price_price_d k p a b <= M) /\
     FINITE s1 /\ ~(s1 = {}) /\ FINITE W
     ==> ?q:geodesic_term layout#(idx->A)->real.
             tr_schanuel_tensor_price_is_price k q /\
             (!a b. tr_schanuel_tensor_price_price_d k q a b <= M) /\
             (!x. x IN tr_schanuel_tensor_price_obj k /\
                  tr_schanuel_tensor_price_obj_supp k x SUBSET s1
                  ==> q (tr_schanuel_tensor_price_obj_map k
                           tr_schanuel_cube_geodesic_term_leaf x) = p x) /\
             (!v. v IN W ==> q IN tr_schanuel_cube_geodesic_request k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n (W0:geodesic_term->bool). FINITE W0 /\ CARD W0 = n
        ==> ?(q:geodesic_term layout#(idx->A)->real)
             (f:geodesic_term->geodesic_term)
             (A:geodesic_term->bool).
              FINITE A /\ ~(A = {}) /\ tr_schanuel_tensor_price_is_price k q /\
              (!a b. tr_schanuel_tensor_price_price_d k q a b <= M) /\ (!u. f u IN A) /\
              (!x. x IN tr_schanuel_tensor_price_obj k /\
                   tr_schanuel_tensor_price_obj_supp k x SUBSET s1
                   ==> q (tr_schanuel_tensor_price_obj_map k
                            (\s. f (tr_schanuel_cube_geodesic_term_leaf s)) x) = p x) /\
              (!w. w IN W0 ==> tr_schanuel_tensor_price_price_pull k q f IN
                               tr_schanuel_cube_geodesic_request k w)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [X_GEN_TAC `W0:geodesic_term->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `W0:geodesic_term->bool = {}` SUBST1_TAC THENL
       [ASM_MESON_TAC[CARD_EQ_0]; ALL_TAC] THEN
      REWRITE_TAC[NOT_IN_EMPTY] THEN
      MP_TAC(ISPEC `IMAGE (tr_schanuel_cube_geodesic_term_leaf:S->geodesic_term) s1`
        TR_SCHANUEL_CUBE_GEODESIC_RETRACT) THEN
      ASM_REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:geodesic_term->geodesic_term` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`tr_schanuel_tensor_price_price_pull k (p:(S)layout#(idx->A)->real)
           (\u:geodesic_term. @s:S. tr_schanuel_cube_geodesic_term_leaf s = u)`;
        `f:geodesic_term->geodesic_term`;
        `IMAGE (tr_schanuel_cube_geodesic_term_leaf:S->geodesic_term) s1`] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
                   TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL] THEN
      X_GEN_TAC `x:(S)layout#(idx->A)` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
                   TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
                   TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP] THEN
      AP_TERM_TAC THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR; FUN_IN_IMAGE];
      X_GEN_TAC `W0:geodesic_term->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`tr_schanuel_cube_geodesic_term_height:geodesic_term->num`;
                     `W0:geodesic_term->bool`] TR_SCHANUEL_CUBE_GEODESIC_FINITE_MAX) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[CARD_CLAUSES; NOT_SUC];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:geodesic_term` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `W0 DELETE (v:geodesic_term)`) THEN
      ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; SUC_SUB1] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:geodesic_term layout#(idx->A)->real`
        (X_CHOOSE_THEN `f:geodesic_term->geodesic_term`
          (X_CHOOSE_THEN `A:geodesic_term->bool` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `M:real`; `s1:S->bool`;
                     `q:geodesic_term layout#(idx->A)->real`; `f:geodesic_term->geodesic_term`;
                     `A:geodesic_term->bool`; `W0 DELETE (v:geodesic_term)`;
                     `v:geodesic_term`] TR_SCHANUEL_CUBE_GEODESIC_REQ_STEP) THEN
      ASM_SIMP_TAC[IN_DELETE; INSERT_DELETE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP]);;

let TR_SCHANUEL_CUBE_GEODESIC_TERMS = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) M.
        tr_schanuel_cube_geodesic_geometry k
          (:geodesic_term)
          (:geodesic_term) /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b <= M)
        ==> ?q. tr_schanuel_tensor_price_is_price k q /\
                tr_schanuel_tensor_price_price_pull k q
                  tr_schanuel_cube_geodesic_term_leaf = p /\
                !v. q IN tr_schanuel_cube_geodesic_request k v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_geodesic_geometry]) THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_price_d;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:S+geodesic_term`,`:S`] TR_SCHANUEL_TENSOR_PRICE_MASK_FINSET_NET) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(S+geodesic_term->bool) net` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z:S+geodesic_term->bool.
      ?Q:geodesic_term layout#(idx->A)->real.
        tr_schanuel_tensor_price_is_price k Q /\
        (!a b. tr_schanuel_tensor_price_price_d k Q a b <= M) /\
        (FINITE z
         ==> (!x. x IN tr_schanuel_tensor_price_obj k /\
                  tr_schanuel_tensor_price_obj_supp k x SUBSET {s:S | INL s IN z}
                  ==> Q (tr_schanuel_tensor_price_obj_map k
                           tr_schanuel_cube_geodesic_term_leaf x) =
                      (p:(S)layout#(idx->A)->real) x) /\
             (!v. INR v IN z ==> Q IN tr_schanuel_cube_geodesic_request k v))`
  MP_TAC THENL
   [X_GEN_TAC `z:S+geodesic_term->bool` THEN
    ASM_CASES_TAC `FINITE(z:S+geodesic_term->bool)` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `M:real`;
                     `(@s:S. T) INSERT {s:S | INL s IN (z:S+geodesic_term->bool)}`;
                     `{v:geodesic_term | INR v IN (z:S+geodesic_term->bool)}`]
        TR_SCHANUEL_CUBE_GEODESIC_FINITE_REQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY] THEN CONJ_TAC THEN
        MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[injectivity "sum"];
        ALL_TAC] THEN
      ASM_SMT_TAC[];
      EXISTS_TAC `tr_schanuel_tensor_price_zero_price (k:A ring):
                    geodesic_term layout#(idx->A)->real` THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_ZERO_PRICE; tr_schanuel_tensor_price_price_d;
                   TR_SCHANUEL_TENSOR_PRICE_BASIC_ZERO_APPLY;
                   TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(S+geodesic_term->bool)->geodesic_term layout#(idx->A)->real`
    (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM; RIGHT_IMP_FORALL_THM; IMP_IMP;
       TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`])) THEN
  MP_TAC(ISPECL [`k:A ring`; `\a:geodesic_term b:geodesic_term. (M:real)`;
                 `Q:(S+geodesic_term->bool)->geodesic_term layout#(idx->A)->real`;
                 `u:(S+geodesic_term->bool) net`] TR_SCHANUEL_CUBE_GEODESIC_ULTRALIMIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:geodesic_term layout#(idx->A)->real`) THEN
  EXISTS_TAC `q:geodesic_term layout#(idx->A)->real` THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_is_price k (q:geodesic_term layout#(idx->A)->real)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LIMIT_IN_TOPSPACE; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
     TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~trivial_limit (u:(S+geodesic_term->bool) net)` ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_ultrafilter]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_EXT THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
                 TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
    X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:S+geodesic_term->bool`,`:A`] LIMIT_HAUSDORFF_UNIQUE) THEN
    MAP_EVERY EXISTS_TAC [`u:(S+geodesic_term->bool) net`; `euclideanreal`;
      `\z. (Q:(S+geodesic_term->bool)->geodesic_term layout#(idx->A)->real)
             z (tr_schanuel_tensor_price_obj_map k tr_schanuel_cube_geodesic_term_leaf
                  (x:(S)layout#(idx->A)))`] THEN
    ASM_REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`u:(S+geodesic_term->bool) net`;
                     `tr_schanuel_tensor_price_price_topology (k:A ring):
                        (geodesic_term layout#(idx->A)->real)topology`; `euclideanreal`;
                     `Q:(S+geodesic_term->bool)->geodesic_term layout#(idx->A)->real`;
                     `\P:geodesic_term layout#(idx->A)->real.
                         P (tr_schanuel_tensor_price_obj_map k tr_schanuel_cube_geodesic_term_leaf
                              (x:(S)layout#(idx->A)))`; `q:geodesic_term layout#(idx->A)->real`]
        CONTINUOUS_MAP_LIMIT) THEN
      ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL; o_DEF];
      MATCH_MP_TAC LIMIT_EVENTUALLY THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
      MATCH_MP_TAC EVENTUALLY_MONO THEN
      EXISTS_TAC `\z:S+geodesic_term->bool.
                    FINITE z /\
                    IMAGE INL (tr_schanuel_tensor_price_obj_supp k (x:(S)layout#(idx->A))) SUBSET z` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP] THEN
      X_GEN_TAC `z:S+geodesic_term->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    X_GEN_TAC `v:geodesic_term` THEN
    MATCH_MP_TAC(INST_TYPE [`:S+geodesic_term->bool`,`:A`] LIMIT_IN_CLOSED_IN) THEN
    MAP_EVERY EXISTS_TAC [`u:(S+geodesic_term->bool) net`;
      `tr_schanuel_tensor_price_price_topology (k:A ring):
         (geodesic_term layout#(idx->A)->real)topology`;
      `Q:(S+geodesic_term->bool)->geodesic_term layout#(idx->A)->real`] THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_CUBE_GEODESIC_CLOSED_REQUEST] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\z:S+geodesic_term->bool. FINITE z /\ {INR (v:geodesic_term)} SUBSET z` THEN
    ASM_SMT_TAC[FINITE_SING]]);;

(* ------------------------------------------------------------------------- *)
(* Realization and joint convexity.                                          *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_CUBE_GEODESIC_PULL_LE = prove
 (`!(k:A ring) (p:(T)layout#(idx->A)->real) (f:S->T) g x.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        (!i. i IN tr_schanuel_tensor_price_obj_supp k x
             ==> tr_schanuel_tensor_price_price_d k p (f i) (g i) = &0)
        ==> tr_schanuel_tensor_price_price_pull k p f x <=
            tr_schanuel_tensor_price_price_pull k p g x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO;
    tr_schanuel_tensor_price_obj_supp; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE; TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP;
    SUM_EQ_0]);;

let TR_SCHANUEL_CUBE_GEODESIC_PULL_EQ_ON = prove
 (`!(k:A ring) (p:(T)layout#(idx->A)->real) (f:S->T) g x.
        tr_schanuel_cube_geodesic_geometry k (:T) (:T) /\
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        (!i. i IN tr_schanuel_tensor_price_obj_supp k x
             ==> tr_schanuel_tensor_price_price_d k p (f i) (g i) = &0)
        ==> tr_schanuel_tensor_price_price_pull k p f x =
            tr_schanuel_tensor_price_price_pull k p g x`,
  ASM_SMT_TAC[REAL_LE_ANTISYM; TR_SCHANUEL_CUBE_GEODESIC_PULL_LE;
    tr_schanuel_cube_geodesic_geometry; tr_tensor_wire_geometry_wire_laws;
    tr_tensor_wire_geometry_is_pseudo]);;

let TR_SCHANUEL_CUBE_GEODESIC_PULL_EQ = prove
 (`!(k:A ring) (p:(T)layout#(idx->A)->real) (f:S->T) g.
        tr_schanuel_cube_geodesic_geometry k (:T) (:T) /\
        tr_schanuel_tensor_price_is_price k p /\
        (!i. tr_schanuel_tensor_price_price_d k p (f i) (g i) = &0)
        ==> tr_schanuel_tensor_price_price_pull k p f =
            tr_schanuel_tensor_price_price_pull k p g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:(S)layout#(idx->A)` THEN
  ASM_CASES_TAC `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` THENL
   [MATCH_MP_TAC TR_SCHANUEL_CUBE_GEODESIC_PULL_EQ_ON THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_price_pull; RESTRICTION]]);;

let TR_SCHANUEL_CUBE_GEODESIC_PSEUDO_QUOTIENT = prove
 (`!d:B->B->real.
      (!x. d x x = &0) /\ (!x y. d x y = d y x) /\ (!x y z. d x z <= d x y + d y z)
      ==> (!x y. &0 <= d x y) /\
          (!u v. d (@w. w IN {w | d u w = &0}) v = d u v) /\
          (!u v. d u (@w. w IN {w | d v w = &0}) = d u v) /\
          (!u v. {w | d u w = &0} = {w | d v w = &0} <=> d u v = &0)`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "refl")
    (CONJUNCTS_THEN2 (LABEL_TAC "sym") (LABEL_TAC "tri"))) THEN
  SUBGOAL_THEN `!x y. &0 <= (d:B->B->real) x y` (LABEL_TAC "pos") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. (d:B->B->real) u (@w. w IN {w | d u w = &0}) = &0` (LABEL_TAC "sel") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y z. (d:B->B->real) x y = &0 ==> d x z = d y z` (LABEL_TAC "cong") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u v. (d:B->B->real) (@w. w IN {w | d u w = &0}) v = d u v`
  (LABEL_TAC "c1") THENL
   [ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pos" ACCEPT_TAC;
    USE_THEN "c1" ACCEPT_TAC;
    ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let TR_SCHANUEL_CUBE_GEODESIC_REALIZE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) M.
        tr_schanuel_cube_geodesic_geometry k
          (:geodesic_term)
          (:geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b <= M)
        ==> ?(m:(geodesic_term->bool)metric) q f.
                tr_schanuel_cat_space m /\
                tr_schanuel_tensor_price_is_price k q /\
                (!a. f a IN mspace m) /\
                (!x y. x IN mspace m /\ y IN mspace m
                       ==> tr_schanuel_tensor_price_price_d k q x y = mdist m (x,y)) /\
                tr_schanuel_tensor_price_price_pull k q f = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_GEODESIC_TERMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:geodesic_term layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `D = tr_schanuel_tensor_price_price_d (k:A ring)
                    (q0:geodesic_term layout#(idx->A)->real)` THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [tr_schanuel_cube_geodesic_geometry]
    (ASSUME `tr_schanuel_cube_geodesic_geometry (k:A ring) (:geodesic_term)
               (:geodesic_term)`)))) THEN
  DISCH_THEN(MP_TAC o SPEC `q0:geodesic_term layout#(idx->A)->real`) THEN
  ASM_REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo; IN_UNIV] THEN
  DISCH_THEN(fun th -> let pth = CONJUNCT1 th in
    STRIP_ASSUME_TAC pth THEN
    MP_TAC(MATCH_MP (ISPEC `D:geodesic_term->geodesic_term->real`
                       TR_SCHANUEL_CUBE_GEODESIC_PSEUDO_QUOTIENT) pth)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") (CONJUNCTS_THEN2 (LABEL_TAC "c1")
    (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "ceq")))) THEN
  ABBREV_TAC `cls = \u:geodesic_term. {w | (D:geodesic_term->geodesic_term->real) u w = &0}` THEN
  ABBREV_TAC `gg = \A:geodesic_term->bool. @w:geodesic_term. w IN A` THEN
  SUBGOAL_THEN
   `(!u v. (D:geodesic_term->geodesic_term->real)
             ((gg:(geodesic_term->bool)->geodesic_term)
                ((cls:geodesic_term->geodesic_term->bool) u)) v = D u v) /\
    (!u v. D u (gg (cls v)) = D u v) /\
    (!u v. cls u = cls v <=> D u v = &0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gg"; "cls"] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_metric_space
      (IMAGE (cls:geodesic_term->geodesic_term->bool) (:geodesic_term),
       \z. (D:geodesic_term->geodesic_term->real)
             ((gg:(geodesic_term->bool)->geodesic_term) (FST z))
             (gg (SND z)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[is_metric_space; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP METRIC) THEN
  MAP_EVERY EXISTS_TAC
   [`metric (IMAGE (cls:geodesic_term->geodesic_term->bool) (:geodesic_term),
       \z. (D:geodesic_term->geodesic_term->real)
             ((gg:(geodesic_term->bool)->geodesic_term) (FST z))
             (gg (SND z)))`;
    `tr_schanuel_tensor_price_price_pull k
       (q0:geodesic_term layout#(idx->A)->real)
       (gg:(geodesic_term->bool)->geodesic_term)`;
    `\a:S. (cls:geodesic_term->geodesic_term->bool) (tr_schanuel_cube_geodesic_term_leaf a)`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
    FUN_IN_IMAGE; IN_UNIV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_CUBE_GEODESIC_SPACE_OF_SEGMENTS THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `tr_schanuel_tensor_price_price_pull k
         (q0:geodesic_term layout#(idx->A)->real)
         (gg:(geodesic_term->bool)->geodesic_term)`] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
      IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`u:geodesic_term`; `v:geodesic_term`; `t:real`] THEN
    REPEAT DISCH_TAC THEN
    EXISTS_TAC `(cls:geodesic_term->geodesic_term->bool)
                  (tr_schanuel_cube_geodesic_term_join
                    ((gg:(geodesic_term->bool)->geodesic_term) (cls u))
                    (gg (cls v)) t)` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `tr_schanuel_cube_geodesic_term_join
         ((gg:(geodesic_term->bool)->geodesic_term)
            ((cls:geodesic_term->geodesic_term->bool) u))
         (gg (cls v)) t` o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "tr_schanuel_cube_geodesic_request")) (concl th))) THEN
    REWRITE_TAC[tr_schanuel_cube_geodesic_request; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(gg:(geodesic_term->bool)->geodesic_term) ((cls:geodesic_term->geodesic_term->bool) u)`;
      `(gg:(geodesic_term->bool)->geodesic_term) ((cls:geodesic_term->geodesic_term->bool) v)`;
      `t:real`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[tr_tensor_wire_geometry_between; FUN_IN_IMAGE; IN_UNIV];
    REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP] THEN
    TRANS_TAC EQ_TRANS
     `tr_schanuel_tensor_price_price_pull k
        (q0:geodesic_term layout#(idx->A)->real)
        tr_schanuel_cube_geodesic_term_leaf` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC TR_SCHANUEL_CUBE_GEODESIC_PULL_EQ THEN ASM_REWRITE_TAC[]]);;

let TR_SCHANUEL_CUBE_GEODESIC_JOINT = prove
 (`!(k:A ring) (p:(T)layout#(idx->A)->real) (a:S->T) b c r x.
        tr_schanuel_cube_geodesic_geometry k (:T) (:T+S) /\
        tr_schanuel_tensor_price_is_price k p /\ &0 <= r /\ r <= &1 /\
        (!i. tr_tensor_wire_geometry_between (tr_schanuel_tensor_price_price_d k p)
               (a i) (b i) (c i) r) /\
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_pull k p c x <=
            (&1 - r) * tr_schanuel_tensor_price_price_pull k p a x +
            r * tr_schanuel_tensor_price_price_pull k p b x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_geodesic_geometry]) THEN
  ABBREV_TAC `sx = (@i:S. T) INSERT
                   tr_schanuel_tensor_price_obj_supp k (x:(S)layout#(idx->A))` THEN
  SUBGOAL_THEN `FINITE (sx:S->bool) /\ ~(sx = {}) /\
                tr_schanuel_tensor_price_obj_supp k (x:(S)layout#(idx->A)) SUBSET sx`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP];
    ALL_TAC] THEN
  ABBREV_TAC `s0 = IMAGE (a:S->T) sx UNION IMAGE (b:S->T) sx UNION IMAGE (c:S->T) sx` THEN
  ABBREV_TAC `t0 = IMAGE (INL:T->T+S) s0 UNION IMAGE (INR:S->T+S) sx` THEN
  SUBGOAL_THEN `(!u. u IN s0 ==> INL u IN (t0:T+S->bool)) /\
                (!j. j IN sx ==> INR j IN (t0:T+S->bool))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN REWRITE_TAC[IN_UNION] THEN MESON_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN sx ==> (a:S->T) j IN s0 /\ (b:S->T) j IN s0 /\ (c:S->T) j IN s0`
  ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN REWRITE_TAC[IN_UNION] THEN MESON_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (s0:T->bool) /\ ~(s0 = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (t0:T+S->bool) /\ ~(t0 = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u:T. u`; `a:S->T`] sum_RECURSION) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:T+S->T` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\u:T. u`; `b:S->T`] sum_RECURSION) THEN
  DISCH_THEN(X_CHOOSE_THEN `gb:T+S->T` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `s0:T->bool`; `t0:T+S->bool`;
                 `INL:T->T+S`; `fa:T+S->T`; `gb:T+S->T`; `r:real`]
    TR_SCHANUEL_CUBE_GEODESIC_STRETCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["t0"] THEN
    ASM_SIMP_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(T+S)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. j IN sx ==> tr_schanuel_tensor_price_price_d k (q:(T+S)layout#(idx->A)->real)
                      (INL ((c:S->T) j)) (INR j) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:S` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[tr_schanuel_tensor_price_price_d; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG;
        TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `INR j:T+S`) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tr_tensor_wire_geometry_between
        (tr_schanuel_tensor_price_price_d k (q:(T+S)layout#(idx->A)->real))
        (INL ((a:S->T) j)) (INL ((b:S->T) j)) (INL ((c:S->T) j)) r`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_wire_geometry_between; TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:(T+S)layout#(idx->A)->real`) THEN
    ASM_REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo;
                    IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) (MP_TAC o CONJUNCT1)) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`INL ((a:S->T) j):T+S`; `INL ((b:S->T) j):T+S`; `INL ((c:S->T) j):T+S`;
      `INL ((a:S->T) j):T+S`; `INL ((b:S->T) j):T+S`; `INR (j:S):T+S`; `r:real`]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
  TRANS_TAC REAL_LE_TRANS
   `(q:(T+S)layout#(idx->A)->real)
      (tr_schanuel_tensor_price_obj_map k (INR:S->T+S) (x:(S)layout#(idx->A)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:(T+S)layout#(idx->A)->real`;
                   `\s:S. INL ((c:S->T) s):T+S`; `INR:S->T+S`; `x:(S)layout#(idx->A)`]
      TR_SCHANUEL_CUBE_GEODESIC_PULL_LE) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN ANTS_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
    REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `tr_schanuel_tensor_price_obj_map k (INR:S->T+S) (x:(S)layout#(idx->A))`) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let TR_SCHANUEL_CUBE_GEODESIC_CHORD = prove
 (`!(k:A ring) (m:T metric) (p:(T)layout#(idx->A)->real) (a:S->T) b r x.
        tr_schanuel_cube_geodesic_geometry k (:T) (:T+S) /\
        tr_schanuel_cat_space m /\
        tr_schanuel_tensor_price_is_price k p /\
        (!u v. u IN mspace m /\ v IN mspace m
               ==> tr_schanuel_tensor_price_price_d k p u v = mdist m (u,v)) /\
        (!i. a i IN mspace m /\ b i IN mspace m) /\ &0 <= r /\ r <= &1 /\
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_pull k p
              (\i. tr_schanuel_cat_chord m (a i) (b i) r) x <=
            (&1 - r) * tr_schanuel_tensor_price_price_pull k p a x +
            r * tr_schanuel_tensor_price_price_pull k p b x`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_GEODESIC_JOINT; tr_tensor_wire_geometry_between;
    TR_SCHANUEL_CAT_CHORD_IN_MSPACE; MDIST_SYM; TR_SCHANUEL_CAT_DIST_CHORD_LEFT;
    TR_SCHANUEL_CAT_DIST_CHORD_RIGHT]);;
