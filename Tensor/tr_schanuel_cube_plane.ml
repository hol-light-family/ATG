(* ========================================================================= *)
(* Base prices (planar wire distance and minimal among planar prices) exist  *)
(* by compactness, are positively homogeneous and subadditive along sums of  *)
(* placements, and give a tight conic profile; a base price admits a finite  *)
(* test certifying the needed lower bound after enlarging the placement;     *)
(* challenges (a base price with a certified placement, a target and a       *)
(* finite menu), devices reindexed along site maps, and the reduction of     *)
(* square amplification to winning all challenges.                           *)
(*                                                                           *)
(*   tr_schanuel_cube_base k H                H is a base price              *)
(*   tr_schanuel_cube_homog k p               p is positively homogeneous    *)
(*   tr_schanuel_cube_certified k iota H v TT Ls eta_r                       *)
(*                                            the placement v is certified   *)
(*   tr_schanuel_cube_challenge k iota H v TT Ls eta_r                       *)
(*                                            a challenge                    *)
(*   tr_schanuel_cube_challenge_won (:B) (:E) (:X) k iota H v TT Ls          *)
(*                                            the challenge is won           *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cube_basic.ml;                               *)
(* Tensor/tr_schanuel_cube_geodesic.ml).                                     *)
(* - The geometry laws are assumed as                                        *)
(*   tr_schanuel_cube_geodesic_geometry k (:S) (:T) at the site types used   *)
(*   (the plane, and the plane plus the sites of the objects for the joint   *)
(*   convexity TR_SCHANUEL_CUBE_GEODESIC_JOINT). None of the price laws is   *)
(*   a hypothesis: the proofs cite TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE   *)
(*   and TR_SCHANUEL_TENSOR_PRICE_PROFILE of                                 *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml and                           *)
(*   TR_SCHANUEL_TENSOR_PRICE_EXTEND_FIELD of                                *)
(*   Tensor/tr_schanuel_tensor_price_mask.ml; the plane law, for the         *)
(*   existence of a base price, is the theorem                               *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE of                                 *)
(*   Tensor/rh_price_tensor_height.ml, and the theorem that cites it,        *)
(*   TR_SCHANUEL_CUBE_BASE, is proved there, behind it.                      *)
(* - tr_schanuel_cube_base: p = H for prices is equality of functions        *)
(*   (prices are EXTENSIONAL on the objects); the comparison p x <= H x      *)
(*   ranges over the objects. tr_schanuel_cube_homog: the scaling of the     *)
(*   plane by t is (\a. t % a).                                              *)
(* - That the wire distance of p is the Euclidean distance is                *)
(*   (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)).           *)
(* - TR_SCHANUEL_CUBE_BASE_PROFILE: the embedding is e:A->complex with       *)
(*   ring_homomorphism (k,complex_ring) e; the profile identity holds for    *)
(*   layouts with a nonempty format and TT with values in the carrier.       *)
(* - tr_schanuel_cube_certified is stated for a site set iota: the distance  *)
(*   hypotheses on q are for sites in iota. In                               *)
(*   TR_SCHANUEL_CUBE_BASE_CERTIFIED iota is a finite nonempty set of        *)
(*   points of the plane containing the image of s0 under s, the placement   *)
(*   is the identity and the site map is s itself (the test site set s0 is   *)
(*   finite).                                                                *)
(* - A challenge is the data H, v, TT, Ls, eta_r with the predicate          *)
(*   tr_schanuel_cube_challenge, on a finite nonempty site set iota; TT and  *)
(*   the menu Ls consist of objects supported in iota.                       *)
(*   tr_schanuel_cube_challenge_won has phantom arguments for the boundary,  *)
(*   tile and hidden types of its existentials, as tr_schanuel_cube_square.  *)
(* - The device reindexed along a site map kk is the device with tile        *)
(*   (\i a. tile i (kk a)) (TR_SCHANUEL_CUBE_DEVICE_REINDEX);                *)
(*   TR_SCHANUEL_CUBE_DEVICE_PLACE_MAP and TR_SCHANUEL_CUBE_GOOD_REINDEX     *)
(*   are stated for it.                                                      *)
(* - TR_SCHANUEL_CUBE_REDUCTION: that all challenges are won is assumed for  *)
(*   site sets of points of the plane, the only ones the proof uses.         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 33 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_cube_geodesic.ml";;
needs "Tensor/tr_schanuel_cube_basic.ml";;
needs "Tensor/tr_schanuel_tensor_price_extension.ml";;
needs "Tensor/tr_schanuel_tensor_price_mask.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Base prices and homogeneity.                                              *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_base = new_definition
 `tr_schanuel_cube_base (k:A ring) (H:(real^2)layout#(idx->A)->real) <=>
    tr_schanuel_tensor_price_is_price k H /\
    (!a b. tr_schanuel_tensor_price_price_d k H a b = dist(a,b)) /\
    (!p. tr_schanuel_tensor_price_is_price k p /\
         (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
         (!x. x IN tr_schanuel_tensor_price_obj k ==> p x <= H x)
         ==> p = H)`;;

let tr_schanuel_cube_homog = new_definition
 `tr_schanuel_cube_homog (k:A ring) (p:(real^2)layout#(idx->A)->real) <=>
    !t x. &0 <= t /\ x IN tr_schanuel_tensor_price_obj k
          ==> tr_schanuel_tensor_price_price_pull k p (\a. t % a) x = t * p x`;;

let TR_SCHANUEL_CUBE_PLANE_CLOSED_LE = prove
 (`!(k:A ring) (c:(S)layout#(idx->A)->real).
        closed_in (tr_schanuel_tensor_price_price_topology k)
          {q | q IN tr_schanuel_tensor_price_price k /\
               !x. x IN tr_schanuel_tensor_price_obj k ==> q x <= c x}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{q | q IN tr_schanuel_tensor_price_price k /\
         !x. x IN tr_schanuel_tensor_price_obj k ==> q x <= c x} =
    INTERS {{q | q IN topspace (tr_schanuel_tensor_price_price_topology k) /\
                 (\q:(S)layout#(idx->A)->real. q x) q <= (\q. c x) q} |
            x | x IN (tr_schanuel_tensor_price_obj k:(S)layout#(idx->A)->bool)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE; EXTENSION;
                INTERS_GSPEC;
                IN_ELIM_THM] THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN) THEN
    MESON_TAC[];
    MATCH_MP_TAC CLOSED_IN_INTERS THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THENL
     [REWRITE_TAC[SET_RULE `{(f:B->C) x | x | x IN s} = {} <=> s = {}`] THEN
      MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN) THEN
      SET_TAC[];
      ASM_SMT_TAC[CLOSED_IN_CONTINUOUS_MAP_REAL_LE; TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL;
        CONTINUOUS_MAP_REAL_CONST]]]);;

let TR_SCHANUEL_CUBE_PLANE_CHAIN_MIN = prove
 (`!(l:B->B->bool) s.
        FINITE s /\ ~(s = {}) /\
        (!x y. x IN s /\ y IN s ==> l x y \/ l y x) /\
        (!x y z. l x y /\ l y z ==> l x z) /\
        (!x. x IN s ==> l x x)
        ==> ?m. m IN s /\ !x. x IN s ==> l x m`,
  GEN_TAC THEN ONCE_REWRITE_TAC[TAUT `a /\ b ==> c <=> a ==> b ==> c`] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[]);;

let TR_SCHANUEL_CUBE_PLANE_CHAIN_LOWER = prove
 (`!(k:A ring) (D:((S)layout#(idx->A)->real)->bool) P.
        compact_in (tr_schanuel_tensor_price_price_topology k) D /\ ~(D = {}) /\
        (!p. p IN D ==> tr_schanuel_tensor_price_is_price k p) /\
        P SUBSET D /\
        (!x y. x IN P /\ y IN P
               ==> (!z. z IN tr_schanuel_tensor_price_obj k ==> y z <= x z) \/
                   (!z. z IN tr_schanuel_tensor_price_obj k ==> x z <= y z))
        ==> ?y. y IN D /\
                !p z. p IN P /\ z IN tr_schanuel_tensor_price_obj k ==> y z <= p z`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `P:((S)layout#(idx->A)->real)->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [COMPACT_IN_FIP]) THEN
  DISCH_THEN(MP_TAC o SPEC
    `IMAGE (\p:(S)layout#(idx->A)->real.
              {q | q IN tr_schanuel_tensor_price_price k /\
                   !z. z IN tr_schanuel_tensor_price_obj k ==> q z <= p z}) P`) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; TR_SCHANUEL_CUBE_PLANE_CLOSED_LE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `f':(((S)layout#(idx->A)->real)->bool)->bool` THEN
    REWRITE_TAC[FINITE_SUBSET_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `P':((S)layout#(idx->A)->real)->bool`
      STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `P':((S)layout#(idx->A)->real)->bool = {}` THENL
     [ASM_REWRITE_TAC[IMAGE_CLAUSES; INTERS_0; INTER_UNIV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\x m:(S)layout#(idx->A)->real.
                      !z. z IN tr_schanuel_tensor_price_obj k ==> m z <= x z`;
                   `P':((S)layout#(idx->A)->real)->bool`]
                  TR_SCHANUEL_CUBE_PLANE_CHAIN_MIN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM SET_TAC[]; MESON_TAC[REAL_LE_TRANS]; MESON_TAC[REAL_LE_REFL]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:(S)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
    RULE_ASSUM_TAC BETA_RULE THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `m:(S)layout#(idx->A)->real` THEN
    REWRITE_TAC[IN_INTER; INTERS_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; INTERS_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_CUBE_PLANE_MINIMAL = prove
 (`!(k:A ring) (D:((S)layout#(idx->A)->real)->bool).
        compact_in (tr_schanuel_tensor_price_price_topology k) D /\ ~(D = {})
        ==> ?p. p IN D /\
                !q. q IN D /\
                    (!x. x IN tr_schanuel_tensor_price_obj k ==> q x <= p x)
                    ==> q = p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\p q:(S)layout#(idx->A)->real.
                    p IN D /\ q IN D /\
                    (!z. z IN tr_schanuel_tensor_price_obj k ==> q z <= p z)` ZL) THEN
  REWRITE_TAC[poset; chain; fld; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_EXT; COMPACT_IN_SUBSET_TOPSPACE;
        TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
      ALL_TAC] THEN
    X_GEN_TAC `P:((S)layout#(idx->A)->real)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:((S)layout#(idx->A)->real)->bool) SUBSET D` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
    ASM_SMT_TAC[TR_SCHANUEL_CUBE_PLANE_CHAIN_LOWER; IN; COMPACT_IN_SUBSET_TOPSPACE;
      TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_CUBE_COMPACT_PLANE = prove
 (`!k:A ring.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2)
        ==> compact_in (tr_schanuel_tensor_price_price_topology k)
              {p:(real^2)layout#(idx->A)->real |
                 p IN tr_schanuel_tensor_price_price k /\
                 !a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)}`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP TR_SCHANUEL_CUBE_GEODESIC_PROPER) THEN
  REWRITE_TAC[PROPER_MAP_ALT] THEN
  DISCH_THEN(MP_TAC o SPEC `{\a b:real^2. dist(a,b)}` o CONJUNCT2) THEN
  ASM_SIMP_TAC[COMPACT_IN_SING; TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM; o_THM;
    TOPSPACE_EUCLIDEANREAL; IN_UNIV; EXTENSIONAL_UNIV; IN_SING;
    TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE; FUN_EQ_THM]);;

let TR_SCHANUEL_CUBE_HOMOG_PLACE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) t (v:S->real^2) x.
        tr_schanuel_cube_homog k p /\ &0 <= t /\
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_pull k p (\i. t % v i) x =
            t * tr_schanuel_tensor_price_price_pull k p v x`,
  ASM_SMT_TAC[tr_schanuel_cube_homog; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP]);;

let TR_SCHANUEL_CUBE_PLANE_CONVEX = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (f:S->real^2) g t x.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+S) /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        &0 <= t /\ t <= &1 /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_pull k p
              (\i. (&1 - t) % f i + t % g i) x <=
            (&1 - t) * tr_schanuel_tensor_price_price_pull k p f x +
            t * tr_schanuel_tensor_price_price_pull k p g x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CUBE_GEODESIC_JOINT THEN
  ASM_REWRITE_TAC[tr_tensor_wire_geometry_between] THEN
  X_GEN_TAC `i:S` THEN ASM_SIMP_TAC[dist; VECTOR_ARITH `(f:real^2) - ((&1 - t) % f + t % g) = t % (f
    - g)`; VECTOR_ARITH `((&1 - t) % (f:real^2) + t % g) - g = (&1 - t) % (f - g)`; NORM_MUL;
    REAL_ARITH `&0 <= t ==> abs t = t`; REAL_ARITH `t <= &1 ==> abs(&1 - t) = &1 - t`]);;

let TR_SCHANUEL_CUBE_PLANE_ZOOM_PRICE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) t.
        tr_schanuel_tensor_price_is_price k p /\ &0 < t
        ==> tr_schanuel_tensor_price_is_price k
              (tr_schanuel_tensor_price_price_scale k
                 (tr_schanuel_tensor_price_price_pull k p (\a. t % a)) (inv t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; REAL_LE_INV; REAL_LT_IMP_LE]);;

let TR_SCHANUEL_CUBE_PLANE_ZOOM_D = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) t a b.
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\ &0 < t
        ==> tr_schanuel_tensor_price_price_d k
              (tr_schanuel_tensor_price_price_scale k
                 (tr_schanuel_tensor_price_price_pull k p (\a. t % a)) (inv t)) a b =
            dist(a,b)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SCALE; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
    DIST_MUL; REAL_ARITH `&0 < t ==> abs t = t`; REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
    REAL_MUL_LID]);;

let TR_SCHANUEL_CUBE_PLANE_ZOOM_LE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) t x.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+real^2) /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        &0 < t /\ t <= &1 /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_scale k
              (tr_schanuel_tensor_price_price_pull k p (\a. t % a)) (inv t) x <=
            p x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`;
                 `(\i. vec 0):real^2->real^2`; `(\i. i):real^2->real^2`;
                 `t:real`; `x:(real^2)layout#(idx->A)`]
                TR_SCHANUEL_CUBE_PLANE_CONVEX) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; VECTOR_MUL_RZERO; VECTOR_ADD_LID;
               TR_SCHANUEL_CUBE_GEODESIC_PULL_ID] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
               TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `inv t * (t * (p:(real^2)layout#(idx->A)->real) x)` THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_INV; REAL_MUL_ASSOC; REAL_MUL_LINV;
    REAL_MUL_LID]);;

let TR_SCHANUEL_CUBE_PLANE_HOMOGENEOUS = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p /\
        (!t. &0 < t /\ t <= &1
             ==> tr_schanuel_tensor_price_price_scale k
                   (tr_schanuel_tensor_price_price_pull k p (\a. t % a)) (inv t) = p)
        ==> tr_schanuel_cube_homog k p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t x. &0 < t /\ t <= &1 /\ x IN tr_schanuel_tensor_price_obj k
          ==> tr_schanuel_tensor_price_price_pull k
                (p:(real^2)layout#(idx->A)->real) (\a. t % a) x = t * p x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY; REAL_MUL_ASSOC; REAL_MUL_RINV;
      REAL_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_cube_homog] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `t = &0` THENL
   [ASM_SIMP_TAC[VECTOR_MUL_LZERO; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
                 TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE; REAL_MUL_LZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `t <= &1` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`inv t`; `tr_schanuel_tensor_price_obj_map (k:A ring) (\a:real^2. t % a)
                (x:(real^2)layout#(idx->A))`]) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP; VECTOR_MUL_ASSOC; REAL_MUL_LINV; VECTOR_MUL_LID] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID; REAL_LT_INV; REAL_INV_LE_1; REAL_MUL_ASSOC;
    REAL_MUL_RINV; REAL_MUL_LID]);;

let TR_SCHANUEL_CUBE_BASE_HOMOG = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real).
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+real^2) /\
        tr_schanuel_cube_base k H
        ==> tr_schanuel_cube_homog k H`,
  ASM_SIMP_TAC[tr_schanuel_cube_base; TR_SCHANUEL_CUBE_PLANE_HOMOGENEOUS;
    TR_SCHANUEL_CUBE_PLANE_ZOOM_PRICE; TR_SCHANUEL_CUBE_PLANE_ZOOM_D;
    TR_SCHANUEL_CUBE_PLANE_ZOOM_LE]);;

let TR_SCHANUEL_CUBE_HOMOG_ADD = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (f:S->real^2) g x.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+S) /\
        tr_schanuel_tensor_price_is_price k p /\ tr_schanuel_cube_homog k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_pull k p (\i. f i + g i) x <=
            tr_schanuel_tensor_price_price_pull k p f x +
            tr_schanuel_tensor_price_price_pull k p g x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`;
                 `f:S->real^2`; `g:S->real^2`; `&1 / &2`;
                 `x:(S)layout#(idx->A)`] TR_SCHANUEL_CUBE_PLANE_CONVEX) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`; `&1 / &2`;
                 `\i. (f:S->real^2) i + g i`; `x:(S)layout#(idx->A)`]
                TR_SCHANUEL_CUBE_HOMOG_PLACE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[VECTOR_ADD_LDISTRIB] THEN DISCH_THEN SUBST1_TAC THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The conic profile of a base price.                                        *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_CUBE_PLANE_BASE_D = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (q:(S)layout#(idx->B)->real)
    (p:(S)layout#(idx->A)->real) a b.
        ring_homomorphism (k,l) sg /\
        (!x. x IN tr_schanuel_tensor_price_obj k
             ==> q (tr_schanuel_tensor_price_obj_base l sg x) = p x)
        ==> tr_schanuel_tensor_price_price_d l q a b =
            tr_schanuel_tensor_price_price_d k p a b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_d] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_EDGE th)]) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
               TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let TR_SCHANUEL_CUBE_PLANE_EXTENDS_HOMOG = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (e:A->complex).
        tr_schanuel_cube_geodesic_geometry complex_ring (:real^2) (:real^2) /\
        tr_schanuel_cube_geodesic_geometry complex_ring (:real^2) (:real^2+real^2) /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        tr_schanuel_cube_homog k p /\ ring_homomorphism (k,complex_ring) e
        ==> ?q. tr_schanuel_tensor_price_is_price complex_ring q /\
                (!a b. tr_schanuel_tensor_price_price_d complex_ring q a b = dist(a,b)) /\
                tr_schanuel_cube_homog complex_ring q /\
                !x. x IN tr_schanuel_tensor_price_obj k
                    ==> q (tr_schanuel_tensor_price_obj_base complex_ring e x) = p x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `D = {q:(real^2)layout#(idx->complex)->real |
                     q IN tr_schanuel_tensor_price_price complex_ring /\
                     !x. x IN tr_schanuel_tensor_price_obj k
                         ==> q (tr_schanuel_tensor_price_obj_base complex_ring e x) =
                             (p:(real^2)layout#(idx->A)->real) x}` THEN
  SUBGOAL_THEN `!q:(real^2)layout#(idx->complex)->real. q IN D
                  ==> tr_schanuel_tensor_price_is_price complex_ring q /\
                      !a b. tr_schanuel_tensor_price_price_d complex_ring q a b = dist(a,b)`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
      TR_SCHANUEL_CUBE_PLANE_BASE_D];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (tr_schanuel_tensor_price_price_topology complex_ring)
                  (D:((real^2)layout#(idx->complex)->real)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `{p:(real^2)layout#(idx->complex)->real |
                   p IN tr_schanuel_tensor_price_price complex_ring /\
                   !a b. tr_schanuel_tensor_price_price_d complex_ring p a b = dist(a,b)}` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_COMPACT_PLANE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `D = INTERS {{q | q IN topspace (tr_schanuel_tensor_price_price_topology complex_ring) /\
                       (\q:(real^2)layout#(idx->complex)->real.
                          q (tr_schanuel_tensor_price_obj_base complex_ring e x)) q <=
                       (\q. (p:(real^2)layout#(idx->A)->real) x) q} INTER
                  {q | q IN topspace (tr_schanuel_tensor_price_price_topology complex_ring) /\
                       (\q. p x) q <=
                       (\q:(real^2)layout#(idx->complex)->real.
                          q (tr_schanuel_tensor_price_obj_base complex_ring e x)) q} |
                  x | x IN tr_schanuel_tensor_price_obj k}`
    SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN
      REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_INTER;
                  TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTERS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN];
      ASM_SIMP_TAC[CLOSED_IN_INTER; CLOSED_IN_CONTINUOUS_MAP_REAL_LE;
        TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL; CONTINUOUS_MAP_REAL_CONST]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `D:((real^2)layout#(idx->complex)->real)->bool`]
    TR_SCHANUEL_CUBE_PLANE_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `e:A->complex`;
                   `p:(real^2)layout#(idx->A)->real`] TR_SCHANUEL_TENSOR_PRICE_EXTEND_FIELD) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN MATCH_MP_TAC MONO_EXISTS THEN
    EXPAND_TAC "D" THEN SIMP_TAC[IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(real^2)layout#(idx->complex)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:(real^2)layout#(idx->complex)->real` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ASSUME
   `!q:(real^2)layout#(idx->complex)->real. q IN D
      ==> tr_schanuel_tensor_price_is_price complex_ring q /\
          !a b. tr_schanuel_tensor_price_price_d complex_ring q a b = dist(a,b)`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x. x IN tr_schanuel_tensor_price_obj k
                    ==> (q:(real^2)layout#(idx->complex)->real)
                          (tr_schanuel_tensor_price_obj_base complex_ring e x) =
                        (p:(real^2)layout#(idx->A)->real) x` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:(real^2)layout#(idx->complex)->real) IN D` THEN
    EXPAND_TAC "D" THEN SIMP_TAC[IN_ELIM_THM];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TR_SCHANUEL_CUBE_PLANE_HOMOGENEOUS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
      TR_SCHANUEL_CUBE_PLANE_ZOOM_PRICE] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_BASE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
      tr_schanuel_cube_homog; REAL_LT_IMP_LE; REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID];
    ASM_SMT_TAC[TR_SCHANUEL_CUBE_PLANE_ZOOM_LE]]);;

let TR_SCHANUEL_CUBE_BASE_PROFILE = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) (e:A->complex).
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+real^2) /\
        tr_schanuel_cube_geodesic_geometry complex_ring (:real^2) (:real^2) /\
        tr_schanuel_cube_geodesic_geometry complex_ring
          (:real^2) (:real^2+real^2) /\
        ring_homomorphism (k,complex_ring) e /\
        tr_schanuel_cube_base k H
        ==> ?rho:(real^2)layout->(idx->complex)->real.
              tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho /\
              tr_period_relations_score_conic rho /\
              !(L:(real^2)layout) (TT:idx->A).
                ~(tr_tensor_layout_fmt L = {}) /\
                (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
                ==> rho L (\x. e (TT x)) =
                    tr_schanuel_tensor_price_price_rho k H
                      (tr_schanuel_tensor_price_raw_obj k (L,TT))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1) o
    GEN_REWRITE_RULE I [tr_schanuel_cube_base]) THEN
  MP_TAC(ISPECL [`k:A ring`; `H:(real^2)layout#(idx->A)->real`; `e:A->complex`]
    TR_SCHANUEL_CUBE_PLANE_EXTENDS_HOMOG) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_BASE_HOMOG] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(real^2)layout#(idx->complex)->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `q:(real^2)layout#(idx->complex)->real` TR_SCHANUEL_TENSOR_PRICE_PROFILE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:(real^2)layout->(idx->complex)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rho:(real^2)layout->(idx->complex)->real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!L TT. ~(tr_tensor_layout_fmt L = {})
      ==> tr_tensor_flat_profile_log rho L TT =
          (q:(real^2)layout#(idx->complex)->real)
            (tr_schanuel_tensor_price_raw_obj complex_ring (L,TT))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_flat_profile_log] THEN
    ASM_CASES_TAC `tr_schanuel_tensor_price_raw_obj complex_ring
                     (L:(real^2)layout,TT:idx->complex) =
                   tr_schanuel_tensor_price_obj_zero complex_ring` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; RPOW_POS_LT; REAL_LT_IMP_NZ; LOG_RPOW;
      REAL_ARITH `&0 < &2`] THEN
    MP_TAC(SPEC `&2` LOG_POS_LT) THEN REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_flat_profile_tight] THEN
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `a:real^2`; `b:real^2`;
                   `ixnums 2`] TR_TENSOR_FLAT_PROFILE_WIRE_EQ) THEN
    ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_TENSOR_FLAT_PROFILE_IXNUMS_EMPTY;
      TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE;
      FIELD_COMPLEX_RING; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE; tr_schanuel_tensor_price_raw_edge;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; tr_schanuel_tensor_price_price_d; RPOW_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!L (TT:idx->complex) (h:real^2->real^2).
      ~(tr_tensor_layout_fmt L = {})
      ==> tr_tensor_flat_profile_log rho (tr_tensor_layout_map L h) TT =
          tr_schanuel_tensor_price_price_pull complex_ring q h
            (tr_schanuel_tensor_price_raw_obj complex_ring (L,TT))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      tr_schanuel_tensor_price_raw; COMPLEX_RING_CLAUSES; IN_UNIV;
      GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ; tr_schanuel_tensor_price_raw_map];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_period_relations_score_conic; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
     tr_schanuel_tensor_price_raw; COMPLEX_RING_CLAUSES; TR_SCHANUEL_CUBE_HOMOG_ADD;
     TR_SCHANUEL_CUBE_HOMOG_PLACE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw k (L:(real^2)layout,TT:idx->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  SUBGOAL_THEN `(L:(real^2)layout,(\x. (e:A->complex) (TT x))) =
                tr_schanuel_tensor_price_raw_base e (L,TT)` SUBST1_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_raw_base]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ; tr_schanuel_tensor_price_price_rho;
    tr_schanuel_tensor_price_is_price; TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_EQ_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

(* ------------------------------------------------------------------------- *)
(* Finite tests for minimality.                                              *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_certified = new_definition
 `tr_schanuel_cube_certified (k:A ring) (iota:S->bool)
     (H:(real^2)layout#(idx->A)->real) (v:S->real^2) (TT:(S)layout#(idx->A))
     (Ls:(S)layout#(idx->A)->bool) (eta_r:real) <=>
    !q. tr_schanuel_tensor_price_is_price k q /\
        (!i j. i IN iota /\ j IN iota
               ==> abs(tr_schanuel_tensor_price_price_d k q i j -
                       dist(v i,v j)) <= eta_r) /\
        (!x. x IN Ls
             ==> q x <= tr_schanuel_tensor_price_price_pull k H v x + eta_r)
        ==> tr_schanuel_tensor_price_price_pull k H v TT - &1 / &8 <= q TT`;;

let TR_SCHANUEL_CUBE_PLANE_NBHD = prove
 (`!(O:(S->S->real)->bool) y0.
        open_in (product_topology (:S)
                   (\a. product_topology (:S) (\b. euclideanreal))) O /\
        y0 IN O
        ==> ?Ap e. FINITE Ap /\ &0 < e /\
                   !y. (!a b. a IN Ap /\ b IN Ap ==> abs(y a b - y0 a b) < e)
                       ==> y IN O`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y0:S->S->real` o
    GEN_REWRITE_RULE I [OPEN_IN_PRODUCT_TOPOLOGY_ALT]) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:S->(S->real)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a:S. ?v:S->real->bool.
          FINITE {b | ~(v b = (:real))} /\
          (!b. open_in euclideanreal (v b)) /\
          (y0:S->S->real) a IN cartesian_product (:S) v /\
          cartesian_product (:S) v SUBSET (u:S->(S->real)->bool) a`
  MP_TAC THENL
   [X_GEN_TAC `a:S` THEN
    UNDISCH_TAC `!i:S. open_in (product_topology (:S) (\b:S. euclideanreal))
                       ((u:S->(S->real)->bool) i)` THEN
    DISCH_THEN(MP_TAC o SPEC `a:S`) THEN
    REWRITE_TAC[OPEN_IN_PRODUCT_TOPOLOGY_ALT; IN_UNIV; TOPSPACE_EUCLIDEANREAL] THEN
    DISCH_THEN(MP_TAC o SPEC `(y0:S->S->real) a`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(y0:S->S->real) IN cartesian_product (:S) u` THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:S->S->real->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a b:S. ?e. &0 < e /\
                !z. abs(z - (y0:S->S->real) a b) < e
                    ==> z IN (v:S->S->real->bool) a b`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:S` o
      check (fun th -> is_forall(concl th) &&
                       is_conj(snd(dest_forall(concl th))))) THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_UNIV] THEN
    ASM_SMT_TAC[REAL_OPEN_IN; real_open];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:S->S->real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `F1 = {i:S | ~((u:S->(S->real)->bool) i =
                            topspace (product_topology (:S) (\b:S. euclideanreal)))}` THEN
  ABBREV_TAC `P = {(a,b) | (a:S) IN F1 /\
                           b IN {b:S | ~((v:S->S->real->bool) a b = (:real))}}` THEN
  SUBGOAL_THEN `FINITE (P:S#S->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT];
    ALL_TAC] THEN
  EXISTS_TAC `(F1:S->bool) UNION
              UNIONS (IMAGE (\a. {b:S | ~((v:S->S->real->bool) a b = (:real))}) F1)` THEN
  EXISTS_TAC `inf (&1 INSERT IMAGE (\p. (ee:S->S->real) (FST p) (SND p))
                                   (P:S#S->bool))` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INF_FINITE; FINITE_INSERT; FINITE_IMAGE;
                 NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_IMAGE; REAL_LT_01];
    ALL_TAC] THEN
  X_GEN_TAC `y:S->S->real` THEN DISCH_TAC THEN
  UNDISCH_TAC `cartesian_product (:S) (u:S->(S->real)->bool) SUBSET O` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_UNIV; EXTENSIONAL_UNIV] THEN
  X_GEN_TAC `i:S` THEN ASM_CASES_TAC `(i:S) IN F1` THENL
   [FIRST_ASSUM(MP_TAC o SPEC `i:S` o
      check (fun th -> is_forall(concl th) &&
                       is_conj(snd(dest_forall(concl th))))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_UNIV; EXTENSIONAL_UNIV] THEN
    X_GEN_TAC `j:S` THEN
    ASM_CASES_TAC `(v:S->S->real->bool) i j = (:real)` THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o SPECL [`i:S`; `j:S`]) THEN
    TRANS_TAC REAL_LTE_TRANS `inf (&1 INSERT IMAGE (\p. (ee:S->S->real) (FST p) (SND p))
      (P:S#S->bool))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_UNION; IN_UNIONS; IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INF_LE_FINITE; FINITE_INSERT; FINITE_IMAGE;
                 NOT_INSERT_EMPTY] THEN
    EXISTS_TAC `(ee:S->S->real) i j` THEN
    REWRITE_TAC[REAL_LE_REFL; IN_INSERT; IN_IMAGE] THEN
    DISJ2_TAC THEN EXISTS_TAC `(i:S,j:S)` THEN REWRITE_TAC[] THEN
    EXPAND_TAC "P" THEN ASM_SMT_TAC[];
    SUBGOAL_THEN `(u:S->(S->real)->bool) i =
                  topspace (product_topology (:S) (\b:S. euclideanreal))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~((i:S) IN F1)` THEN EXPAND_TAC "F1" THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
                o_THM; TOPSPACE_EUCLIDEANREAL; IN_UNIV; EXTENSIONAL_UNIV]]);;

let TR_SCHANUEL_CUBE_PLANE_LE_EPS = prove
 (`!a b. (!e. &0 < e ==> a <= b + e) ==> a <= b`,
  MATCH_ACCEPT_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LE_EPS);;

let TR_SCHANUEL_CUBE_PLANE_COMPACTNESS_STEP = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) tgt.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2) /\
        tr_schanuel_cube_base k H /\ tgt IN tr_schanuel_tensor_price_obj k
        ==> ?(Bp:(real^2)layout#(idx->A)->bool) eta_r.
              FINITE Bp /\ Bp SUBSET tr_schanuel_tensor_price_obj k /\ &0 < eta_r /\
              !p. tr_schanuel_tensor_price_is_price k p /\
                  (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
                  (!x. x IN Bp ==> p x <= H x + eta_r)
                  ==> H tgt - &1 / &8 < p tgt`,
  REPEAT STRIP_TAC THEN
  REFUTE_THEN(LABEL_TAC "no" o REWRITE_RULE[NOT_EXISTS_THM;
    TAUT `~(a /\ b /\ c /\ d) <=> a /\ b /\ c ==> ~d`; NOT_FORALL_THM; NOT_IMP;
    REAL_NOT_LT]) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_COMPACT_PLANE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [COMPACT_IN_FIP]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{p | p IN topspace (tr_schanuel_tensor_price_price_topology k) /\
         (\p:(real^2)layout#(idx->A)->real. p tgt) p <=
         (\p. (H:(real^2)layout#(idx->A)->real) tgt - &1 / &8) p} INSERT
    {{p | p IN topspace (tr_schanuel_tensor_price_price_topology k) /\
          (\p:(real^2)layout#(idx->A)->real. p x) p <= (\p. H x + e) p} |
     x,e | x IN tr_schanuel_tensor_price_obj k /\ &0 < e}`) THEN
  SIMP_TAC[FORALL_IN_INSERT; FORALL_IN_GSPEC; CLOSED_IN_CONTINUOUS_MAP_REAL_LE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL; CONTINUOUS_MAP_REAL_CONST; NOT_IMP] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f':(((real^2)layout#(idx->A)->real)->bool)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. c IN f' DELETE
              {p | p IN topspace (tr_schanuel_tensor_price_price_topology k) /\
                   p tgt <= (H:(real^2)layout#(idx->A)->real) tgt - &1 / &8}
          ==> ?x e. x IN tr_schanuel_tensor_price_obj k /\ &0 < e /\
                    c = {p | p IN topspace
                                    (tr_schanuel_tensor_price_price_topology k) /\
                             p x <= H x + e}`
    MP_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `XX:(((real^2)layout#(idx->A)->real)->bool)->(real^2)layout#(idx->A)`
      (X_CHOOSE_THEN `EE:(((real^2)layout#(idx->A)->real)->bool)->real`
        (LABEL_TAC "xe"))) THEN
    ABBREV_TAC
     `f'' = (f':(((real^2)layout#(idx->A)->real)->bool)->bool) DELETE
            {p | p IN topspace (tr_schanuel_tensor_price_price_topology k) /\
                 p tgt <= (H:(real^2)layout#(idx->A)->real) tgt - &1 / &8}` THEN
    SUBGOAL_THEN `FINITE (f'':(((real^2)layout#(idx->A)->real)->bool)->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "f''" THEN ASM_SIMP_TAC[FINITE_DELETE]; ALL_TAC] THEN
    REMOVE_THEN "no" (MP_TAC o SPECL
     [`IMAGE (XX:(((real^2)layout#(idx->A)->real)->bool)->(real^2)layout#(idx->A))
             f''`;
      `inf (&1 INSERT IMAGE (EE:(((real^2)layout#(idx->A)->real)->bool)->real)
                              f'')`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE; REAL_LT_INF_FINITE;
                   FINITE_INSERT; NOT_INSERT_EMPTY; FORALL_IN_INSERT; REAL_LT_01];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(real^2)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_INTERS; IN_ELIM_THM] THEN
    EXISTS_TAC `p:(real^2)layout#(idx->A)->real` THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN
    X_GEN_TAC `c:((real^2)layout#(idx->A)->real)->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `c = {p | p IN topspace (tr_schanuel_tensor_price_price_topology k) /\
               p tgt <= (H:(real^2)layout#(idx->A)->real) tgt - &1 / &8}` THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM;
                      TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
                      TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:((real^2)layout#(idx->A)->real)->bool) IN f''` ASSUME_TAC THENL
     [EXPAND_TAC "f''" THEN ASM_REWRITE_TAC[IN_DELETE]; ALL_TAC] THEN
    USE_THEN "xe" (MP_TAC o SPEC `c:((real^2)layout#(idx->A)->real)->bool`) THEN
    REWRITE_TAC[ASSUME `(c:((real^2)layout#(idx->A)->real)->bool) IN f''`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN TRANS_TAC REAL_LE_TRANS
      `(H:(real^2)layout#(idx->A)->real) (XX (c:((real^2)layout#(idx->A)->real)->bool)) + inf (&1
      INSERT IMAGE (EE:(((real^2)layout#(idx->A)->real)->bool)->real) f'')` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ASM_SIMP_TAC[REAL_LE_LADD; REAL_INF_LE_FINITE; FINITE_INSERT; FINITE_IMAGE;
        NOT_INSERT_EMPTY] THEN
      EXISTS_TAC `(EE:(((real^2)layout#(idx->A)->real)->bool)->real) c` THEN
      ASM_SMT_TAC[IN_IMAGE]];
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_INTER; IN_INTERS; FORALL_IN_INSERT;
                FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_schanuel_cube_base; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
      TR_SCHANUEL_CUBE_PLANE_LE_EPS]]);;

let TR_SCHANUEL_CUBE_PLANE_COMPACTNESS = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) tgt.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2) /\
        tr_schanuel_cube_base k H /\ tgt IN tr_schanuel_tensor_price_obj k
        ==> ?(Ap:real^2->bool) (Bp:(real^2)layout#(idx->A)->bool) eta_r.
              FINITE Ap /\ FINITE Bp /\ Bp SUBSET tr_schanuel_tensor_price_obj k /\
              &0 < eta_r /\ eta_r <= &1 / &4 /\
              !p. tr_schanuel_tensor_price_is_price k p /\
                  (!a b. a IN Ap /\ b IN Ap
                         ==> abs(tr_schanuel_tensor_price_price_d k p a b -
                                 dist(a,b)) <= eta_r) /\
                  (!x. x IN Bp ==> p x <= H x + eta_r)
                  ==> H tgt - &1 / &8 <= p tgt`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_PLANE_COMPACTNESS_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bp:(real^2)layout#(idx->A)->bool`
    (X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `G = INTERS ({p | p IN topspace (tr_schanuel_tensor_price_price_topology k) /\
                     (\p:(real^2)layout#(idx->A)->real. p tgt) p <=
                     (\p. (H:(real^2)layout#(idx->A)->real) tgt - &1 / &8) p} INSERT
                IMAGE (\x. {p | p IN topspace
                                       (tr_schanuel_tensor_price_price_topology k) /\
                                (\p:(real^2)layout#(idx->A)->real. p x) p <=
                                (\p. H x + e0) p}) Bp)` THEN
  SUBGOAL_THEN `closed_in (tr_schanuel_tensor_price_price_topology k)
                  (G:((real^2)layout#(idx->A)->real)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[CLOSED_IN_INTERS; NOT_INSERT_EMPTY; FORALL_IN_INSERT;
      FORALL_IN_IMAGE; CLOSED_IN_CONTINUOUS_MAP_REAL_LE;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL; CONTINUOUS_MAP_REAL_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP TR_SCHANUEL_CUBE_GEODESIC_PROPER) THEN
  REWRITE_TAC[PROPER_MAP_ALT; closed_map] THEN
  DISCH_THEN(MP_TAC o SPEC `G:((real^2)layout#(idx->A)->real)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[closed_in] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`topspace (product_topology (:real^2)
                 (\a. product_topology (:real^2) (\b:real^2. euclideanreal))) DIFF
     IMAGE (\p:(real^2)layout#(idx->A)->real. tr_schanuel_tensor_price_price_d k p) G`;
    `\a b:real^2. dist(a,b)`] TR_SCHANUEL_CUBE_PLANE_NBHD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_DIFF; TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM; o_THM;
      TOPSPACE_EUCLIDEANREAL; IN_UNIV; EXTENSIONAL_UNIV; IN_IMAGE; NOT_EXISTS_THM] THEN
    X_GEN_TAC `p:(real^2)layout#(idx->A)->real` THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_ELIM_THM;
                TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
                TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ap:real^2->bool` (X_CHOOSE_THEN `ep:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`Ap:real^2->bool`; `Bp:(real^2)layout#(idx->A)->bool`;
                        `min e0 (min (ep / &2) (&1 / &4))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `p:(real^2)layout#(idx->A)->real` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `tr_schanuel_tensor_price_price_d (k:A ring) (p:(real^2)layout#(idx->A)->real)`) THEN
  REWRITE_TAC[IN_DIFF; IN_IMAGE; NOT_EXISTS_THM; NOT_IMP] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_FORALL_THM] THEN DISJ2_TAC THEN
  EXISTS_TAC `p:(real^2)layout#(idx->A)->real` THEN REWRITE_TAC[] THEN
  EXPAND_TAC "G" THEN
  ASM_REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_ELIM_THM;
    TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_CUBE_BASE_CERTIFIED = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) (s0:S->bool) (s:S->real^2) TT.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2) /\
        tr_schanuel_cube_base k H /\
        FINITE s0 /\ TT IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k TT SUBSET s0
        ==> ?(iota:real^2->bool) Ls eta_r.
              FINITE iota /\ ~(iota = {}) /\ (!a. a IN s0 ==> s a IN iota) /\
              FINITE Ls /\
              (!x. x IN Ls
                   ==> x IN tr_schanuel_tensor_price_obj k /\
                       tr_schanuel_tensor_price_obj_supp k x SUBSET iota) /\
              &0 < eta_r /\ eta_r <= &1 / &4 /\
              tr_schanuel_cube_certified k iota H (\x. x)
                (tr_schanuel_tensor_price_obj_map k s TT) Ls eta_r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `H:(real^2)layout#(idx->A)->real`;
                 `tr_schanuel_tensor_price_obj_map (k:A ring) (s:S->real^2) TT`]
                TR_SCHANUEL_CUBE_PLANE_COMPACTNESS) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ap:real^2->bool` (X_CHOOSE_THEN
    `Bp:(real^2)layout#(idx->A)->bool` (X_CHOOSE_THEN `eta_r:real`
    STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `(vec 0:real^2) INSERT
              (IMAGE (s:S->real^2) s0 UNION Ap UNION
               UNIONS (IMAGE (tr_schanuel_tensor_price_obj_supp (k:A ring))
                             (Bp:(real^2)layout#(idx->A)->bool)))` THEN
  MAP_EVERY EXISTS_TAC [`Bp:(real^2)layout#(idx->A)->bool`; `eta_r:real`] THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_UNION; FINITE_IMAGE; FINITE_UNIONS;
               FORALL_IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP;
               NOT_INSERT_EMPTY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_INSERT; IN_UNION; IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM SET_TAC[];
      REWRITE_TAC[SUBSET; IN_INSERT; IN_UNION; IN_UNIONS; IN_IMAGE] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_schanuel_cube_certified; TR_SCHANUEL_CUBE_GEODESIC_PULL_ID;
    tr_schanuel_cube_base]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing devices.                                                       *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_CUBE_DEVICE_REINDEX = prove
 (`!(k:A ring) (iota:I->bool) (s0:S->bool) (kk:S->I) (Bs:B->bool) N J
    (Tl:E->bool) (Xs:X->bool) tile sc.
        tr_schanuel_cube_device k iota Bs N J Tl Xs tile sc /\
        (!a. a IN s0 ==> kk a IN iota)
        ==> tr_schanuel_cube_device k s0 Bs N J Tl Xs (\i a. tile i (kk a)) sc`,
  ASM_SMT_TAC[tr_schanuel_cube_device]);;

let TR_SCHANUEL_CUBE_DEVICE_PLACE_MAP = prove
 (`!(k:A ring) (tile:E->I->X) (kk:S->I) i x.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_cube_device_place (:B) k tile i
              (tr_schanuel_tensor_price_obj_map k kk x) =
            tr_schanuel_cube_device_place (:B) k (\i a. tile i (kk a)) i x`,
  REWRITE_TAC[tr_schanuel_cube_device_place;
              TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP]);;

let TR_SCHANUEL_CUBE_GOOD_REINDEX = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) (Bs:B->bool) U beta C
    (v:I->real^2) (kk:S->I) TT Ls Ls' N J (Tl:E->bool) (tile:E->I->X) sc.
        tr_schanuel_tensor_price_is_price k H /\
        TT IN tr_schanuel_tensor_price_obj k /\
        (!x. x IN Ls
             ==> x IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_price_obj_map k kk x IN Ls') /\
        tr_schanuel_cube_good k H Bs U beta C v
          (tr_schanuel_tensor_price_obj_map k kk TT) Ls' N J Tl tile sc
        ==> tr_schanuel_cube_good k H Bs U beta C (\a. v (kk a)) TT Ls
              N J Tl (\i a. tile i (kk a)) sc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_cube_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!y. y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_pull k
              (H:(real^2)layout#(idx->A)->real) (\a. (v:I->real^2) (kk a)) y =
            tr_schanuel_tensor_price_price_pull k H v
              (tr_schanuel_tensor_price_obj_map k (kk:S->I) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_CUBE_DEVICE_PLACE_MAP] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN]);;

(* ------------------------------------------------------------------------- *)
(* Challenges and the reduction.                                             *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_challenge = new_definition
 `tr_schanuel_cube_challenge (k:A ring) (iota:I->bool)
     (H:(real^2)layout#(idx->A)->real) (v:I->real^2) (TT:(I)layout#(idx->A))
     (Ls:(I)layout#(idx->A)->bool) (eta_r:real) <=>
    FINITE iota /\ ~(iota = {}) /\
    tr_schanuel_cube_base k H /\
    TT IN tr_schanuel_tensor_price_obj k /\
    tr_schanuel_tensor_price_obj_supp k TT SUBSET iota /\
    FINITE Ls /\
    (!x. x IN Ls
         ==> x IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k x SUBSET iota) /\
    TT IN Ls /\ &0 < eta_r /\ eta_r <= &1 / &4 /\
    tr_schanuel_cube_certified k iota H v TT Ls eta_r`;;

let tr_schanuel_cube_challenge_won = new_definition
 `tr_schanuel_cube_challenge_won (bty:B->bool) (ety:E->bool) (xty:X->bool)
     (k:A ring) (iota:I->bool) (H:(real^2)layout#(idx->A)->real)
     (v:I->real^2) (TT:(I)layout#(idx->A)) (Ls:(I)layout#(idx->A)->bool) <=>
    ?(Bs:B->bool) (b:B->real^2) (U:((B)layout#(idx->A)->real)->bool)
     (beta:real) (C:num).
       tr_schanuel_cube_outline k H Bs b U beta /\
       !t. ?(N:num) (J:num) (Tl:E->bool) (Xs:X->bool) (tile:E->I->X)
            (sc:(B+X)layout#(idx->A)).
             tr_schanuel_cube_device k iota Bs N J Tl Xs tile sc /\
             t <= N /\
             tr_schanuel_cube_good k H Bs U beta C v TT Ls N J Tl tile sc`;;

let TR_SCHANUEL_CUBE_REDUCTION = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real).
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2) /\
        tr_schanuel_cube_base k H /\
        (!iota v TT Ls eta_r.
            tr_schanuel_cube_challenge k (iota:real^2->bool) H v TT Ls eta_r
            ==> tr_schanuel_cube_challenge_won (:B) (:E) (:X) k iota H v TT Ls)
        ==> tr_schanuel_cube_square (:S) (:B) (:E) (:X) k H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cube_square] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_BASE_CERTIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `iota:real^2->bool` (X_CHOOSE_THEN
    `Lb:(real^2)layout#(idx->A)->bool` (X_CHOOSE_THEN `eta_r:real`
    STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`iota:real^2->bool`; `\x:real^2. x`;
    `tr_schanuel_tensor_price_obj_map (k:A ring) (s:S->real^2) TT`;
    `(tr_schanuel_tensor_price_obj_map (k:A ring) (s:S->real^2) TT) INSERT
     (Lb UNION IMAGE (tr_schanuel_tensor_price_obj_map k s)
                     (Ls:(S)layout#(idx->A)->bool))`;
    `eta_r:real`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_cube_challenge; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP; FINITE_INSERT; FINITE_UNION; FINITE_IMAGE; IN_IMAGE;
       tr_schanuel_cube_certified];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_cube_challenge_won] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `J:num` (X_CHOOSE_THEN
    `Tl:E->bool` (X_CHOOSE_THEN `Xs:X->bool` (X_CHOOSE_THEN `tile:E->real^2->X`
    (X_CHOOSE_THEN `sc:(B+X)layout#(idx->A)` STRIP_ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `J:num`; `Tl:E->bool`; `Xs:X->bool`;
    `\i a. (tile:E->real^2->X) i ((s:S->real^2) a)`; `sc:(B+X)layout#(idx->A)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_CUBE_DEVICE_REINDEX THEN
    EXISTS_TAC `iota:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `H:(real^2)layout#(idx->A)->real`; `Bs:B->bool`;
    `U:((B)layout#(idx->A)->real)->bool`; `beta:real`; `C:num`; `\x:real^2. x`;
    `s:S->real^2`; `TT:(S)layout#(idx->A)`; `Ls:(S)layout#(idx->A)->bool`;
    `(tr_schanuel_tensor_price_obj_map (k:A ring) (s:S->real^2) TT) INSERT
     (Lb UNION IMAGE (tr_schanuel_tensor_price_obj_map k s)
                     (Ls:(S)layout#(idx->A)->bool))`;
    `N:num`; `J:num`; `Tl:E->bool`; `tile:E->real^2->X`;
    `sc:(B+X)layout#(idx->A)`] TR_SCHANUEL_CUBE_GOOD_REINDEX) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[tr_schanuel_cube_base; IN_IMAGE]);;
