(* ========================================================================= *)
(* Shapes (positively graded additive group functors with coordinates over   *)
(* every ring), homogeneous unary maps and bilinear maps between shapes;     *)
(* the shapes of the truncated Witt vectors with their maps (final, ghost,   *)
(* truncation, product: BEAL_PROF_SHAPE_FINAL_OP, _GHOST_OP, _TRUNC_OP,      *)
(* _MUL_OP, _REFLECTS_FINAL).                                                *)
(*                                                                           *)
(*   :beal_shape                   the type of the CODES of shapes:          *)
(*     Beal_shape_id                 the ring itself                         *)
(*     Beal_shape_witt p n           the truncated Witt vectors of length n  *)
(*   beal_prof_shape_p S           the prime of S                            *)
(*   beal_prof_shape_dim S         the dimension: the indices are the d      *)
(*                                 below it                                  *)
(*   beal_prof_shape_w S d         the weight of the index d                 *)
(*   beal_prof_shape_group S r : (num->C)group                               *)
(*                                 the group of S over the ring r            *)
(*   x d                           the coordinate d of an element x          *)
(*   beal_prof_shape_mk S r f      the element with the coordinates f d      *)
(*   beal_prof_shape_map S f       map f, on the coordinates                 *)
(*   beal_prof_shape_scale S r c   scale c, by the weights                   *)
(*   :beal_shape_unary             the type of the codes of unary maps, with *)
(*                                 beal_prof_shape_unary m n S S' g          *)
(*   beal_prof_shape_unary_f g r   the map of g over r                       *)
(*   beal_prof_shape_unary_reflects (:C) m n S S' g                          *)
(*                                 g reflects                                *)
(*   :beal_shape_bilin             the type of the codes of bilinear maps,   *)
(*                                 with beal_prof_shape_bilin S S' S'' b     *)
(*   beal_prof_shape_bilin_f b r   the map of b over r                       *)
(*   Beal_shape_bilin_mul          the product, on Beal_shape_id             *)
(*   Beal_shape_unary_final p n, Beal_shape_unary_ghost p n,                 *)
(*   Beal_shape_unary_trunc p m n, Beal_shape_bilin_witt_mul p n             *)
(*                                 the maps of the Witt shapes               *)
(*   for a ring r on idx (a stage ring), where the elements of a shape form  *)
(*   a carrier of legs, bodies and probes:                                   *)
(*   beal_prof_shape_x S r : idx->bool        the elements as a set of idx   *)
(*   beal_prof_shape_xgroup S r : (idx)group  its group                      *)
(*   beal_prof_shape_code S x                 an element, from a vector      *)
(*   beal_prof_shape_vec S r x d              the coordinate d of a code x   *)
(*   beal_prof_shape_xscale S r c, beal_prof_shape_xmap S r f,               *)
(*   beal_prof_shape_unary_xf S S' g r,                                      *)
(*   beal_prof_shape_bilin_xf S S' S'' b r                                   *)
(*                                 scale, map, the unary and the bilinear    *)
(*                                 maps on codes                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A shape is a functor on ALL commutative rings; a HOL tuple cannot have  *)
(*   a component that is polymorphic in the ring type. There are only the    *)
(*   two families of shapes named above, so a shape is a CODE and its        *)
(*   operations are constants polymorphic in the type C of the ring          *)
(*   r:C ring. An element of the group of S over r is its coordinate vector  *)
(*   x:num->C: x d in the carrier of r for all d and x d = ring_0 r from the *)
(*   dimension on (BEAL_PROF_SHAPE_CARRIER). The indices are the d below the *)
(*   dimension.                                                              *)
(* - beal_prof_shape_map and beal_prof_shape_scale are DEFINED by their      *)
(*   coordinates (BEAL_PROF_SHAPE_COORD_MAP, _COORD_SCALE): they do not      *)
(*   depend on the code beyond the weights. The group is the additive group  *)
(*   of the truncated Witt vectors beal_witt p n r of Beal/beal_lib_witt.ml  *)
(*   (every prime, 2 included); for Beal_shape_id it is that of length 1     *)
(*   (the ring itself in coordinate vectors of dimension 1,                  *)
(*   BEAL_PROF_SHAPE_ID_GROUP).                                              *)
(* - EVERY code is a valid shape: in Beal_shape_witt p n a number p that is  *)
(*   not prime stands for 2 (beal_prof_shape_p). So no statement about an    *)
(*   arbitrary shape has a validity hypothesis. Statements about             *)
(*   Beal_shape_witt p n have prime p and BEAL_PROF_SHAPE_WITT unfolds the   *)
(*   code.                                                                   *)
(* - Unary and bilinear maps are codes too (the five named above); that g    *)
(*   is a unary map from S to S' with the exponents m, n is the typing       *)
(*   predicate beal_prof_shape_unary m n S S' g, and likewise                *)
(*   beal_prof_shape_bilin S S' S'' b for a bilinear map. The second and     *)
(*   third shape are S', S''.                                                *)
(* - beal_prof_shape_unary_reflects quantifies over all rings of one type:   *)
(*   the predicate takes the type of the rings as a phantom argument (:C).   *)
(*   It is used at the type B of the arena (Beal/beal_bose.ml).              *)
(* - Rings on idx. The group of coordinate vectors and the finite carrier    *)
(*   are related by the coding beal_prof_shape_code S : (num->idx)->idx with *)
(*   inverse beal_prof_shape_vec S r, a group isomorphism onto               *)
(*   beal_prof_shape_xgroup S r (BEAL_PROF_SHAPE_XGROUP). For Beal_shape_id  *)
(*   the code of a vector is its coordinate 0, so that                       *)
(*   beal_prof_shape_x Beal_shape_id r = ring_carrier r and the group is     *)
(*   ring_additive_group r (BEAL_PROF_SHAPE_ID_X). For Beal_shape_witt p n   *)
(*   the code is ixfun {d | d < n} x and the set is                          *)
(*   ixpi {d | d < n} (\d. ring_carrier r).                                  *)
(* - The laws of shapes, unary maps and bilinear maps are statements about   *)
(*   the codes (STRUCTURE); Beal_shape_id, Beal_shape_bilin_mul and the Witt *)
(*   codes have the statements that unfold them.                             *)
(* - Statements about a coordinate d hold for all d, not only for d below    *)
(*   the dimension (BEAL_PROF_SHAPE_POS, _COORD_MAP, _COORD_SCALE,           *)
(*   _COORD_ZERO).                                                           *)
(* RULE. A theorem about an arbitrary shape, unary map or bilinear map is    *)
(* proved from the statements marked STRUCTURE below, never by cases on the  *)
(* code (so that other shapes can be added). Only the statements marked      *)
(* STRUCTURE, and those about a particular code, may unfold the definitions  *)
(* by cases.                                                                 *)
(* Lemmas: BEAL_PROF_SHAPE_SCALE_TEICH (scale c is the product with the      *)
(* Teichmuller element of c, for EVERY code), BEAL_PROF_SHAPE_MUL_HOM (the   *)
(* product with a fixed ring element is additive), BEAL_PROF_SHAPE_MAP_WITT  *)
(* (map f is beal_witt_map f), BEAL_PROF_SHAPE_TRANSPORT (a group on the     *)
(* image of a map injective on the carrier),                                 *)
(* BEAL_PROF_SHAPE_CODE_ISOMORPHISM (the coding is an isomorphism onto the   *)
(* group of the carrier) and BEAL_PROF_SHAPE_XCONJ (a homomorphism h of the  *)
(* groups of coordinate vectors gives the homomorphism code o h o vec of     *)
(* the groups of the carriers, with vec (code (h (vec x))) = h (vec x)): the *)
(* four operations on the carriers are instances of it. At the end: the Witt *)
(* facts on the codes of the carriers of the truncated Witt shapes           *)
(* (BEAL_LM_H_FROBENIUS_TRUNC_SURJ, _EXACT, _TRUNC_TRUNC, _TRUNC_ID: the     *)
(* truncation by one is onto, exactness of final and truncation,             *)
(* truncations compose, the truncation to the same length is the identity).  *)
(* Inputs: Beal/beal_lib_witt.ml (beal_witt, beal_witt_map, beal_witt_teich, *)
(* beal_witt_final, beal_witt_ghost, beal_witt_trunc; it loads               *)
(* Tensor/rh_marginal_witt_packing.ml); Tensor/tr_basic.ml (idx,             *)
(* ixfun, ixapp, ixpi); Beal/beal_lib_ix.ml (BEAL_IX_GROUP_TRANSPORT, of     *)
(* which BEAL_PROF_SHAPE_TRANSPORT is an instance).                          *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 81 of the 85 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_witt.ml";;
needs "Beal/beal_lib_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The codes.                                                                *)
(* ------------------------------------------------------------------------- *)

(* Shapes: Beal_shape_id and Beal_shape_witt p n *)
let beal_shape_INDUCT,beal_shape_RECURSION = define_type
 "beal_shape = Beal_shape_id | Beal_shape_witt num num";;

(* Unary maps: Beal_shape_unary_final p n, Beal_shape_unary_ghost p n and    *)
(* Beal_shape_unary_trunc p m n for m <= n                                   *)
let beal_shape_unary_INDUCT,beal_shape_unary_RECURSION = define_type
 "beal_shape_unary = Beal_shape_unary_final num num
                   | Beal_shape_unary_ghost num num
                   | Beal_shape_unary_trunc num num num";;

(* Bilinear maps: Beal_shape_bilin_mul and Beal_shape_bilin_witt_mul p n *)
let beal_shape_bilin_INDUCT,beal_shape_bilin_RECURSION = define_type
 "beal_shape_bilin = Beal_shape_bilin_mul
                   | Beal_shape_bilin_witt_mul num num";;

(* ------------------------------------------------------------------------- *)
(* The operations of a shape over a ring of any type.                        *)
(* ------------------------------------------------------------------------- *)

(* the prime of a shape (a p that is not prime stands for 2) *)
let beal_prof_shape_p = define
 `beal_prof_shape_p Beal_shape_id = 2 /\
  (!p n. beal_prof_shape_p (Beal_shape_witt p n) = if prime p then p else 2)`;;

(* the dimension: the indices are the d below it *)
let beal_prof_shape_dim = define
 `beal_prof_shape_dim Beal_shape_id = 1 /\
  (!p n. beal_prof_shape_dim (Beal_shape_witt p n) = n)`;;

let beal_prof_shape_w = define
 `(!d. beal_prof_shape_w Beal_shape_id (d:num) = 1) /\
  (!p n d. beal_prof_shape_w (Beal_shape_witt p n) d =
           (if prime p then p else 2) EXP d)`;;

(* the group of a shape over a ring *)
let beal_prof_shape_group = new_definition
 `beal_prof_shape_group (S:beal_shape) (r:C ring) =
    ring_additive_group
      (beal_witt (beal_prof_shape_p S) (beal_prof_shape_dim S) r)`;;

(* the element with the coordinates f d *)
let beal_prof_shape_mk = new_definition
 `beal_prof_shape_mk (S:beal_shape) (r:C ring) (f:num->C) =
    \d. if d < beal_prof_shape_dim S then f d else ring_0 r`;;

let beal_prof_shape_map = new_definition
 `beal_prof_shape_map (S:beal_shape) (f:C->E) (x:num->C) = \d:num. f (x d)`;;

let beal_prof_shape_scale = new_definition
 `beal_prof_shape_scale (S:beal_shape) (r:C ring) (c:C) (x:num->C) =
    \d. ring_mul r (ring_pow r c (beal_prof_shape_w S d)) (x d)`;;

(* ------------------------------------------------------------------------- *)
(* Unary and bilinear maps.                                                  *)
(* ------------------------------------------------------------------------- *)

(* the typing predicate of the unary maps *)
let beal_prof_shape_unary = define
 `(!m n S S' p k.
     beal_prof_shape_unary m n S S' (Beal_shape_unary_final p k) <=>
     prime p /\ m = p EXP k /\ n = 1 /\
     S = Beal_shape_id /\ S' = Beal_shape_witt p (k + 1)) /\
  (!m n S S' p k.
     beal_prof_shape_unary m n S S' (Beal_shape_unary_ghost p k) <=>
     prime p /\ m = 1 /\ n = p EXP k /\
     S = Beal_shape_witt p (k + 1) /\ S' = Beal_shape_id) /\
  (!m n S S' p k l.
     beal_prof_shape_unary m n S S' (Beal_shape_unary_trunc p k l) <=>
     prime p /\ k <= l /\ m = 1 /\ n = 1 /\
     S = Beal_shape_witt p l /\ S' = Beal_shape_witt p k)`;;

let beal_prof_shape_unary_f = define
 `(!p k r x.
     beal_prof_shape_unary_f (Beal_shape_unary_final p k) (r:C ring)
                             (x:num->C) =
     beal_witt_final r k (x 0)) /\
  (!p k r x.
     beal_prof_shape_unary_f (Beal_shape_unary_ghost p k) (r:C ring)
                             (x:num->C) =
     (\d:num. if d = 0 then beal_witt_ghost p r k x else ring_0 r)) /\
  (!p k l r x.
     beal_prof_shape_unary_f (Beal_shape_unary_trunc p k l) (r:C ring)
                             (x:num->C) =
     beal_witt_trunc r k x)`;;

(* g reflects: each input coordinate occurs as some output coordinate with   *)
(* matching weights, over every ring of the type C                           *)
let beal_prof_shape_unary_reflects = new_definition
 `beal_prof_shape_unary_reflects (cty:C->bool) (m:num) (n:num)
        (S:beal_shape) (S':beal_shape) (g:beal_shape_unary) <=>
    !i. i < beal_prof_shape_dim S
        ==> ?j. j < beal_prof_shape_dim S' /\
                m * beal_prof_shape_w S i = n * beal_prof_shape_w S' j /\
                !(r:C ring) x.
                    x IN group_carrier (beal_prof_shape_group S r)
                    ==> beal_prof_shape_unary_f g r x j = x i`;;

(* the typing predicate of the bilinear maps *)
let beal_prof_shape_bilin = define
 `(!S S' S''.
     beal_prof_shape_bilin S S' S'' Beal_shape_bilin_mul <=>
     S = Beal_shape_id /\ S' = Beal_shape_id /\ S'' = Beal_shape_id) /\
  (!S S' S'' p n.
     beal_prof_shape_bilin S S' S'' (Beal_shape_bilin_witt_mul p n) <=>
     prime p /\ S = Beal_shape_witt p n /\ S' = Beal_shape_witt p n /\
     S'' = Beal_shape_witt p n)`;;

let beal_prof_shape_bilin_f = define
 `(!r x y.
     beal_prof_shape_bilin_f Beal_shape_bilin_mul (r:C ring)
                             (x:num->C) (y:num->C) =
     (\d:num. if d = 0 then ring_mul r (x 0) (y 0) else ring_0 r)) /\
  (!p n r x y.
     beal_prof_shape_bilin_f (Beal_shape_bilin_witt_mul p n) (r:C ring)
                             (x:num->C) (y:num->C) =
     ring_mul (beal_witt p n r) x y)`;;

(* ------------------------------------------------------------------------- *)
(* Rings on idx: the group of a shape as a finite carrier.                   *)
(* ------------------------------------------------------------------------- *)

(* the code of a coordinate vector *)
let beal_prof_shape_code = define
 `(!x. beal_prof_shape_code Beal_shape_id (x:num->idx) = x 0) /\
  (!p n x. beal_prof_shape_code (Beal_shape_witt p n) x =
           ixfun {d | d < n} x)`;;

(* the coordinate vector of a code *)
let beal_prof_shape_vec = define
 `(!r c. beal_prof_shape_vec Beal_shape_id (r:(idx)ring) (c:idx) =
         (\d:num. if d = 0 then c else ring_0 r)) /\
  (!p n r c. beal_prof_shape_vec (Beal_shape_witt p n) r c =
             (\d. if d < n then ixapp {d | d < n} c d else ring_0 r))`;;

(* the carrier: the codes of the coordinate vectors of the group *)
let beal_prof_shape_x = new_definition
 `beal_prof_shape_x (S:beal_shape) (r:(idx)ring) =
    IMAGE (beal_prof_shape_code S)
          (group_carrier (beal_prof_shape_group S r))`;;

(* its group (for Beal_shape_id the additive group of the ring itself; for   *)
(* the Witt shapes chosen by @, BEAL_PROF_SHAPE_XGROUP)                      *)
let beal_prof_shape_xgroup = define
 `(!r. beal_prof_shape_xgroup Beal_shape_id (r:(idx)ring) =
       ring_additive_group r) /\
  (!p n r. beal_prof_shape_xgroup (Beal_shape_witt p n) r =
           @G. group_isomorphism
                 (beal_prof_shape_group (Beal_shape_witt p n) r,G)
                 (beal_prof_shape_code (Beal_shape_witt p n)))`;;

(* scale c on the carrier *)
let beal_prof_shape_xscale = new_definition
 `beal_prof_shape_xscale (S:beal_shape) (r:(idx)ring) (c:idx) (x:idx) =
    beal_prof_shape_code S
      (beal_prof_shape_scale S r c (beal_prof_shape_vec S r x))`;;

(* map f on the carrier, for f between rings on idx *)
let beal_prof_shape_xmap = new_definition
 `beal_prof_shape_xmap (S:beal_shape) (r:(idx)ring) (f:idx->idx) (x:idx) =
    beal_prof_shape_code S
      (beal_prof_shape_map S f (beal_prof_shape_vec S r x))`;;

(* a unary map on the carriers *)
let beal_prof_shape_unary_xf = new_definition
 `beal_prof_shape_unary_xf (S:beal_shape) (S':beal_shape)
        (g:beal_shape_unary) (r:(idx)ring) (x:idx) =
    beal_prof_shape_code S'
      (beal_prof_shape_unary_f g r (beal_prof_shape_vec S r x))`;;

(* a bilinear map on the carriers *)
let beal_prof_shape_bilin_xf = new_definition
 `beal_prof_shape_bilin_xf (S:beal_shape) (S':beal_shape) (S'':beal_shape)
        (b:beal_shape_bilin) (r:(idx)ring) (x:idx) (y:idx) =
    beal_prof_shape_code S''
      (beal_prof_shape_bilin_f b r (beal_prof_shape_vec S r x)
                                   (beal_prof_shape_vec S' r y))`;;

(* ------------------------------------------------------------------------- *)
(* STRUCTURE: the laws of a shape, for every code.                           *)
(* ------------------------------------------------------------------------- *)

(* the prime of a shape is a prime *)
let BEAL_PROF_SHAPE_P = prove
 (`!S. prime (beal_prof_shape_p S)`,
  ASM_SMT_TAC[beal_shape_INDUCT; beal_prof_shape_p; PRIME_2]);;

let BEAL_PROF_SHAPE_POS = prove
 (`!S d. 0 < beal_prof_shape_w S d`,
  MATCH_MP_TAC beal_shape_INDUCT THEN ASM_SMT_TAC[beal_prof_shape_w; EXP_LT_0;
    PRIME_IMP_NZ]);;

(* the elements are the coordinate vectors *)
let BEAL_PROF_SHAPE_CARRIER = prove
 (`!S (r:C ring) x.
        x IN group_carrier (beal_prof_shape_group S r) <=>
        (!d. x d IN ring_carrier r) /\
        (!d. beal_prof_shape_dim S <= d ==> x d = ring_0 r)`,
  SIMP_TAC[beal_prof_shape_group; RING_ADDITIVE_GROUP; BEAL_WITT_CARRIER;
    BEAL_PROF_SHAPE_P]);;

(* the group of a shape is abelian *)
let BEAL_PROF_SHAPE_GROUP = prove
 (`!S (r:C ring). abelian_group (beal_prof_shape_group S r)`,
  REWRITE_TAC[beal_prof_shape_group; ABELIAN_RING_ADDITIVE_GROUP]);;

(* the element with given coordinates *)
let BEAL_PROF_SHAPE_MK = prove
 (`!S (r:C ring) f.
        (!d. d < beal_prof_shape_dim S ==> f d IN ring_carrier r)
        ==> beal_prof_shape_mk S r f IN
            group_carrier (beal_prof_shape_group S r) /\
            (!d. d < beal_prof_shape_dim S
                 ==> beal_prof_shape_mk S r f d = f d)`,
  ASM_SMT_TAC[BEAL_PROF_SHAPE_CARRIER; beal_prof_shape_mk; RING_0]);;

let BEAL_PROF_SHAPE_MK_COORD = prove
 (`!S (r:C ring) x.
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_mk S r x = x`,
  ASM_SMT_TAC[BEAL_PROF_SHAPE_CARRIER; beal_prof_shape_mk; FUN_EQ_THM]);;

(* map f is additive *)
let BEAL_PROF_SHAPE_MAP = prove
 (`!S (r:C ring) (r':E ring) f.
        ring_homomorphism (r,r') f
        ==> group_homomorphism
              (beal_prof_shape_group S r,beal_prof_shape_group S r')
              (beal_prof_shape_map S f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_prof_shape_group] THEN
  SUBGOAL_THEN `beal_prof_shape_map S (f:C->E) = beal_witt_map f`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_map; beal_witt_map];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_WITT_MAP; BEAL_PROF_SHAPE_P]);;

(* scale c is the product with the Teichmuller element, for every code *)
let BEAL_PROF_SHAPE_SCALE_TEICH = prove
 (`!S (r:C ring) c x.
        c IN ring_carrier r /\
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_scale S r c x =
            ring_mul (beal_witt (beal_prof_shape_p S)
                                (beal_prof_shape_dim S) r)
                     (beal_witt_teich r (beal_prof_shape_dim S) c) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_scale] THEN X_GEN_TAC `d:num` THEN
  MP_TAC(ISPECL
   [`beal_prof_shape_p S`; `beal_prof_shape_dim S`; `r:C ring`; `c:C`;
    `x:num->C`; `d:num`] BEAL_WITT_SLOT_TEICH_MUL) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_P; BEAL_WITT_CARRIER] THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_CASES_TAC `beal_prof_shape_dim S <= d` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`S:beal_shape`,`S:beal_shape`) THEN
  MATCH_MP_TAC beal_shape_INDUCT THEN
  SIMP_TAC[beal_prof_shape_w; beal_prof_shape_p; beal_prof_shape_dim;
    ARITH_RULE `~(1 <= d) <=> d = 0`; EXP]);;

(* scale c is additive *)
let BEAL_PROF_SHAPE_SCALE = prove
 (`!S (r:C ring) c.
        c IN ring_carrier r
        ==> group_homomorphism
              (beal_prof_shape_group S r,beal_prof_shape_group S r)
              (beal_prof_shape_scale S r c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `ring_mul (beal_witt (beal_prof_shape_p S) (beal_prof_shape_dim S)
                        (r:C ring))
             (beal_witt_teich r (beal_prof_shape_dim S) c)` THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_SCALE_TEICH; beal_prof_shape_group;
    GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
    BEAL_WITT_TEICH; BEAL_PROF_SHAPE_P; RING_MUL; RING_ADD_LDISTRIB]);;

(* the coordinates of map f x (for every function and vector) *)
let BEAL_PROF_SHAPE_COORD_MAP = prove
 (`!S (f:C->E) x d. beal_prof_shape_map S f x d = f (x d)`,
  REWRITE_TAC[beal_prof_shape_map]);;

(* the coordinates of scale c x (for every c and vector) *)
let BEAL_PROF_SHAPE_COORD_SCALE = prove
 (`!S (r:C ring) c x d.
        beal_prof_shape_scale S r c x d =
        ring_mul r (ring_pow r c (beal_prof_shape_w S d)) (x d)`,
  REWRITE_TAC[beal_prof_shape_scale]);;

(* the group of a shape over a finite ring is finite *)
let BEAL_PROF_SHAPE_FINITE = prove
 (`!S (r:C ring).
        FINITE (ring_carrier r)
        ==> FINITE (group_carrier (beal_prof_shape_group S r))`,
  SIMP_TAC[beal_prof_shape_group; RING_ADDITIVE_GROUP; BEAL_WITT_FINITE;
    BEAL_PROF_SHAPE_P]);;

(* ------------------------------------------------------------------------- *)
(* Extensionality, the zero, and the laws of scale.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PROF_SHAPE_EXT = prove
 (`!S (r:C ring) x y.
        x IN group_carrier (beal_prof_shape_group S r) /\
        y IN group_carrier (beal_prof_shape_group S r) /\
        (!d. d < beal_prof_shape_dim S ==> x d = y d)
        ==> x = y`,
  ASM_SMT_TAC[BEAL_PROF_SHAPE_CARRIER; FUN_EQ_THM]);;

let BEAL_PROF_SHAPE_COORD_ZERO = prove
 (`!S (r:C ring) d. group_id (beal_prof_shape_group S r) d = ring_0 r`,
  SIMP_TAC[beal_prof_shape_group; RING_ADDITIVE_GROUP; BEAL_WITT_SLOT_ZERO;
    BEAL_PROF_SHAPE_P]);;

let BEAL_PROF_SHAPE_SCALE_ONE_APPLY = prove
 (`!S (r:C ring) x.
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_scale S r (ring_1 r) x = x`,
  ASM_SMT_TAC[BEAL_PROF_SHAPE_CARRIER; FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_SCALE;
    RING_POW_ONE; RING_MUL_LID]);;

let BEAL_PROF_SHAPE_SCALE_MUL_APPLY = prove
 (`!S (r:C ring) a b x.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_scale S r (ring_mul r a b) x =
            beal_prof_shape_scale S r a (beal_prof_shape_scale S r b x)`,
  ASM_SMT_TAC[BEAL_PROF_SHAPE_CARRIER; FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_SCALE;
    RING_MUL_POW; RING_MUL_ASSOC; RING_POW]);;

let BEAL_PROF_SHAPE_MAP_SCALE = prove
 (`!S (r:C ring) (r':E ring) f a x.
        ring_homomorphism (r,r') f /\ a IN ring_carrier r /\
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_map S f (beal_prof_shape_scale S r a x) =
            beal_prof_shape_scale S r' (f a) (beal_prof_shape_map S f x)`,
  REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN ASM_SMT_TAC[FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_MAP;
    BEAL_PROF_SHAPE_COORD_SCALE; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The two families of codes unfolded.                                       *)
(* ------------------------------------------------------------------------- *)

(* Beal_shape_id: dimension 1, weight 1, one coordinate in the ring *)
let BEAL_PROF_SHAPE_ID = prove
 (`beal_prof_shape_dim Beal_shape_id = 1 /\
   (!d. beal_prof_shape_w Beal_shape_id d = 1) /\
   (!(r:C ring) x.
        x IN group_carrier (beal_prof_shape_group Beal_shape_id r) <=>
        x 0 IN ring_carrier r /\ (!d. ~(d = 0) ==> x d = ring_0 r))`,
  ASM_SMT_TAC[beal_prof_shape_dim; beal_prof_shape_w; BEAL_PROF_SHAPE_CARRIER;
    RING_0]);;

(* Beal_shape_id: the group is the additive group of the ring, in            *)
(* coordinate vectors of dimension 1                                         *)
let BEAL_PROF_SHAPE_ID_GROUP = prove
 (`!(r:C ring).
        group_isomorphisms
          (beal_prof_shape_group Beal_shape_id r,ring_additive_group r)
          ((\x. x 0),(\c d. if d = 0 then c else ring_0 r))`,
  ASM_SMT_TAC[GROUP_ISOMORPHISMS; BEAL_PROF_SHAPE_ID; RING_ADDITIVE_GROUP;
    beal_prof_shape_group; beal_prof_shape_p;
      GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
    BEAL_WITT_LENGTH_1; PRIME_2]);;

(* Beal_shape_witt p n for prime p: dimension, weights, group and map *)
let BEAL_PROF_SHAPE_WITT = prove
 (`!p n (r:C ring).
        prime p
        ==> beal_prof_shape_dim (Beal_shape_witt p n) = n /\
            (!d. beal_prof_shape_w (Beal_shape_witt p n) d = p EXP d) /\
            beal_prof_shape_group (Beal_shape_witt p n) r =
            ring_additive_group (beal_witt p n r) /\
            (!(f:C->E). beal_prof_shape_map (Beal_shape_witt p n) f =
                        beal_witt_map f)`,
  ASM_SMT_TAC[beal_prof_shape_dim; beal_prof_shape_w; beal_prof_shape_group;
    beal_prof_shape_p; FUN_EQ_THM; beal_prof_shape_map; beal_witt_map]);;

(* Beal_shape_witt p n: scale c is the product with the Teichmuller element *)
let BEAL_PROF_SHAPE_WITT_SCALE = prove
 (`!p n (r:C ring) c x.
        prime p /\ c IN ring_carrier r /\
        x IN ring_carrier (beal_witt p n r)
        ==> beal_prof_shape_scale (Beal_shape_witt p n) r c x =
            ring_mul (beal_witt p n r) (beal_witt_teich r n c) x`,
  ASM_SMT_TAC[FUN_EQ_THM; beal_prof_shape_scale; BEAL_WITT_SLOT_TEICH_MUL;
    beal_prof_shape_w]);;

(* ------------------------------------------------------------------------- *)
(* STRUCTURE: the laws of the unary and the bilinear maps.                   *)
(* ------------------------------------------------------------------------- *)

(* multiplication by a fixed element is additive *)
let BEAL_PROF_SHAPE_MUL_HOM = prove
 (`!(r:C ring) a.
        a IN ring_carrier r
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (ring_mul r a) /\
            group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (\x. ring_mul r x a)`,
  SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
           RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB]);;

let BEAL_PROF_SHAPE_MAP_WITT = prove
 (`!S (f:C->E). beal_prof_shape_map S f = beal_witt_map f`,
  REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_map; beal_witt_map]);;

(* a unary map is additive *)
let BEAL_PROF_SHAPE_UNARY_F = prove
 (`!m n S S' g (r:C ring).
        beal_prof_shape_unary m n S S' g
        ==> group_homomorphism
              (beal_prof_shape_group S r,beal_prof_shape_group S' r)
              (beal_prof_shape_unary_f g r)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC beal_shape_unary_INDUCT THEN
  REWRITE_TAC[beal_prof_shape_unary] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `beal_prof_shape_unary_f (Beal_shape_unary_final a0 a1) (r:C ring) =
      beal_witt_final r a1 o (\x. x 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_unary_f; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_additive_group (r:C ring)` THEN CONJ_TAC THENL
     [SMT_TAC[BEAL_PROF_SHAPE_ID_GROUP; group_isomorphisms]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; BEAL_WITT_FINAL];
    SUBGOAL_THEN
     `beal_prof_shape_unary_f (Beal_shape_unary_ghost a0 a1) (r:C ring) =
      (\c d. if d = 0 then c else ring_0 r) o beal_witt_ghost a0 r a1`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_unary_f; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_additive_group (r:C ring)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT] THEN
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_WITT_GHOST];
      SMT_TAC[BEAL_PROF_SHAPE_ID_GROUP; group_isomorphisms]];
    SUBGOAL_THEN
     `beal_prof_shape_unary_f (Beal_shape_unary_trunc a0 a1 a2) (r:C ring) =
      beal_witt_trunc r a1`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_unary_f]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_WITT_TRUNC]]);;

let BEAL_PROF_SHAPE_UNARY_MAP_F = prove
 (`!m n S S' g (r:C ring) (r':E ring) ph x.
        beal_prof_shape_unary m n S S' g /\
        ring_homomorphism (r,r') ph /\
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_map S' ph (beal_prof_shape_unary_f g r x) =
            beal_prof_shape_unary_f g r' (beal_prof_shape_map S ph x)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC beal_shape_unary_INDUCT THEN
  REWRITE_TAC[beal_prof_shape_unary; BEAL_PROF_SHAPE_CARRIER] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_prof_shape_unary_f; BEAL_PROF_SHAPE_MAP_WITT] THENL
   [ASM_SMT_TAC[BEAL_WITT_MAP_FINAL; BEAL_WITT_SLOT_MAP];
    ASM_SMT_TAC[BEAL_WITT_GHOST_MAP; beal_witt_map;
      RING_HOMOMORPHISM_0];
    ASM_SMT_TAC[BEAL_WITT_TRUNC_MAP]]);;

let BEAL_PROF_SHAPE_UNARY_F_SCALE = prove
 (`!m n S S' g (r:C ring) c x.
        beal_prof_shape_unary m n S S' g /\
        c IN ring_carrier r /\
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_unary_f g r
              (beal_prof_shape_scale S r (ring_pow r c m) x) =
            beal_prof_shape_scale S' r (ring_pow r c n)
              (beal_prof_shape_unary_f g r x)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC beal_shape_unary_INDUCT THEN
  REWRITE_TAC[beal_prof_shape_unary] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BEAL_PROF_SHAPE_CARRIER]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [REWRITE_TAC[beal_prof_shape_unary_f; beal_prof_shape_scale;
                FUN_EQ_THM; beal_witt_final; beal_prof_shape_w] THEN
    ASM_SMT_TAC[RING_POW_1; RING_POW; RING_MUL_RZERO];
    ASM_SMT_TAC[beal_prof_shape_unary_f; BEAL_PROF_SHAPE_WITT_SCALE;
      BEAL_WITT_CARRIER; RING_POW; beal_prof_shape_dim;
      BEAL_WITT_GHOST_TEICH_MUL; FUN_EQ_THM; beal_prof_shape_scale;
      beal_prof_shape_w; RING_POW_1; RING_MUL_RZERO];
    REWRITE_TAC[beal_prof_shape_unary_f; beal_prof_shape_scale;
                FUN_EQ_THM; beal_witt_trunc; beal_prof_shape_w] THEN
    ASM_SMT_TAC[RING_MUL_RZERO; RING_POW]]);;

(* a bilinear map is additive in each variable *)
let BEAL_PROF_SHAPE_BILIN_F = prove
 (`!S S' S'' b (r:C ring).
        beal_prof_shape_bilin S S' S'' b
        ==> (!x. x IN group_carrier (beal_prof_shape_group S r)
                 ==> group_homomorphism
                       (beal_prof_shape_group S' r,
                        beal_prof_shape_group S'' r)
                       (beal_prof_shape_bilin_f b r x)) /\
            (!y. y IN group_carrier (beal_prof_shape_group S' r)
                 ==> group_homomorphism
                       (beal_prof_shape_group S r,
                        beal_prof_shape_group S'' r)
                       (\x. beal_prof_shape_bilin_f b r x y))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC beal_shape_bilin_INDUCT THEN
  REWRITE_TAC[beal_prof_shape_bilin] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[BEAL_PROF_SHAPE_ID] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:num->C` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `beal_prof_shape_bilin_f Beal_shape_bilin_mul (r:C ring) x =
        (\c d. if d = 0 then c else ring_0 r) o ring_mul r (x 0) o
        (\y. y 0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_bilin_f; o_THM];
        ALL_TAC];
      X_GEN_TAC `y:num->C` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(\x. beal_prof_shape_bilin_f Beal_shape_bilin_mul (r:C ring) x y) =
        (\c d. if d = 0 then c else ring_0 r) o (\c. ring_mul r c (y 0)) o
        (\x. x 0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_bilin_f; o_THM];
        ALL_TAC]] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; BEAL_PROF_SHAPE_ID_GROUP;
      group_isomorphisms; BEAL_PROF_SHAPE_MUL_HOM];
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN
     `!x. beal_prof_shape_bilin_f (Beal_shape_bilin_witt_mul a0 a1)
                                  (r:C ring) x =
          ring_mul (beal_witt a0 a1 r) x`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_bilin_f]; ALL_TAC] THEN
    SIMP_TAC[BEAL_PROF_SHAPE_MUL_HOM]]);;

let BEAL_PROF_SHAPE_BILIN_MAP_F = prove
 (`!S S' S'' b (r:C ring) (r':E ring) ph x y.
        beal_prof_shape_bilin S S' S'' b /\
        ring_homomorphism (r,r') ph /\
        x IN group_carrier (beal_prof_shape_group S r) /\
        y IN group_carrier (beal_prof_shape_group S' r)
        ==> beal_prof_shape_map S'' ph (beal_prof_shape_bilin_f b r x y) =
            beal_prof_shape_bilin_f b r' (beal_prof_shape_map S ph x)
                                         (beal_prof_shape_map S' ph y)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC beal_shape_bilin_INDUCT THEN
  REWRITE_TAC[beal_prof_shape_bilin] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_SHAPE_CARRIER; beal_prof_shape_bilin_f;
     beal_prof_shape_map; FUN_EQ_THM; RING_HOMOMORPHISM_MUL;
     RING_HOMOMORPHISM_0];
    REWRITE_TAC[beal_prof_shape_bilin_f; BEAL_PROF_SHAPE_MAP_WITT] THEN
    ASM_SMT_TAC[BEAL_WITT_MAP; RING_HOMOMORPHISM_MUL; BEAL_PROF_SHAPE_WITT;
      RING_ADDITIVE_GROUP]]);;

let BEAL_PROF_SHAPE_BILIN_SCALE_L = prove
 (`!S S' S'' b (r:C ring) c x y.
        beal_prof_shape_bilin S S' S'' b /\
        c IN ring_carrier r /\
        x IN group_carrier (beal_prof_shape_group S r) /\
        y IN group_carrier (beal_prof_shape_group S' r)
        ==> beal_prof_shape_bilin_f b r (beal_prof_shape_scale S r c x) y =
            beal_prof_shape_scale S'' r c (beal_prof_shape_bilin_f b r x y)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC beal_shape_bilin_INDUCT THEN
  REWRITE_TAC[beal_prof_shape_bilin] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [BEAL_PROF_SHAPE_CARRIER])) THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[beal_prof_shape_bilin_f; beal_prof_shape_scale; FUN_EQ_THM] THEN
    ASM_SMT_TAC[RING_MUL_RZERO; RING_POW; RING_MUL_ASSOC];
    UNDISCH_TAC `(x:num->C) IN group_carrier (beal_prof_shape_group S r)` THEN
    UNDISCH_TAC
     `(y:num->C) IN group_carrier (beal_prof_shape_group S' r)` THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[beal_prof_shape_bilin_f; BEAL_PROF_SHAPE_WITT_SCALE; RING_MUL;
      RING_MUL_ASSOC; BEAL_WITT_TEICH]]);;

let BEAL_PROF_SHAPE_BILIN_SCALE_R = prove
 (`!S S' S'' b (r:C ring) c x y.
        beal_prof_shape_bilin S S' S'' b /\
        c IN ring_carrier r /\
        x IN group_carrier (beal_prof_shape_group S r) /\
        y IN group_carrier (beal_prof_shape_group S' r)
        ==> beal_prof_shape_bilin_f b r x (beal_prof_shape_scale S' r c y) =
            beal_prof_shape_scale S'' r c (beal_prof_shape_bilin_f b r x y)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC beal_shape_bilin_INDUCT THEN
  REWRITE_TAC[beal_prof_shape_bilin] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_SHAPE_CARRIER; beal_prof_shape_bilin_f;
     beal_prof_shape_scale; FUN_EQ_THM; beal_prof_shape_w; RING_MUL_RZERO;
     RING_POW_1; RING_MUL_ASSOC; RING_MUL_SYM];
    UNDISCH_TAC `(x:num->C) IN group_carrier (beal_prof_shape_group S r)` THEN
    UNDISCH_TAC
     `(y:num->C) IN group_carrier (beal_prof_shape_group S' r)` THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[beal_prof_shape_bilin_f; BEAL_PROF_SHAPE_WITT_SCALE; RING_MUL;
      BEAL_WITT_TEICH; RING_MUL_ASSOC; RING_MUL_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The particular maps.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Beal_shape_bilin_mul: a bilinear map on Beal_shape_id, the product *)
let BEAL_PROF_SHAPE_MUL = prove
 (`beal_prof_shape_bilin Beal_shape_id Beal_shape_id Beal_shape_id
     Beal_shape_bilin_mul /\
   (!(r:C ring) x y.
        beal_prof_shape_bilin_f Beal_shape_bilin_mul r x y 0 =
        ring_mul r (x 0) (y 0))`,
  REWRITE_TAC[beal_prof_shape_bilin; beal_prof_shape_bilin_f]);;

(* the typing of Beal_shape_unary_final p n *)
let BEAL_PROF_SHAPE_FINAL_OP = prove
 (`!p n. prime p
         ==> beal_prof_shape_unary (p EXP n) 1 Beal_shape_id
               (Beal_shape_witt p (n + 1)) (Beal_shape_unary_final p n)`,
  SIMP_TAC[beal_prof_shape_unary]);;

(* the typing of Beal_shape_unary_ghost p n *)
let BEAL_PROF_SHAPE_GHOST_OP = prove
 (`!p n. prime p
         ==> beal_prof_shape_unary 1 (p EXP n) (Beal_shape_witt p (n + 1))
               Beal_shape_id (Beal_shape_unary_ghost p n)`,
  SIMP_TAC[beal_prof_shape_unary]);;

(* the typing of Beal_shape_unary_trunc p m n for m <= n *)
let BEAL_PROF_SHAPE_TRUNC_OP = prove
 (`!p m n. prime p /\ m <= n
           ==> beal_prof_shape_unary 1 1 (Beal_shape_witt p n)
                 (Beal_shape_witt p m) (Beal_shape_unary_trunc p m n)`,
  SIMP_TAC[beal_prof_shape_unary]);;

(* the typing of Beal_shape_bilin_witt_mul p n *)
let BEAL_PROF_SHAPE_MUL_OP = prove
 (`!p n. prime p
         ==> beal_prof_shape_bilin (Beal_shape_witt p n)
               (Beal_shape_witt p n) (Beal_shape_witt p n)
               (Beal_shape_bilin_witt_mul p n)`,
  SIMP_TAC[beal_prof_shape_bilin]);;

let BEAL_PROF_SHAPE_REFLECTS_FINAL = prove
 (`!p n. prime p
         ==> beal_prof_shape_unary_reflects (:C) (p EXP n) 1 Beal_shape_id
               (Beal_shape_witt p (n + 1)) (Beal_shape_unary_final p n)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_prof_shape_unary_reflects; beal_prof_shape_dim;
                  beal_prof_shape_w; beal_prof_shape_unary_f] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `n:num` THEN
  SUBGOAL_THEN `i = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[beal_witt_final] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* STRUCTURE: the coding of the group of a shape for a ring on idx.          *)
(* ------------------------------------------------------------------------- *)

(* the coding is a bijection from the coordinate vectors onto the carrier *)
let BEAL_PROF_SHAPE_VEC_CODE = prove
 (`!S (r:(idx)ring) x.
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_code S x IN beal_prof_shape_x S r /\
            beal_prof_shape_vec S r (beal_prof_shape_code S x) = x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_prof_shape_x; FUN_IN_IMAGE] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN
  SPEC_TAC(`S:beal_shape`,`S:beal_shape`) THEN
  MATCH_MP_TAC beal_shape_INDUCT THEN
  REWRITE_TAC[beal_prof_shape_dim; beal_prof_shape_code;
              beal_prof_shape_vec] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT]);;

let BEAL_PROF_SHAPE_CODE_VEC = prove
 (`!S (r:(idx)ring) c.
        c IN beal_prof_shape_x S r
        ==> beal_prof_shape_vec S r c IN
            group_carrier (beal_prof_shape_group S r) /\
            beal_prof_shape_code S (beal_prof_shape_vec S r c) = c`,
  ASM_SIMP_TAC[beal_prof_shape_x; FORALL_IN_IMAGE; BEAL_PROF_SHAPE_VEC_CODE]);;

(* the coordinates of a code in the carrier are in the ring *)
let BEAL_PROF_SHAPE_VEC_IN_CARRIER = prove
 (`!S (r:(idx)ring) c d.
        c IN beal_prof_shape_x S r
        ==> beal_prof_shape_vec S r c d IN ring_carrier r`,
  SMT_TAC[BEAL_PROF_SHAPE_CODE_VEC; BEAL_PROF_SHAPE_CARRIER]);;

(* the transport of a group along a map that is injective on the carrier *)
let BEAL_PROF_SHAPE_TRANSPORT = prove
 (`!(f:A->B) G.
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
               ==> x = y)
        ==> ?G'. group_isomorphism (G,G') f`,
  MATCH_ACCEPT_TAC BEAL_IX_GROUP_TRANSPORT);;

(* the coding is an isomorphism onto the group of the carrier *)
let BEAL_PROF_SHAPE_CODE_ISOMORPHISM = prove
 (`!S (r:(idx)ring).
        group_isomorphism
          (beal_prof_shape_group S r,beal_prof_shape_xgroup S r)
          (beal_prof_shape_code S)`,
  MATCH_MP_TAC beal_shape_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[beal_prof_shape_xgroup] THEN
    SUBGOAL_THEN `beal_prof_shape_code Beal_shape_id = (\x:num->idx. x 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_prof_shape_code]; ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM; BEAL_PROF_SHAPE_ID_GROUP];
    REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_prof_shape_xgroup;
      BEAL_PROF_SHAPE_TRANSPORT; BEAL_PROF_SHAPE_VEC_CODE]]);;

(* the group of the carrier: the coding is an isomorphism of groups *)
let BEAL_PROF_SHAPE_XGROUP = prove
 (`!S (r:(idx)ring).
        group_carrier (beal_prof_shape_xgroup S r) = beal_prof_shape_x S r /\
        abelian_group (beal_prof_shape_xgroup S r) /\
        group_isomorphisms
          (beal_prof_shape_group S r,beal_prof_shape_xgroup S r)
          (beal_prof_shape_code S,beal_prof_shape_vec S r)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PROF_SHAPE_CODE_ISOMORPHISM) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_prof_shape_x];
    ASM_SMT_TAC[ISOMORPHIC_GROUP_ABELIANNESS; GROUP_ISOMORPHISM_IMP_ISOMORPHIC;
      BEAL_PROF_SHAPE_GROUP];
    ASM_SIMP_TAC[GROUP_ISOMORPHISMS; BEAL_PROF_SHAPE_VEC_CODE; BEAL_PROF_SHAPE_CODE_VEC]]);;

(* the carrier is finite for a finite ring; it is not empty *)
let BEAL_PROF_SHAPE_X_FINITE = prove
 (`!S (r:(idx)ring).
        FINITE (ring_carrier r) ==> FINITE (beal_prof_shape_x S r)`,
  SIMP_TAC[beal_prof_shape_x; FINITE_IMAGE; BEAL_PROF_SHAPE_FINITE]);;

let BEAL_PROF_SHAPE_X_NONEMPTY = prove
 (`!S (r:(idx)ring). ~(beal_prof_shape_x S r = {})`,
  REWRITE_TAC[beal_prof_shape_x; IMAGE_EQ_EMPTY; GROUP_CARRIER_NONEMPTY]);;

(* Beal_shape_id: the carrier and its group are those of the ring *)
let BEAL_PROF_SHAPE_ID_X = prove
 (`!(r:(idx)ring).
        beal_prof_shape_x Beal_shape_id r = ring_carrier r /\
        beal_prof_shape_xgroup Beal_shape_id r = ring_additive_group r /\
        (!x. beal_prof_shape_code Beal_shape_id x = x 0) /\
        (!c. beal_prof_shape_vec Beal_shape_id r c 0 = c)`,
  GEN_TAC THEN
  REWRITE_TAC[beal_prof_shape_xgroup; beal_prof_shape_code; beal_prof_shape_vec;
    beal_prof_shape_x; EXTENSION; IN_IMAGE; BEAL_PROF_SHAPE_ID] THEN
  X_GEN_TAC `c:idx` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    EXISTS_TAC `\d:num. if d = 0 then c:idx else ring_0 r` THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The operations on the carriers.                                           *)
(* ------------------------------------------------------------------------- *)

(* a homomorphism of the groups of coordinate vectors on the carriers *)
let BEAL_PROF_SHAPE_XCONJ = prove
 (`!S S' (r:(idx)ring) (r':(idx)ring) h.
        group_homomorphism
          (beal_prof_shape_group S r,beal_prof_shape_group S' r') h
        ==> group_homomorphism
              (beal_prof_shape_xgroup S r,beal_prof_shape_xgroup S' r')
              (\x. beal_prof_shape_code S' (h (beal_prof_shape_vec S r x))) /\
            (!x. x IN beal_prof_shape_x S r
                 ==> beal_prof_shape_vec S' r'
                       (beal_prof_shape_code S'
                          (h (beal_prof_shape_vec S r x))) =
                     h (beal_prof_shape_vec S r x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x. beal_prof_shape_code S' (h (beal_prof_shape_vec S r x))) =
      beal_prof_shape_code S' o (h:(num->idx)->(num->idx)) o
      beal_prof_shape_vec S (r:(idx)ring)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[group_isomorphisms; BEAL_PROF_SHAPE_XGROUP;
      GROUP_HOMOMORPHISM_COMPOSE];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(h:(num->idx)->(num->idx)) (beal_prof_shape_vec S r x) IN
      group_carrier (beal_prof_shape_group S' (r':(idx)ring))`
     (fun th -> SIMP_TAC[th; BEAL_PROF_SHAPE_VEC_CODE]) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; BEAL_PROF_SHAPE_CODE_VEC]]);;

(* scale c is additive on the carrier *)
let BEAL_PROF_SHAPE_XSCALE = prove
 (`!S (r:(idx)ring) c.
        c IN ring_carrier r
        ==> group_homomorphism
              (beal_prof_shape_xgroup S r,beal_prof_shape_xgroup S r)
              (beal_prof_shape_xscale S r c) /\
            (!x. x IN beal_prof_shape_x S r
                 ==> beal_prof_shape_vec S r (beal_prof_shape_xscale S r c x) =
                     beal_prof_shape_scale S r c (beal_prof_shape_vec S r x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `S:beal_shape`; `r:(idx)ring`; `r:(idx)ring`;
    `beal_prof_shape_scale S (r:(idx)ring) c`] BEAL_PROF_SHAPE_XCONJ) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_SCALE; GSYM beal_prof_shape_xscale; ETA_AX]);;

(* a unary map is additive on the carriers *)
let BEAL_PROF_SHAPE_UNARY_XF = prove
 (`!m n S S' g (r:(idx)ring).
        beal_prof_shape_unary m n S S' g
        ==> group_homomorphism
              (beal_prof_shape_xgroup S r,beal_prof_shape_xgroup S' r)
              (beal_prof_shape_unary_xf S S' g r) /\
            (!x. x IN beal_prof_shape_x S r
                 ==> beal_prof_shape_vec S' r
                       (beal_prof_shape_unary_xf S S' g r x) =
                     beal_prof_shape_unary_f g r (beal_prof_shape_vec S r x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `S':beal_shape`; `r:(idx)ring`; `r:(idx)ring`;
    `beal_prof_shape_unary_f g (r:(idx)ring)`] BEAL_PROF_SHAPE_XCONJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_SHAPE_UNARY_F];
    REWRITE_TAC[GSYM beal_prof_shape_unary_xf; ETA_AX]]);;

(* a bilinear map is additive in each variable on the carriers *)
let BEAL_PROF_SHAPE_BILIN_XF = prove
 (`!S S' S'' b (r:(idx)ring).
        beal_prof_shape_bilin S S' S'' b
        ==> (!x. x IN beal_prof_shape_x S r
                 ==> group_homomorphism
                       (beal_prof_shape_xgroup S' r,
                        beal_prof_shape_xgroup S'' r)
                       (beal_prof_shape_bilin_xf S S' S'' b r x)) /\
            (!y. y IN beal_prof_shape_x S' r
                 ==> group_homomorphism
                       (beal_prof_shape_xgroup S r,
                        beal_prof_shape_xgroup S'' r)
                       (\x. beal_prof_shape_bilin_xf S S' S'' b r x y)) /\
            (!x y. x IN beal_prof_shape_x S r /\ y IN beal_prof_shape_x S' r
                   ==> beal_prof_shape_vec S'' r
                         (beal_prof_shape_bilin_xf S S' S'' b r x y) =
                       beal_prof_shape_bilin_f b r
                         (beal_prof_shape_vec S r x)
                         (beal_prof_shape_vec S' r y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o ISPEC `r:(idx)ring` o
    MATCH_MP BEAL_PROF_SHAPE_BILIN_F) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`S':beal_shape`; `S'':beal_shape`; `r:(idx)ring`; `r:(idx)ring`;
      `beal_prof_shape_bilin_f b (r:(idx)ring) (beal_prof_shape_vec S r x)`]
     BEAL_PROF_SHAPE_XCONJ) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_CODE_VEC; GSYM beal_prof_shape_bilin_xf;
      ETA_AX];
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_XCONJ; BEAL_PROF_SHAPE_CODE_VEC;
      beal_prof_shape_bilin_xf];
    ASM_SMT_TAC[BEAL_PROF_SHAPE_XCONJ; BEAL_PROF_SHAPE_CODE_VEC;
      beal_prof_shape_bilin_xf]]);;

(* the value of a bilinear map on the carriers lies in the carrier *)
let BEAL_PROF_SHAPE_BILIN_XF_IN = prove
 (`!S S' S'' b (r:(idx)ring) x y.
        beal_prof_shape_bilin S S' S'' b /\
        x IN beal_prof_shape_x S r /\ y IN beal_prof_shape_x S' r
        ==> beal_prof_shape_bilin_xf S S' S'' b r x y IN
            beal_prof_shape_x S'' r`,
  SMT_TAC[BEAL_PROF_SHAPE_BILIN_XF; GROUP_HOMOMORPHISM_IN_CARRIER;
    BEAL_PROF_SHAPE_XGROUP]);;

(* Beal_shape_id: on the carrier scale and Beal_shape_bilin_mul are the      *)
(* product of the ring and map f is f                                        *)
let BEAL_PROF_SHAPE_ID_XOPS = prove
 (`!(r:(idx)ring).
        (!c x. beal_prof_shape_xscale Beal_shape_id r c x =
               ring_mul r (ring_pow r c 1) x) /\
        (!f x. beal_prof_shape_xmap Beal_shape_id r f x = f x) /\
        (!x y. beal_prof_shape_bilin_xf Beal_shape_id Beal_shape_id
                 Beal_shape_id Beal_shape_bilin_mul r x y =
               ring_mul r x y)`,
  REWRITE_TAC[beal_prof_shape_xscale; beal_prof_shape_xmap;
              beal_prof_shape_bilin_xf; beal_prof_shape_code;
              beal_prof_shape_vec; beal_prof_shape_scale;
              beal_prof_shape_map; beal_prof_shape_bilin_f;
              beal_prof_shape_w]);;

(* ------------------------------------------------------------------------- *)
(* The Witt facts on the codes of the carriers of the truncated Witt shapes. *)
(* ------------------------------------------------------------------------- *)

(* The Witt facts of Beal/beal_lib_witt.ml carried to the codes of the       *)
(* carriers (the forms in which BEAL_PC_PROBE_PUSH_EQ_OF_EXACT and           *)
(* BEAL_PC_WORLD_HAS_PUSH want them). The truncation from length n + 1 to    *)
(* length n is onto (BEAL_WITT_TRUNC_SURJECTIVE).                            *)
let BEAL_LM_H_FROBENIUS_TRUNC_SURJ = prove
 (`!p (n:num) (r:(idx)ring) c.
     prime p /\ c IN beal_prof_shape_x (Beal_shape_witt p n) r
     ==> ?b. b IN beal_prof_shape_x (Beal_shape_witt p (n + 1)) r /\
             beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1))
               (Beal_shape_witt p n) (Beal_shape_unary_trunc p n (n + 1)) r b = c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
  MP_TAC(ISPECL [`p:num`; `n + 1`; `n:num`; `r:(idx)ring`]
    BEAL_WITT_TRUNC_SURJECTIVE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n:num) <= n + 1`] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC
    `beal_prof_shape_vec (Beal_shape_witt p n) (r:(idx)ring) c`) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "beal_prof_shape_group")) (concl th))) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_prof_shape_code (Beal_shape_witt p (n + 1)) (w:num->idx)` THEN
  MP_TAC(ISPECL [`Beal_shape_witt p (n + 1)`; `r:(idx)ring`; `w:num->idx`]
    BEAL_PROF_SHAPE_VEC_CODE) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP] THEN ASM_SMT_TAC[beal_prof_shape_unary_xf;
    beal_prof_shape_unary_f]);;

(* Exactness at the truncation (BEAL_WITT_EXACT_FINAL): a code of length     *)
(* n + 1 is truncated to the neutral element exactly when it is the final    *)
(* coordinate of an element of the ring.                                     *)
let BEAL_LM_H_FROBENIUS_EXACT = prove
 (`!p (n:num) (r:(idx)ring) b.
     prime p /\ b IN beal_prof_shape_x (Beal_shape_witt p (n + 1)) r
     ==> (beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1))
            (Beal_shape_witt p n) (Beal_shape_unary_trunc p n (n + 1)) r b =
          group_id (beal_prof_shape_xgroup (Beal_shape_witt p n) r) <=>
          ?c. c IN ring_carrier r /\
              beal_prof_shape_unary_xf Beal_shape_id (Beal_shape_witt p (n + 1))
                (Beal_shape_unary_final p n) r c = b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
  ABBREV_TAC
   `vb = beal_prof_shape_vec (Beal_shape_witt p (n + 1)) (r:(idx)ring) b` THEN
  SUBGOAL_THEN `(vb:num->idx) IN ring_carrier (beal_witt p (n + 1) r)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "beal_prof_shape_group")) (concl th))) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id (beal_prof_shape_xgroup (Beal_shape_witt p n) (r:(idx)ring)) =
    beal_prof_shape_code (Beal_shape_witt p n) (ring_0 (beal_witt p n r))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`Beal_shape_witt p n`; `r:(idx)ring`] BEAL_PROF_SHAPE_XGROUP) THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism] THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_witt_trunc (r:(idx)ring) n vb IN ring_carrier (beal_witt p n r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `n + 1`; `n:num`; `r:(idx)ring`] BEAL_WITT_TRUNC) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(n:num) <= n + 1`; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_prof_shape_unary_xf; beal_prof_shape_unary_f;
                  BEAL_PROF_SHAPE_ID_X] THEN
  SUBGOAL_THEN
   `!(m:num) x y. x IN ring_carrier (beal_witt p m (r:(idx)ring)) /\
            y IN ring_carrier (beal_witt p m r)
            ==> (beal_prof_shape_code (Beal_shape_witt p m) x =
                 beal_prof_shape_code (Beal_shape_witt p m) y <=> x = y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `beal_prof_shape_vec (Beal_shape_witt p m) (r:(idx)ring)`) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_VEC_CODE; BEAL_PROF_SHAPE_WITT;
      RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_0] THEN
  ASM_SIMP_TAC[BEAL_WITT_EXACT_FINAL] THEN
  ASM_SMT_TAC[BEAL_WITT_FINAL_IN_CARRIER]);;

(* Truncations compose (BEAL_WITT_TRUNC_TRUNC), on the codes. *)
let BEAL_LM_H_FROBENIUS_TRUNC_TRUNC = prove
 (`!p (m:num) (n:num) (r:(idx)ring) y.
     prime p /\ m <= n /\ y IN beal_prof_shape_x (Beal_shape_witt p (n + 1)) r
     ==> beal_prof_shape_unary_xf (Beal_shape_witt p n) (Beal_shape_witt p m)
           (Beal_shape_unary_trunc p m n) r
           (beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1))
              (Beal_shape_witt p n) (Beal_shape_unary_trunc p n (n + 1)) r y) =
         beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1)) (Beal_shape_witt p m)
           (Beal_shape_unary_trunc p m (n + 1)) r y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_prof_shape_unary_xf; beal_prof_shape_unary_f] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
  ABBREV_TAC
   `vy = beal_prof_shape_vec (Beal_shape_witt p (n + 1)) (r:(idx)ring) y` THEN
  SUBGOAL_THEN
   `beal_witt_trunc (r:(idx)ring) n vy IN ring_carrier (beal_witt p n r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `n + 1`; `n:num`; `r:(idx)ring`] BEAL_WITT_TRUNC) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(n:num) <= n + 1`; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `vy:num->idx` o CONJUNCT1) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "beal_prof_shape_group")) (concl th))) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Beal_shape_witt p n`; `r:(idx)ring`;
                 `beal_witt_trunc (r:(idx)ring) n vy`]
    BEAL_PROF_SHAPE_VEC_CODE) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[BEAL_WITT_TRUNC_TRUNC]);;

(* The truncation to the same length is the identity on the carrier          *)
(* (BEAL_WITT_TRUNC_ID).                                                     *)
let BEAL_LM_H_FROBENIUS_TRUNC_ID = prove
 (`!p (m:num) (r:(idx)ring) x.
     prime p /\ x IN beal_prof_shape_x (Beal_shape_witt p m) r
     ==> beal_prof_shape_unary_xf (Beal_shape_witt p m) (Beal_shape_witt p m)
           (Beal_shape_unary_trunc p m m) r x = x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_prof_shape_unary_xf; beal_prof_shape_unary_f] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
  MP_TAC(ISPECL [`p:num`; `m:num`; `r:(idx)ring`;
                 `beal_prof_shape_vec (Beal_shape_witt p m) (r:(idx)ring) x`]
    BEAL_WITT_TRUNC_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "beal_prof_shape_group")) (concl th))) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

type_invention_error := false;;
