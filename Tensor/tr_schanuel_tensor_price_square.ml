(* ========================================================================= *)
(* Non-tree wire metrics and the plane price. On four sites                  *)
(* at the corners of a 3 by 4 rectangle (diagonals of length 5), if every    *)
(* rational price had a tree metric the crossing (the two diagonal wires)    *)
(* would be asymptotically bought from the two pairs of sides; in mask       *)
(* normal form the dual tickets of the purchase consist of short integral    *)
(* tensors of small planar price, which span a space whose short dual        *)
(* separator (the mesh separator) contradicts the robust Euclidean price of  *)
(* the crossing. Hence some rational price is non-tree, its wire metric      *)
(* realizes the plane (TR_SCHANUEL_CUBE_GEODESIC_PLANE), and the plane price *)
(* extends to every field of characteristic 0. With the laws proved in the   *)
(* other files this gives the price laws. The three theorems of this story,  *)
(* TR_SCHANUEL_TENSOR_PRICE_SQUARE_FAR, _SQUARE_NON_TREE and                 *)
(* TR_SCHANUEL_TENSOR_PRICE_PLANE, are proved in                             *)
(* Tensor/rh_price_tensor_height.ml, behind the robust price                 *)
(* RH_PRICE_HEIGHT_TENSOR_ROBUST that the first of them cites. This file     *)
(* has the definitions and the lemmas of their proofs.                       *)
(*                                                                           *)
(*   tr_schanuel_tensor_price_square_s, _put, _bridge, _side1, _side2,       *)
(*   _diagonal, _cross, _stock            the square: sites, placement,      *)
(*                                        sides and diagonals                *)
(*   tr_schanuel_tensor_price_square_cheap b r, _safe f a b x,               *)
(*   _safe_at f m x, _alphabet            safe objects: integral, tiny and   *)
(*                                        cheap after placement              *)
(*   tr_schanuel_tensor_price_square_layout, _y, _yn n, _good_space n V,     *)
(*   _gap n V                             the crossing target and the dual   *)
(*                                        separator                          *)
(*                                                                           *)
(* Encoding (the files Tensor/tr_schanuel_tensor_price_*.ml below this one;  *)
(* Tensor/tr_tensor_robust_spec.ml, Tensor/tr_tensor_dual_separation.ml,     *)
(* Tensor/tr_tensor_price_width.ml, Library/fieldtheory.ml).                 *)
(* - The four sites are the site set tr_schanuel_tensor_price_square_s =     *)
(*   the numbers 0, 1, 2, 3 in the site type num; a rational price is a      *)
(*   price on the sites num over rational_field (a real ring), and           *)
(*   statements about all sites of the square are stated on this site set    *)
(*   (prices on num restrict to it). The embedding of rational_field into    *)
(*   the complex numbers is Cx; the alphabets of the wires are ixnums 2;     *)
(*   the plane is real^2 with dist.                                          *)
(* - The format of the n-th power is ixpow of the format of the diagonal;    *)
(*   integer tensors are idx->int (casts real_of_int, Cx); a complex         *)
(*   subspace of tensors on that format is a set V with                      *)
(*   tr_tensor_dual_subspace.                                                *)
(* - The mesh separator is TR_TENSOR_DUAL_MESH_SEPARATE of                   *)
(*   Tensor/tr_tensor_dual_separation.ml, cited by                           *)
(*   TR_SCHANUEL_TENSOR_PRICE_SQUARE_NEEDLE.                                 *)
(* - TR_SCHANUEL_TENSOR_PRICE_PLANE: a field of characteristic 0 is field k  *)
(*   with ring_char k = 0.                                                   *)
(* Auxiliary lemmas: TR_SCHANUEL_TENSOR_PRICE_SQUARE_HOM_CX (Cx is a ring    *)
(* homomorphism from rational_field to complex_ring), _SQUARE_RAT_EMBED (a   *)
(* field of characteristic 0 receives a ring homomorphism from               *)
(* rational_field), _SQUARE_SHORT_RAT (short entries over rational_field     *)
(* are integers of absolute value at most 2 rpow c), _SQUARE_SAFE_INTRO (a   *)
(* cheap raw tensor with short entries has a safe object),                   *)
(* _SQUARE_SAFE_AT_MUL, _SQUARE_SAFE_AT_ONE,                                 *)
(* _SQUARE_SAFE_AT_POW (products, the unit and powers of safe objects),      *)
(* _SQUARE_CARD_I (the format of the n-th power has 2 EXP (4 * n)            *)
(* elements), _SQUARE_YNC, _SQUARE_YNQ (the casts of the integer tensor      *)
(* tr_schanuel_tensor_price_square_yn n are the n-th power of                *)
(* tr_schanuel_tensor_price_square_y and the values of the n-th power of     *)
(* the diagonal), _SQUARE_SPAN_SUBSPACE (the span of a finite family is a    *)
(* tr_tensor_dual_subspace), _SQUARE_GEOMETRY                                *)
(* (tr_schanuel_cube_geodesic_geometry over rational_field at the plane).    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 64 of the 65 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/finite_fields.ml";;
needs "Tensor/tr_tensor_robust_spec.ml";;
needs "Tensor/tr_tensor_dual_separation.ml";;
needs "Tensor/tr_tensor_price_width.ml";;
needs "Tensor/tr_schanuel_cube_geodesic.ml";;
needs "Tensor/tr_schanuel_tensor_price_extension.ml";;
needs "Tensor/tr_schanuel_tensor_price_mask.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The square: sites, placement, sides and diagonals.                        *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_square_s = new_definition
 `tr_schanuel_tensor_price_square_s = {0,1,2,3}`;;

let tr_schanuel_tensor_price_square_put = new_definition
 `tr_schanuel_tensor_price_square_put (i:num) =
    if i = 0 then vector[&0;&0]:real^2
    else if i = 1 then vector[&3;&0]
    else if i = 2 then vector[&3;&4]
    else vector[&0;&4]`;;

let tr_schanuel_tensor_price_square_bridge = new_definition
 `tr_schanuel_tensor_price_square_bridge (a:num) (b:num) =
    tr_schanuel_tensor_price_raw_obj rational_field
      (tr_schanuel_tensor_price_raw_edge rational_field a b (ixnums 2))`;;

let tr_schanuel_tensor_price_square_side1 = new_definition
 `tr_schanuel_tensor_price_square_side1 =
    tr_schanuel_tensor_price_obj_mul rational_field
      (tr_schanuel_tensor_price_square_bridge 0 1)
      (tr_schanuel_tensor_price_square_bridge 2 3)`;;

let tr_schanuel_tensor_price_square_side2 = new_definition
 `tr_schanuel_tensor_price_square_side2 =
    tr_schanuel_tensor_price_obj_mul rational_field
      (tr_schanuel_tensor_price_square_bridge 0 3)
      (tr_schanuel_tensor_price_square_bridge 2 1)`;;

let tr_schanuel_tensor_price_square_diagonal = new_definition
 `tr_schanuel_tensor_price_square_diagonal =
    tr_schanuel_tensor_price_raw_prod rational_field
      (tr_schanuel_tensor_price_raw_edge rational_field (0:num) 2 (ixnums 2))
      (tr_schanuel_tensor_price_raw_edge rational_field (1:num) 3 (ixnums 2))`;;

let tr_schanuel_tensor_price_square_cross = new_definition
 `tr_schanuel_tensor_price_square_cross =
    tr_schanuel_tensor_price_raw_obj rational_field
      tr_schanuel_tensor_price_square_diagonal`;;

let tr_schanuel_tensor_price_square_stock = new_definition
 `tr_schanuel_tensor_price_square_stock =
    {tr_schanuel_tensor_price_square_side1,
     tr_schanuel_tensor_price_square_side2}`;;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_DISTDATA = prove
 (`dist(tr_schanuel_tensor_price_square_put 0,
        tr_schanuel_tensor_price_square_put 1) = &3 /\
   dist(tr_schanuel_tensor_price_square_put 2,
        tr_schanuel_tensor_price_square_put 3) = &3 /\
   dist(tr_schanuel_tensor_price_square_put 0,
        tr_schanuel_tensor_price_square_put 3) = &4 /\
   dist(tr_schanuel_tensor_price_square_put 2,
        tr_schanuel_tensor_price_square_put 1) = &4 /\
   dist(tr_schanuel_tensor_price_square_put 0,
        tr_schanuel_tensor_price_square_put 2) = &5 /\
   dist(tr_schanuel_tensor_price_square_put 1,
        tr_schanuel_tensor_price_square_put 3) = &5`,
  REWRITE_TAC[tr_schanuel_tensor_price_square_put; ARITH_EQ; dist; vector_norm; DOT_2;
    VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_SMT_TAC[SQRT_UNIQUE]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_BRIDGE_NE = prove
 (`!a b. tr_schanuel_tensor_price_square_bridge a b IN
         tr_schanuel_tensor_price_obj rational_field /\
         ~(tr_schanuel_tensor_price_square_bridge a b =
           tr_schanuel_tensor_price_obj_zero rational_field)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_square_bridge; TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE; FIELD_RATIONAL_FIELD;
    TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_PAIR_NE = prove
 (`!a b c d.
        tr_schanuel_tensor_price_obj_mul rational_field
          (tr_schanuel_tensor_price_square_bridge a b)
          (tr_schanuel_tensor_price_square_bridge c d) IN
        tr_schanuel_tensor_price_obj rational_field /\
        ~(tr_schanuel_tensor_price_obj_mul rational_field
            (tr_schanuel_tensor_price_square_bridge a b)
            (tr_schanuel_tensor_price_square_bridge c d) =
          tr_schanuel_tensor_price_obj_zero rational_field)`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_SQUARE_BRIDGE_NE;
           TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; FIELD_RATIONAL_FIELD]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_LIVE = prove
 (`tr_schanuel_tensor_price_square_stock SUBSET
   tr_schanuel_tensor_price_obj rational_field /\
   tr_schanuel_tensor_price_live rational_field
     tr_schanuel_tensor_price_square_stock`,
  REWRITE_TAC[tr_schanuel_tensor_price_square_stock;
              tr_schanuel_tensor_price_live;
              tr_schanuel_tensor_price_square_side1;
              tr_schanuel_tensor_price_square_side2;
              INSERT_SUBSET; EMPTY_SUBSET; EXISTS_IN_INSERT;
              TR_SCHANUEL_TENSOR_PRICE_SQUARE_PAIR_NE]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_CROSS_EQ = prove
 (`tr_schanuel_tensor_price_square_cross =
   tr_schanuel_tensor_price_obj_mul rational_field
     (tr_schanuel_tensor_price_square_bridge 0 2)
     (tr_schanuel_tensor_price_square_bridge 1 3) /\
   tr_schanuel_tensor_price_raw rational_field
     tr_schanuel_tensor_price_square_diagonal /\
   tr_schanuel_tensor_price_square_cross IN
   tr_schanuel_tensor_price_obj rational_field`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_square_cross; tr_schanuel_tensor_price_square_diagonal;
    tr_schanuel_tensor_price_square_bridge; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_PRICE_PAIR = prove
 (`!p a b c d.
        tr_schanuel_tensor_price_is_price rational_field p
        ==> p (tr_schanuel_tensor_price_obj_mul rational_field
                 (tr_schanuel_tensor_price_square_bridge a b)
                 (tr_schanuel_tensor_price_square_bridge c d)) =
            tr_schanuel_tensor_price_price_d rational_field p a b +
            tr_schanuel_tensor_price_price_d rational_field p c d`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_d; tr_schanuel_tensor_price_square_bridge;
              TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL; TR_SCHANUEL_TENSOR_PRICE_SQUARE_BRIDGE_NE]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_BUY = prove
 (`(!p. tr_schanuel_tensor_price_is_price rational_field p
        ==> ~tr_tensor_wire_geometry_non_tree tr_schanuel_tensor_price_square_s
               (tr_schanuel_tensor_price_price_d rational_field p))
   ==> tr_schanuel_tensor_price_asymptotic_span rational_field
         tr_schanuel_tensor_price_square_cross
         tr_schanuel_tensor_price_square_stock`,
  DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD;
              TR_SCHANUEL_TENSOR_PRICE_SQUARE_CROSS_EQ;
              TR_SCHANUEL_TENSOR_PRICE_SQUARE_LIVE] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_square_stock; FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  X_GEN_TAC `p:(num)layout#(idx->real)->real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(num)layout#(idx->real)->real`) THEN
  ASM_REWRITE_TAC[tr_tensor_wire_geometry_non_tree; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `2`; `1`; `3`]) THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_square_s; ARITH_EQ;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_PRICE_PAIR; tr_schanuel_tensor_price_square_stock;
    tr_schanuel_tensor_price_square_side1; tr_schanuel_tensor_price_square_side2]);;

(* ------------------------------------------------------------------------- *)
(* Safe objects: integral, tiny and cheap after placement.                   *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_square_cheap = new_definition
 `tr_schanuel_tensor_price_square_cheap b (r:(num)layout#(idx->real)) <=>
    tr_tensor_tp dist
      (tr_tensor_layout_map (FST r) tr_schanuel_tensor_price_square_put)
      (\i. Cx(SND r i)) b`;;

let tr_schanuel_tensor_price_square_safe = new_definition
 `tr_schanuel_tensor_price_square_safe f a b (x:(num)layout#(idx->real)) <=>
    !r. tr_schanuel_tensor_price_raw rational_field r /\
        tr_schanuel_tensor_price_raw_obj rational_field r = x
        ==> (!i. i IN tr_tensor_layout_fmt (FST r)
                 ==> tr_schanuel_tensor_price_short_entry rational_field
                       (a - f * tr_tensor_bits (tr_tensor_layout_fmt (FST r)))
                       (SND r i)) /\
            tr_schanuel_tensor_price_square_cheap b r`;;

let tr_schanuel_tensor_price_square_safe_at = new_definition
 `tr_schanuel_tensor_price_square_safe_at f (m:num) x <=>
    tr_schanuel_tensor_price_square_safe f (&4 * &m) (&8 * &m) x`;;

let tr_schanuel_tensor_price_square_alphabet = new_definition
 `tr_schanuel_tensor_price_square_alphabet =
    {p:num#((num)layout#(idx->real)) |
       SND p IN tr_schanuel_tensor_price_obj rational_field /\
       tr_schanuel_tensor_price_square_safe_at (&0) (FST p) (SND p)}`;;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_HOM_CX = prove
 (`ring_homomorphism (rational_field,complex_ring) Cx`,
  REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES; COMPLEX_RING_CLAUSES;
              SUBSET_UNIV; CX_ADD; CX_MUL; CX_NEG]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_CHEAP_RES = prove
 (`!b r s.
        tr_schanuel_tensor_price_raw rational_field r /\
        tr_schanuel_tensor_price_raw rational_field s /\
        tr_schanuel_tensor_price_square_cheap b r /\
        tr_schanuel_tensor_price_obj_res rational_field
          (tr_schanuel_tensor_price_raw_obj rational_field r)
          (tr_schanuel_tensor_price_raw_obj rational_field s)
        ==> tr_schanuel_tensor_price_square_cheap b s`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_square_cheap; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
    TR_TENSOR_LAYOUT_RES_MAP; TR_TENSOR_TP_RES; TR_TENSOR_LAYOUT_RES_HOM;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_HOM_CX; tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_INTRO = prove
 (`!f a b r.
        tr_schanuel_tensor_price_raw rational_field r /\
        (!i. i IN tr_tensor_layout_fmt (FST r)
             ==> tr_schanuel_tensor_price_short_entry rational_field
                   (a - f * tr_tensor_bits (tr_tensor_layout_fmt (FST r)))
                   (SND r i)) /\
        tr_schanuel_tensor_price_square_cheap b r
        ==> tr_schanuel_tensor_price_square_safe f a b
              (tr_schanuel_tensor_price_raw_obj rational_field r)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_square_safe; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF;
    TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ZERO; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_OF;
    tr_schanuel_tensor_price_raw_iso; TR_TENSOR_BITS_CONGR; BIJ; INJ;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_CHEAP_RES; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_MUL = prove
 (`!f a b a' b' x y.
        x IN tr_schanuel_tensor_price_obj rational_field /\
        y IN tr_schanuel_tensor_price_obj rational_field /\
        tr_schanuel_tensor_price_square_safe f a b x /\
        tr_schanuel_tensor_price_square_safe f a' b' y
        ==> tr_schanuel_tensor_price_square_safe f (a + a') (b + b')
              (tr_schanuel_tensor_price_obj_mul rational_field x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`rational_field`; t]
      TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC)
    [`x:(num)layout#(idx->real)`; `y:(num)layout#(idx->real)`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:(num)layout#(idx->real)` o
    REWRITE_RULE[tr_schanuel_tensor_price_square_safe]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:(num)layout#(idx->real)` o
    REWRITE_RULE[tr_schanuel_tensor_price_square_safe]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_mul] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_INTRO THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW] THEN CONJ_TAC THENL
   [REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT;
                TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_TENSOR_BITS_PROD; TR_TENSOR_LAYOUT_FINITE;
      TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_MUL];
    REWRITE_TAC[tr_schanuel_tensor_price_square_cheap;
                tr_schanuel_tensor_price_raw_prod;
                TR_TENSOR_LAYOUT_MAP_PROD] THEN
    MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
    EXISTS_TAC `tr_tensor_tmul complex_ring
                  (\i. Cx(SND (x:(num)layout#(idx->real)) i))
                  (\i. Cx(SND (y:(num)layout#(idx->real)) i))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TP_TMUL; tr_schanuel_tensor_price_square_cheap];
      ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RATIONAL_FIELD_CLAUSES; COMPLEX_RING_CLAUSES;
                   CX_MUL]]]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_ONE = prove
 (`!f. tr_schanuel_tensor_price_square_safe f (&0) (&0)
         (tr_schanuel_tensor_price_obj_one rational_field)`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_one; TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_INTRO;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT;
    tr_schanuel_tensor_price_square_cheap; TR_TENSOR_TP_CONST; TR_TENSOR_BITS_SUBSINGLETON;
    IN_SING; REAL_MUL_RZERO; REAL_SUB_RZERO; TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ONE]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_MASK = prove
 (`!a b r s.
        tr_schanuel_tensor_price_raw rational_field r /\
        tr_schanuel_tensor_price_raw rational_field s /\
        tr_schanuel_tensor_price_square_safe (&1) a b
          (tr_schanuel_tensor_price_raw_obj rational_field r) /\
        tr_schanuel_tensor_price_mask rational_field r s
        ==> tr_schanuel_tensor_price_square_safe (&0) a b
              (tr_schanuel_tensor_price_raw_obj rational_field s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:(num)layout#(idx->real)` o
    REWRITE_RULE[tr_schanuel_tensor_price_square_safe]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_INTRO THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_CHEAP_RES; FIELD_RATIONAL_FIELD;
      TR_SCHANUEL_TENSOR_PRICE_MASK_RES]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_schanuel_tensor_price_mask]) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:idx->int` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH
   `a = tr_tensor_bits (tr_tensor_layout_fmt (FST (r:(num)layout#(idx->real)))) +
        (a - &1 * tr_tensor_bits (tr_tensor_layout_fmt (FST r)))`] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_SUM THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES;
    REAL_MUL_RZERO; REAL_MUL_RID; TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_WIRE = prove
 (`!a b:S. tr_tensor_layout_fmt (tr_tensor_layout_wire a b (ixnums 2)) =
           ixprod (ixnums 2) (ixnums 2) /\
           tr_tensor_bits (ixprod (ixnums 2) (ixnums 2)) = &2`,
  ASM_SMT_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_TENSOR_BITS_PROD; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2;
    TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_BRIDGE = prove
 (`!a b. dist(tr_schanuel_tensor_price_square_put a,
              tr_schanuel_tensor_price_square_put b) <= &4
         ==> tr_schanuel_tensor_price_square_safe (&1) (&2) (&4)
               (tr_schanuel_tensor_price_square_bridge a b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_square_bridge] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_INTRO THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW; tr_schanuel_tensor_price_raw_edge;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_WIRE] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ONE;
     TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ZERO];
    ALL_TAC] THEN
  SIMP_TAC[tr_schanuel_tensor_price_square_cheap; tr_tensor_layout_wire;
    TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_MAP_ATOM; TR_BASIC_FINITE_IXNUMS] THEN
  REWRITE_TAC[GSYM tr_tensor_layout_wire] THEN
  MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `tr_tensor_wire complex_ring` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TP_MONO; TR_TENSOR_TP_WIRE; TR_BASIC_FINITE_IXNUMS;
      TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2];
    ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; RATIONAL_FIELD_CLAUSES; COMPLEX_RING_CLAUSES]]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_PAIR = prove
 (`!a b c d.
        dist(tr_schanuel_tensor_price_square_put a,
             tr_schanuel_tensor_price_square_put b) <= &4 /\
        dist(tr_schanuel_tensor_price_square_put c,
             tr_schanuel_tensor_price_square_put d) <= &4
        ==> tr_schanuel_tensor_price_square_safe (&1) (&4) (&8)
              (tr_schanuel_tensor_price_obj_mul rational_field
                 (tr_schanuel_tensor_price_square_bridge a b)
                 (tr_schanuel_tensor_price_square_bridge c d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&1`; `&2`; `&4`; `&2`; `&4`;
                 `tr_schanuel_tensor_price_square_bridge a b`;
                 `tr_schanuel_tensor_price_square_bridge c d`]
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_MUL) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_BRIDGE_NE;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_BRIDGE]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_STOCKED = prove
 (`!m x. x IN tr_schanuel_tensor_price_set_pow rational_field
                tr_schanuel_tensor_price_square_stock m
         ==> tr_schanuel_tensor_price_square_safe_at (&1) m x`,
  INDUCT_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_set_pow; IN_SING] THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_square_safe_at;
     TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `y:(num)layout#(idx->real)`
    (X_CHOOSE_THEN `z:(num)layout#(idx->real)` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_square_safe_at; GSYM REAL_OF_NUM_SUC;
    REAL_ARITH `&4 * (m + &1) = &4 * m + &4 /\ &8 * (m + &1) = &8 * m + &8`] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_MUL THEN
  MP_TAC TR_SCHANUEL_TENSOR_PRICE_SQUARE_LIVE THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET];
    ASM SET_TAC[];
    ASM_MESON_TAC[tr_schanuel_tensor_price_square_safe_at];
    UNDISCH_TAC `z IN tr_schanuel_tensor_price_square_stock` THEN
    REWRITE_TAC[tr_schanuel_tensor_price_square_stock; IN_INSERT;
                NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tr_schanuel_tensor_price_square_side1;
                                   tr_schanuel_tensor_price_square_side2] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_PAIR THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_DISTDATA]]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_AT_MUL = prove
 (`!f m n x y.
        x IN tr_schanuel_tensor_price_obj rational_field /\
        y IN tr_schanuel_tensor_price_obj rational_field /\
        tr_schanuel_tensor_price_square_safe_at f m x /\
        tr_schanuel_tensor_price_square_safe_at f n y
        ==> tr_schanuel_tensor_price_square_safe_at f (m + n)
              (tr_schanuel_tensor_price_obj_mul rational_field x y)`,
  MESON_TAC[tr_schanuel_tensor_price_square_safe_at; REAL_OF_NUM_ADD; REAL_ADD_LDISTRIB;
            TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_AT_ONE = prove
 (`!f. tr_schanuel_tensor_price_square_safe_at f 0
         (tr_schanuel_tensor_price_obj_one rational_field)`,
  REWRITE_TAC[tr_schanuel_tensor_price_square_safe_at; REAL_MUL_RZERO;
              TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_ONE]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_AT_POW = prove
 (`!f m x n.
        x IN tr_schanuel_tensor_price_obj rational_field /\
        tr_schanuel_tensor_price_square_safe_at f m x
        ==> tr_schanuel_tensor_price_square_safe_at f (m * n)
              (tr_schanuel_tensor_price_obj_pow rational_field x n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; MULT_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_AT_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
      TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_AT_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_RECEIVES = prove
 (`tr_schanuel_tensor_price_receives rational_field
     tr_schanuel_tensor_price_square_alphabet
     tr_schanuel_tensor_price_square_stock`,
  REWRITE_TAC[tr_schanuel_tensor_price_receives] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:(num)layout#(idx->real)) IN
                tr_schanuel_tensor_price_obj rational_field`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_LIVE; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  EXISTS_TAC `x:(num)layout#(idx->real)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_square_alphabet; IN_ELIM_THM;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_square_safe_at] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_MASK THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_power rational_field
                (x:(num)layout#(idx->real)) n` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[tr_schanuel_tensor_price_raw_power; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW;
      FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; tr_schanuel_tensor_price_square_safe_at;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_AT_POW; TR_SCHANUEL_TENSOR_PRICE_SQUARE_STOCKED]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_ALPHABET_OBJ = prove
 (`!l z. (l,z) IN tr_schanuel_tensor_price_square_alphabet
         ==> z IN tr_schanuel_tensor_price_obj rational_field`,
  SIMP_TAC[tr_schanuel_tensor_price_square_alphabet; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_WORD = prove
 (`!n x. x IN tr_schanuel_tensor_price_words rational_field
                tr_schanuel_tensor_price_square_alphabet n
         ==> tr_schanuel_tensor_price_square_safe_at (&0) n x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_WORD_INDUCTION THEN
  MAP_EVERY EXISTS_TAC [`rational_field`; `tr_schanuel_tensor_price_square_alphabet`] THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_ALPHABET_OBJ;
                  TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_AT_ONE] THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_square_alphabet; IN_ELIM_THM;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_AT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The crossing target and the dual separator.                               *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_square_layout = new_definition
 `tr_schanuel_tensor_price_square_layout =
    tr_tensor_layout_map (FST tr_schanuel_tensor_price_square_diagonal)
      tr_schanuel_tensor_price_square_put`;;

let tr_schanuel_tensor_price_square_y = new_definition
 `tr_schanuel_tensor_price_square_y =
    tr_tensor_tmul complex_ring (tr_tensor_wire complex_ring)
      (tr_tensor_wire complex_ring)`;;

let tr_schanuel_tensor_price_square_yn = new_definition
 `tr_schanuel_tensor_price_square_yn n =
    tr_tensor_tpow integer_ring
      (tr_tensor_tmul integer_ring (tr_tensor_wire integer_ring)
         (tr_tensor_wire integer_ring)) n`;;

let tr_schanuel_tensor_price_square_good_space = new_definition
 `tr_schanuel_tensor_price_square_good_space n (V:(idx->complex)->bool) <=>
    !t. t IN V
        ==> tr_tensor_tp dist
              (tr_tensor_layout_pow tr_schanuel_tensor_price_square_layout n) t
              (&9 * &n)`;;

let tr_schanuel_tensor_price_square_gap = new_definition
 `tr_schanuel_tensor_price_square_gap n (V:(idx->complex)->bool) <=>
    ~(?z d:idx->int.
        (\i. Cx(real_of_int(z i))) IN V /\
        !i. i IN ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n
            ==> abs(real_of_int(tr_schanuel_tensor_price_square_yn n i) -
                    real_of_int(z i) / &2 pow (22 * n) -
                    &2 pow (400 * n) * real_of_int(d i)) <=
                &(CARD (ixpow (tr_tensor_layout_fmt
                                 tr_schanuel_tensor_price_square_layout) n)) pow 2 /
                &2 pow (13 * n))`;;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_LAYOUT = prove
 (`tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout =
   ixprod (ixprod (ixnums 2) (ixnums 2)) (ixprod (ixnums 2) (ixnums 2)) /\
   tr_tensor_layout_fmt (FST tr_schanuel_tensor_price_square_diagonal) =
   ixprod (ixprod (ixnums 2) (ixnums 2)) (ixprod (ixnums 2) (ixnums 2))`,
  REWRITE_TAC[tr_schanuel_tensor_price_square_layout; TR_TENSOR_LAYOUT_REL_MAP;
              tr_schanuel_tensor_price_square_diagonal;
              TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT;
              tr_schanuel_tensor_price_raw_edge;
              TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_WIRE]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_FACTS = prove
 (`FINITE (ixprod (ixprod (ixnums 2) (ixnums 2)) (ixprod (ixnums 2) (ixnums 2))) /\
   ~(ixprod (ixprod (ixnums 2) (ixnums 2)) (ixprod (ixnums 2) (ixnums 2)) = {}) /\
   CARD (ixprod (ixprod (ixnums 2) (ixnums 2)) (ixprod (ixnums 2) (ixnums 2))) = 16 /\
   tr_tensor_bits
     (ixprod (ixprod (ixnums 2) (ixnums 2)) (ixprod (ixnums 2) (ixnums 2))) = &4`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
    TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2; TR_BASIC_CARD_IXPROD; TR_BASIC_CARD_IXNUMS;
    TR_TENSOR_BITS_PROD; TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_BITS_I = prove
 (`!n. tr_tensor_bits
         (ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n) =
       &4 * &n`,
  ASM_SMT_TAC[TR_TENSOR_BITS_FUN; TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_LAYOUT;
              TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_FACTS]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_CARD_I = prove
 (`!n. CARD (ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n) =
       2 EXP (4 * n) /\
       FINITE (ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n)`,
  ASM_SMT_TAC[TR_BASIC_CARD_IXPOW; TR_BASIC_FINITE_IXPOW;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_LAYOUT; TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_FACTS;
    EXP_MULT]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_LAYOUT_EQ = prove
 (`tr_schanuel_tensor_price_square_layout =
   tr_tensor_layout_prod
     (tr_tensor_layout_wire (tr_schanuel_tensor_price_square_put 0)
        (tr_schanuel_tensor_price_square_put 2) (ixnums 2))
     (tr_tensor_layout_wire (tr_schanuel_tensor_price_square_put 1)
        (tr_schanuel_tensor_price_square_put 3) (ixnums 2))`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_square_layout; tr_schanuel_tensor_price_square_diagonal;
    tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_edge; tr_tensor_layout_wire;
    TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_MAP_ATOM; TR_BASIC_FINITE_IXNUMS]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_TARGET = prove
 (`tr_tensor_is_target tr_schanuel_tensor_price_square_layout
     tr_schanuel_tensor_price_square_y (&10)`,
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_LAYOUT_EQ;
              tr_schanuel_tensor_price_square_y] THEN
  SUBGOAL_THEN
   `&10 = dist(tr_schanuel_tensor_price_square_put 0,
               tr_schanuel_tensor_price_square_put 2) * tr_tensor_bits (ixnums 2) +
          dist(tr_schanuel_tensor_price_square_put 1,
               tr_schanuel_tensor_price_square_put 3) * tr_tensor_bits (ixnums 2)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_DISTDATA; TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_IS_TARGET_RULES; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SUPP_WIRE = prove
 (`!a b:S. tr_tensor_layout_supp (tr_tensor_layout_wire a b (ixnums 2))
           SUBSET {a,b}`,
  ASM_SMT_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_SUPP_PROD;
    TR_TENSOR_LAYOUT_SUPP_ATOM; TR_BASIC_FINITE_IXNUMS]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_WIDTH = prove
 (`!n. tr_tensor_width dist
         (tr_tensor_layout_supp
            (tr_tensor_layout_pow tr_schanuel_tensor_price_square_layout n))
         (&7)`,
  GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_WIDTH_SUBSET THEN
  EXISTS_TAC `{tr_schanuel_tensor_price_square_put 0,
               tr_schanuel_tensor_price_square_put 1,
               tr_schanuel_tensor_price_square_put 2,
               tr_schanuel_tensor_price_square_put 3}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`dist:real^2#real^2->real`;
                   `tr_schanuel_tensor_price_square_put 0`;
                   `tr_schanuel_tensor_price_square_put 1`;
                   `tr_schanuel_tensor_price_square_put 2`;
                   `tr_schanuel_tensor_price_square_put 3`]
      TR_TENSOR_WIDTH_QUAD) THEN
    ASM_SMT_TAC[TR_TENSOR_PSEUDOMETRIC_DIST; DIST_SYM; TR_SCHANUEL_TENSOR_PRICE_SQUARE_DISTDATA];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW; TR_SCHANUEL_TENSOR_PRICE_SQUARE_LAYOUT_EQ;
    TR_TENSOR_LAYOUT_SUPP_PROD; TR_SCHANUEL_TENSOR_PRICE_SQUARE_SUPP_WIRE]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_DIAG_VAL = prove
 (`!(k:A ring) n x.
        tr_tensor_tpow k
          (tr_tensor_tmul k (tr_tensor_wire k) (tr_tensor_wire k)) n x =
        if !i. i < n
               ==> ixfst (ixfst (ixapp {i | i < n} x i)) =
                   ixsnd (ixfst (ixapp {i | i < n} x i)) /\
                   ixfst (ixsnd (ixapp {i | i < n} x i)) =
                   ixsnd (ixsnd (ixapp {i | i < n} x i))
        then ring_1 k else ring_0 k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_TPOW_APPLY; TR_TENSOR_TMUL_APPLY;
              TR_TENSOR_WIRE_APPLY] THEN
  SUBGOAL_THEN
   `!p q. ring_mul (k:A ring) (if p then ring_1 k else ring_0 k)
                              (if q then ring_1 k else ring_0 k) =
          if p /\ q then ring_1 k else ring_0 k`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO; RING_0; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_YN_VALS = prove
 (`!n x.
     ?C. tr_schanuel_tensor_price_square_yn n x = (if C then &1 else &0) /\
         tr_tensor_tpow complex_ring tr_schanuel_tensor_price_square_y n x =
           (if C then Cx(&1) else Cx(&0)) /\
         SND (tr_schanuel_tensor_price_raw_power rational_field
                tr_schanuel_tensor_price_square_diagonal n) x =
           (if C then &1 else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_square_yn;
              tr_schanuel_tensor_price_square_y;
              tr_schanuel_tensor_price_raw_power;
              tr_schanuel_tensor_price_raw_pi;
              tr_schanuel_tensor_price_square_diagonal;
              tr_schanuel_tensor_price_raw_prod;
              tr_schanuel_tensor_price_raw_edge] THEN
  ASM_SMT_TAC[tr_tensor_tpow; TR_SCHANUEL_TENSOR_PRICE_SQUARE_DIAG_VAL; INTEGER_RING;
    COMPLEX_RING_CLAUSES; RATIONAL_FIELD_CLAUSES]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_YNC = prove
 (`!n x. Cx(real_of_int(tr_schanuel_tensor_price_square_yn n x)) =
         tr_tensor_tpow complex_ring tr_schanuel_tensor_price_square_y n x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_YN_VALS]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_YNQ = prove
 (`!n x. real_of_int(tr_schanuel_tensor_price_square_yn n x) =
         SND (tr_schanuel_tensor_price_raw_power rational_field
                tr_schanuel_tensor_price_square_diagonal n) x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_YN_VALS]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_FAR_ARITH = prove
 (`!n. &(2 EXP (4 * n)) * &(2 EXP (4 * n)) pow 2 / &2 pow (13 * n) =
       inv(&2 pow n)`,
  GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_POW; REAL_POW_POW] THEN
  SUBGOAL_THEN `&2 pow (13 * n) = &2 pow (4 * n) * &2 pow ((4 * n) * 2) * &2 pow n`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_FIELD
   `&0 < a /\ &0 < b /\ &0 < c ==> a * b / (a * b * c) = inv c`) THEN
  SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SHORT_RAT = prove
 (`!c x. tr_schanuel_tensor_price_short_entry rational_field c x
         ==> integer x /\ abs x <= &2 rpow c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_short_entry;
              NUMBER_FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `Cx`)) THEN
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_HOM_CX; COMPLEX_NORM_CX] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[GSYM RING_OF_INTEGERS_RATIONAL_FIELD;
              RING_OF_INTEGERS_CARRIER; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_POW2_INT = prove
 (`!k. real_of_int((&2:int) pow k) = &2 pow k /\ &0:int < &2 pow k`,
  ASM_SMT_TAC[INT_POW_LT]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_CX_INTEGER = prove
 (`!x. integer x
       ==> integral_element (integer_ring,algebraic_numbers)
             (ring_of_int algebraic_numbers) (Cx x) /\
           !sg. ring_homomorphism (algebraic_numbers,complex_ring) sg
                ==> sg (Cx x) = Cx x`,
  ASM_SMT_TAC[ALGEBRAIC_NUMBERS_ARITH; REAL_OF_INT_OF_REAL; INTEGRAL_ELEMENT_IMAGE;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; RING_HOMOMORPHISM_RING_OF_INT;
    COMPLEX_RING_OF_INT]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_NEEDLE = prove
 (`!n V.
        0 < n /\
        tr_tensor_dual_subspace
          (ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n) V /\
        tr_schanuel_tensor_price_square_gap n V
        ==> ?f:idx->real.
              (!i. i IN ixpow (tr_tensor_layout_fmt
                                 tr_schanuel_tensor_price_square_layout) n
                   ==> f i IN ring_carrier rational_field /\
                       tr_schanuel_tensor_price_short_entry rational_field
                         (&413 * &n) (f i)) /\
              ~(sum (ixpow (tr_tensor_layout_fmt
                              tr_schanuel_tensor_price_square_layout) n)
                    (\i. f i * SND (tr_schanuel_tensor_price_raw_power rational_field
                                     tr_schanuel_tensor_price_square_diagonal n) i) =
                &0) /\
              !w:idx->real.
                  (!i. i IN ixpow (tr_tensor_layout_fmt
                                     tr_schanuel_tensor_price_square_layout) n
                       ==> w i IN ring_carrier rational_field /\
                           tr_schanuel_tensor_price_short_entry rational_field
                             (&4 * &n) (w i)) /\
                  (\i. Cx(w i)) IN V
                  ==> sum (ixpow (tr_tensor_layout_fmt
                                    tr_schanuel_tensor_price_square_layout) n)
                        (\i. f i * w i) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n`;
    `V:(idx->complex)->bool`; `tr_schanuel_tensor_price_square_yn n`;
    `(&2:int) pow (22 * n)`; `(&2:int) pow (400 * n)`;
    `&2 pow (13 * n)`; `&2 pow (4 * n)`] TR_TENSOR_DUAL_MESH_SEPARATE) THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_CARD_I;
                  TR_SCHANUEL_TENSOR_PRICE_SQUARE_POW2_INT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_POW_ADD; REAL_POW_MONO_LT];
      FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [tr_schanuel_tensor_price_square_gap]) THEN
      REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_CARD_I]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:idx->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. real_of_int((f:idx->int) i)` THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_INTEGER; INTEGER_REAL_OF_INT;
      GSYM RATIONAL_FIELD_OF_INT] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_INT THEN
    ASM_SMT_TAC[REAL_OF_NUM_MUL; RPOW_POW; REAL_POW_ADD];
    ASM_REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_SQUARE_YNQ; REAL_OF_INT_CLAUSES; GSYM int_isum];
    ALL_TAC] THEN
  X_GEN_TAC `w:idx->real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. Cx((w:idx->real) i)`) THEN
  REWRITE_TAC[GSYM CX_MUL; VSUM_CX; CX_INJ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n
        ==> integer((w:idx->real) i) /\ abs(w i) <= &2 pow (4 * n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RPOW_POW; TR_SCHANUEL_TENSOR_PRICE_SQUARE_SHORT_RAT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_CX_INTEGER];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_CX_INTEGER; COMPLEX_NORM_CX];
    X_GEN_TAC `sg:complex->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [tr_tensor_dual_subspace]) THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_CX_INTEGER]]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_POWER_FACTS = prove
 (`!n. tr_tensor_layout_fmt
         (FST (tr_schanuel_tensor_price_raw_power rational_field
                 tr_schanuel_tensor_price_square_diagonal n)) =
       ixpow (tr_tensor_layout_fmt tr_schanuel_tensor_price_square_layout) n /\
       tr_tensor_layout_map
         (FST (tr_schanuel_tensor_price_raw_power rational_field
                 tr_schanuel_tensor_price_square_diagonal n))
         tr_schanuel_tensor_price_square_put =
       tr_tensor_layout_pow tr_schanuel_tensor_price_square_layout n /\
       tr_schanuel_tensor_price_raw rational_field
         (tr_schanuel_tensor_price_raw_power rational_field
            tr_schanuel_tensor_price_square_diagonal n) /\
       tr_schanuel_tensor_price_raw_obj rational_field
         (tr_schanuel_tensor_price_raw_power rational_field
            tr_schanuel_tensor_price_square_diagonal n) =
       tr_schanuel_tensor_price_obj_pow rational_field
         tr_schanuel_tensor_price_square_cross n`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
    tr_tensor_layout_pow; TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_MAP_POW;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_FMT_LAYOUT; tr_schanuel_tensor_price_square_layout;
    tr_schanuel_tensor_price_square_cross; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW; FINITE_NUMSEG_LT;
    TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; TR_SCHANUEL_TENSOR_PRICE_SQUARE_CROSS_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_W_FACTS = prove
 (`!n D w.
        D SUBSET tr_schanuel_tensor_price_square_alphabet /\
        tr_schanuel_tensor_price_raw rational_field
          (FST (tr_schanuel_tensor_price_raw_power rational_field
                  tr_schanuel_tensor_price_square_diagonal n),w) /\
        tr_schanuel_tensor_price_raw_obj rational_field
          (FST (tr_schanuel_tensor_price_raw_power rational_field
                  tr_schanuel_tensor_price_square_diagonal n),w) IN
        tr_schanuel_tensor_price_words rational_field D n
        ==> (!i. i IN ixpow (tr_tensor_layout_fmt
                               tr_schanuel_tensor_price_square_layout) n
                 ==> w i IN ring_carrier rational_field /\
                     tr_schanuel_tensor_price_short_entry rational_field
                       (&4 * &n) (w i)) /\
            tr_tensor_tp dist
              (tr_tensor_layout_pow tr_schanuel_tensor_price_square_layout n)
              (\i. Cx(w i)) (&8 * &n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_square_safe_at (&0) n
      (tr_schanuel_tensor_price_raw_obj rational_field
        (FST (tr_schanuel_tensor_price_raw_power rational_field
                tr_schanuel_tensor_price_square_diagonal n),(w:idx->real)))`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_SAFE_WORD; TR_SCHANUEL_TENSOR_PRICE_WORDS_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_square_safe_at;
              tr_schanuel_tensor_price_square_safe] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(FST (tr_schanuel_tensor_price_raw_power rational_field
            tr_schanuel_tensor_price_square_diagonal n),(w:idx->real))`) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_square_cheap] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_POWER_FACTS; tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SPAN_SUBSPACE = prove
 (`!(s:B->bool) (W:C->bool) (v:C->B->complex).
        FINITE W
        ==> tr_tensor_dual_subspace s
              {x | ?c. !i. i IN s ==> x i = vsum W (\w. c w * v w i)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_dual_subspace; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\w:C. Cx(&0)` THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c1:C->complex`)
      (X_CHOOSE_TAC `c2:C->complex`)) THEN
    EXISTS_TAC `\w:C. (c1:C->complex) w + (c2:C->complex) w` THEN ASM_SIMP_TAC[GSYM VSUM_ADD;
      COMPLEX_ADD_RDISTRIB];
    MAP_EVERY X_GEN_TAC [`a:complex`; `x:B->complex`] THEN
    DISCH_THEN(X_CHOOSE_TAC `c1:C->complex`) THEN
    EXISTS_TAC `\w:C. (a:complex) * (c1:C->complex) w` THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; COMPLEX_MUL_ASSOC];
    ASM_SIMP_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SPAN_GOOD = prove
 (`!n (W:(idx->real)->bool).
        FINITE W /\ &(CARD W) <= &2 rpow (&1 / &8 * &n) /\
        (!w. w IN W
             ==> tr_tensor_tp dist
                   (tr_tensor_layout_pow tr_schanuel_tensor_price_square_layout n)
                   (\i. Cx(w i)) (&8 * &n))
        ==> tr_schanuel_tensor_price_square_good_space n
              {x | ?c. !i. i IN ixpow (tr_tensor_layout_fmt
                                         tr_schanuel_tensor_price_square_layout) n
                           ==> x i = vsum W (\w. c w * Cx(w i))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_square_good_space; IN_ELIM_THM] THEN
  X_GEN_TAC `t:idx->complex` THEN
  DISCH_THEN(X_CHOOSE_TAC `c:(idx->real)->complex`) THEN
  MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\x. vsum (W:(idx->real)->bool)
                    (\w. (c:(idx->real)->complex) w * Cx(w x))` THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC TR_TENSOR_TP_MONO THEN
  EXISTS_TAC `&8 * &n + &7 * tr_tensor_bits (W:(idx->real)->bool)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SQUARE_WIDTH; TR_TENSOR_TP_SMUL; TR_TENSOR_TP_SUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_BITS_SUBSINGLETON; TR_TENSOR_BITS_LE_IFF]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_SPAN_MEM = prove
 (`!s (W:(idx->real)->bool) w.
        FINITE W /\ w IN W
        ==> (\i. Cx(w i)) IN
            {x | ?c. !i. i IN s ==> x i = vsum W (\w. c w * Cx(w i))}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `\w':idx->real. if w' = w then Cx(&1) else Cx(&0)` THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `vsum (W:(idx->real)->bool)
                (\w'. if w' = w then Cx((w:idx->real) i) else vec 0)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[VSUM_DELTA];
    ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0; VSUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the plane.                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_RAT_EMBED = prove
 (`!k:A ring.
        field k /\ ring_char k = 0
        ==> ?sg:real->A. ring_homomorphism (rational_field,k) sg`,
  ASM_SMT_TAC[ISOMORPHIC_PRIME_SUBFIELD_RATIONAL_FIELD; ISOMORPHIC_RING_SYM; isomorphic_ring;
    RING_ISOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_INCLUSION;
    SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

let TR_SCHANUEL_TENSOR_PRICE_SQUARE_GEOMETRY = prove
 (`tr_schanuel_cube_geodesic_geometry rational_field (:real^2) (:real^2)`,
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_PLANE_GEOMETRY; FIELD_RATIONAL_FIELD;
    TR_SCHANUEL_TENSOR_PRICE_SQUARE_HOM_CX]);;
