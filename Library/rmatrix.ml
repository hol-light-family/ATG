(* ========================================================================= *)
(* Matrices over a commutative ring with rows and columns indexed by sets.   *)
(*                                                                           *)
(* A matrix over the ring r with rows indexed by s:K->bool and columns by    *)
(* t:L->bool is a function a:K->L->A in                                      *)
(*                                                                           *)
(*   rmatrix r s t = cartesian_product s                                     *)
(*                     (\i. cartesian_product t (\j. ring_carrier r))        *)
(*                                                                           *)
(* so it is EXTENSIONAL (it takes the value ARB outside s and t), in the     *)
(* style of product_group and product_ring. The index sets are terms, so the *)
(* size of a matrix can vary inside a statement; Algebra/matrix_groups.ml    *)
(* treats the matrices A^N^M whose sizes are types. The operations are       *)
(* built with RESTRICTION and name their index sets:                         *)
(*                                                                           *)
(*   rmatrix_0 r s t, rmatrix_1 r s, rmatrix_neg r s t a,                    *)
(*   rmatrix_add r s t a b, rmatrix_sub r s t a b, rmatrix_cmul r s t c a    *)
(*   rmatrix_mul r s t u a b      the product of a over s, t and b over t, u *)
(*   rmatrix_transp s t a, rmatrix_map f s t a (entrywise image)             *)
(*   rmatrix_adjoint c s t a = rmatrix_map c t s (rmatrix_transp s t a)      *)
(*   rmatrix_diagonal r s d                                                  *)
(*   rmatrix_additive_group r s t     a product_group of product_groups      *)
(*   rmatrix_inv r s a            by cofactors, for ring_det r s a a unit    *)
(*   rmatrix_general_linear_group r s                                        *)
(*   ring_involution r c          c a ring homomorphism with c(c x) = x      *)
(*   rmatrix_hermitian r c s h    h over s, s, equal to its adjoint          *)
(*   rmatrix_gram r c s t h x     the Gram matrix adjoint(x) h x, over t, t  *)
(*   rvector r s, rmatrix_apply r s t a v, rmatrix_column s v (the vector v  *)
(*   as a matrix with one column), rmatrix_form r c s h u v (the form        *)
(*   sum_i c(u i) sum_j h i j v j)                                           *)
(*   rmatrix_direct_sum r s1 t1 s2 t2 a1 a2   the block diagonal sum         *)
(*   rmatrix_reindex f g s t a    the matrix a (f i) (g j) over s, t         *)
(*                                                                           *)
(* The determinant is ring_det r s a of Library/ring_det.ml. Main results:   *)
(*                                                                           *)
(*  - IN_RMATRIX, RMATRIX_EQ (extensionality on the index sets), the entries *)
(*    (..._COMPONENT) and closure of the operations; RMATRIX_ADDITIVE_GROUP. *)
(*  - RMATRIX_MUL_ASSOC (four index sets), RMATRIX_MUL_LID, RMATRIX_MUL_RID, *)
(*    the distributive and scalar laws; transposes, images under ring        *)
(*    homomorphisms and adjoints of sums and products (RMATRIX_TRANSP_MUL,   *)
(*    RMATRIX_MAP_MUL, RMATRIX_ADJOINT_MUL, RMATRIX_ADJOINT_ADJOINT).        *)
(*  - RING_DET_RMATRIX_MUL, _1, _TRANSP, _MAP, _ADJOINT, _DIAGONAL.          *)
(*  - RMATRIX_MUL_LINV, RMATRIX_MUL_RINV; RMATRIX_LEFT_INVERTIBLE: a has a   *)
(*    left inverse iff its determinant is a unit.                            *)
(*  - RMATRIX_GENERAL_LINEAR_GROUP (the group).                              *)
(*  - RMATRIX_APPLY_MUL, RMATRIX_FORM_APPLY.                                 *)
(*  - Block sums: RING_DET_RMATRIX_DIRECT_SUM. Reindexing:                   *)
(*    RMATRIX_REINDEX_MUL, RING_DET_RMATRIX_REINDEX.                         *)
(*                                                                           *)
(* Rings are commutative, as everywhere in Library/ringtheory.ml. Sums over  *)
(* an index set need it finite; the hypotheses FINITE are stated where used. *)
(* ========================================================================= *)
(* Pruned for this repository: 144 of 239 theorems of this file are kept.    *)

needs "Library/ring_det.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/vectorspaces.ml";;

(* ------------------------------------------------------------------------- *)
(* The set of matrices and the operations.                                   *)
(* ------------------------------------------------------------------------- *)

let rmatrix = new_definition
 `rmatrix (r:A ring) (s:K->bool) (t:L->bool) =
        cartesian_product s (\i. cartesian_product t (\j. ring_carrier r))`;;

let rmatrix_0 = new_definition
 `rmatrix_0 (r:A ring) (s:K->bool) (t:L->bool) =
        RESTRICTION s (\i. RESTRICTION t (\j. ring_0 r))`;;

let rmatrix_1 = new_definition
 `rmatrix_1 (r:A ring) (s:K->bool) =
        RESTRICTION s (\i. RESTRICTION s
          (\j. if i = j then ring_1 r else ring_0 r))`;;

let rmatrix_neg = new_definition
 `rmatrix_neg (r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) =
        RESTRICTION s (\i. RESTRICTION t (\j. ring_neg r (a i j)))`;;

let rmatrix_add = new_definition
 `rmatrix_add (r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) (b:K->L->A) =
        RESTRICTION s (\i. RESTRICTION t (\j. ring_add r (a i j) (b i j)))`;;

let rmatrix_sub = new_definition
 `rmatrix_sub (r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) (b:K->L->A) =
        RESTRICTION s (\i. RESTRICTION t (\j. ring_sub r (a i j) (b i j)))`;;

let rmatrix_cmul = new_definition
 `rmatrix_cmul (r:A ring) (s:K->bool) (t:L->bool) (c:A) (a:K->L->A) =
        RESTRICTION s (\i. RESTRICTION t (\j. ring_mul r c (a i j)))`;;

let rmatrix_mul = new_definition
 `rmatrix_mul (r:A ring) (s:K->bool) (t:L->bool) (u:M->bool)
              (a:K->L->A) (b:L->M->A) =
        RESTRICTION s (\i. RESTRICTION u
          (\j. ring_sum r t (\k. ring_mul r (a i k) (b k j))))`;;

let rmatrix_transp = new_definition
 `rmatrix_transp (s:K->bool) (t:L->bool) (a:K->L->A) =
        RESTRICTION t (\j. RESTRICTION s (\i. a i j))`;;

let rmatrix_map = new_definition
 `rmatrix_map (f:A->B) (s:K->bool) (t:L->bool) (a:K->L->A) =
        RESTRICTION s (\i. RESTRICTION t (\j. f(a i j)))`;;

let rmatrix_adjoint = new_definition
 `rmatrix_adjoint (c:A->A) (s:K->bool) (t:L->bool) (a:K->L->A) =
        rmatrix_map c t s (rmatrix_transp s t a)`;;

let rmatrix_diagonal = new_definition
 `rmatrix_diagonal (r:A ring) (s:K->bool) (d:K->A) =
        RESTRICTION s (\i. RESTRICTION s
          (\j. if i = j then d i else ring_0 r))`;;

(* ------------------------------------------------------------------------- *)
(* Membership, entries and extensionality.                                   *)
(* ------------------------------------------------------------------------- *)

let IN_RMATRIX = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t <=>
        EXTENSIONAL s a /\
        (!i. i IN s ==> EXTENSIONAL t (a i)) /\
        (!i j. i IN s /\ j IN t ==> a i j IN ring_carrier r)`,
  REWRITE_TAC[rmatrix; IN_CARTESIAN_PRODUCT] THEN MESON_TAC[]);;

let RMATRIX_ENTRY = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a i j.
        a IN rmatrix r s t /\ i IN s /\ j IN t ==> a i j IN ring_carrier r`,
  SIMP_TAC[IN_RMATRIX]);;

let RMATRIX_EQ = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b.
        a IN rmatrix r s t /\ b IN rmatrix r s t /\
        (!i j. i IN s /\ j IN t ==> a i j = b i j)
        ==> a = b`,
  ASM_SMT_TAC[rmatrix; CARTESIAN_PRODUCT_EQ_MEMBERS; IN_CARTESIAN_PRODUCT]);;

let RMATRIX_RESTRICTION = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) f.
        RESTRICTION s (\i. RESTRICTION t (\j. f i j)) IN rmatrix r s t <=>
        !i j. i IN s /\ j IN t ==> f i j IN ring_carrier r`,
  REWRITE_TAC[rmatrix; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  MESON_TAC[]);;

let RMATRIX_RESTRICTION_COMPONENT = prove
 (`!(s:K->bool) (t:L->bool) (f:K->L->A) i j.
        i IN s /\ j IN t
        ==> RESTRICTION s (\i. RESTRICTION t (\j. f i j)) i j = f i j`,
  SIMP_TAC[RESTRICTION]);;

let RMATRIX_RESTRICTION_EQ = prove
 (`!(s:K->bool) (t:L->bool) (f:K->L->A) g.
        RESTRICTION s (\i. RESTRICTION t (\j. f i j)) =
        RESTRICTION s (\i. RESTRICTION t (\j. g i j)) <=>
        !i j. i IN s /\ j IN t ==> f i j = g i j`,
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN MESON_TAC[]);;

let RMATRIX_RESTRICTION_ETA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t
        ==> RESTRICTION s (\i. RESTRICTION t (\j. a i j)) = a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  ASM_SMT_TAC[RMATRIX_RESTRICTION; RMATRIX_RESTRICTION_COMPONENT;
    RMATRIX_ENTRY]);;

let RMATRIX_EQ_RESTRICTION = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a f.
        a IN rmatrix r s t
        ==> (a = RESTRICTION s (\i. RESTRICTION t (\j. f i j)) <=>
             !i j. i IN s /\ j IN t ==> a i j = f i j)`,
  ASM_SMT_TAC[RMATRIX_RESTRICTION_ETA; RMATRIX_RESTRICTION_EQ]);;

let RMATRIX_SUBRING = prove
 (`!(r:A ring) h (s:K->bool) (t:L->bool) a.
        h subring_of r
        ==> (a IN rmatrix (subring_generated r h) s t <=>
             a IN rmatrix r s t /\ !i j. i IN s /\ j IN t ==> a i j IN h)`,
  ASM_SMT_TAC[IN_RMATRIX; CARRIER_SUBRING_GENERATED_SUBRING; subring_of]);;

(* ------------------------------------------------------------------------- *)
(* Entries of the results of the operations.                                 *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_0_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) i j.
        i IN s /\ j IN t ==> rmatrix_0 r s t i j = ring_0 r`,
  SIMP_TAC[rmatrix_0; RESTRICTION]);;

let RMATRIX_1_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) i j.
        i IN s /\ j IN s
        ==> rmatrix_1 r s i j = if i = j then ring_1 r else ring_0 r`,
  SIMP_TAC[rmatrix_1; RESTRICTION]);;

let RMATRIX_NEG_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a i j.
        i IN s /\ j IN t
        ==> rmatrix_neg r s t a i j = ring_neg r (a i j)`,
  SIMP_TAC[rmatrix_neg; RESTRICTION]);;

let RMATRIX_ADD_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b i j.
        i IN s /\ j IN t
        ==> rmatrix_add r s t a b i j = ring_add r (a i j) (b i j)`,
  SIMP_TAC[rmatrix_add; RESTRICTION]);;

let RMATRIX_SUB_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b i j.
        i IN s /\ j IN t
        ==> rmatrix_sub r s t a b i j = ring_sub r (a i j) (b i j)`,
  SIMP_TAC[rmatrix_sub; RESTRICTION]);;

let RMATRIX_CMUL_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) c a i j.
        i IN s /\ j IN t
        ==> rmatrix_cmul r s t c a i j = ring_mul r c (a i j)`,
  SIMP_TAC[rmatrix_cmul; RESTRICTION]);;

let RMATRIX_MUL_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b i j.
        i IN s /\ j IN u
        ==> rmatrix_mul r s t u a b i j =
            ring_sum r t (\k. ring_mul r (a i k) (b k j))`,
  SIMP_TAC[rmatrix_mul; RESTRICTION]);;

let RMATRIX_TRANSP_COMPONENT = prove
 (`!(s:K->bool) (t:L->bool) (a:K->L->A) i j.
        i IN s /\ j IN t ==> rmatrix_transp s t a j i = a i j`,
  SIMP_TAC[rmatrix_transp; RESTRICTION]);;

let RMATRIX_MAP_COMPONENT = prove
 (`!(f:A->B) (s:K->bool) (t:L->bool) a i j.
        i IN s /\ j IN t ==> rmatrix_map f s t a i j = f(a i j)`,
  SIMP_TAC[rmatrix_map; RESTRICTION]);;

let RMATRIX_ADJOINT_COMPONENT = prove
 (`!(c:A->A) (s:K->bool) (t:L->bool) a i j.
        i IN s /\ j IN t ==> rmatrix_adjoint c s t a j i = c(a i j)`,
  SIMP_TAC[rmatrix_adjoint; rmatrix_map; rmatrix_transp; RESTRICTION]);;

let RMATRIX_DIAGONAL_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) d i j.
        i IN s /\ j IN s
        ==> rmatrix_diagonal r s d i j = if i = j then d i else ring_0 r`,
  SIMP_TAC[rmatrix_diagonal; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Closure of the operations.                                                *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_0 = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool). rmatrix_0 r s t IN rmatrix r s t`,
  REWRITE_TAC[rmatrix_0; RMATRIX_RESTRICTION; RING_0]);;

let RMATRIX_1 = prove
 (`!(r:A ring) (s:K->bool). rmatrix_1 r s IN rmatrix r s s`,
  REWRITE_TAC[rmatrix_1; RMATRIX_RESTRICTION] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let RMATRIX_NEG = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t ==> rmatrix_neg r s t a IN rmatrix r s t`,
  ASM_SIMP_TAC[rmatrix_neg; RMATRIX_RESTRICTION; RMATRIX_ENTRY; RING_NEG]);;

let RMATRIX_ADD = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b.
        a IN rmatrix r s t /\ b IN rmatrix r s t
        ==> rmatrix_add r s t a b IN rmatrix r s t`,
  ASM_SIMP_TAC[rmatrix_add; RMATRIX_RESTRICTION; RMATRIX_ENTRY; RING_ADD]);;

let RMATRIX_SUB = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b.
        a IN rmatrix r s t /\ b IN rmatrix r s t
        ==> rmatrix_sub r s t a b IN rmatrix r s t`,
  ASM_SIMP_TAC[rmatrix_sub; RMATRIX_RESTRICTION; RMATRIX_ENTRY; RING_SUB]);;

let RMATRIX_CMUL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) c a.
        c IN ring_carrier r /\ a IN rmatrix r s t
        ==> rmatrix_cmul r s t c a IN rmatrix r s t`,
  ASM_SIMP_TAC[rmatrix_cmul; RMATRIX_RESTRICTION; RMATRIX_ENTRY; RING_MUL]);;

let RMATRIX_MUL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b.
        rmatrix_mul r s t u a b IN rmatrix r s u`,
  REWRITE_TAC[rmatrix_mul; RMATRIX_RESTRICTION; RING_SUM]);;

let RMATRIX_TRANSP = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t ==> rmatrix_transp s t a IN rmatrix r t s`,
  ASM_SIMP_TAC[rmatrix_transp; RMATRIX_RESTRICTION; RMATRIX_ENTRY]);;

let RMATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) f (s:K->bool) (t:L->bool) a.
        (!x. x IN ring_carrier r ==> f x IN ring_carrier r') /\
        a IN rmatrix r s t
        ==> rmatrix_map f s t a IN rmatrix r' s t`,
  ASM_SIMP_TAC[rmatrix_map; RMATRIX_RESTRICTION; RMATRIX_ENTRY]);;

let RMATRIX_ADJOINT = prove
 (`!(r:A ring) c (s:K->bool) (t:L->bool) a.
        (!x. x IN ring_carrier r ==> c x IN ring_carrier r) /\
        a IN rmatrix r s t
        ==> rmatrix_adjoint c s t a IN rmatrix r t s`,
  ASM_SMT_TAC[rmatrix_adjoint; RMATRIX_MAP; RMATRIX_TRANSP]);;

let RMATRIX_DIAGONAL = prove
 (`!(r:A ring) (s:K->bool) d.
        (!i. i IN s ==> d i IN ring_carrier r)
        ==> rmatrix_diagonal r s d IN rmatrix r s s`,
  REWRITE_TAC[rmatrix_diagonal; RMATRIX_RESTRICTION] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]);;

(* ------------------------------------------------------------------------- *)
(* A tactic adding, for each assumption a IN rmatrix r s t, the assumption   *)
(* that the entries of a on s and t are in the ring.                         *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_ENTRIES = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t
        ==> !i j. i IN s /\ j IN t ==> a i j IN ring_carrier r`,
  SIMP_TAC[IN_RMATRIX]);;

let RMATRIX_ENTRIES_TAC =
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP RMATRIX_ENTRIES th) with Failure _ -> ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* A tactic for an equation between two matrices built by operations: both   *)
(* sides are unfolded once by the definitions given, and the equation is     *)
(* reduced to the equations between the entries (RMATRIX_RESTRICTION_EQ).    *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_RESTRICTION_EQ_TAC defs =
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  GEN_REWRITE_TAC BINOP_CONV defs THEN REWRITE_TAC[RMATRIX_RESTRICTION_EQ];;

(* ------------------------------------------------------------------------- *)
(* The additive group of matrices is a product group.                        *)
(* ------------------------------------------------------------------------- *)

let rmatrix_additive_group = new_definition
 `rmatrix_additive_group (r:A ring) (s:K->bool) (t:L->bool) =
        product_group s (\i. product_group t (\j. ring_additive_group r))`;;

let RMATRIX_ADDITIVE_GROUP = prove
 (`(!(r:A ring) (s:K->bool) (t:L->bool).
        group_carrier(rmatrix_additive_group r s t) = rmatrix r s t) /\
   (!(r:A ring) (s:K->bool) (t:L->bool).
        group_id(rmatrix_additive_group r s t) = rmatrix_0 r s t) /\
   (!(r:A ring) (s:K->bool) (t:L->bool).
        group_inv(rmatrix_additive_group r s t) = rmatrix_neg r s t) /\
   (!(r:A ring) (s:K->bool) (t:L->bool).
        group_mul(rmatrix_additive_group r s t) = rmatrix_add r s t)`,
  REWRITE_TAC[rmatrix_additive_group; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
              rmatrix; rmatrix_0; rmatrix_neg; rmatrix_add; FUN_EQ_THM]);;

let ABELIAN_RMATRIX_ADDITIVE_GROUP = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool).
        abelian_group(rmatrix_additive_group r s t)`,
  REWRITE_TAC[rmatrix_additive_group; ABELIAN_PRODUCT_GROUP;
              ABELIAN_RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Laws of addition, negation and subtraction.                               *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_ADD_ASSOC = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b c.
        a IN rmatrix r s t /\ b IN rmatrix r s t /\ c IN rmatrix r s t
        ==> rmatrix_add r s t a (rmatrix_add r s t b c) =
            rmatrix_add r s t (rmatrix_add r s t a b) c`,
  SIMP_TAC[GSYM RMATRIX_ADDITIVE_GROUP; GROUP_MUL_ASSOC]);;

let RMATRIX_ADD_LZERO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t
        ==> rmatrix_add r s t (rmatrix_0 r s t) a = a`,
  SIMP_TAC[GSYM RMATRIX_ADDITIVE_GROUP; GROUP_MUL_LID]);;

let RMATRIX_ADD_RZERO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t
        ==> rmatrix_add r s t a (rmatrix_0 r s t) = a`,
  SIMP_TAC[GSYM RMATRIX_ADDITIVE_GROUP; GROUP_MUL_RID]);;

let RMATRIX_ADD_RNEG = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t
        ==> rmatrix_add r s t a (rmatrix_neg r s t a) = rmatrix_0 r s t`,
  SIMP_TAC[GSYM RMATRIX_ADDITIVE_GROUP; GROUP_MUL_RINV]);;

let RMATRIX_SUB_ADD_NEG = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b.
        rmatrix_sub r s t a b = rmatrix_add r s t a (rmatrix_neg r s t b)`,
  ASM_SIMP_TAC[rmatrix_sub; rmatrix_add; RMATRIX_RESTRICTION_EQ;
    RMATRIX_NEG_COMPONENT; ring_sub]);;

(* ------------------------------------------------------------------------- *)
(* Laws of multiplication by scalars.                                        *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_CMUL_LID = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t ==> rmatrix_cmul r s t (ring_1 r) a = a`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[rmatrix_cmul; RMATRIX_EQ_RESTRICTION; RING_MUL_LID]);;

let RMATRIX_CMUL_LZERO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t
        ==> rmatrix_cmul r s t (ring_0 r) a = rmatrix_0 r s t`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  ASM_SIMP_TAC[rmatrix_cmul; rmatrix_0; RMATRIX_RESTRICTION_EQ;
    RING_MUL_LZERO]);;

let RMATRIX_CMUL_RZERO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) c.
        c IN ring_carrier r
        ==> rmatrix_cmul r s t c (rmatrix_0 r s t) = rmatrix_0 r s t`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_cmul; rmatrix_0] THEN
  ASM_SIMP_TAC[RMATRIX_0_COMPONENT; RING_MUL_RZERO]);;

let RMATRIX_CMUL_ASSOC = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) c d a.
        c IN ring_carrier r /\ d IN ring_carrier r /\ a IN rmatrix r s t
        ==> rmatrix_cmul r s t c (rmatrix_cmul r s t d a) =
            rmatrix_cmul r s t (ring_mul r c d) a`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_cmul] THEN
  ASM_SIMP_TAC[RMATRIX_CMUL_COMPONENT;
    RING_MUL_ASSOC]);;

let RMATRIX_CMUL_ADD_LDISTRIB = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) c a b.
        c IN ring_carrier r /\ a IN rmatrix r s t /\ b IN rmatrix r s t
        ==> rmatrix_cmul r s t c (rmatrix_add r s t a b) =
            rmatrix_add r s t (rmatrix_cmul r s t c a)
                              (rmatrix_cmul r s t c b)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_cmul; rmatrix_add] THEN
  ASM_SIMP_TAC[RMATRIX_CMUL_COMPONENT;
    RMATRIX_ADD_COMPONENT; RING_ADD_LDISTRIB]);;

(* ------------------------------------------------------------------------- *)
(* Laws of matrix multiplication.                                            *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_MUL_ASSOC = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) (v:N->bool) a b c.
        FINITE t /\ FINITE u /\
        a IN rmatrix r s t /\ b IN rmatrix r t u /\ c IN rmatrix r u v
        ==> rmatrix_mul r s t v a (rmatrix_mul r t u v b c) =
            rmatrix_mul r s u v (rmatrix_mul r s t u a b) c`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `t:L->bool`; `u:M->bool`; `\k:L. (a:K->L->A) i k`;
    `\l:M. (c:M->N->A) l j`; `b:L->M->A`] RING_SUM_MUL_SWAP) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(MESON[] `x = x' /\ y = y' ==> x' = y' ==> x:A = y`) THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RING_SUM; RING_MUL_SYM] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_SYM]);;

let RMATRIX_MUL_LID = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t ==> rmatrix_mul r s s t (rmatrix_1 r s) a = a`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN CONV_TAC SYM_CONV THEN
  GEN_REWRITE_TAC RAND_CONV [rmatrix_mul] THEN FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RMATRIX_EQ_RESTRICTION th]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) s
      (\k:K. if k = i then (a:K->L->A) i j else ring_0 r)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUM_DELTA]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_1_COMPONENT; RING_MUL_LID;
              RING_MUL_LZERO]);;

let RMATRIX_MUL_RID = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t ==> rmatrix_mul r s t t a (rmatrix_1 r t) = a`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN CONV_TAC SYM_CONV THEN
  GEN_REWRITE_TAC RAND_CONV [rmatrix_mul] THEN FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RMATRIX_EQ_RESTRICTION th]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) t
      (\k:L. if k = j then (a:K->L->A) i j else ring_0 r)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUM_DELTA]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_1_COMPONENT; RING_MUL_RID;
              RING_MUL_RZERO]);;

let RMATRIX_MUL_LZERO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) b.
        b IN rmatrix r t u
        ==> rmatrix_mul r s t u (rmatrix_0 r s t) b = rmatrix_0 r s u`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_0] THEN
 ASM_SMT_TAC[RING_SUM_EQ_0; RMATRIX_0_COMPONENT; RING_MUL_LZERO]);;

let RMATRIX_MUL_RZERO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a.
        a IN rmatrix r s t
        ==> rmatrix_mul r s t u a (rmatrix_0 r t u) = rmatrix_0 r s u`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_0] THEN
 ASM_SMT_TAC[RING_SUM_EQ_0; RMATRIX_0_COMPONENT; RING_MUL_RZERO]);;

let RMATRIX_ADD_LDISTRIB = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b c.
        FINITE t /\
        a IN rmatrix r s t /\ b IN rmatrix r t u /\ c IN rmatrix r t u
        ==> rmatrix_mul r s t u a (rmatrix_add r t u b c) =
            rmatrix_add r s u (rmatrix_mul r s t u a b)
                              (rmatrix_mul r s t u a c)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_add] THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ;
    RMATRIX_ADD_COMPONENT; RING_ADD_LDISTRIB; RING_SUM_ADD; RING_MUL]);;

let RMATRIX_ADD_RDISTRIB = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b c.
        FINITE t /\
        a IN rmatrix r s t /\ b IN rmatrix r s t /\ c IN rmatrix r t u
        ==> rmatrix_mul r s t u (rmatrix_add r s t a b) c =
            rmatrix_add r s u (rmatrix_mul r s t u a c)
                              (rmatrix_mul r s t u b c)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_add] THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ;
    RMATRIX_ADD_COMPONENT; RING_ADD_RDISTRIB; RING_SUM_ADD; RING_MUL]);;

let RMATRIX_MUL_LNEG = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b.
        FINITE t /\ a IN rmatrix r s t /\ b IN rmatrix r t u
        ==> rmatrix_mul r s t u (rmatrix_neg r s t a) b =
            rmatrix_neg r s u (rmatrix_mul r s t u a b)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_neg] THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ;
    RMATRIX_NEG_COMPONENT; RING_MUL_LNEG; RING_SUM_NEG; RING_MUL]);;

let RMATRIX_MUL_RNEG = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b.
        FINITE t /\ a IN rmatrix r s t /\ b IN rmatrix r t u
        ==> rmatrix_mul r s t u a (rmatrix_neg r t u b) =
            rmatrix_neg r s u (rmatrix_mul r s t u a b)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_neg] THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ;
    RMATRIX_NEG_COMPONENT; RING_MUL_RNEG; RING_SUM_NEG; RING_MUL]);;

let RMATRIX_MUL_LCMUL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) c a b.
        FINITE t /\ c IN ring_carrier r /\
        a IN rmatrix r s t /\ b IN rmatrix r t u
        ==> rmatrix_mul r s t u (rmatrix_cmul r s t c a) b =
            rmatrix_cmul r s u c (rmatrix_mul r s t u a b)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_cmul] THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ;
    RMATRIX_CMUL_COMPONENT; RING_MUL_ASSOC; RING_SUM_LMUL; RING_MUL]);;

let RMATRIX_MUL_RCMUL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) c a b.
        FINITE t /\ c IN ring_carrier r /\
        a IN rmatrix r s t /\ b IN rmatrix r t u
        ==> rmatrix_mul r s t u a (rmatrix_cmul r t u c b) =
            rmatrix_cmul r s u c (rmatrix_mul r s t u a b)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_cmul] THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ;
    RMATRIX_CMUL_COMPONENT; RING_MUL_AC; RING_SUM_LMUL; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The transpose.                                                            *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_TRANSP_0 = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool).
        rmatrix_transp s t (rmatrix_0 r s t) = rmatrix_0 r t s`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_transp; rmatrix_0] THEN
  SIMP_TAC[RMATRIX_0_COMPONENT]);;

let RMATRIX_TRANSP_1 = prove
 (`!(r:A ring) (s:K->bool).
        rmatrix_transp s s (rmatrix_1 r s) = rmatrix_1 r s`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_transp; rmatrix_1] THEN
  SIMP_TAC[RMATRIX_1_COMPONENT] THEN
  MESON_TAC[]);;

let RMATRIX_TRANSP_ADD = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b.
        rmatrix_transp s t (rmatrix_add r s t a b) =
        rmatrix_add r t s (rmatrix_transp s t a) (rmatrix_transp s t b)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_transp; rmatrix_add] THEN
  SIMP_TAC[RMATRIX_ADD_COMPONENT;
    RMATRIX_TRANSP_COMPONENT]);;

let RMATRIX_TRANSP_DIAGONAL = prove
 (`!(r:A ring) (s:K->bool) d.
        rmatrix_transp s s (rmatrix_diagonal r s d) = rmatrix_diagonal r s d`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_transp; rmatrix_diagonal] THEN
  SIMP_TAC[RMATRIX_DIAGONAL_COMPONENT] THEN
  MESON_TAC[]);;

let RMATRIX_TRANSP_MUL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b.
        a IN rmatrix r s t /\ b IN rmatrix r t u
        ==> rmatrix_transp s u (rmatrix_mul r s t u a b) =
            rmatrix_mul r u t s (rmatrix_transp t u b)
                                (rmatrix_transp s t a)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_transp; rmatrix_mul] THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ; RMATRIX_TRANSP_COMPONENT;
    RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Entrywise images, in particular under ring homomorphisms.                 *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_MAP_ID = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a.
        a IN rmatrix r s t ==> rmatrix_map (\x. x) s t a = a`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[rmatrix_map; RMATRIX_EQ_RESTRICTION]);;

let RMATRIX_MAP_1 = prove
 (`!(r:A ring) (r':B ring) f (s:K->bool).
        ring_homomorphism(r,r') f
        ==> rmatrix_map f s s (rmatrix_1 r s) = rmatrix_1 r' s`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_map; rmatrix_1] THEN
 ASM_SMT_TAC[RMATRIX_1_COMPONENT;
    RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

let RMATRIX_MAP_DIAGONAL = prove
 (`!(r:A ring) (r':B ring) f (s:K->bool) d.
        ring_homomorphism(r,r') f
        ==> rmatrix_map f s s (rmatrix_diagonal r s d) =
            rmatrix_diagonal r' s (f o d)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_map; rmatrix_diagonal] THEN
  ASM_SMT_TAC[RMATRIX_DIAGONAL_COMPONENT; o_THM; RING_HOMOMORPHISM_0]);;

let RMATRIX_MAP_MUL = prove
 (`!(r:A ring) (r':B ring) f (s:K->bool) (t:L->bool) (u:M->bool) a b.
        ring_homomorphism(r,r') f /\ FINITE t /\
        a IN rmatrix r s t /\ b IN rmatrix r t u
        ==> rmatrix_map f s u (rmatrix_mul r s t u a b) =
            rmatrix_mul r' s t u (rmatrix_map f s t a) (rmatrix_map f t u b)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_map; rmatrix_mul] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\k:L. ring_mul (r:A ring) (a (i:K) k) (b k (j:M))`; `t:L->bool`] o
   MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; o_THM; RMATRIX_MAP_COMPONENT;
    RING_HOMOMORPHISM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Involutions of a ring, and the adjoint of a matrix: the transpose with    *)
(* a map c applied to the entries.                                           *)
(* ------------------------------------------------------------------------- *)

let ring_involution = new_definition
 `ring_involution (r:A ring) (c:A->A) <=>
        ring_homomorphism(r,r) c /\
        !x. x IN ring_carrier r ==> c(c x) = x`;;

let RMATRIX_ADJOINT_1 = prove
 (`!(r:A ring) c (s:K->bool).
        ring_homomorphism(r,r) c
        ==> rmatrix_adjoint c s s (rmatrix_1 r s) = rmatrix_1 r s`,
  SIMP_TAC[rmatrix_adjoint; RMATRIX_TRANSP_1; RMATRIX_MAP_1]);;

let RMATRIX_ADJOINT_MUL = prove
 (`!(r:A ring) c (s:K->bool) (t:L->bool) (u:M->bool) a b.
        ring_homomorphism(r,r) c /\ FINITE t /\
        a IN rmatrix r s t /\ b IN rmatrix r t u
        ==> rmatrix_adjoint c s u (rmatrix_mul r s t u a b) =
            rmatrix_mul r u t s (rmatrix_adjoint c t u b)
                                (rmatrix_adjoint c s t a)`,
  ASM_SMT_TAC[rmatrix_adjoint; RMATRIX_TRANSP_MUL; RMATRIX_MAP_MUL;
    RMATRIX_TRANSP]);;

let RMATRIX_ADJOINT_ADJOINT = prove
 (`!(r:A ring) c (s:K->bool) (t:L->bool) a.
        (!x. x IN ring_carrier r ==> c(c x) = x) /\ a IN rmatrix r s t
        ==> rmatrix_adjoint c t s (rmatrix_adjoint c s t a) = a`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[rmatrix_adjoint; rmatrix_map; rmatrix_transp;
    RMATRIX_EQ_RESTRICTION; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Hermitian matrices.                                                       *)
(* ------------------------------------------------------------------------- *)

let rmatrix_hermitian = new_definition
 `rmatrix_hermitian (r:A ring) (c:A->A) (s:K->bool) (h:K->K->A) <=>
        h IN rmatrix r s s /\ rmatrix_adjoint c s s h = h`;;

let RMATRIX_HERMITIAN_IMP_RMATRIX = prove
 (`!(r:A ring) c (s:K->bool) h.
        rmatrix_hermitian r c s h ==> h IN rmatrix r s s`,
  SIMP_TAC[rmatrix_hermitian]);;

let RMATRIX_HERMITIAN_COMPONENT = prove
 (`!(r:A ring) c (s:K->bool) h i j.
        rmatrix_hermitian r c s h /\ i IN s /\ j IN s
        ==> c(h i j) = h j i`,
  ASM_SMT_TAC[rmatrix_hermitian; RMATRIX_ADJOINT_COMPONENT]);;

let RMATRIX_HERMITIAN_DIAGONAL = prove
 (`!(r:A ring) c (s:K->bool) d.
        ring_homomorphism(r,r) c /\
        (!i. i IN s ==> d i IN ring_carrier r /\ c(d i) = d i)
        ==> rmatrix_hermitian r c s (rmatrix_diagonal r s d)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rmatrix_hermitian; RMATRIX_DIAGONAL;
    rmatrix_adjoint; RMATRIX_TRANSP_DIAGONAL] THEN
  ASM_SIMP_TAC[RMATRIX_MAP_DIAGONAL; rmatrix_diagonal; RMATRIX_RESTRICTION_EQ;
    o_THM]);;

let RMATRIX_HERMITIAN_CONGRUENCE = prove
 (`!(r:A ring) c (s:K->bool) (t:L->bool) h x.
        ring_involution r c /\ FINITE s /\
        rmatrix_hermitian r c s h /\ x IN rmatrix r s t
        ==> rmatrix_hermitian r c t
             (rmatrix_mul r t s t (rmatrix_adjoint c s t x)
                                  (rmatrix_mul r s s t h x))`,
  ASM_SMT_TAC[ring_involution; rmatrix_hermitian; RMATRIX_MUL; RMATRIX_ADJOINT;
    RMATRIX_ADJOINT_ADJOINT; RMATRIX_ADJOINT_MUL; RMATRIX_MUL_ASSOC;
    RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Determinants of square matrices.                                          *)
(* ------------------------------------------------------------------------- *)

let RING_DET_RMATRIX_MUL = prove
 (`!(r:A ring) (s:K->bool) a b.
        FINITE s /\ a IN rmatrix r s s /\ b IN rmatrix r s s
        ==> ring_det r s (rmatrix_mul r s s s a b) =
            ring_mul r (ring_det r s a) (ring_det r s b)`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  ASM_SMT_TAC[RING_DET_EQ; RMATRIX_MUL_COMPONENT; RING_DET_MUL]);;

let RING_DET_RMATRIX_1 = prove
 (`!(r:A ring) (s:K->bool).
        FINITE s ==> ring_det r s (rmatrix_1 r s) = ring_1 r`,
  ASM_SMT_TAC[RING_DET_EQ; RMATRIX_1_COMPONENT; RING_DET_I]);;

let RING_DET_RMATRIX_TRANSP = prove
 (`!(r:A ring) (s:K->bool) a.
        FINITE s ==> ring_det r s (rmatrix_transp s s a) = ring_det r s a`,
  ASM_SMT_TAC[RING_DET_EQ; RMATRIX_TRANSP_COMPONENT; RING_DET_TRANSP]);;

let RING_DET_RMATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) f (s:K->bool) a.
        ring_homomorphism(r,r') f /\ FINITE s /\ a IN rmatrix r s s
        ==> ring_det r' s (rmatrix_map f s s a) = f(ring_det r s a)`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_det (r':B ring) s (\(i:K) (j:K). (f:A->B) (a i j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN SIMP_TAC[RMATRIX_MAP_COMPONENT];
    ASM_SMT_TAC[RING_DET_HOMOMORPHISM]]);;

let RING_DET_RMATRIX_ADJOINT = prove
 (`!(r:A ring) c (s:K->bool) a.
        ring_homomorphism(r,r) c /\ FINITE s /\ a IN rmatrix r s s
        ==> ring_det r s (rmatrix_adjoint c s s a) = c(ring_det r s a)`,
  ASM_SMT_TAC[rmatrix_adjoint; RING_DET_RMATRIX_MAP; RMATRIX_TRANSP;
    RING_DET_RMATRIX_TRANSP]);;

let RING_DET_RMATRIX_DIAGONAL = prove
 (`!(r:A ring) (s:K->bool) d.
        FINITE s
        ==> ring_det r s (rmatrix_diagonal r s d) = ring_product r s d`,
  ASM_SMT_TAC[RING_DET_DIAGONAL; RMATRIX_DIAGONAL_COMPONENT;
              RING_PRODUCT_EQ]);;

let RING_DET_SUBRING_GENERATED = prove
 (`!(r:A ring) h (s:K->bool) a.
        h subring_of r /\ FINITE s /\
        (!i j. i IN s /\ j IN s ==> a i j IN h)
        ==> ring_det (subring_generated r h) s a = ring_det r s a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (r:A ring) h`; `r:A ring`; `\x:A. x`;
    `s:K->bool`; `a:K->K->A`] RING_DET_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; ETA_AX;
    RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_ID]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a matrix whose determinant is a unit.                      *)
(* ------------------------------------------------------------------------- *)

let rmatrix_inv = new_definition
 `rmatrix_inv (r:A ring) (s:K->bool) (a:K->K->A) =
        RESTRICTION s (\i. RESTRICTION s
          (\j. ring_mul r (ring_inv r (ring_det r s a))
                          (ring_cofactor r s a j i)))`;;

let RMATRIX_INV_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) a i j.
        i IN s /\ j IN s
        ==> rmatrix_inv r s a i j =
            ring_mul r (ring_inv r (ring_det r s a))
                       (ring_cofactor r s a j i)`,
  SIMP_TAC[rmatrix_inv; RESTRICTION]);;

let RMATRIX_INV = prove
 (`!(r:A ring) (s:K->bool) a. rmatrix_inv r s a IN rmatrix r s s`,
  SIMP_TAC[rmatrix_inv; RMATRIX_RESTRICTION; RING_MUL; RING_INV; RING_DET;
    RING_COFACTOR]);;

let RMATRIX_MUL_RINV = prove
 (`!(r:A ring) (s:K->bool) a.
        FINITE s /\ a IN rmatrix r s s /\ ring_unit r (ring_det r s a)
        ==> rmatrix_mul r s s s a (rmatrix_inv r s a) = rmatrix_1 r s`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_1] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k:K`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (r:A ring) (ring_inv r (ring_det r s (a:K->K->A)))
      (ring_sum r s
         (\j:K. ring_mul r (a (i:K) j) (ring_cofactor r s a (k:K) j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_LMUL; RING_INV; RING_DET; RING_MUL; RING_COFACTOR;
     RING_SUM_EQ; RMATRIX_INV_COMPONENT; RING_MUL_AC];
    ASM_SMT_TAC[RING_DET_ADJUGATE_ROWS; RING_MUL_LINV; RING_MUL_RZERO;
      RING_INV; RING_DET]]);;

let RMATRIX_MUL_LINV = prove
 (`!(r:A ring) (s:K->bool) a.
        FINITE s /\ a IN rmatrix r s s /\ ring_unit r (ring_det r s a)
        ==> rmatrix_mul r s s s (rmatrix_inv r s a) a = rmatrix_1 r s`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_mul; rmatrix_1] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k:K`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (r:A ring) (ring_inv r (ring_det r s (a:K->K->A)))
      (ring_sum r s
         (\j:K. ring_mul r (ring_cofactor r s a j (i:K)) (a j (k:K))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_LMUL; RING_INV; RING_DET; RING_MUL; RING_COFACTOR;
     RING_SUM_EQ; RMATRIX_INV_COMPONENT; RING_MUL_AC];
    ASM_SMT_TAC[RING_DET_ADJUGATE_COLUMNS; RING_MUL_LINV; RING_MUL_RZERO;
      RING_INV; RING_DET]]);;

let RING_DET_RMATRIX_INV = prove
 (`!(r:A ring) (s:K->bool) a.
        FINITE s /\ a IN rmatrix r s s /\ ring_unit r (ring_det r s a)
        ==> ring_det r s (rmatrix_inv r s a) = ring_inv r (ring_det r s a)`,
  ASM_SMT_TAC[RING_DET_RMATRIX_MUL; RMATRIX_INV; RMATRIX_MUL_LINV;
    RING_DET_RMATRIX_1; RING_LINV_UNIQUE; RING_DET]);;

let RMATRIX_RINV_UNIQUE = prove
 (`!(r:A ring) (s:K->bool) a b.
        FINITE s /\ a IN rmatrix r s s /\ b IN rmatrix r s s /\
        rmatrix_mul r s s s a b = rmatrix_1 r s
        ==> ring_unit r (ring_det r s a) /\ b = rmatrix_inv r s a`,
  ASM_SMT_TAC[RING_DET_RMATRIX_MUL; RING_DET_RMATRIX_1; RING_MUL_IMP_UNITS;
    RING_DET; RMATRIX_MUL_LINV; RMATRIX_MUL_LID; RMATRIX_MUL_ASSOC;
    RMATRIX_INV; RMATRIX_MUL_RID]);;

let RMATRIX_LINV_UNIQUE = prove
 (`!(r:A ring) (s:K->bool) a b.
        FINITE s /\ a IN rmatrix r s s /\ b IN rmatrix r s s /\
        rmatrix_mul r s s s b a = rmatrix_1 r s
        ==> ring_unit r (ring_det r s a) /\ b = rmatrix_inv r s a`,
  ASM_SMT_TAC[RING_DET_RMATRIX_MUL; RING_DET_RMATRIX_1; RING_MUL_IMP_UNITS;
    RING_DET; RMATRIX_MUL_RINV; RMATRIX_MUL_RID; RMATRIX_MUL_ASSOC;
    RMATRIX_INV; RMATRIX_MUL_LID]);;

let RMATRIX_LEFT_INVERTIBLE = prove
 (`!(r:A ring) (s:K->bool) a.
        FINITE s /\ a IN rmatrix r s s
        ==> ((?b. b IN rmatrix r s s /\
                  rmatrix_mul r s s s b a = rmatrix_1 r s) <=>
             ring_unit r (ring_det r s a))`,
  ASM_SMT_TAC[RMATRIX_LINV_UNIQUE; RMATRIX_INV; RMATRIX_MUL_LINV]);;

let RMATRIX_INV_1 = prove
 (`!(r:A ring) (s:K->bool).
        FINITE s ==> rmatrix_inv r s (rmatrix_1 r s) = rmatrix_1 r s`,
  ASM_SMT_TAC[RMATRIX_RINV_UNIQUE; RMATRIX_1; RMATRIX_MUL_LID]);;

let RMATRIX_INV_INV = prove
 (`!(r:A ring) (s:K->bool) a.
        FINITE s /\ a IN rmatrix r s s /\ ring_unit r (ring_det r s a)
        ==> rmatrix_inv r s (rmatrix_inv r s a) = a`,
  ASM_SMT_TAC[RMATRIX_RINV_UNIQUE; RMATRIX_INV; RMATRIX_MUL_LINV]);;

let RMATRIX_INV_MUL = prove
 (`!(r:A ring) (s:K->bool) a b.
        FINITE s /\
        a IN rmatrix r s s /\ ring_unit r (ring_det r s a) /\
        b IN rmatrix r s s /\ ring_unit r (ring_det r s b)
        ==> rmatrix_inv r s (rmatrix_mul r s s s a b) =
            rmatrix_mul r s s s (rmatrix_inv r s b) (rmatrix_inv r s a)`,
  ASM_SMT_TAC[RMATRIX_LINV_UNIQUE; RMATRIX_MUL; RMATRIX_MUL_ASSOC; RMATRIX_INV;
    RMATRIX_MUL_LINV; RMATRIX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The general linear group.                                                 *)
(* ------------------------------------------------------------------------- *)

let rmatrix_general_linear_group = new_definition
 `rmatrix_general_linear_group (r:A ring) (s:K->bool) =
        group({a | a IN rmatrix r s s /\ ring_unit r (ring_det r s a)},
              rmatrix_1 r s,rmatrix_inv r s,rmatrix_mul r s s s)`;;

let RMATRIX_GENERAL_LINEAR_GROUP = prove
 (`!(r:A ring) (s:K->bool).
        FINITE s
        ==> group_carrier(rmatrix_general_linear_group r s) =
              {a | a IN rmatrix r s s /\ ring_unit r (ring_det r s a)} /\
            group_id(rmatrix_general_linear_group r s) = rmatrix_1 r s /\
            group_inv(rmatrix_general_linear_group r s) = rmatrix_inv r s /\
            group_mul(rmatrix_general_linear_group r s) =
              rmatrix_mul r s s s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl rmatrix_general_linear_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM rmatrix_general_linear_group] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; RMATRIX_1; RING_DET_RMATRIX_1; RING_UNIT_1;
      RMATRIX_INV; RING_DET_RMATRIX_INV; RING_UNIT_INV; RMATRIX_MUL;
      RING_DET_RMATRIX_MUL; RING_UNIT_MUL; RMATRIX_MUL_ASSOC; RMATRIX_MUL_LID;
      RMATRIX_MUL_RID; RMATRIX_MUL_LINV; RMATRIX_MUL_RINV];
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let IN_RMATRIX_GENERAL_LINEAR_GROUP = prove
 (`!(r:A ring) (s:K->bool) a.
        FINITE s
        ==> (a IN group_carrier(rmatrix_general_linear_group r s) <=>
             a IN rmatrix r s s /\ ring_unit r (ring_det r s a))`,
  SIMP_TAC[RMATRIX_GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a matrix over a subring.                                   *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_INV_SUBRING_GENERATED = prove
 (`!(r:A ring) h (s:K->bool) a.
        h subring_of r /\ FINITE s /\
        a IN rmatrix (subring_generated r h) s s /\
        ring_unit (subring_generated r h)
                  (ring_det (subring_generated r h) s a)
        ==> rmatrix_inv (subring_generated r h) s a = rmatrix_inv r s a`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rmatrix_inv; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN BINOP_TAC THENL
   [ASM_SMT_TAC[RING_INV_SUBRING_GENERATED_GEN; RING_DET_SUBRING_GENERATED;
      RMATRIX_ENTRIES; CARRIER_SUBRING_GENERATED_SUBRING];
    REWRITE_TAC[ring_cofactor; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SMT_TAC[RING_DET_SUBRING_GENERATED; subring_of; RMATRIX_ENTRIES;
      CARRIER_SUBRING_GENERATED_SUBRING]]);;

(* ------------------------------------------------------------------------- *)
(* Cancellation of a matrix against its inverse.                             *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_MUL_LINV_CANCEL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a z.
        FINITE s /\ a IN rmatrix r s s /\ ring_unit r (ring_det r s a) /\
        z IN rmatrix r s t
        ==> rmatrix_mul r s s t (rmatrix_inv r s a) (rmatrix_mul r s s t a z) =
            z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:K->bool`; `s:K->bool`; `s:K->bool`; `t:L->bool`;
    `rmatrix_inv (r:A ring) (s:K->bool) a`; `a:K->K->A`; `z:K->L->A`]
   RMATRIX_MUL_ASSOC) THEN
  ASM_REWRITE_TAC[RMATRIX_INV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_LINV; RMATRIX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Gram matrix adjoint(x) h x of the columns of x for the form h; for    *)
(* a square invertible x it is the form h in the basis x.                    *)
(* ------------------------------------------------------------------------- *)

let rmatrix_gram = new_definition
 `rmatrix_gram (r:A ring) (c:A->A) (s:K->bool) (t:L->bool)
               (h:K->K->A) (x:K->L->A) =
        rmatrix_mul r t s t (rmatrix_adjoint c s t x)
                            (rmatrix_mul r s s t h x)`;;

let RMATRIX_GRAM = prove
 (`!(r:A ring) c (s:K->bool) (t:L->bool) h x.
        rmatrix_gram r c s t h x IN rmatrix r t t`,
  REWRITE_TAC[rmatrix_gram; RMATRIX_MUL]);;

let RMATRIX_HERMITIAN_GRAM = prove
 (`!(r:A ring) c (s:K->bool) (t:L->bool) h x.
        ring_involution r c /\ FINITE s /\
        rmatrix_hermitian r c s h /\ x IN rmatrix r s t
        ==> rmatrix_hermitian r c t (rmatrix_gram r c s t h x)`,
  REWRITE_TAC[rmatrix_gram; RMATRIX_HERMITIAN_CONGRUENCE]);;

(* ------------------------------------------------------------------------- *)
(* Vectors indexed by a set, and the action of matrices on them.             *)
(* ------------------------------------------------------------------------- *)

let rvector = new_definition
 `rvector (r:A ring) (s:K->bool) = cartesian_product s (\i. ring_carrier r)`;;

let IN_RVECTOR = prove
 (`!(r:A ring) (s:K->bool) v.
        v IN rvector r s <=>
        EXTENSIONAL s v /\ !i. i IN s ==> v i IN ring_carrier r`,
  REWRITE_TAC[rvector; IN_CARTESIAN_PRODUCT]);;

let RVECTOR_EQ = prove
 (`!(r:A ring) (s:K->bool) u v.
        u IN rvector r s /\ v IN rvector r s /\ (!i. i IN s ==> u i = v i)
        ==> u = v`,
  ASM_SMT_TAC[rvector; CARTESIAN_PRODUCT_EQ_MEMBERS]);;

let RVECTOR_RESTRICTION = prove
 (`!(r:A ring) (s:K->bool) f.
        RESTRICTION s f IN rvector r s <=>
        !i. i IN s ==> f i IN ring_carrier r`,
  REWRITE_TAC[rvector; RESTRICTION_IN_CARTESIAN_PRODUCT]);;

let RVECTOR_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool).
        FINITE s ==> group_carrier(FST(free_module r s)) = rvector r s`,
  SIMP_TAC[FREE_MODULE_ALT; SUM_GROUP_EQ_PRODUCT_GROUP; PRODUCT_GROUP;
           RING_ADDITIVE_GROUP; rvector]);;

let rmatrix_apply = new_definition
 `rmatrix_apply (r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) (v:L->A) =
        RESTRICTION s (\i. ring_sum r t (\j. ring_mul r (a i j) (v j)))`;;

let RMATRIX_APPLY_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a v i.
        i IN s
        ==> rmatrix_apply r s t a v i =
            ring_sum r t (\j. ring_mul r (a i j) (v j))`,
  SIMP_TAC[rmatrix_apply; RESTRICTION]);;

let RMATRIX_APPLY = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a v.
        rmatrix_apply r s t a v IN rvector r s`,
  REWRITE_TAC[rmatrix_apply; RVECTOR_RESTRICTION; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* A vector as a matrix with one column, indexed by the type 1. This turns   *)
(* the action on vectors into a matrix product.                              *)
(* ------------------------------------------------------------------------- *)

let rmatrix_column = new_definition
 `rmatrix_column (s:K->bool) (v:K->A) =
        RESTRICTION s (\i. RESTRICTION (:1) (\j. v i))`;;

let RMATRIX_COLUMN_COMPONENT = prove
 (`!(s:K->bool) (v:K->A) i j. i IN s ==> rmatrix_column s v i j = v i`,
  SIMP_TAC[rmatrix_column; RESTRICTION; IN_UNIV]);;

let RMATRIX_COLUMN = prove
 (`!(r:A ring) (s:K->bool) v.
        v IN rvector r s ==> rmatrix_column s v IN rmatrix r s (:1)`,
  ASM_SIMP_TAC[rmatrix_column; RMATRIX_RESTRICTION; IN_RVECTOR]);;

let RMATRIX_COLUMN_EQ = prove
 (`!(r:A ring) (s:K->bool) u v.
        u IN rvector r s /\ v IN rvector r s
        ==> (rmatrix_column s u = rmatrix_column s v <=> u = v)`,
  ASM_SMT_TAC[RVECTOR_EQ; RMATRIX_COLUMN_COMPONENT]);;

let RMATRIX_COLUMN_APPLY = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a v.
        rmatrix_column s (rmatrix_apply r s t a v) =
        rmatrix_mul r s t (:1) a (rmatrix_column t v)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC BINOP_CONV [rmatrix_column; rmatrix_mul] THEN
  REWRITE_TAC[RMATRIX_RESTRICTION_EQ; IN_UNIV] THEN
  ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; RING_SUM_EQ;
              RMATRIX_COLUMN_COMPONENT]);;

let RMATRIX_APPLY_MUL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b v.
        FINITE t /\ FINITE u /\
        a IN rmatrix r s t /\ b IN rmatrix r t u /\ v IN rvector r u
        ==> rmatrix_apply r s u (rmatrix_mul r s t u a b) v =
            rmatrix_apply r s t a (rmatrix_apply r t u b v)`,
  ASM_SMT_TAC[RMATRIX_COLUMN_EQ; RMATRIX_APPLY; RMATRIX_COLUMN_APPLY;
    RMATRIX_MUL_ASSOC; RMATRIX_COLUMN]);;

let RMATRIX_APPLY_1 = prove
 (`!(r:A ring) (s:K->bool) v.
        v IN rvector r s ==> rmatrix_apply r s s (rmatrix_1 r s) v = v`,
  ASM_SMT_TAC[RMATRIX_COLUMN_EQ; RMATRIX_APPLY; RMATRIX_COLUMN_APPLY;
    RMATRIX_MUL_LID; RMATRIX_COLUMN]);;

(* ------------------------------------------------------------------------- *)
(* The sesquilinear form of a square matrix h.                               *)
(* ------------------------------------------------------------------------- *)

let rmatrix_form = new_definition
 `rmatrix_form (r:A ring) (c:A->A) (s:K->bool) (h:K->K->A)
               (u:K->A) (v:K->A) =
        ring_sum r s
         (\i. ring_mul r (c(u i))
                (ring_sum r s (\j. ring_mul r (h i j) (v j))))`;;

let RMATRIX_FORM_COLUMN = prove
 (`!(r:A ring) c (s:K->bool) h u v.
        rmatrix_mul r (:1) s (:1)
          (rmatrix_adjoint c s (:1) (rmatrix_column s u))
          (rmatrix_mul r s s (:1) h (rmatrix_column s v)) one one =
        rmatrix_form r c s h u v`,
  REPEAT GEN_TAC THEN SIMP_TAC[rmatrix_form; RMATRIX_MUL_COMPONENT;
    IN_UNIV] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RMATRIX_ADJOINT_COMPONENT;
    RMATRIX_COLUMN_COMPONENT; RING_SUM_EQ]);;

let RMATRIX_FORM_APPLY = prove
 (`!(r:A ring) c (s:K->bool) (t:L->bool) h x u v.
        ring_homomorphism(r,r) c /\ FINITE s /\ FINITE t /\
        h IN rmatrix r s s /\ x IN rmatrix r s t /\
        u IN rvector r t /\ v IN rvector r t
        ==> rmatrix_form r c s h (rmatrix_apply r s t x u)
                                 (rmatrix_apply r s t x v) =
            rmatrix_form r c t (rmatrix_gram r c s t h x) u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RMATRIX_FORM_COLUMN] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN ASM_SMT_TAC[RMATRIX_COLUMN_APPLY;
    RMATRIX_ADJOINT_MUL; RMATRIX_COLUMN; rmatrix_gram; RMATRIX_MUL_ASSOC;
    RMATRIX_MUL; RMATRIX_ADJOINT; RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Block diagonal sums: a1 on s1 x t1, a2 on s2 x t2 and zero elsewhere on   *)
(* (s1 UNION s2) x (t1 UNION t2), for disjoint index sets.                   *)
(* ------------------------------------------------------------------------- *)

let rmatrix_direct_sum = new_definition
 `rmatrix_direct_sum (r:A ring) (s1:K->bool) (t1:L->bool)
                     (s2:K->bool) (t2:L->bool) (a1:K->L->A) (a2:K->L->A) =
        RESTRICTION (s1 UNION s2) (\i. RESTRICTION (t1 UNION t2)
          (\j. if i IN s1 /\ j IN t1 then a1 i j
               else if i IN s2 /\ j IN t2 then a2 i j
               else ring_0 r))`;;

let RMATRIX_DIRECT_SUM_COMPONENT = prove
 (`!(r:A ring) (s1:K->bool) (t1:L->bool) s2 t2 a1 a2 i j.
        i IN s1 UNION s2 /\ j IN t1 UNION t2
        ==> rmatrix_direct_sum r s1 t1 s2 t2 a1 a2 i j =
            if i IN s1 /\ j IN t1 then a1 i j
            else if i IN s2 /\ j IN t2 then a2 i j
            else ring_0 r`,
  SIMP_TAC[rmatrix_direct_sum; RESTRICTION]);;

let RMATRIX_DIRECT_SUM_COMPONENT_1 = prove
 (`!(r:A ring) (s1:K->bool) (t1:L->bool) s2 t2 a1 a2 i j.
        i IN s1 /\ j IN t1
        ==> rmatrix_direct_sum r s1 t1 s2 t2 a1 a2 i j = a1 i j`,
  SIMP_TAC[RMATRIX_DIRECT_SUM_COMPONENT; IN_UNION]);;

let RMATRIX_DIRECT_SUM_COMPONENT_2 = prove
 (`!(r:A ring) (s1:K->bool) (t1:L->bool) s2 t2 a1 a2 i j.
        DISJOINT s1 s2 /\ i IN s2 /\ j IN t2
        ==> rmatrix_direct_sum r s1 t1 s2 t2 a1 a2 i j = a2 i j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((i:K) IN s1)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[RMATRIX_DIRECT_SUM_COMPONENT; IN_UNION]]);;

let RMATRIX_DIRECT_SUM_COMPONENT_0 = prove
 (`!(r:A ring) (s1:K->bool) (t1:L->bool) s2 t2 a1 a2 i j.
        DISJOINT s1 s2 /\ DISJOINT t1 t2 /\
        (i IN s1 /\ j IN t2 \/ i IN s2 /\ j IN t1)
        ==> rmatrix_direct_sum r s1 t1 s2 t2 a1 a2 i j = ring_0 r`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `~((j:L) IN t1) /\ ~((i:K) IN s2)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[RMATRIX_DIRECT_SUM_COMPONENT; IN_UNION]];
    SUBGOAL_THEN `~((j:L) IN t2) /\ ~((i:K) IN s1)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[RMATRIX_DIRECT_SUM_COMPONENT; IN_UNION]]]);;

let RMATRIX_DIRECT_SUM = prove
 (`!(r:A ring) (s1:K->bool) (t1:L->bool) s2 t2 a1 a2.
        a1 IN rmatrix r s1 t1 /\ a2 IN rmatrix r s2 t2
        ==> rmatrix_direct_sum r s1 t1 s2 t2 a1 a2 IN
            rmatrix r (s1 UNION s2) (t1 UNION t2)`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  REWRITE_TAC[rmatrix_direct_sum; RMATRIX_RESTRICTION] THEN
  ASM_SMT_TAC[RING_0]);;

let RING_DET_RMATRIX_DIRECT_SUM = prove
 (`!(r:A ring) (s1:K->bool) s2 a1 a2.
        FINITE s1 /\ FINITE s2 /\ DISJOINT s1 s2 /\
        a1 IN rmatrix r s1 s1 /\ a2 IN rmatrix r s2 s2
        ==> ring_det r (s1 UNION s2)
              (rmatrix_direct_sum r s1 s1 s2 s2 a1 a2) =
            ring_mul r (ring_det r s1 a1) (ring_det r s2 a2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s1:K->bool`; `s2:K->bool`;
    `rmatrix_direct_sum (r:A ring) (s1:K->bool) s1 s2 s2 a1 a2`]
   RING_DET_BLOCK_TRIANGULAR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_ENTRY THEN
      MAP_EVERY EXISTS_TAC [`s1 UNION s2:K->bool`; `s1 UNION s2:K->bool`] THEN
      ASM_SIMP_TAC[RMATRIX_DIRECT_SUM];
      ASM_SMT_TAC[RMATRIX_DIRECT_SUM_COMPONENT_0]];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN ASM_SMT_TAC[RING_DET_EQ; RMATRIX_DIRECT_SUM_COMPONENT_1;
    RMATRIX_DIRECT_SUM_COMPONENT_2]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing along maps f and g of the index sets: a matrix over            *)
(* IMAGE f s and IMAGE g t gives one over s and t. For f and g injective on  *)
(* s and t this is a bijection that respects all the operations.             *)
(* ------------------------------------------------------------------------- *)

let rmatrix_reindex = new_definition
 `rmatrix_reindex (f:P->K) (g:Q->L) (s:P->bool) (t:Q->bool) (a:K->L->A) =
        RESTRICTION s (\i. RESTRICTION t (\j. a (f i) (g j)))`;;

let RMATRIX_REINDEX_COMPONENT = prove
 (`!(f:P->K) (g:Q->L) s t (a:K->L->A) i j.
        i IN s /\ j IN t ==> rmatrix_reindex f g s t a i j = a (f i) (g j)`,
  SIMP_TAC[rmatrix_reindex; RESTRICTION]);;

let RMATRIX_REINDEX = prove
 (`!(r:A ring) (f:P->K) (g:Q->L) s t a.
        a IN rmatrix r (IMAGE f s) (IMAGE g t)
        ==> rmatrix_reindex f g s t a IN rmatrix r s t`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  ASM_SIMP_TAC[rmatrix_reindex; RMATRIX_RESTRICTION; FUN_IN_IMAGE]);;

let RMATRIX_REINDEX_1 = prove
 (`!(r:A ring) (f:P->K) s.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> rmatrix_reindex f f s s (rmatrix_1 r (IMAGE f s)) =
            rmatrix_1 r s`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_reindex; rmatrix_1] THEN
  ASM_SMT_TAC[RMATRIX_1_COMPONENT; FUN_IN_IMAGE]);;

let RMATRIX_REINDEX_MUL = prove
 (`!(r:A ring) (f:P->K) (g:Q->L) (k:N->M) s t u a b.
        (!x y. x IN t /\ y IN t /\ g x = g y ==> x = y)
        ==> rmatrix_reindex f k s u
              (rmatrix_mul r (IMAGE f s) (IMAGE g t) (IMAGE k u) a b) =
            rmatrix_mul r s t u (rmatrix_reindex f g s t a)
                                (rmatrix_reindex g k t u b)`,
  RMATRIX_RESTRICTION_EQ_TAC [rmatrix_reindex; rmatrix_mul] THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; FUN_IN_IMAGE; RING_SUM_IMAGE; RING_SUM_EQ;
    o_THM; RMATRIX_REINDEX_COMPONENT]);;

let RING_DET_RMATRIX_REINDEX = prove
 (`!(r:A ring) (f:P->K) s a.
        FINITE s /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> ring_det r s (rmatrix_reindex f f s s a) =
            ring_det r (IMAGE f s) a`,
  ASM_SMT_TAC[RING_DET_REINDEX; RING_DET_EQ; RMATRIX_REINDEX_COMPONENT]);;
