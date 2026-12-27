(* ========================================================================= *)
(* Identities for the pushforward of coefficients along a map (sums over the *)
(* fibers: zero, sums, homomorphisms, injective maps, maps outside the       *)
(* range, identity, bijections, composition, the first projection and        *)
(* products of maps, the adjunction with multiplication, tensor products     *)
(* and pi: RH_VIEW_PUSH_..., RH_VIEW_SUM_PUSH_MUL), and for the expansion of *)
(* a view (the encoding is injective on a separating view, the layout of a   *)
(* view pulls back to the view and has the same support; expansion of zero,  *)
(* of sums and homomorphic images; values at encodings and off the range:    *)
(* RH_VIEW_SEPARATES_INJECTIVE, RH_VIEW_COMAP_ENCODE, RH_VIEW_SUPP_LAYOUT,   *)
(* RH_VIEW_EXPAND_..., RH_VIEW_SEPARATES_EXPAND_...).                        *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_expansion.ml).              *)
(* - The pushforward is rh_view_push k X f TT for a domain X:B->bool (any    *)
(*   type B) and coefficients in a ring k:A ring: the ring sum of TT over    *)
(*   the fiber. Identities between pushforwards are stated pointwise.        *)
(*   RH_VIEW_PUSH_APPLY_FILTER is the definition (any X).                    *)
(* - FINITE X is assumed where the statement needs it (sums of sums,         *)
(*   distributivity); ring sums ignore values outside the carrier, so        *)
(*   statements that use ring operations on the values (RH_VIEW_PUSH_HOM,    *)
(*   RH_VIEW_SUM_PUSH_MUL, RH_VIEW_PUSH_TMUL, _PUSH_TPI) or recover a value  *)
(*   (RH_VIEW_PUSH_INJECTIVE, _PUSH_ID, _PUSH_EQUIV,                         *)
(*   RH_VIEW_SEPARATES_EXPAND_ENCODE, _SEPARATES_EXPAND_EQ_ZERO) assume the  *)
(*   values of TT on the domain in the carrier.                              *)
(* - Injectivity of f is injectivity on the domain X; a bijection is         *)
(*   BIJ e X Y with an explicit inverse e'; the range of f is IMAGE f X;     *)
(*   RH_VIEW_PUSH_PUSH assumes that f maps X into the intermediate domain Y. *)
(* - Products: the product of X and Y is the format ixprod X Y, the          *)
(*   projections are ixfst and ixsnd, the product of the maps f and g is     *)
(*   \p. ixpair (f (ixfst p)) (g (ixsnd p)); identities on the product       *)
(*   target are stated at the codes ixpair a b (the pushforward vanishes off *)
(*   the codes). The product over an index set is ixpi J A over a finite     *)
(*   index set J of any type, with the map                                   *)
(*   \x. ixfun J (\i. f i (ixapp J x i)), stated at the codes ixfun J g.     *)
(* - The homomorphisms of RH_VIEW_PUSH_HOM and RH_VIEW_EXPAND_HOM are ring   *)
(*   homomorphisms.                                                          *)
(* - The range of the encoding is                                            *)
(*   IMAGE (rh_view_encode V) (rh_view_carrier V). RH_VIEW_COMAP_ENCODE      *)
(*   uses the carrier of V as domain and assumes FINITE (rh_view_carrier V)  *)
(*   (layouts have finite formats, Tensor/rh_price_view_expansion.ml); so    *)
(*   does RH_VIEW_SUPP_LAYOUT. RH_VIEW_SEPARATES_EXPAND_EQ_ZERO (the         *)
(*   expansion of TT is zero iff TT is) compares the tensors on              *)
(*   rh_view_space V and on the carrier of V.                                *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/rh_price_view_basic.ml";;
needs "Tensor/rh_price_view_expansion.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pushforward along a map.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_PUSH_CARRIER_LEMMA = prove
 (`!(k:A ring) (s:B->bool) f.
        ring_sum k s f =
        ring_sum k s (\x. if f x IN ring_carrier k then f x else ring_0 k)`,
  REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET; RING_SUM_RESTRICT]);;

let RH_VIEW_RING_SUM_SWAP_LEMMA = prove
 (`!(k:A ring) (s:B->bool) (t:C->bool) f.
        FINITE s /\ FINITE t
        ==> ring_sum k s (\i. ring_sum k t (f i)) =
            ring_sum k t (\j. ring_sum k s (\i. f i j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
     `\i j. if (f:B->C->A) i j IN ring_carrier k then f i j else ring_0 k`;
     `s:B->bool`; `t:C->bool`] RING_SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `(a:A) = a' /\ (b:A) = b' ==> a' = b' ==> a = b`) THEN
  ASM_SMT_TAC[RING_SUM_EQ; RH_VIEW_PUSH_CARRIER_LEMMA]);;

let RH_VIEW_PUSH_GROUP_LEMMA = prove
 (`!(k:A ring) (s:B->bool) (t:C->bool) f g.
        FINITE s /\ (!x. x IN s ==> f x IN t)
        ==> ring_sum k t (\y. ring_sum k {x | x IN s /\ f x = y} g) =
            ring_sum k s g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B->C`; `g:B->A`; `s:B->bool`]
    RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
   [ASM SET_TAC[];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `{x:B | x IN s /\ (f:B->C) x = y} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[RING_SUM_CLAUSES]]]);;

let RH_VIEW_PUSH_APPLY_FILTER = prove
 (`!(k:A ring) (X:B->bool) (f:B->C) TT y.
        rh_view_push k X f TT y = ring_sum k {x | x IN X /\ f x = y} TT`,
  REWRITE_TAC[rh_view_push]);;

let RH_VIEW_PUSH_APPLY = prove
 (`!(k:A ring) (X:B->bool) (f:B->C) TT y.
        rh_view_push k X f TT y =
        ring_sum k X (\x. if f x = y then TT x else ring_0 k)`,
  REWRITE_TAC[rh_view_push; RING_SUM_RESTRICT_SET]);;

let RH_VIEW_PUSH_ZERO = prove
 (`!(k:A ring) (X:B->bool) (f:B->C) y.
        rh_view_push k X f (\x. ring_0 k) y = ring_0 k`,
  REWRITE_TAC[rh_view_push; RING_SUM_0]);;

let RH_VIEW_PUSH_SUM = prove
 (`!(k:A ring) (X:B->bool) (f:B->C) (s:D->bool) (TT:D->B->A) y.
        FINITE X /\ FINITE s
        ==> rh_view_push k X f (\x. ring_sum k s (\i. TT i x)) y =
            ring_sum k s (\i. rh_view_push k X f (TT i) y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_VIEW_RING_SUM_SWAP_LEMMA o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; ETA_AX]);;

let RH_VIEW_PUSH_HOM = prove
 (`!(k:A ring) (k':E ring) (h:A->E) (X:B->bool) (f:B->C) TT y.
        ring_homomorphism (k,k') h /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k)
        ==> rh_view_push k' X f (\x. h (TT x)) y = h (rh_view_push k X f TT y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`TT:B->A`; `{x:B | x IN X /\ (f:B->C) x = y}`] o
    MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; o_DEF]);;

let RH_VIEW_PUSH_INJECTIVE = prove
 (`!(k:A ring) (X:B->bool) (f:B->C) TT x.
        (!x y. x IN X /\ y IN X /\ f x = f y ==> x = y) /\
        x IN X /\ TT x IN ring_carrier k
        ==> rh_view_push k X f TT (f x) = TT x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  SUBGOAL_THEN `{y:B | y IN X /\ (f:B->C) y = f x} = {x}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[RING_SUM_SING]]);;

let RH_VIEW_PUSH_APPLY_NE_ZERO = prove
 (`!(k:A ring) (X:B->bool) (f:B->C) TT y.
        ~(rh_view_push k X f TT y = ring_0 k)
        ==> ?x. x IN X /\ f x = y /\ TT x IN ring_carrier k /\
                ~(TT x = ring_0 k)`,
  ASM_SMT_TAC[rh_view_push; RING_SUM_EQ_0]);;

let RH_VIEW_PUSH_OF_NOT_MEM = prove
 (`!(k:A ring) (X:B->bool) (f:B->C) TT y.
        ~(y IN IMAGE f X) ==> rh_view_push k X f TT y = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  SUBGOAL_THEN `{x:B | x IN X /\ (f:B->C) x = y} = {}` SUBST1_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[RING_SUM_CLAUSES]]);;

let RH_VIEW_PUSH_ID = prove
 (`!(k:A ring) (X:B->bool) TT x.
        x IN X /\ TT x IN ring_carrier k
        ==> rh_view_push k X (\x. x) TT x = TT x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  SUBGOAL_THEN `{y:B | y IN X /\ y = x} = {x}` SUBST1_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[RING_SUM_SING]]);;

let RH_VIEW_PUSH_EQUIV = prove
 (`!(k:A ring) (X:B->bool) (Y:C->bool) (e:B->C) e' TT y.
        BIJ e X Y /\ (!y. y IN Y ==> e' y IN X /\ e (e' y) = y) /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\ y IN Y
        ==> rh_view_push k X e TT y = TT (e' y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  SUBGOAL_THEN `{x:B | x IN X /\ (e:B->C) x = y} = {e' y}` SUBST1_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ];
    REWRITE_TAC[RING_SUM_SING] THEN ASM_MESON_TAC[]]);;

let RH_VIEW_PUSH_PUSH = prove
 (`!(k:A ring) (X:B->bool) (Y:C->bool) (f:B->C) (g:C->D) TT z.
        FINITE X /\ (!x. x IN X ==> f x IN Y)
        ==> rh_view_push k Y g (rh_view_push k X f TT) z =
            rh_view_push k X (\x. g (f x)) TT z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  MP_TAC(ISPECL [`k:A ring`; `{x:B | x IN X /\ (g:C->D) ((f:B->C) x) = z}`;
                 `{y:C | y IN Y /\ (g:C->D) y = z}`; `f:B->C`; `TT:B->A`]
    RH_VIEW_PUSH_GROUP_LEMMA) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  ASM_SMT_TAC[EXTENSION]);;

let RH_VIEW_PUSH_FST = prove
 (`!(k:A ring) X Y (TT:idx->A) x.
        x IN X
        ==> rh_view_push k (ixprod X Y) ixfst TT x =
            ring_sum k Y (\y. TT (ixpair x y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  SUBGOAL_THEN `{p:idx | p IN ixprod X Y /\ ixfst p = x} =
                IMAGE (\y:idx. ixpair x y) Y` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; TR_BASIC_IN_IXPROD] THEN
    ASM_MESON_TAC[TR_BASIC_IXPAIR];
    SIMP_TAC[RING_SUM_IMAGE; TR_BASIC_IXPAIR; o_DEF]]);;

let RH_VIEW_PUSH_PROD_LEFT = prove
 (`!(k:A ring) X Y (f:idx->idx) (TT:idx->A) a b.
        b IN Y
        ==> rh_view_push k (ixprod X Y) (\p. ixpair (f (ixfst p)) (ixsnd p)) TT
              (ixpair a b) =
            rh_view_push k X f (\x. TT (ixpair x b)) a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_push] THEN
  SUBGOAL_THEN
   `{p:idx | p IN ixprod X Y /\ ixpair (f (ixfst p)) (ixsnd p) = ixpair a b} =
    IMAGE (\x:idx. ixpair x b) {x | x IN X /\ f x = a}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; TR_BASIC_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR];
    SIMP_TAC[RING_SUM_IMAGE; TR_BASIC_IXPAIR; o_DEF]]);;

let RH_VIEW_SUM_PUSH_MUL = prove
 (`!(k:A ring) (X:B->bool) (Y:C->bool) (f:B->C) TT g.
        FINITE X /\ FINITE Y /\ (!x. x IN X ==> f x IN Y) /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!y. y IN Y ==> g y IN ring_carrier k)
        ==> ring_sum k Y (\y. ring_mul k (rh_view_push k X f TT y) (g y)) =
            ring_sum k X (\x. ring_mul k (TT x) (g (f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `X:B->bool`; `Y:C->bool`; `f:B->C`;
                 `\x:B. ring_mul k ((TT:B->A) x) ((g:C->A) (f x))`]
    RH_VIEW_PUSH_GROUP_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_view_push] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {x:B | x IN X /\ (f:B->C) x = y}
      (\x. ring_mul k ((TT:B->A) x) ((g:C->A) y))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_RMUL; FINITE_RESTRICT; IN_ELIM_THM];
    MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]]);;

let RH_VIEW_PUSH_SUM_IXPROD_LEMMA = prove
 (`!(k:A ring) X Y (h:idx->A).
        FINITE X /\ FINITE Y
        ==> ring_sum k (ixprod X Y) h =
            ring_sum k X (\x. ring_sum k Y (\y. h (ixpair x y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ixprod X Y`; `X:idx->bool`; `ixfst`; `h:idx->A`]
    RH_VIEW_PUSH_GROUP_LEMMA) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_VIEW_PUSH_FST o rand o snd) THEN
  ASM_REWRITE_TAC[rh_view_push]);;

let RH_VIEW_PUSH_TMUL = prove
 (`!(k:A ring) X Y (f:idx->idx) (g:idx->idx) TT U a b.
        FINITE X /\ FINITE Y /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!y. y IN Y ==> U y IN ring_carrier k)
        ==> rh_view_push k (ixprod X Y)
              (\p. ixpair (f (ixfst p)) (g (ixsnd p))) (tr_tensor_tmul k TT U)
              (ixpair a b) =
            tr_tensor_tmul k (rh_view_push k X f TT) (rh_view_push k Y g U)
              (ixpair a b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_TMUL_APPLY; rh_view_push] THEN
  SUBGOAL_THEN
   `{p:idx | p IN ixprod X Y /\ ixpair (f (ixfst p)) (g (ixsnd p)) = ixpair a b} =
    ixprod {x | x IN X /\ f x = a} {y | y IN Y /\ g y = b}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; TR_BASIC_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_PUSH_SUM_IXPROD_LEMMA; FINITE_RESTRICT; TR_TENSOR_TMUL_APPLY;
    RING_SUM_MUL_SUMS; IN_ELIM_THM]);;

let RH_VIEW_PUSH_TPI = prove
 (`!(k:A ring) (J:B->bool) (A:B->idx->bool) (f:B->idx->idx) TT g.
        FINITE J /\ (!i. i IN J ==> FINITE (A i)) /\
        (!i x. i IN J /\ x IN A i ==> TT i x IN ring_carrier k)
        ==> rh_view_push k (ixpi J A) (\x. ixfun J (\i. f i (ixapp J x i)))
              (tr_tensor_tpi k J TT) (ixfun J g) =
            tr_tensor_tpi k J (\i. rh_view_push k (A i) (f i) (TT i))
              (ixfun J g)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; rh_view_push] THEN
  SUBGOAL_THEN
   `{x:idx | x IN ixpi J A /\ ixfun J (\i. f i (ixapp J x i)) = ixfun J g} =
    ixpi J (\i. {y | y IN A i /\ (f:B->idx->idx) i y = g i})` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; TR_BASIC_IN_IXPI] THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPI_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; TR_BASIC_IXFUN_EQ;
      FUN_EQ_THM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (cartesian_product J (\i. {y | y IN A i /\ (f:B->idx->idx) i y = g i}))
      (\mu. ring_product k J (\i. (TT:B->idx->A) i (mu i)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; o_THM; TR_TENSOR_TPI_APPLY];
    ASM_SIMP_TAC[RING_SUM_PRODUCT_CARTESIAN_PRODUCT; FINITE_RESTRICT; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Expansion.                                                                *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_SEPARATES_INJECTIVE = prove
 (`!V:(S)view.
        rh_view_separates V
        ==> !x y. x IN rh_view_carrier V /\ y IN rh_view_carrier V /\
                  rh_view_encode V x = rh_view_encode V y
                  ==> x = y`,
  GEN_TAC THEN REWRITE_TAC[rh_view_separates] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[RH_VIEW_ENCODE_APP; RH_VIEW_COORD_EQ_IFF;
    RH_VIEW_REL_OF_NOT_MEM]);;

let RH_VIEW_COMAP_ENCODE = prove
 (`!V:(S)view.
        FINITE (rh_view_carrier V)
        ==> rh_view_comap (rh_view_carrier V)
              (tr_tensor_layout_view (rh_view_layout V)) (rh_view_encode V) = V`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; TR_TENSOR_LAYOUT_REL_VIEW;
    RH_VIEW_REL_LAYOUT_ENCODE; RH_VIEW_REL_IN]);;

let RH_VIEW_SUPP_LAYOUT = prove
 (`!V:(S)view.
        FINITE (rh_view_carrier V)
        ==> tr_tensor_layout_supp (rh_view_layout V) = rh_view_supp V`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; tr_tensor_layout_supp; IN_ELIM_THM] THEN
  X_GEN_TAC `s:S` THEN EQ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_LAYOUT] THEN MESON_TAC[];
    REWRITE_TAC[rh_view_supp; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE; RH_VIEW_REL_LAYOUT_ENCODE]]);;

let RH_VIEW_EXPAND_ZERO = prove
 (`!(k:A ring) (V:(S)view) y.
        rh_view_expand k V (\x. ring_0 k) y = ring_0 k`,
  REWRITE_TAC[rh_view_expand; RH_VIEW_PUSH_ZERO]);;

let RH_VIEW_SEPARATES_EXPAND_ENCODE = prove
 (`!(k:A ring) (V:(S)view) TT x.
        rh_view_separates V /\ x IN rh_view_carrier V /\ TT x IN ring_carrier k
        ==> rh_view_expand k V TT (rh_view_encode V x) = TT x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_expand] THEN
  ASM_SMT_TAC[RH_VIEW_PUSH_INJECTIVE; RH_VIEW_SEPARATES_INJECTIVE]);;

let RH_VIEW_SEPARATES_EXPAND_EQ_ZERO = prove
 (`!(k:A ring) (V:(S)view) TT.
        rh_view_separates V /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> ((!y. y IN rh_view_space V ==> rh_view_expand k V TT y = ring_0 k) <=>
             (!x. x IN rh_view_carrier V ==> TT x = ring_0 k))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_SEPARATES_EXPAND_ENCODE; RH_VIEW_ENCODE_IN_SPACE];
    ASM_SIMP_TAC[rh_view_expand; rh_view_push; RING_SUM_EQ_0; IN_ELIM_THM]]);;

let RH_VIEW_EXPAND_OF_NOT_MEM = prove
 (`!(k:A ring) (V:(S)view) TT y.
        ~(y IN IMAGE (rh_view_encode V) (rh_view_carrier V))
        ==> rh_view_expand k V TT y = ring_0 k`,
  ASM_SMT_TAC[rh_view_expand; RH_VIEW_PUSH_OF_NOT_MEM]);;

let RH_VIEW_EXPAND_APPLY_NE_ZERO = prove
 (`!(k:A ring) (V:(S)view) TT y.
        ~(rh_view_expand k V TT y = ring_0 k)
        ==> ?x. x IN rh_view_carrier V /\ rh_view_encode V x = y /\
                TT x IN ring_carrier k /\ ~(TT x = ring_0 k)`,
  REWRITE_TAC[rh_view_expand] THEN SMT_TAC[RH_VIEW_PUSH_APPLY_NE_ZERO]);;

let RH_VIEW_EXPAND_SUM = prove
 (`!(k:A ring) (V:(S)view) (s:D->bool) (TT:D->idx->A) y.
        FINITE (rh_view_carrier V) /\ FINITE s
        ==> rh_view_expand k V (\x. ring_sum k s (\i. TT i x)) y =
            ring_sum k s (\i. rh_view_expand k V (TT i) y)`,
  ASM_SIMP_TAC[rh_view_expand; RH_VIEW_PUSH_SUM]);;

let RH_VIEW_EXPAND_HOM = prove
 (`!(k:A ring) (k':E ring) (h:A->E) (V:(S)view) TT y.
        ring_homomorphism (k,k') h /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_view_expand k' V (\x. h (TT x)) y = h (rh_view_expand k V TT y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_expand] THEN
  MATCH_MP_TAC RH_VIEW_PUSH_HOM THEN ASM_REWRITE_TAC[]);;
