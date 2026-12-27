(* ========================================================================= *)
(* Pure factors on views (products of site-local factors), the version for   *)
(* views of the calculus of pure tensors on layouts                          *)
(* (TR_TENSOR_LAYOUT_PURE_... of Tensor/tr_tensor_layout_restrictions.ml):   *)
(* extension of a signal held in a comap, congruence, constants, held        *)
(* signals, products, monotonicity, comap and pull, extension of a pure      *)
(* factor, monoid homomorphisms, and the indicator of equality of two        *)
(* locally computable quantities (RH_VIEW_HAS_EXISTS_EXTEND,                 *)
(* RH_VIEW_HAS_PURE, RH_VIEW_PURE_...); for the view of a layout view        *)
(* purity is layout purity (TR_TENSOR_LAYOUT_PURE_VIEW_IFF).                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_defs.ml): views have        *)
(* explicit carriers, and the pull back of W along f is rh_view_comap Y W f  *)
(* with Y the domain of f. Purity is rh_view_pure k V TT over the            *)
(* multiplicative monoid of a ring k:A ring (factors in the carrier of k);   *)
(* tensors have values in the carrier of k where a statement needs it        *)
(* (RH_VIEW_HAS_PURE). Identities between tensors are stated on the carrier  *)
(* of the view.                                                              *)
(* - RH_VIEW_HAS_EXISTS_EXTEND and RH_VIEW_PURE_EXISTS_EXTEND: the extension *)
(*   agrees with the given signal at the x of Y with f x in the carrier of W *)
(*   (the carrier of the comap view).                                        *)
(* - RH_VIEW_PURE_PULL: the hypothesis is                                    *)
(*   rh_view_le (rh_view_comap (rh_view_carrier W) V f) W, as in             *)
(*   RH_VIEW_HOLDS_PULL of RH/rh_label_holds.ml.                             *)
(* - RH_VIEW_PURE_HOM: the homomorphism is a map h:A->B with h of the        *)
(*   carrier of k in the carrier of k', h 1 = 1 and h multiplicative on the  *)
(*   carrier (no additivity: it is applied to inversion).                    *)
(* - RH_VIEW_PURE_EQ: W is separating (rh_view_separates W) and its pull     *)
(*   backs along f and g are below V; the comaps have the domain             *)
(*   rh_view_carrier V. The value is ring_1 k or ring_0 k.                   *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/rh_price_view_basic.ml";;
needs "Tensor/rh_price_view_expansion.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Extending a local function.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_HAS_EXISTS_EXTEND = prove
 (`!(W:(S)view) Y f s (g:idx->A).
        rh_view_has (rh_view_comap Y W f) s g
        ==> ?g'. rh_view_has W s g' /\
                 !x. x IN Y /\ f x IN rh_view_carrier W ==> g' (f x) = g x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_has; RH_VIEW_REL_COMAP] THEN
  DISCH_TAC THEN
  EXISTS_TAC `\z. (g:idx->A) (@x. x IN Y /\ rh_view_rel (W:(S)view) s (f x) z)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:idx`; `z':idx`] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RH_VIEW_SYMM; RH_VIEW_TRANS];
    ASM_SMT_TAC[RH_VIEW_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Closure operations.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_PURE_IN_CARRIER_LEMMA = prove
 (`!(k:A ring) (V:(S)view) TT x.
     rh_view_pure k V TT /\ x IN rh_view_carrier V ==> TT x IN ring_carrier k`,
  ASM_SMT_TAC[rh_view_pure; RING_MUL; RING_PRODUCT]);;

let RH_VIEW_PURE_CONGR = prove
 (`!(k:A ring) (V:(S)view) TT U.
        rh_view_pure k V TT /\ (!x. x IN rh_view_carrier V ==> TT x = U x)
        ==> rh_view_pure k V U`,
  ASM_SMT_TAC[rh_view_pure]);;

let RH_VIEW_PURE_CONST = prove
 (`!(k:A ring) (V:(S)view) c.
        c IN ring_carrier k ==> rh_view_pure k V (\x. c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_pure] THEN
  MAP_EVERY EXISTS_TAC [`{}:S->bool`; `c:A`; `\(i:S) (x:idx). ring_1 k:A`] THEN
  ASM_SIMP_TAC[FINITE_EMPTY; NOT_IN_EMPTY; RING_PRODUCT_CLAUSES; RING_MUL_RID]);;

let RH_VIEW_HAS_PURE = prove
 (`!(k:A ring) (V:(S)view) s TT.
        rh_view_has V s TT /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_view_pure k V TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_pure] THEN
  MAP_EVERY EXISTS_TAC
   [`{s:S}`; `ring_1 k:A`; `\(i:S) (x:idx). (TT:idx->A) x`] THEN
  ASM_SIMP_TAC[FINITE_SING; IN_SING; RING_PRODUCT_SING; RING_MUL_LID;
               RING_1; ETA_AX]);;

let RH_VIEW_PURE_PRODUCT_RESTRICT_LEMMA = prove
 (`!k s t (f:B->A).
     s SUBSET t
     ==> ring_product k t (\i. if i IN s then f i else ring_1 k) =
         ring_product k s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RING_PRODUCT_RESTRICT_SET] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let RH_VIEW_PURE_MUL = prove
 (`!(k:A ring) (V:(S)view) TT U.
        rh_view_pure k V TT /\ rh_view_pure k V U
        ==> rh_view_pure k V (\x. ring_mul k (TT x) (U x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
     (X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `t:S->bool` (X_CHOOSE_THEN `d:A`
     (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`(s:S->bool) UNION t`; `ring_mul k (c:A) d`;
    `\i x. ring_mul k (if i IN s then (f:S->idx->A) i x else ring_1 k)
                      (if i IN t then (g:S->idx->A) i x else ring_1 k)`] THEN
  ASM_SIMP_TAC[FINITE_UNION; RING_MUL] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_1];
    ASM_SMT_TAC[rh_view_has];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_MUL o
      rand o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_UNION; RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RH_VIEW_PURE_PRODUCT_RESTRICT_LEMMA; SUBSET_UNION] THEN
    MATCH_MP_TAC(RING_RULE
     `!a b c d. a IN ring_carrier (r:A ring) /\ b IN ring_carrier r /\
                c IN ring_carrier r /\ d IN ring_carrier r
                ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
                    ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
    ASM_REWRITE_TAC[RING_PRODUCT]]);;

let RH_VIEW_PURE_PROD = prove
 (`!(k:A ring) (V:(S)view) (s:B->bool) (TT:B->idx->A).
        FINITE s /\ (!i. i IN s ==> rh_view_pure k V (TT i))
        ==> rh_view_pure k V (\x. ring_product k s (\i. TT i x))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES] THEN ASM_SMT_TAC[RH_VIEW_PURE_CONST; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `TT:B->idx->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_VIEW_PURE_CONGR THEN
  EXISTS_TAC
   `\x. ring_mul k ((TT:B->idx->A) a x) (ring_product k s (\i. TT i x))` THEN
  ASM_SIMP_TAC[RH_VIEW_PURE_MUL; ETA_AX; RING_PRODUCT_CLAUSES;
    RH_VIEW_PURE_IN_CARRIER_LEMMA]);;

let RH_VIEW_PURE_MONO = prove
 (`!(k:A ring) (V:(S)view) V' TT.
        rh_view_pure k V TT /\ rh_view_le V V' ==> rh_view_pure k V' TT`,
  ASM_SMT_TAC[rh_view_pure; RH_VIEW_IN_CARRIER; rh_view_le; RH_VIEW_HAS_MONO]);;

let RH_VIEW_PURE_COMAP = prove
 (`!(k:A ring) (V:(S)view) TT Y f.
        rh_view_pure k V TT
        ==> rh_view_pure k (rh_view_comap Y V f) (\y. TT (f y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_pure] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
    (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`s:S->bool`; `c:A`; `\i (y:idx). (g:S->idx->A) i ((f:idx->idx) y)`] THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_COMAP; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_VIEW_HAS_COMAP]);;

let RH_VIEW_PURE_PULL = prove
 (`!(k:A ring) (V:(S)view) W TT f.
        rh_view_pure k V TT /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V f) W
        ==> rh_view_pure k W (\y. TT (f y))`,
  ASM_SMT_TAC[RH_VIEW_PURE_MONO; RH_VIEW_PURE_COMAP]);;

let RH_VIEW_PURE_EXISTS_EXTEND = prove
 (`!(k:A ring) (W:(S)view) Y f TT.
        rh_view_pure k (rh_view_comap Y W f) TT
        ==> ?T'. rh_view_pure k W T' /\
                 !x. x IN Y /\ f x IN rh_view_carrier W ==> T' (f x) = TT x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_pure; RH_VIEW_REL_COMAP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
    (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!i. ?h:idx->A. i IN s
                   ==> rh_view_has (W:(S)view) i h /\
                       (!x. x IN Y /\ f x IN rh_view_carrier W
                            ==> h (f x) = (g:S->idx->A) i x)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RIGHT_EXISTS_IMP_THM; RH_VIEW_HAS_EXISTS_EXTEND; ETA_AX];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `h:S->idx->A`)] THEN
  EXISTS_TAC
   `\y. ring_mul k (c:A)
          (ring_product k s (\i. if (h:S->idx->A) i y IN ring_carrier k
                                 then h i y else ring_1 k))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
     [`s:S->bool`; `c:A`;
      `\i y. if (h:S->idx->A) i y IN ring_carrier k then h i y else ring_1 k`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
      X_GEN_TAC `i:S` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`W:(S)view`; `i:S`; `(h:S->idx->A) i`;
                     `\a:A. if a IN ring_carrier k then a else ring_1 k`]
        RH_VIEW_HAS_COMP) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `x:idx` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ]]);;

let RH_VIEW_MONOID_HOM_PRODUCT_LEMMA = prove
 (`!(k:A ring) (k':B ring) (h:A->B) (s:C->bool) f.
        (!x. x IN ring_carrier k ==> h x IN ring_carrier k') /\
        h (ring_1 k) = ring_1 k' /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> h (ring_mul k x y) = ring_mul k' (h x) (h y)) /\
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier k)
        ==> h (ring_product k s f) = ring_product k' s (\i. h (f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN s ==> (f:C->A) i IN ring_carrier k` THEN
  UNDISCH_TAC `FINITE (s:C->bool)` THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT; RING_PRODUCT]);;

let RH_VIEW_PURE_HOM = prove
 (`!(k:A ring) (k':B ring) (V:(S)view) TT (h:A->B).
        (!x. x IN ring_carrier k ==> h x IN ring_carrier k') /\
        h (ring_1 k) = ring_1 k' /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> h (ring_mul k x y) = ring_mul k' (h x) (h y)) /\
        rh_view_pure k V TT
        ==> rh_view_pure k' V (\x. h (TT x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
     (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC
   [`s:S->bool`; `(h:A->B) c`; `\i x. (h:A->B) ((g:S->idx->A) i x)`] THEN
  ASM_SMT_TAC[RH_VIEW_HAS_COMP; RING_PRODUCT; RH_VIEW_MONOID_HOM_PRODUCT_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Equality between quantities computable locally in each component.         *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_PURE_EQ = prove
 (`!(k:A ring) (V:(S)view) (W:(S)view) f g.
        rh_view_separates W /\
        rh_view_le (rh_view_comap (rh_view_carrier V) W f) V /\
        rh_view_le (rh_view_comap (rh_view_carrier V) W g) V
        ==> rh_view_pure k V (\x. if f x = g x then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_view_pure] THEN
  MAP_EVERY EXISTS_TAC
   [`rh_view_supp (W:(S)view)`; `ring_1 k:A`;
    `\i (x:idx). if rh_view_rel (W:(S)view) i ((f:idx->idx) x) ((g:idx->idx) x)
                 then ring_1 k else ring_0 k:A`] THEN
  REWRITE_TAC[RH_VIEW_FINITE_SUPP; RING_1] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ASM_SMT_TAC[rh_view_has; RH_VIEW_SYMM; RH_VIEW_TRANS];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SIMP_TAC[RING_MUL_LID; RING_PRODUCT] THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[RING_PRODUCT_EQ_1; RH_VIEW_REFL];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_ZERO THEN
      ASM_SMT_TAC[RH_VIEW_FINITE_SUPP; rh_view_separates; RH_VIEW_REL_OF_NOT_MEM;
        RH_VIEW_REFL; RH_VIEW_REL_IN]]]);;

(* ------------------------------------------------------------------------- *)
(* The view of a layout.                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_PURE_VIEW_IFF = prove
 (`!(k:A ring) (L:(S)layout) TT.
        rh_view_pure k (tr_tensor_layout_view L) TT <=>
        tr_tensor_layout_pure k L TT`,
  REWRITE_TAC[rh_view_pure; tr_tensor_layout_pure; rh_view_has;
              tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_VIEW]);;
