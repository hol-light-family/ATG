(* ========================================================================= *)
(* The restriction calculus on views. Presenting a tensor via a comap view   *)
(* is equivalent to pushing the coefficients forward along the fibers, so    *)
(* any expansion on a layout inducing the same local relations may replace   *)
(* the canonical one. Integral restrictions (kernels over a subring):        *)
(* kernels depending on the input summand through local data,                *)
(* re-presentation on another layout, comparison with the canonical          *)
(* expansion, transitivity, forgetting information, grouping by a map,       *)
(* local scaling, appending local outputs, kernels followed by a change of   *)
(* label, mixed systems, and the nondeterministic pullback at a center       *)
(* (TR_TENSOR_LAYOUT_IRES_..., RH_VIEW_IRES_..., RH_VIEW_I_RES_TRANS).       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_expansion.ml,               *)
(* Tensor/rh_price_view_push.ml and Tensor/rh_price_view_pure.ml).           *)
(* - The coefficient ring is k:A ring, the subring a set R:A->bool; no       *)
(*   hypothesis on R is needed (kernels are pure over subring_generated k R, *)
(*   as in Tensor/rh_price_i_res.ml). Kernels are g:idx->A on the codes      *)
(*   ixpair x z, pure over subring_generated k R on the product view.        *)
(* - The views have FINITE (rh_view_carrier V). Tensors take values in       *)
(*   ring_carrier k on the carrier (a hypothesis where the proof computes    *)
(*   with them); identities between tensors are stated on the carrier or     *)
(*   format of the target.                                                   *)
(* - A map f between carriers maps the carrier of V into the carrier of W    *)
(*   (or the format of L); the pull back of W along f is                     *)
(*   rh_view_comap (rh_view_carrier V) W f; RH_VIEW_IRES_MONO has            *)
(*   rh_view_le V' V with equal carriers.                                    *)
(* - In TR_TENSOR_LAYOUT_IRES_PUSH_KERNEL and _IRES_PUSH_PUSH the domain of  *)
(*   TT is a finite set X of idx; the pull back of the view of L along f is  *)
(*   rh_view_comap X (tr_tensor_layout_view L) f.                            *)
(* - A tensor times a kernel is \p. ring_mul k (TT (ixfst p)) (g p); a sum   *)
(*   over the x with f x = y is the ring sum over the fiber; rh_view_center  *)
(*   is for sites real^N.                                                    *)
(* - RH_VIEW_I_RES_TRANS needs no further hypothesis (expansions take values *)
(*   in the carrier).                                                        *)
(* The theorems on layouts have the prefix TR_TENSOR_LAYOUT_:                *)
(* TR_TENSOR_LAYOUT_IRES_PUSH_KERNEL, _IRES_PUSH_PUSH, _IRES_EXPAND and      *)
(* _IRES_OF_EXPANSION.                                                       *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/rh_price_i_res_api.ml";;
needs "Tensor/rh_price_view_pure.ml";;
needs "Tensor/rh_price_view_push.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Kernels on pushed coefficients.                                           *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_VIEW_RESTRICTIONS_SEPARATES = prove
 (`!L:(S)layout. rh_view_separates (tr_tensor_layout_view L)`,
  REWRITE_TAC[TR_TENSOR_LAYOUT_SEPARATES_VIEW]);;

let RH_PRICE_VIEW_RESTRICTIONS_IRES_CONGR = prove
 (`!(k:A ring) R (L:(S)layout) TT TT' M U U'.
        tr_tensor_layout_i_res k R L TT M U /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = U' y)
        ==> tr_tensor_layout_i_res k R L TT' M U'`,
  ASM_SMT_TAC[tr_tensor_layout_i_res; RING_SUM_EQ]);;

let RH_PRICE_VIEW_RESTRICTIONS_EXPAND_CONGR = prove
 (`!(k:A ring) (V:(S)view) TT TT'.
        (!x. x IN rh_view_carrier V ==> TT x = TT' x)
        ==> rh_view_expand k V TT = rh_view_expand k V TT'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; rh_view_expand; rh_view_push] THEN
  GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let RH_PRICE_VIEW_RESTRICTIONS_PROD_COMAP = prove
 (`!(X:idx->bool) (L:(S)layout) (M:(S)layout) f.
        (!x. x IN X ==> f x IN tr_tensor_layout_fmt L)
        ==> rh_view_prod (rh_view_comap X (tr_tensor_layout_view L) f)
                         (tr_tensor_layout_view M) =
            rh_view_comap (ixprod X (tr_tensor_layout_fmt M))
              (tr_tensor_layout_view (tr_tensor_layout_prod L M))
              (\p. ixpair (f (ixfst p)) (ixsnd p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{y | y IN X /\ (f:idx->idx) y IN
                     tr_tensor_layout_fmt (L:(S)layout)} = X`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_PROD; RH_VIEW_REL_COMAP;
                  TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_REL_PROD_PAIR] THEN
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]);;

let TR_TENSOR_LAYOUT_IRES_PUSH_KERNEL = prove
 (`!(k:A ring) R (X:idx->bool) (L:(S)layout) (M:(S)layout) f TT U g.
        FINITE X /\
        (!x. x IN X ==> f x IN tr_tensor_layout_fmt L) /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        rh_view_pure (subring_generated k R)
          (rh_view_prod (rh_view_comap X (tr_tensor_layout_view L) f)
                        (tr_tensor_layout_view M)) g /\
        (!z. z IN tr_tensor_layout_fmt M
             ==> U z = ring_sum k X (\x. ring_mul k (TT x) (g (ixpair x z))))
        ==> tr_tensor_layout_i_res k R L (rh_view_push k X f TT) M U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_view_pure (subring_generated (k:A ring) R)
     (rh_view_prod (rh_view_comap X (tr_tensor_layout_view (L:(S)layout)) f)
                   (tr_tensor_layout_view (M:(S)layout))) g` THEN
  ASM_SIMP_TAC[RH_PRICE_VIEW_RESTRICTIONS_PROD_COMAP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_VIEW_PURE_EXISTS_EXTEND) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_PURE_VIEW_IFF; TR_TENSOR_LAYOUT_REL_VIEW;
              TR_TENSOR_LAYOUT_REL_PROD] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:idx->A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_layout_i_res] THEN EXISTS_TAC `h:idx->A` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_VIEW_SUM_PUSH_MUL o rand o snd) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER;
    TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD; RING_SUM_EQ; TR_BASIC_IXPAIR]);;

let TR_TENSOR_LAYOUT_IRES_PUSH_PUSH = prove
 (`!(k:A ring) R (X:idx->bool) (L:(S)layout) (M:(S)layout) f g TT.
        FINITE X /\
        (!x. x IN X ==> f x IN tr_tensor_layout_fmt L) /\
        (!x. x IN X ==> g x IN tr_tensor_layout_fmt M) /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        rh_view_le (rh_view_comap X (tr_tensor_layout_view M) g)
                   (rh_view_comap X (tr_tensor_layout_view L) f)
        ==> tr_tensor_layout_i_res k R L (rh_view_push k X f TT)
              M (rh_view_push k X g TT)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_IRES_PUSH_KERNEL THEN
  EXISTS_TAC `\p. if (g:idx->idx) (ixfst p) = ixsnd p then ring_1 k
                  else ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) R`;
      `rh_view_prod (rh_view_comap X (tr_tensor_layout_view (L:(S)layout)) f)
                    (tr_tensor_layout_view (M:(S)layout))`;
      `tr_tensor_layout_view (M:(S)layout)`;
      `\p. (g:idx->idx) (ixfst p)`; `ixsnd`] RH_VIEW_PURE_EQ) THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SMT_TAC[RH_PRICE_VIEW_RESTRICTIONS_SEPARATES;
      RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD];
    ASM_SMT_TAC[RH_VIEW_PUSH_APPLY; TR_BASIC_IXPAIR; RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Comparison with the canonical expansion; the restriction calculus.        *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_IRES_TO_EXPAND = prove
 (`!(k:A ring) R (V:(S)view) TT (L:(S)layout) f.
        FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> f x IN tr_tensor_layout_fmt L) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_le V (rh_view_comap (rh_view_carrier V)
                        (tr_tensor_layout_view L) f)
        ==> tr_tensor_layout_i_res k R L
              (rh_view_push k (rh_view_carrier V) f TT)
              (rh_view_layout V) (rh_view_expand k V TT)`,
  ASM_SMT_TAC[rh_view_expand; TR_TENSOR_LAYOUT_IRES_PUSH_PUSH; RH_VIEW_COMAP_ENCODE; RH_VIEW_LAYOUT;
    RH_VIEW_ENCODE_IN_SPACE]);;

let RH_VIEW_IRES_OF_EXPAND = prove
 (`!(k:A ring) R (V:(S)view) TT (L:(S)layout) f.
        FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> f x IN tr_tensor_layout_fmt L) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_le (rh_view_comap (rh_view_carrier V)
                      (tr_tensor_layout_view L) f) V
        ==> tr_tensor_layout_i_res k R (rh_view_layout V) (rh_view_expand k V TT)
              L (rh_view_push k (rh_view_carrier V) f TT)`,
  ASM_SMT_TAC[rh_view_expand; TR_TENSOR_LAYOUT_IRES_PUSH_PUSH; RH_VIEW_COMAP_ENCODE; RH_VIEW_LAYOUT;
    RH_VIEW_ENCODE_IN_SPACE]);;

let RH_VIEW_I_RES_TRANS = prove
 (`!(k:A ring) R (V:(S)view) TT (W:(S)view) U (Z:(S)view) u.
        rh_view_i_res k R V TT W U /\ rh_view_i_res k R W U Z u
        ==> rh_view_i_res k R V TT Z u`,
  REWRITE_TAC[rh_view_i_res] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_I_RES_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`rh_view_layout (W:(S)view)`; `rh_view_expand (k:A ring) (W:(S)view) U`] THEN
  ASM_REWRITE_TAC[rh_view_expand; rh_view_push; RING_SUM]);;

let RH_VIEW_IRES_MONO = prove
 (`!(k:A ring) R (V:(S)view) (V':(S)view) TT.
        FINITE (rh_view_carrier V) /\
        rh_view_carrier V' = rh_view_carrier V /\
        rh_view_le V' V /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_view_i_res k R V TT V' TT`,
  ASM_SMT_TAC[rh_view_i_res; rh_view_expand; RH_VIEW_IRES_OF_EXPAND; RH_VIEW_COMAP_ENCODE;
    RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE]);;

let RH_VIEW_IRES_PUSH = prove
 (`!(k:A ring) R (V:(S)view) (W:(S)view) TT f.
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier W) /\
        (!x. x IN rh_view_carrier V ==> f x IN rh_view_carrier W) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_le (rh_view_comap (rh_view_carrier V) W f) V
        ==> rh_view_i_res k R V TT W (rh_view_push k (rh_view_carrier V) f TT)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_i_res] THEN
  SUBGOAL_THEN
   `rh_view_expand k (W:(S)view) (rh_view_push k (rh_view_carrier (V:(S)view)) f TT) =
    rh_view_push k (rh_view_carrier V) (\x. rh_view_encode W (f x)) (TT:idx->A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_view_expand] THEN ASM_SMT_TAC[RH_VIEW_PUSH_PUSH];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_VIEW_IRES_OF_EXPAND; RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE; RH_VIEW_COMAP_COMAP;
    RH_VIEW_COMAP_ENCODE]);;

let RH_VIEW_IRES_OF_PUSH = prove
 (`!(k:A ring) R (V:(S)view) (W:(S)view) TT f.
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier W) /\
        (!x. x IN rh_view_carrier V ==> f x IN rh_view_carrier W) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_le V (rh_view_comap (rh_view_carrier V) W f)
        ==> rh_view_i_res k R W (rh_view_push k (rh_view_carrier V) f TT) V TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_i_res] THEN
  SUBGOAL_THEN
   `rh_view_expand k (W:(S)view) (rh_view_push k (rh_view_carrier (V:(S)view)) f TT) =
    rh_view_push k (rh_view_carrier V) (\x. rh_view_encode W (f x)) (TT:idx->A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_view_expand] THEN ASM_SMT_TAC[RH_VIEW_PUSH_PUSH];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_VIEW_IRES_TO_EXPAND; RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE; RH_VIEW_COMAP_COMAP;
    RH_VIEW_COMAP_ENCODE]);;

let RH_PRICE_VIEW_RESTRICTIONS_PURE_SUB = prove
 (`!(k:A ring) R (V:(S)view) m x.
        rh_view_pure (subring_generated k R) V m /\ x IN rh_view_carrier V
        ==> m x IN ring_carrier k`,
  SMT_TAC[RH_VIEW_PURE_IN_CARRIER_LEMMA; RING_CARRIER_SUBRING_GENERATED_SUBSET]);;

let RH_VIEW_IRES_MUL = prove
 (`!(k:A ring) R (V:(S)view) TT m.
        FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_pure (subring_generated k R) V m
        ==> rh_view_i_res k R V TT V (\x. ring_mul k (TT x) (m x))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_view_i_res; rh_view_expand] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_IRES_PUSH_KERNEL THEN
  EXISTS_TAC `\p. ring_mul k ((m:idx->A) (ixfst p))
                    (if rh_view_encode (V:(S)view) (ixfst p) = ixsnd p
                     then ring_1 k else ring_0 k)` THEN
  ASM_SIMP_TAC[RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE; RH_VIEW_COMAP_ENCODE] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) R`;
      `rh_view_prod (V:(S)view) (tr_tensor_layout_view (rh_view_layout V))`;
      `\p. (m:idx->A) (ixfst p)`;
      `\p. if rh_view_encode (V:(S)view) (ixfst p) = ixsnd p
           then ring_1 (subring_generated (k:A ring) R)
           else ring_0 (subring_generated k R)`] RH_VIEW_PURE_MUL) THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [TR_ASM_MATCH_MP_TAC RH_VIEW_PURE_PULL THEN
      ASM_SIMP_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD];
      MP_TAC(ISPECL
       [`subring_generated (k:A ring) R`;
        `rh_view_prod (V:(S)view) (tr_tensor_layout_view (rh_view_layout V))`;
        `tr_tensor_layout_view (rh_view_layout (V:(S)view))`;
        `\p. rh_view_encode (V:(S)view) (ixfst p)`; `ixsnd`] RH_VIEW_PURE_EQ) THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SMT_TAC[RH_PRICE_VIEW_RESTRICTIONS_SEPARATES;
        RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW;
        RH_VIEW_REL_LAYOUT_ENCODE; RH_VIEW_REL_IN]];
    ASM_SMT_TAC[RH_VIEW_PUSH_APPLY; TR_BASIC_IXPAIR; RING_SUM_EQ;
      RH_PRICE_VIEW_RESTRICTIONS_PURE_SUB; RING_MUL_RID; RING_MUL_RZERO]]);;

let RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN = prove
 (`!(k:A ring) (V:(S)view) TT x. rh_view_expand k V TT x IN ring_carrier k`,
  REWRITE_TAC[rh_view_expand; rh_view_push; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Appending local outputs; kernels with a change of label.                  *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_IRES_APPEND = prove
 (`!(k:A ring) R (V:(S)view) (L:(S)layout) TT g.
        FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_pure (subring_generated k R)
          (rh_view_prod V (tr_tensor_layout_view L)) g
        ==> rh_view_i_res k R V TT (rh_view_prod V (tr_tensor_layout_view L))
              (\p. ring_mul k (TT (ixfst p)) (g p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_i_res] THEN
  SUBGOAL_THEN `!x w. x IN rh_view_carrier (V:(S)view) /\
                      w IN tr_tensor_layout_fmt (L:(S)layout)
                      ==> (g:idx->A) (ixpair x w) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_VIEW_RESTRICTIONS_PURE_SUB; RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_prod (V:(S)view) (tr_tensor_layout_view L)) =
                ixprod (rh_view_carrier V) (tr_tensor_layout_fmt (L:(S)layout))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_I_RES_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_prod (rh_view_layout (V:(S)view)) (L:(S)layout)`;
    `rh_view_push (k:A ring)
       (ixprod (rh_view_carrier (V:(S)view)) (tr_tensor_layout_fmt (L:(S)layout)))
       (\p. ixpair (rh_view_encode V (ixfst p)) (ixsnd p))
       (\p. ring_mul k (TT (ixfst p)) ((g:idx->A) p))`] THEN
  REWRITE_TAC[RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_view_expand] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_IRES_PUSH_KERNEL THEN
    EXISTS_TAC `\p. ring_mul k ((g:idx->A) (ixpair (ixfst p) (ixsnd (ixsnd p))))
                      (if rh_view_encode (V:(S)view) (ixfst p) = ixfst (ixsnd p)
                       then ring_1 k else ring_0 k)` THEN
    ASM_SIMP_TAC[RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE; RH_VIEW_COMAP_ENCODE;
                 TR_TENSOR_LAYOUT_REL_PROD] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated (k:A ring) R`;
        `rh_view_prod (V:(S)view)
           (tr_tensor_layout_view
              (tr_tensor_layout_prod (rh_view_layout V) (L:(S)layout)))`;
        `\p. (g:idx->A) (ixpair (ixfst p) (ixsnd (ixsnd p)))`;
        `\p. if rh_view_encode (V:(S)view) (ixfst p) = ixfst (ixsnd p)
             then ring_1 (subring_generated (k:A ring) R)
             else ring_0 (subring_generated k R)`] RH_VIEW_PURE_MUL) THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [TR_ASM_MATCH_MP_TAC RH_VIEW_PURE_PULL THEN
        ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW;
          TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR;
          TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND];
        MP_TAC(ISPECL
         [`subring_generated (k:A ring) R`;
          `rh_view_prod (V:(S)view)
             (tr_tensor_layout_view
                (tr_tensor_layout_prod (rh_view_layout V) (L:(S)layout)))`;
          `tr_tensor_layout_view (rh_view_layout (V:(S)view))`;
          `\p. rh_view_encode (V:(S)view) (ixfst p)`; `\p. ixfst (ixsnd p)`]
         RH_VIEW_PURE_EQ) THEN
        REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SMT_TAC[RH_PRICE_VIEW_RESTRICTIONS_SEPARATES;
          RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW;
          TR_TENSOR_LAYOUT_REL_PROD; RH_VIEW_REL_LAYOUT_ENCODE; RH_VIEW_REL_IN]];
      REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
      MAP_EVERY X_GEN_TAC [`y:idx`; `w:idx`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RH_VIEW_PUSH_PROD_LEFT; RH_VIEW_PUSH_APPLY; TR_BASIC_IXPAIR] THEN
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO]];
    MP_TAC(ISPECL [`k:A ring`; `R:A->bool`;
                   `rh_view_prod (V:(S)view) (tr_tensor_layout_view (L:(S)layout))`;
                   `\p. ring_mul k ((TT:idx->A) (ixfst p)) ((g:idx->A) p)`;
                   `tr_tensor_layout_prod (rh_view_layout (V:(S)view)) (L:(S)layout)`;
                   `\p. ixpair (rh_view_encode (V:(S)view) (ixfst p)) (ixsnd p)`]
           RH_VIEW_IRES_TO_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE;
                 TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
                 TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
                 RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE; RING_MUL] THEN
    ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW;
      TR_TENSOR_LAYOUT_REL_PROD_PAIR; RH_VIEW_REL_LAYOUT_ENCODE; TR_BASIC_IXPROD_FST_SND]]);;

let RH_VIEW_IRES_KERNEL_IMAGE = prove
 (`!(k:A ring) R (V:(S)view) (W:(S)view) (L:(S)layout) f TT U g.
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier W) /\
        (!x. x IN rh_view_carrier V ==> f x IN rh_view_carrier W) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_le (rh_view_comap (rh_view_carrier V) W f) V /\
        rh_view_pure (subring_generated k R)
          (rh_view_prod V (tr_tensor_layout_view L)) g /\
        (!y z. y IN rh_view_carrier W /\ z IN tr_tensor_layout_fmt L
               ==> U (ixpair y z) =
                   ring_sum k {x | x IN rh_view_carrier V /\ f x = y}
                     (\x. ring_mul k (TT x) (g (ixpair x z))))
        ==> rh_view_i_res k R V TT
              (rh_view_prod W (tr_tensor_layout_view L)) U`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_I_RES_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`rh_view_prod (V:(S)view) (tr_tensor_layout_view (L:(S)layout))`;
    `\p. ring_mul k ((TT:idx->A) (ixfst p)) ((g:idx->A) p)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_IRES_APPEND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x w. x IN rh_view_carrier (V:(S)view) /\
                      w IN tr_tensor_layout_fmt (L:(S)layout)
                      ==> (g:idx->A) (ixpair x w) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_VIEW_RESTRICTIONS_PURE_SUB; RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `R:A->bool`;
                 `rh_view_prod (V:(S)view) (tr_tensor_layout_view (L:(S)layout))`;
                 `rh_view_prod (W:(S)view) (tr_tensor_layout_view (L:(S)layout))`;
                 `\p. ring_mul k ((TT:idx->A) (ixfst p)) ((g:idx->A) p)`;
                 `\p. ixpair ((f:idx->idx) (ixfst p)) (ixsnd p)`]
         RH_VIEW_IRES_PUSH) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW; TR_BASIC_FINITE_IXPROD;
    TR_TENSOR_LAYOUT_FINITE; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
    RING_MUL] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW;
     TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  REWRITE_TAC[rh_view_i_res] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RH_PRICE_VIEW_RESTRICTIONS_EXPAND_CONGR THEN
  REWRITE_TAC[RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW; TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SIMP_TAC[RH_VIEW_PUSH_PROD_LEFT; TR_BASIC_IXPAIR; RH_VIEW_PUSH_APPLY_FILTER]);;

let RH_VIEW_IRES_KERNEL = prove
 (`!(k:A ring) R (V:(S)view) (W:(S)view) (L:(S)layout) TT U g.
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier W) /\
        (!x y. x IN rh_view_carrier V /\ y IN rh_view_carrier W
               ==> TT (ixpair x y) IN ring_carrier k) /\
        rh_view_pure (subring_generated k R)
          (rh_view_prod V (rh_view_prod W (tr_tensor_layout_view L))) g /\
        (!x z. x IN rh_view_carrier V /\ z IN tr_tensor_layout_fmt L
               ==> U (ixpair x z) =
                   ring_sum k (rh_view_carrier W)
                     (\y. ring_mul k (TT (ixpair x y))
                                     (g (ixpair x (ixpair y z)))))
        ==> rh_view_i_res k R (rh_view_prod V W) TT
              (rh_view_prod V (tr_tensor_layout_view L)) U`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_IRES_KERNEL_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`ixfst`;
    `\p. (g:idx->A) (ixpair (ixfst (ixfst p)) (ixpair (ixsnd (ixfst p)) (ixsnd p)))`] THEN
  REWRITE_TAC[RH_VIEW_REL_PROD] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FORALL_IN_IXPROD;
               TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD];
    TR_ASM_MATCH_MP_TAC RH_VIEW_PURE_PULL THEN
    ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; TR_BASIC_IXPAIR;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{p | p IN ixprod (rh_view_carrier (V:(S)view)) (rh_view_carrier (W:(S)view)) /\
           ixfst p = y} =
      IMAGE (\w. ixpair y w) (rh_view_carrier W)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_IMAGE; TR_BASIC_IXPAIR; o_DEF]]);;

let RH_VIEW_IRES_CENTER_COMAP = prove
 (`!(k:A ring) R (V:(real^N)view) Y f TT.
        FINITE (rh_view_carrier V) /\ FINITE Y /\
        (!y. y IN Y ==> f y IN rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_view_i_res k R (rh_view_center V) TT
              (rh_view_center (rh_view_comap Y V f)) (\y. TT (f y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_comap Y (V:(real^N)view) f) = Y`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_COMAP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_I_RES_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`rh_view_prod (rh_view_center (V:(real^N)view))
       (tr_tensor_layout_view (tr_tensor_layout_atom (vec 0:real^N) Y))`;
    `\p. ring_mul k ((TT:idx->A) (ixfst p))
           (if (f:idx->idx) (ixsnd p) = ixfst p then ring_1 k else ring_0 k)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_IRES_APPEND THEN
    ASM_SIMP_TAC[RH_VIEW_REL_CENTER] THEN
    MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
    EXISTS_TAC `vec 0:real^N` THEN ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_PROD; RH_VIEW_REL_CENTER;
      TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_REL_ATOM; RING_0; RING_1; SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `R:A->bool`;
                 `rh_view_center (rh_view_comap Y (V:(real^N)view) f)`;
                 `rh_view_prod (rh_view_center (V:(real^N)view))
                    (tr_tensor_layout_view (tr_tensor_layout_atom (vec 0:real^N) Y))`;
                 `\y. (TT:idx->A) ((f:idx->idx) y)`; `\y. ixpair ((f:idx->idx) y) y`]
         RH_VIEW_IRES_OF_PUSH) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD_PAIR;
     TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_REL_ATOM];
    ALL_TAC] THEN
  REWRITE_TAC[rh_view_i_res] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RH_PRICE_VIEW_RESTRICTIONS_EXPAND_CONGR THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_CENTER; TR_TENSOR_LAYOUT_REL_VIEW;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FORALL_IN_IXPROD] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RH_VIEW_PUSH_APPLY_FILTER; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN `{z | z IN Y /\ (f:idx->idx) z = x /\ z = y} =
                if f y = x then {y} else {}` SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_SUM_SING; RING_SUM_CLAUSES; RING_MUL_RID; RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Layouts and their views.                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_IRES_EXPAND = prove
 (`!(k:A ring) R (L:(S)layout) TT.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> tr_tensor_layout_i_res k R L TT
              (rh_view_layout (tr_tensor_layout_view L))
              (rh_view_expand k (tr_tensor_layout_view L) TT)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_PRICE_VIEW_RESTRICTIONS_IRES_CONGR THEN
  ASM_SMT_TAC[RH_VIEW_IRES_TO_EXPAND; TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_FINITE;
    RH_VIEW_COMAP_ID; RH_VIEW_LE_REFL; RH_VIEW_PUSH_ID]);;

let TR_TENSOR_LAYOUT_IRES_OF_EXPANSION = prove
 (`!(k:A ring) R (L:(S)layout) TT.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> tr_tensor_layout_i_res k R
              (rh_view_layout (tr_tensor_layout_view L))
              (rh_view_expand k (tr_tensor_layout_view L) TT) L TT`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_PRICE_VIEW_RESTRICTIONS_IRES_CONGR THEN
  ASM_SMT_TAC[RH_VIEW_IRES_OF_EXPAND; TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_FINITE;
    RH_VIEW_COMAP_ID; RH_VIEW_LE_REFL; RH_VIEW_PUSH_ID]);;
