(* ========================================================================= *)
(* Pricing views. Integral restrictions do not increase prices (for an       *)
(* absolute value at most 1 on the subring), the prime subring is integral   *)
(* for every flexible price; hence the cost of a view is monotone, decreases *)
(* under pushes, is invariant under comap, equivalences and realizations;    *)
(* the cost of a layout view is the price, a mapped view costs the price of  *)
(* the mapped layout; kernels (multiplication, kernel images) do not         *)
(* increase costs; zero, atoms, and products (tr_tensor_tmul,                *)
(* tr_tensor_tpi, tr_tensor_tpow, the unit tensor).                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_cost.ml and                 *)
(* Tensor/rh_price_view_restrictions.ml).                                    *)
(* - The cost is rh_price_cost k P V TT (P the value function, k:A ring the  *)
(*   field). The lemmas are stated for rh_flex_price k v P (weaker than      *)
(*   rh_price k W v P; RH_PRICE_FLEX_PRICE and RH_COLD_PRICE_PRICE give it). *)
(* - The subring is a set R:A->bool with !a. a IN R ==> v a <= &1 (no        *)
(*   subring hypothesis: the kernels of tr_tensor_layout_i_res are pure over *)
(*   subring_generated k R, on which a nonarchimedean v is still at most 1). *)
(*   The prime subring (the image of Z) is the carrier of                    *)
(*   subring_generated k {}; with R = {} the hypothesis on R is vacuous.     *)
(* - Views are finite: FINITE (rh_view_carrier V); tensors take values in    *)
(*   ring_carrier k on the carrier where the proof computes with them. The   *)
(*   order of views with equal carriers is rh_view_le V V'; the comap of W   *)
(*   along f is rh_view_comap (carrier of the domain) W f, f mapping the     *)
(*   domain into the carrier of W (or the format of L); an equivalence is    *)
(*   BIJ e between the carriers, with the tensor \x. TT (e x); the push is   *)
(*   rh_view_push k X f TT on the domain X; the center is rh_view_center     *)
(*   (sites real^N); that the expansion vanishes is equality to ring_0 k on  *)
(*   rh_view_space V; the view of a layout, the layout of a view, the        *)
(*   expansion, mapped views, products, finite products, powers and atoms    *)
(*   are tr_tensor_layout_view, rh_view_layout, rh_view_expand k V TT,       *)
(*   rh_view_map, rh_view_prod, rh_view_pi J V, rh_view_pow,                 *)
(*   rh_view_atom s X.                                                       *)
(* - Kernels are g:idx->A on the codes ixpair x z, pure over                 *)
(*   subring_generated k R on the product view (as in                        *)
(*   Tensor/rh_price_view_restrictions.ml); identities for all y z are       *)
(*   stated on the carriers and formats.                                     *)
(* - RH_PRICE_COST_REALIZE: the hypothesis is                                *)
(*   rh_view_comap (rh_view_carrier V) (tr_tensor_layout_view L) f = V (it   *)
(*   implies that f maps the carrier of V into the format of L).             *)
(* - In RH_PRICE_COST_TPOW the n-fold multiple of a cost is rh_bot_sum over  *)
(*   i < n of the constant (RH_SOFT_BOT_NSMUL_SOME of                        *)
(*   Tensor/rh_price_soft.ml evaluates it for a cost SOME a); finite sums    *)
(*   of costs are rh_bot_sum; the unit tensor is \x. ring_1 k.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 39 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_price_view_restrictions.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "Tensor/rh_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integral restrictions of layouts.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_VIEW_API_INTEGRAL_LEMMA = prove
 (`!(k:A ring) v R a.
        field k /\ nonarchimedean_absolute_value k v /\
        (!a. a IN R ==> v a <= &1) /\
        a IN ring_carrier (subring_generated k R)
        ==> v a <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier (subring_generated (k:A ring) R) SUBSET
    {x | x IN ring_carrier k /\ (v:A->real) x <= &1}`
   MP_TAC THENL
   [REWRITE_TAC[SUBRING_GENERATED] THEN
    MATCH_MP_TAC(SET_RULE `(t:A->bool) IN u ==> INTERS u SUBSET t`) THEN
    ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_VALUATION_SUBRING;
      valuation_subring];
    ASM SET_TAC[]]);;

let RH_FLEX_PRICE_VAL_LE_OF_IRES = prove
 (`!(k:A ring) v (P:flex_price) R L M TT U.
        rh_flex_price k v P /\ (!a. a IN R ==> v a <= &1) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_i_res k R L TT M U
        ==> rh_bot_le (P M U) (P L TT)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_i_res] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:idx->A`
      STRIP_ASSUME_TAC)))) THEN
  TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_MONO_KERNEL THEN EXISTS_TAC `f:idx->A` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_HOM; RING_HOMOMORPHISM_INCLUSION; ETA_AX];
    ASM_SMT_TAC[RH_PRICE_VIEW_API_INTEGRAL_LEMMA; rh_flex_price;
      TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD]]);;

(* ------------------------------------------------------------------------- *)
(* Basic reindexing.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_VIEW_API_COST_CONGR = prove
 (`!(k:A ring) (P:flex_price) V TT TT'.
        (!x. x IN rh_view_carrier V ==> TT x = TT' x)
        ==> rh_price_cost k P V TT = rh_price_cost k P V TT'`,
  ASM_SMT_TAC[rh_price_cost; RH_PRICE_VIEW_RESTRICTIONS_EXPAND_CONGR]);;

let RH_PRICE_COST_LE_OF_IRES = prove
 (`!(k:A ring) v (P:flex_price) R V V' TT U.
        rh_flex_price k v P /\ (!a. a IN R ==> v a <= &1) /\
        rh_view_i_res k R V TT V' U
        ==> rh_bot_le (rh_price_cost k P V' U) (rh_price_cost k P V TT)`,
  ASM_SMT_TAC[rh_view_i_res; rh_price_cost; RH_FLEX_PRICE_VAL_LE_OF_IRES;
    RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN]);;

let RH_PRICE_VIEW_API_IRES_BOT_LEMMA = prove
 (`!(k:A ring) v (P:flex_price) V V' TT U.
        rh_flex_price k v P /\ rh_view_i_res k {} V TT V' U
        ==> rh_bot_le (rh_price_cost k P V' U) (rh_price_cost k P V TT)`,
  ASM_SMT_TAC[RH_PRICE_COST_LE_OF_IRES]);;

let RH_PRICE_COST_MONO = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) V' TT.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        rh_view_carrier V' = rh_view_carrier V /\ rh_view_le V V' /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_bot_le (rh_price_cost k P V TT) (rh_price_cost k P V' TT)`,
  ASM_SIMP_TAC[RH_PRICE_VIEW_API_IRES_BOT_LEMMA; RH_VIEW_IRES_MONO]);;

let RH_PRICE_COST_PUSH = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) V' TT f.
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier V') /\
        (!x. x IN rh_view_carrier V ==> f x IN rh_view_carrier V') /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_le (rh_view_comap (rh_view_carrier V) V' f) V
        ==> rh_bot_le
              (rh_price_cost k P V' (rh_view_push k (rh_view_carrier V) f TT))
              (rh_price_cost k P V TT)`,
  ASM_SIMP_TAC[RH_PRICE_VIEW_API_IRES_BOT_LEMMA; RH_VIEW_IRES_PUSH]);;

let RH_PRICE_VIEW_API_COMAP_CARRIER = prove
 (`!X (V:(S)view) f.
        (!x. x IN X ==> f x IN rh_view_carrier V)
        ==> rh_view_carrier (rh_view_comap X V f) = X`,
  REWRITE_TAC[RH_VIEW_REL_COMAP] THEN SET_TAC[]);;

let RH_PRICE_COST_COMAP = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) X f TT.
        rh_flex_price k v P /\ FINITE X /\ FINITE (rh_view_carrier V) /\
        (!x. x IN X ==> f x IN rh_view_carrier V) /\
        (!x. x IN X ==> TT x IN ring_carrier k)
        ==> rh_price_cost k P (rh_view_comap X V f) TT =
            rh_price_cost k P V (rh_view_push k X f TT)`,
  ASM_SMT_TAC[RH_PRICE_VIEW_API_COMAP_CARRIER; RH_BOT_LE_ANTISYM;
    RH_PRICE_VIEW_API_IRES_BOT_LEMMA; RH_VIEW_IRES_OF_PUSH; RH_VIEW_IRES_PUSH;
    RH_VIEW_LE_REFL]);;

let RH_PRICE_VIEW_API_BIJ_LEMMA = prove
 (`!(e:idx->idx) X Y.
        BIJ e X Y /\ FINITE X
        ==> FINITE Y /\ (!x. x IN X ==> e x IN Y) /\
            ?e'. !y. y IN Y ==> e' y IN X /\ e (e' y) = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `IMAGE (e:idx->idx) X` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN ASM SET_TAC[];
    REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[]]);;

let RH_PRICE_COST_EQUIV = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) V' e TT U.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        BIJ e (rh_view_carrier V) (rh_view_carrier V') /\
        rh_view_comap (rh_view_carrier V) V' e = V /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        (!x. x IN rh_view_carrier V ==> U (e x) = TT x)
        ==> rh_price_cost k P V TT = rh_price_cost k P V' U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`e:idx->idx`; `rh_view_carrier (V:(S)view)`;
                 `rh_view_carrier (V':(S)view)`] RH_PRICE_VIEW_API_BIJ_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `e':idx->idx`))) THEN
  TRANS_TAC EQ_TRANS
   `rh_price_cost k (P:flex_price)
      (rh_view_comap (rh_view_carrier (V:(S)view)) (V':(S)view) e) TT` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_COST_COMAP] THEN
  ASM_SMT_TAC[RH_PRICE_VIEW_API_COST_CONGR; RH_VIEW_PUSH_EQUIV]);;

let RH_PRICE_COST_COMAP_EQUIV = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) X e TT.
        rh_flex_price k v P /\ FINITE X /\ BIJ e X (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k)
        ==> rh_price_cost k P (rh_view_comap X V e) (\x. TT (e x)) =
            rh_price_cost k P V TT`,
  ASM_SMT_TAC[BIJ; INJ; RH_PRICE_VIEW_API_COMAP_CARRIER; RH_PRICE_COST_EQUIV]);;

let RH_PRICE_COST_CENTER_COMAP = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option)
    (V:(real^N)view) Y f TT.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\ FINITE Y /\
        (!y. y IN Y ==> f y IN rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_bot_le
              (rh_price_cost k P (rh_view_center (rh_view_comap Y V f))
                 (\y. TT (f y)))
              (rh_price_cost k P (rh_view_center V) TT)`,
  ASM_SIMP_TAC[RH_PRICE_VIEW_API_IRES_BOT_LEMMA; RH_VIEW_IRES_CENTER_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* Realizations and placement.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_COST_VIEW = prove
 (`!(k:A ring) v (P:flex_price) L TT.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_price_cost k P (tr_tensor_layout_view L) TT = P L TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM; rh_price_cost] THEN
  CONJ_TAC THEN TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_IRES THEN
  EXISTS_TAC `{}:A->bool` THEN
  ASM_SMT_TAC[RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN;
    TR_TENSOR_LAYOUT_IRES_EXPAND; TR_TENSOR_LAYOUT_IRES_OF_EXPANSION]);;

let RH_PRICE_COST_REALIZE = prove
 (`!(k:A ring) v (P:flex_price) L (V:(S)view) f TT.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        rh_view_comap (rh_view_carrier V) (tr_tensor_layout_view L) f = V /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_price_cost k P V TT =
            P L (rh_view_push k (rh_view_carrier V) f TT)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN rh_view_carrier (V:(S)view) ==> (f:idx->idx) x IN
        tr_tensor_layout_fmt (L:(S)layout)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `rh_view_carrier:(S)view->idx->bool`) THEN
    REWRITE_TAC[RH_VIEW_REL_COMAP; TR_TENSOR_LAYOUT_REL_VIEW] THEN SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `rh_price_cost k (P:flex_price)
      (rh_view_comap (rh_view_carrier (V:(S)view))
         (tr_tensor_layout_view L) f) TT` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_COST_COMAP; TR_TENSOR_LAYOUT_REL_VIEW;
    TR_TENSOR_LAYOUT_FINITE; RH_PRICE_COST_VIEW; rh_view_push; RING_SUM]);;

let RH_PRICE_COST_MAP = prove
 (`!(k:A ring) v (P:flex_price) (V:(I)view) q TT.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_price_cost k P (rh_view_map V q) TT =
            P (tr_tensor_layout_map (rh_view_layout V) q)
              (rh_view_expand k V TT)`,
  ASM_SMT_TAC[RH_PRICE_COST_REALIZE; RH_VIEW_REL_MAP; TR_TENSOR_LAYOUT_VIEW_MAP;
    RH_VIEW_COMAP_MAP; RH_VIEW_COMAP_ENCODE; rh_view_expand]);;

let RH_PRICE_COST_MAP_EQ_BOT = prove
 (`!(k:A ring) v (P:flex_price) (V:(I)view) q TT.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> (rh_price_cost k P (rh_view_map V q) TT = NONE <=>
             !y. y IN rh_view_space V ==> rh_view_expand k V TT y = ring_0 k)`,
  ASM_SMT_TAC[RH_PRICE_COST_MAP; RH_FLEX_PRICE_VAL_EQ_BOT;
    RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN; TR_TENSOR_LAYOUT_REL_MAP; RH_VIEW_LAYOUT]);;

(* ------------------------------------------------------------------------- *)
(* Kernels.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_COST_MUL = prove
 (`!(k:A ring) v (P:flex_price) R (V:(S)view) TT m.
        rh_flex_price k v P /\ (!a. a IN R ==> v a <= &1) /\
        FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_pure (subring_generated k R) V m
        ==> rh_bot_le (rh_price_cost k P V (\x. ring_mul k (TT x) (m x)))
                      (rh_price_cost k P V TT)`,
  ASM_SMT_TAC[RH_PRICE_COST_LE_OF_IRES; RH_VIEW_IRES_MUL]);;

let RH_PRICE_COST_KERNEL_IMAGE = prove
 (`!(k:A ring) v (P:flex_price) R
    (V:(S)view) (V':(S)view) (L:(S)layout) f TT U g.
        rh_flex_price k v P /\ (!a. a IN R ==> v a <= &1) /\
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier V') /\
        (!x. x IN rh_view_carrier V ==> f x IN rh_view_carrier V') /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        rh_view_le (rh_view_comap (rh_view_carrier V) V' f) V /\
        rh_view_pure (subring_generated k R)
          (rh_view_prod V (tr_tensor_layout_view L)) g /\
        (!y z. y IN rh_view_carrier V' /\ z IN tr_tensor_layout_fmt L
               ==> U (ixpair y z) =
                   ring_sum k {x | x IN rh_view_carrier V /\ f x = y}
                     (\x. ring_mul k (TT x) (g (ixpair x z))))
        ==> rh_bot_le
              (rh_price_cost k P (rh_view_prod V' (tr_tensor_layout_view L)) U)
              (rh_price_cost k P V TT)`,
  REPEAT STRIP_TAC THEN TR_ASM_MATCH_MP_TAC RH_PRICE_COST_LE_OF_IRES THEN
  EXISTS_TAC `R:A->bool` THEN ASM_SMT_TAC[RH_VIEW_IRES_KERNEL_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Basic values.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_COST_EQ_BOT = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) TT.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V)
        ==> (rh_price_cost k P V TT = NONE <=>
             !y. y IN rh_view_space V ==> rh_view_expand k V TT y = ring_0 k)`,
  ASM_SMT_TAC[rh_price_cost; RH_FLEX_PRICE_VAL_EQ_BOT;
    RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN; RH_VIEW_LAYOUT]);;

let RH_PRICE_COST_EQ_BOT_OF_SEPARATES = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) TT.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        rh_view_separates V /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> (rh_price_cost k P V TT = NONE <=>
             !x. x IN rh_view_carrier V ==> TT x = ring_0 k)`,
  ASM_SMT_TAC[RH_PRICE_COST_EQ_BOT; RH_VIEW_SEPARATES_EXPAND_EQ_ZERO]);;

let RH_PRICE_COST_ZERO = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view).
        rh_flex_price k v P ==> rh_price_cost k P V (\x. ring_0 k) = NONE`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_cost] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RH_VIEW_EXPAND_ZERO; RH_FLEX_PRICE_VAL_ZERO]);;

let RH_PRICE_COST_ATOM_ONE = prove
 (`!(k:A ring) v (P:flex_price) s X.
        rh_flex_price k v P /\ FINITE X /\ ~(X = {})
        ==> rh_price_cost k P (rh_view_atom s X) (\x. ring_1 k) = SOME(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `s:S` o
    MATCH_MP TR_TENSOR_LAYOUT_VIEW_ATOM) THEN
  ASM_SMT_TAC[RH_PRICE_COST_VIEW; RING_1; RH_FLEX_PRICE_VAL_ONE;
    TR_TENSOR_LAYOUT_REL_ATOM]);;

(* ------------------------------------------------------------------------- *)
(* Products.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_VIEW_API_PROD_REALIZE_LEMMA = prove
 (`!V V':(S)view.
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier V')
        ==> rh_view_comap (rh_view_carrier (rh_view_prod V V'))
              (tr_tensor_layout_view
                 (tr_tensor_layout_prod (rh_view_layout V) (rh_view_layout V')))
              (\p. ixpair (rh_view_encode V (ixfst p))
                          (rh_view_encode V' (ixsnd p))) =
            rh_view_prod V V'`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; TR_TENSOR_LAYOUT_REL_VIEW;
    TR_TENSOR_LAYOUT_REL_PROD_PAIR; RH_VIEW_REL_PROD; TR_BASIC_IXPROD_FST_SND;
    RH_VIEW_REL_LAYOUT_ENCODE]);;

let RH_PRICE_VIEW_API_PI_REALIZE_LEMMA = prove
 (`!(J:B->bool) (V:B->(S)view).
        FINITE J /\ (!i. i IN J ==> FINITE (rh_view_carrier (V i)))
        ==> rh_view_comap (rh_view_carrier (rh_view_pi J V))
              (tr_tensor_layout_view
                 (tr_tensor_layout_pi J (\i. rh_view_layout (V i))))
              (\x. ixfun J (\i. rh_view_encode (V i) (ixapp J x i))) =
            rh_view_pi J V`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; TR_TENSOR_LAYOUT_REL_VIEW;
               TR_TENSOR_LAYOUT_REL_PI_FUN; RH_VIEW_REL_PI] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; RH_VIEW_REL_LAYOUT_ENCODE]);;

let RH_PRICE_COST_TMUL = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) V' TT U.
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier V') /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        (!y. y IN rh_view_carrier V' ==> U y IN ring_carrier k)
        ==> rh_price_cost k P (rh_view_prod V V') (tr_tensor_tmul k TT U) =
            rh_bot_add (rh_price_cost k P V TT) (rh_price_cost k P V' U)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_prod (rh_view_layout (V:(S)view))
                                        (rh_view_layout (V':(S)view))`;
                 `rh_view_prod (V:(S)view) V'`;
                 `\p. ixpair (rh_view_encode (V:(S)view) (ixfst p))
                             (rh_view_encode (V':(S)view) (ixsnd p))`;
                 `tr_tensor_tmul k (TT:idx->A) U`] RH_PRICE_COST_REALIZE) THEN
  ASM_SIMP_TAC[RH_PRICE_VIEW_API_PROD_REALIZE_LEMMA; RH_VIEW_REL_PROD] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FORALL_IN_IXPROD;
               TR_TENSOR_TMUL_APPLY; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `(P:flex_price)
      (tr_tensor_layout_prod (rh_view_layout (V:(S)view))
                             (rh_view_layout (V':(S)view)))
      (tr_tensor_tmul k (rh_view_expand k V TT) (rh_view_expand k V' U))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[rh_view_push; RING_SUM; rh_view_expand;
      RH_VIEW_PUSH_TMUL];
    REWRITE_TAC[rh_price_cost] THEN TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_TMUL THEN
    ASM_REWRITE_TAC[RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN]]);;

let RH_PRICE_COST_TPI = prove
 (`!(k:A ring) v (P:flex_price) (J:I->bool)
    (V:I->(S)view) TT.
        rh_flex_price k v P /\ FINITE J /\
        (!i. i IN J ==> FINITE (rh_view_carrier (V i))) /\
        (!i x. i IN J /\ x IN rh_view_carrier (V i)
               ==> TT i x IN ring_carrier k)
        ==> rh_price_cost k P (rh_view_pi J V) (tr_tensor_tpi k J TT) =
            rh_bot_sum J (\i. rh_price_cost k P (V i) (TT i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_pi (J:I->bool)
                    (\i. rh_view_layout ((V:I->(S)view) i))`;
                 `rh_view_pi (J:I->bool) (V:I->(S)view)`;
                 `\x. ixfun (J:I->bool)
                        (\i. rh_view_encode ((V:I->(S)view) i) (ixapp J x i))`;
                 `tr_tensor_tpi k (J:I->bool) (TT:I->idx->A)`]
         RH_PRICE_COST_REALIZE) THEN
  ASM_SIMP_TAC[RH_PRICE_VIEW_API_PI_REALIZE_LEMMA; RH_VIEW_REL_PI] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPI; TR_TENSOR_TPI_APPLY;
     RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(P:flex_price)
      (tr_tensor_layout_pi (J:I->bool)
         (\i. rh_view_layout ((V:I->(S)view) i)))
      (tr_tensor_tpi k J (\i. rh_view_expand k (V i) (TT i)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_FORALL_IN_IXPI] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rh_view_push; RING_SUM];
      X_GEN_TAC `g:I->idx` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `J:I->bool`;
                     `\i. rh_view_carrier ((V:I->(S)view) i)`;
                     `\i. rh_view_encode ((V:I->(S)view) i)`;
                     `TT:I->idx->A`; `g:I->idx`] RH_VIEW_PUSH_TPI) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[rh_view_expand]];
    REWRITE_TAC[rh_price_cost] THEN
    ASM_SMT_TAC[RH_FLEX_PRICE_VAL_TPI; RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN]]);;

let RH_PRICE_COST_TPOW = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) TT n.
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_price_cost k P (rh_view_pow V n) (tr_tensor_tpow k TT n) =
            rh_bot_sum {i:num | i < n} (\i. rh_price_cost k P V TT)`,
  ASM_SIMP_TAC[rh_view_pow; tr_tensor_tpow; RH_PRICE_COST_TPI; FINITE_NUMSEG_LT]);;

let RH_PRICE_COST_PROD_ONE = prove
 (`!(k:A ring) v (P:flex_price) (V:(S)view) V'.
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier V')
        ==> rh_price_cost k P (rh_view_prod V V') (\x. ring_1 k) =
            rh_bot_add (rh_price_cost k P V (\x. ring_1 k))
                       (rh_price_cost k P V' (\x. ring_1 k))`,
  ASM_SMT_TAC[RH_PRICE_COST_TMUL; RING_1; RH_PRICE_VIEW_API_COST_CONGR;
    TR_TENSOR_TMUL_APPLY; RING_MUL_LID]);;

let RH_PRICE_COST_PI_ONE = prove
 (`!(k:A ring) v (P:flex_price) (J:I->bool)
    (V:I->(S)view).
        rh_flex_price k v P /\ FINITE J /\
        (!i. i IN J ==> FINITE (rh_view_carrier (V i)))
        ==> rh_price_cost k P (rh_view_pi J V) (\x. ring_1 k) =
            rh_bot_sum J (\i. rh_price_cost k P (V i) (\x. ring_1 k))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_PRICE_COST_TPI; RING_1] THEN
  MATCH_MP_TAC RH_PRICE_VIEW_API_COST_CONGR THEN
  REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT_1]);;
