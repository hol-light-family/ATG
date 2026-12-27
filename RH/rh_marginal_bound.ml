(* ========================================================================= *)
(* Pricing the marginal degeneration. A restriction kernel over the ambient  *)
(* ring (RH_VIEW_RES_KERNEL), the price inequality for polynomial            *)
(* degeneration after extension of scalars on views                          *)
(* (RH_PRICE_COST_SPECIALIZE), the cost comparison for a single degeneration *)
(* with a kernel (RH_MARGINAL_BOUND_KERNEL_STEP_GEN), the marginal bound for *)
(* scalar fields of characteristic q and the groups of integers modulo q^e   *)
(* (RH_MARGINAL_BOUND), and its form for centered views                      *)
(* (RH_MARGINAL_BOUND_CENTER).                                               *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_marginal_linear_view.ml,                   *)
(* RH/rh_marginal_kernel.ml and Tensor/rh_price_view_cost.ml).               *)
(* - Prices: value functions P with rh_price k W (rh_triv_av k) P, sites     *)
(*   real^N with origin vec 0 wherever centers occur. The views have FINITE  *)
(*   carriers; tensors have values in ring_carrier k on the carrier. The     *)
(*   tensor 1 is \z. ring_1 k.                                               *)
(* - The fields of the extension of scalars are rings l:B ring with field l  *)
(*   and INFINITE (ring_carrier l); ring homomorphisms are sg:A->B with      *)
(*   ring_homomorphism (k,l) sg; polynomials as in                           *)
(*   RH/rh_spectral_price_specialization.ml (poly_ring l (:1), poly_eval).   *)
(*   Restriction of views is rh_view_res; RH_VIEW_RES_KERNEL is the case     *)
(*   R = ring_carrier k of RH_VIEW_IRES_KERNEL (pure over k itself).         *)
(* - RH_MARGINAL_BOUND_KERNEL_STEP_GEN: the kernel is the predicate          *)
(*   rh_marginal_kernel l Is Js Ys Lz Mz n m center old added poly of        *)
(*   RH/rh_marginal_kernel.ml, on a label set Ys of any type, matched with   *)
(*   the finite set Xs:idx->bool (views need idx-coded labels) by an         *)
(*   injective decoding dec (IMAGE dec Xs = Ys), with signals L:I->idx->H,   *)
(*   M:J->idx->H inducing the same relations as Lz o dec and Mz o dec (H     *)
(*   need not be finite: the signals take finitely many values on Xs). The   *)
(*   n-fold multiple of a cost c is rh_bot_sum over the numbers below n of   *)
(*   the constant c (as in Tensor/rh_price_basic.ml). x maps the carrier of  *)
(*   V into Xs.                                                              *)
(* - RH_MARGINAL_BOUND: the group is any idx group g isomorphic to           *)
(*   integer_mod_group (q EXP e), with prime q and ring_char k = q.          *)
(* - RH_MARGINAL_BOUND_CENTER: the group has abelian_group g and             *)
(*   FINITE (group_carrier g); V has a FINITE nonempty carrier; the central  *)
(*   price is rh_price_center k P (real valued).                             *)
(* - Internal lemmas. RH_MARGINAL_BOUND_AMPLIFYING passes from the bounds    *)
(*   between sums of n terms, for all n, to the bound for one term. In the   *)
(*   proof of RH_MARGINAL_BOUND_KERNEL_STEP_GEN the output layout has atoms  *)
(*   on canonical representatives of the n-tuples                            *)
(*   (RH_MARGINAL_BOUND_STEP_CANON, _STEP_CANON_FUN); the format and the     *)
(*   relation of the graph layout are RH_MARGINAL_BOUND_STEP_OUT; tuples of  *)
(*   labels are ixpow codes (RH_MARGINAL_BOUND_STEP_REINDEX_GEN); the        *)
(*   rewriting by RH_PRICE_COST_TPOW, RH_PRICE_COST_TMUL is                  *)
(*   RH_MARGINAL_BOUND_STEP_COST_FORM. In RH_MARGINAL_BOUND the kernels of   *)
(*   RH/rh_marginal_interpolation.ml (their labels are int functions, the    *)
(*   tuples of residues modulo q EXP e over As) are moved to idx-coded       *)
(*   labels through the isomorphism (RH_MARGINAL_BOUND_LINEAR,               *)
(*   RH_MARGINAL_BOUND_RING_GROUP_SUM); the algebraic closure is that of     *)
(*   Library/fieldtheory.ml. RH_MARGINAL_BOUND_EXPAND_CONGR is a congruence  *)
(*   for rh_view_expand.                                                     *)
(* The proofs also use RH_PRICE_COE_CENTER and RH_LABEL_CENTERED_PRICE_REP   *)
(* of RH/rh_label_centered_price.ml.                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_marginal_linear_view.ml";;
needs "RH/rh_marginal_kernel.ml";;
needs "RH/rh_marginal_interpolation.ml";;
needs "RH/rh_spectral_price_specialization.ml";;
needs "Tensor/rh_price_view_restrictions.ml";;
needs "RH/rh_label_centered_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Polynomial specialization on views.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_RES_KERNEL = prove
 (`!(k:A ring) (V:(S)view) (V':(S)view) (L:(S)layout) TT U g.
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier V') /\
        (!x y. x IN rh_view_carrier V /\ y IN rh_view_carrier V'
               ==> TT (ixpair x y) IN ring_carrier k) /\
        rh_view_pure k
          (rh_view_prod V (rh_view_prod V' (tr_tensor_layout_view L))) g /\
        (!x z. x IN rh_view_carrier V /\ z IN tr_tensor_layout_fmt L
               ==> U (ixpair x z) =
                   ring_sum k (rh_view_carrier V')
                     (\y. ring_mul k (TT (ixpair x y))
                                     (g (ixpair x (ixpair y z)))))
        ==> rh_view_res k (rh_view_prod V V') TT
              (rh_view_prod V (tr_tensor_layout_view L)) U`,
  ASM_SMT_TAC[rh_view_res; RH_VIEW_IRES_KERNEL; SUBRING_GENERATED_RING_CARRIER]);;

let RH_MARGINAL_BOUND_EXPAND_CONGR = prove
 (`!(k:A ring) (V:(S)view) TT TT' y.
        (!x. x IN rh_view_carrier V ==> TT x = TT' x)
        ==> rh_view_expand k V TT y = rh_view_expand k V TT' y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_expand; rh_view_push] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let RH_PRICE_COST_SPECIALIZE = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (l:B ring) (sg:A->B) (V:(S)view) (TT:idx->A) (V':(S)view) (U:idx->A)
    (f:idx->(1->num)->B).
     rh_price k W (rh_triv_av k) P /\
     field l /\ INFINITE (ring_carrier l) /\ ring_homomorphism (k,l) sg /\
     FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier V') /\
     (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
     (!y. y IN rh_view_carrier V' ==> U y IN ring_carrier k) /\
     (!y. y IN rh_view_carrier V'
          ==> f y IN ring_carrier (poly_ring l (:1))) /\
     (!t. t IN ring_carrier l /\ ~(t = ring_0 l)
          ==> rh_view_res l V (\x. sg (TT x)) V'
                (\y. poly_eval l (f y) t)) /\
     (!y. y IN rh_view_carrier V'
          ==> poly_eval l (f y) (ring_0 l) = sg (U y))
     ==> rh_bot_le (rh_price_cost k P V' U) (rh_price_cost k P V TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_price_cost] THEN
  MATCH_MP_TAC RH_PRICE_VAL_SPECIALIZE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `W:(S->bool)->real`; `l:B ring`; `sg:A->B`;
                        `rh_view_expand (poly_ring (l:B ring) (:1)) (V':(S)view) f`] THEN
  ASM_REWRITE_TAC[RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:B` THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:B`) THEN
    ASM_REWRITE_TAC[rh_view_res; rh_view_i_res; TR_TENSOR_LAYOUT_IRES_TOP] THEN
    SUBGOAL_THEN
     `(\x. (sg:A->B) (rh_view_expand (k:A ring) (V:(S)view) TT x)) =
      rh_view_expand l V (\x. sg (TT x)) /\
      (\y. poly_eval (l:B ring)
             (rh_view_expand (poly_ring l (:1)) (V':(S)view) f y) t) =
      rh_view_expand l V' (\y. poly_eval l (f y) t)`
      (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[RH_VIEW_EXPAND_HOM; RING_HOMOMORPHISM_POLY_EVAL];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (l:B ring) (:1)`; `l:B ring`;
                   `\p:(1->num)->B. poly_eval (l:B ring) p (ring_0 l)`; `V':(S)view`;
                   `f:idx->(1->num)->B`; `y:idx`] RH_VIEW_EXPAND_HOM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EVAL; RING_0; RH_VIEW_EXPAND_HOM;
      RH_MARGINAL_BOUND_EXPAND_CONGR]]);;

(* ------------------------------------------------------------------------- *)
(* Pricing a single degeneration.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_MARGINAL_BOUND_STEP_COST_FORM = prove
 (`!(k:A ring) (P:flex_price) (Va:(S)view) (Vb:(S)view)
    TA n n'.
        rh_flex_price k (rh_triv_av k) P /\
        FINITE (rh_view_carrier Va) /\ FINITE (rh_view_carrier Vb) /\
        (!z. z IN rh_view_carrier Va ==> TA z IN ring_carrier k)
        ==> rh_bot_add (rh_bot_sum {i | i < n} (\i. rh_price_cost k P Va TA))
                       (rh_bot_sum {i | i < n'}
                          (\i. rh_price_cost k P Vb (\z. ring_1 k))) =
            rh_price_cost k P (rh_view_prod (rh_view_pow Va n) (rh_view_pow Vb n'))
              (tr_tensor_tmul k (tr_tensor_tpow k TA n) (\z. ring_1 k))`,
  ASM_SIMP_TAC[RH_PRICE_COST_TMUL; RH_VIEW_REL_POW; TR_BASIC_FINITE_IXPOW; RING_1; tr_tensor_tpow;
    TR_TENSOR_TPI_APPLY; RING_PRODUCT; RH_PRICE_COST_TPOW; rh_view_pow; RH_PRICE_COST_PI_ONE;
    FINITE_NUMSEG_LT]);;

let RH_MARGINAL_BOUND_STEP_CANON = prove
 (`!(h:idx->C) (D:idx->bool).
        ?can:idx->idx.
          (!u. u IN D ==> can u IN D /\ h (can u) = h u) /\
          (!u v. u IN D /\ v IN D ==> (can u = can v <=> h u = h v))`,
  MATCH_ACCEPT_TAC RH_LABEL_CENTERED_PRICE_REP);;

let RH_MARGINAL_BOUND_STEP_OUT = prove
 (`!(z0:S) (Is:I->bool) (Js:J->bool) (s:I->S) (r:J->S) X
    (A:I->idx->bool) (B:J->idx->bool).
     FINITE Is /\ FINITE Js /\ FINITE X /\ (!i. FINITE (A i)) /\
     (!j. FINITE (B j))
     ==> tr_tensor_layout_fmt
           (tr_tensor_layout_prod (tr_tensor_layout_atom z0 X)
              (tr_tensor_layout_prod
                 (tr_tensor_layout_pi Is (\i. tr_tensor_layout_atom (s i) (A i)))
                 (tr_tensor_layout_pi Js (\j. tr_tensor_layout_atom (r j) (B j))))) =
         ixprod X (ixprod (ixpi Is A) (ixpi Js B)) /\
         !t p p'.
           tr_tensor_layout_rel
             (tr_tensor_layout_prod (tr_tensor_layout_atom z0 X)
                (tr_tensor_layout_prod
                   (tr_tensor_layout_pi Is (\i. tr_tensor_layout_atom (s i) (A i)))
                   (tr_tensor_layout_pi Js (\j. tr_tensor_layout_atom (r j) (B j)))))
             t p p' <=>
           p IN ixprod X (ixprod (ixpi Is A) (ixpi Js B)) /\
           p' IN ixprod X (ixprod (ixpi Is A) (ixpi Js B)) /\
           (t = z0 ==> ixfst p = ixfst p') /\
           (!i. i IN Is /\ t = s i
                ==> ixapp Is (ixfst (ixsnd p)) i = ixapp Is (ixfst (ixsnd p')) i) /\
           (!j. j IN Js /\ t = r j
                ==> ixapp Js (ixsnd (ixsnd p)) j = ixapp Js (ixsnd (ixsnd p')) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI;
               TR_TENSOR_LAYOUT_REL_ATOM; ETA_AX] THEN
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXAPP_IN_IXPI]);;

let RH_MARGINAL_BOUND_STEP_CANON_FUN = prove
 (`!(Is:I->bool) (L:I->idx->G) (X:idx->bool) n (c:I->idx->idx) a u.
     FINITE Is /\
     (!i. (!u. u IN ixpow X n
               ==> c i u IN ixpow X n /\
                   (!h. h < n ==> L i (ixapp {h | h < n} (c i u) h) =
                                  L i (ixapp {h | h < n} u h))) /\
          (!u v. u IN ixpow X n /\ v IN ixpow X n
                 ==> (c i u = c i v <=>
                      !h. h < n ==> L i (ixapp {h | h < n} u h) =
                                    L i (ixapp {h | h < n} v h)))) /\
     a IN ixpi Is (\i. IMAGE (c i) (ixpow X n)) /\ u IN ixpow X n
     ==> ((!i h. i IN Is /\ h < n
                 ==> L i (ixapp {h | h < n} u h) =
                     L i (ixapp {h | h < n} (ixapp Is a i) h)) <=>
          a = ixfun Is (\i. c i u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c")
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!i. i IN Is ==> ?v. v IN ixpow X n /\ ixapp Is a i = (c:I->idx->idx) i v`
  (LABEL_TAC "av") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Is:I->bool`; `\i. IMAGE ((c:I->idx->idx) i) (ixpow X n)`;
                   `a:idx`; `i:I`] TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC(ISPEC `Is:I->bool` TR_BASIC_IXPI_EXT) THEN
    MAP_EVERY EXISTS_TAC [`\i. IMAGE ((c:I->idx->idx) i) (ixpow X n)`;
                          `\i. IMAGE ((c:I->idx->idx) i) (ixpow X n)`] THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; FUN_IN_IMAGE];
    ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN]]);;

let RH_MARGINAL_BOUND_STEP_REINDEX_GEN = prove
 (`!(l:B ring) (X:idx->bool) (Ys:Y->bool) (dec:idx->Y) m (K:(num->Y)->B).
        IMAGE dec X = Ys /\ (!v w. v IN X /\ w IN X /\ dec v = dec w ==> v = w)
        ==> ring_sum l (cartesian_product {h | h < m} (\h. Ys)) K =
            ring_sum l (ixpow X m)
              (\y. K (RESTRICTION {h | h < m} (\h. dec (ixapp {h | h < m} y h))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cartesian_product {h | h < m} (\h. Ys) =
    IMAGE (\y. RESTRICTION {h | h < m} (\h. (dec:idx->Y) (ixapp {h | h < m} y h)))
          (ixpow X m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `z:num->Y` THEN EQ_TAC THENL
     [REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN STRIP_TAC THEN
      EXISTS_TAC `ixfun {h:num | h < m} (\h. @v. v IN X /\ (dec:idx->Y) v = (z:num->Y) h)` THEN
      SUBGOAL_THEN `!h:num. h < m ==> (@v. v IN X /\ (dec:idx->Y) v = (z:num->Y) h) IN X /\
                                  dec (@v. v IN X /\ dec v = z h) = z h`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_IMAGE];
        ALL_TAC] THEN
      ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN;
        TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW];
      ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; FUN_IN_IMAGE;
        TR_TENSOR_PRICE_POWER_IXPOW_APP]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:idx`; `y':idx`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`{h:num | h < m}`; `\h:num. (X:idx->bool)`;
                         `\h:num. (X:idx->bool)`] TR_BASIC_IXPI_EXT) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ixpow; TR_TENSOR_PRICE_POWER_IXPOW_APP; RESTRICTION];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let RH_MARGINAL_BOUND_KERNEL_STEP_GEN = prove
 (`!(l:B ring) (Is:I->bool) (Js:J->bool) (Ys:Y->bool)
    (Lz:I->Y->G) (Mz:J->Y->G) n m center old added poly
    (k:A ring) (W:(real^N->bool)->real)
    (P:(real^N)layout->(idx->A)->real option) (sg:A->B)
    (Xs:idx->bool) (dec:idx->Y) (L:I->idx->H) (M:J->idx->H)
    (s:I->real^N) (r:J->real^N) (V:(real^N)view) (TT:idx->A) (x:idx->idx).
     rh_marginal_kernel l Is Js Ys Lz Mz n m center old added poly /\
     INFINITE (ring_carrier l) /\
     rh_price k W (rh_triv_av k) P /\ ring_homomorphism (k,l) sg /\
     FINITE Xs /\ IMAGE dec Xs = Ys /\
     (!v w. v IN Xs /\ w IN Xs /\ dec v = dec w ==> v = w) /\
     (!i v w. i IN Is /\ v IN Xs /\ w IN Xs
              ==> (L i v = L i w <=> Lz i (dec v) = Lz i (dec w))) /\
     (!j v w. j IN Js /\ v IN Xs /\ w IN Xs
              ==> (M j v = M j w <=> Mz j (dec v) = Mz j (dec w))) /\
     FINITE (rh_view_carrier V) /\
     (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
     (!y. y IN rh_view_carrier V ==> x y IN Xs) /\
     rh_view_has V (vec 0) x /\
     rh_view_le
       (rh_view_comap (rh_view_carrier V) (rh_marginal_observe Xs Is s L) x) V
     ==> rh_bot_le
           (rh_bot_add
              (rh_bot_sum {i | i < n}
                 (\i. rh_price_cost k P
                        (rh_view_sup V
                           (rh_view_comap (rh_view_carrier V)
                              (rh_marginal_observe Xs Js r M) x)) TT))
              (rh_bot_sum {i | i < n}
                 (\i. rh_price_cost k P
                        (rh_view_center (rh_marginal_observe Xs Is s L))
                        (\z. ring_1 k))))
           (rh_bot_add
              (rh_bot_sum {i | i < n} (\i. rh_price_cost k P V TT))
              (rh_bot_sum {i | i < m}
                 (\i. rh_price_cost k P
                        (rh_view_center
                           (rh_view_sup (rh_marginal_observe Xs Is s L)
                                        (rh_marginal_observe Xs Js r M)))
                        (\z. ring_1 k))))`,
  let HAS_DECOMP_TAC =
    REWRITE_TAC[rh_view_has] THEN
  MAP_EVERY X_GEN_TAC [`w:idx`; `w':idx`] THEN
  REWRITE_TAC[RH_VIEW_REL_PROD; TR_TENSOR_LAYOUT_REL_VIEW] THEN
  USE_THEN "orel" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[RH_VIEW_REL_POW; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP] THEN
  SIMP_TAC[RH_MARGINAL_OBSERVE_REL; ASSUME `FINITE (Is:I->bool)`;
           ASSUME `FINITE (Js:J->bool)`] THEN
  STRIP_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!v w. v IN Xs /\ w IN Xs /\ (dec:idx->Y) v = dec w ==> v = w`
   (fun decinj ->
  ((FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  FIRST_ASSUM(LABEL_TAC "kern" o GEN_REWRITE_RULE I [rh_marginal_kernel]) THEN
  SUBGOAL_THEN `field (l:B ring) /\ FINITE (Is:I->bool) /\ FINITE (Js:J->bool)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "kern" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "relM" o check (fun th ->
    free_in `M:J->idx->H` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "relL" o check (fun th ->
    is_forall (concl th) && free_in `L:I->idx->H` (concl th))) THEN
  SUBGOAL_THEN `!v. v IN Xs ==> (dec:idx->Y) v IN Ys` (LABEL_TAC "decin") THENL
   [UNDISCH_TAC `IMAGE (dec:idx->Y) Xs = Ys` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_marginal_observe Xs (Is:I->bool) (s:I->real^N) (L:I->idx->H)) = Xs /\
    rh_view_carrier (rh_marginal_observe Xs (Js:J->bool) (r:J->real^N) (M:J->idx->H)) = Xs`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RH_MARGINAL_OBSERVE_REL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_sup V (rh_view_comap (rh_view_carrier V)
       (rh_marginal_observe Xs (Js:J->bool) (r:J->real^N) (M:J->idx->H)) x)) =
    rh_view_carrier (V:(real^N)view)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_MARGINAL_BOUND_STEP_COST_FORM; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP;
               INTER_IDEMPOT]) THEN
(MP_TAC(GEN `i:I` (ISPECL
    [`\u:idx. RESTRICTION {h:num | h < n} (\h. (L:I->idx->H) i (ixapp {h:num | h < n} u h))`;
     `(ixpow (Xs:idx->bool) n)`] RH_MARGINAL_BOUND_STEP_CANON)) THEN
  REWRITE_TAC[SKOLEM_THM; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `canL:I->idx->idx` (LABEL_TAC "cL")) THEN
  MP_TAC(GEN `j:J` (ISPECL
    [`\u:idx. RESTRICTION {h:num | h < n} (\h. (M:J->idx->H) j (ixapp {h:num | h < n} u h))`;
     `(ixpow (Xs:idx->bool) n)`] RH_MARGINAL_BOUND_STEP_CANON)) THEN
  REWRITE_TAC[SKOLEM_THM; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `canM:J->idx->idx` (LABEL_TAC "cM"))) THEN
(SUBGOAL_THEN `FINITE (ixpow (Xs:idx->bool) n) /\ FINITE (ixpow (rh_view_carrier (V:(real^N)view)) n)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`vec 0:real^N`; `Is:I->bool`; `Js:J->bool`; `s:I->real^N`; `r:J->real^N`; `(ixpow (Xs:idx->bool) n)`;
     `\i. IMAGE ((canL:I->idx->idx) i) (ixpow (Xs:idx->bool) n)`; `\j. IMAGE ((canM:J->idx->idx) j) (ixpow (Xs:idx->bool) n)`]
    RH_MARGINAL_BOUND_STEP_OUT)) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ofmt") (LABEL_TAC "orel")) THEN
  ABBREV_TAC
   `Lo = tr_tensor_layout_prod (tr_tensor_layout_atom (vec 0:real^N) (ixpow (Xs:idx->bool) n))
          (tr_tensor_layout_prod
             (tr_tensor_layout_pi (Is:I->bool)
                (\i. tr_tensor_layout_atom ((s:I->real^N) i)
                       (IMAGE ((canL:I->idx->idx) i) (ixpow Xs n))))
             (tr_tensor_layout_pi (Js:J->bool)
                (\j. tr_tensor_layout_atom ((r:J->real^N) j)
                       (IMAGE ((canM:J->idx->idx) j) (ixpow Xs n)))))`) THEN
(SUBGOAL_THEN
   `!e. e IN (ixpow (rh_view_carrier (V:(real^N)view)) n) ==> (ixfun {h:num | h < n} (\h. (x:idx->idx) (ixapp {h:num | h < n} e h))) IN (ixpow (Xs:idx->bool) n)`
  (LABEL_TAC "xe") THENL
   [ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW; TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. tr_tensor_tpow (k:A ring) (TT:idx->A) n z IN ring_carrier k) /\
    (!z. tr_tensor_tmul k (tr_tensor_tpow k TT n) (\z. ring_1 k) z IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_TPOW_APPLY; RING_MUL; RING_1; RING_PRODUCT];
    ALL_TAC] THEN
  ABBREV_TAC
   `gm = \z:idx. ixpair (ixfst z) (ixpair (ixsnd z) (ixpair
           (ixfun (Is:I->bool) (\i. (canL:I->idx->idx) i (ixsnd z)))
           (ixfun (Js:J->bool) (\j. (canM:J->idx->idx) j
              (ixfun {h:num | h < n}
                 (\h. (x:idx->idx) (ixapp {h:num | h < n} (ixfst z) h)))))))` THEN
  SUBGOAL_THEN
   `!w. w IN ixprod (ixpow (rh_view_carrier (V:(real^N)view)) n) (ixpow (Xs:idx->bool) n)
        ==> (gm:idx->idx) w IN
            ixprod (ixpow (rh_view_carrier V) n)
              (ixprod (ixpow Xs n)
                 (ixprod (ixpi (Is:I->bool) (\i. IMAGE ((canL:I->idx->idx) i) (ixpow Xs n)))
                         (ixpi (Js:J->bool) (\j. IMAGE ((canM:J->idx->idx) j) (ixpow Xs n)))))`
  (LABEL_TAC "gin") THENL
   [EXPAND_TAC "gm" THEN ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI; FUN_IN_IMAGE];
    ALL_TAC]) THEN
(TRANS_TAC RH_BOT_LE_TRANS `rh_price_cost k (P:(real^N)layout->(idx->A)->real option) (rh_view_prod
   (rh_view_pow (V:(real^N)view) n) (tr_tensor_layout_view (Lo:(real^N)layout))) (rh_view_push k
   (ixprod (ixpow (rh_view_carrier V) n) (ixpow (Xs:idx->bool) n)) (gm:idx->idx) (tr_tensor_tmul
   (k:A ring) (tr_tensor_tpow k (TT:idx->A) n) (\z. ring_1 k)))` THEN
  CONJ_TAC)) THENL
 [((W(MP_TAC o PART_MATCH (rand o rand)
      (ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`] RH_PRICE_COST_COMAP) o rand o snd) THEN
  ANTS_TAC)) THENL
 [(REWRITE_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_POW; TR_TENSOR_LAYOUT_REL_VIEW] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE]);
  (DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RH_PRICE_COST_MONO THEN
  EXISTS_TAC `rh_triv_av (k:A ring)` THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD;
    RH_PRICE_VIEW_API_COMAP_CARRIER; RH_VIEW_REL_PROD; RH_VIEW_REL_POW; RH_VIEW_REL_CENTER;
    TR_TENSOR_LAYOUT_REL_VIEW]) THEN
(REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
 X_GEN_TAC `t:real^N` THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`e:idx`; `u:idx`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`e':idx`; `u':idx`] THEN STRIP_TAC THEN EXPAND_TAC "gm" THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; RH_VIEW_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REL_VIEW] THEN
  USE_THEN "orel" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[TR_BASIC_IXPAIR]) THEN
ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; RH_VIEW_REL_POW; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP;
  RH_VIEW_REL_CENTER; RH_MARGINAL_OBSERVE_REL; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN;
  TR_TENSOR_PRICE_POWER_IXPOW_APP]];
  ((USE_THEN "kern" (fun th -> let ths = CONJUNCTS th in
     LABEL_TAC "kc" (el 4 ths) THEN LABEL_TAC "ko" (el 5 ths) THEN
     LABEL_TAC "ka" (el 6 ths) THEN LABEL_TAC "kp" (el 7 ths) THEN
     LABEL_TAC "keval" (el 8 ths) THEN LABEL_TAC "kzero" (el 9 ths)) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (sg:A->B) a IN ring_carrier l`
  (LABEL_TAC "sgc") THENL
   [UNDISCH_TAC `ring_homomorphism (k:A ring,l:B ring) sg` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PRICE_COST_SPECIALIZE THEN
  MAP_EVERY EXISTS_TAC [`W:(real^N->bool)->real`; `l:B ring`; `sg:A->B`; `(\y. ring_mul (poly_ring (l:B ring) (:1)) (poly_const l ((sg:A->B) (tr_tensor_tpow k (TT:idx->A) n (ixfst y)))) ((poly:(num->Y)->(num->Y)->(I->num->G)->(J->num->G)->(1->num)->B) (RESTRICTION {h:num | h < n} (\h. (dec:idx->Y) ((x:idx->idx) (ixapp {h:num | h < n} (ixfst y) h)))) (RESTRICTION {h:num | h < n} (\h. (dec:idx->Y) (ixapp {h:num | h < n} (ixfst (ixsnd y)) h))) (\i h. (Lz:I->Y->G) i ((dec:idx->Y) (ixapp {h:num | h < n} (ixapp (Is:I->bool) (ixfst (ixsnd (ixsnd y))) i) h))) (\j h. (Mz:J->Y->G) j ((dec:idx->Y) (ixapp {h:num | h < n} (ixapp (Js:J->bool) (ixsnd (ixsnd (ixsnd y))) j) h)))))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC)) THENL
 [(ASM_SIMP_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_POW; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP;
     INTER_IDEMPOT; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXPOW]);
  (REWRITE_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_POW; TR_TENSOR_LAYOUT_REL_VIEW] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE]);
  (REWRITE_TAC[rh_view_push; RING_SUM]);
  (ASM_SIMP_TAC[RING_MUL; POLY_CONST]);
  ((X_GEN_TAC `t:B` THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_VIEW_RES_KERNEL THEN EXISTS_TAC `(\w. ring_mul (l:B ring) ((center:B->(num->Y)->(num->Y)->(num->Y)->B) (t:B) (RESTRICTION {h:num | h < n} (\h. (dec:idx->Y) ((x:idx->idx) (ixapp {h:num | h < n} (ixfst w) h)))) (RESTRICTION {h:num | h < m} (\h. (dec:idx->Y) (ixapp {h:num | h < m} (ixfst (ixsnd w)) h))) (RESTRICTION {h:num | h < n} (\h. (dec:idx->Y) (ixapp {h:num | h < n} (ixfst (ixsnd (ixsnd w))) h)))) (ring_mul l (ring_product l (Is:I->bool) (\i. ((old:B->(num->G)->(num->G)->(num->G)->B) (t:B) ((Lz:I->Y->G) i o (RESTRICTION {h:num | h < n} (\h. (dec:idx->Y) ((x:idx->idx) (ixapp {h:num | h < n} (ixfst w) h))))) (Lz i o (RESTRICTION {h:num | h < m} (\h. (dec:idx->Y) (ixapp {h:num | h < m} (ixfst (ixsnd w)) h)))) (\h. (Lz:I->Y->G) i ((dec:idx->Y) (ixapp {h:num | h < n} (ixapp (Is:I->bool) (ixfst (ixsnd (ixsnd (ixsnd w)))) i) h)))))) (ring_product l (Js:J->bool) (\j. ((added:B->(num->G)->(num->G)->B) (t:B) ((Mz:J->Y->G) j o (RESTRICTION {h:num | h < m} (\h. (dec:idx->Y) (ixapp {h:num | h < m} (ixfst (ixsnd w)) h)))) (\h. (Mz:J->Y->G) j ((dec:idx->Y) (ixapp {h:num | h < n} (ixapp (Js:J->bool) (ixsnd (ixsnd (ixsnd (ixsnd w)))) j) h))))))))` THEN
  REPEAT CONJ_TAC)) THENL
 [(ASM_SIMP_TAC[RH_VIEW_REL_POW; TR_BASIC_FINITE_IXPOW]);
  (ASM_SIMP_TAC[RH_VIEW_REL_POW; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP; INTER_IDEMPOT;
     TR_BASIC_FINITE_IXPOW]);
  (ASM_SIMP_TAC[]);
  ((MATCH_MP_TAC RH_VIEW_PURE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_HAS_PURE THEN EXISTS_TAC `vec 0:real^N` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN USE_THEN "kc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RH_VIEW_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC RH_VIEW_PURE_PROD THEN ASM_REWRITE_TAC[] THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
      EXISTS_TAC `(s:I->real^N) i` THEN CONJ_TAC THENL
       [ALL_TAC;
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN USE_THEN "ko" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `j:J` THEN DISCH_TAC THEN MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
      EXISTS_TAC `(r:J->real^N) j` THEN CONJ_TAC THENL
       [ALL_TAC;
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN USE_THEN "ka" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]]])) THENL
 [HAS_DECOMP_TAC THEN AP_THM_TAC THEN BINOP_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `h:num` THEN
  DISCH_TAC THEN AP_TERM_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[rh_view_has]
      (ASSUME `rh_view_has (V:(real^N)view) (vec 0) (x:idx->idx)`)) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]];
  (SUBGOAL_THEN `!a b i. rh_view_rel (V:(real^N)view) ((s:I->real^N) i) a b /\ i IN Is
                       ==> (L:I->idx->H) i (x a) = L i (x b)` (LABEL_TAC "hold2") THENL
   [MP_TAC(SIMP_RULE[rh_view_le; RH_VIEW_REL_COMAP; RH_MARGINAL_OBSERVE_REL;
                     ASSUME `FINITE (Is:I->bool)`]
      (ASSUME `rh_view_le (rh_view_comap (rh_view_carrier V)
         (rh_marginal_observe Xs (Is:I->bool) (s:I->real^N) (L:I->idx->H)) x)
         (V:(real^N)view)`)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  HAS_DECOMP_TAC THEN MK_COMB_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION; IN_ELIM_THM] THEN X_GEN_TAC `h:num` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "relL" (fun th -> W(MP_TAC o PART_MATCH (rand o rand) th o snd)) THENL
   [ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "hold2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "relL" (K ALL_TAC) THEN ASM_SIMP_TAC[]]);
  (HAS_DECOMP_TAC THEN BINOP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION; IN_ELIM_THM] THEN X_GEN_TAC `h:num` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "relM" (fun th -> W(MP_TAC o PART_MATCH (rand o rand) th o snd)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REMOVE_THEN "relM" (K ALL_TAC) THEN ASM_SIMP_TAC[])];
  (MAP_EVERY X_GEN_TAC [`e:idx`; `z:idx`] THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_POW; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP; INTER_IDEMPOT] THEN
  USE_THEN "ofmt" (fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY; POLY_RING_CLAUSES]) THEN
(ASM_SIMP_TAC[RING_MUL_RID; POLY_EVAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL;
               POLY_EVAL_CONST] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND o
    check (fun th -> try lhand(concl th) = `z:idx` with _ -> false)) THEN
  USE_THEN "keval" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o rand o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXPOW_APP];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `Xs:idx->bool`; `Ys:Y->bool`; `dec:idx->Y`; `m:num`]
    RH_MARGINAL_BOUND_STEP_REINDEX_GEN) THEN
  ASM_REWRITE_TAC[decinj] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
(W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; RING_MUL; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC])];
  (REWRITE_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_POW; TR_TENSOR_LAYOUT_REL_VIEW] THEN
  USE_THEN "ofmt" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `e:idx` THEN DISCH_TAC THEN X_GEN_TAC `u:idx` THEN DISCH_TAC THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; POLY_RING_CLAUSES]) THEN
(ASM_SIMP_TAC[POLY_EVAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL; POLY_EVAL_CONST;
               RING_0] THEN
  USE_THEN "kzero" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o rand o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXPOW_APP];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM]) THEN
(SUBGOAL_THEN `!i. i IN (Is:I->bool) ==> ixapp Is a i IN (ixpow (Xs:idx->bool) n)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Is:I->bool`; `\i. IMAGE ((canL:I->idx->idx) i) (ixpow (Xs:idx->bool) n)`; `a:idx`; `i:I`]
      TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cL" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN (Js:J->bool) ==> ixapp Js b j IN (ixpow (Xs:idx->bool) n)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Js:J->bool`; `\j. IMAGE ((canM:J->idx->idx) j) (ixpow (Xs:idx->bool) n)`; `b:idx`; `j:J`]
      TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cM" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "relL" (fun thl -> REMOVE_THEN "relM" (fun thm ->
    ASM_SIMP_TAC[GSYM thl; GSYM thm; TR_TENSOR_PRICE_POWER_IXPOW_APP]))) THEN
(MP_TAC(ISPECL [`Is:I->bool`; `L:I->idx->H`; `Xs:idx->bool`; `n:num`;
                 `canL:I->idx->idx`; `a:idx`; `u:idx`] RH_MARGINAL_BOUND_STEP_CANON_FUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`Js:J->bool`; `M:J->idx->H`; `Xs:idx->bool`; `n:num`;
                 `canM:J->idx->idx`; `b:idx`; `(ixfun {h:num | h < n} (\h. (x:idx->idx) (ixapp {h:num | h < n} e h)))`] RH_MARGINAL_BOUND_STEP_CANON_FUN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "xe" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SIMP_TAC[TR_TENSOR_PRICE_POWER_IXAPP_IXFUN] THEN DISCH_THEN SUBST1_TAC]) THEN
(SUBGOAL_THEN
   `!w. w IN (ixprod (ixpow (rh_view_carrier (V:(real^N)view)) n) (ixpow (Xs:idx->bool) n))
        ==> ((gm:idx->idx) w = ixpair e (ixpair u (ixpair a b)) <=>
             w = ixpair e u /\ a = ixfun Is (\i. (canL:I->idx->idx) i u) /\
             b = ixfun Js (\j. (canM:J->idx->idx) j (ixfun {h:num | h < n} (\h. (x:idx->idx) (ixapp {h:num | h < n} e h)))))`
  (LABEL_TAC "geq") THENL
   [EXPAND_TAC "gm" THEN REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_push k (ixprod (ixpow (rh_view_carrier (V:(real^N)view)) n) (ixpow (Xs:idx->bool) n))
      (gm:idx->idx) (tr_tensor_tmul (k:A ring) (tr_tensor_tpow k (TT:idx->A) n) (\z. ring_1 k))
      (ixpair e (ixpair u (ixpair a b))) =
    if a = ixfun Is (\i. (canL:I->idx->idx) i u) /\
       b = ixfun Js (\j. (canM:J->idx->idx) j (ixfun {h:num | h < n} (\h. (x:idx->idx) (ixapp {h:num | h < n} e h))))
    then tr_tensor_tpow k (TT:idx->A) n e else ring_0 k`
  SUBST1_TAC THENL
   [REWRITE_TAC[RH_VIEW_PUSH_APPLY] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (ixprod (ixpow (rh_view_carrier (V:(real^N)view)) n) (ixpow (Xs:idx->bool) n)) (\w. if w = ixpair e u
                          then (if a = ixfun Is (\i. (canL:I->idx->idx) i u) /\
                                   b = ixfun Js (\j. (canM:J->idx->idx) j (ixfun {h:num | h < n} (\h. (x:idx->idx) (ixapp {h:num | h < n} e h))))
                                then tr_tensor_tpow k (TT:idx->A) n e else ring_0 k)
                          else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
      USE_THEN "geq" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(w:idx) IN (ixprod (ixpow (rh_view_carrier (V:(real^N)view)) n) (ixpow (Xs:idx->bool) n))`)]) THEN
      ASM_CASES_TAC `w = ixpair e u` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL_RID];
      ASM_REWRITE_TAC[RING_SUM_DELTA; TR_BASIC_IXPAIR_IN_IXPROD] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0])]]));;

(* ------------------------------------------------------------------------- *)
(* The marginal bound.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_MARGINAL_BOUND_AMPLIFYING = prove
 (`!x y u v c.
     (!n. ~(n = 0)
          ==> rh_bot_le
                (rh_bot_add (rh_bot_sum {i | i < n} (\i. y))
                            (rh_bot_sum {i | i < n} (\i. SOME u)))
                (rh_bot_add (rh_bot_sum {i | i < n} (\i. x))
                            (rh_bot_sum {i | i < n + c} (\i. SOME v))))
     ==> rh_bot_le y (rh_bot_add x (SOME(v - u)))`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; RH_SOFT_BOT_NSMUL_SOME;
              RH_BOT_ADD] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN `rh_bot_sum {i | i < 1} (\i:num. NONE:real option) = NONE`
    SUBST1_TAC THENL
     [REWRITE_TAC[RH_BOT_SUM_EQ_NONE; IN_ELIM_THM] THEN EXISTS_TAC `0` THEN
      ARITH_TAC;
      REWRITE_TAC[RH_BOT_ADD; RH_BOT_LE]];
    DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPEC `(abs(&c * v) + &1) / (a' - a - (v - u))` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N + 1`) THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ]]);;

let RH_MARGINAL_BOUND_RING_GROUP_SUM = prove
 (`!N (s:K->bool) (h:K->int).
        ~(N = 0) /\ FINITE s
        ==> ring_sum (integer_mod_ring N) s h = group_sum (integer_mod_group N) s h`,
  SIMP_TAC[GSYM RING_ADDITIVE_GROUP_INTEGER_MOD_RING; GROUP_SUM_RING_ADDITIVE_GROUP]);;

let RH_MARGINAL_BOUND_LINEAR = prove
 (`!(g:idx group) N (zf:int->idx) zb (As:idx->bool) (c:idx->int) v.
     ~(N = 0) /\ FINITE As /\
     group_isomorphisms (integer_mod_group N,g) (zf,zb) /\
     v IN ixpi As (\a. group_carrier g)
     ==> group_sum g As (\a. group_zpow g (ixapp As v a) (c a)) =
         zf (ring_sum (integer_mod_ring N) As
                (\a. ring_mul (integer_mod_ring N)
                       (ring_of_int (integer_mod_ring N) (c a))
                       (RESTRICTION As (\a. zb (ixapp As v a)) a)))`,
  REPEAT GEN_TAC THEN SIMP_TAC[RH_MARGINAL_BOUND_RING_GROUP_SUM;
    GSYM RING_ADDITIVE_GROUP_INTEGER_MOD_RING; group_isomorphisms] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`] TR_BASIC_IXAPP_IN_IXPI)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN (As:idx->bool)
        ==> (zb:idx->int) (ixapp As v a) IN ring_carrier (integer_mod_ring N)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (g,ring_additive_group (integer_mod_ring N)) (zb:idx->int)` THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_SUM_HOMOMORPHIC_IMAGE) th) o rand o snd)) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; RING_ADDITIVE_GROUP; RING_MUL; RING_OF_INT;
               RESTRICTION] THEN
  ASM_SMT_TAC[GROUP_SUM_EQ; o_THM; GROUP_ZPOW_RING_ADDITIVE_GROUP;
    GROUP_HOMOMORPHISM_ZPOW; RING_ADDITIVE_GROUP]);;

let RH_MARGINAL_BOUND = prove
 (`!(k:A ring) (W:(real^N->bool)->real)
    (P:(real^N)layout->(idx->A)->real option) q e (g:idx group).
     rh_price k W (rh_triv_av k) P /\ prime q /\ ring_char k = q /\
     integer_mod_group (q EXP e) isomorphic_group g
     ==> rh_marginal_bound k P g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_marginal_bound] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_marginal_linear_view] THEN
  ABBREV_TAC `Xg = ixpi (As:idx->bool) (\a. group_carrier (g:idx group))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `s:idx->real^N`
       (X_CHOOSE_THEN `L:idx->idx->idx` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (X_CHOOSE_TAC `cL:idx->idx->int` o
            REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) (LABEL_TAC "U"))))))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `J':idx->bool` (X_CHOOSE_THEN `r:idx->real^N`
       (X_CHOOSE_THEN `M:idx->idx->idx` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (X_CHOOSE_TAC `cM:idx->idx->int` o
            REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) (LABEL_TAC "U'"))))))
     STRIP_ASSUME_TAC)))))) THEN
  MAP_EVERY (fun s -> REMOVE_THEN s SUBST_ALL_TAC) ["U"; "U'"] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `zf:int->idx` (X_CHOOSE_THEN `zb:idx->int`
     (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE
        [group_isomorphisms; group_homomorphism; SUBSET; FORALL_IN_IMAGE] th))) o
    REWRITE_RULE[isomorphic_group; group_isomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN `~((q EXP e) = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (integer_mod_ring (q EXP e)) =
    group_carrier (integer_mod_group (q EXP e))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_RING; INTEGER_MOD_GROUP; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (group_carrier (g:idx group))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_FINITENESS; FINITE_INTEGER_MOD_GROUP;
     GROUP_ISOMORPHISM_IMP_ISOMORPHIC; group_isomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Xg:idx->bool) /\ ~(Xg = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Xg" THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI];
      EXISTS_TAC `ixfun (As:idx->bool) (\a. group_id (g:idx group))` THEN
      ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL EXISTS_ALGEBRAIC_CLOSURE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:(A#num) ring` (X_CHOOSE_THEN `j:A->A#num` MP_TAC)) THEN
  REWRITE_TAC[algebraic_closure; algebraic_extension; field_extension] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `INFINITE (ring_carrier (kc:(A#num) ring)) /\
                ring_homomorphism (k:A ring,kc) j /\ ring_char kc = q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
     RING_CHAR_MONOMORPHIC_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `Lz = \i (w:idx->int).
           ring_sum (integer_mod_ring (q EXP e)) (As:idx->bool)
             (\a. ring_mul (integer_mod_ring (q EXP e))
                    (ring_of_int (integer_mod_ring (q EXP e))
                       ((cL:idx->idx->int) i a)) (w a))` THEN
  ABBREV_TAC
   `Mz = \i (w:idx->int).
           ring_sum (integer_mod_ring (q EXP e)) (As:idx->bool)
             (\a. ring_mul (integer_mod_ring (q EXP e))
                    (ring_of_int (integer_mod_ring (q EXP e))
                       ((cM:idx->idx->int) i a)) (w a))` THEN
  ABBREV_TAC
   `dec = \v:idx. RESTRICTION (As:idx->bool) (\a. (zb:idx->int) (ixapp As v a))` THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `kc:(A#num) ring`; `As:idx->bool`;
                 `J:idx->bool`; `J':idx->bool`; `Lz:idx->(idx->int)->int`;
                 `Mz:idx->(idx->int)->int`] RH_MARGINAL_KERNELS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["Lz"; "Mz"] THEN
    CONJ_TAC THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THENL
     [EXISTS_TAC `(cL:idx->idx->int) i`; EXISTS_TAC `(cM:idx->idx->int) i`] THEN
    REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `cst:num` (LABEL_TAC "kfam"))] THEN
  SUBGOAL_THEN
   `!a v. a IN (As:idx->bool) /\ v IN Xg ==> ixapp As v a IN group_carrier (g:idx group)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (dec:idx->idx->int) Xg =
    cartesian_product (As:idx->bool) (\a. ring_carrier (integer_mod_ring (q EXP e)))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["dec"; "Xg"] THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    X_GEN_TAC `w:idx->int` THEN EQ_TAC THENL
     [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT];
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN STRIP_TAC THEN
      EXISTS_TAC `ixfun (As:idx->bool) (\a. (zf:int->idx) (w a))` THEN
      ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; FUN_EQ_THM; RESTRICTION; TR_BASIC_IXAPP_IXFUN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z'. z IN ring_carrier (integer_mod_ring (q EXP e)) /\
           z' IN ring_carrier (integer_mod_ring (q EXP e))
           ==> ((zf:int->idx) z = zf z' <=> z = z')`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i v w. i IN J /\ v IN Xg /\ w IN Xg
             ==> ((L:idx->idx->idx) i v = L i w <=>
                  (Lz:idx->(idx->int)->int) i (dec v) = Lz i (dec w))) /\
    (!i v w. i IN J' /\ v IN Xg /\ w IN Xg
             ==> ((M:idx->idx->idx) i v = M i w <=>
                  (Mz:idx->(idx->int)->int) i (dec v) = Mz i (dec w)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Lz"; "Mz"; "dec"] THEN
    ASM_SIMP_TAC[RH_MARGINAL_BOUND_LINEAR; RING_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_MARGINAL_BOUND_AMPLIFYING THEN EXISTS_TAC `cst:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "kfam" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `n:num` th) (ASSUME `~(n = 0)`))) THEN
  ASM_SIMP_TAC[RH_PRICE_COE_CENTER; RH_MARGINAL_OBSERVE_REL; RH_VIEW_REL_SUP;
               INTER_IDEMPOT] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RH_MARGINAL_BOUND_KERNEL_STEP_GEN)) THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; TR_BASIC_IXPI_EXT]);;

let RH_MARGINAL_BOUND_CENTER = prove
 (`!(k:A ring) (W:(real^N->bool)->real)
    (P:(real^N)layout->(idx->A)->real option) (g:idx group)
    (V:(real^N)view) (As:idx->bool) (x:idx->idx)
    (U:(real^N)view) (U':(real^N)view).
     rh_price k W (rh_triv_av k) P /\
     abelian_group g /\ FINITE (group_carrier g) /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\ FINITE As /\
     (!y. y IN rh_view_carrier V ==> x y IN ixpi As (\a. group_carrier g)) /\
     rh_marginal_bound k P g /\
     rh_marginal_linear_view g As U /\ rh_marginal_linear_view g As U' /\
     rh_view_le (rh_view_comap (rh_view_carrier V) U x) (rh_view_center V)
     ==> rh_price_center k P
           (rh_view_sup V (rh_view_comap (rh_view_carrier V) U' x)) -
         rh_price_center k P V
         <= rh_price_center k P (rh_view_sup U U') - rh_price_center k P U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_sup (V:(real^N)view)
      (rh_view_comap (rh_view_carrier V) (U':(real^N)view) (x:idx->idx))) =
    rh_view_carrier V`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP] THEN
    ASM_SMT_TAC[RH_MARGINAL_LINEAR_VIEW_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `a - b <= c:real <=> a <= b + c`; GSYM RH_BOT_LE; GSYM RH_BOT_ADD;
    RH_PRICE_COE_CENTER; RH_VIEW_CENTER_SUP_LEFT] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_marginal_bound]) THEN
  DISCH_THEN(MP_TAC o SPECL [`rh_view_center (V:(real^N)view)`;
    `\z:idx. ring_1 (k:A ring)`; `As:idx->bool`; `x:idx->idx`;
    `U:(real^N)view`; `U':(real^N)view`]) THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_CENTER; RH_VIEW_HAS_CENTER_ZERO; RING_1]);;
