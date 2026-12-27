(* ========================================================================= *)
(* Reordering mask applications. Equalities of pressures, also with a        *)
(* background weight, by the Yoneda trick and the universal property of      *)
(* applying masks: empty families, reindexing, splitting off one mask,       *)
(* commuting two families, concatenating families.                           *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_defs.ml,                                    *)
(* RH/rh_pressure_mask_embedding.ml, RH/rh_pressure_bose_yoneda.ml).         *)
(*  - The Bose law is not a hypothesis: the proofs cite the theorem          *)
(*    RH_BOSE_LAW (RH/rh_pressure_bose_proof.ml) at the typing               *)
(*    rh_pricing r k pr and 0 < t.                                           *)
(*  - The mask families are indexed by FINITE sets As, Bs of idx; the masks  *)
(*    and the signals are functions M:idx->rh_mask,                          *)
(*    z:idx->idx->(idx->num)->A, typed on As (rh_mask_valid,                 *)
(*    rh_bose_signals). The empty family is As = {}; a reindexing is e with  *)
(*    BIJ e As Bs; the family without the mask i is indexed by As DELETE i;  *)
(*    the concatenation of two families is ixcase M N over ixsum As Bs.      *)
(*  - Swapping the last two summands of a three-fold sum is the function     *)
(*    rh_bose_swap_right on codes; RH_BOSE_SWAP_RIGHT gives the bijection    *)
(*    of ixsum (ixsum X Y) Z onto ixsum (ixsum X Z) Y (and that it is its    *)
(*    own inverse there), RH_BOSE_SWAP_RIGHT_APPLY its values.               *)
(*  - The split lemmas are stated directly with As DELETE i.                 *)
(*  - Auxiliary lemmas RH_BOSE_REINDEX_...: projections and typing of mask   *)
(*    systems, bijections of row formats, and RH_BOSE_REINDEX_PEEL (peeling  *)
(*    one mask off a family, for any index bijection; used for the split     *)
(*    lemmas).                                                               *)
(*  - The tactic RH_BOSE_REINDEX_YONEDA_TAC is the argument that the         *)
(*    reindexing, peeling, commutation and concatenation theorems share:     *)
(*    the Yoneda trick along a bijection of the row formats of two systems   *)
(*    of masks.                                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_defs.ml";;
needs "RH/rh_pressure_mask_embedding.ml";;
needs "RH/rh_pressure_bose_yoneda.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: projections, typing, bijections of row formats.         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_REINDEX_MASKS_PROJ = prove
 (`!(r:A ring) TT As M z.
        rh_bose_l (rh_bose_masks r TT As M z) = rh_bose_l TT /\
        rh_bose_label (rh_bose_masks r TT As M z) = rh_bose_label TT /\
        rh_bose_x (rh_bose_masks r TT As M z) =
        ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i)))`,
  REWRITE_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
              rh_bose_label; rh_bose_x]);;

let RH_BOSE_REINDEX_MASK_PROJ = prove
 (`!(r:A ring) TT M z.
        rh_bose_l (rh_bose_mask r TT M z) = rh_bose_l TT /\
        rh_bose_label (rh_bose_mask r TT M z) = rh_bose_label TT /\
        rh_bose_x (rh_bose_mask r TT M z) =
        ixsum (rh_bose_x TT) (rh_mask_y M)`,
  REWRITE_TAC[rh_bose_mask; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
              rh_bose_label; rh_bose_x]);;

let RH_BOSE_REINDEX_MASKS_FINITE = prove
 (`!(r:A ring) TT As M z.
        FINITE (rh_bose_x TT) /\ FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i))
        ==> FINITE (rh_bose_x (rh_bose_masks r TT As M z))`,
  ASM_SMT_TAC[RH_BOSE_REINDEX_MASKS_PROJ; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA;
    rh_mask_valid]);;

let RH_BOSE_REINDEX_MASK_FINITE = prove
 (`!(r:A ring) TT M z.
        FINITE (rh_bose_x TT) /\ rh_mask_valid M
        ==> FINITE (rh_bose_x (rh_bose_mask r TT M z))`,
  ASM_SMT_TAC[RH_BOSE_REINDEX_MASK_PROJ; TR_BASIC_FINITE_IXSUM; rh_mask_valid]);;

let RH_BOSE_REINDEX_RENAME_RENAME = prove
 (`!(r:A ring) TT (f:idx->idx) (g:idx->idx) z.
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_signal_rename r (rh_bose_l TT) g
              (rh_signal_rename r (rh_bose_l TT) f z) =
            rh_signal_rename r (rh_bose_l TT) (g o f) z`,
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME_RENAME]);;

let RH_BOSE_REINDEX_IXSIGMA_EMPTY = prove
 (`!B. ixsigma {} B = {}`,
  REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXSIGMA; NOT_IN_EMPTY]);;

let RH_BOSE_REINDEX_BIJ_IMAGE = prove
 (`!(e:A->B) s t. BIJ e s t ==> IMAGE e s = t`,
  REWRITE_TAC[BIJ; INJ; SURJ; EXTENSION; IN_IMAGE] THEN MESON_TAC[]);;

let RH_BOSE_REINDEX_BIJ_INVERSE = prove
 (`!(f:A->B) g s t.
        (!x. x IN s ==> f x IN t) /\ (!y. y IN t ==> g y IN s) /\
        (!x. x IN s ==> g (f x) = x) /\ (!y. y IN t ==> f (g y) = y)
        ==> BIJ f s t`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let RH_BOSE_REINDEX_INJ_COMPOSE = prove
 (`!(f:B->C) (e:A->B) s t.
        BIJ e s t /\ (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y)
        ==> (!x y. x IN s /\ y IN s /\ (f o e) x = (f o e) y ==> x = y)`,
  REWRITE_TAC[BIJ; INJ; o_THM] THEN MESON_TAC[]);;

let RH_BOSE_REINDEX_INJ_INL = prove
 (`!(g:idx->A) X Y.
        (!x y. x IN ixsum X Y /\ y IN ixsum X Y /\ g x = g y ==> x = y)
        ==> (!x y. x IN X /\ y IN X /\ (g o ixinl) x = (g o ixinl) y ==> x = y)`,
  ASM_SMT_TAC[o_THM; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXSUM_INJ]);;

let RH_BOSE_REINDEX_INJ_INR = prove
 (`!(g:idx->A) X Y.
        (!x y. x IN ixsum X Y /\ y IN ixsum X Y /\ g x = g y ==> x = y)
        ==> (!x y. x IN Y /\ y IN Y /\ (g o ixinr) x = (g o ixinr) y ==> x = y)`,
  ASM_SMT_TAC[o_THM; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXSUM_INJ]);;

(* Drop injectivity assumptions (their bare-variable conclusions make the    *)
(* simplifier loop).                                                         *)

let RH_BOSE_REINDEX_DROP_INJ_TAC =
  let is_inj th =
    let c = concl th in
    try let _,b = strip_forall c in
        let _,q = dest_imp b in
        is_eq q && is_var(lhs q) && is_var(rhs q)
    with Failure _ -> false in
  REPEAT(FIRST_X_ASSUM(fun th -> if is_inj th then ALL_TAC else NO_TAC));;

let RH_BOSE_REINDEX_SIGMA_BIJ = prove
 (`!Xs As Bs (e:idx->idx) (Ya:idx->idx->bool) Yb.
        BIJ e As Bs /\ (!i. i IN As ==> Ya i = Yb (e i))
        ==> BIJ (ixcase ixinl (\q. ixinr (ixpair (e (ixfst q)) (ixsnd q))))
                (ixsum Xs (ixsigma As Ya)) (ixsum Xs (ixsigma Bs Yb))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:idx->idx`; `As:idx->bool`; `Bs:idx->bool`]
         BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:idx->idx` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM INJ; GSYM SURJ; GSYM BIJ] THEN
  MATCH_MP_TAC RH_BOSE_REINDEX_BIJ_INVERSE THEN
  EXISTS_TAC
   `ixcase ixinl (\q. ixinr (ixpair ((g:idx->idx) (ixfst q)) (ixsnd q)))` THEN
  REWRITE_TAC[RH_BOSE_FORALL_IXSUM; RH_MASK_FORALL_IXSIGMA] THEN
  ASM_SMT_TAC[TR_BASIC_IXCASE; TR_BASIC_IXPAIR; TR_BASIC_IXINL_IN_IXSUM;
              TR_BASIC_IXPAIR_IN_IXSIGMA]);;

let RH_BOSE_REINDEX_PEEL_BIJ = prove
 (`!Xs As Cs c0 (sg:idx->idx) (Y:idx->idx->bool).
        c0 IN Cs /\ BIJ sg As (Cs DELETE c0)
        ==> BIJ (ixcase (ixcase ixinl (\y. ixinr (ixpair c0 y)))
                    (\q. ixinr (ixpair (sg (ixfst q)) (ixsnd q))))
                (ixsum (ixsum Xs (Y c0)) (ixsigma As (\i. Y (sg i))))
                (ixsum Xs (ixsigma Cs Y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sg:idx->idx`; `As:idx->bool`; `Cs DELETE (c0:idx)`]
         BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg':idx->idx` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM INJ; GSYM SURJ; GSYM BIJ] THEN
  MATCH_MP_TAC RH_BOSE_REINDEX_BIJ_INVERSE THEN
  EXISTS_TAC `ixcase (\x. ixinl (ixinl x))
               (\q. if ixfst q = c0 then ixinl (ixinr (ixsnd q))
                    else ixinr (ixpair ((sg':idx->idx) (ixfst q)) (ixsnd q)))` THEN
  REWRITE_TAC[RH_BOSE_FORALL_IXSUM; RH_MASK_FORALL_IXSIGMA] THEN
  ASM_SMT_TAC[TR_BASIC_IXCASE; TR_BASIC_IXPAIR; TR_BASIC_IXINL_IN_IXSUM;
              TR_BASIC_IXPAIR_IN_IXSIGMA]);;

let RH_BOSE_REINDEX_FORALL_SIGMA_SUM = prove
 (`!As Bs (B:idx->idx->bool) P.
        (!t. t IN ixsigma (ixsum As Bs) B ==> P t) <=>
        (!i u. i IN As /\ u IN B (ixinl i) ==> P (ixpair (ixinl i) u)) /\
        (!j u. j IN Bs /\ u IN B (ixinr j) ==> P (ixpair (ixinr j) u))`,
  REWRITE_TAC[RH_MASK_FORALL_IXSIGMA; TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_REINDEX_SUM_BIJ = prove
 (`!Xs As Bs (M:idx->rh_mask) N.
        BIJ (ixcase (ixcase ixinl
                       (\q. ixinr (ixpair (ixinl (ixfst q)) (ixsnd q))))
                    (\q. ixinr (ixpair (ixinr (ixfst q)) (ixsnd q))))
            (ixsum (ixsum Xs (ixsigma As (\i. rh_mask_y (M i))))
                   (ixsigma Bs (\j. rh_mask_y (N j))))
            (ixsum Xs (ixsigma (ixsum As Bs) (\c. rh_mask_y (ixcase M N c))))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_BOSE_REINDEX_BIJ_INVERSE THEN
  EXISTS_TAC `ixcase (\x. ixinl (ixinl x))
                (\q. ixcase (\i. ixinl (ixinr (ixpair i (ixsnd q))))
                            (\j. ixinr (ixpair j (ixsnd q))) (ixfst q))` THEN
  SIMP_TAC[RH_BOSE_FORALL_IXSUM; RH_MASK_FORALL_IXSIGMA; RH_BOSE_REINDEX_FORALL_SIGMA_SUM;
    TR_BASIC_IXCASE; TR_BASIC_IXPAIR; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: sums and subtraction of extended reals.                 *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_REINDEX_SUB_SUM = prove
 (`!a b c. lib_ereal_sub a (lib_ereal (b + c)) =
           lib_ereal_sub (lib_ereal_sub a (lib_ereal c)) (lib_ereal b)`,
  REWRITE_TAC[lib_ereal_sub] THEN LIB_EREAL_ARITH_TAC);;

let RH_BOSE_REINDEX_SUB_ZERO = prove
 (`!a. lib_ereal_sub a (lib_ereal (&0)) = a`,
  REWRITE_TAC[lib_ereal_sub; lib_ereal_neg; REAL_NEG_0; LIB_EREAL_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* Swapping the last two summands of a three-fold sum.                       *)
(* ------------------------------------------------------------------------- *)

let rh_bose_swap_right = new_definition
 `rh_bose_swap_right =
    ixcase (ixcase (\x. ixinl (ixinl x)) ixinr) (\z. ixinl (ixinr z))`;;

let RH_BOSE_SWAP_RIGHT_APPLY = prove
 (`(!x. rh_bose_swap_right (ixinl (ixinl x)) = ixinl (ixinl x)) /\
   (!y. rh_bose_swap_right (ixinl (ixinr y)) = ixinr y) /\
   (!z. rh_bose_swap_right (ixinr z) = ixinl (ixinr z))`,
  REWRITE_TAC[rh_bose_swap_right; TR_BASIC_IXCASE]);;

let RH_BOSE_SWAP_RIGHT = prove
 (`!Xs Ys Zs.
        BIJ rh_bose_swap_right (ixsum (ixsum Xs Ys) Zs)
                               (ixsum (ixsum Xs Zs) Ys) /\
        (!x. x IN ixsum (ixsum Xs Ys) Zs
             ==> rh_bose_swap_right (rh_bose_swap_right x) = x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RH_BOSE_FORALL_IXSUM; RH_BOSE_SWAP_RIGHT_APPLY];
    DISCH_TAC THEN MATCH_MP_TAC RH_BOSE_REINDEX_BIJ_INVERSE THEN
    EXISTS_TAC `rh_bose_swap_right` THEN
    ASM_SIMP_TAC[RH_BOSE_FORALL_IXSUM; RH_BOSE_SWAP_RIGHT_APPLY; TR_BASIC_IXINL_IN_IXSUM]]);;

(* ------------------------------------------------------------------------- *)
(* Empty families and reindexing.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_PRESS_MASKS_EMPTY = prove
 (`!(r:A ring) (k:B ring) pr t TT w M z.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_press k (rh_bose_masks r TT {} M z) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_bose_press k TT pr t w`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `ixinl`] THEN
  ASM_SIMP_TAC[RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_REINDEX_IXSIGMA_EMPTY;
               RH_BOSE_MASKS; FINITE_EMPTY; NOT_IN_EMPTY;
               TR_BASIC_FINITE_IXSUM] THEN
  ASM_SMT_TAC[RH_BOSE_LAW; BIJ; INJ; SURJ; TR_BASIC_IN_IXSUM; TR_BASIC_IXSUM_INJ;
    RH_BOSE_MASKS_EMBEDS_IFF; FINITE_EMPTY; RH_BOSE_REINDEX_IXSIGMA_EMPTY]);;

let RH_BOSE_NORM_PRESS_EMPTY = prove
 (`!(r:A ring) (k:B ring) pr t TT w M z.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_norm_press r k TT pr t {} M z w =
            rh_bose_press k TT pr t w`,
  ASM_SMT_TAC[rh_bose_norm_press; SUM_CLAUSES; RH_BOSE_PRESS_MASKS_EMPTY;
              RH_BOSE_REINDEX_SUB_ZERO]);;

(* The equality of two pressures by RH_BOSE_LAW_AT_PRESS_YONEDA, for two     *)
(* systems of masks applied to TT whose row formats correspond under the     *)
(* bijection of the theorem bij (ths: its values). The assumptions are the   *)
(* hypotheses on TT, on the weight and on the masks; the tactic proves the   *)
(* typing of both systems and of the weights, and rewrites the embeddings    *)
(* out of both by the universal property of the masks, layer by layer.       *)
(* That proves the goal when the two sides then differ in the order of       *)
(* their conjuncts only; when the masks of the two systems correspond        *)
(* along a map of their index sets, this last equivalence is left.           *)

let RH_BOSE_REINDEX_YONEDA_TAC bij ths =
  let bth = hd(CONJUNCTS(SPEC_ALL bij)) in
  let pb = PART_MATCH I bth in
  let typ = [RH_BOSE_MASKS; RH_BOSE_MASK; rh_bose_signals; RH_BOSE_REINDEX_MASKS_PROJ;
             RH_BOSE_REINDEX_MASK_PROJ; RH_BOSE_REINDEX_SIGNAL_INL; TR_BASIC_FINITE_IXSUM]
  and fin = [TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA; rh_mask_valid] in
  let step th =
    let pm = PART_MATCH (lhand o rand) th in
    W(fun (_,w) -> MP_TAC(pm(find_term (can pm) w))) THEN
    ANTS_TAC THENL [ASM_SMT_TAC typ; DISCH_THEN SUBST1_TAC] in
  FIRST_ASSUM(ASSUME_TAC o
    GEN_REWRITE_RULE (RAND_CONV o RAND_CONV) [rh_bose_weights]) THEN
  MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; rand(rator(rator(concl bth)))] THEN
  REWRITE_TAC[RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_REINDEX_MASK_PROJ] THEN
  W(fun (_,w) -> ASSUME_TAC(pb(find_term (can pb) w))) THEN
  ASM_SIMP_TAC[RH_BOSE_LAW] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC typ; ASM_SMT_TAC typ; ASM_SMT_TAC fin; ASM_SMT_TAC fin;
    ASM_SMT_TAC([rh_bose_weights; RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_REINDEX_MASK_PROJ;
                 RH_BOSE_REINDEX_WEIGHT_INL] @ fin);
    ASM_SIMP_TAC[RH_BOSE_WEIGHT_RENAME_RENAME] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC(FUN_EQ_THM::o_THM::ths);
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun b -> FIRST_ASSUM(fun inj ->
      ASSUME_TAC(MATCH_MP RH_BOSE_REINDEX_INJ_COMPOSE (CONJ b inj)))) THEN
    EVERY_ASSUM(fun th ->
      try ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV ETA_CONV)
                      (MATCH_MP RH_BOSE_REINDEX_INJ_INL th))
      with Failure _ -> ALL_TAC) THEN
    REPEAT(FIRST(map step [RH_BOSE_MASKS_EMBEDS_IFF; RH_BOSE_MASK_EMBEDS_IFF])) THEN
    RH_BOSE_REINDEX_DROP_INJ_TAC THEN
    ASM_SIMP_TAC(ths @ [RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_REINDEX_MASK_PROJ;
      RH_BOSE_REINDEX_RENAME_RENAME; o_DEF; CONJ_ACI])];;

let RH_BOSE_NORM_PRESS_EQUIV = prove
 (`!(r:A ring) (k:B ring) pr t TT w As Bs e M z N y.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\ BIJ e As Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN As ==> M i = N (e i)) /\
        (!i. i IN As ==> z i = y (e i))
        ==> rh_bose_norm_press r k TT pr t As M z w =
            rh_bose_norm_press r k TT pr t Bs N y w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_norm_press] THEN
  SUBGOAL_THEN `FINITE (Bs:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_REINDEX_BIJ_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUM_EQ; RH_BOSE_REINDEX_BIJ_IMAGE; SUM_IMAGE; BIJ; INJ; o_DEF]] THEN
  SUBGOAL_THEN
   `!i. i IN As ==> rh_mask_valid ((M:idx->rh_mask) i) /\
                    (z:idx->idx->(idx->num)->A) i IN
                    ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `BIJ (ixcase ixinl (\q. ixinr (ixpair ((e:idx->idx) (ixfst q)) (ixsnd q))))
        (ixsum (rh_bose_x (TT:(A)rh_bose)) (ixsigma As (\i. rh_mask_y (M i))))
        (ixsum (rh_bose_x TT) (ixsigma Bs (\i. rh_mask_y (N i))))`
  (fun bij -> RH_BOSE_REINDEX_YONEDA_TAC bij [TR_BASIC_IXCASE; TR_BASIC_IXPAIR]) THENL
   [MATCH_MP_TAC RH_BOSE_REINDEX_SIGMA_BIJ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Bs = IMAGE (e:idx->idx) As` SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_REINDEX_BIJ_IMAGE]; REWRITE_TAC[FORALL_IN_IMAGE]]);;

(* The general peeling of one mask, by the Yoneda trick.                   *)

let RH_BOSE_REINDEX_PEEL = prove
 (`!(r:A ring) (k:B ring) pr t TT w Cs c0 As sg M z.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE Cs /\ FINITE As /\ c0 IN Cs /\ BIJ sg As (Cs DELETE c0) /\
        (!c. c IN Cs ==> rh_mask_valid (M c) /\
                         z c IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose_press k (rh_bose_masks r TT Cs M z) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_bose_press k
              (rh_bose_masks r (rh_bose_mask r TT (M c0) (z c0)) As
                 (\i. M (sg i))
                 (\i. rh_signal_rename r (rh_bose_l TT) ixinl (z (sg i)))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN As ==> (sg:idx->idx) i IN Cs` ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(BETA_RULE(ISPECL [`rh_bose_x (TT:(A)rh_bose)`; `As:idx->bool`; `Cs:idx->bool`;
                 `c0:idx`; `sg:idx->idx`; `\c. rh_mask_y ((M:idx->rh_mask) c)`]
         RH_BOSE_REINDEX_PEEL_BIJ)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun bij ->
    RH_BOSE_REINDEX_YONEDA_TAC bij [TR_BASIC_IXCASE; TR_BASIC_IXPAIR]) THEN
  SUBGOAL_THEN `Cs = (c0:idx) INSERT IMAGE (sg:idx->idx) As` SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_REINDEX_BIJ_IMAGE];
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; CONJ_ACI]]);;

(* ------------------------------------------------------------------------- *)
(* Splitting off one mask, commuting families, concatenation.                *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_NORM_PRESS_SPLIT = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z i.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!j. j IN As ==> rh_mask_valid (M j) /\
                         z j IN ring_carrier (rh_bose_signals r TT)) /\
        i IN As
        ==> rh_bose_norm_press r k TT pr t As M z w =
            lib_ereal_sub
              (rh_bose_norm_press r k (rh_bose_mask r TT (M i) (z i)) pr t
                 (As DELETE i) M
                 (\j. rh_signal_rename r (rh_bose_l TT) ixinl (z j))
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
              (lib_ereal (rh_mask_dummy (M i) t))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_norm_press; RH_BOSE_REINDEX_MASK_PROJ] THEN
  SUBGOAL_THEN
   `sum As (\j. rh_mask_dummy ((M:idx->rh_mask) j) t) =
    rh_mask_dummy (M i) t + sum (As DELETE i) (\j. rh_mask_dummy (M j) t)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[SUM_DELETE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RH_BOSE_REINDEX_SUB_SUM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `TT:(A)rh_bose`; `w:idx->(idx->num)->B`;
                 `As:idx->bool`; `i:idx`; `As DELETE (i:idx)`; `I:idx->idx`;
                 `M:idx->rh_mask`; `z:idx->idx->(idx->num)->A`]
         RH_BOSE_REINDEX_PEEL) THEN
  REWRITE_TAC[I_THM; ETA_AX] THEN ASM_SMT_TAC[FINITE_DELETE; BIJ; INJ; SURJ; I_THM]);;

let RH_BOSE_PRESS_MASKS_MASKS_COMM = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z Bs N y.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose_press k
              (rh_bose_masks r (rh_bose_masks r TT As M z) Bs N
                 (\j. rh_signal_rename r (rh_bose_l TT) ixinl (y j))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)) =
            rh_bose_press k
              (rh_bose_masks r (rh_bose_masks r TT Bs N y) As M
                 (\i. rh_signal_rename r (rh_bose_l TT) ixinl (z i))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  RH_BOSE_REINDEX_YONEDA_TAC RH_BOSE_SWAP_RIGHT [RH_BOSE_SWAP_RIGHT_APPLY]);;

let RH_BOSE_PRESS_MASKS_MASK_COMM = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z N y.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        rh_mask_valid N /\ y IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_press k
              (rh_bose_mask r (rh_bose_masks r TT As M z) N
                 (rh_signal_rename r (rh_bose_l TT) ixinl y)) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)) =
            rh_bose_press k
              (rh_bose_masks r (rh_bose_mask r TT N y) As M
                 (\i. rh_signal_rename r (rh_bose_l TT) ixinl (z i))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  RH_BOSE_REINDEX_YONEDA_TAC RH_BOSE_SWAP_RIGHT [RH_BOSE_SWAP_RIGHT_APPLY]);;

let RH_BOSE_PRESS_MASKS_SPLIT = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z i.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!j. j IN As ==> rh_mask_valid (M j) /\
                         z j IN ring_carrier (rh_bose_signals r TT)) /\
        i IN As
        ==> rh_bose_press k (rh_bose_masks r TT As M z) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_bose_press k
              (rh_bose_mask r (rh_bose_masks r TT (As DELETE i) M z) (M i)
                 (rh_signal_rename r (rh_bose_l TT) ixinl (z i))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `TT:(A)rh_bose`; `w:idx->(idx->num)->B`;
                 `As:idx->bool`; `i:idx`; `As DELETE (i:idx)`; `I:idx->idx`;
                 `M:idx->rh_mask`; `z:idx->idx->(idx->num)->A`]
         RH_BOSE_REINDEX_PEEL) THEN
  REWRITE_TAC[I_THM; ETA_AX] THEN
  ASM_SMT_TAC[FINITE_DELETE; BIJ; INJ; SURJ; I_THM; RH_BOSE_PRESS_MASKS_MASK_COMM]);;

let RH_BOSE_NORM_PRESS_SUM = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z Bs N y.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose_norm_press r k TT pr t (ixsum As Bs) (ixcase M N)
              (ixcase z y) w =
            lib_ereal_sub
              (rh_bose_norm_press r k (rh_bose_masks r TT As M z) pr t Bs N
                 (\j. rh_signal_rename r (rh_bose_l TT) ixinl (y j))
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
              (lib_ereal (sum As (\i. rh_mask_dummy (M i) t)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_norm_press; RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_PRODUCTS_SUM_IXSUM;
    TR_BASIC_IXCASE; RH_BOSE_REINDEX_SUB_SUM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `!c. c IN ixsum As Bs
                    ==> rh_mask_valid (ixcase (M:idx->rh_mask) N c) /\
                        ixcase (z:idx->idx->(idx->num)->A) y c IN
                        ring_carrier (rh_bose_signals r (TT:(A)rh_bose))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RH_BOSE_FORALL_IXSUM; TR_BASIC_IXCASE]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  RH_BOSE_REINDEX_YONEDA_TAC RH_BOSE_REINDEX_SUM_BIJ
   [RH_BOSE_FORALL_IXSUM; TR_BASIC_IXCASE; TR_BASIC_IXPAIR]);;
