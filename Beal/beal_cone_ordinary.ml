(* ========================================================================= *)
(* The ordinary price of a body. A simulation of families decreases the      *)
(* price of the totals (BEAL_CONE_PROOF_VAL_LE_OF_SIM); the ordinary price   *)
(* is the price of the total of ANY generating family (_ORD_EQ, _VAL_ORD);   *)
(* it is monotone on separated bodies (_ORD_MONO), invariant under           *)
(* bijections of the assignments (_ORD_EQUIV) and under translation          *)
(* (_ORD_SHIFT), additive on products (_ORD_PROD, _ORD_PI), and equal to     *)
(* width times log of the number of assignments for full taps (_ORD_TAPS).   *)
(*                                                                           *)
(* The file has no definition. Four of its theorems are the proofs of laws   *)
(* of Beal/beal_cone.ml: BEAL_CONE_PROOF_ORD_EQ, _ORD_MONO, _ORD_SHIFT,      *)
(* _ORD_PI. Each is stated in exactly the form of the law                    *)
(* BEAL_CONE_COSTS_... of the same name (same variables, same hypotheses in  *)
(* the same order, same conclusion), so that the law is proved there by      *)
(* MATCH_ACCEPT_TAC of the theorem of this file. This file does not need     *)
(* Beal/beal_cone.ml and uses no law.                                        *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml and Beal/beal_cone.ml).         *)
(* - The price of a total is beal_cone_pm_price L D TT : real option, its    *)
(*   order is rh_bot_le and the coercion of a real is SOME; the real price   *)
(*   is rh_flex_price_real (beal_cone_pm_price L); the total of a family t   *)
(*   is beal_cone_fam_total (beal_cone_pm_ring L) X t (the assignments X are *)
(*   an argument); that a total is not zero is said in the form of the       *)
(*   hypotheses of Tensor/rh_price_basic.ml: some index of the format has a  *)
(*   nonzero total.                                                          *)
(* - A simulation of families is beal_cone_fam_sim (beal_cone_pm_ring L)     *)
(*   (beal_cone_pm_int L) X t u; that t is a family on X is                  *)
(*   beal_cone_fam (beal_cone_pm_ring L) X t (part of beal_cone_body_gen     *)
(*   where a generating family is given).                                    *)
(* - A view on X is V:(real^2)view with rh_view_carrier V = X; it separates  *)
(*   when rh_view_separates V; its family is                                 *)
(*   beal_cone_fam_view (beal_cone_pm_ring L) V.                             *)
(* - Products, bijections, the plane: as in Beal/beal_cone.ml (ixprod,       *)
(*   ixfst, ixsnd; ixpi J X over an index set J of any type C; BIJ e X Y).   *)
(* - The log of the number of assignments is lib_rlog(&(CARD X)); the width  *)
(*   is tr_tensor_flat_width; a finite set of the plane is S with FINITE S.  *)
(* - BEAL_CONE_PROOF_VAL_LE_OF_SIM: the typing of t and u is explicit (that  *)
(*   of u follows from the simulation, since ring sums lie in the carrier).  *)
(* Inputs: Beal/beal_cone_batch.ml (BEAL_CONE_BODY_GEN_SUM; through it       *)
(* Beal/beal_cone_price.ml: beal_cone_body_ord, and the files below it:      *)
(* beal_cone_body_sep, the bodies of views and taps);                        *)
(* Tensor/rh_price_sum.ml, Tensor/rh_price_joint_convex.ml,                  *)
(* Tensor/rh_price_basic.ml through Beal/beal_prelude.ml.                    *)
(* The statements hold at the junk values too (X empty in                    *)
(* BEAL_CONE_PROOF_VAL_LE_OF_SIM, _ORD_EQ, _SEP_SIM_VIEW, _ORD_EQUIV,        *)
(* _ORD_SHIFT; J empty in _ORD_PI).                                          *)
(* Proofs. BEAL_CONE_PROOF_VAL_LE_OF_SIM is RH_FLEX_PRICE_MONO_KERNEL with   *)
(* the kernel of the simulation (integral entries, so of absolute value at   *)
(* most 1) and an exchange of the two sums; _ORD_EQ by antisymmetry;         *)
(* _SEP_SIM_VIEW from the definition of beal_cone_body_sep; _TOTAL_NE_ZERO   *)
(* by the value 1 of the total of the view family at an encoded assignment;  *)
(* _ORD_EQUIV by RING_SUM_IMAGE; _ORD_SHIFT is RH_PRICE_TRANSLATION          *)
(* (Tensor/rh_price_joint_convex.ml); _ORD_PROD and _ORD_PI by               *)
(* BEAL_CONE_BODY_GEN_ADD, BEAL_CONE_BODY_GEN_SUM, the expansion of a        *)
(* product of sums (TR_TENSOR_LAYOUT_RING_SUM_IXPROD, _PRODUCT_SUM_IXPI) and *)
(* RH_FLEX_PRICE_REAL_TMUL, _REAL_TPI; _ORD_TAPS is RH_PRICE_VAL_LABEL_SOFT  *)
(* (Tensor/rh_price_sum.ml) with RH_SOFT_CONST.                              *)
(* Lemmas with the prefix BEAL_CONE_ORDINARY_: _KERNEL (a kernel pure over   *)
(* the integers is pure over the field, with entries of absolute value at    *)
(* most 1), _VIEW_TOTAL (the total of the family of a separating view is 1   *)
(* at an encoded assignment). BEAL_CONE_ORDINARY_FLEX (the price of a price  *)
(* model is a flexible price and a price) stands in                          *)
(* Beal/beal_cone_price_model.ml.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_batch.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Lemma: a kernel that is pure over the integers of the model is pure over  *)
(* its field and has entries of absolute value at most 1.                    *)
let BEAL_CONE_ORDINARY_KERNEL = prove
 (`!(L:beal_pm) (D:(S)layout) f.
        beal_cone_price_model L /\
        tr_tensor_layout_pure
          (subring_generated (beal_cone_pm_ring L) (beal_cone_pm_int L)) D f
        ==> tr_tensor_layout_pure (beal_cone_pm_ring L) D f /\
            (!x. x IN tr_tensor_layout_fmt D
                 ==> f x IN ring_carrier (beal_cone_pm_ring L) /\
                     beal_cone_pm_av L (f x) <= &1)`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_HOM; RING_HOMOMORPHISM_INCLUSION; ETA_AX;
    BEAL_CONE_PM_MEM_INT; BEAL_CONE_PM_INT_RING_CARRIER; beal_cone_pm_int_ring;
    TR_TENSOR_LAYOUT_PURE_IN_CARRIER]);;

(* A simulation gives a (possibly non-strict) price decrease for totals      *)
let BEAL_CONE_PROOF_VAL_LE_OF_SIM = prove
 (`!(L:beal_pm) X t u.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_fam (beal_cone_pm_ring L) X t /\
        beal_cone_fam (beal_cone_pm_ring L) X u /\
        beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X t u
        ==> rh_bot_le
              (beal_cone_pm_price L (beal_cone_fam_lay u)
                 (beal_cone_fam_total (beal_cone_pm_ring L) X u))
              (beal_cone_pm_price L (beal_cone_fam_lay t)
                 (beal_cone_fam_total (beal_cone_pm_ring L) X t))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_fam_sim; beal_cone_fam; beal_cone_fam_total;
              beal_cone_fam_idx; beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `tr_tensor_layout_prod (FST (t:beal_fam)) (FST (u:beal_fam))`;
    `f:idx->A`] BEAL_CONE_ORDINARY_KERNEL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC RH_FLEX_PRICE_MONO_KERNEL THEN
  MAP_EVERY EXISTS_TAC [`beal_cone_pm_ring (L:beal_pm)`;
    `beal_cone_pm_av (L:beal_pm)`; `f:idx->A`] THEN
    ASM_SIMP_TAC[BEAL_CONE_ORDINARY_FLEX; RING_SUM] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (beal_cone_pm_ring (L:beal_pm)) X
      (\x. ring_sum (beal_cone_pm_ring L)
             (tr_tensor_layout_fmt (FST (t:beal_fam)))
             (\i. ring_mul (beal_cone_pm_ring L) (SND t x i)
                           ((f:idx->A) (ixpair i y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ; RING_SUM_RMUL]);;

(* Proof of the law BEAL_CONE_COSTS_ORD_EQ *)
let BEAL_CONE_PROOF_ORD_EQ = prove
 (`!(L:beal_pm) X b t.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body_gen L X b t
        ==> beal_cone_body_ord L X b =
            rh_flex_price_real (beal_cone_pm_price L) (beal_cone_fam_lay t)
              (beal_cone_fam_total (beal_cone_pm_ring L) X t)`,
  ASM_SMT_TAC[beal_cone_body_ord; rh_flex_price_real; BEAL_CONE_BODY_OUT_GEN;
    RH_BOT_LE_ANTISYM; BEAL_CONE_PROOF_VAL_LE_OF_SIM; BEAL_CONE_BODY_GENS_SIM;
    BEAL_CONE_BODY_GENS_FAM]);;

let BEAL_CONE_PROOF_SEP_SIM_VIEW = prove
 (`!(L:beal_pm) X b t.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body_gen L X b t /\
        beal_cone_body_sep L X b
        ==> ?V:(real^2)view.
                rh_view_carrier V = X /\ rh_view_separates V /\
                beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X
                  t (beal_cone_fam_view (beal_cone_pm_ring L) V)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_body_sep; beal_cone_body_encodes] THEN
  ASM_SMT_TAC[rh_view_separates; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_GENS_SIM_LE;
    BEAL_CONE_BODY_VIEW_GEN; BEAL_CONE_BODY_LE_ADD; BEAL_CONE_BODY_ADD_SYM]);;

(* Lemma: the total of the family of a separating view is 1 at every encoded *)
(* assignment.                                                               *)
let BEAL_CONE_ORDINARY_VIEW_TOTAL = prove
 (`!(k:A ring) X (V:(real^2)view) x.
        rh_view_carrier V = X /\ rh_view_separates V /\ x IN X
        ==> beal_cone_fam_total k X (beal_cone_fam_view k V)
              (rh_view_encode V x) = ring_1 k`,
  REWRITE_TAC[beal_cone_fam_total; beal_cone_fam_view; beal_cone_fam_basis;
              beal_cone_fam_coeff] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) X
      (\y:idx. if y = x then ring_1 k else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RH_VIEW_SEPARATES_INJECTIVE];
    ASM_REWRITE_TAC[RING_SUM_DELTA; RING_1]]);;

(* Separation ensures totals are nonzero                                     *)
let BEAL_CONE_PROOF_TOTAL_NE_ZERO = prove
 (`!(L:beal_pm) X b t.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body_gen L X b t /\
        beal_cone_body_sep L X b
        ==> ?i. i IN beal_cone_fam_idx t /\
                ~(beal_cone_fam_total (beal_cone_pm_ring L) X t i =
                  ring_0 (beal_cone_pm_ring L))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_SEP_SIM_VIEW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(real^2)view` STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN
  REWRITE_TAC[TAUT `~(p /\ ~q) <=> p ==> q`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_ORDINARY_FLEX) THEN
  MP_TAC(INST
   [`beal_cone_fam_view (beal_cone_pm_ring (L:beal_pm)) V`,`u:beal_fam`]
   (SPEC_ALL BEAL_CONE_PROOF_VAL_LE_OF_SIM)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_cone_fam (beal_cone_pm_ring (L:beal_pm)) X t /\
    beal_cone_fam (beal_cone_pm_ring L) X
      (beal_cone_fam_view (beal_cone_pm_ring L) V)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_MESON_TAC[BEAL_CONE_BODY_GENS_FAM; BEAL_CONE_BODY_VIEW_GEN];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; beal_cone_fam_total; RING_SUM;
    beal_cone_fam_lay; beal_cone_fam_idx; RH_PRICE_DEFS_LE_NONE;
    BEAL_CONE_ORDINARY_VIEW_TOTAL; beal_cone_fam_view; beal_cone_fam_basis;
    RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE; RH_BASIC_FLEX]);;

let BEAL_CONE_PROOF_VAL_ORD = prove
 (`!(L:beal_pm) X b t.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body_gen L X b t /\
        beal_cone_body_sep L X b
        ==> beal_cone_pm_price L (beal_cone_fam_lay t)
              (beal_cone_fam_total (beal_cone_pm_ring L) X t) =
            SOME(beal_cone_body_ord L X b)`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_ORD_EQ; RH_FLEX_PRICE_VAL_EQ_REAL;
    beal_cone_fam_total; RING_SUM; BEAL_CONE_PM_PLANE_PRICE; rh_plane_price;
    RH_PRICE_FLEX_PRICE; BEAL_CONE_PROOF_TOTAL_NE_ZERO; beal_cone_fam_idx;
    beal_cone_fam_lay]);;

(* The ordinary price is monotone in the body *)
let BEAL_CONE_PROOF_ORD_MONO = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body_sep L X b /\ b SUBSET c
        ==> beal_cone_body_ord L X b <= beal_cone_body_ord L X c`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_OUT_GEN; BEAL_CONE_PROOF_VAL_ORD;
    BEAL_CONE_PROOF_VAL_LE_OF_SIM; beal_cone_body_gen; BEAL_CONE_BODY_GEN_LE_IFF;
    RH_FLEX_PRICE_VAL_LE_REAL; beal_cone_body_ord; RH_BOT_LE_TRANS; RH_BOT_LE]);;

(* The ordinary price is invariant under bijections of the assignments *)
let BEAL_CONE_PROOF_ORD_EQUIV = prove
 (`!(L:beal_pm) X Y b e.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        beal_cone_body L Y b /\ BIJ e X Y
        ==> beal_cone_body_ord L X (beal_cone_body_comap L Y X b e) =
            beal_cone_body_ord L Y b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_BODY_OUT_GEN) THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `beal_cone_body_comap (L:beal_pm) Y X b e`;
    `beal_cone_fam_comap (beal_cone_body_out (L:beal_pm) Y b) e`]
   BEAL_CONE_PROOF_ORD_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_GEN_COMAP; BIJ; INJ];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_cone_body_ord; beal_cone_fam_comap; beal_cone_fam_lay;
    beal_cone_fam_total; beal_cone_fam_coeff] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:idx` THEN
  SUBGOAL_THEN `Y = IMAGE (e:idx->idx) X` SUBST1_TAC THENL
   [UNDISCH_TAC `BIJ (e:idx->idx) X Y` THEN
    REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; BIJ; INJ; o_DEF]);;

(* The ordinary price is invariant under shifts of the body *)
let BEAL_CONE_PROOF_ORD_SHIFT = prove
 (`!(L:beal_pm) X b a.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b
        ==> beal_cone_body_ord L X (beal_cone_body_shift L X b a) =
            beal_cone_body_ord L X b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_body_shift] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_BODY_OUT_GEN) THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_body_map (L:beal_pm) X b (\p:real^2. p + a)`;
    `beal_cone_fam_map (beal_cone_body_out (L:beal_pm) X b)
                       (\p:real^2. p + a)`]
   BEAL_CONE_PROOF_ORD_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_MAP; BEAL_CONE_BODY_GEN_MAP];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_cone_body_ord; beal_cone_fam_map; beal_cone_fam_lay;
    beal_cone_fam_total; beal_cone_fam_coeff] THEN
  ASM_SMT_TAC[RH_PRICE_TRANSLATION; BEAL_CONE_PM_PLANE_PRICE; RING_SUM]);;

(* The ordinary price is additive on products *)
let BEAL_CONE_PROOF_ORD_PROD = prove
 (`!(L:beal_pm) X Y b c.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\
        beal_cone_body_sep L X b /\ beal_cone_body_sep L Y c
        ==> beal_cone_body_ord L (ixprod X Y)
              (beal_cone_body_add L (ixprod X Y)
                 (beal_cone_body_comap L X (ixprod X Y) b ixfst)
                 (beal_cone_body_comap L Y (ixprod X Y) c ixsnd)) =
            beal_cone_body_ord L X b + beal_cone_body_ord L Y c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_BODY_OUT_GEN) THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `c:beal_body`]
    BEAL_CONE_BODY_OUT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `tb:beal_fam = beal_cone_body_out (L:beal_pm) X b` THEN
  ABBREV_TAC `tc:beal_fam = beal_cone_body_out (L:beal_pm) Y c` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SEPARATION_IXPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_body_gen (L:beal_pm) (ixprod X Y)
      (beal_cone_body_add L (ixprod X Y)
         (beal_cone_body_comap L X (ixprod X Y) b ixfst)
         (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
      (beal_cone_fam_tmul (beal_cone_pm_ring L)
         (beal_cone_fam_comap tb ixfst) (beal_cone_fam_comap tc ixsnd)) /\
    beal_cone_body L (ixprod X Y)
      (beal_cone_body_add L (ixprod X Y)
         (beal_cone_body_comap L X (ixprod X Y) b ixfst)
         (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_ADD;
                 BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_GEN_COMAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_EQ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_ORDINARY_FLEX) THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`;
    `beal_cone_pm_price (L:beal_pm)`; `beal_cone_fam_lay (tb:beal_fam)`;
    `beal_cone_fam_lay (tc:beal_fam)`;
    `beal_cone_fam_total (beal_cone_pm_ring (L:beal_pm)) X tb`;
    `beal_cone_fam_total (beal_cone_pm_ring (L:beal_pm)) Y tc`]
   RH_FLEX_PRICE_REAL_TMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[beal_cone_fam_total; RING_SUM];
      REWRITE_TAC[beal_cone_fam_total; RING_SUM];
      ASM_SMT_TAC[BEAL_CONE_PROOF_TOTAL_NE_ZERO; beal_cone_fam_idx;
        beal_cone_fam_lay];
      ASM_SMT_TAC[BEAL_CONE_PROOF_TOTAL_NE_ZERO; beal_cone_fam_idx;
        beal_cone_fam_lay]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[rh_flex_price_real] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `beal_cone_fam (beal_cone_pm_ring (L:beal_pm)) X tb /\
    beal_cone_fam (beal_cone_pm_ring (L:beal_pm)) Y tc`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_GENS_FAM]; ALL_TAC] THEN
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_tmul; beal_cone_fam_comap;
              beal_cone_fam_lay; beal_cone_fam_total; beal_cone_fam_coeff;
              beal_cone_fam_idx] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; tr_tensor_tmul; RING_MUL; RING_SUM] THEN
  X_GEN_TAC `p:idx` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    rand o snd) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; RING_MUL; TR_BASIC_IXPROD_FST_SND; RING_SUM_LMUL;
    RING_SUM_RMUL; RING_SUM]);;

(* Proof of the law BEAL_CONE_COSTS_ORD_PI *)
let BEAL_CONE_PROOF_ORD_PI = prove
 (`!(L:beal_pm) (J:C->bool) X b.
        beal_cone_price_model L /\ FINITE J /\
        (!i. i IN J ==> FINITE (X i) /\ ~(X i = {})) /\
        (!i. i IN J ==> beal_cone_body L (X i) (b i)) /\
        (!i. i IN J ==> beal_cone_body_sep L (X i) (b i))
        ==> beal_cone_body_ord L (ixpi J X)
              (beal_cone_body_sum L (ixpi J X) J
                 (\i. beal_cone_body_comap L (X i) (ixpi J X) (b i)
                        (\x. ixapp J x i))) =
            sum J (\i. beal_cone_body_ord L (X i) (b i))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `tt:C->beal_fam = \i. beal_cone_body_out (L:beal_pm) (X i) (b i)` THEN
  SUBGOAL_THEN `FINITE (ixpi (J:C->bool) X)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXPI THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:C. i IN J
          ==> beal_cone_body (L:beal_pm) (ixpi J X)
                (beal_cone_body_comap L (X i) (ixpi J X) (b i)
                   (\x. ixapp J x i)) /\
              beal_cone_body_gen L (ixpi J X)
                (beal_cone_body_comap L (X i) (ixpi J X) (b i)
                   (\x. ixapp J x i))
                (beal_cone_fam_comap (tt i) (\x. ixapp J x i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_GEN_COMAP;
      TR_BASIC_IXAPP_IN_IXPI; BEAL_CONE_BODY_OUT_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_gen (L:beal_pm) (ixpi J X)
      (beal_cone_body_sum L (ixpi J X) J
         (\i:C. beal_cone_body_comap L (X i) (ixpi J X) (b i)
                  (\x. ixapp J x i)))
      (beal_cone_fam_tpi (beal_cone_pm_ring L) J
         (\i. beal_cone_fam_comap (tt i) (\x. ixapp J x i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_GEN_SUM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_EQ; BEAL_CONE_BODY_SUM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_ORDINARY_FLEX) THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`;
    `beal_cone_pm_price (L:beal_pm)`; `J:C->bool`;
    `\i:C. beal_cone_fam_lay ((tt:C->beal_fam) i)`;
    `\i:C. beal_cone_fam_total (beal_cone_pm_ring (L:beal_pm)) (X i)
             ((tt:C->beal_fam) i)`]
   RH_FLEX_PRICE_REAL_TPI) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[beal_cone_fam_total; RING_SUM];
      ASM_SMT_TAC[BEAL_CONE_PROOF_TOTAL_NE_ZERO; beal_cone_fam_idx;
        beal_cone_fam_lay; BEAL_CONE_BODY_OUT_GEN]];
    DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum (J:C->bool)
      (\i. rh_flex_price_real (beal_cone_pm_price (L:beal_pm))
             (beal_cone_fam_lay ((tt:C->beal_fam) i))
             (beal_cone_fam_total (beal_cone_pm_ring L) (X i) (tt i)))` THEN
  CONJ_TAC THENL
   [ALL_TAC; EXPAND_TAC "tt" THEN REWRITE_TAC[beal_cone_body_ord]] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rh_flex_price_real] THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_cone_fam_tpi; beal_cone_fam_comap; beal_cone_fam_lay;
              beal_cone_fam_total; beal_cone_fam_coeff] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; tr_tensor_tpi; RING_PRODUCT] THEN
  X_GEN_TAC `p:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `J:C->bool`; `X:C->idx->bool`;
    `\(i:C) x. SND ((tt:C->beal_fam) i) x (ixapp J p i)`]
   TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
  ASM_SMT_TAC[beal_cone_fam; beal_cone_fam_idx; beal_cone_fam_coeff;
    TR_BASIC_IXAPP_IN_IXPI; BEAL_CONE_BODY_OUT_GEN; BEAL_CONE_BODY_GENS_FAM]);;

let BEAL_CONE_PROOF_ORD_TAPS = prove
 (`!(L:beal_pm) X S.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE S /\ ~(S = {})
        ==> beal_cone_body_ord L X
              (beal_cone_body_taps L X S (\x:idx. x)) =
            tr_tensor_flat_width S * lib_rlog(&(CARD X))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `V:(real^2)view = rh_view_copies X S (\x:idx. x)` THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_body_taps (L:beal_pm) X S (\x:idx. x)`;
    `beal_cone_fam_view (beal_cone_pm_ring (L:beal_pm)) V`]
   BEAL_CONE_PROOF_VAL_ORD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_SEP_TAPS; beal_cone_body_taps;
     BEAL_CONE_BODY_VIEW_GEN];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_ORDINARY_FLEX) THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `tr_tensor_flat_width`;
    `beal_cone_pm_av (L:beal_pm)`; `beal_cone_pm_price (L:beal_pm)`;
    `X:idx->bool`; `S:real^2->bool`; `rh_view_layout (V:(real^2)view)`;
    `rh_view_encode (V:(real^2)view)`] RH_PRICE_VAL_LABEL_SOFT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_SUPP_LAYOUT; RH_VIEW_SUPP_COPIES; RH_VIEW_LAYOUT;
     RH_VIEW_ENCODE_IN_SPACE; RH_VIEW_REL_LAYOUT_ENCODE; RH_VIEW_REL_COPIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_fam_total (beal_cone_pm_ring (L:beal_pm)) X
      (beal_cone_fam_view (beal_cone_pm_ring L) V) =
    (\x. ring_sum (beal_cone_pm_ring L) X
           (\i. if x = rh_view_encode V i then ring_1 (beal_cone_pm_ring L)
                else ring_0 (beal_cone_pm_ring L)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_cone_fam_total; beal_cone_fam_view; beal_cone_fam_basis;
                beal_cone_fam_coeff; FUN_EQ_THM] THEN
    X_GEN_TAC `y:idx` THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_fam_lay; beal_cone_fam_view; beal_cone_fam_basis] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_SOFT_CONST; RH_BOT_ADD; RH_PRICE_SUM_RLOG_CARD_LEMMA;
    injectivity "option"] THEN REAL_ARITH_TAC);;

type_invention_error := false;;
