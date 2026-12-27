(* ========================================================================= *)
(* The body of a view (taps placed as a system of site-local views           *)
(* prescribes), single taps and taps at a finite set of sites, with their    *)
(* calculus (order, sums, pullback, change of sites, translation).           *)
(*                                                                           *)
(*   beal_cone_body_view L X V         the body of the view V                *)
(*   beal_cone_body_tap L X a f        the tap of f at the site a            *)
(*   beal_cone_body_taps L X S f       the taps of f at the sites in S       *)
(*   BEAL_CONE_BODY_VIEW, _TAP, _TAPS  these are bodies                      *)
(*   BEAL_CONE_BODY_TAP_CONGR          congruence in the tapped function     *)
(*                                                                           *)
(* Encoding (that of Tensor/rh_price_view_defs.ml).                          *)
(* - A view on X is V:(real^2)view with rh_view_carrier V = X (such views    *)
(*   carry their carrier). The body of a view takes X as an argument all the *)
(*   same (its definition is beal_cone_body_of_fam L X ...), as every        *)
(*   operation on bodies; the statements have rh_view_carrier V = X.         *)
(* - The operations on views are rh_view_copy X a f, rh_view_copies X S f,   *)
(*   rh_view_bot X, rh_view_sup V W, rh_view_join X J v,                     *)
(*   rh_view_comap Y V f, rh_view_map V p; the order is rh_view_le V W; the  *)
(*   view of a layout D is tr_tensor_layout_view D.                          *)
(* - The tapped function is f:idx->B for any HOL type B; only its values on  *)
(*   X matter. A finite set of sites is S:real^2->bool with FINITE S         *)
(*   (rh_view_copies is not specified on infinite sets). The index set of    *)
(*   BEAL_CONE_BODY_VIEW_JOIN is a finite set J of any type.                 *)
(* - A map e from X into the format of a layout D is e:idx->idx with         *)
(*   !x. x IN X ==> e x IN tr_tensor_layout_fmt D.                           *)
(* - That a kernel with values in the subring R is pure is rh_view_pure over *)
(*   the ring subring_generated k R, as in beal_cone_fam_sim.                *)
(* - BEAL_CONE_BODY_VIEW_GEN and BEAL_CONE_BODY_TAPS_SINGLETON have no       *)
(*   hypotheses.                                                             *)
(* - BEAL_CONE_BODY_TAP_MONO, _TAPS_MONO: the hypothesis on f, g is required *)
(*   on X only; _TAPS_MONO has FINITE tt only (FINITE S follows).            *)
(* - The lemmas on families (BEAL_CONE_FAM_...) are for an arbitrary set X   *)
(*   (no FINITE X).                                                          *)
(* Inputs: Beal/beal_cone_body.ml (beal_cone_body, _of_fam, _gen, the        *)
(* monoid, _comap, _map, _shift); Beal/beal_cone_family.ml                   *)
(* (beal_cone_fam_view, _basis, _sim, _init);                                *)
(* Beal/beal_cone_support_congr.ml (congruence of pullbacks in the map; no   *)
(* proof of this file cites it); Tensor/rh_price_view_defs.ml, _basic.ml,    *)
(* _expansion.ml, _pure.ml, _push.ml (views, rh_view_layout,                 *)
(* rh_view_encode, RH_VIEW_PURE_EQ, RH_VIEW_PURE_EXISTS_EXTEND,              *)
(* RH_VIEW_COMAP_ENCODE) through Beal/beal_prelude.ml.                       *)
(* The proofs. BEAL_CONE_FAM_SIM_BASIS_KERNEL: the pure kernel on X x idx    *)
(* is extended along the encoding (RH_VIEW_PURE_EXISTS_EXTEND; the product   *)
(* view is the pullback of the view of the product layout).                  *)
(* BEAL_CONE_FAM_SIM_BASIS: RH_VIEW_PURE_EQ. The view calculus:              *)
(* BEAL_CONE_BODY_GEN_UNIQUE or BEAL_CONE_BODY_GEN_CHANGE against            *)
(* BEAL_CONE_BODY_VIEW_GEN_BASIS in a realization (the product of the two    *)
(* layouts for sup, the layout of V for comap and map, a one-point layout    *)
(* for bot). In BEAL_CONE_BODY_VIEW_BOT, _VIEW_SUP the two families agree    *)
(* on the carriers and BEAL_CONE_BODY_GENS_CONGR suffices.                   *)
(* Lemmas: BEAL_CONE_TAP_ENCODE (a view on a finite set X is the pullback of *)
(* the view of its layout along its encoding; the format of the layout; the  *)
(* typing of the encoding), the tactic BEAL_CONE_TAP_ENCODE_TAC v (these     *)
(* facts for the view v on X as assumptions), _BASIS_FAM (basis families are *)
(* typed).                                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 39 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_body.ml";;
needs "Beal/beal_cone_support_congr.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Families: simulation from a basis family.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_FAM_SIM_BASIS_KERNEL = prove
 (`!(k:A ring) R X D e t kk.
        R subring_of k /\
        (!x. x IN X ==> e x IN tr_tensor_layout_fmt D) /\
        rh_view_pure (subring_generated k R)
          (rh_view_prod (rh_view_comap X (tr_tensor_layout_view D) e)
                        (tr_tensor_layout_view (beal_cone_fam_lay t))) kk /\
        (!x j. x IN X /\ j IN beal_cone_fam_idx t
               ==> beal_cone_fam_coeff t x j = kk (ixpair x j))
        ==> beal_cone_fam_sim k R X (beal_cone_fam_basis k D e) t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_fam_sim; beal_cone_fam_basis; beal_cone_fam_lay;
              beal_cone_fam_idx; beal_cone_fam_coeff] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_prod
      (rh_view_comap X (tr_tensor_layout_view (D:(real^2)layout)) e)
      (tr_tensor_layout_view (FST (t:beal_fam))) =
    rh_view_comap (ixprod X (tr_tensor_layout_fmt (FST t)))
      (tr_tensor_layout_view (tr_tensor_layout_prod D (FST t)))
      (\p. ixpair (e (ixfst p)) (ixsnd p))`
  SUBST_ALL_TAC THENL
   [SUBGOAL_THEN
     `{y | y IN X /\
           (e:idx->idx) y IN tr_tensor_layout_fmt (D:(real^2)layout)} = X`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_PROD; RH_VIEW_REL_COMAP;
                    TR_TENSOR_LAYOUT_REL_VIEW;
                    TR_TENSOR_LAYOUT_REL_PROD_PAIR] THEN
    SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_VIEW_PURE_EXISTS_EXTEND) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_PURE_VIEW_IFF; TR_TENSOR_LAYOUT_REL_VIEW;
              TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:idx->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(kk:idx->A) (ixpair x j) = q (ixpair (e x) j)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ixpair x j`) THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN tr_tensor_layout_fmt (D:(real^2)layout)
        ==> (q:idx->A) (ixpair i j) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER;
     TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_DELTA_MUL]);;

let BEAL_CONE_FAM_INIT_BASIS = prove
 (`!(k:A ring) R X D e.
        R subring_of k /\
        (!x. x IN X ==> e x IN tr_tensor_layout_fmt D)
        ==> beal_cone_fam_init k R X (beal_cone_fam_basis k D e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_fam_init] THEN
  MATCH_MP_TAC BEAL_CONE_FAM_SIM_BASIS_KERNEL THEN
  EXISTS_TAC `\p:idx. ring_1 (k:A ring)` THEN
  ASM_SMT_TAC[beal_cone_fam_unit; beal_cone_fam_coeff; RH_VIEW_PURE_CONST;
    RING_1; SUBRING_GENERATED]);;

let BEAL_CONE_FAM_SIM_BASIS = prove
 (`!(k:A ring) R X D e D' g.
        R subring_of k /\
        (!x. x IN X ==> e x IN tr_tensor_layout_fmt D) /\
        (!x. x IN X ==> g x IN tr_tensor_layout_fmt D') /\
        rh_view_le (rh_view_comap X (tr_tensor_layout_view D') g)
                   (rh_view_comap X (tr_tensor_layout_view D) e)
        ==> beal_cone_fam_sim k R X (beal_cone_fam_basis k D e)
                                    (beal_cone_fam_basis k D' g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_FAM_SIM_BASIS_KERNEL THEN
  EXISTS_TAC `\p. if (g:idx->idx) (ixfst p) = ixsnd p then ring_1 k
                  else ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[beal_cone_fam_basis; beal_cone_fam_lay; beal_cone_fam_coeff;
                  TR_BASIC_IXPAIR] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) R`;
    `rh_view_prod
       (rh_view_comap X (tr_tensor_layout_view (D:(real^2)layout)) e)
       (tr_tensor_layout_view (D':(real^2)layout))`;
    `tr_tensor_layout_view (D':(real^2)layout)`;
    `\p. (g:idx->idx) (ixfst p)`; `ixsnd`] RH_VIEW_PURE_EQ) THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SEPARATES_VIEW; rh_view_le; RH_VIEW_REL_PROD;
    RH_VIEW_REL_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* The body of a view, taps.                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_cone_body_view = new_definition
 `beal_cone_body_view (L:beal_pm) (X:idx->bool) (V:(real^2)view) =
    beal_cone_body_of_fam L X (beal_cone_fam_view (beal_cone_pm_ring L) V)`;;

let beal_cone_body_tap = new_definition
 `beal_cone_body_tap (L:beal_pm) (X:idx->bool) (a:real^2) (f:idx->B) =
    beal_cone_body_view L X (rh_view_copy X a f)`;;

let beal_cone_body_taps = new_definition
 `beal_cone_body_taps (L:beal_pm) (X:idx->bool) (S:real^2->bool) (f:idx->B) =
    beal_cone_body_view L X (rh_view_copies X S f)`;;

(* The family of a view generates its body (no hypothesis is needed) *)
let BEAL_CONE_BODY_VIEW_GEN = prove
 (`!(L:beal_pm) X V.
        beal_cone_body_gen L X (beal_cone_body_view L X V)
                           (beal_cone_fam_view (beal_cone_pm_ring L) V)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_body_gen; beal_cone_body_view; beal_cone_fam;
              beal_cone_fam_view; beal_cone_fam_basis; beal_cone_fam_coeff] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

(* The body of a view is a body (from BEAL_CONE_FAM_INIT_BASIS) *)
let BEAL_CONE_BODY_VIEW = prove
 (`!(L:beal_pm) X V.
        beal_cone_price_model L /\ FINITE X /\ rh_view_carrier V = X
        ==> beal_cone_body L X (beal_cone_body_view L X V)`,
  ASM_SMT_TAC[BEAL_CONE_BODY_OF_FAM;
    BEAL_CONE_BODY_VIEW_GEN; beal_cone_body_gen; beal_cone_fam_view;
    BEAL_CONE_FAM_INIT_BASIS; BEAL_CONE_PM_INT_SUBRING; RH_VIEW_LAYOUT;
    RH_VIEW_ENCODE_IN_SPACE]);;

(* Taps are bodies *)
let BEAL_CONE_BODY_TAP = prove
 (`!(L:beal_pm) X a (f:idx->B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body L X (beal_cone_body_tap L X a f)`,
  ASM_SMT_TAC[beal_cone_body_tap; BEAL_CONE_BODY_VIEW; RH_VIEW_REL_COPY]);;

let BEAL_CONE_BODY_TAPS = prove
 (`!(L:beal_pm) X S (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ FINITE S
        ==> beal_cone_body L X (beal_cone_body_taps L X S f)`,
  ASM_SMT_TAC[beal_cone_body_taps; BEAL_CONE_BODY_VIEW; RH_VIEW_REL_COPIES]);;

(* The tap depends on the tapped function through its fibres on X only (the  *)
(* same for taps is BEAL_CONE_PROOF_TAPS_CONGR of Beal/beal_cone_hold.ml).   *)
(* No hypothesis is needed.                                                  *)
let BEAL_CONE_BODY_TAP_CONGR = prove
 (`!(L:beal_pm) X a (f:idx->B) (g:idx->C).
        (!x y. x IN X /\ y IN X ==> (f x = f y <=> g x = g y))
        ==> beal_cone_body_tap L X a f = beal_cone_body_tap L X a g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_tap; rh_view_copy; rh_view_mk] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[FUN_EQ_THM]);;

(* Lemmas: a view on a finite set X is realized by its own layout and        *)
(* encoding (RH_VIEW_COMAP_ENCODE, with the typing of the encoding), as a    *)
(* theorem and as a tactic that puts the three facts for the view v on X     *)
(* among the assumptions; basis families are typed.                          *)
let BEAL_CONE_TAP_ENCODE = prove
 (`!(V:(S)view) X.
        FINITE X /\ rh_view_carrier V = X
        ==> rh_view_comap X (tr_tensor_layout_view (rh_view_layout V))
                            (rh_view_encode V) = V /\
            tr_tensor_layout_fmt (rh_view_layout V) = rh_view_space V /\
            (!x. x IN X ==> rh_view_encode V x IN rh_view_space V)`,
  ASM_SMT_TAC[RH_VIEW_COMAP_ENCODE; RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE]);;

(* The facts of BEAL_CONE_TAP_ENCODE for the view v on X, as assumptions.    *)
let BEAL_CONE_TAP_ENCODE_TAC v =
  MP_TAC(ISPECL [v; `X:idx->bool`] BEAL_CONE_TAP_ENCODE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let BEAL_CONE_TAP_BASIS_FAM = prove
 (`!(k:A ring) X D e. beal_cone_fam k X (beal_cone_fam_basis k D e)`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_basis; beal_cone_fam_coeff] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let BEAL_CONE_BODY_VIEW_MONO = prove
 (`!(L:beal_pm) X V W.
        beal_cone_price_model L /\ FINITE X /\
        rh_view_carrier V = X /\ rh_view_carrier W = X /\ rh_view_le V W
        ==> beal_cone_body_view L X V SUBSET beal_cone_body_view L X W`,
  REPEAT STRIP_TAC THEN
  BEAL_CONE_TAP_ENCODE_TAC `V:(real^2)view` THEN
  BEAL_CONE_TAP_ENCODE_TAC `W:(real^2)view` THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GENS_LE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_view (beal_cone_pm_ring (L:beal_pm)) V`;
    `beal_cone_fam_view (beal_cone_pm_ring (L:beal_pm)) W`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_VIEW_GEN; beal_cone_fam_view;
    BEAL_CONE_FAM_SIM_BASIS; BEAL_CONE_PM_INT_SUBRING]);;

(* In any realization the body of a view is generated by the basis family *)
let BEAL_CONE_BODY_VIEW_GEN_BASIS = prove
 (`!(L:beal_pm) X V D e.
        beal_cone_price_model L /\ FINITE X /\
        (!x. x IN X ==> e x IN tr_tensor_layout_fmt D) /\
        rh_view_comap X (tr_tensor_layout_view D) e = V
        ==> beal_cone_body_gen L X (beal_cone_body_view L X V)
              (beal_cone_fam_basis (beal_cone_pm_ring L) D e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_carrier (V:(real^2)view) = X` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    REWRITE_TAC[RH_VIEW_REL_COMAP; TR_TENSOR_LAYOUT_REL_VIEW] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  BEAL_CONE_TAP_ENCODE_TAC `V:(real^2)view` THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GEN_CHANGE THEN
  EXISTS_TAC `beal_cone_fam_view (beal_cone_pm_ring (L:beal_pm)) V` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_VIEW_GEN; BEAL_CONE_TAP_BASIS_FAM;
    beal_cone_fam_view; BEAL_CONE_FAM_SIM_BASIS; BEAL_CONE_PM_INT_SUBRING;
    RH_VIEW_LE_REFL]);;

let BEAL_CONE_BODY_VIEW_BOT = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_view L X (rh_view_bot X) = beal_cone_body_zero L X`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_unit (beal_cone_pm_ring (L:beal_pm))`] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ZERO] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GENS_CONGR THEN
  EXISTS_TAC
   `beal_cone_fam_basis (beal_cone_pm_ring (L:beal_pm))
      (tr_tensor_layout_subsingle {ixunit}) (\x:idx. ixunit)` THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW_GEN_BASIS; BEAL_CONE_BODY_FAMS_UNIT_LAY;
    TR_TENSOR_LAYOUT_VIEW_SUBSINGLE; FINITE_SING; RH_VIEW_COMAP_BOT;
    beal_cone_fam_unit; beal_cone_fam_basis; beal_cone_fam_lay;
    beal_cone_fam_idx; beal_cone_fam_coeff; IN_SING]);;

let BEAL_CONE_BODY_VIEW_SUP = prove
 (`!(L:beal_pm) X V W.
        beal_cone_price_model L /\ FINITE X /\
        rh_view_carrier V = X /\ rh_view_carrier W = X
        ==> beal_cone_body_view L X (rh_view_sup V W) =
            beal_cone_body_add L X (beal_cone_body_view L X V)
                                   (beal_cone_body_view L X W)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_tmul (beal_cone_pm_ring (L:beal_pm))
       (beal_cone_fam_view (beal_cone_pm_ring L) V)
       (beal_cone_fam_view (beal_cone_pm_ring L) W)`] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_CONE_BODY_GEN_ADD THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_VIEW_GEN]] THEN
  BEAL_CONE_TAP_ENCODE_TAC `V:(real^2)view` THEN
  BEAL_CONE_TAP_ENCODE_TAC `W:(real^2)view` THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GENS_CONGR THEN
  EXISTS_TAC
   `beal_cone_fam_basis (beal_cone_pm_ring (L:beal_pm))
      (tr_tensor_layout_prod (rh_view_layout (V:(real^2)view))
                             (rh_view_layout (W:(real^2)view)))
      (\x. ixpair (rh_view_encode V x) (rh_view_encode W x))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW_GEN_BASIS; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_VIEW_PROD; RH_VIEW_COMAP_PROD;
      TR_TENSOR_LAYOUT_REL_VIEW; TR_BASIC_IXPAIR; ETA_AX];
    REWRITE_TAC[beal_cone_fam_tmul; beal_cone_fam_view; beal_cone_fam_basis;
                beal_cone_fam_lay];
    REWRITE_TAC[beal_cone_fam_tmul; beal_cone_fam_view; beal_cone_fam_basis;
                beal_cone_fam_idx; beal_cone_fam_coeff;
                TR_TENSOR_LAYOUT_REL_PROD] THEN
    X_GEN_TAC `x:idx` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1]]);;

let BEAL_CONE_BODY_VIEW_ADD_SELF = prove
 (`!(L:beal_pm) X V.
        beal_cone_price_model L /\ FINITE X /\ rh_view_carrier V = X
        ==> beal_cone_body_add L X (beal_cone_body_view L X V)
                                   (beal_cone_body_view L X V) =
            beal_cone_body_view L X V`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_BODY_VIEW_SUP] THEN AP_TERM_TAC THEN
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP]);;

let BEAL_CONE_BODY_VIEW_JOIN = prove
 (`!(L:beal_pm) X (J:B->bool) v.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!i. i IN J ==> rh_view_carrier (v i) = X)
        ==> beal_cone_body_view L X (rh_view_join X J v) =
            beal_cone_body_sum L X J (\i. beal_cone_body_view L X (v i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_JOIN_EQ_SUP; BEAL_CONE_BODY_SUM_CLAUSES;
                 BEAL_CONE_BODY_VIEW_BOT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_JOIN_EQ_SUP] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CONE_BODY_VIEW_SUP o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_JOIN] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_BODY_VIEW]);;

let BEAL_CONE_BODY_COMAP_VIEW = prove
 (`!(L:beal_pm) X Y V f.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        rh_view_carrier V = X /\ (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body_comap L X Y (beal_cone_body_view L X V) f =
            beal_cone_body_view L Y (rh_view_comap Y V f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `Y:idx->bool`;
    `beal_cone_fam_comap
       (beal_cone_fam_view (beal_cone_pm_ring (L:beal_pm)) V) f`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_GEN_COMAP THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_VIEW_GEN];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_fam_comap; beal_cone_fam_view; beal_cone_fam_basis;
              beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  REWRITE_TAC[GSYM beal_cone_fam_basis] THEN
  BEAL_CONE_TAP_ENCODE_TAC `V:(real^2)view` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_VIEW_GEN_BASIS; RH_VIEW_COMAP_COMAP]);;

let BEAL_CONE_BODY_MAP_VIEW = prove
 (`!(L:beal_pm) X V p.
        beal_cone_price_model L /\ FINITE X /\ rh_view_carrier V = X
        ==> beal_cone_body_map L X (beal_cone_body_view L X V) p =
            beal_cone_body_view L X (rh_view_map V p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_map
       (beal_cone_fam_view (beal_cone_pm_ring (L:beal_pm)) V) p`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_GEN_MAP THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_VIEW_GEN];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_fam_map; beal_cone_fam_view; beal_cone_fam_basis;
              beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  REWRITE_TAC[GSYM beal_cone_fam_basis; ETA_AX] THEN
  BEAL_CONE_TAP_ENCODE_TAC `V:(real^2)view` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_VIEW_GEN_BASIS; TR_TENSOR_LAYOUT_REL_MAP;
    TR_TENSOR_LAYOUT_VIEW_MAP; RH_VIEW_COMAP_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Taps.                                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_TAP_ADD_SELF = prove
 (`!(L:beal_pm) X a (f:idx->B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_add L X (beal_cone_body_tap L X a f)
                                   (beal_cone_body_tap L X a f) =
            beal_cone_body_tap L X a f`,
  ASM_SMT_TAC[beal_cone_body_tap; BEAL_CONE_BODY_VIEW_ADD_SELF;
    RH_VIEW_REL_COPY]);;

let BEAL_CONE_BODY_TAPS_ADD_SELF = prove
 (`!(L:beal_pm) X S (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ FINITE S
        ==> beal_cone_body_add L X (beal_cone_body_taps L X S f)
                                   (beal_cone_body_taps L X S f) =
            beal_cone_body_taps L X S f`,
  ASM_SMT_TAC[beal_cone_body_taps; BEAL_CONE_BODY_VIEW_ADD_SELF;
    RH_VIEW_REL_COPIES]);;

let BEAL_CONE_BODY_TAP_MONO = prove
 (`!(L:beal_pm) X a (f:idx->B) (g:idx->C).
        beal_cone_price_model L /\ FINITE X /\
        (!x x'. x IN X /\ x' IN X /\ g x = g x' ==> f x = f x')
        ==> beal_cone_body_tap L X a f SUBSET beal_cone_body_tap L X a g`,
  ASM_SMT_TAC[beal_cone_body_tap; BEAL_CONE_BODY_VIEW_MONO; RH_VIEW_REL_COPY;
    rh_view_le]);;

let BEAL_CONE_BODY_TAPS_MONO = prove
 (`!(L:beal_pm) X S tt (f:idx->B) (g:idx->C).
        beal_cone_price_model L /\ FINITE X /\ FINITE tt /\ S SUBSET tt /\
        (!x x'. x IN X /\ x' IN X /\ g x = g x' ==> f x = f x')
        ==> beal_cone_body_taps L X S f SUBSET beal_cone_body_taps L X tt g`,
  ASM_SMT_TAC[FINITE_SUBSET; beal_cone_body_taps; BEAL_CONE_BODY_VIEW_MONO;
    RH_VIEW_REL_COPIES; rh_view_le]);;

let BEAL_CONE_BODY_TAP_PAIR = prove
 (`!(L:beal_pm) X a (f:idx->B) (g:idx->C).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_tap L X a (\x. f x,g x) =
            beal_cone_body_add L X (beal_cone_body_tap L X a f)
                                   (beal_cone_body_tap L X a g)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cone_body_tap;
    GSYM BEAL_CONE_BODY_VIEW_SUP; RH_VIEW_REL_COPY] THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY]);;

let BEAL_CONE_BODY_TAP_CONST = prove
 (`!(L:beal_pm) X a (y:B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_tap L X a (\x:idx. y) = beal_cone_body_zero L X`,
  SIMP_TAC[beal_cone_body_tap; RH_VIEW_COPY_CONST; BEAL_CONE_BODY_VIEW_BOT]);;

let BEAL_CONE_BODY_TAPS_EMPTY = prove
 (`!(L:beal_pm) X (f:idx->B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_taps L X {} f = beal_cone_body_zero L X`,
  SIMP_TAC[beal_cone_body_taps; RH_VIEW_COPIES_EMPTY; BEAL_CONE_BODY_VIEW_BOT]);;

(* No hypothesis is needed *)
let BEAL_CONE_BODY_TAPS_SINGLETON = prove
 (`!(L:beal_pm) X a (f:idx->B).
        beal_cone_body_taps L X {a} f = beal_cone_body_tap L X a f`,
  REWRITE_TAC[beal_cone_body_taps; beal_cone_body_tap;
              RH_VIEW_COPIES_SINGLETON]);;

let BEAL_CONE_BODY_TAPS_UNION = prove
 (`!(L:beal_pm) X S tt (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ FINITE S /\ FINITE tt
        ==> beal_cone_body_taps L X (S UNION tt) f =
            beal_cone_body_add L X (beal_cone_body_taps L X S f)
                                   (beal_cone_body_taps L X tt f)`,
  ASM_SMT_TAC[beal_cone_body_taps; RH_VIEW_COPIES_UNION; BEAL_CONE_BODY_VIEW_SUP;
    RH_VIEW_REL_COPIES]);;

let BEAL_CONE_BODY_TAP_LE_TAPS = prove
 (`!(L:beal_pm) X a S (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ FINITE S /\ a IN S
        ==> beal_cone_body_tap L X a f SUBSET beal_cone_body_taps L X S f`,
  ASM_SMT_TAC[beal_cone_body_tap; beal_cone_body_taps; BEAL_CONE_BODY_VIEW_MONO;
    RH_VIEW_REL_COPY; RH_VIEW_REL_COPIES; rh_view_le]);;

let BEAL_CONE_BODY_COMAP_TAP = prove
 (`!(L:beal_pm) X Z a (f:idx->B) g.
        beal_cone_price_model L /\ FINITE X /\ FINITE Z /\
        (!z. z IN Z ==> g z IN X)
        ==> beal_cone_body_comap L X Z (beal_cone_body_tap L X a f) g =
            beal_cone_body_tap L Z a (\z. f (g z))`,
  ASM_SMT_TAC[beal_cone_body_tap; BEAL_CONE_BODY_COMAP_VIEW; RH_VIEW_REL_COPY;
    RH_VIEW_COMAP_COPY]);;

let BEAL_CONE_BODY_COMAP_TAPS = prove
 (`!(L:beal_pm) X Z S (f:idx->B) g.
        beal_cone_price_model L /\ FINITE X /\ FINITE Z /\ FINITE S /\
        (!z. z IN Z ==> g z IN X)
        ==> beal_cone_body_comap L X Z (beal_cone_body_taps L X S f) g =
            beal_cone_body_taps L Z S (\z. f (g z))`,
  ASM_SMT_TAC[beal_cone_body_taps; BEAL_CONE_BODY_COMAP_VIEW; RH_VIEW_REL_COPIES;
    RH_VIEW_COMAP_COPIES]);;

let BEAL_CONE_BODY_MAP_TAP = prove
 (`!(L:beal_pm) X a (f:idx->B) p.
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_map L X (beal_cone_body_tap L X a f) p =
            beal_cone_body_tap L X (p a) f`,
  ASM_SMT_TAC[beal_cone_body_tap; BEAL_CONE_BODY_MAP_VIEW; RH_VIEW_REL_COPY;
    RH_VIEW_MAP_COPY]);;

let BEAL_CONE_BODY_MAP_TAPS = prove
 (`!(L:beal_pm) X S (f:idx->B) p.
        beal_cone_price_model L /\ FINITE X /\ FINITE S
        ==> beal_cone_body_map L X (beal_cone_body_taps L X S f) p =
            beal_cone_body_taps L X (IMAGE p S) f`,
  ASM_SMT_TAC[beal_cone_body_taps; BEAL_CONE_BODY_MAP_VIEW; RH_VIEW_REL_COPIES;
    RH_VIEW_MAP_COPIES]);;

let BEAL_CONE_BODY_SHIFT_TAP = prove
 (`!(L:beal_pm) X a (f:idx->B) p.
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_shift L X (beal_cone_body_tap L X a f) p =
            beal_cone_body_tap L X (a + p) f`,
  ASM_SMT_TAC[beal_cone_body_shift; BEAL_CONE_BODY_MAP_TAP]);;

let BEAL_CONE_BODY_SHIFT_TAPS = prove
 (`!(L:beal_pm) X S (f:idx->B) p.
        beal_cone_price_model L /\ FINITE X /\ FINITE S
        ==> beal_cone_body_shift L X (beal_cone_body_taps L X S f) p =
            beal_cone_body_taps L X (IMAGE (\a. a + p) S) f`,
  ASM_SMT_TAC[beal_cone_body_shift; BEAL_CONE_BODY_MAP_TAPS]);;

(* The taps at a finite set of sites are the sum of the single taps          *)
let BEAL_CONE_BODY_TAPS_EQ_SUM = prove
 (`!(L:beal_pm) X S (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ FINITE S
        ==> beal_cone_body_taps L X S f =
            beal_cone_body_sum L X S (\a. beal_cone_body_tap L X a f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`S:real^2->bool`,`S:real^2->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS_EMPTY; BEAL_CONE_BODY_SUM_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real^2`; `S:real^2->bool`] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [SET_RULE `(a:real^2) INSERT S = {a} UNION S`] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_TAPS_UNION; FINITE_SING; BEAL_CONE_BODY_TAPS_SINGLETON]);;

type_invention_error := false;;
