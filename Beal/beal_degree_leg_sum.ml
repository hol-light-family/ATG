(* ========================================================================= *)
(* Finite sums of legs: pullback (BEAL_CONE_LEG_COMAP_SUM) and placement at  *)
(* a site (BEAL_CONE_LEG_PLACE_SUM) of a sum, products of members            *)
(* (BEAL_DEG_LOAD_MUL_MEM_ADD for two legs, BEAL_CONE_LEG_PROD_MEM_SUM),     *)
(* generators of a sum (BEAL_CONE_LEG_GEN_SUM). The sum of the legs M i over *)
(* i in s is beal_cone_leg_sum L X s M of Beal/beal_degree_power.ml. The     *)
(* file defines nothing.                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index set of a sum is a set s:I->bool of any type with FINITE s     *)
(*   (u:I->bool in BEAL_CONE_LEG_GEN_SUM).                                   *)
(* - A product of observations is pointwise:                                 *)
(*   \x. ring_product (beal_cone_pm_ring L) s (\i. f i x).                   *)
(* - BEAL_CONE_LEG_GEN_SUM: the index sets of the generators are a family of *)
(*   sets D:I->E->bool of one type E, the generators are f:I->E->idx->A, and *)
(*   the index set of the generators of the sum is the set                   *)
(*   {k | !i. i IN u ==> k i IN D i} of functions k:I->E (not normalized     *)
(*   outside u: the generator of k reads k on u only).                       *)
(* - The typing of the generators f in BEAL_CONE_LEG_GEN_SUM (values in the  *)
(*   carrier on X) follows from beal_cone_leg and the generation and is not  *)
(*   a hypothesis.                                                           *)
(* Inputs: Beal/beal_cone_at_site.ml (beal_cone_leg_at_site; through it      *)
(* bodies and their sums, and BEAL_CONE_LEG_GEN_REINDEX of                   *)
(* Beal/beal_cone_support_congr.ml); Beal/beal_degree_power.ml (the sums of  *)
(* legs beal_cone_leg_sum with BEAL_CONE_LEG_MONOID, _SUM_CLAUSES, _SUM).    *)
(* BEAL_CONE_LEG_GEN_SUM is proved by induction on the index set from        *)
(* BEAL_CONE_LEG_GEN_ADD and BEAL_CONE_LEG_GEN_ZERO.                         *)
(* All five statements are proved from the statements of                     *)
(* Beal/beal_cone_leg.ml, Beal/beal_cone_at_site.ml and                      *)
(* Beal/beal_degree_power.ml.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_at_site.ml";;
needs "Beal/beal_degree_power.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CONE_LEG_COMAP_SUM = prove
 (`!(L:beal_pm) X Y (s:I->bool) M p.
        beal_cone_price_model L /\ FINITE s /\
        (!i. i IN s ==> beal_cone_leg L X (M i)) /\
        (!y. y IN Y ==> p y IN X)
        ==> beal_cone_leg_comap L Y (beal_cone_leg_sum L X s M) p =
            beal_cone_leg_sum L Y s (\i. beal_cone_leg_comap L Y (M i) p)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `!y. y IN Y ==> (p:idx->idx) y IN X` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_LEG_SUM_CLAUSES; BEAL_CONE_LEG_COMAP_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[BEAL_CONE_LEG_SUM_CLAUSES;
    BEAL_CONE_LEG_COMAP; BEAL_CONE_LEG_COMAP_ADD;
    BEAL_CONE_LEG_SUM]);;

(* Placement of a sum at a site *)
let BEAL_CONE_LEG_PLACE_SUM = prove
 (`!(L:beal_pm) X (s:I->bool) M a.
        beal_cone_price_model L /\ FINITE s /\
        (!i. i IN s ==> beal_cone_leg L X (M i))
        ==> beal_cone_leg_at_site L X (beal_cone_leg_sum L X s M) a =
            beal_cone_body_sum L X s (\i. beal_cone_leg_at_site L X (M i) a)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[BEAL_CONE_LEG_SUM_CLAUSES;
    BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_LEG_AT_SITE_ZERO; FORALL_IN_INSERT;
    BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_AT_SITE_ADD; BEAL_CONE_LEG_SUM]);;

(* The product of members of two legs is a member of their sum               *)
let BEAL_DEG_LOAD_MUL_MEM_ADD = prove
 (`!(L:beal_pm) X M N f g.
        f IN M /\ g IN N
        ==> (\x. ring_mul (beal_cone_pm_ring L) (f x) (g x)) IN
            beal_cone_leg_add L X M N`,
  ASM_SMT_TAC[beal_cone_leg_add; BEAL_CONE_LEG_SPANS_SUBSET_SELF]);;

let BEAL_CONE_LEG_PROD_MEM_SUM = prove
 (`!(L:beal_pm) X (s:I->bool) M f.
        beal_cone_price_model L /\ FINITE s /\
        (!i. i IN s ==> beal_cone_leg L X (M i)) /\
        (!i. i IN s ==> f i IN M i)
        ==> (\x. ring_product (beal_cone_pm_ring L) s (\i. f i x)) IN
            beal_cone_leg_sum L X s M`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_LEG_SUM_CLAUSES; RING_PRODUCT_CLAUSES; NOT_IN_EMPTY;
      beal_cone_leg_zero; IN_ELIM_THM] THEN
    EXISTS_TAC `ring_1 (beal_cone_pm_ring (L:beal_pm))` THEN
    ASM_SMT_TAC[BEAL_CONE_PM_INT_SUBRING; subring_of];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j0:I`; `s:I->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_SUM_CLAUSES; FORALL_IN_INSERT] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) ((f:I->idx->A) j0 x)
               (ring_product (beal_cone_pm_ring L) s (\i. f i x))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_ADD THEN ASM_SIMP_TAC[BEAL_CONE_LEG_SUM];
    MATCH_MP_TAC BEAL_DEG_LOAD_MUL_MEM_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_SMT_TAC[beal_cone_leg; RING_PRODUCT_CLAUSES]]);;

let BEAL_CONE_LEG_GEN_SUM = prove
 (`!(L:beal_pm) X (u:I->bool) M (D:I->E->bool) f.
        beal_cone_price_model L /\ FINITE u /\
        (!i. i IN u ==> beal_cone_leg L X (M i)) /\
        (!i. i IN u ==> beal_cone_leg_gen L X (M i) (D i) (f i))
        ==> beal_cone_leg_gen L X (beal_cone_leg_sum L X u M)
              {k | !i. i IN u ==> k i IN D i}
              (\k x. ring_product (beal_cone_pm_ring L) u
                       (\i. f i (k i) x))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`u:I->bool`,`u:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NOT_IN_EMPTY; RING_PRODUCT_CLAUSES;
      BEAL_CONE_LEG_SUM_CLAUSES] THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_GEN_REINDEX; BEAL_CONE_LEG_GEN_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_SUM_CLAUSES; FORALL_IN_INSERT] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `(M:I->beal_leg) a`;
    `beal_cone_leg_sum (L:beal_pm) X s (M:I->beal_leg)`;
    `(D:I->E->bool) a`; `{k:I->E | !i. i IN s ==> k i IN D i}`;
    `(f:I->E->idx->A) a`;
    `\(k:I->E) (x:idx). ring_product (beal_cone_pm_ring (L:beal_pm)) s
                          (\i. (f:I->E->idx->A) i (k i) x)`]
   BEAL_CONE_LEG_GEN_ADD) THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_SUM; beal_cone_leg_gen] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPAN_AGREE THEN
  REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC; IN_CROSS; IN_ELIM_THM;
              FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  SUBGOAL_THEN
   `!e x. e IN (D:I->E->bool) a /\ x IN X
          ==> (f:I->E->idx->A) a e x IN ring_carrier (beal_cone_pm_ring L)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_leg; BEAL_CONE_LEG_GEN_MEM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_CLAUSES];
    MAP_EVERY X_GEN_TAC [`e:E`; `k:I->E`] THEN STRIP_TAC THEN
    EXISTS_TAC `\i:I. if i = a then (e:E) else k i` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ]]);;

type_invention_error := false;;
