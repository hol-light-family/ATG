(* ========================================================================= *)
(* Pricing centered label tensors. The cost of the unit tensor on the        *)
(* centered view is finite for a nonempty finite carrier, so the central     *)
(* price is a finite nonnegative real; its calculus: invariance under        *)
(* centering, the bottom view, monotonicity, relabelling (comap,             *)
(* surjections, equivalences, congruence), products, finite products,        *)
(* powers, suprema (subadditivity), and the exact price of copies            *)
(* (width times log of the number of values).                                *)
(*                                                                           *)
(*   RH_LIFT_UNBOT_D                                                         *)
(*   RH_VIEW_CENTER_EXT                                                      *)
(*   RH_PRICE_COE_CENTER, RH_PRICE_CENTER_...                                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_cost.ml and                 *)
(* Tensor/rh_price_view_api.ml).                                             *)
(* - The sites are real^N with origin vec 0 (as for rh_view_center). The     *)
(*   central price of V is rh_price_center k P V; the cost of the unit       *)
(*   tensor is rh_price_cost k P V (\x. ring_1 k); unbotting at 0 is         *)
(*   rh_bot_unbot (&0).                                                      *)
(* - Lemmas that need only a flexible price assume rh_flex_price k v P       *)
(*   (weaker than rh_price k W v P); the copies lemmas (direct sum law)      *)
(*   assume rh_price k W v P, W the width.                                   *)
(* - The hypotheses on the carriers are explicit: FINITE                     *)
(*   (rh_view_carrier V), ~(rh_view_carrier V = {}), rh_view_carrier V = {}. *)
(*   Two views have equal carriers where the statement needs it              *)
(*   (RH_PRICE_CENTER_MONO); RH_PRICE_CENTER_SUP_LE holds for any two        *)
(*   finite carriers (the supremum lives on the intersection).               *)
(* - The comap of V along f is rh_view_comap Y V f with f mapping Y into     *)
(*   the carrier of V; a surjection is IMAGE f Y = rh_view_carrier V, an     *)
(*   equivalence is BIJ f Y (rh_view_carrier V).                             *)
(* - RH_PRICE_CENTER_PI: a family of views V i with finite nonempty          *)
(*   carriers over a finite index set J of any type.                         *)
(* - The log of the number of elements of E is lib_rlog (&(CARD E)) (0 for   *)
(*   E empty; Tensor/lib_real_log.ml). Signals of any type B are x:idx->B    *)
(*   with values in a finite set Fs:B->bool (the number of values is CARD    *)
(*   Fs); the range of x is IMAGE x D.                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_view_api.ml";;
needs "RH/rh_price_view_sum.ml";;
needs "Tensor/rh_price_view_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Unbotting and centered views.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_LIFT_UNBOT_D = prove
 (`!x:real option. ~(x = NONE) ==> SOME(rh_bot_unbot (&0) x) = x`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_bot_unbot; option_DISTINCT]);;

let RH_VIEW_CENTER_EXT = prove
 (`!V W:(real^N)view.
        (!s a b. ~(s = vec 0)
                 ==> (rh_view_rel V s a b <=> rh_view_rel W s a b))
        ==> rh_view_center V = rh_view_center W`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(basis 1:real^N = vec 0)` ASSUME_TAC THENL
   [SIMP_TAC[BASIS_NONZERO; DIMINDEX_GE_1; LE_REFL]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_VIEW_IN_CARRIER; RH_VIEW_EXT; RH_VIEW_REL_CENTER]);;

(* ------------------------------------------------------------------------- *)
(* The central price is finite and nonnegative.                              *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_COST_CENTER_NE_BOT = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view).
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> ~(rh_price_cost k P (rh_view_center V) (\x. ring_1 k) = NONE)`,
  ASM_SMT_TAC[RH_PRICE_COST_EQ_BOT_OF_SEPARATES; RH_VIEW_SEPARATES_CENTER;
    RH_VIEW_REL_CENTER; RING_1; RH_FLEX_PRICE_FIELD; FIELD_NONTRIVIAL]);;

let RH_PRICE_COE_CENTER = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view).
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> SOME(rh_price_center k P V) =
            rh_price_cost k P (rh_view_center V) (\x. ring_1 k)`,
  ASM_SIMP_TAC[rh_price_center; RH_LIFT_UNBOT_D; RH_PRICE_COST_CENTER_NE_BOT]);;

let RH_PRICE_CENTER_CENTER = prove
 (`!(k:A ring) (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view).
        rh_price_center k P (rh_view_center V) = rh_price_center k P V`,
  REWRITE_TAC[rh_price_center; RH_VIEW_CENTER_CENTER]);;

let RH_PRICE_CENTER_IS_EMPTY = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view).
        rh_flex_price k v P /\ rh_view_carrier V = {}
        ==> rh_price_center k P V = &0`,
  ASM_SMT_TAC[rh_price_center; RH_PRICE_COST_EQ_BOT; RH_VIEW_REL_CENTER; FINITE_EMPTY;
    rh_view_space; rh_bot_unbot]);;

let RH_PRICE_CENTER_BOT = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) D.
        rh_flex_price k v P /\ FINITE D
        ==> rh_price_center k P (rh_view_bot D:(real^N)view) = &0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `D:idx->bool = {}` THENL
   [ASM_SIMP_TAC[RH_PRICE_CENTER_IS_EMPTY; RH_VIEW_REL_BOT];
    REWRITE_TAC[rh_price_center; RH_VIEW_CENTER_BOT] THEN
    ASM_SMT_TAC[RH_PRICE_COST_ATOM_ONE; rh_bot_unbot]]);;

let RH_PRICE_CENTER_MONO = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option)
    (V:(real^N)view) (W:(real^N)view).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        rh_view_carrier W = rh_view_carrier V /\ rh_view_le V W
        ==> rh_price_center k P V <= rh_price_center k P W`,
  ASM_SMT_TAC[RH_PRICE_CENTER_IS_EMPTY; RH_BOT_LE; RH_PRICE_COE_CENTER;
    RH_PRICE_COST_MONO; RH_VIEW_REL_CENTER; RING_1; RH_VIEW_CENTER_MONO]);;

let RH_PRICE_CENTER_NONNEG = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V)
        ==> &0 <= rh_price_center k P V`,
  ASM_SMT_TAC[RH_PRICE_CENTER_BOT; RH_PRICE_CENTER_MONO; RH_VIEW_REL_BOT;
    RH_VIEW_BOT_LE]);;

(* ------------------------------------------------------------------------- *)
(* Relabelling.                                                              *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_CENTER_COMAP_LE = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view)
    Y (f:idx->idx).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\ FINITE Y /\
        (!y. y IN Y ==> f y IN rh_view_carrier V)
        ==> rh_price_center k P (rh_view_comap Y V f) <= rh_price_center k P V`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_comap Y (V:(real^N)view) f) = Y`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_COMAP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `Y:idx->bool = {}` THENL
   [ASM_SIMP_TAC[RH_PRICE_CENTER_IS_EMPTY; RH_PRICE_CENTER_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rh_view_carrier (V:(real^N)view) = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 RH_BOT_LE))] THEN
  ASM_SIMP_TAC[RH_PRICE_COE_CENTER; RH_PRICE_COST_CENTER_COMAP; RING_1]);;

let RH_PRICE_CENTER_COMAP = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view)
    Y (f:idx->idx).
        rh_flex_price k v P /\ FINITE Y /\ IMAGE f Y = rh_view_carrier V
        ==> rh_price_center k P (rh_view_comap Y V f) = rh_price_center k P V`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_view_carrier (V:(real^N)view))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN Y ==> (f:idx->idx) y IN rh_view_carrier (V:(real^N)view)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_CENTER_COMAP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?g. !e. e IN rh_view_carrier (V:(real^N)view)
                        ==> (g:idx->idx) e IN Y /\ (f:idx->idx) (g e) = e`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_view_comap (rh_view_carrier V)
                  (rh_view_comap Y (V:(real^N)view) f) g = V`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THENL
   [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PRICE_CENTER_COMAP_LE THEN EXISTS_TAC `v:A->real` THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_COMAP; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_SUBSET]);;

let RH_PRICE_CENTER_COMAP_EQUIV = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view)
    Y (f:idx->idx).
        rh_flex_price k v P /\ FINITE Y /\ BIJ f Y (rh_view_carrier V)
        ==> rh_price_center k P (rh_view_comap Y V f) = rh_price_center k P V`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_CENTER_COMAP THEN
  EXISTS_TAC `v:A->real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb (concl th) &&
     fst(dest_const(fst(strip_comb(concl th)))) = "BIJ") )) THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[]);;

let RH_PRICE_CENTER_CONGR = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option)
    (V:(real^N)view) (W:(real^N)view) (f:idx->idx).
        rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
        IMAGE f (rh_view_carrier V) = rh_view_carrier W /\
        rh_view_center (rh_view_comap (rh_view_carrier V) W f) =
        rh_view_center V
        ==> rh_price_center k P V = rh_price_center k P W`,
  ASM_SMT_TAC[RH_PRICE_CENTER_CENTER; RH_PRICE_CENTER_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* Products and suprema.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_CENTER_PROD = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option)
    (V:(real^N)view) (W:(real^N)view).
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {})
        ==> rh_price_center k P (rh_view_prod V W) =
            rh_price_center k P V + rh_price_center k P W`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM option_INJ] THEN
  ASM_SIMP_TAC[GSYM(CONJUNCT2(CONJUNCT2 RH_BOT_ADD)); RH_PRICE_COE_CENTER;
    RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
    RH_VIEW_CENTER_PROD; RH_PRICE_COST_PROD_ONE; RH_VIEW_REL_CENTER]);;

let RH_PRICE_CENTER_PI = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option)
    (J:B->bool) (V:B->(real^N)view).
        rh_flex_price k v P /\ FINITE J /\
        (!i. i IN J ==> FINITE (rh_view_carrier (V i)) /\
                        ~(rh_view_carrier (V i) = {}))
        ==> rh_price_center k P (rh_view_pi J V) =
            sum J (\i. rh_price_center k P (V i))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM option_INJ] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `P:(real^N)layout->(idx->A)->real option`;
                 `rh_view_pi (J:B->bool) (V:B->(real^N)view)`]
    RH_PRICE_COE_CENTER) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PI; TR_BASIC_FINITE_IXPI; TR_BASIC_IXPI_EQ_EMPTY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_CENTER_PI] THEN
  ASM_SMT_TAC[RH_PRICE_COST_PI_ONE; RH_VIEW_REL_CENTER; RH_BOT_SUM_SOME;
    RH_PRICE_COE_CENTER]);;

let RH_PRICE_CENTER_POW = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option) (V:(real^N)view) n.
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> rh_price_center k P (rh_view_pow V n) =
            &n * rh_price_center k P V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_pow] THEN
  ASM_SMT_TAC[RH_PRICE_CENTER_PI; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT]);;

let RH_PRICE_CENTER_SUP_LE = prove
 (`!(k:A ring) v (P:(real^N)layout->(idx->A)->real option)
    (V:(real^N)view) (W:(real^N)view).
        rh_flex_price k v P /\
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier W)
        ==> rh_price_center k P (rh_view_sup V W) <=
            rh_price_center k P V + rh_price_center k P W`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `rh_view_carrier (V:(real^N)view) INTER rh_view_carrier (W:(real^N)view) = {}`
  THENL
   [ASM_SMT_TAC[RH_PRICE_CENTER_IS_EMPTY; RH_VIEW_REL_SUP; RH_PRICE_CENTER_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_sup (V:(real^N)view) W =
    rh_view_comap (rh_view_carrier V INTER rh_view_carrier W)
      (rh_view_prod V W) (\e. ixpair e e)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD;
     TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; RH_VIEW_REL_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PRICE_CENTER_COMAP_LE; RH_VIEW_REL_PROD;
    TR_BASIC_FINITE_IXPROD; FINITE_INTER; TR_BASIC_IXPAIR_IN_IXPROD;
      RH_PRICE_CENTER_PROD]);;

(* ------------------------------------------------------------------------- *)
(* Copies.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_CENTERED_PRICE_RLOG_MONO = prove
 (`!m n. m <= n ==> lib_rlog (&m) <= lib_rlog (&n)`,
  ASM_SMT_TAC[LIB_RLOG_NUM; LOG_POS; LIB_RLOG_MONO_LE]);;

let RH_PRICE_CENTER_COPIES = prove
 (`!(k:A ring) (W:(real^N->bool)->real) v
    (P:(real^N)layout->(idx->A)->real option) E (s:real^N->bool).
        rh_price k W v P /\ FINITE E /\ FINITE s
        ==> rh_price_center k P (rh_view_copies E s (\x. x)) =
            W (vec 0 INSERT s) * lib_rlog (&(CARD E))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  ASM_CASES_TAC `E:idx->bool = {}` THENL
   [ASM_SMT_TAC[RH_PRICE_CENTER_IS_EMPTY; RH_VIEW_REL_COPIES; CARD_CLAUSES; LIB_RLOG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_center (rh_view_copies E (s:real^N->bool) (\x:idx. x)) =
    rh_view_copies E (vec 0 INSERT s) (\x. x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_VIEW_REL_COPIES; FINITE_INSERT];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_price_center; RH_PRICE_COST_COPIES; FINITE_INSERT; rh_bot_unbot;
    LIB_RLOG_NUM; CARD_EQ_0]);;

let RH_LABEL_CENTERED_PRICE_REP = prove
 (`!(D:idx->bool) (x:idx->B).
        ?rep. (!e. e IN D ==> rep e IN D /\ x (rep e) = x e) /\
              (!a b. a IN D /\ b IN D ==> (rep a = rep b <=> x a = x b))`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `\e:idx. @e'. e' IN D /\ (x:idx->B) e' = x e` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!e. e IN D ==> (@e'. e' IN D /\ (x:idx->B) e' = x e) IN D /\
                               x (@e'. e' IN D /\ x e' = x e) = x e`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let RH_LABEL_CENTERED_PRICE_COPIES_RANGE_LEMMA = prove
 (`!(k:A ring) (W:(real^N->bool)->real) v
    (P:(real^N)layout->(idx->A)->real option) D (s:real^N->bool) (x:idx->B).
        rh_price k W v P /\ FINITE D /\ FINITE s
        ==> rh_price_center k P (rh_view_copies D s x) =
            W (vec 0 INSERT s) * lib_rlog (&(CARD (IMAGE x D)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(SPEC_ALL RH_LABEL_CENTERED_PRICE_REP) THEN
  DISCH_THEN(X_CHOOSE_THEN `rep:idx->idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rh_view_copies D (s:real^N->bool) (x:idx->B) =
    rh_view_comap D (rh_view_copies (IMAGE (rep:idx->idx) D) s (\e. e)) rep`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPIES; RH_VIEW_REL_COMAP; FUN_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_CENTER_COMAP; RH_VIEW_REL_COPIES; RH_PRICE_CENTER_COPIES;
    FINITE_IMAGE] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `IMAGE (x:idx->B) D = IMAGE x (IMAGE (rep:idx->idx) D)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_IMAGE_INJ; FINITE_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    FORALL_IN_IMAGE]);;

let RH_PRICE_CENTER_COPIES_LE = prove
 (`!(k:A ring) (W:(real^N->bool)->real) v
    (P:(real^N)layout->(idx->A)->real option) D (s:real^N->bool)
    (x:idx->B) (Fs:B->bool).
        rh_price k W v P /\ FINITE D /\ FINITE s /\ FINITE Fs /\
        (!e. e IN D ==> x e IN Fs)
        ==> rh_price_center k P (rh_view_copies D s x) <=
            W (vec 0 INSERT s) * lib_rlog (&(CARD Fs))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_LABEL_CENTERED_PRICE_COPIES_RANGE_LEMMA] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_price; FINITE_INSERT];
    MATCH_MP_TAC RH_LABEL_CENTERED_PRICE_RLOG_MONO THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM SET_TAC[]]);;

let RH_PRICE_CENTER_COPY_LE = prove
 (`!(k:A ring) (W:(real^N->bool)->real) v
    (P:(real^N)layout->(idx->A)->real option) D (s:real^N)
    (x:idx->B) (Fs:B->bool).
        rh_price k W v P /\ FINITE D /\ FINITE Fs /\
        (!e. e IN D ==> x e IN Fs)
        ==> rh_price_center k P (rh_view_copy D s x) <=
            W {vec 0, s} * lib_rlog (&(CARD Fs))`,
  ASM_SMT_TAC[RH_VIEW_COPIES_SINGLETON; RH_PRICE_CENTER_COPIES_LE; FINITE_SING]);;
